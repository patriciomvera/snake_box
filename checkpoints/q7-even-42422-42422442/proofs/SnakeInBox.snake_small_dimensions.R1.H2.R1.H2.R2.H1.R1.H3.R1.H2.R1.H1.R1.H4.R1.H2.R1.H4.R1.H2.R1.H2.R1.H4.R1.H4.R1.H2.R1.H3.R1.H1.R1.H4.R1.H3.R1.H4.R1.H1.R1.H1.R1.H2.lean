import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1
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
private def s30122 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3375433) (lf 57349) (lf 57349)) (node (lf 1071961176731336846) (lf 109964048269376) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 100949364644900102929432590) (lf 1004403881503293454) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 68727060930667) (lf 846764700405825550) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403045515) (lf 3391859) (lf 10403045515) (lf 10403045515)) (node (lf 9076653869361651925142) (lf 819742001653530654) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 8117540287063797563540) (lf 846773493344731184) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507192074417) (lf 1098979474886524984) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 2080595987) (lf 107212987236382) (lf 2080595987) (lf 2080595987)) (node (lf 1441187619047702584) (lf 100067101835318) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 1810525) (lf 747672307484426248) (lf 1810525) (lf 1810525)) (node (lf 17114816747) (lf 8560136018197622521894) (lf 17114816747) (lf 17114816747))) (node (node (lf 1035927981061849222) (lf 112163273244748) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595147973) (lf 1144037459111116896) (lf 128106595147973) (lf 128106595147973)) (node (lf 7315693637) (lf 7674674271766769500168) (lf 7315693637) (lf 7315693637)) (node (lf 3244301) (lf 8707746011679214305340) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1597579) (lf 3375445) (lf 1597579) (lf 1597579)) (node (lf 16308953267) (lf 139651399532616) (lf 16308953267) (lf 16308953267)) (node (lf 53331750412361) (lf 130856850292846) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091565) (lf 6936804512115580141582) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 10671480967) (lf 3375485) (lf 10671480967) (lf 10671480967)) (node (lf 4094058539) (lf 918821193455861790) (lf 4094058539) (lf 4094058539)) (node (lf 1827033) (lf 950367285460631602) (lf 1827033) (lf 1827033)) (node (lf 16443662515) (lf 1062963872007028816) (lf 16443662515) (lf 16443662515))) (node (node (lf 120958896832666) (lf 105557411561507) (lf 120958896832666) (lf 120958896832666)) (node (lf 7121298999747529801888) (lf 9298167919530025418806) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 2072797) (lf 7231763262812585050120) (lf 2072797) (lf 2072797)) (node (lf 16980484285) (lf 8707709972986590625834) (lf 16980484285) (lf 16980484285))) (node (node (lf 57727112224777) (lf 139651063988344) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560226109437932765320) (lf 1004403881100640264) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 7449944167) (lf 8781695088973470040072) (lf 7449944167) (lf 7449944167)) (node (lf 3522847) (lf 8707908152260916215888) (lf 3522847) (lf 3522847)))) (node (node (node (lf 13221666949) (lf 3440993) (lf 13221666949) (lf 13221666949)) (node (lf 12416491669) (lf 14228062292) (lf 12416491669) (lf 12416491669)) (node (lf 114912858317001) (lf 1004403883113906214) (lf 114912858317001) (lf 114912858317001)) (node (lf 13503521126143666995278) (lf 828752502127525924) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 1225023082331226120) (lf 1335336) (lf 1225023082331226120) (lf 1225023082331226120)) (node (lf 1548461) (lf 11543707688) (lf 1548461) (lf 1548461)) (node (lf 5973385289) (lf 950373883201585212) (lf 5973385289) (lf 5973385289)) (node (lf 139104664461525) (lf 8781397866791225835556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 8191210140077751713934) (lf 109964250415176) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 112713432342661) (lf 9372026958916594040896) (lf 112713432342661) (lf 112713432342661)) (node (lf 15101272273) (lf 6272631650169745866760) (lf 15101272273) (lf 15101272273)) (node (lf 9408965512754617893054) (lf 7231979457584931782704) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 130304007577765) (lf 12214255656) (lf 130304007577765) (lf 130304007577765)) (node (lf 8634004080183119200394) (lf 14966587404) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 66528037642313) (lf 104464342564876) (lf 66528037642313) (lf 66528037642313)) (lf 3326251))) (node (node (node (lf 13356032135) (lf 3244397) (lf 13356032135) (lf 13356032135)) (node (lf 93696104730989123407855638) (lf 927828389891735582) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 942163) (lf 950362886877184042) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 846773497706807344) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 14295408787) (lf 13826023502) (lf 14295408787) (lf 14295408787)) (node (lf 106115691372703) (lf 1008918473160097832) (lf 106115691372703) (lf 106115691372703)) (node (lf 104576584825608356753915930) (lf 1044951125986181200) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 66528306077753) (lf 8560226089090658467876) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 10773348921001831055364) (lf 1080971125838446656) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 13490512007) (lf 1144026463994839116) (lf 13490512007) (lf 13490512007)) (node (lf 1925351) (lf 8781397851398063046664) (lf 1925351) (lf 1925351)) (node (lf 138554573062336) (lf 7674701316454277955634) (lf 138554573062336) (lf 138554573062336))) (node (node (lf 12819243151) (lf 14228488276) (lf 12819243151) (lf 12819243151)) (node (lf 130305886871749) (lf 122608700391436) (lf 130305886871749) (lf 130305886871749)) (node (lf 7449976939) (lf 1044936275599491084) (lf 7449976939) (lf 7449976939)) (lf 3178813)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490121) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 62126769446953) (lf 123158187999296) (lf 62126769446953) (lf 62126769446953)) (node (lf 131405666967695) (lf 1062972117136277518) (lf 131405666967695) (lf 131405666967695)) (node (lf 68727060930637) (lf 1062937482520002574) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 909820593553129611) (lf 3277173) (lf 909820593553129611) (lf 909820593553129611)) (node (lf 1515577) (lf 8265006123018195828766) (lf 1515577) (lf 1515577)) (node (lf 729159) (lf 936845485086998576) (lf 729159) (lf 729159)) (node (lf 132507057856721) (lf 1062952876890751036) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1302683) (lf 1302683)) (node (lf 106115691389105) (lf 113261241368654) (lf 106115691389105) (lf 106115691389105)) (node (lf 6241820749) (lf 846751500762972168) (lf 6241820749) (lf 6241820749)) (node (lf 68727732019261) (lf 8560226090190170095654) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 57727112241189) (lf 1008922877850550356) (lf 57727112241189) (lf 57727112241189)) (node (lf 119311039013061) (lf 122604673400840) (lf 119311039013061) (lf 119311039013061)) (node (lf 6778560549) (lf 9002839845076273135624) (lf 6778560549) (lf 6778560549)) (node (lf 3440913) (lf 8781587031169715273788) (lf 3440913) (lf 3440913)))) (node (node (node (lf 2483101701) (lf 3490133) (lf 2483101701) (lf 2483101701)) (node (lf 12685090995) (lf 131955086458956) (lf 12685090995) (lf 12685090995)) (node (lf 6510223439) (lf 1004399484933111844) (lf 6510223439) (lf 6510223439)) (node (lf 139104127393965) (lf 7674701296663068655630) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1006739465) (lf 3473789) (lf 1006739465) (lf 1006739465)) (node (lf 4228276267) (lf 9371873817837565493278) (lf 4228276267) (lf 4228276267)) (node (lf 1728711) (lf 1004406083345154104) (lf 1728711) (lf 1728711)) (node (lf 9224480056519836713138) (lf 1071984265401319528) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10551960965571011592206) (lf 112161125400616) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1630403) (lf 1144014369366933558) (lf 1630403) (lf 1630403)) (node (lf 1040479) (lf 738678308946083848) (lf 1040479) (lf 1040479)) (node (lf 14093884496544902529118) (lf 8560226092389193351210) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 57728185999369) (lf 100066161770526) (lf 57728185999369) (lf 57728185999369)) (node (lf 1663051) (lf 950367282642059272) (lf 1663051) (lf 1663051)) (node (lf 6912794663) (lf 765690004797243404) (lf 6912794663) (lf 6912794663)) (lf 3260709))) (node (node (node (lf 2617319431) (lf 3539297) (lf 2617319431) (lf 2617319431)) (node (lf 16443220133) (lf 15033368672) (lf 16443220133) (lf 16443220133)) (node (lf 132505178595529) (lf 950373881725190182) (lf 132505178595529) (lf 132505178595529)) (node (lf 132507192058063) (lf 792724804620124198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10134659219) (lf 1409091) (lf 10134659219) (lf 10134659219)) (node (lf 1564735) (lf 1144014369366392872) (lf 1564735) (lf 1564735)) (node (lf 8120901705) (lf 1062965523153518652) (lf 8120901705) (lf 8120901705)) (node (lf 1135041812513980628) (lf 7674638258362913259556) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 123158188531870) (lf 131954482970736) (lf 123158188531870) (lf 123158188531870)) (node (lf 125908377247941) (lf 8855355999663247949896) (lf 125908377247941) (lf 125908377247941)) (node (lf 843877) (lf 7010501413119470108680) (lf 843877) (lf 843877)) (node (lf 17114734817) (lf 8560172052492199690288) (lf 17114734817) (lf 17114734817))) (node (node (lf 8707709976289488486564) (lf 13825065000) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 42336231399437) (lf 122606955347980) (lf 42336231399437) (lf 42336231399437)) (node (lf 108807751488355205487820840) (lf 1044926379994693644) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3162419))) (node (node (node (lf 4899020805) (lf 3162479) (lf 4899020805) (lf 4899020805)) (node (lf 101717107957911) (lf 86869471985694) (lf 101717107957911) (lf 101717107957911)) (node (lf 1728659) (lf 950373881993625642) (lf 1728659) (lf 1728659)) (node (lf 62129722695729) (lf 1062946279820984368) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 14295408773) (lf 15033172035) (lf 14295408773) (lf 14295408773)) (node (lf 140200686117023) (lf 1008919572671741992) (lf 140200686117023) (lf 140200686117023)) (node (lf 2056413) (lf 1062977070374420584) (lf 2056413) (lf 2056413)) (node (lf 13872496543862660726840) (lf 8781695104366632828964) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 15369347237) (lf 1144021520621748288) (lf 15369347237) (lf 15369347237)) (node (lf 1646665) (lf 9298167932724164952142) (lf 1646665) (lf 1646665)) (node (lf 1990891) (lf 6789194527430081380360) (lf 1990891) (lf 1990891)) (node (lf 3227907) (lf 7674692312553558081592) (lf 3227907) (lf 3227907))) (node (node (lf 11476983951) (lf 16912842876) (lf 11476983951) (lf 11476983951)) (node (lf 8707854109071898132676) (lf 127558314950668) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7181262891) (lf 936853181466918924) (lf 7181262891) (lf 7181262891)) (lf 3375425)))) (node (node (node (node (lf 1335429) (lf 3440973) (lf 1335429) (lf 1335429)) (node (lf 12953460909) (lf 139650862661696) (lf 12953460909) (lf 12953460909)) (node (lf 8781650092566125297806) (lf 122606553661476) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 13429788193594314358860) (lf 7674584203072756809742) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 1171471) (lf 3408249) (lf 1171471) (lf 1171471)) (node (lf 66524816023593) (lf 9371810767442782191646) (lf 66524816023593) (lf 66524816023593)) (node (lf 974931) (lf 1062972119417978928) (lf 974931) (lf 974931)) (node (lf 16175145169) (lf 1044939577892864062) (lf 16175145169) (lf 16175145169))) (node (node (lf 10671579275) (lf 1008913529518686238) (lf 10671579275) (lf 10671579275)) (node (lf 12953575585) (lf 139649520484472) (lf 12953575585) (lf 12953575585)) (node (lf 15101305037) (lf 720654014831771656) (lf 15101305037) (lf 15101305037)) (node (lf 14020088513050675347516) (lf 8781695105466144456742) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 31338833174537) (lf 1080987068958376032) (lf 31338833174537) (lf 31338833174537)) (node (lf 119310502109321) (lf 1004393985495842824) (lf 119310502109321) (lf 119310502109321)) (node (lf 15638241445) (lf 7674701293364533772296) (lf 15638241445) (lf 15638241445)) (node (lf 3227925) (lf 8781713131959281877052) (lf 3227925) (lf 3227925)))) (node (node (node (lf 4630618117) (lf 3539287) (lf 4630618117) (lf 4630618117)) (node (lf 12685041829) (lf 116562057658446) (lf 12685041829) (lf 12685041829)) (node (lf 5436448841) (lf 950373881590972452) (lf 5436448841) (lf 5436448841)) (node (lf 9298240007368015970476) (lf 9003056021156922195982) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 5435940873) (lf 3383707) (lf 5435940873) (lf 5435940873)) (node (lf 1548349) (lf 9372026940224896368670) (lf 1548349) (lf 1548349)) (node (lf 2023647) (lf 1062965522885083192) (lf 2023647) (lf 2023647)) (node (lf 68727597867093) (lf 6272640672762163413028) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86441664369572064459407374) (lf 123158389325864) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 42336097181701) (lf 9298077853035035983936) (lf 42336097181701) (lf 42336097181701)) (node (lf 2089183) (lf 828750301493657608) (lf 2089183) (lf 2089183)) (node (lf 115457101795695841518534718) (lf 7010591507102250238000) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 15772000427) (lf 113260301500446) (lf 15772000427) (lf 15772000427)) (node (lf 7181295691) (lf 1004417075240370184) (lf 7181295691) (lf 7181295691)) (node (lf 15638257831) (lf 855761998686830604) (lf 15638257831) (lf 15638257831)) (lf 3211559))) (node (node (node (lf 9597689991) (lf 3309923) (lf 9597689991) (lf 9597689991)) (node (lf 1098981675520901284) (lf 138554572243056) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 132506252353741) (lf 1098994318696153126) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114718443) (lf 1098969579281874982) (lf 17114718443) (lf 17114718443))) (node (node (lf 1220629) (lf 12885426211) (lf 1220629) (lf 1220629)) (node (lf 35738356211743) (lf 1008911876090232872) (lf 35738356211743) (lf 35738356211743)) (node (lf 123159866671304) (lf 1062972120357503038) (lf 123159866671304) (lf 123159866671304)) (node (lf 8121147447) (lf 8560118002699601379364) (lf 8121147447) (lf 8121147447))) (node (node (lf 417827) (lf 878307492667850806) (lf 417827) (lf 417827)) (node (lf 8412634141899923931268) (lf 8265069198701746569292) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 942183) (lf 6272640657369000624136) (lf 942183) (lf 942183)) (node (lf 16980517057) (lf 9002947953457562779696) (lf 16980517057) (lf 16980517057))) (node (node (lf 1062952877965025444) (lf 983080) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 59928820162573) (lf 122607492284428) (lf 59928820162573) (lf 59928820162573)) (node (lf 132506789388489) (lf 846773490995822604) (lf 132506789388489) (lf 132506789388489)) (lf 3408183))) (node (node (node (lf 109960357789828) (lf 3309935) (lf 109960357789828) (lf 109960357789828)) (node (lf 135802505339063) (lf 918828892587393054) (lf 135802505339063) (lf 135802505339063)) (node (lf 64327135043605) (lf 1071972721200316458) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510795824) (lf 846774597218435122) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 3691241495) (lf 1335416) (lf 3691241495) (lf 3691241495)) (node (lf 17114325151) (lf 123153356161064) (lf 17114325151) (lf 17114325151)) (node (lf 1826971) (lf 1099005867393450088) (lf 1826971) (lf 1826971)) (node (lf 1024123) (lf 7674638259462424887334) (lf 1024123) (lf 1024123))) (node (node (lf 10847144912192706764834) (lf 1080973874818842696) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 57729259970569) (lf 9371954912317672259668) (lf 57729259970569) (lf 57729259970569)) (node (lf 1597603) (lf 7674638242969750470664) (lf 1597603) (lf 1597603)) (node (lf 3293443) (lf 8707800052675719594040) (lf 3293443) (lf 3293443))) (node (node (lf 16040419471) (lf 112162400469046) (lf 16040419471) (lf 16040419471)) (node (lf 1062970472097464516) (lf 134154579509260) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 15906726059) (lf 1062963868517138444) (lf 15906726059) (lf 15906726059)) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3408207) (lf 1335431) (lf 1335431)) (node (lf 131954281685164) (lf 123158724870216) (lf 131954281685164) (lf 131954281685164)) (node (lf 44535523156041) (lf 122607895838776) (lf 44535523156041) (lf 44535523156041)) (node (lf 130307900154029) (lf 7010555459613533536270) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 5301854223) (lf 3506553) (lf 5301854223) (lf 5301854223)) (node (lf 12886417590) (lf 9371846796239801221150) (lf 12886417590) (lf 12886417590)) (node (lf 581655) (lf 1099000916437008432) (lf 581655) (lf 581655)) (node (lf 8892402629997261095088) (lf 936856485370658884) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14832378005) (lf 1135014319085289502) (lf 14832378005) (lf 14832378005)) (node (lf 106115288670369) (lf 9298077847537477845046) (lf 106115288670369) (lf 106115288670369)) (node (lf 16980353237) (lf 6493893499862860808200) (lf 16980353237) (lf 16980353237)) (node (lf 16980599021) (lf 8707691958588081111082) (lf 16980599021) (lf 16980599021))) (node (node (lf 26940786647049) (lf 131954482544752) (lf 26940786647049) (lf 26940786647049)) (node (lf 128107132035209) (lf 1004399483054063624) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443547845) (lf 8707800026287440527368) (lf 16443547845) (lf 16443547845)) (node (lf 3408159) (lf 8707800055974254477374) (lf 3408159) (lf 3408159)))) (node (node (node (lf 10000343173) (lf 3490139) (lf 10000343173) (lf 10000343173)) (node (lf 16443138213) (lf 138552290541646) (lf 16443138213) (lf 16443138213)) (node (lf 62128917192777) (lf 950352991003951142) (lf 62128917192777) (lf 62128917192777)) (node (lf 69826572574823) (lf 7010609506107596963860) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 5436219405) (lf 3506559) (lf 5436219405) (lf 5436219405)) (node (lf 1581245) (lf 105564659515432) (lf 1581245) (lf 1581245)) (node (lf 2023575) (lf 950363987596787772) (lf 2023575) (lf 2023575)) (node (lf 13724936103172250566740) (lf 7010510435711887654948) (lf 13724936103172250566740) (lf 13724936103172250566740))) (node (node (lf 8191075032088930599054) (lf 138551552344104) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 97926681115941660810297348) (lf 9298086860234290741312) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1585320401457348696) (lf 936836692550746120) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 17114783983) (lf 8781478938181588418608) (lf 17114783983) (lf 17114783983))) (node (node (lf 103915460059301) (lf 10604183582) (lf 103915460059301) (lf 103915460059301)) (node (lf 15772262603) (lf 1071979315988381704) (lf 15772262603) (lf 15772262603)) (node (lf 15503777959) (lf 90170691190796) (lf 15503777959) (lf 15503777959)) (lf 3195179))) (node (node (node (lf 10134610055) (lf 3228009) (lf 10134610055) (lf 10134610055)) (node (lf 1499191) (lf 139654889193596) (lf 1499191) (lf 1499191)) (node (lf 1080987069898670284) (lf 950357389318963242) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 1974385) (lf 855777398426681386) (lf 1974385) (lf 1974385))) (node (node (lf 1243039678052057092) (lf 13423370312) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341879) (lf 918844280247222312) (lf 8523341879) (lf 8523341879)) (node (lf 761883) (lf 1044951125180874820) (lf 761883) (lf 761883)) (node (lf 17114783975) (lf 8560136017098110894116) (lf 17114783975) (lf 17114783975))) (node (node (lf 1466531) (lf 1135014320695902262) (lf 1466531) (lf 1466531)) (node (lf 5302198343) (lf 8855446073854818779212) (lf 5302198343) (lf 5302198343)) (node (lf 1925349) (lf 7010510420318724866056) (lf 1925349) (lf 1925349)) (node (lf 139654890127552) (lf 7674674294856513683506) (lf 139654890127552) (lf 139654890127552))) (node (node (lf 16040468651) (lf 12886310976) (lf 16040468651) (lf 16040468651)) (node (lf 100344827939109294114947140) (lf 122608163454988) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 128108541542600) (lf 1044932977064558604) (lf 128108541542600) (lf 128108541542600)) (lf 3211577))) (node (node (node (lf 1006739467) (lf 3441009) (lf 1006739467) (lf 1006739467)) (node (lf 135802505322675) (lf 94568604172318) (lf 135802505322675) (lf 135802505322675)) (node (lf 102762974708232082422267924) (lf 950360688256548912) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16175194349) (lf 846777895753318456) (lf 16175194349) (lf 16175194349))) (node (node (lf 12282224791) (lf 17046683683) (lf 12282224791) (lf 12282224791)) (node (lf 35738356260913) (lf 1135039055815114792) (lf 35738356260913) (lf 35738356260913)) (node (lf 2056395) (lf 1099008066416705644) (lf 2056395) (lf 2056395)) (node (lf 17114833147) (lf 7674674288259443916838) (lf 17114833147) (lf 17114833147))) (node (node (lf 12282290311) (lf 954875284275494988) (lf 12282290311) (lf 12282290311)) (node (lf 99135754491495030974873608) (lf 1135023662652391508) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7852597349) (lf 8560090965708674318344) (lf 7852597349) (lf 7852597349)) (node (lf 3416479) (lf 7674701321951836094524) (lf 3416479) (lf 3416479))) (node (node (lf 16040583311) (lf 131953610063926) (lf 16040583311) (lf 16040583311)) (node (lf 61028331806735) (lf 1004393985898496014) (lf 61028331806735) (lf 61028331806735)) (node (lf 16846250155) (lf 1099005860212703244) (lf 16846250155) (lf 16846250155)) (lf 3227973))))) (node (node (node (node (node (lf 155653) (lf 3408201) (lf 155653) (lf 155653)) (node (lf 1071961176328683662) (lf 112163071557696) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 100949364644899552838074382) (lf 950362884998135822) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 62129722712141) (lf 855771899660582926) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 11476787339) (lf 3178869) (lf 11476787339) (lf 11476787339)) (node (lf 9076626847213796245654) (lf 9297978755151535980574) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 9003002018649834406036) (lf 1004406082808283184) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16175194321) (lf 855787294031331388) (lf 16175194321) (lf 16175194321))) (node (node (lf 2080595979) (lf 819744752982736926) (lf 2080595979) (lf 2080595979)) (node (lf 1441187619047702576) (lf 1135007173199233078) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 6510321749) (lf 765686706262343688) (lf 6510321749) (lf 6510321749)) (node (lf 1144052860663513322) (lf 8707709970787567370278) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 26940786663461) (lf 1135019269370642508) (lf 26940786663461) (lf 26940786663461)) (node (lf 110514274869385) (lf 1144046255204139120) (lf 110514274869385) (lf 110514274869385)) (node (lf 7315693605) (lf 8560117987306438590472) (lf 7315693605) (lf 7315693605)) (node (lf 3260685) (lf 9002893916859104002108) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (node (lf 16308920467) (lf 113263388508236) (lf 16308920467) (lf 16308920467)) (node (lf 62127843434569) (lf 1004393987374891044) (lf 62127843434569) (lf 62127843434569)) (node (lf 132507057627309) (lf 7674674275065304383502) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 13892706439) (lf 3391869) (lf 13892706439) (lf 13892706439)) (node (lf 8254890035) (lf 9371864810638310735902) (lf 8254890035) (lf 8254890035)) (node (lf 1777863) (lf 1044957721042681906) (lf 1777863) (lf 1777863)) (node (lf 16846348531) (lf 1071971071261786192) (lf 16846348531) (lf 16846348531))) (node (node (lf 120958896783508) (lf 105564055535656) (lf 120958896783508) (lf 120958896783508)) (node (lf 565315) (lf 9371954895824997842998) (lf 565315) (lf 565315)) (node (lf 1826911) (lf 7674485120582419595272) (lf 1826911) (lf 1826911)) (node (lf 139104664527037) (lf 7674701312056231444522) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 31339370061833) (lf 1144052856904466556) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560262138234951729288) (lf 950362884595482632) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 7047274535) (lf 87970459795468) (lf 7047274535) (lf 7047274535)) (node (lf 3178789) (lf 8781695128555888640080) (lf 3178789) (lf 3178789)))) (node (node (node (lf 13221798021) (lf 3473761) (lf 13221798021) (lf 13221798021)) (node (lf 16443187365) (lf 138552693194836) (lf 16443187365) (lf 16443187365)) (node (lf 123709085573325) (lf 950362886608748582) (lf 123709085573325) (lf 123709085573325)) (node (lf 13503584176538450182222) (lf 936838893184614436) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 1204243) (lf 1597480) (lf 1204243) (lf 1204243)) (node (lf 16980091053) (lf 138550008840232) (lf 16980091053) (lf 16980091053)) (node (lf 8120901717) (lf 1004417078730031164) (lf 8120901717) (lf 8120901717)) (node (lf 16980549861) (lf 7674611236765148987428) (lf 16980549861) (lf 16980549861))) (node (node (lf 12953329823) (lf 112163273670732) (lf 12953329823) (lf 12953329823)) (node (lf 125908377215173) (lf 1144019866925072448) (lf 125908377215173) (lf 125908377215173)) (node (lf 15101272225) (lf 6493992579054663139336) (lf 15101272225) (lf 15101272225)) (node (lf 17114833137) (lf 7674701315354766327856) (lf 17114833137) (lf 17114833137))) (node (node (lf 130304812916909) (lf 12885426216) (lf 130304812916909) (lf 130304812916909)) (node (lf 1679437) (lf 122606552645644) (lf 1679437) (lf 1679437)) (node (lf 66528037642281) (lf 114359947362316) (lf 66528037642281) (lf 66528037642281)) (lf 3178801))) (node (node (node (lf 7305658333200028598407) (lf 3260781) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 93696104703966975552176150) (lf 954849988058611742) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 1745107) (lf 950363986388828202) (lf 1745107) (lf 1745107)) (node (lf 62129856913457) (lf 855780696961564720) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1220741) (lf 14228676692) (lf 1220741) (lf 1220741)) (node (lf 140200686117047) (lf 1080976068271767592) (lf 140200686117047) (lf 140200686117047)) (node (lf 1827037) (lf 1062965524495695952) (lf 1827037) (lf 1827037)) (node (lf 13872496543863466164312) (lf 8707800041680603316260) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 10773348921001831055364) (lf 107215269593152) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 954876378753957966) (lf 15503843527) (lf 15503843527)) (node (lf 1990887) (lf 6789167505832317108232) (lf 1990887) (lf 1990887)) (node (lf 3162371) (lf 8707718984583891894322) (lf 3162371) (lf 3162371))) (node (node (lf 16040583345) (lf 15033794656) (lf 16040583345) (lf 16040583345)) (node (lf 121510062301381) (lf 116012436029452) (lf 121510062301381) (lf 121510062301381)) (node (lf 7315742795) (lf 936852081955274764) (lf 7315742795) (lf 7315742795)) (lf 3244349)))) (node (node (node (node (lf 1106053) (lf 3293515) (lf 1106053) (lf 1106053)) (node (lf 7583703081) (lf 131954281152576) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 1071979316391034894) (lf 131405532717199) (lf 131405532717199)) (node (lf 13429788193594314408036) (lf 1071944681774759950) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 5167489035) (lf 3309941) (lf 5167489035) (lf 5167489035)) (node (lf 35737953558569) (lf 8855301933377975222302) (lf 35737953558569) (lf 35737953558569)) (node (lf 974937) (lf 1044951123838697520) (lf 974937) (lf 974937)) (node (lf 132507057856689) (lf 1071960076145508412) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 106115691389089) (lf 1080980470345105492) (lf 106115691389089) (lf 106115691389089)) (node (lf 8389369941) (lf 855758700151930888) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 8707800042780114944038) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 31339370061863) (lf 1080980471888609364) (lf 31339370061863) (lf 31339370061863)) (node (lf 128107132035269) (lf 122606285029384) (lf 128107132035269) (lf 128107132035269)) (node (lf 15906709733) (lf 7674692286165279014920) (lf 15906709733) (lf 15906709733)) (node (lf 3522833) (lf 8707908141265799938108) (lf 3522833) (lf 3522833)))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 12416606373) (lf 13691191372) (lf 12416606373) (lf 12416606373)) (node (lf 7583965263) (lf 1004403882979688484) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007368016167116) (lf 8560226076996030562318) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3288457229) (lf 3506557) (lf 3288457229) (lf 3288457229)) (node (lf 11585104751533025017882) (lf 8855392005370522796062) (lf 11585104751533025017882) (lf 11585104751533025017882)) (node (lf 2023635) (lf 1004407182856798264) (lf 2023635) (lf 2023635)) (node (lf 2007157) (lf 1071986464424575084) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777399830) (lf 112163272884264) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1663171) (lf 9372080996614564446262) (lf 1663171) (lf 1663171)) (node (lf 778271) (lf 747685508200841224) (lf 778271) (lf 778271)) (node (lf 14093884496544902398014) (lf 8707800044979138199594) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 1400875) (lf 105563719991326) (lf 1400875) (lf 1400875)) (node (lf 5302231115) (lf 936823494854443016) (lf 5302231115) (lf 5302231115)) (node (lf 16040927463) (lf 792711602964119564) (lf 16040927463) (lf 16040927463)) (lf 3309861))) (node (node (node (lf 2617368583) (lf 3162467) (lf 2617368583) (lf 2617368583)) (node (lf 16443220117) (lf 138553498501216) (lf 16443220117) (lf 16443220117)) (node (lf 132506252353743) (lf 1044957720237375526) (lf 132506252353743) (lf 132506252353743)) (node (lf 16175194343) (lf 828753601639153702) (lf 16175194343) (lf 16175194343))) (node (node (lf 12013707411) (lf 12214255651) (lf 12013707411) (lf 12013707411)) (node (lf 4362592311) (lf 918839882200645672) (lf 4362592311) (lf 4362592311)) (node (lf 15101272277) (lf 936853181668393022) (lf 15101272277) (lf 15101272277)) (node (lf 8121147507) (lf 8560081973902582349860) (lf 8121147507) (lf 8121147507))) (node (node (lf 303139) (lf 13087637624) (lf 303139) (lf 303139)) (node (lf 117111747289221) (lf 8855365006862502707272) (lf 117111747289221) (lf 117111747289221)) (node (lf 876645) (lf 7674584199774221926408) (lf 876645) (lf 876645)) (node (lf 17114734785) (lf 8560226095687728234544) (lf 17114734785) (lf 17114734785))) (node (node (lf 1062946280693907620) (lf 14227767336) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 59928551710733) (lf 116010288283660) (lf 59928551710733) (lf 59928551710733)) (node (lf 108807456308923179341512744) (lf 936842186350477324) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3195187))) (node (node (node (lf 4899282953) (lf 3211631) (lf 4899282953) (lf 4899282953)) (node (lf 135802102669491) (lf 1134993975837786142) (lf 135802102669491) (lf 135802102669491)) (node (lf 1744981) (lf 1044951123436044330) (lf 1744981) (lf 1744981)) (node (lf 62129722499121) (lf 1071953479075741744) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 1237015) (lf 15033983072) (lf 1237015) (lf 1237015)) (node (lf 12819292319) (lf 1144027563506122792) (lf 12819292319) (lf 12819292319)) (node (lf 1810587) (lf 1071984268823871592) (lf 1810587) (lf 1810587)) (node (lf 13872496542763149099064) (lf 8781713118765142343716) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 1026915284114751620) (lf 918844288233209928) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 57729796874311) (lf 9371954909019137376334) (lf 57729796874311) (lf 57729796874311)) (node (lf 1925315) (lf 6936768480020026228744) (lf 1925315) (lf 1925315)) (node (lf 3252619) (lf 8707709980683172020280) (lf 3252619) (lf 3252619))) (node (node (lf 16040419495) (lf 17047060606) (lf 16040419495) (lf 16040419495)) (node (lf 990906280989769924) (lf 129756532932620) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 16040960235) (lf 1044939574134423564) (lf 16040960235) (lf 16040960235)) (lf 3408193)))) (node (node (node (node (lf 1597573) (lf 3457357) (lf 1597573) (lf 1597573)) (node (lf 16174686381) (lf 112163608428616) (lf 16174686381) (lf 16174686381)) (node (lf 8781650092566125265038) (lf 122606687879206) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 132507057873101) (lf 7674593210272011567118) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 2080497675) (lf 3424633) (lf 2080497675) (lf 2080497675)) (node (lf 1405158271937331240) (lf 7822320294045380313118) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 679959) (lf 1071972721602969648) (lf 679959) (lf 679959)) (node (lf 16175145137) (lf 1062953976402378814) (lf 16175145137) (lf 16175145137))) (node (node (lf 10805797013) (lf 1080971123556745246) (lf 10805797013) (lf 10805797013)) (node (lf 106115557171377) (lf 9371810780636921724982) (lf 106115557171377) (lf 106115557171377)) (node (lf 16980386013) (lf 6051171642093026263048) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675216444) (lf 6789194546121779052586) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 57728185999399) (lf 123158389522528) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595131529) (lf 950352988990685192) (lf 128106595131529) (lf 128106595131529)) (node (lf 16443613413) (lf 8560145008904202862600) (lf 16443613413) (lf 16443613413)) (node (lf 3277077) (lf 9003074060844199149628) (lf 3277077) (lf 3277077)))) (node (node (node (lf 2483200005) (lf 3359067) (lf 2483200005) (lf 2483200005)) (node (lf 12685041813) (lf 123159127523406) (lf 12685041813) (lf 12685041813)) (node (lf 62128917192781) (lf 1004417077119418404) (lf 62128917192781) (lf 62128917192781)) (node (lf 9298240007367613317292) (lf 828750302298963988) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 5436219407) (lf 3408255) (lf 5436219407) (lf 5436219407)) (node (lf 8389140541) (lf 1134993975838441502) (lf 8389140541) (lf 8389140541)) (node (lf 1826967) (lf 1062972119954849848) (lf 1826967) (lf 1826967)) (node (lf 13724936103172250681444) (lf 6494001601647080685604) (lf 13724936103172250681444) (lf 13724936103172250681444))) (node (node (lf 88521357582479) (lf 131954482479144) (lf 88521357582479) (lf 88521357582479)) (node (lf 46734143692805) (lf 9371864829330008408128) (lf 46734143692805) (lf 46734143692805)) (node (lf 1826975) (lf 846764700003172360) (lf 1826975) (lf 1826975)) (node (lf 17114816759) (lf 7674674293757002055728) (lf 17114816759) (lf 17114816759))) (node (node (lf 1053936882281627786) (lf 116558836432926) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 5302214667) (lf 1044951121154342920) (lf 5302214667) (lf 5302214667)) (node (lf 16577847527) (lf 936826793187459084) (lf 16577847527) (lf 16577847527)) (lf 3227943))) (node (node (node (lf 10134560903) (lf 3342691) (lf 10134560903) (lf 10134560903)) (node (lf 1098981675520901268) (lf 139654083887216) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 132506252353737) (lf 1099000915765919782) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718439) (lf 792727003643379754) (lf 17114718439) (lf 17114718439))) (node (node (lf 151734014066692) (lf 12886237248) (lf 151734014066692) (lf 151734014066692)) (node (lf 69823350956087) (lf 105561169854504) (lf 69823350956087) (lf 69823350956087)) (node (lf 761939) (lf 1071979319612260414) (lf 761939) (lf 761939)) (node (lf 8523800631) (lf 8707691955289546227748) (lf 8523800631) (lf 8523800631))) (node (node (lf 1351843) (lf 918841538581725238) (lf 1351843) (lf 1351843)) (node (lf 8412670170696942895236) (lf 8855365009061525962828) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 942187) (lf 6494001586253917896712) (lf 942187) (lf 942187)) (node (lf 16980385985) (lf 8707908134668730171440) (lf 16980385985) (lf 16980385985))) (node (node (lf 11879669927) (lf 16912449576) (lf 11879669927) (lf 11879669927)) (node (lf 59929625468997) (lf 116010825220108) (lf 59929625468997) (lf 59929625468997)) (node (lf 1080992019110461640) (lf 855780690384781324) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3424567))) (node (node (node (lf 109960357789828) (lf 3342703) (lf 109960357789828) (lf 109960357789828)) (node (lf 101717107859607) (lf 927836091842150430) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 1098994318964588586) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488242360368) (lf 855781796473192498) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 10671546515) (lf 1597560) (lf 10671546515) (lf 10671546515)) (node (lf 1144019871287656606) (lf 1135030259721961512) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1728715) (lf 1071986467847127148) (lf 1728715) (lf 1728715)) (node (lf 1040507) (lf 8560081975002093977638) (lf 1040507) (lf 1040507))) (node (node (lf 10847144904496058220550) (lf 109964249989192) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874249) (lf 1080980466855444564) (lf 57729796874249) (lf 57729796874249)) (node (lf 8929278100447367282850) (lf 8560081958509419560968) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3318163) (lf 8781587028970692018232) (lf 3318163) (lf 3318163))) (node (node (lf 12819161231) (lf 113261912113206) (lf 12819161231) (lf 12819161231)) (node (lf 1062970472298815684) (lf 134155384815628) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 16846282987) (lf 1071971067906097164) (lf 16846282987) (lf 16846282987)) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3440975) (lf 1597575) (lf 1597575)) (node (lf 1466419) (lf 131954818023496) (lf 1466419) (lf 1466419)) (node (lf 53331750412365) (lf 122608164274236) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507057823949) (lf 7674638246268285353998) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10671480971) (lf 3539321) (lf 10671480971) (lf 10671480971)) (node (lf 4228358195) (lf 7822338308443889827870) (lf 4228358195) (lf 4228358195)) (node (lf 974871) (lf 950360688390766642) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 1044942876427747396) (lf 7852679219) (lf 7852679219))) (node (node (lf 103364831690900) (lf 1144021518340046878) (lf 103364831690900) (lf 103364831690900)) (node (lf 12953526449) (lf 8265069186607118663734) (lf 12953526449) (lf 12953526449)) (node (lf 1810645) (lf 6789041405042750504968) (lf 1810645) (lf 1810645)) (node (lf 16980598973) (lf 8781478934883053535274) (lf 16980598973) (lf 16980598973))) (node (node (lf 57727649128485) (lf 1135039060579942512) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107668906121) (lf 950357387037261832) (lf 128107668906121) (lf 128107668906121)) (node (lf 16443547813) (lf 8781587002582412951560) (lf 16443547813) (lf 16443547813)) (node (lf 3440927) (lf 8781587032269226901566) (lf 3440927) (lf 3440927)))) (node (node (node (lf 11074084997) (lf 3318163) (lf 11074084997) (lf 11074084997)) (node (lf 12685090981) (lf 139651802185806) (lf 12685090981) (lf 12685090981)) (node (lf 6510223433) (lf 1004396186532397094) (lf 6510223433) (lf 6510223433)) (node (lf 62129856897103) (lf 8707709960891962720276) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 5436219401) (lf 3539327) (lf 5436219401) (lf 5436219401)) (node (lf 12953559213) (lf 112161729380392) (lf 12953559213) (lf 12953559213)) (node (lf 9076798002143725928598) (lf 1004407183125233724) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664576213) (lf 7674593222366639472676) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843104918) (lf 139648916504616) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 97926681115943859833552900) (lf 9371873836529263165504) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1585320401457348688) (lf 1044923083607834632) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 17114783935) (lf 7231970450385677025328) (lf 17114783935) (lf 17114783935))) (node (node (lf 130303739125925) (lf 138549069316126) (lf 130303739125925) (lf 130303739125925)) (node (lf 13758980235) (lf 1098994316682887176) (lf 13758980235) (lf 13758980235)) (node (lf 9076870068535266164902) (lf 96767761055756) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3244331))) (node (node (node (lf 11208351879) (lf 3342697) (lf 11208351879) (lf 11208351879)) (node (lf 31339772796967) (lf 819741997224230942) (lf 31339772796967) (lf 31339772796967)) (node (lf 1080987069898670280) (lf 1004400584847409194) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 62129856946281) (lf 936842191719497770) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1243039678052057092) (lf 13691543628) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 8523341855) (lf 109959216431144) (lf 8523341855) (lf 8523341855)) (node (lf 1007691) (lf 1062965523690389572) (lf 1007691) (lf 1007691)) (node (lf 17114783927) (lf 8707709969688055742500) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351717) (lf 900827140743299136) (lf 1351717) (lf 1351717)) (node (lf 6912860231) (lf 1008918474770874444) (lf 6912860231) (lf 6912860231)) (node (lf 1990885) (lf 7674593206973476683784) (lf 1990885) (lf 1990885)) (node (lf 139654889996480) (lf 8707691962986127622194) (lf 139654889996480) (lf 139654889996480))) (node (node (lf 12819243175) (lf 13423181896) (lf 12819243175) (lf 12819243175)) (node (lf 100344827885064449117683724) (lf 116011227922444) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 131957033582792) (lf 846777889042399244) (lf 131957033582792) (lf 131957033582792)) (lf 3326265))) (node (node (node (lf 2885787659) (lf 3457393) (lf 2885787659) (lf 2885787659)) (node (lf 135801968418983) (lf 1135001674701570078) (lf 135801968418983) (lf 135801968418983)) (node (lf 119311307415701) (lf 1004403883784994864) (lf 119311307415701) (lf 119311307415701)) (node (lf 132507192107217) (lf 855785095008075832) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 12282159239) (lf 17046986878) (lf 12282159239) (lf 12282159239)) (node (lf 35738356228145) (lf 139646433427496) (lf 35738356228145) (lf 35738356228145)) (node (lf 1663131) (lf 639585914816921608) (lf 1663131) (lf 1663131)) (node (lf 16980599027) (lf 8560118003799113007142) (lf 16980599027) (lf 16980599027))) (node (node (lf 15503646887) (lf 1008918477656555596) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485877768) (lf 1144030862041350228) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7047258181) (lf 6936804508817045258248) (lf 7047258181) (lf 7047258181)) (node (lf 3383707) (lf 8707718990081450033212) (lf 3383707) (lf 3383707))) (node (node (lf 1071961176731369638) (lf 12214796342) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 100949364644900102929465414) (lf 950352989393338382) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15772246187) (lf 1099008059235991564) (lf 15772246187) (lf 15772246187)) (lf 3260741))))) (node (node (node (node (node (lf 90119) (lf 3424585) (lf 90119) (lf 90119)) (node (lf 1450033) (lf 113262583201856) (lf 1450033) (lf 1450033)) (node (lf 131405666967755) (lf 1004407180038225934) (lf 131405666967755) (lf 131405666967755)) (node (lf 68727060930661) (lf 936836692953399310) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 13624270987) (lf 3195253) (lf 13624270987) (lf 13624270987)) (node (lf 9076653869361651826838) (lf 9371765731446508404766) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002017000365523092) (lf 1004407182319927344) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16175194289) (lf 936852087324147772) (lf 16175194289) (lf 16175194289))) (node (node (lf 253979) (lf 878301993499017246) (lf 253979) (lf 253979)) (node (lf 1441187619047669808) (lf 918844286689706056) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 792708304429219848) (lf 6510321741) (lf 6510321741)) (node (lf 2072701) (lf 7674701309857208188966) (lf 2072701) (lf 2072701))) (node (node (lf 31338833174565) (lf 1008919577168183374) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035271) (lf 1144052852273938552) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852564549) (lf 8707691939896383438856) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 8560226102284798001212) (lf 3293453) (lf 3293453)))) (node (node (node (lf 7158066364012550996100) (lf 3424597) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 133602945163411) (lf 116561923440716) (lf 133602945163411) (lf 133602945163411)) (node (lf 5436465225) (lf 950352990869733412) (lf 5436465225) (lf 5436465225)) (node (lf 139104127590573) (lf 7674692289463813898254) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13892837519) (lf 3416479) (lf 13892837519) (lf 13892837519)) (node (lf 4093992987) (lf 8265069173412979130398) (lf 4093992987) (lf 4093992987)) (node (lf 2023641) (lf 1062965522482430002) (lf 2023641) (lf 2023641)) (node (lf 16577880243) (lf 1098992669026058320) (lf 16577880243) (lf 16577880243))) (node (node (lf 120958896832660) (lf 105557613084712) (lf 120958896832660) (lf 120958896832660)) (node (lf 614467) (lf 9298239977124063477814) (lf 614467) (lf 614467)) (node (lf 794719) (lf 6789068426640514777096) (lf 794719) (lf 794719)) (node (lf 9335178535360133824700) (lf 8707718980185845383210) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 57728186064937) (lf 10603528222) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262142083443769480) (lf 1004406080123928584) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 7986864231) (lf 738668406630367244) (lf 7986864231) (lf 7986864231)) (node (lf 3195173) (lf 8781713142954398154832) (lf 3195173) (lf 3195173)))) (node (node (node (lf 882795696851320965) (lf 3490145) (lf 882795696851320965) (lf 882795696851320965)) (node (lf 16443187349) (lf 139652204838996) (lf 16443187349) (lf 16443187349)) (node (lf 132505178595533) (lf 1004406082137194534) (lf 132505178595533) (lf 132505178595533)) (node (lf 132507192090831) (lf 1044925284241702948) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1812111379) (lf 1409059) (lf 1812111379) (lf 1812111379)) (node (lf 2072765) (lf 864791188308672552) (lf 2072765) (lf 2072765)) (node (lf 6510288969) (lf 1044951124644003900) (lf 6510288969) (lf 6510288969)) (node (lf 16980549845) (lf 8560054952304818077732) (lf 16980549845) (lf 16980549845))) (node (node (lf 15100813471) (lf 113262785298510) (lf 15100813471) (lf 15100813471)) (node (lf 117111478853765) (lf 9372081002112122585152) (lf 117111478853765) (lf 117111478853765)) (node (lf 15101206689) (lf 6789140484234552836104) (lf 15101206689) (lf 15101206689)) (node (lf 17114833121) (lf 8560145030894435418160) (lf 17114833121) (lf 17114833121))) (node (node (lf 130304812884133) (lf 13422362664) (lf 130304812884133) (lf 130304812884133)) (node (lf 59928820162635) (lf 122606686879756) (lf 59928820162635) (lf 59928820162635)) (node (lf 62129453998121) (lf 936838887815544844) (lf 62129453998121) (lf 62129453998121)) (lf 3211569))) (node (node (node (lf 1122313) (lf 3309933) (lf 1122313) (lf 1122313)) (node (lf 93696104730989123407757334) (lf 1008893184392364062) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 1728707) (lf 1004407181917274154) (lf 1728707) (lf 1728707)) (node (lf 62129856716849) (lf 936845490254381104) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 14295408773) (lf 15033172003) (lf 14295408773) (lf 14295408773)) (node (lf 12953575583) (lf 112158239719464) (lf 12953575583) (lf 12953575583)) (node (lf 1810643) (lf 1071979320820219984) (lf 1810643) (lf 1810643)) (node (lf 13872496543863466164280) (lf 8781587017975575740452) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 1315106069256880132) (lf 1135014321366990912) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893165191) (lf 8855446074954330406990) (lf 13893165191) (lf 13893165191)) (node (lf 1892547) (lf 7674611221371986198536) (lf 1892547) (lf 1892547)) (node (lf 3187075) (lf 8560226096787239862322) (lf 3187075) (lf 3187075))) (node (node (lf 16040468623) (lf 16107536496) (lf 16040468623) (lf 16040468623)) (node (lf 130306155323589) (lf 122609505796108) (lf 130306155323589) (lf 130306155323589)) (node (lf 7315742763) (lf 1044938474622779404) (lf 7315742763) (lf 7315742763)) (lf 3277117)))) (node (node (node (node (lf 1138821) (lf 3342667) (lf 1138821) (lf 1138821)) (node (lf 7583834161) (lf 12885884992) (lf 7583834161) (lf 7583834161)) (node (lf 8781650092566125297862) (lf 950352989795991572) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 13429734148749317144652) (lf 6125057700878335901710) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 5167489029) (lf 3252619) (lf 5167489029) (lf 5167489029)) (node (lf 66524816023607) (lf 864777997927317534) (lf 66524816023607) (lf 66524816023607)) (node (lf 729111) (lf 1044957720908464176) (lf 729111) (lf 729111)) (node (lf 16175177937) (lf 1098981673909780540) (lf 16175177937) (lf 16175177937))) (node (node (lf 1269899) (lf 918841536971112478) (lf 1269899) (lf 1269899)) (node (lf 12953575609) (lf 123156846018656) (lf 12953575609) (lf 12953575609)) (node (lf 8389369933) (lf 936823494652559368) (lf 8389369933) (lf 8389369933)) (node (lf 68727329235005) (lf 8781587019075087368230) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 26940786663433) (lf 116561319755860) (lf 26940786663433) (lf 26940786663433)) (node (lf 114912455598217) (lf 950349690455752712) (lf 114912455598217) (lf 114912455598217)) (node (lf 16443580645) (lf 8560136001704948105224) (lf 16443580645) (lf 16443580645)) (node (lf 3178773) (lf 8781695117560772362300) (lf 3178773) (lf 3178773)))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 12416606357) (lf 138552156323916) (lf 12416606357) (lf 12416606357)) (node (lf 53331750395977) (lf 1004406082002976804) (lf 53331750395977) (lf 53331750395977)) (node (lf 9298240007368016167084) (lf 8707800029585975410702) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5435940877) (lf 3539325) (lf 5435940877) (lf 5435940877)) (node (lf 11585104751533024952346) (lf 954849990474891294) (lf 11585104751533024952346) (lf 11585104751533024952346)) (node (lf 1728663) (lf 950367285863284792) (lf 1728663) (lf 1728663)) (node (lf 68727597867123) (lf 1099008062188847212) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 10551960982613777399822) (lf 116561319460904) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1613893) (lf 7600977398250670227520) (lf 1613893) (lf 1613893)) (node (lf 1843423) (lf 765699906710355976) (lf 1843423) (lf 1843423)) (node (lf 14093884496544365527102) (lf 6789203556619568693296) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 1342130965958639626) (lf 109961766567966) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 7181279307) (lf 950373879711924232) (lf 7181279307) (lf 7181279307)) (node (lf 16577798375) (lf 828740400519954444) (lf 16577798375) (lf 16577798375)) (lf 3326245))) (node (node (node (lf 4764852231) (lf 3195235) (lf 4764852231) (lf 4764852231)) (node (lf 16443023509) (lf 139653010145376) (lf 16443023509) (lf 16443023509)) (node (lf 123709085556937) (lf 1062965521677123622) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 936839992696242214) (lf 17114734831) (lf 17114734831))) (node (node (lf 12013723795) (lf 12214362166) (lf 12013723795) (lf 12013723795)) (node (lf 4362592287) (lf 927847081589604392) (lf 4362592287) (lf 4362592287)) (node (lf 14564368585) (lf 950373883335802942) (lf 14564368585) (lf 14564368585)) (node (lf 8523817079) (lf 6936804524210208047140) (lf 8523817079) (lf 8523817079))) (node (node (lf 319523) (lf 138551552737404) (lf 319523) (lf 319523)) (node (lf 8412670172896167502018) (lf 1135017065582624840) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 827427) (lf 8560027915313891016712) (lf 827427) (lf 827427)) (node (lf 17114603713) (lf 8707800048277673082928) (lf 17114603713) (lf 17114603713))) (node (node (lf 1062952877965025450) (lf 15033172008) (lf 1062952877965025450) (lf 1062952877965025450)) (node (lf 59928820162629) (lf 122607358050316) (lf 59928820162629) (lf 59928820162629)) (node (lf 108807751456828358694338600) (lf 1044928579017981964) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3227955))) (node (node (node (lf 9195012228) (lf 3244399) (lf 9195012228) (lf 9195012228)) (node (lf 105015777091751) (lf 1144001175226744862) (lf 105015777091751) (lf 105015777091751)) (node (lf 64327403610181) (lf 1044957720505810986) (lf 64327403610181) (lf 64327403610181)) (node (lf 62129454063665) (lf 1098975076840013872) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 2080563219) (lf 16107462768) (lf 2080563219) (lf 2080563219)) (node (lf 17114325175) (lf 116556286296104) (lf 17114325175) (lf 17114325175)) (node (lf 1827019) (lf 1071984269629177960) (lf 1827019) (lf 1827019)) (node (lf 2056315) (lf 8560054953404329705510) (lf 2056315) (lf 2056315))) (node (node (lf 1368103) (lf 954873085252239432) (lf 1368103) (lf 1368103)) (node (lf 57729796874309) (lf 1135020364117508174) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990851) (lf 7010555456314998652936) (lf 1990851) (lf 1990851)) (node (lf 3260675) (lf 7674701319752812838968) (lf 3260675) (lf 3260675))) (node (node (lf 12819193999) (lf 105565330604086) (lf 12819193999) (lf 12819193999)) (node (lf 1062963875027697860) (lf 129757338238988) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16846266603) (lf 936856480001851404) (lf 16846266603) (lf 16846266603)) (lf 3440961)))) (node (node (node (node (lf 1138823) (lf 3490125) (lf 1138823) (lf 1138823)) (node (lf 16174817457) (lf 113263120072776) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092016033906830) (lf 116009886548010) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 132507057873069) (lf 7674611224670521081870) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 2080497671) (lf 3449251) (lf 2080497671) (lf 2080497671)) (node (lf 1405189058262908968) (lf 8265042151815214858270) (lf 1405189058262908968) (lf 1405189058262908968)) (node (lf 778263) (lf 1071979318672736304) (lf 778263) (lf 778263)) (node (lf 132506789224625) (lf 1071961175657136190) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12684894363) (lf 107212987891742) (lf 12684894363) (lf 12684894363)) (node (lf 106115557105825) (lf 900819989085880374) (lf 106115557105825) (lf 106115557105825)) (node (lf 1843421) (lf 6124958618387998687240) (lf 1843421) (lf 1843421)) (node (lf 14020088513050138345532) (lf 7674638261661448142890) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 57727112241161) (lf 1135030264486920288) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668971721) (lf 1004396184519131144) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906676933) (lf 7674728314962298044424) (lf 15906676933) (lf 15906676933)) (node (lf 3293461) (lf 7674728344649111994430) (lf 3293461) (lf 3293461)))) (node (node (node (lf 4630683653) (lf 3391835) (lf 4630683653) (lf 4630683653)) (node (lf 16443220147) (lf 131955220676686) (lf 16443220147) (lf 16443220147)) (node (lf 6510223437) (lf 1044951123033391140) (lf 6510223437) (lf 6510223437)) (node (lf 1957999) (lf 936836693356052500) (lf 1957999) (lf 1957999))) (node (node (lf 3288440841) (lf 3441023) (lf 3288440841) (lf 3288440841)) (node (lf 173731159212093) (lf 1144001175227400222) (lf 173731159212093) (lf 173731159212093)) (node (lf 2023623) (lf 1098994319904112696) (lf 2023623) (lf 2023623)) (node (lf 13724918087124272316500) (lf 6789149506826970382372) (lf 13724918087124272316500) (lf 13724918087124272316500))) (node (node (lf 105014166282391) (lf 13087211560) (lf 105014166282391) (lf 105014166282391)) (node (lf 46734412128261) (lf 8265069192104676802624) (lf 46734412128261) (lf 46734412128261)) (node (lf 1843297) (lf 855771899257929736) (lf 1843297) (lf 1843297)) (node (lf 17114816751) (lf 8560118009296671146032) (lf 17114816751) (lf 17114816751))) (node (node (lf 97318390292645) (lf 123155906297886) (lf 97318390292645) (lf 97318390292645)) (node (lf 99740291179273090748661770) (lf 1044957718224109576) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040911015) (lf 1044913185854963724) (lf 16040911015) (lf 16040911015)) (lf 3326247))) (node (node (node (lf 11208302727) (lf 3178857) (lf 11208302727) (lf 11208302727)) (node (lf 1098981675118133396) (lf 16912449656) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 1008921229322191048) (lf 950356289807319082) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 17114718415) (lf 801734202898137130) (lf 17114718415) (lf 17114718415))) (node (node (lf 1243039678052057092) (lf 12885450816) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 69823350956063) (lf 1135012667535654952) (lf 69823350956063) (lf 69823350956063)) (node (lf 761931) (lf 1099000917376532542) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 8781478931584518651940) (lf 17114783987) (lf 17114783987))) (node (node (lf 1368227) (lf 954870335600754742) (lf 1368227) (lf 1368227)) (node (lf 8412670172895966150788) (lf 954875279242330188) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 106994141370981130044981282) (lf 6789149491433807593480) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 16175079617) (lf 8781695110963702595632) (lf 16175079617) (lf 16175079617))) (node (node (lf 12819243179) (lf 17046683688) (lf 12819243179) (lf 12819243179)) (node (lf 51132458639373) (lf 122607894986764) (lf 51132458639373) (lf 51132458639373)) (node (lf 131957033582820) (lf 936845484885409804) (lf 131957033582820) (lf 131957033582820)) (lf 3506487))) (node (node (node (lf 13422895238) (lf 3375473) (lf 13422895238) (lf 13422895238)) (node (lf 135802102669479) (lf 954857689606422558) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 950357389721616432) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312604388730732592) (lf 936846589766008882) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12282159251) (lf 16912769148) (lf 12282159251) (lf 12282159251)) (node (lf 1581121) (lf 1144037459110920232) (lf 1581121) (lf 1581121)) (node (lf 2056403) (lf 1071986468652433516) (lf 2056403) (lf 2056403)) (node (lf 1007731) (lf 6936804525309719674918) (lf 1007731) (lf 1007731))) (node (node (lf 88859811120682653817520134) (lf 1135017070347386952) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 99135754527527676485877828) (lf 9298239993616737894484) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1876069) (lf 6789203534629336137736) (lf 1876069) (lf 1876069)) (node (lf 3326211) (lf 8781713129760258621496) (lf 3326211) (lf 3326211))) (node (node (lf 16040583335) (lf 116560447045686) (lf 16040583335) (lf 16040583335)) (node (lf 1695823) (lf 122606285078542) (lf 1695823) (lf 1695823)) (node (lf 16040943819) (lf 1062977062656868364) (lf 16040943819) (lf 16040943819)) (lf 3178821)))) (node (node (node (node (lf 1204363) (lf 3457359) (lf 1204363) (lf 1204363)) (node (lf 11289920813158002606098) (lf 13422755912) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 62127843434573) (lf 122608298491966) (lf 62127843434573) (lf 62127843434573)) (node (lf 132507057823917) (lf 8560081961807954444302) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 113810124955787) (lf 3187075) (lf 113810124955787) (lf 113810124955787)) (node (lf 4228358187) (lf 8265060166213724373022) (lf 4228358187) (lf 4228358187)) (node (lf 103367511432038938879508502) (lf 1004403883919212594) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111830139851395719213236274) (lf 1062957274937262148) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 120957017735316) (lf 100066497314856) (lf 120957017735316) (lf 120957017735316)) (node (lf 12953526433) (lf 9298113876334496874550) (lf 12953526433) (lf 12953526433)) (node (lf 16980353229) (lf 6936615357632695353352) (lf 16980353229) (lf 16980353229)) (node (lf 16980549869) (lf 7674692304856976687146) (lf 16980549869) (lf 16980549869))) (node (node (lf 31338833158153) (lf 1144046259834699888) (lf 31338833158153) (lf 31338833158153)) (node (lf 8560262142083443769540) (lf 1004400582565707784) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15369543845) (lf 9002947931467330224136) (lf 15369543845) (lf 15369543845)) (node (lf 3473695) (lf 8560226106682844512324) (lf 3473695) (lf 3473695)))) (node (node (node (lf 13221568645) (lf 3375457) (lf 13221568645) (lf 13221568645)) (node (lf 12685090965) (lf 123159530176596) (lf 12685090965) (lf 12685090965)) (node (lf 7583965257) (lf 1004399485067329574) (lf 7583965257) (lf 7583965257)) (node (lf 69826572574799) (lf 747687708834709540) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 1225023080049508360) (lf 10940039198) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 139101174472877) (lf 116559775957032) (lf 139101174472877) (lf 139101174472877)) (node (lf 1777753) (lf 950367286131720252) (lf 1777753) (lf 1777753)) (node (lf 16980549875) (lf 8560036937906308562980) (lf 16980549875) (lf 16980549875))) (node (node (lf 8191210140627843104910) (lf 139651063988264) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 117111747322053) (lf 1008911877701107776) (lf 117111747322053) (lf 117111747322053)) (node (lf 1585320401457315920) (lf 1071944681372106760) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 17114718399) (lf 7674692308155511570480) (lf 17114718399) (lf 17114718399))) (node (node (lf 130304812884139) (lf 139648580960286) (lf 130304812884139) (lf 130304812884139)) (node (lf 15772278987) (lf 122605076070412) (lf 15772278987) (lf 15772278987)) (node (lf 1908841) (lf 101165807632396) (lf 1908841) (lf 1908841)) (lf 3260715))) (node (node (node (lf 13355835527) (lf 3178861) (lf 13355835527) (lf 13355835527)) (node (lf 34638441930791) (lf 864777994169024542) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080987069898653896) (lf 950360687853895722) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 62129856946257) (lf 1098971778305130538) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 151738241949700) (lf 13691805772) (lf 151738241949700) (lf 151738241949700)) (node (lf 69823216672799) (lf 927853678659469352) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 1062972120760156228) (lf 614427) (lf 614427)) (node (lf 16577781943) (lf 7674701308757696561188) (lf 16577781943) (lf 16577781943))) (node (node (lf 1315073083908046852) (lf 918841539252813888) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 13893181639) (lf 9371954907919625748556) (lf 13893181639) (lf 13893181639)) (node (lf 1876163) (lf 8560036922513145774088) (lf 1876163) (lf 1876163)) (node (lf 1144052859925168320) (lf 8781478939281100046386) (lf 1144052859925168320) (lf 1144052859925168320))) (node (node (lf 11879637135) (lf 13691617356) (lf 11879637135) (lf 11879637135)) (node (lf 100344827939109294114947084) (lf 122608297689100) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 131957033566408) (lf 855785088431357964) (lf 131957033566408) (lf 131957033566408)) (lf 3359035))) (node (node (node (lf 2885804043) (lf 3482023) (lf 2885804043) (lf 2885804043)) (node (lf 7010591510958326464662) (lf 1144008873956327454) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 134704470204565) (lf 846773492539424816) (lf 134704470204565) (lf 134704470204565)) (node (lf 16175194345) (lf 936849888300892216) (lf 16175194345) (lf 16175194345))) (node (node (lf 819742003734659206) (lf 17046683715) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 35738222010417) (lf 1144052852273938472) (lf 35738222010417) (lf 35738222010417)) (node (lf 2056347) (lf 87970057125896) (lf 2056347) (lf 2056347)) (node (lf 16980599019) (lf 8707691956389057855526) (lf 16980599019) (lf 16980599019))) (node (node (lf 15503515783) (lf 1008918479804039244) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485861384) (lf 9372026976508780085344) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7047258149) (lf 7010591485112017682440) (lf 7047258149) (lf 7047258149)) (node (lf 3178765) (lf 9002866895261339729980) (lf 3178765) (lf 3178765))) (node (node (lf 1071953479747289230) (lf 138550679928886) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 100948774286038799349235726) (lf 1004399483456716814) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 9224444023324234301610) (lf 738678309348737038) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3293509))))) (node (node (node (node (node (lf 155655) (lf 3457353) (lf 155655) (lf 155655)) (node (lf 4362477609) (lf 116561118134336) (lf 4362477609) (lf 4362477609)) (node (lf 114912858300559) (lf 1044957718626762766) (lf 114912858300559) (lf 114912858300559)) (node (lf 62129722662989) (lf 1044923084010487822) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13624500363) (lf 3228021) (lf 13624500363) (lf 13624500363)) (node (lf 9076653868811560468630) (lf 7600923336363444011038) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729171) (lf 950367285326413872) (lf 729171) (lf 729171)) (node (lf 16175177961) (lf 1044938478381236284) (lf 16175177961) (lf 16175177961))) (node (node (lf 221195) (lf 864780749256523806) (lf 221195) (lf 221195)) (node (lf 1441187618913452080) (lf 954875282731991116) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 8389402717) (lf 828737101985054728) (lf 8389402717) (lf 8389402717)) (node (lf 68727732084797) (lf 8560145025396877279270) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 22542605918217) (lf 1008919579315667022) (lf 22542605918217) (lf 22542605918217)) (node (lf 114912455614601) (lf 116007603634184) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852564517) (lf 8781478916191355863048) (lf 7852564517) (lf 7852564517)) (node (lf 3375377) (lf 8707800054874742849596) (lf 3375377) (lf 3375377)))) (node (node (node (lf 1089541) (lf 3473749) (lf 1089541) (lf 1089541)) (node (lf 1089971177395601554) (lf 123158993305676) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 62128917192783) (lf 950356289404665892) (lf 62128917192783) (lf 62128917192783)) (node (lf 130307497500845) (lf 8707709957593427836942) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 927828394254614662) (lf 3441021) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 8254890027) (lf 927828392710619166) (lf 8254890027) (lf 8254890027)) (node (lf 1777815) (lf 950362887816708152) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 1062977066146562152) (lf 16846315699) (lf 16846315699))) (node (node (lf 1302559) (lf 109964249595944) (lf 1302559) (lf 1302559)) (node (lf 1614019) (lf 9372026953419035902006) (lf 1614019) (lf 1614019)) (node (lf 778319) (lf 7674512142180183867400) (lf 778319) (lf 778319)) (node (lf 2089087) (lf 7674728333653995716650) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128457) (lf 11544018974) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443753096) (lf 1004407179635572744) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 7449927719) (lf 747675606019325964) (lf 7449927719) (lf 7449927719)) (node (lf 3227941) (lf 8781713156148537688168) (lf 3227941) (lf 3227941)))) (node (node (node (lf 1105927) (lf 3514795) (lf 1105927) (lf 1105927)) (node (lf 12684927125) (lf 131956428636256) (lf 12684927125) (lf 12684927125)) (node (lf 123709085573321) (lf 1004407181648838694) (lf 123709085573321) (lf 123709085573321)) (node (lf 16175194347) (lf 1062939682751217700) (lf 16175194347) (lf 16175194347))) (node (node (lf 3422724115) (lf 1409187) (lf 3422724115) (lf 3422724115)) (node (lf 16980091053) (lf 954863182198259752) (lf 16980091053) (lf 16980091053)) (node (lf 8120967257) (lf 1044957721713770556) (lf 8120967257) (lf 8120967257)) (node (lf 16443547861) (lf 6789194542823244169252) (lf 16443547861) (lf 16443547861))) (node (node (lf 15101075617) (lf 123158389948512) (lf 15101075617) (lf 15101075617)) (node (lf 125907571875973) (lf 7600977402648716738632) (lf 125907571875973) (lf 125907571875973)) (node (lf 8302034753247350751392) (lf 6936714436824497684488) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 17114833089) (lf 7674728336952530599984) (lf 17114833089) (lf 17114833089))) (node (node (lf 846773498580123812) (lf 13690830888) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 59928551710789) (lf 116009885581324) (lf 59928551710789) (lf 59928551710789)) (node (lf 66527500509225) (lf 936839987327189004) (lf 66527500509225) (lf 66527500509225)) (lf 3244337))) (node (node (node (lf 2751537159) (lf 3342701) (lf 2751537159) (lf 2751537159)) (node (lf 101717107957927) (lf 1080950779504033822) (lf 101717107957927) (lf 101717107957927)) (node (lf 1990867) (lf 950367284923760682) (lf 1990867) (lf 1990867)) (node (lf 62129722695761) (lf 1044931881311469616) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1745045) (lf 15033720928) (lf 1745045) (lf 1745045)) (node (lf 17114341567) (lf 1135019264605519912) (lf 17114341567) (lf 17114341567)) (node (lf 1810635) (lf 1062977069569114216) (lf 1810635) (lf 1810635)) (node (lf 13872496543863466033208) (lf 8707908128071660404772) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 11611185285) (lf 1144019869408149568) (lf 11611185285) (lf 11611185285)) (node (lf 15503777927) (lf 1008919574282502222) (lf 15503777927) (lf 15503777927)) (node (lf 1892515) (lf 8560054936911655288840) (lf 1892515) (lf 1892515)) (node (lf 3219847) (lf 7010609525898806263864) (lf 3219847) (lf 3219847))) (node (node (lf 12819194023) (lf 1409144) (lf 12819194023) (lf 12819194023)) (node (lf 130306960629957) (lf 127557509644300) (lf 130306960629957) (lf 130306960629957)) (node (lf 7449960491) (lf 1062952873400696844) (lf 7449960491) (lf 7449960491)) (lf 3350935)))) (node (node (node (node (lf 1204357) (lf 3391821) (lf 1204357) (lf 1204357)) (node (lf 1369155863667154984) (lf 138551351017536) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 8191291231262545068174) (lf 1062972117538930708) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 13429788191944845590604) (lf 7010501416418004992014) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 1207006482449645572) (lf 3375481) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 66524279136297) (lf 9298023791147809767454) (lf 66524279136297) (lf 66524279136297)) (node (lf 680007) (lf 1062965522348212272) (lf 680007) (lf 680007)) (node (lf 16175177905) (lf 936853186835775550) (lf 16175177905) (lf 16175177905))) (node (node (lf 10671579283) (lf 954870333990141982) (lf 10671579283) (lf 10671579283)) (node (lf 12953575601) (lf 1144046258291196016) (lf 12953575601) (lf 12953575601)) (node (lf 15101305045) (lf 1071931485486940168) (lf 15101305045) (lf 15101305045)) (node (lf 14020088513050675347548) (lf 8707908129171172032550) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 57727649128487) (lf 1135023667417153620) (lf 57727649128487) (lf 57727649128487)) (node (lf 128107668906181) (lf 1004392885984198664) (lf 128107668906181) (lf 128107668906181)) (node (lf 15638241477) (lf 8707709954294892953608) (lf 15638241477) (lf 15638241477)) (node (lf 3195157) (lf 9003056046445689634876) (lf 3195157) (lf 3195157)))) (node (node (node (lf 2483134469) (lf 3473751) (lf 2483134469) (lf 2483134469)) (node (lf 16443187379) (lf 139651667968076) (lf 16443187379) (lf 16443187379)) (node (lf 62127843418185) (lf 1004407181514620964) (lf 62127843418185) (lf 62127843418185)) (node (lf 8855504637150434525356) (lf 8781587005880947834894) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3288457225) (lf 3359103) (lf 3288457225) (lf 3288457225)) (node (lf 11585104751532353863706) (lf 1008893186003435550) (lf 11585104751532353863706) (lf 11585104751532353863706)) (node (lf 1827015) (lf 1044957721445335096) (lf 1827015) (lf 1827015)) (node (lf 66528306159701) (lf 1099009161700474990) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10551960982613777367054) (lf 123156241842216) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 46734412161093) (lf 8265060184905422045248) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827023) (lf 792721504474628104) (lf 1827023) (lf 1827023)) (node (lf 14093884494345342271550) (lf 7674647272159237783600) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 11611234443) (lf 112160789856286) (lf 11611234443) (lf 11611234443)) (node (lf 5167996939) (lf 936823495659749384) (lf 5167996939) (lf 5167996939)) (node (lf 15638257863) (lf 846754799297871884) (lf 15638257863) (lf 15638257863)) (lf 3162407))) (node (node (node (lf 2617434119) (lf 3228003) (lf 2617434119) (lf 2617434119)) (node (lf 846777896962130068) (lf 16107110512) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 132505178579145) (lf 1062972118746890278) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 1044926383753330726) (lf 16175194319) (lf 16175194319))) (node (node (lf 7748434236364146507923) (lf 13087719478) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8523358271) (lf 954868679756480552) (lf 8523358271) (lf 8523358271)) (node (lf 15101272265) (lf 1044957721847988286) (lf 15101272265) (lf 15101272265)) (node (lf 8121147495) (lf 7674674287159932289060) (lf 8121147495) (lf 8121147495))) (node (node (lf 352291) (lf 139651064365182) (lf 352291) (lf 352291)) (node (lf 7822338331541218279556) (lf 1144024264971583560) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 876647) (lf 8781388844198808289288) (lf 876647) (lf 876647)) (node (lf 16980517089) (lf 8781587024572645507120) (lf 16980517089) (lf 16980517089))) (node (node (lf 1062952877763674276) (lf 16107044904) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 44535388872717) (lf 116010422517772) (lf 44535388872717) (lf 44535388872717)) (node (lf 132506789404873) (lf 828759092217905164) (lf 132506789404873) (lf 132506789404873)) (lf 3359031))) (node (node (node (lf 109960357789828) (lf 3285391) (lf 109960357789828) (lf 109960357789828)) (node (lf 105015777091735) (lf 819749700785061918) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327672045589) (lf 1062965521945559082) (lf 64327672045589) (lf 64327672045589)) (node (lf 13577312605488510992464) (lf 828760198708920370) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 2080563207) (lf 16107724912) (lf 2080563207) (lf 2080563207)) (node (lf 140200551833759) (lf 1144030862041055272) (lf 140200551833759) (lf 140200551833759)) (node (lf 2056415) (lf 1099005866588143720) (lf 2056415) (lf 2056415)) (node (lf 8523849851) (lf 6789194543922755797030) (lf 8523849851) (lf 8523849851))) (node (node (lf 10846928731713944436742) (lf 1008916280780783688) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 44535120437257) (lf 1144027563506466894) (lf 44535120437257) (lf 44535120437257)) (node (lf 1990819) (lf 7231916385199915925512) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8560226100085774745656) (lf 3285391) (lf 3285391))) (node (node (lf 16040583339) (lf 109963377180726) (lf 16040583339) (lf 16040583339)) (node (lf 1062970472298815690) (lf 130856849883148) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 15906726091) (lf 1044949469739221004) (lf 15906726091) (lf 15906726091)) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3359055) (lf 1204359) (lf 1204359)) (node (lf 132504104607917) (lf 116561655005256) (lf 132504104607917) (lf 132504104607917)) (node (lf 1712209) (lf 122607358967856) (lf 1712209) (lf 1712209)) (node (lf 139104127639725) (lf 6789194530728616263694) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 5301723143) (lf 3473785) (lf 5301723143) (lf 5301723143)) (node (lf 12953526455) (lf 900806794946347038) (lf 12953526455) (lf 12953526455)) (node (lf 974919) (lf 1098994319367241776) (lf 974919) (lf 974919)) (node (lf 16174948529) (lf 1098982773421408318) (lf 16174948529) (lf 16174948529))) (node (node (lf 12684894357) (lf 1134996726899245086) (lf 12684894357) (lf 12684894357)) (node (lf 12953559201) (lf 8265060179407863906358) (lf 12953559201) (lf 12953559201)) (node (lf 14832804045) (lf 6272532570977943535624) (lf 14832804045) (lf 14832804045)) (node (lf 14020088509751603462204) (lf 8707664936990316838954) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 31339370061861) (lf 1144037463741677664) (lf 31339370061861) (lf 31339370061861)) (node (lf 119311039013001) (lf 950356287525617672) (lf 119311039013001) (lf 119311039013001)) (node (lf 15906676901) (lf 8560226073697495678984) (lf 15906676901) (lf 15906676901)) (node (lf 3359007) (lf 8560226103384309628990) (lf 3359007) (lf 3359007)))) (node (node (node (lf 4630814725) (lf 3440987) (lf 4630814725) (lf 4630814725)) (node (lf 12013838485) (lf 13825409102) (lf 12013838485) (lf 12013838485)) (node (lf 7583965261) (lf 1044957720103157796) (lf 7583965261) (lf 7583965261)) (node (lf 69826572574827) (lf 7674638249566820237332) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 5435924489) (lf 3473791) (lf 5435924489) (lf 5435924489)) (node (lf 12953559213) (lf 9372080983420424912926) (lf 12953559213) (lf 12953559213)) (node (lf 1630359) (lf 1099000916973879352) (lf 1630359) (lf 1630359)) (node (lf 13724936101522781798484) (lf 6936723459416915230756) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 105014166282383) (lf 138549404860456) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681079912863791333380) (lf 927847084408291392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 12986944728738600517712) (lf 882793497022201864) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 17114816703) (lf 8707691961886615994416) (lf 17114816703) (lf 17114816703))) (node (node (lf 130304007577771) (lf 131951999451166) (lf 130304007577771) (lf 130304007577771)) (node (lf 13893214411) (lf 1062972116733624328) (lf 13893214411) (lf 13893214411)) (node (lf 16577781927) (lf 1071934784021839884) (lf 16577781927) (lf 16577781927)) (lf 3162411))) (node (node (node (lf 13355786375) (lf 3211625) (lf 13355786375) (lf 13355786375)) (node (lf 1098981675520786580) (lf 17046683768) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1080978823360118984) (lf 1004399485335765034) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 9372026984762366017742) (lf 846770199171924010) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 151738241949714) (lf 13087801408) (lf 151738241949714) (lf 151738241949714)) (node (lf 4228309023) (lf 1144019866924613672) (lf 4228309023) (lf 4228309023)) (node (lf 1007709) (lf 950373883738456132) (lf 1007709) (lf 1007709)) (node (lf 16577880247) (lf 7674692301558441803812) (lf 16577880247) (lf 16577880247))) (node (node (lf 1400995) (lf 1008913531129298998) (lf 1400995) (lf 1400995)) (node (lf 1630279) (lf 9371900864724097204300) (lf 1630279) (lf 1630279)) (node (lf 1892581) (lf 6936723444023752441864) (lf 1892581) (lf 1892581)) (node (lf 139654890127584) (lf 8781713125362212110384) (lf 139654890127584) (lf 139654890127584))) (node (node (lf 11879669903) (lf 12215222326) (lf 11879669903) (lf 11879669903)) (node (lf 59928551661581) (lf 116011093688332) (lf 59928551661581) (lf 59928551661581)) (node (lf 1080992019110461640) (lf 936846584397053964) (lf 1080992019110461640) (lf 1080992019110461640)) (lf 3178809))) (node (node (node (lf 13422895236) (lf 3408241) (lf 13422895236) (lf 13422895236)) (node (lf 105015642841239) (lf 1080958479173025822) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726248130400632852) (lf 1004400585250062384) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 1098976176351641650) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 16913031292) (lf 10671546503) (lf 10671546503)) (node (lf 35738356260921) (lf 131949449314344) (lf 35738356260921) (lf 35738356260921)) (node (lf 1728667) (lf 1099008059235991635) (lf 1728667) (lf 1728667)) (node (lf 1007723) (lf 7010591501604692099110) (lf 1007723) (lf 1007723))) (node (node (lf 10847144912192639614982) (lf 1144024269602144328) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 99135164195684672269221896) (lf 9372026969911710318676) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7315726437) (lf 7674647250169005228040) (lf 7315726437) (lf 7315726437)) (node (lf 3350935) (lf 7231979464182001549372) (lf 3350935) (lf 3350935))) (node (node (lf 16040386703) (lf 123157516910646) (lf 16040386703) (lf 16040386703)) (node (lf 44535523139655) (lf 1004392886386851854) (lf 44535523139655) (lf 44535523139655)) (node (lf 16040943787) (lf 1071984262045827084) (lf 16040943787) (lf 16040943787)) (lf 3195205)))) (node (node (node (node (lf 1335435) (lf 3539279) (lf 1335435) (lf 1335435)) (node (lf 12282388627) (lf 138551887888456) (lf 12282388627) (lf 12282388627)) (node (lf 5436465229) (lf 127558315409512) (lf 5436465229) (lf 5436465229)) (node (lf 139104396091597) (lf 7674647253467540111374) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13892706443) (lf 3219847) (lf 13892706443) (lf 13892706443)) (node (lf 4228358171) (lf 8855355976573503766558) (lf 4228358171) (lf 4228358171)) (node (lf 1777875) (lf 1004407182454145074) (lf 1777875) (lf 1777875)) (node (lf 16577896691) (lf 1044949473497514064) (lf 16577896691) (lf 16577896691))) (node (node (lf 990895282853200020) (lf 107214597963816) (lf 990895282853200020) (lf 990895282853200020)) (node (lf 12953460897) (lf 1008906380142968886) (lf 12953460897) (lf 12953460897)) (node (lf 1810637) (lf 7010402333927667777544) (lf 1810637) (lf 1810637)) (node (lf 16980484317) (lf 8560136020396645777450) (lf 16980484317) (lf 16980484317))) (node (node (lf 57728185999397) (lf 138551552344184) (lf 57728185999397) (lf 57728185999397)) (node (lf 7969930299079227113608) (lf 950360685572194312) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892455) (lf 8707908112678497615880) (lf 1892455) (lf 1892455)) (node (lf 3490079) (lf 9003074065242245660740) (lf 3490079) (lf 3490079)))) (node (node (node (lf 11074183301) (lf 3408225) (lf 11074183301) (lf 11074183301)) (node (lf 16443220153) (lf 131955623329876) (lf 16443220153) (lf 16443220153)) (node (lf 7584096337) (lf 1004400584578973734) (lf 7584096337) (lf 7584096337)) (node (lf 13503584177088541573222) (lf 792723705108496420) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 1225023082331226124) (lf 13087522846) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 16980123837) (lf 131952938975272) (lf 16980123837) (lf 16980123837)) (node (lf 6510288981) (lf 936852082156765244) (lf 6510288981) (lf 6510288981)) (node (lf 16443662549) (lf 8707610890496253411364) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140627843072142) (lf 107214598930486) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 125907840344261) (lf 9371954901322555981888) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305041) (lf 6125057697579801018376) (lf 15101305041) (lf 15101305041)) (node (lf 140204578889919) (lf 8707709976285125509168) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 103915728511141) (lf 1409064) (lf 103915728511141) (lf 103915728511141)) (node (lf 13893197963) (lf 122605478772748) (lf 13893197963) (lf 13893197963)) (node (lf 66528037642341) (lf 103364830920716) (lf 66528037642341) (lf 66528037642341)) (lf 3309867))) (node (node (node (lf 11208417415) (lf 3195245) (lf 11208417415) (lf 11208417415)) (node (lf 34638307680295) (lf 918821190502776862) (lf 34638307680295) (lf 34638307680295)) (node (lf 696403) (lf 1004403883382341674) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 828759099197292592) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 1220755) (lf 13825761358) (lf 1220755) (lf 1220755)) (node (lf 12953575607) (lf 954875276826345512) (lf 12953575607) (lf 12953575607)) (node (lf 1007643) (lf 1098994320709419076) (lf 1007643) (lf 1007643)) (node (lf 1144050111280365750) (lf 8560145024297365651492) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 1315106069458231330) (lf 954870336271843392) (lf 1315106069458231330) (lf 1315106069458231330)) (node (lf 15503794375) (lf 9372026965513663807564) (lf 15503794375) (lf 15503794375)) (node (lf 1876131) (lf 8707610875103090622472) (lf 1876131) (lf 1876131)) (node (lf 139654084690112) (lf 8707709977384637136946) (lf 139654084690112) (lf 139654084690112))) (node (node (lf 16040468647) (lf 13825835086) (lf 16040468647) (lf 16040468647)) (node (lf 100344827939109294114897932) (lf 116011630624780) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1925227) (lf 936849882931986444) (lf 1925227) (lf 1925227)) (lf 3391803))) (node (node (node (lf 5033287691) (lf 3506545) (lf 5033287691) (lf 5033287691)) (node (lf 9076653869361651925158) (lf 7084369466302363254814) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 9003002018649834406084) (lf 950362887279837232) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507192074449) (lf 1062950677867495480) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1269787) (lf 17047249022) (lf 1269787) (lf 1269787)) (node (lf 11806208975238779568176) (lf 927841590339813430) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 9224371956932425629850) (lf 738665108095467528) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 17114816755) (lf 8781478932684030279718) (lf 17114816755) (lf 17114816755))) (node (node (lf 127005875298439) (lf 1080976073842098252) (lf 127005875298439) (lf 127005875298439)) (node (lf 114912455614661) (lf 1135030259722158176) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852630117) (lf 7231952413996934955016) (lf 7852630117) (lf 7852630117)) (node (lf 3195149) (lf 7674728343549600366652) (lf 3195149) (lf 3195149))) (node (node (lf 1071961176731369614) (lf 139650191573046) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 100949364644900102929465358) (lf 950357387439915022) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1941613) (lf 792721504877281294) (lf 1941613) (lf 1941613)) (lf 3342661))))))
set_option maxRecDepth 524288 in
private def p30122 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x34346ca832300620f5c561833706d22ae43b788630c2219643348fab1b2e16ac2eb4ab99b2a0c8c68680311b320f5c35a8d9d0afe0c3c6b880d91b160bf4385885f02d22ae469382371aee1a6c561833706d20fb444486b305361b846c88d391b2e176418885b11596062c6ad4ac38d6a367406c8d8b1b321c2c2bf830f1ae21fe43b588610f2b1e543084abf90de222255cc3d700620c8c385857f08e20ad419d90070fc5217e35a8d9d200207146ca803f1a4e11c480e47fba022349a3fac1f51b211e5632c86691f56403c6cb478f910e1dac3f182b48463182c107903910bd07161878d7101b2362c17e86b51b3a054c0b585910b2e365c6cc8669034a1c2c55f8ab90ea22b0a06cc2311aee091c69386b51b3a054c686802d038a40046ca83230b0a11c406c833b0f1e0f5c6cc85970be205ac00681b28f1f34340e290011b2a1ad46ce82471a4e00b423882311aee031c6b2879500f6091c69382311aee031c35a8d9d0d36054411d8d810f6e1f240d6821d0fea179c12d8d911b3607d46ad40d9818e1fec3b7879301b107161238d27005a08c46bb80c70d6a367434d81510476360418781b9038a059c0b48d651b32179403d857f035a1edc3dd87650ed61e3442e87cd043a1fd412d8d911ab61e3c1e183d71b2a0c9c1aa846b01b11e3e6cc860d03ea3eaa35ac78f0d693fde0f68ff6a073227c3e2478f8f1e08e46bb9037861e35c414d8d9103da3fe23c7c2490f1e362a81ac5550f62227c42650338eca1edc0d650319b36219e0fc8d228eef1ddc433502f913a1eba807c5ab0ba940360b9804b1a45402e1e1808e8f671dac3d948538aaa1ddc42950038c562aee2f685ef09fd05fe2b9802502fe15cc01286dd01f60a121f9c7b1113e1ee2187c30f15760c3c1f987f5853a0aa46bb82311b151e563b2878d01b50fce0e98d64861f0c3c6ce86b50f2a36441878d9d05360fca3cac30f1b3a09246c581d50f1f359411c900c8d6b09246c543f3847235da187cd5b07e6349c80790031b021aac3fa825d1b221ad46cb90011b2a11c480e868b061e08623b9d01f0ef91ad680786b51aee400c6c0825d1b2208c46c5814d0b46064c3b987050e1636642cb868f0c5a177c2f88d6503c2348c03e8ff50f621d9c3dc81ac8ee7400c6c081930b461b842bc83f31a4e1e3c2e6836920461ae444187650f5e400c6c086e10af20fcc69381930b461e3c2e6836920461ae444587730f2a402a816c327008616741a8502b83c2348a805d00307e6402c69350298e7a1d7a811c46b08e2365442ac327008616741a9478fa0060fcc693885510ae1d943b387af0f1e402e686802d1b02064c2d1814d01a6001c0b947f59ab60fcc693900f200636048008d950646161401a84712016365c37085a30326408c35c870520521ebc3b287f510aa0cec2e483c30cb218243188d98a05336040c985a3204f05340b850258ee61e52811c1930b46053444187650f5e05c2805c3f31a4e403c8008d9508e21aac805901d9a1a36545d68d9907da0f5c583851b0909402e80790011b2a164435a8d7702a605ac6868693001a161480e8d6500f6402c1e1862f204315842ea501f913a1eda80ec5f103651ad60a683f31a4e403c8018d81018e1a6c12d821d0f921d943fa8883200236541918585006a11c435a83390dc20da46cb86930bb50fce8078153007e0fcc6cc859702d5406e1508d649577076c6c843f39a1a0fcc6b2803f201e40042ff900f02a636541f683d702d6403c8018d810b22365c55d819303a6356a1f9d011048e362a1f6c3f309ce0fb280bcfdd0245403e8078d950b3a07046cc81bf1b1634340da8d6502ce40441508d77047236742bf8d9d0e16349c016807b0bca2eb480b90198c1e023c432878590761e1280bc32707860d441aa9015899a404e28d8482a02308dc806500f9a1a06d46b2807b038236640df8d8b0b020f5c805900d854235da805c031064608dc11c8d271b3a11c4047833b20131e04803c88d0ff1401603d808ea00708ac11d8d771b160a8414d8d6503aa3642800c153008616740b54fff90c23ff644687a69ff7160c0198164909f1dac42785549ff334347fbc0ab1a4518ce28784cb0a8d18c631885590c653fd60a7804b02e53fbe3c38b4b91621e5a5a3cfef168e2d2420f8b4a968f10dc2158b469fe70a4414689c09fe30a3c4f64fef887a10c42128b529fdb0b040b380e304ad3fae350858d0d913fa61828807912622543f645dd90fa201a2edc5dd0aae176a7f3c52d08c6132c25d4fe5831e060c6a64fe38a5a110c1db840e9fc3042409c4fcd8a5e3f327efc38f070212ea5edcbdb17ba12ea1d3c4bb09fe1a8c2b987010dbd0446088802487430e9c25183a08beb0c9c23e859906a917ce2fa85f309fd3f76085810d00493f6e41f8fd9914a208a7ebc11101113f56452883e9fa70efc20a473f8a6212ec39f84fe892b126c24a872a9fa314bc1ae83b70882103a7e7c52d088e3f361ae84129f970d742968447081d3f266a98d69032635ca7e3c521058e04927e2c52b020a1bcc0968fc38e563f063cf884711713efe2f2860a9f7b03cc08781409f7716342e94fb98c2e18942b94fb785a23eb27dac6610cba3e2a7d9c525097e140c29c4fb1821204ea7d7c505086a14ea7d6c0f102553eae6cd8d990cbe35c27d4c14b02c1) (ReplayFast.packedGroup 6 0x352c0a5822f1b3a161c1168d27006605943d5883b0ffa1ea443787930f4e22343c088610452362c0278159175a2ec468688591ab61fec0c48d970f921e54113800f0046030c06680db08d611c46ca83550b1e0d4c7ef87918b5a15ca1aac5590f220f0c1aa4795804e352c1178d9d0b0e08b46938033175a2ec4134826b0bb60da47ef879490b3013c0ed81d31b220a746b247fb845a349c11480271a96052c1178d9d0b0e00cc0b287a3113a1ebc02787fb10b2169c0ec8d9a90b3009c6a5814b03ae40323fdcd0d0f6e1ebc6c580271a96052c6b2807b035a153c14e8ff5205636423c8c5df004e352c2c3808f00f635942f887908feb196c42f47e3809e088418d82988fa30d8401247c9804e352c2c386590d021a2c6cd8d990e16217a027c159004e352c0a58bad176235c402781830336356c6cb82670b62060400b805f044e08b4117855b0d4a349c6ce80330b0e05943d585d910760da47ef87fd0f2b36543bfc32308e20ce22dac017044d013e6b8804f04ce05642da87e3002e016c1138d230452156c6c5877f0f4622743db87951aca079c3e88d910ff61f222dacd71009e009c6a5814b0b6a16c46cd8d970fa208a4331857d1aca057c6c587c90f46364444e81f30f6e348c3cac07d0f291f8e027826702b206023e8cd971ae2013c0f581e71b36364433182291b161f263bf82f90f4a40e41074795804e352c0a581ad0bce0a743fa8d9a809f013c44e87a30eff009c6a581bd045e3672237c0271a960a960178d0c837b052c2c3815e809f356c144821b02b2009c6a5814b0f5e1edc1168229045e349c6c58d9d006605743d3888d10c206f46b282a7053a0a946c8877f009e1c1423785e99b36154e2d385e70f9111be18686790e7a1d62027c0271a96052c019815d0f5221bc4448587175e2eac3ca81ad0a9e154c2f4817102e61acc35b804f0da211bc13084e10fa2229441a479580f634323bfc0271a96161c0a58d990e1617943ca8866837b009c6a5814b1b1600cc0ae87a7111a21842c381bd0bee17c43bf8866837b009c6a5814b1ae2362c019815d0f4e22343f187810f4a227c3e28d0d0156348c04181b310b207440f88d911b360be42d3820f02e6198c0028d970b1606f2433cd991b363eac42fc5e10c1521667fb8d70837b009c6a5803303da06cc6c881bd1a1a362c17c82b5011e083c38283c30cb218aa2bac7a3004e352c0178d91029615d46ad816502ba160c0c18d991ae2070c42bc29d1b151fee32c85d48fc3133425d45758f46009c6a5802f1b221f846cb82a91aee16c40aa80271a96052c0b285750b06161c2c48d991b3a365435083270ae618542ea47e18f46009c6a5802f029615f40b2406180c206022fac0410be91f3644688588f93053c3d787b702e61f0e00281ac8f2b06b403e88668f233664385860e8f1f0a746c847838bce366a3bfc70b1b311d8e3b180088d6b1dec0258d910d6a05ca3bec14d02e205cc12f804b1b2207b469146b58b4e1ad23bdc14d04ba05c40b785a70096366c0f88d228ef3168433185c88edf2234430476b910a227c42b476586461614238833a81b30f9c1f084fe804f03646c580271b0208ac6bb82a1206e3592386c89d0f911ad60f78d9a8b9b13e41f7454d8d6e036c812888a861f1f3444687ba838b0a6c6c8402781b2362c35a8d9d061e35c414482fd1a1a1e3c013854b0a9a15e42c28d971b2a010c80081bb1aca01ec0d687b70eca1df43c687e10ff6343403d85971b1636741878d7101a200b412982b5011e0a7438280ab0786364469c8d230e1a1a1c31540278f1e1ad46ce830f1ae207142e68d970d0e2eb41878d710d6a36740e2803f1a4e010c6ca84710b9a365c01387050f1e165c3b5818b0ece356a3b5c03f0086059c55e86310a2e12122e6c1a50dc2059c56041c581b2362c3c781c50376359480885cc8ecf16c42ea45cd9a1a1e3c0e281bb1aca01ec0a7859701b2362c35a8d9d004e1c141878d7105fa0a246938253005a0a741528d910b9a06b43db87650efa1e343e1808f078602ac69c8d230e1a18ac32c8687041e06946cb470d9a1a349c0168153175a2ec42b5870d08d611c41aa8d948e1b15ac2b481370622036c0618227029209dc13c85150a86405c383c05d097517366c88d0d1a4e00b406c8d8b00f61ad46ce80270e1a1c1c382878f0b2e17fc5d78bab0a9e177c2f385e91b36138433c873d106620d4315877b0ef20f0c43a88b3011e1cb43bf87810ece1dac42b879101ba0c3c6b890230d620da45c1866f034a1732013c78f0b2e34341878d7101b2362c17e86b51b3a1e5401381c5037608dc6b28d27029e01ec01682b50fc21f8c3f287650ed61dbc3db88870f0606b4047855307861adc23584711b2a1ae61938354804f1e3c1878d7101b2362c17e86b51b3a009c021803f1b2a349c1918471056a1f8c3b587f9110e0ce435c83690dc2365c34385da8f2b0a2406c86b51aee1e540e2803f04a51e563c780d91b1606ec80d478f9572010c193830f1ae203646c582fd0d6a36746cc870b10be05a42bf879507860d54816846b099a407411b8d770d361e3c35b501d975a404a3cac30f1ae203646c582fd0d6a36746cc870b10be05a42bf82b50fca1dbc43187949587218c3b787e505692ae61878d7101b2362c35a8d9d1b321c2c42f81690afe)) (q (ReplayFast.packedGroup 6 0x419e0c38d68a0cb1fa41824fc99de606a47e4506388923f32451c61f0a3a1c92319c52b0c6509fe13f88a2a0c319547e7505f910a1faa82ec2db1f8714a47e1501ba08a1b9a445c529111503a6074901aa0b714643925059876e13fa82bc4fb07e141563268760a073149428386ef2071208e285882284ff2294448427d84fa12e413f48238dde1b3422f84c30d62208a812d0250dc53f0e7e1812aa0a7117c3588476a0a31b14241504f85660c02826c6cd059e222a825c12b0bd317a418250498b720c0a411c477104620a44528847112222cc45586e30e52411e32d870ea08b3f6444850438d9a1eda3c7c525098e141c3c7501588c64052820c2e706411f7e45287de8f9f22c43e7503f9706223a415c8b11056127236cc6d50db215ca444c2d111123eaa809c46320252af626f8abc91131e5c15988888fe31fcc3f8503d916e207643e881c9acb14ac16e8d64a077149436886f305b240e63958bab0a7140de2e086091f1540ce26490318b821ba2815c52d028a40aa170c10905c140ae07c82eb1f61409624b837aa0471bbc55e4fc18a521b4c16c872a9acb1bbc7e08fac908b1fa43f788b1108e1e5c4228d6502551e863f987a08fa722543e9501d8a2a3fda7e0cfc11579406e07080248c6718cc09550118fd21fbc45888470f2e211409584d90a7116e62dc88aea01b14c41748fb097632ec43cb4bad8e021bfc2b9479f8f3e2eb41814ff988c6145c2414ff788c6120a7eac33d08fd3eae07888569b3b39ec17e8e629b37118c23f4d99908e211203bc2b3060d01d603a800b00ed36563f48d5a9aef18d43394d65891a14e26adc2b30605352e32886530ae5349e41f88a51146348e37882b30e251e9e29487a6976322c441e42e18a660b8407c813a8f4f14e441e88b10f2e22bc3d34baf908a2eb642387ee8f5f1ebc4114bab907a2e0e45888ae958320f47d94abd8a521b4c16e872a957301b41d1488b8e5622bc444c8b10fd20c02443c35d0749221645288a290af14ac166810502552096414884711561c4a3f1c823114a200a3e5c89510491f0e22f84bf08ee3f6c7d947b78a521bbc2a9872b11461ebe45288b28f4f04ac24d872a8f1f1c4c29c87839faa228a3bec6f10e251dee423879e8d6b211442388988c670c042f4c7970b7322c43f445538dde1c4a2a5c52d0c65058601b816088df133428d8480854b145c19e848080c305542dc8060838b06c42b941718e1a1e8a0b2c58b0ba9030e2c685d4809f0594001cd91009e35dc1548d65018607a40018ff91ae1058e2c78fdf0bb1030e0b28d91009e35dc1548d65000635c40138d4b0296356c12f818302c6348c0f88d9b0b4e030c0b84163800635c40138d4b1ab6060c0278d7702ca364412f814b0096030c0b7400382ca36440278d77004e352c0a581c51b3a161c34d82a9053635946c581d703a607646918d5b1b36012c12f85a702ee1ebc3d8889d113e1e8c3e5821d0006031c0b18d27030a08f46c041c582ca36440278d77038a227c3d282a91aca074c6ad829b1b1608fc6c080271a96061423741c58f620a946c0823f03890a960b28d91009e35dc3f182a4838b362c0278d7702ca0712152c2a91ac9059615281651ac90a9615280271a9607540f38d710306356a0b2c2a5004e352c0a58165111a1eec3c18d710306356c0fa81f310ad05962a587a7004e352c0a581648a970a940278d77004e352c2c38d9d0542362c2a98d71032e152a2a9c2a5004e352c0ed8d5b030a152e11f8d80854b009c6a5814b054a356c0f381f503e635946cd8d230ffa1eec44687a708dd0a961528d65004e352c237854b0f46348c44e81f90bd10a960278d7703de366c2d3877d018722143d7404f804e352c0a5804f1b02030c6b881970f1e1e8c44e87af054a356c3bd8d910aa635940f686b51a45154e3bd8d91054a356c3c787a3113a013c6c080271a96030c6b881970aa6152c818477b854a356c3c787a3113a1edc3d7804f1b02009c6a580c31ae2065c0a5825d0ef605c40b78d650a9e1f0a152c78f0f4622743db80271a96030c6b8814b1a1a02ac69181f703d2366c6b285e705491e3e0278d81004e352c0618d71032e11ba3c1c1e30f06009c6a5814b03c21e3a152c07b0359030e061804f1b02009c6a581851ab6067c6cb82a50ff636622dac1590d4a09ec2da81808187030c4df4885913a1e8c23747fb8d161d9e2c587668f731a3c3b042a5804e352c2c1804f1b02052c0c28d5b03ba348c0e98d650bca01f40d687bb111a1e9c0b2c2a502c91e3e42f8d228187030c0278d81004e352c0a5878f0ff635923c7c04f1b02009c6a5878f0f72356a3c7cd8b03b61e3a42bcd9b1a461ff62f3885e88df009c6a5814b08dd030e42b8d5b0ffa35940ed80c290af1ff46b2804f1b02009c6a587b9830a215c0f08d230a97012c0a5854b02e615242a7815f0f92217a2a5c14b0f5e1ec444e889f0f461ee40af854b10bd215e6c880c310ad11be237815c8187009c6a5814b038636640618d0c90cf016425d47e590de1f9242fc07d035921663c9886f0f511ff60278d81004e352c0a587fb836e36646868583005e05943d1889d0f5e1f8e0138d4b03a607546ad8d91030a1dea3e4d01f0f451e5641d87fc8aeb40bc3d1435582960592066c35f0749030e2f2807b206615d2027c7e3004e) (ReplayFast.packedGroup 6 0x44640944fe386ca028c7f151478b320d328a2c7a11135450e1ae840c87bb136c1ee5141905e2014452513f915644f66cc853aa27713ec1f751398b320d4a89bc099025944d628184bf085a0cbc86150c5a18a11da899c3530b2a0fba898c1410143026c0508024a25f171c83c512d888a0edc866487d86b221f2895d0fd0e4944a603585c72049449e2e389bea24b10040578672a24704a46bbc091015e35dc20a5121876e105288fc59d0d71447674f8e4d0312390a7f5c24f1fd6095a88dc81d1085446624c83fca22f0b5c08290a8a22b10041ff8499222713740945111865a1aac6cd413b85de04ea887d01b08ed443604c885aa21711cc884d0950e1d441e28a8120a1bb112486e510588a614542678546a2070424880c0f905d604ea87fc80506ed43f627c83f0a1f71b6c1778740a0f7041483d50f980a201ba878c6ef0d9a43c243ec09910f943de40e879ca1eb10243a050f389361b9a878c63d0e5143be1dc8572a1db1b5c11086a8957b136c394489796962e0c55e8896a1d7132c828449d893a17741bd50e98d9a216a873c5730c8b0ef4322840ca1cb1bbc871c6cd0e51438601c806e9f7716347dd85630d9142c61be87e38fc611ca07ac0f52161437e37985f38d9a1caa205c5f308160f0286ec35d081d436e2669050a1b30b1439250d7865e432286ac3bb07d540e63669038a1a70d641fe50d1807a0d3a867c5930c59220607d8880a19b193c20850cb8de61ca2864c5030d623ecc7edcfdb08e5431e5d58538a18b3f6441f853890270cbc23a83d91026209a861c4751fb220fc29b50c1906222e285fc0e70d9142f60798024a1771b3485cc6ef0e5542de3048670a16b129c7f050b385ae04aa858c21f019d42be2cc8350a14b0edc206507b8de60b5c7e1503b89ba0ff2808c57d1f513fee28186b11fe314dc7ed84769fcb1214816825682e305c410e4fc58b1e0d42452c8a50dc53ebe3b1878c91631ad429e48a5892e0dd244fcb4b107a14f244ec3ab07f5225640b83fa912700e401e8480911b015c25d488181ea009243ec52721490d0e231834290e714947d7486f8a4a4042422c525108921a6082907a8c5f130431747c38a061f0a42fc4c72075216e16d8fc482c316240b047f58aee1fd2428c14d10bd21361488ff0909706347f2484782963fea096c52b025905be0a6816e8a7b149429e421d82a208720b9c14d02e505de0a68176835b053c0d6433786460cda19cc32306710cee191833a88f3117c23c415f8296057a1fec52707f911de22f847688e7117c239453b8a4a14ea395c5290e5504c62958130825314ac094412f8a5604ba396c5290e591ca629487288e6314a439844038a4e100a200c52708010fee29383fa87ff149c1ff415d82960572418c8471061202642388088ed322343b44833913e20ca3fbc89f0fed1e9644f87a4902721f4409480b912a202a417c89511251a76452869c905b2294416480f914a203a3f3c8b1105d1f7645887dc8eeb1f9c3ba483b8fce21ca41cc7e710b51ffe3f387fe876b20ec1da479390de1e4a2aac89d0aa91d8e44e8762906f2274434469d91021a722aac84b0aa920d64288554906721342aa44e1906e1382418c83909c120be41984e0905b20d4270449d905e1272406c8310939202e416849c876b202c1da4775901a0ed2004c77500111db63b680088ed31da400450ad8d9a4176379810520b942ae2d18175829a05d2854c0f1025714ac09545378a4a14da7eac4cd0a2e3f52397c5290e5d3ede2958fb6a01b050c806446f88c611ba2dac5b70b691d9601a87648ffb053c3fe4fe18a663f827e9c52f1fa50d36193834c86a70c9c1a946a988ce1aa2067c469019d05ae0a9816a830305540c045478a5a151a242c46309091206231848087830cac1e0434f864e0d3a1a8c32706a1103e297840e8367055c0d944118a5e1042206c52f0819104e2978412882b14bc20a47418a621d02113c159044d04fe299813e9f6314cc7d841398a6604e209dc533027504f6299813ca12f133c84b42e182860b827dec5331f7918be218862ea14f03e417581418a660502852c12909ba0ff2851c3ab07b142861db83eea07f40fc373448388c6120a84fc58d0d9242762b185d48907146c35580e70905414628d846301ce414284dc5ad0bb14266297835d0975425e2968511089a151a3fcc20b0ce51dbe3b787f8902b211c40a50958fe622aa849c5910bad14e62928538a1230a3c36886e6a11f144422183e885ff201c17f508d8b720c12845c48d0f2d42263f483028dfb1bf437d8572a10f13ac842c4fd0e49201644a8804a09b14a4379904ca1071ba444788af916214a4457872aa1031ad43744fc18de63f023d3c7a720ff12342458fc2a0fb1b6c298863505da1d0283dc4c70de60b6c3d35079851e1b44374462f8b8e01ac197837c88ff02fc0d180bc88eb117c23a434388fe3f541a1862ea09714ac82547978a560c143f487ed116222543cb88930256126c374506986b20dea7d6c20b1e951dc6004883b0ee1225e29582dd1f5920a6374863d20d2225a3f9c84710511e2e3f9878aa0ef36846a781891ac1205e4588816a0eb00e403650738b56195a838c06b13b541be5c188749fab118c7ea42a588c60a92836c5c7099201ac1ac842506f541ae3f88306a0d319cc43dc87d10f5))) (q (q (ReplayFast.packedGroup 6 0x17ac33b865694cf169c0b9486d8cb247ba3dac6190ae51906310875e837312c429884b30a66484c0dc81bb240a2f643208a6d0f6a2fbc0f781eb17ba0b5c17c8ac915ae0a5c14247b58a6214bc575853314da2fb42f0865f0f6a2f140f492208f6b14c42998a6d0b4e18fc43687b3241a409a320d213240a06ec5f6922303722f645e081690a6606c43208bd120e62fa43da86690d06299a839c52f0a6214cc3488a670cbe41cc5f74bd18a5e14cc53084ed09c6487a3dacbef0c82054c5f485770f6a2f74167829b22fa2f44385823917e51ed6299890109de12bc258853103ce0c442dd82f30ae6487435e90ec8c8312bc25884b309420b6c5ed81ed03ce07bc5de8bc517de012c2d381730bc2197c3da883b01321902911c52f095e12c4298852d096614cc2508af515d2299416d8bdb03da488604c8bbca43f2f941f7841b14bd4876298852d0eb5486e1609216a4270b0490952198482048a909d217046e484a90bc4f1242b138c091521397b22f241508bd0a4230a8463b520f8a7614f426a848907f94836298852d15ea041416b920d098e2bea906c5310a5a2bd4297889f15d5435e25f90d6a41702644e452098a5a14cc0a4520780a2029a902c1b51799480e27884e30582047a900c4af096212cc2508bcd17de078c5ed51ff94ce1d4453551fd805e05728fdd1fb195e31ec0cd8c2aa3f747ec646819f185147ee0cb81a5186d47e60cd81a11ad147de6b98da10cbe367a8fac02f1f5147ce2a4854f0c19227e04c8429113e04b28f8c35908420ff28f7c5eb0c55192632483630819186e28b83b7088a186c1a483e8813b02747eb51ed8726163c01e8352a3d7131429e51e98912126429b8bb10255479e28f8122a23713242e0914087f7109c31e91e70e52122c24b853722360fea8f3c8b7117220746cc83fb091214da755c03d0b1e0e4c1a84ea99d5639ac3348ea8a3cb47947688ebd032235328f2d1e5030a06746ae51e59b06061c77d51cb898e472c29e51e390f6210a8e5d1cb1085478628c851d0d71475e1b485d29aa7354c0cd818f034e34fa6a9d1d7034206246a951d7a3ae350a727cd3b1c9e061c72251df84ae032c11351dd8312057a8edc67702c92ae64c985c112dd249e2de801b00260c9c49349338032006c36c4927926624d42e08ab9124d47567fe8354930f26444b78423130d3fc625f8ff09e5b0a3c8ea4f139e5a3cc41548f12a3b31ad437451d7832a3aca8eac4c70b86420429c51d38022004c36c51d18b5a1b7a8e7c435087e28a2092c1430249473626385389f87129c1728fb09163141429b4897807e010c24044398a36366a16ec0f10da2131c16e8fc3112e14e2131c4c7087222c4818414d829a054413151cb90f619c28e3c50d238d472626d83faa38f1bbc30484cb0a1e152c20b83ab21e222cc407888507b2444438751c5877e0092152c4cd0549470e2f783c0824b04240904111a36204fc09e80f70221046e08d84eb024947062e591bf90721eb28dec6f322e946ee25384b707451f6e3ed90a8a37315f47d491b78aea05ca862c503218946d60a182be8fff1ffc19b51b38dce09fc38b42bf8a420afa8d8c0f31f610afe15f91af8212047a8d6c62907e146ae2048458a3530eac1ff50bd81ee42f28d3c4c30992285a80dc6b12035127629383590939469630486f10e29468e052813ca037406c23951a182160f0427f516da2da04c28cfc6d1221d46760d981f123371c043a051999ffa1e028cbc62103a146462639190a32b010435c519381e226e28c8c4c31479463e1ca8385097546362d785ad097546268c4840ea317462c52084c7099228628c5c4bf098228628c4c1f9081945d68ba8536a30f1b348875185865e11d28c1d0950aa540fe377903f0e55460637386b58d6a14da8bfc6cd0da227fa7e1c4d909ae3f0a887c4c30d62142c887517d8bc2197c118517b9b46344405a8dfea2f310fc29d517785a203c4437830088df0d14072846ea2cf459c1ce5175915e20f28b9c6b10dcd45c644287989027003403747f78982204a3ecc7f70fb120d61e487e68ee3020c0124639814a105231bc7710c7218dc41a516f83d61d022d2c9d9028e16928b6d0f70801225e44b883ca2d711142085169886a10ec5825167807a1ae28aec32b09fd16964ec81430b4a27848ae89e28b4b27642d2874b13c945968ad8538a2c701ac060515f8a0e181286bc5030a6d1f6e5d88fb28b4b27640a389e30b4a27643a3915e8b4b16944f14775897205022d2c5250b4a454c4ec814313ce23244ed89e113d2269c21c90d70b82117c2818fb30d6220f441f88411696205c442882f100a1bac371912909361b4443e81050de20a4c094870f0fce1f6c04986010ee945860bc80248b4b278c4ec85a50e8e27648afc14313c245764f589a70f4f140c302c10505b61bcc3d345a593c227a48a989e306d23ecc41f8fd9087e142c8ae847308ee00d4421887b108220bc46488c513ce26fc10585c30ce61b8c33a85e10b4a1b2c3048605106a1e5419b515d8d62279a8adc83d1696445a859c0f11f6620f45a581052165456600691578a3e405a889c09922260ffa8aac0990251454e4f084bf13c51ffe3ff87aca2a316541a8507b81e241ea8a7c8a10e1d434e04c90d2a29b002c0535045a08a1b8a8a5c6f10fcd452619683f0a233) (ReplayFast.packedGroup 6 0x2e9467c8be5156e148c1fb8ba68a4714c4296853316422c7459587a715050fde29785230a6214b4299828f170a2acc5bf8b6d16f2445c37986d3020a03c428184bf08be1e643cd882d10160fdc8f44be597ca06041888c0497cb0c4460c8c05034601545c5483789de138c3928ba50a6214b43ab860b191a2f9431f8c851956062c41b8c4697cb2f945fc8c9897cb20dc579cbfd15e61c2c0c58cb2906f13b425784e3094201545f286910bb20e7c1f786b88c1719642cf864b0c1620dc31f8ab7956e1c2c65981a503162b1c2d88c4e956f32dc5fe81a50b622b1a41bccab19ca062c2d88c468c7f14c42998ca916560b5c55b460b8a66321464c8c91192a1c2c2bf85e10c16217441b863f19530b6c16c8a82991b06046548c4b18f630f40c98c8c995314bc299867d03f608040d780a6974b320c65481a50346062c6638ba518363112676c2c1177a0b7c25884b3050208dc90b4caf8c8e17f2625cc4b1882063c6574c4b831606946254ce5995606946674c05980a305a66ecb8b0332304266ac56502fa0092669cc29173206846464cd180aa01b2661caeb18a607f42d88180997712bc25085b10d120e7c2ec4c5380aa01440fe4c2b835e4582320c6410e492fd604c8bf498470b5c5484c21984231ec6148185187930866108c23032e3102610c18b030630aa60dc5b1181f01540c04c0b8bca06b25c7c1a7171d302618e8c16980f0c2c60b4c059826062c60c4bfd996e062c6294bf98e1632425f2cbf917ca2ed25fcc1a7034632ba5fbcbf3187a2e640c38c2897e72fcc0c1818d171d2fce5c8819918452f960d281a717412e9e1888c1895e7313c3858c52958f33a43858cf0920324045638c230336312a563c18f030630da480cc29191a062461e41b9977a08444808ac715e606e45ee8c8483732b1c16081b9177a084448081c702d2059c0a981cd09e213b40558bf3174e022460281ff0bd62f925d3c2c1177a08440dc8901038e02d40b38ba715ea2e525f9c4f1178b138c90c4ba7837202d45798ac705822ef41088901038e059c14e8ba715eb01440364af3858206e45de82111202073429785310a5a320c05c8cc30d1a11643148756958f0b045de84f109c60c440904901978a06bc5de8211037224041868af3190924065e281af177a084416081b912022b1c6148c8517fa47f2563caf306222b1a579c52f0a6602ac60280b5014e01445d34ac7864230440f681e703de47f45fa8c130aea3082480cbc5035e06c41608bbd042206e40b38169037624040f68311182e02ac5fa490189e2138c4808ac7046e048a563c4b10a6214b4259828117de2b1c5798af521662b22579ccd1197613c4277852d09c6048c126872519aa1c2c3d38af2958f2b1c52d8aee97df13c42718bc981ce048a52dc6d320f5240665581570a5e14c4296853314ca298453689011792296c7e088b91b323ecc5318be9193e096c62381e903d6301466983f90c7a14ec28391fe97d3138c250823704723fda5e4c4b109662f225e2c1af03620b045de8211178a2fa40e84bc5977a0b245e281b102ae12c4298852d096614cc5f98a6d12020b645f78a5a97e72ef41648bc50362055c25885310a5a12cc16b82db127a2b245f7c281050a08840bd8fb90ae618743ab4be982ae2ef40b38169178a2f9616484b10a6212cc2998be514da240416c8bc914b52f9616484b10a6212cc16b82db127a2b245e4c281043e08840bf4bc5852e303c4e04bc181562fda2bac57524092ef690482c109c613c40904b89803615ca3e2ca5d05b62b5a2fbc2cd059e29b20dec04914cd06e61608bc103722f241028b89037a00a40ae87a3205e1f140e88bef15d617dc5f44bb986e6172a5dbc5310a5a1d7a3e2c205038d06f65e482050372071c5c48bc1037a2fbc5758be90afa057c3d1902f0bef17dc0f58bc48bef168c0b9804b03e22ef20decb8917922f040de87a50f8a14bc2968bb7041e19640de87a3205e17dc5dc8cf50cd219ac6768ce50732116a2fbc6590a5e14c42fb81eb0cae07c42cf85ab17ca19a46048bd1189d2f966258bd1180d2ede5f982f50a6214cc0de87a317ca2edc81781ed05e607bc605825919b92fce17a852d0a660be40a48c1a97cb14b42998bb703ce05246094bb78a5a14cc0a48c1c837b052c0b0815d02be06f4019857d0b062eda5f0c5e703592f662be86630b4247040af4bb7976e33a25c4cbc9040a2f040dc81d117b219648cb8be10f8e3ff45c44be18a6214b41078bdb85ea1d6a5ecc5310a5a2f640af87ab0f4a1e543e28bdb05ea1d7a5edc52f0a5a083c3328be508b611641f2836907862f8401b833697b314c4296858717e61c743ab4bcd8a6214b43ab4bc9895e12c425984a117b22f345e481d517b52f265e08bcd17b248045c487a3203e40bc5e485e70ffa06b40028a67241a07840ed8bf8a41b30140ee8c4697fb1e8c81781ed03ce07bc5fe8c3d192a48160258a66a2fb01540125073883645d267cc311182d2f665e08bd9179a2e243d1902f181e074c0eb8bc5177a3376025816e981f14c429982d905ae29b25f6c2d905b6296a5eec29d18ad2efe10b87569713052c0b0815d02be00a4019857d0b0e2fa45f08b89177e2f745f94bd997920a745ec4bb7976e303c67c8cdd17bb11f48f64bd1809605ca5e0c1b917852bae2d5852f0a62)) (q (ReplayFast.packedGroup 6 0x32761608c9981c6046a64ac10d024132466488f251ec60a847bd4c9199223c8414d8f1699230aa414e8f5e991b0ca423284ba990b007423491a09907077c0ed874098f707540e9828498ef13a427e811c98db05640aa82828e37148427e871b0241319671c8f7708e23df2608c2cd1821317e1d2839f18b7163c35c489588be142441648298c7a20a43398489112a21d2414c6cd10511f8e264850d065e1ac43f183748dcb1b9424586ea98af193c8a14c4f97062f92625c6cd188f18f4397903d23513116082914a958f130c563491984ae093c3508226920b027c7e94903920624140124917922e24640124c2f859e0acc6174c41858a048261fc6cd05aa1eda61ec0e7023d30ee3278fcc986f10741d586090b820f62617c6cd0a121ac43db4c2d899e111c2a34c298c1229da408c6ab18390f66264850d0d620cbc8a0881107b1307628a8c1c98431434358832f1a4642542394c1f8946151a60ec4cb01ce3fda338c63d083a19c260cc69b206a05ca60bc5092309304e2e185c11389304616582cf1509143e196850e97b3066c5ec4c098da23cb2603c0832339301626290309803067c8fc4bfd8a063fc25fcc57d23b92fce8c88a408d3b12fc864446188c21a721dac32507691c5e2cc871697df16ac8ed409d877e0272411c51f21a904ee07c813a82c3052c0b045298a52208a5f4c4bf0a06430a559c4cb15652f9637982cf0be52f7631e91c90e592f563cf812c979b104c208836523892f1643d86748fc3118c3f04bc3969614ac3788857020a124c3f34bc188c6146c205c4ff010a102a5dec257049e1a843644bb7864e146c5dac0e709010fee37983fa974f0acc8d2494d9b3a0bdc17c8e5e9287250c4a649498a4204824a1c9430c1225225d2c51f07e12e764598b99910a1c3a4a7c3270656423a287c4cb0a1e366a4a2c945129e18f44a44ab9957241dc0ca81a11d812e5638184fe958f1ac45634b8f91fe1bcc5c74b919f423d2c32f8fa2971f23cc47588ef11ba23fc263850508661b3416d9174965723cc2e088d89573368478881871dd1264655c89909097354c595884b1d7a06646ae4b8b85b61cac5c4c49b02552e1616d913696ff1be4298832b08ca148408484fe9657354c6b98ecb030e3bca590c51b09012bce0e385a495d703e414240fd81fa12ea563c50b221211da55bc437216d2ace28784808e2f11f41a947118e22135c38b464b898e3fea323cbab1f8113b632586470ae5011e276804713b12a0e34782188bfb17f42b946118c22334a441c149023d218e28286048ecf066c4df45638b22182a276c56309d9182e01d816a8ac70bd490444ed85ea13c4298852d09c60484162875a83731a2c10c4047808e08441098bb6808f06e45de80470ac613b41218767063a3372276c563177a011c14b82c10372182c4318c831506220c2768c8503762f72541cb991852334c0c38c3d180e320c40584ec90c7158c5de8047052e0b040dc886303a22fcc30885b10b1617540c08cbb0c46002c5f786b8906f06c40d78cd517120602308c611176a066461b461183362e3a305c047177a0b0427184ef063a0c3439285630372305c305880b0c22069c5c546118ac606e430881991769202e2d883f68c17011c5de82c109c613bc18687250ac606e45f9815b0c1618440c781a71721158e2b18767977a3024023463f835e00922b1c5630e0a2ef4023883705820c745e6880b0482480a2b1cbbd008e0a5c41b8c1b0ece158c27782c109c60c3418e863f0e4a182c608463f977a011c14b863f183920de41b8883808e0c345de48378ece158c0dc8611031e2a0c41b8c2f1106311a541c2c1185a3114441c16719a120de0dc85630ece18440c7883710c624045e181e91781218e02384f105822f1241bc2c1038e059c668829d187518465de8047052e0b0461b8cc7199e20dc0dd8610906f13bc2718ac70e4a18fa3b3c1b9177a011c14b815b063a30440c1819b1826306c60f4563808e091425984f1045e033c1218bbd052e0b040dc84e309421d9c3a8880b1202055402a8181038e155c2b18565035e1b24449802490171a1c0e84767808e090c1608bcd0e3a0742308c29d18d913b66428c9909da3242305c1bb15d607ea276c70b0c7d011e16081b9008e47ec61085b103a20fde3438164808f2ef416081b919da2e9402381bb07ee13b462f8bd50c16312c0558c0103e60a74672460b974e182a276c2c109da485a305caeb0d0e1d9c0fd44ed83720fdc0c581a3034a011c0dd82c119da2e9411b84ed053a0a6c62d44ed8c160a8464f8b9d194613b461f460b98ca2e5461d8c6d09db07cc66143f7808e06ec0dc82c119da2e9462b921b046e4842023c04709e209341609214808f06e41608ced174a05a40a984ef0962138c25083f708d62fa46cd86a9064e011c276880b0c2232cc0c58c4e89db13bc2718725174a13b4298852d0eae182c2b981b1195d202e0f381cc8c23312c5fe8af30afe202c64e8c410d36063435b8ba1157e0e4c75588630bb60f0c32c86109017068c0c58b910a470e4c03a40478942138c6cd8327096213bc3548ff708d60b0439281b9174a31ec64c8c9118ee1c2c2bf869b0c7e1adc6428883205e0a8462b81b1035e079c2b980e9187a167c023825b02ed0fde0dc82c1177a059c0b48ced106e0b2427784e30e4a) (ReplayFast.packedGroup 6 0x16d62618a3e84f31b44593425399da3df418e827921aa0bd413c8127078a18247be863f062e0c7c1e18f170622094c12b850d19ee16947f681690d72430c6fd8f9e84a71c14318875704ae094c0dd85970c5647bc2f687410b6a07ea31fcf7d063a0bd478b8279024e0f147be870505721d5c188831f0b4a0f0c78986ab0c12143485b81570de21c3c4508b4b222e27dc07a86db03a208e42cd816705021b2407d856d0c7d43563588a3c9bf70f246fd508f8576046a789d08b211d09e66768f1284ef09e413b84ba9b43146c1218da0a19308444f150c38de231148a74b9d973a42ea250c4a109fd3c4e17a8127078a3c4c18e831b061a0a5c4fb89cd04160b5c7314f1385ea049c1e282b90e0a3c5c3ab8f7d06220c7c1e1850d08c6146c3048e390d561b1c35f8f1313c642dc378870f11422d2c88b812303a213f411c89f70db645bc13e50b7839208e46484f138a621c148f7862b0e0217bc2f8874109fe1b6c08582271e2642ce4fb828f13993c4e4e6820b1e25422e2ad85690c5540c610883209fe31ac44f04f1785ea049c32c842d19db051c7be4c458a563112216c2bf085a0f144da8f1701a210d432580e7136533963558bfc9163106c45844e1a322414c51e43c5857e10b41e28ff084ff09fc37343c5878a14143a5875119d90f1606880e70e96339426385050a56291408286f108be192c8298ac7078a1f2c2704ff1885a0afc7f8852b020a0b6c37985f31166039c51e8f112061121e85d87af20a510b621689b5090e10b484582bea12b146c6d0d0151b41423e2c986c8a11b296c526508b94b63fc283dc3650829121e2168487136941de28d84fe890f10b415f89f7090e40c63a88a4a890f0afc7f886f1020a0a5c15c850d0a560f0c36682db217622cc45a88b91e2220bc3bd8a3d0a3638e435584870dc640c416d90bb11721dec45986f1020a14ac8568b85092628cc41690358752315a818ca190b8e2732243c52b091a121c2648131105a28640488099075243745194ff18e9629327f2c0a300493dde84889a49877146c242442d885a0afc7bb84c70a0a10d429b883d17061d2c7e089bc90c7123c1fe45539e2222cc85d447f889230ea216c2bf07860ae42a9851b08fe26a414b8e390d56218c2638505135a10b429b8841100a20bc89489a490c70f0c15c851b052e38e436289bb0d7e1b1c355846f0e9626f437786cd01ea22f445f84c70a0a10d429b917510822124164882f0f16269c37386e3042a13b40ff80910fce269223fc2bf0aa611fc7f88863098e141421a85371082201441782b90786146c14b8fe50d561d2c510912913a93fee0b381d09fef18542b9447f8aa611bc266901521b62edc35586c70d7e3fc43a5886308fd1f9e0d281a9018111fe07a84c70a0a14e441f888511f6296437881050e1e27ac10b84ed13aa11fc16f809103fd11fe21a8505098e14e4424878b108220bc41e8b4b0a4a04a4249849b0fce1b9c1e5847e81eb042c07a4ff18a0a18143a589fe9f9b0b6c86f4cf3842a0c82615c2df0641154e2a9874b19e626ca0ffc201185607fa679c5050c0a29122a9c74b0a0a131c29c8cf3137a154c78bc7511375154e41f8885107a2e0c28285250d6242ec3778553053e3c42679c5050ea2181478b8a5899db21a452c4c578892315a15fcced057e282a592c2c519e50afe5928a471f9a0afc7e94b278d9a2c9a7e6c2b9057e050c0848fcd023d367615c811e857f0afc068913514350afe263850502860afc50d8f2d0d622942592ca47164a3f4c5928d9d0d56405451f4b259b3a1ac415c8b2514a21d1c2638505086a14dc41e8b831f82294a592c2e1164a3f6e29081249b3b36747e6814302120ae408f8fd381ce28fa7e6c51b147d367626385051f9a46d406884771fb220fc6ce4fcd94a2131c28281430a7220fc7ec905301a23df615c811a9eef131c282916499db33b45054f63858227627adc59523293c464428fd90a1a130c35884731e222252796c42d065e3f6c29b4ced936e33b45234f258caa3c663a084f919f3104420a835d08b933d68f7919b0c5533b667c8cf5098e143429c883f1fb233b406880e720a628fa676cced0786473c28684c70a722104402882f107a2d2c14b82b90a561b6c08286f11e2e28fc231851b1c721aac36386bf13ca273c8948a1b099a3c64075849321321f9c1d58a349e33041417188ef11da04a40488d4b042208040ff81b102f615ca71cce391fed3c5e28684c70a72117c34e86b1107e221441e852b0a1a041437887e71e230f1c3874cf999ea143467c4ee9907a2d2c88b89f89c7313347f24cf599ea29426d0d02d0909367621a88b09aa7054c1274cf599ea26da67cc4c722ca27e267ac74719d90d0e39284cd068533ce29080e70d8a3f92678c2db237933b65238a5319cb14144344c9999320d3a66ec50d05662e9c66ad05f0605221e2678447110d334e74185451ef1333e73d85451ed9331e08282cd2116135a661c207137d32ee1d58099025243dc1fe4caf995e397a26bc105059a412a1eec4d707b922be36e83631fcd20ce36682d5060a412c3f484df115d181e3038603106532de167908d17c932ce2a28f3c995f15147994cab96962e0c09684df0be52ed628a84cb176932a61eb8f4684ff09fc3874ca39ed63c641508f5a993f323c673866319e5)))) (q (q (q (ReplayFast.packedGroup 6 0xbdc0964325886214341e18105059a0acc37881510bfe0cc4192881113ca348c5da82c1114240b43ee81cf03560ab2198c6f105660b3426486cd17ca30fc44590ad116a1aac3708499100a143a192c74913d6084c5da82c12281054637882b3059a0414218850d0e2a228445588ad16961f745e188150fe204ac0968151055a0c941d683af060603b407780ab035a0f6c3dd83310ed119be4088d2287b3283c2868831141618243f18a0708be1ac41ec909914090f66507883114160f643f18a070eb21ac422f86090a1a430c32a866e8fc7283c4188a0b0c1210dc28687e3140a0eac04c91371142205c4318c448fc7283c4188a0b07b211bc23184cf0c12143446988d70eb2040c4f6913722e2445a337c3a907562814223914287b3283c4188a0b0c1210dc2868a01099217043378a07186e0cbc35887e307b2281488d90b106ae126426e83a90f3621e4891466f941e20c45058a010b82276430484370a1a44dc45088a9169621ec33786750c6a08148a58a11223e445c4f6511f9fde13f4160911e906320c450750d3883e0ff281ac4310756434a418c50d0a560414378914f0e92284436682db217642b442d88b90926026441890351409453e4ec821322961d24508514b8a1a0f0c16d90bb11660b044428c4b140e44dc5da85ff228340b40e851378de22044387426984d212ea80ec4cb203922be1de88af0ae51f4619487d08a1f143c1ba511f81ce14540915111888e0d742679167110d21ae4358642a21320bc40286eb22220dd257cc20d040e2be27f7c6db05da1d0265dcfef017d123e29583ab0132107c65d8129091e43764168798a1330eac86141038db61454296909906ba111c07d88811fba0efc27f8735081904060488fca809b013408081030edb1db43c980d29fe31b4414686e6904b094c5048f9f020a437441289f7051a03c47f88a4b0e86291c106904a9fe3094c5048825111327dc441c28d111120964f190dd04a63e7c09383c30db60bb441286f90e861d045238655146610747f848258582282452590530a1a0acc37884e909fa220c06880e7147a13843588824a1bf0a340788632a1bb094c50490dd0522273286eca09149a32dc86ac207139943261d58894a1831c948768fb89efb13a47be4bbd84ae164c5de50b78d621c4a857c4fb0245427e36186bd1a9541be3639012a0a741543a050258d82189439250218de643045f24ff1829211647474fc5821a13fa7cfc2cd14113df627e81229647220459145578aba15942ea428f8aae0a3a5cac56d0ad60cac5ca4f738aba15942e94e6d87461a241cf4c998abe159c2ea4c4b8a5604143788f1084a739b43a982528b6b01ac4e542539cda1d341298e6d1ee614540a38a590b6a30b451c843701320b6c62545b584a616d47368a431ee619640a383c3143e170419782b91932176c74d4d77865e10bc2e084c30a56041437985f3116622d445b88b9112a201443d877b07520dd41be8357093235dc0984f758086447a7b9c7531ee53d1629589cb1392275422f85091e893dce3aa8a509e8b041437983ab218217ca7a0c6cd0de60b6c84145598ab24082736d0c90b6a0bd409383c5147a39b45268f4114b627da7a0c2db0de617cc45b887b116a2014082852b1166225421b82df139a170c105862f0cea3d147a18a19078e0e2c7a04e6d8e8e39b27b8c3990bb50abe085822682a3053c0a882ae9e6f477c1284f1781ce3c4e28d81229d5b039c08d4e9d8dba1b5c7dc4e6d84a6292a71cc51b0572039c71c45b584a639b42da4e81899640748578ab29cdb039c0a38753211e27a22dac0e70b6932be18e830d1d2d30ae32f8f7296470d843f043df82a6055c0e343db87b613541ef4aef85b60b5c59145b5857216d418e811a8b6b146c12983c30572292c243c6c51c7109e625284a70505094e12984870b6a30ac13c8caf0e9a0ae457782111fe132be14b874d0d6218244e58a4513ea10dc10585c3204641bc33a4aef828e1ac4304832105922bbc3708a45217622dc43d89cb086e082c33a4aef8d62182457790bb116e21ec4e584370416170c33a4aef8d622bbc21b8cae978b2f144544dfb810a0f02676c38b1f892c2e0bc8286890f094c2da8c2b0e9a143413c860919da2c2c243814704f21824068831b1cda37ec577c20b15dd2c2e243814704f218247568279057203443a6865907861c1431881470c12143481882c9161637ec5224487828e09e432c8705078617d4789909f049a18240688e9d1c8e3a9c2e085c3090e37ee3788ac699ef130c8294c2b8b6a094c13c860901a21bc45638a3c973b3cdc7ba86651ee118fe2ca85ef0c5516d607382528aa713242e0842f2049121e01b858906721e543d58fa8885b17c4315428f8ac218aa13cc28f01ce0bd4093842d173a0a2406882970e9a09e2147c0e705ea049c21687550c7e0bd4093842d028e16d415d8755090e154c615828f161e27e2615c2f5024e10b43aa89ce8b6b2e744f2455385ea049c21681471d01121e17a8127085a1d34073824505720bd4093842d028e03445ce84870aa509e613c910f147d121e28682110b6a0c841648a3f090e294a587c2111855154e29586f1161e04142a94ced85b62c2a5cec2f5024e1d542164b2781320ff2585c6ef1739154e16d8b0f0aa62c2a31fc6b1147d15a62ac85690d91) (ReplayFast.packedGroup 6 0xc3c10e43338fe20c0a0a6c51108a2151a026c6b10a16130c22f852b0da20a3416880f11fe2406c887888f064600d45a587cf10563edc097814d0099035e06b83db1166221419988598a1618ce3588d228667035c39382f5066630fc159904d0522272a199c0d707b622e43bd87270a6a18cc199854b089604045118831820a2e12319c2f50eb10cce0808a2481af18cc84b80d708a2152c3a491a711fa23e45228a210a161ac408282cd1a4622844558b4b17861fcc42b812d00fe33dc23980ed01de0ccc3b640d78c660bd43ac80d7212e335428586b1112e20c4591888310b227ba591c443020a0b341598883161627ca418c0d719aa142c3588897212e14445918547094604141668d23106222841db840f169602440964b238a161ac422181050566307a44bc1051646225a66aca3f020a0acc5918cd49aef0ac408d4d5b910627d25eac58906a92c8e32a8b22906320c45ea4cd59ab628c25eac2ed059a3a3a42cc43d0b823a947dd8e9e81af152c22184170996144484b80d7051a2ed460e80e720de2edc19686ab0d7e31dc08e811b01fe0ac416089d710b20834166830317aa1fb404c8cd490b323b466e40d78a9611ac5da8c1d01ce0f9408d823f046a09247378e331cfe390406380d710b2211a6adc20d01320b345ea4c1f912e08341668c1e912f28d404c82cd1a4645c40964829841a0c12319c8250c661e5e14889c68c67209408282cd05661e5c31987ed105e20a435586b1183a2892022c3451126225c022479f8f3e04aa66ecd4b1fdd335688d8a14997f131c44d4c478a1633da61fc54b08a21d6261bc2ff0dc9208e19e82a5104621ba5a4c50b1a452b6656c8b490b8e2b8a56cc5c30b822b62610c2b3183f1bc466a8712964714442218c1f21492c2e106809917a9234e3f78d99115f10ec8f5486f88de2c8c07447d58da203c413087d51b321dec45743ad86021fb41d6886e91333fc4447889916963664457cfb709b214e2456c51f0241229631183ee9137141c29c48958a0e21fe263918090f319347f7486ba0d6226a431c6db161520c6215843d142920a624690f2902b205431948278caa3fba187c30f0359209629a8100902b1fb41d6c48d075920262e084c9105e442424b90328c0f10bc30347e3851a27f23cbc2cd209d1da608282cd113d1c46148820706091bae263828d22ed1b9e10485c3105119be19783d88c0f142419785c102a117ee1d590d28aa71b8c33986750d9e1b2c247c6030c0e21aa1ecc4c30a1211ca1e9c5c3057d0f1e10485c30522331a198c59506990546264815084a70cbc7c141038a1a348a080c253104a04043a28103066204041e382cd0e9e0f4c14889d5215a124c4e58509138a0f647a243cb879619d21e9c3d3196e083410389ce87a70b340828a4514a6130c10687970b8627521e3c4310992040c198852b020a123c2a9829113aa2f9485688b3116a22dc24984991fb2201443d85fb147e08342e0867506ea0f1c1e990208bf71324284832f08e61b841ba4553886213242a98a53147e1b345f290ad196e0cbc42d88b5093202bc87f4553841a154a247c74f02010cc608083310e8a2842198c1010d9a0cc45028099083e1d3c50582db188d0cc60818a0708be14241988a0107b31b34295810505b61bcc42d85f3012222cc7e583a910590cc60818a0702021d3c50582db1aed040e87581018a560f64080833114a210dc2478103148619bc51c83ab013217ec14689fd020a0b3409687990f3a225440e86ed20fa46a2337c5dd041a331c2f485c10122418450f410387b2040419881030bba28e404c8a510bf708342f4c105059a17a4096410382020f6408185dd8522274a081c4cb08c6123c1ec81010662294410688f511ee1774237810313fa03c426b45dd87b204041988a51041a287c2a9c5c1198d123e3ac833187b20404198828d13fa123c36685530bba290c284845f08961b34295810510b6408404883a92199154e36685530bbb443451c4553983a1afc26580e720de112c47a88f720ba216c0758091115e13b4208433182020cc4247c74914b10cc61ec8101196e0c9610389d282a311cc4138fd90bba2244452410187b2054408086b1064a0cc451f43258d621d2452282d507b622ec3f88d5b040e272a080c3d9064a0404247450f8b861b921bbcfe90dcd0c961ec874902020c920a8c81102a20f641bb848f859a0ebc51a820d19b90f062fd83c086ef05441ec8749064b143415983af187e28ea0a8c811020305441ec850d020a0b3469188a116962f0c1d48101025905461ec832502a20ddc50b43dd812a1d8a1bbc2cd0566312c61787eb14420c0c3a4820d143505468d3815106ee1ac41d78a3086ef14341bb8d2282a3469c0a843db85aa42ea0a8c4310a1a14ac08282cd056630840a885ff0c12278451f82c10e92112c109864f148a32fc34c90bb215a40842de88b509320f1c4028374875f02641d5850d0a56041416686f1025a123c3cc849310590eb641790f286ef054415982cd020a10c428688a1115622b45a58bc310121fc442b812d078e0c0c24c80af06ed0c9628683d9064a0cc450d874914420b5485d88b3110a19ba198c20d059a3372192c3d9064a204410684310c12170433a8879105e21fc4048877110a203c43a8b4b09921434388870f0aa61bac26f83dd0152)) (q (ReplayFast.packedGroup 6 0x3c9207ac0df01e90ece00482f50a6a049c1d983b5878a28a21d9c105098e0ecc1da8fbb0e8e28b21dac74714710ece263843f0a7a20f45a59117108220bc41f8885102e041428386f107661c3c3048a23013204a424c849b11be10021d9c4c70d561ac41d98fbb144a0ec44f843b393e628c41d8c2971c710cee24c840080133ba43a380088527147c31381d10b3a0fc2004c4c7087e14f441e8b4b222e04144208805105e0f0c17a8009076e195480d83b113fa27bc2e082930252024420a835706f601ac4e042938932126c1bd83750dc61ba403580690b0a1ac414987d906750ec6004865520360edc1fa810505ce131c21f853d108621ec4208805105e20fc442883d16963fbc18e831f07fa04a4048841504020d5c1b1815500ea176c60983b31826024c376843f07861c9c263850707621b8c38784910d9e17fc3008c4523ee0ed405788710c8619ca1fec6db087e131c07584990936307c1428c1302f61b8c1d883b3943e40844e943b18d56147c26386b107620dec1ba806b065a272c07384848763147c46c8a17175a039c2704009898e10fc29e883d1696445c4208805105e20fc442881707fa170444f89f313fa2334465809906b247c443e90690a0e1bc4200837507620ecc24d80ef01da01a431d88df001216143568852913f14d41fe836908b6131c21f853d108621ec44f85c1098e10fc29e8841100a20f440b851f01320d648f8837507520cb41f543fd898e10fc29e883d1696445c0828841105e20fc442881707fa27cc4fe89ef0132141c37881290932126c20088df0d561ac47ea89f491bf411c37143fd820a131c21f853d108621ec41e8b4b07fa04a404c889f93920a5c15c88df11c20b9c28f820b0b8619cc33a86350bfe3fbc4ef84f909fa1c0437f831f23ce07340e883f10082037c0d7816902fd0ff621f853507fa116c18f85db138a304c7d643fd8936131c21f853d108220bc1fe8a391392170c37186ab0d623f5451843fd85ce1b6c0758c1f0936126408284c7087e14f4420882f107a205c29881270132227c1fe8401075218d47f784f5063a0c7c18b8285050205e40bd8af32066274c1058e1d231e386a819c4f50a6240cc8c7904495e70bd405381e9001a00848ab823701ce2bca822c51f1c3a230c4df8bad067e189c1f84e1d8416170c70e50339e8a40cc70d8f3d03d20a7478a50338416198c4e58fe98d621b8a774cee9085210ec7f4502d8caa406a7f4ca350caa406c50d4ee9898e14f441e8b4b1dd221044028655203604141db8655143640b40948091082a0d5c7f4502d89323fa67f489cea04301ac1bd501b876e11048a14ee9898e14f43a38ee905c61b6c263853d1082201441e88171696147c08288ef11da294451a8507013204a414b80eb092612641428c45080205ec4e783a90c6a41b43a08a1b175a0cfc1f8862713c9187e290861f076e11141f74fe980d6171c1bd4fbb8852141429b883d1696205c7dbc3ab1f3f026488c4f83812243327a2c51f067a0faa7a0c51f08e611dc19680d11cff42bc1f54e6f8b9e0e82678ccf113fd390627c8fee9c67365c77081871e11366e1768c830509356e37c8fee9a4f411423b4cf7a31a175266ac5c320f112062ca86b8869712041a58024998f1aac7f842ff85fe40ca38bc0410e2d32ee08089dc987f04045704c3d8d9a420a60fc15902aa0a1a5edc1e51fdd2c8e8f18672963b04045094b0385ee0bec730486381f6218a57cc5c3041219ca474c94d1d0523961638c9491a71b1482d44878a32121a44cc0e7058a046a44bc58f0ba9223e02d8180911316542c98d9a903f207c3d08128910716543164867854a09147ea482b916a20bc3714815a1761ebc623480d89f604823f1c2c905620c823eec05d10cd1f562b9876b8d7e43b235bc6930ec109fe36686ef203621fc1e6827e8c0f17fc62283a907dd177626191728b531ac43034579899244ba269c4c30d62424203fc0f113f9013602685dd09a632dc03f44d3809a1774269807f009a42b42468af91e82274c88285c7143d134e03f872717b50c9689983ea80ff01fc148804d13a501fe0268a5900fe01342698cc70e920c92269c07f009a1d2457c436b85a203c4825432594a2170c4e9407f809a292c03f84c7009a14ac3f182cd064a1e6c5a587a1105e1f4c3f4883d060a3ecc29e853909a61f7436880f10faa22643748265101a1a6c2bc866d031e16a41b586b70ed6172a3eecb1d16060eb607385e2864b04147db89fc80ff013452c804d0bba01fc02682cd020a290c2818845064a0c1203fc0e700fd035e65d812c80ff035c15882f50a36047c27e807e81af01342ee84c7009a0b341d683010d5640544698a1e809b0bd406b804d0e4e1d6a3b6c2c113c51bae40a83008557220c155407f8db60bb4829404d80fe035c44482ab098e226c41e8b4b0dd601347db82b11ab603fc28d8c3c8d8f1b1c270c349090901fe12c80d7055601fc52642ab898e226c41f8885107a1f745a58507020a0b3415982aa80ff0bd447488e51f3e04144159191147a142c3588d23114222ac5a58bc30fe6215c09684e108e603b4077807f006a1db2415c101144e0bd47cf80e7054a286417689cd00ea01ac69a47cf9a4e226a2f1c2c102350c3e16089e485571bc46918bc310ae0ab409682ab0e2a1ab42f180ed00fa) (ReplayFast.packedGroup 6 0x137426f8403207a1cc25b6c1451f612d36165904e962b0414166812c95e7147c31482c70e490c5e1668316903f0414379907f0a791cd616d82cd1675186e40b8b4b04c5136629d853d09aa207a1fec5070a750cee21483179c3a20f426c43118a6a049c0a483fd0e8e002452a8507001228dc04c8429020a23cc47883fd0a6a049c0a4831f062e0c4418e853b1fda20f416b8b4b13f604a436d80eb13ce0cec14082850e6a05e4579861a878b12fc1e2463f87c218fa493c4c1182d20de0aa8836910710ac89247d58652249a380c4c9225118be2868ba68c3f220c1f5461b9fde080427c86ff0e0205ec14985728907125c39843dd81260f721fec53500120ff4241861b107a3ecc5bd8bf305b62dcc26c861f16c5186e004869d14ad120e004861b090620f44578a1d0c5e1f543d088bb14ae28dc52782db013210a431e8f448fab2e1451b44839696049c29a814907fa00242418d528d3b04145c18b4b0de62e2a30dc1270a6a05243a883fc8c27181452b43fd8c2600241fe8a548c2700245b683b7088a184c62b8b790a6a462c29c883d16961a72309c1270a6a052418b800916da18bc58a81270a6a052430d86128d3b3e0c082812d0c930b6c52b461b8a3e13f45e446138c36118c1db84450c92147c34e811307d60fbc1938613052e21f43ea4b15820a354c5a5883d115e2c545a68d65169d354e88b89fa96db00245b684291aa620f45a58b85820a2e1452b4b6d96de457c5b64b279f363e6432d8f9689b302642148fed0a7a136426a8489025a43dc593481f891a207a810c4d90a75207e04c881f07fd0cee04c84291fda14ec164883d0e822d2c40b863506750cce1998848a037188c1f84fed885214ec70e883c9713188c22783ee8e5f2d2c5c1872d0e5e137c5c443fd8a6a0ff25b9cfb30a7a10fc5b94fe586560c9c1f84fbb8dde1c527d6cdb3016a386a7a2c72d0e5e137c24d849722d93c96145830497bb1cbc24b8bdc9e331aac3e14ee99b32226a5bcc5070a062de271cd13d1171387640b8b4b013204bc09684992075354e29d850714a9307e36d82ed183e3372329c6f91fde427c32990c099e311a41134c4b8ba2312a627c4a7050d2b9e1038ae69897173c2b94c458d6224125fec28d05a20c125f4c3bb01112e3e31481ce948711948ae49058522143a466cc4f1079232e1f883ed076e116a44fc493024521f60ac8d5290e30edc20848538c521c923c1d15b0d5b10fc29e443b85821b1424243cb8f061c521e2c50308e50d2e2348467044d00260938535029214d409382f5001219641e2834b0796457c3a88a2c87970f2c1a5843b22be1e9c521443b8e4e131c07382a522be1ab450f88b90876366429e43b5876e45aa1a5c0090ea214d417a8127001219641e2834b0e9628ba1a5c4c7076a296444d883d16960d2c3ecd11713fd0d2e1da8a590696002234ec52f20b118ee2148099102e2d2c26f84db22310d2e263889b1082201441e8b8311f623fc28f80f50c76214c07382a514421a741db84450c9e433485280a3013e128c1a5469d947641b44ea463b8de2131c44d883f110a20f4283851f08be1a743588c45065a1c3c1d485ff07e10f2e3a88008876b1d2c004c3cb0012294c16e89f90a6a0ed431d84830f4e28fa31dca5322be2942317c3b708823d122a9c2dd14b10f2e00484c70796473c29e883d1696445c2a9917f13e214146784553801214d43ab83cb0c7600241e584c7239e14f441e8b8310a6140c3178605098e473c29e883d1706214c281883f1fb211cc191884310f621044178a2f11f204147dd87d90416170c2a9462f80120f2c8e784c70a7a20f45c188530a060c7c30286ab00120f2c8e784c70a7a20f45c188530a060b7c07a8297108621ec42088050a6a2e3c51788fb020a3eec51d87d913d6082c2e1862f1fda19cc510863506ba24147f281fe8c771b141d84601813e3f921e5c0090a6a0f2c1fec7050ead0f2e00484c7079610fc29e883d16962e0c88b8fcd13fd0f2e00484c7087e14f441e8b830d5a002421f84c70a7a20f45c183cb0d8a214c28186ab107e3f64239832d17fa034415c86008797131c21f853d107a2e0c15c82f507fa214c1e5863a90a73f3452243cb898e10fc29e884310f6147c15c85030fb2082c2e186750bfe1c9427c83ca8fb318144ea46ad9f9a296231dc4850b49180638e84e1a3ce124e28f9056890b147c314908523cd120e36283fd8a3e039c24282970572095c28f83fd09fa479a1fec7250c5240021e5c51f01a245245f443b3896a018a19dc33b0852444a131c099222904ae44082848013131c29a852b00120ecc08291cf0a7a20f441f884910862d2c3c5887b222e0ed41738747025628b44fe85050caa3fbc36d86ed1e3202440948493105a274c10585c3079602fa095c4c7239e14f441e8b4b222e0b9c29a83b5107e141c2418535098e473c29e883f107a2d2c283812b093603ac44286f1076a445c082812d05920ff42708c4b0c121c3c355860113ea039c71c90150512098c4f746018db6307c14b80f507620a1447189e100b6027c7f6802489c3237446d89f10caa3fbc04f80a3057203d427484fd004a1246071812282570ed488b8105025604a4164848381220ff21dac2f5024e0ed21fec8850de20ff44f886551896182478c89f50e1e129424143fd8db6))) (q (q (ReplayFast.packedGroup 6 0x2502210c97316fe25d415986f1064e1e3c35586b1126225b220cc4c70ed101c620c871311c213144588841100a0f0c210801300361154038893520da230a49ac93500d6013a4a3c0f91f051c4e47084190842235c4a38981115e233441f8a2f110a1c4c3a189828e271bc415985070e25251e47084190842131453b853d1082252c402906d137d1c4e38986ab064e260435889791263039c61d4419883225f453b8946883323841e1841908aa264c00985650aba006c2ec893100e2171c0358d9696932edc4c44af980da0e7a560c4cd176d29ee2658bb68fa710ac26485c106b21f4a53bc51f064e0cac80d4a73897e3cb23cece831cb239ca200c0990de610ac20044839c723f02200c7a111761e7440e863d05b6120c20049a38de61bc44d14a71864e0cac3178ba511b91cb6379863d0e592326193832b0a3e0fa213fc6b10a0e131c13f48c5898e40c244ec53301f23232441c71d0c5513be27a84ef0975216e30e8ff6906713042e08fe88fa7220c8344677839219dc4254731815633f237dc6f30be62eac8e646bd9136122c85c46af8c7a415a24cc4270c7a1cc21adc5c1187900ae4f4802b028a0d6a211c28d13cd0d6e28981091881099610682d306b64192015c9e90056279c4d389d722461d4c3a7874513b2279413289ea805727a4015874513d500ae01589e881270d64211863d2392438a015c02b0ea62762015c9e70a6a126408089dd0d9a231446490eb13c21d3c856885b0d3a279404880930132200443a820d13be00ac7e889da893312640a289a68c6f0ac48264499a206269a1bac1851e6903be35e86fa805703bc0768499091a10f42e0837510562e2c339802b0b0a1abc31b472f8a8a3d0a338c1050fb5180e3978ac08b7f1b6c6cd43ff8d3a4222130c42b04c10d6e5c188170c7a10ac5ee4265841a0a34419426185aa04b631e83ff013204b204bc9db14e229dc84b89dd099e276428a8c2d13be083404b89e920b227ac4f38a7320de275c14686d11aee43344f04097841a14542a38417118a23244ee85350e8a279c4f581010d9a18f44d390cb116a22dc41787d3103a21ec8d4889d0ce619c457c8091012e1264244835b0b7e180c7f084df01f20b244eb828d1fe2099460c826094f307940f184de94ef44144f24a758d6217745a4889094e701344d34a7193b642c43a99097228229ec5388515220a14346168a7914ee30a43a68a7314fa471c87886ef14ea22cc3588b98a283425c29a89dd0202279a89ec39908b944de89b8f331df2060c7675137a26e3b240c58ebaa26f06140cb8ef0a26735a46aa81831a8944be068811aa2573bec0cd8eeea25341ac6ab51258892450a891c9d701e2269a3bfc38b0bad00d601a877ea23f00f48a8511b86d201ba2a6c471006a1532792c2071e49446641f8b49910a2d22403c4c30d622d344038ff08e5f0b5439743ff8f4222ec3ce881d013218f41ff511591661e64379849510ad444e7248e3f030e34ba870d0e10239443e85e84ba9b2b0b5434e8d94a21b0d6421284008e631cc486b5109851a2d32862c4c3207f1ac4366903e99d7197c3348cea992f31fc3858c968df71bec87650318d62431215bc2b7206143fe288844307d543ce28c84fe9f6f107c7db50d38e4e1d7a867c0e72025433608490c38a364306073811c99cb105c67250b1857204927f6c51f1fd942be28e86292255427e28e91aca133147c40683f099ef164467b4ff582b2055413e40058b4e179c002454fa05e407c7fa854f10a138ce84c8ebb032a38ca84cc15b034238ca842c6cd1e89420e0048100a0ff162c315504385e202943a084f909fa105425b81409d2b142c35890428ff3170c3fc4e939d26196c74a507d8bca01ec04787738ee606b283ccfd9188d41be084813a9aef142426186090d62443c8d980d11aed402602a90e09fbf36ec0548d2e9f6b402404740818102042405345698ad2433a0fec15502ae07f27c6c5ad1fbe176a7c4cf891f6a3e1432d8f869f133e247c686671f2120ae366882b1f9941ae0ce81911d6d418601c8af4a0b7160c8fa50598c7a10ac3778ab710ea415e40b8b83113a125c39441258a2a0492827c4330a753ba677488aaa0970b940a18320a073131c81c5047888621c2822c1cd048e072a81dc46709751cc6398883c9f5f131c8638be49cf30bac7d745b98b723f0240fc81f16071a7441e47758eea1d024a6c2d50e5e4222474c8e9129a2c0c73c45fd88ca119c27984f50bf916d62da8a169caf0e2c1a6454d8d36031c2a642a99cb23a0c14d82a91cad396614d82a11cb13ffe2d8805f80c2060402f84ba9f533ffc1aa45758aea3ea20dcc1c30371204e00a8812a06702b46dd5021802a00340364f9b8d3e1a9412a439b873601d20b9c1851f5100160b9800503593a567cd85451d293fb615d812482730b948d1410f821e04e27d7c0f9014a3e0e0848140851f031c0694165851e05927a2c4c723b1367628f83b7088a229260bc42907f92e9e074901c9717123424c837a970b050c5c24045899a01125c2c1090a36039c6ce4b738a66042452148cd919a2af6263853c8e63205c5c183fe8c373b1c768818f1d69137e084813c84cb1b4c13240d59f5e035226ec81716963e7a26cc6db0e810ffe20083ff092e2af2201c4290c3620f481084d8825b04bc09684990936) (ReplayFast.packedGroup 6 0x40bc003818502dd152605d8c6882df409c0b785a7009631c40fc8bfa86971c2c4f44175815202d45fd81e118a905ce0c28172800f061400387b10f4a05ce8fe8bc6800f318c12e818508c6001c38687a3069642ac0ba8c6b0a9205cc01b802918ce47b45c9434b830a118c000804902e640445c9858918d647b4633400798c609740c2902718c609740c285510696316410e800702dd0d2e2558289095a05b4142834a8943127c250490b87ae335a47fc3d119b5238e231907691c309bc13884ee91bf147c19248d989ce10321f9c5e707e5207e2f3807b07e706f41f981ac8f231b5c3c8466f8d6219ba3e9c2cd103d161601b87d28a9b16142a6489da1b62c92431c50514e5194e010889c806b161401a404d8e0a01321e0c2ed10c5021e04383c083ff253c03841fd83fa07fa0bfcff502fd0b0e1618652868714641a148cd8a423102464c4c31a4d1fde2328b948a1314243fb489d803e456221dc0e70875121616384849037039c6d047298e5240f488647ff82f60a123eac51f0a361ae23e9c5890ffe05823d0ced1032a3ad2399d1130f1e1ccc71e478f831a062c899418f8f1e1e84764818f1dc11e860c481831e951e3e7848ef103363aea399c1971c95186e30d87331f9206940d18d5c8e67186c6aa8eef034e3bea30dc61b0e6606340c78d828e67186c6b481951e69186e0c58193032235ca1bac73306ea186c0c581931d951cce399912b032e067c77947339d6a3acc0d28ebc86eb060c0c483748dcb473c5238437144d18ee25684fe8c673aa4319865f0cc63a9a319ce690cb6399a316c55b2139140632a904289bb0bc432a80a520861ccc3ba44d58d621b9221cc81b116a024a18bc31712d904b6215812c884f06940cf8d42817b21243c580bc87a72ec41fe427f88e238ea038c07111e50996379821b85b245d2038c265043601c43aa88ea84cb086c038875104ca086c038874b11ee141c43488fe843723bc470827f084e099400484c70436041409380710652008400d8abd107a20fc4208b4b0d3a221441780a7087223fc04c8bf5080618ec8aa84dd0e8e1b6c70280eb0936135447b845b0fc2237c35888e284ff23ac10dca7b0ada157413f86c90436238c35888f6875f262c358899a862f1ac44ba427f8ea601c210dc07104ca14d408081470ad615b401185650e9a195c757821b1cee089c14b82df056e251210dc2b91d1a0c9c2b5802104360a6c1508caf1cba09440d981bb21322372132c8bf04ca01c44708317075e085415c874b02860b84084853308ca2e544d185010a36147c8c882e506420a2447f86cd04fe25644ca898305b241ca13fc27f12ae262416c903e84ff0f4c16c895504fe254a1e9c6cd207e45d420d8978875f1d4403843178eaa01c2132c07108ca09942968515117e1d3408487531729099645f855d0aca1754038831716fe0ebc174900d04ca008c2b682e1044e0bd41938013003601b48dd845b11922d1c1e98f971f423d9414d894305763e121e9cad907a61f521d7c56b0aba18ac7f6862c862f01c415c8fdb0ead099603881431f8501c618b863311e6235c470807111d623bc04c8b150f4222ec5f28105059a2c2c15988f70e8a23fa038c07104ca440c45f426584ca051445f4265862e23aa038c3170c6623cc46b88e100e223bc04c8b1516961fa408282cd1616040410682b317fa0eba038c8cf0c6623bc46b807111e60c5c165828d0da2238413288290fda20bc45f878f132e2dfc4ca88d90bba12f45a4478f851a23fc28a8b73028a1cdc14c8e7a8ed3083414683048873445c4674317887223cc46b88e10852233418b443991e6235c31980710a0e0acc3788327197e1e3c41f86ab0d62221421c8715131617fc538463391c2235c03888f30fa6242c26384290a7a233441e883f169622143b484cd11c6140c3198317862e2272485c90b00e11f4e03887d31217131447548d98da20c9c88487ed105e3fc42ee86ab087226223e9c8f300e2235c47087d3119d227645f88f716fe23fa21cc4cd08711f4e56087d30fde36642148abc8fa70b2c3e98f2512591f4e14682cb060a44242818faf040e24f43a189388ed323fc29886db191a22740758857117d131619380130652006c267845315f10ebe193832b12b2254c84f893e80e323cc46b8071098a1f4c03883af0ebe13145bf876911632444080897c8fa7238447784c7084e14f4477883d10822d2c5c1882f17ca236447f87d30936301414888c28fa7215c5bf88be8ed3131428e83af00e23dcc4c8875f16fe14c437c89111486261c470801b0102116c04c8e2a8e27116c19244c580e20ebc3b044218d6244621d7c07111ae0ebc47988ef11c223fc5f2863d116a22dc402881d10f61f4c46c43af80e2235c1d7814522062dfc53d88f711e623bc47188cf0566083459586b1051a0b2c61b43af8036238401080a70e8a29ec2b6855d0d923dcc47b88f3117e23bc471809916561ac4718407191ae01c43a4851511c215ac2b6874f14f61c0c5b98421098a26044cf83af1229131628a856d0ad61c0c5b985350026008c010801b098a260c0808916898b14542b6856b0e062dcc262890d123630bc48744c58a6a040446e44218a2a0c9c195845107d510661678e9480e3235c470807112e625bc2638419121610844bb8be511723664458896b14ee)) (q (ReplayFast.packedGroup 6 0x1c612824318e6090460680c70c1640042cb823b0456319c6378c6118b21c2c2a640c7800e3094120803589ee1394019c1bf024500a67ba8855071a0fba003c029037a31ac0038c0d007241846688bfb187206242d1804b236e2fe2003cc1503962fec01981bd18d600d40038c390312168c02591b702b9001e014800718ba01d418c81bd0952127c668803d073a13dc25681db028215140a44035800e317401a8c73018e056c10c41cb806a31cc063800718ba056c0e58c150432001c62e802918ce031c02881bd18d613d42338465095212ac03681e1063201d40088369178e07940ee82130b761d0461c81890b0a0f5c6378fb90eb1086611f81c682bf00f42404035806606f4635857d06aa1e8c817803518ce057c61c81bd18d6168c0c481cb17a22fea0e5c029007a2bd20afc15f0051070e2be81890b46172a01ac033037a31ac2be83550f561e5401480db006906f6014846323da319c2c4803700ea0da41cc835518d21eac3ca8337079e2f1a0c1c39900e9036e1b4807480532e4c06d8c690052070a0b7c68b0d0217f2014cb930f4a31540ee8c39030e00a40c140db8f4a31545c9802901b6077461c81870305036e3d28c55000e317406d81bd0f4a315434a816f09e612a42728219182a0874633822906d2117422d84150b56072c465422989ee13cc25484ad0b0a0f0c0a484590282078c20a421d8d2a13cc254838b0b1e1dfc22d85ab082908665c9818718721e9462a816f09ea12ac641875e837b1e9462a816f1726031c0038c5d02b631ac0de836906e631a45e380a9043205d45fd81cf062613d425586970ebe43d422d41bd98d62e4c01481a102ba1eb441c857d0f4a31540b7800718ba13d425581bd18e216842e5865906361d7c5e381750e8106f63d28c5502de001c62e84f7095a06f460a83190292078c0a041bd8f4a31546358b93005206840c1c15d0f4640bc0de416f82de2e4c62a81830a91072e2c586890bad05be5c981cb02dd0866231836906e2319c1f28330839700a432c868f18de160c3498c6b034205743d688390d0a1a5c6388c690b422ee20b7c183172600a40b7815d18d21e8c81781bd038702c45fd41bd83ca077463881bd1871060e2a28c1482df2e4c254849f0342061c6358c390bb616c40e540c782de060c06381c3172606841148c6a8397225c1cf41c3818e060c0b782190d1e1a4c34b8c6b0312087461c815f807a3342063c18302de031c10c816f0d1e057c63741b98b1e0e7a063c1b9137e070c0c180c70d5605bc27a84e504da072c541872484db060c0b782298d2608620e5c1c30e4231bc063800718ba13cc23184e518d606240d08c39172608f46068cd1007a2f1c63383f108e20f5c58341c3830605bc35b8c6b03961d6c637816f0386057e06389e902be1c2c630421d98ce31bc63584f30952139424f8c69073a0fa41b683cd1609072e0b781830f71070e27a84ab0312320c61c418382de001c06d8c5c818f031c0b7868f18e6031c231871d0ad1036e18c8c14818f31bc639816f000e317418d89d9047e09146308c0d0066211c3d187a90e1a1e4c06382b30055031e1028c5d06362764639823f048a08bc62c8c0d018e3184231915301b60a6c18287ed0fde20bc6cc8fb3161a0ddc7f886cb043905c627b84e5024505be0038c5d18aa05bc0b8823f18e505c662a858702de001c62e815f045208f40cd8183033231646068c6b18722e4c34d8033018e306c1aa825902e1057e2c3800718ba057c3d48793047a303401981c3045231620e1cc5d047a0a3c606416f82de1d9c635416f82de30e40c189be83731c14015416f98c2001c62e89bf03322e4c60d826d18c60be414b89d8800f001c62a819702de056c0e389be800f001c18f8c14800f05bc63080071872076c63182f709ee13d425681dd02822fec25484f303be105463884ab190606e452e8a871522067c31e8c6b0d262a2a0dcc0990e6905be0dc8b93178e05bc0038c3903ba02a45fd41b982de001c61c8155051213dc27a84f308ca118c23484ab095a01540dc819f18d607748f68c1b0112319c2df81db004a318c0a08281007208d46068c7308e21fec6338bc709e6118c2728c6f07e20f5c5ab82db153506e60b780071872077c5e3815509e6118c2728c15062a045c60681c318d616c48f681b90bfa319c1f88c6f0b1a0f5c0e58ade8387001c61c816f03be31c401790110f521e4c0e18c6f0aa203720e1c1c31505154601790110f5a20e43bb85a10afa118c32d85e10b96172430683690dc20f0c1978c73228e319a0b7c16f1829072e2388c7282df31540cb800718722f1c0b785510b622f1c0aa815b08ce119423191ed137e319c0e5858b10b6175c1b483990b0a0f3c634416f978e00bc62a819702ba1eac3ca87a90f2631ac3d88117181a05bc6338723122e1d946398235051e316248bc3c3079e0f5c6348c6f0a8a1a3422e472398ce31ac017815d0f561e54254849f06d20e745ec8585006a31c41e183d718e61a0c63787230b2647ba0b7c007187201542be8bc7005e065c0ae87ad10721ddc0aa84f709e61194234803d004a02240b7803d08c644e4868835318e60f0c2ca86e118de19a48f985c88f6331543d2cbc70aa302d45c9417386e22b6a0b7c36917b207dc6384007800e096c62c846704b233c2003c1730f46) (ReplayFast.packedGroup 6 0x34ca1d9c4b9076511761b4845c963b36fc0548e00911b014c4464b19815a38822e6c4e90b992c3627490fc960f13ac89d476f8ada0cac441876e960b2c148948ef4960b2c140c3906b1d992c166a381851af52be603d8a72845308a457c8189032a351a57cced91b1a061c7804af18a66443a576d0bd1fc12bae85e814095bf1a9c1134ad991020a0a383c0a715b21c1a56dc81b1ee92b6602c80a6800b407c0024a8382f22a0a3b7c3290edd0d461b48350958b16ac1474ac1887e2ba2556ca9b233247d23b9c5e70ee62a6e01790048d2b1a547b84a9980762bd253cc3930bb519fe1cc867f14f109d613a84ba95171a5489e402980aa00a2541c0f50049070e0c481c3237e416a539c03114e529e62d5909294e73ed419b4a71934626b2521ca79082928c608484dc93472c7450e4997940201ac4e14995935a01ac4d24991935e10c44d64989987e2bc24c3cb5d02022e024a7c06b14311ffe501810114191ee62868fba8e531ca44d582cf129d1ca616682db14211c8e39182db059a2d02391ca8b059e2ac2381ca27136a040452445f98bf21c0a293c6f30a4e22cc391463d8a5620b43cc88191f3d10e636e87fe86b318f43dc40938b82132421e86cd0e5210e41ac8093100a02bc1bd440b8a66102a2ecc5d90d31254e146848c812717040494905a0da2a62435c95302990826104829110d6241243acf970a8a3a42049c63d0ce621d440b8b83012525f603589d492f31af45e64977858212422a4c2f50a911ade18d86b692df07b46034639865218e2329c0150ca525b60328e3292b30b6c88a4731a2f63f7c057873092af0a344d4423f8dba08fa4aac7d10749254e10986231071092e152824b1fa9253e16689bc847f12d436b90e6846b02442fd4233846608d480e423d847a08fa4a5ce33009d08fe11f901c8a031b6c28046398aba15b431c4945841a0ffa4a1c32906561dba4a0c33d07d924fe32a8a34926b0bb47f78ff51105222623188892005214e28888528c8313ac27e864087ff0b541ff463989da0cac31c8070925b0fb41f7833f21dd245e22190a48c8f191c7d94477a30611da42ec5c506f900d601a885c8f6b189c3da490b81f20bbc36d8897045a0a1a47fc511114b110c85048978db60bbc575413f85e2140405284b9027d1fee3fd8740910719540388d4a8f3f034478c42d185a203c43cf485388a2229241cc5450d3120a67f787fb8df21d823dcc41d23511ec681a90f710611e96218804e8f3b33e422c473585ca33ca394c63d0e511236263873489171a7441e86ad091a122c82e4333866645e23bfc0b51cbd1dbe20a80708ecf18640d881cc8ecb0c7473047358d5a2ebc4144333841a0cca396c1891aa91c8e16d872c8e431b447a246df8d3e1b7a386c4a3094a16ea35ec32906561034038469b93ee1bec4ff44ed8c9e01c427645278a4e4322340c46321e508961128286822302840884631898e14da30fd18d0bb10a0625684ab0501183610280bb015e3eb2305cd29031234aa1e9c43f07a5175e21f86748b97141424145c98a3a214a2dfc43f086a2b8a154c3a308ad096e3ce82a904b60a7472a459b8d1a220a2c2c585033a068c76545859e6a066476845698a0e18bc219913e8ac720f443940bd817a435a2a8c3030fd21fbc5c18d990d79153682490ba87d316041f4876f0c1d15261988ff3051627ea205c40b028111c607c82eb2261108e08488cc87d316040188336879f399469c80b51b850d2e18e854a8663270c7f989d0863f01ec0c383f2862b14741f7431384de12ea147c5910ba909b65f99191097e29220dcc1b90bb5096e1548e70849305540ab81fa845308a46ab4247911218aa114c2291e0108ee30f86308453068475b421d859a308210cc609178a18ba0b9c1731216338a0e5c5831f5218320dfc2570e3a2ef20ddc58f1cad06ce21189d682d717c40dd859702d600340d941bd837a066c0cc8bb2837b2e340d38c3482eb1c2c6774173879e23fa0aec15d18fd056e0ad8cc882df1c2c5d1415d854231d20adc2a1194900d680f8c0a805300ec0364007800e309401a803b178e00a462a8af501562fea01ac0290f6100ce0c5825b158900a60038c25006606fc6308bc700522e4c01a823718b20a6c0ba8c62806b001c61280350067001c61284f709ca00cc063c24d0492048a019c02918e600cc0038c25007e31cc5c984a9093e4004120816b18ce31742c88c6b07461b840d481728067001c61284f709ca00cc62e823b024500ce60680291726001c612815309ea13cc23184a9095640046338471139606440d48c3918d616440ee85b103be320c0b78c71082a291451f863d146100a60038c2509e6118c27280c718ba2f1c0148c0d0066182c2b190010b2e166c6358c6707e231bc63986e108e20f5c5aa4033800e309401a8029a0c2001c61284f509ca00cc1268c730052182c123859718c21c941a58c6e8053001c6128033049a31cc063803b02a613dc27a84f308ca118c23484e5037e07040448c610e4a31bc012870b00aa00a461c8c6f178e31740038c2509e612ac25684e518ce0fc41eb82370506316412d8b188067001c61284f709ca00cc6068bfb018e31740038c2509ee13cc23184a9095a182c2b190010b3631ac6338c7308e21b8457681931872077c20a81db16c6050404c8aac818f))))) (q (q (q (q (ReplayFast.packedGroup 6 0x97443f485d80d62172482c2c51ff523660ac815304a10446172811091a7196c7a7489382b2157c0a9856f0d9209423b2c31b0ec91abe20e86ae91170b1479b487d858a2462415c469169115461028550890f0b142434823858a234a409c2c51f350956162825484af0b1412b4251858a0942127c2c5049d18e62b886388fef0b1443e478f858a08b408d41fd928607f20dfc2c5037d04be0978fea8efb020466943e987ae0fa23b6c081196515460b6878e8a2f029403880a08627082c2e186e30cea1aac2ff9086858b0b1409742c1a18e3f02097c313025e145a15cca5b163d04be160812f13d60ae44ec82b1059e330c2a846c7952200245a1423b88522cb2097c23b025d0b6e2838ee90ef908ee16d823b06250b6e28b82db06250c06165828d06010b6e65f883f110a0b6c53e88590582278216dccbf10921e2c41f88850a0e29f415886f11a460b6c2ff82c10d5629f417882b90102039c8099015094a129c8298f8301221b1c20b85cd22d11b1e66189bf20e2030211dca7d0a2e0aac11d451781021db21e5c2ef128d0b6e1e58cbe8497145c363413f827e116211dc2c1134d08ce60882da8103020453e413b98da45f456c41158a5a092a040c12f0a6a020408a82c1154104764968a54822b0b044f3811d056208cc16087f70e8a00ac09d85150a8a045411d896d058202044d3430f932a2942119c11d061d02060a28515046602023fbc2b9120a047608e82c10e9227aa156c6f30559092e2268822823b0b0408e89e6847b441403a423390260da41608096823b0b1408e82b90e4e1d6458482b1058220ac015804d11b1047639385150a5a04543fb85431612020415882c10056047444982b116120b0408e8c1d0d5608cc11e86ef0d9a1c9c0408b1111161edc286807504961e5a588c2c9182209f47fa90211505047608e82d511b1014e02980571fcd2c263938b0890270424409801b21c12c2608481450a2a0ae4040852d058a1d643fb9105102704248708813001600640288aec9057152c040845300e9082635882088a4f17044154509820a149a26dc50d124e14243e584db114e1c52554c6551c821032553c9bd020228ba550ccbb134d2a5e7e089ec94fb0ae47b145c78b8e2d0a51dce931d2122966978e67034238fa3ffce631b8202d469a477f9a621dfc6de42db85b6308c58942db85b61ffa040c2b901023d8a1adc4c906b504468d881108fff0b6453f42ff8d622892040c7ff0102229417f8545022a051438282c10a2a0ac44d389e714fa08ec4b6c105078e0b3458589c885ff22943ff808105820ac409dc2f50e0a1d641068a3b021204ec04b89e713ae06cc17f4811902226ca452c081061d08ee29683b7114a08ec2f5896d15750bfe16586d105fd29f64f3908313b928ee4f3804d134d25364a68a4e932b26dc0268a4e932310ac70e496d89524292189c2c113d109c61388312929b26dc0808a28925b28b408089ba920b0b143ac454d8776214a20cc6790d7902061608b5d010204be16089e681031d2404082c113d502063ff80810212153415882c1025e114420c85152181106620c8c2f13c1106620c8a24825f152c21282c9023b3a544f040818a9a1d24160802b009a29f42a682b1025e0b04015804d220a145446c854b01ce11442258e81001604740408cc3132a3f7c68c48d9859e3a544d9447789861ac428584768a9b0514160854c909b02cc05c8cfa8a9b1ffc3a489eb0562269c16a8cc30a991ffe160802a8fdb02dc6d54637909a0cc22e3ca9102022cca24ac7ff135504be0978b628447151c25b88d8825f088c34b87490e9e171c09781e1084904be048820504262c4452a86ef056226e416a83030fd22d2c5c18495025d171e3a78749040a084c4f489eb05620b3c2a644258a2a05145b684a70a8d0ffe28590b687f314540a290b50a8d088e34b86930d1e1a143a4874f12da2d8c2e38543058226fc2e3804f028a081429a82b104460fe41ff9047084a2a5c2188aa0884b268c2188a2a87ff013c31b83ff154e109454b4637969e10945b743f98b8e0514102853505620a44183804f0fd22e0c1fc90471322040451783db14590fe61588291060e1fb440283f90c6e241455443f985220c1c3f6880507f228ec8368a208447171c0a282b10446081410989b907fe2c42111c3a507423f3c2e38117022a051428a86bd040a14d4158804f044626f431bc2910c6d088e08083f9145e0d041f783bb06be12dc47d892d0fa2088c06743f985220c1c3f48b8307b60b544a68a3907f232aa2e3d10517262c242e38213137d2c26109804f1a7a34441fc8b088b8f013c69e8d3b1a220fe42e38a149727104c20884a309ce151a4b6c6970d26084c4b689bf20020e848384b8d80d628724b6c6970d2625b45c68e2b015237ba5c6c0b1016e36d24b6c21312da26fa5c5cb8b1c2125b65c9875503421a5c349874912da076c76e8b8d0342390a5c9c755034206543a480b11c1a076c7078dfd171b05143944b8b815237125b1c21316bb1d544ec4b5796ae38bc05b8db696af02c40548df2892312446e580b11b51124605480b71c2909d624888de84e709cc13a4b55883e10d459a4b498a42042c27f4b478a3e39fa087c0f3021d2d0608482f2880f101c0434b2b8a422c96592811a929304244a44b25824604240a44b1d963a) (ReplayFast.packedGroup 6 0x22cc45b8fd9110a207438786ab183a29041868a37185a29c48978926861b02641ac42b78262044429a8755129a1d3455382b701a214a40738b22856f04440a3908e826304443a682bb028e22b427d80ff0236425c3aa82b7061a26e43249193204622e43bd8c9d01ce04c446f8099088628da186c14700fe1d5484b82bb02360adc06888ad01fe084419082c9102a039c6b289b2856f03445108a5714a6170436880e7148a142c35888c884cb10fc13241118b7e044415b8509056e044452a834b13710b9e2da91e6856f04444fd874b063104462df82b713ee044415b908d13690ade15b8111057601fc4d489ff13fa002481c82c906490ade26381110aa6141c15b82c113790ade088830d0aa5044615b89f7056e04444da870301ce0a9450c91170f3620bc2bc89cc856f0adc15d89a9001201fc1089040856f0aec03f821105ce1d2c1908009137626dc2838c091349044628782b7022216fc2844111822216fe15d807f0b7d0ade2878a49056e0446287826d149627dc4da8a3d0d62041416b81111399143e03f850f057616fe108904a8a1f16fc287826d16f22a0452b45bf8a1e16fc0a182bb00fe1cd43ab45bf8a1e16fc4fe89a913fe141c43445bf8a1e09b415d85530a0e14e441e8b4b0b7e178c42f8b128bc701fc19245bf859240e488b89bc8aa7154c4dd45b58c462c1a287c50f056f050c15b450f8a1e26e4287826d16f214e441e8b4b1aa5143e15b800913760adc136889b108220bc00489a913661ac47bb450985722aba26ac0c90975127612b80cb04a1123e2278940808b01d457a907500890ade03f82e7056d0f4e03f8b0e875b10f44ca4325977e0c82088d091228a42a203fc11100fe0aec7ed431b937226bc4de86cd086a141443f43098a0a140c512411180fe1d44088421b935e141410d42978c5242644568fc708fa421a088c07f0ea60c6c4da811106120c6c1928a6d0b7e29a452f86f30d9a131c2829175052e2fb2192c28905ea26e419282bf153d0c9621f85c3135e26f42829084863701fc3a9811106121c0c184828905ea0c6c1928afb09162bda192c28905ea0c6c2638ae309161e0c14b8ac886370c6c52b831d8916293a18dcb11098e0414245843f0416170c45286ad09361b3c365883d10862d2c43d88fd11f228bc8aa87f9091e175a184c31d00fe18a415d88ad1f8e0c6c184430b820a0b5c52d87db16f50c268438125849a0742088c74700ff01fc0a182e1024a32745c2874b05120c24185891d123e0442185c14306160b6431c893b02210c2e58f89ca8613049403f8143193a050c10b82bb0c720b9408884df02aa054c0ab824915ea19da03fc30914aa0c244dd829706120c2c03f90ad14b10c2618e82bb024a085c184829706160c944dc834b0eaa0ae615c8b808697141c3094325852e0d2c19286f10a0e086e26389bd135e26a48bf843504350d2e14b830d064b1d54381430d8a0e131c44d8605107a2d2c3ec430b8e960492184c5e30c4609040e8413f93ee26a424589fe824b0c240a18c9d024a23cc4788110824b0c2415d812506160c240a1813f193a24dc49c811086170c240a18b8506160b8414489c11666272a185c3090576049409fc3091fda0bd458883091fda1b940a18c9d0b86082c5c28143061a0c6c3ab84df1f622bd425384b7027e3d2c62f85da827f050c09f4309852e0c2c4fd8309064a051c15d8eac864b0c2c18cca551372293c52483d3222d0c2e1848289061627e418c81470e9a0d2c20b84cb0a6a146c4d489ff02023f344f888b5212e20244f74319861627e415d828913fa27dc26386ad1082210c4e0882f10f6170c105850f0bae1c2c3b2430b8616051c1d6830886170a2418589b5136e26944dd843f0b861c82185c30901ce0a2417a832510ce178c03a830b0632002452389cd129e082c16b8d6c864b1c0c37286d1098e0c9428388950d6a3d1435589cf202a304a192c4c70f062942184c30913f60c244dc8309149e1ba41848a490a2a051c52082d7064a425c6168a2b0e9a28dc2848a56864b27441058075171a176c5968a1c86130c244fc828913fa27d418e84d50bc62244068907886131ba4184828913760c7459989b28613040416b80f10da20aec144831d193a178c068830908be130c8cf811d1496274c528851f212e22b42e18a1f09f601ac21e849d064a110c51c4309947e28f44e58a250416170c84b80750bb616d418446e98dd22de429a826d0a7220f45a589fb222e26e2374c2890a6a09b437489f913fa226c420882f09aa27d2374c6d1169e2d24004889b108220bc2ee86e91556170c5314b4f9376041416b87830fb62dd25a4cb49136e26cc28386d10d6210fc43f4b4996661e0c51f4b33a33e03442f14aa1886a2a82596c5c50613364c1848d72914b131c2e190810d591c862838720833722940cd8d29034e3912591ca25020226ca553caa714ad2c7e4e889d5218a274a532c3e503a126264c48a64962726f40048a5695c70afc57145538aa6295235ac5070d6a3354588c2bf1451066e452819b033234ea540c539107a1a741608a80961310e42b941c583a207340b481c4954310fc54f4a7d964614e24cac20b22c525b627787408edf15743b744d5938227f42e184d4928f18040fe492d81de0b143148767120a07440e68169035e15cc44084389233)) (q (ReplayFast.packedGroup 6 0x2c0209cc02b028e122c537810905ca04e20a3c6d3005612fc28182648273137c09c809109322bfa08ac6cd107a20fc4208b83110a20bc08a82890bb9045637790bb0fc60ffa04bc7a70057278c01582b713b2051c04b89e7022a1ac428582bd01a2087436691271191087610e89ea857b08744f589e3056e27640a380810a2a047c08489a713c60adc4ec875513c600ac4f381150d620af415b89d9028e025c29389e4857b278c15b89d9028e025c26489e6856f279c10e89e3005627ac16782b3056d08764f1802b057a27643a482bf13ce0454358850b13ca269c106821c857f14540408109028a047c06889e70056045462387cb114e216215ec74d13c50aee162811a85730c2430242b780563a5408a429f82120a5e28d82c517910a1623787d10fc104564f08115134e098e0a28262822b04544ec814704c702047564115805614d408084cb176e098c1598105059a437c4f589dd118e275c3a486db05da279408a877d087a276a131c02b07b622e43bd8535020227741598b151062251404889df225a2792125c3090a71086e3f487ef102e36649074217a2be27a2092c205024a04c2108c519204907f6330865d1dce3c3c0c38d9e82ff05ec141413f827e3d2c7a9865d1ea904fe09f86670cc23d5a09fc8d31e9904c65c886650cd63e9a092c6630cda3e92088c111015602cc6ef41119c4602e46d640eb87720fba049c4e7101901fe0498753024a050c03f8a4900fe049409f8093024a1d443a3831d162501fe04980eb00fe084416f811111d604c4381411180fe03ac16f812501260af410887510e8e002407a84c71fea14844de88bf134a26dc37986cd0262170c10586ad087e22744d7883d1082210c18486af105e21ec53e89b1062618d408841319fea24b2075c125028603ac09889a881d704940a38125026203ac09fc143137103ae09280eb0262024c0a189b5137a131c16c86fb1f821bcc28188b9043626cc6cc8629115e1ab44d6848f136d04c60928131027e051c4fb413f8262024c3a38125028e4232098c125001227ec092800901261d1c52d8a56824b024c3a98131024a16fc4da4125826216fc4dc8093057a01fc3a881310e8e084458785bf0642049409f8aa10592054444c830882a31b3426391bc827f2a845428aa315622ad428284c70a6e21044178cd514d904c603f8093057a2c3c0498753027e04c407582b8827f04c407580930ea204fc4fc848b165104fe52d813101d6024c15e830b222e0a5c5a5856316c104c6049875301261d4409889f901d6049c09f413181260af4075875105ea054415f81310a420b745af8629052e22b438d8fc70e4a2c1c5bb80d119c905460758093057a054452d8521130e18a414b88ad0e363f1c3928b0721322dc457780d10d56105c1968717098611e422088211c3a2daa0a8c4c70f05049629086290e363f1c09287248263296c5be40eb8e8e024e03f80eb01260aec0a38b0e82573fd409540eb81d6024c17089b9026203ac524413181d604c452a412b950604aa098c1310a0e03ac309413180fe024c1718ff505761d2c07588f3149e10fc08283fd107a2d2c40b8211161e04c41888a371f6e28aa098c0f50caa136427484fd022325dc4a340eb81d6292c075809305c2044400489ba81d7024c17080eb0e06024c08880eb02a2002407a84c7113621243c58841100a20bc41f8885107a2e0c283852505c22c4c4d781310dde1b3481c90e5086a085c1648635134a05fc4d983b10d560c6c37187010fce26b4048846f03f905fe4428f11053e0ffa0a8c0eb01260b8438180930e9603ac08884c70a0e002444d883f110a04c617082f5162226bc30486f10e1e1aac35883b1136503ae04982e1057601fc142813102a2039c3298f7d0fee1dac07589110eae085c311890511020b7c21c81c481d7054404982bb01ce3df43b5807f0fee092c098828511d62934856821105be1d9c0758b0882a304c404982bb00fe03d4449821105be1d9c3ab862314ee07440e6890502d206bc0bf4131812604c415d807f061904c6049828505c226d414282bb0e96098c136851f1432291c51e85c1087a1bc4082850b0d6204c40a887991122200c43b832d1066232c24d84970bfe04a41bd80af0ce9098e049828504da01fc1718ff505761d2c52388eb147a1bc4082845f0a1604c43cc8819042240b4519842b04c6455431e863501d60ea47f7843905262eb2098c6b10a16147c7ec888502610a1604982bb00fe0adc3ab82170c4629dc1ef81d1039a0b7c3b381af01ea24140b4817f950605fc44086d705090ade04982bb00fe0adc186c0e704963df43b58934856f0aec04982e10222002437889b3098e226c41f88851fb2141c28f86b10263311c239870f01a20cb42ff889e8223024c15d83d2812716fc09889fd026227ec08881310a6a024c4d4810113e1024e0888131028e1d544fc82bb0236034415b8529012603944fa4093857608441ef86ef028e22b408590970eaa27e428a8c95119e27bc01280931fc627ca15bc11102621d344ff41318b7e04c452a8131022214d408e8111061a04c415b8755028e0aec45688f511ee294450f86f3012628e464e8fe31fb90c3609881110e9a296215bc1470a6a425c08e4131822204c43a687550a2a051c29a82bb154e253437782b7137228ac811850d0c12) (ReplayFast.packedGroup 6 0xaa171c629005507160e2802a858f042437c853111c6118c16385210db643ec17780f90816479c3148af307760b8c23e88ca86f703a480943218a2e0c821acc291196d0d2e5c7802a823f0b1408f43438a42239219dc5130e4904ae2908724800b40bc0024013802604aa0e2c01303890cae00986008277004c09d432980262a0a193c01315b10c960098af08643004c576431d80262baa11fc013047d0c6e00987b48633004c2384317802644c2189c0130f210c46009885a861b004c85e430b80262e9a17fc01318950ba60098cdc85cb004c60f42c380260b0a171c01310dd0b860098e9c85bf004c44042dd80261bf2074c01301d10afe00986d8857b004c5d642b98026405a15bc0131fb9099600983a684a7004c7dc41ff802615ca012c0130049073e67f81851a0106ce0e481b3083e10a45ac41c9885610dc21f8b5083672d9421a8b5282a3129425a83a307ca0e920a3c2c51e3d050e310802a82731b6c0aa815905de03e41434117822e040e1ef802a80e3072401540238a2a02040a291ae8043004c0ab87708037358477f819d1d81004e00d88f7004618e410e88d7043a004c53d80210292013445f4023802629ec03f40218036267c0098327176e29ec25e89930a0e24c4355821d0f9e258a00dc013064e1b144984013820601c400d801308961062009c01b0aba004c2b581430c55006e08181ff003600840a38f72804304e4009801b020607fc040856d0aba1b24038911102a200844b8897312ea182418b82b31f25008608181ff0036004c0a883270046267c4c7899b0b820cbc21780211f39008e09c810301020c9c15980230c1240dc7c0832f1319008e08180810ada157400986c9064e262c011825282a315740818071222204e4040856d00261b244c182b9130225fc4b585c105663e3a09cc013027208744b2401b8036040a09cc139028608744ae4143839e040a09cc3c30272051c10e8142828f157408180710aae44420a1c96312be256c2d489608273040c038874908961af431a81390eaa258c4af896912b643943d7866e82731314081c01300e20cac10e81510286040c4b2896312be2574358886312b6315c09c41038286054403882b7036618e432786bd082e051c41e8103057a0aac13242bd969601c43278943012218e458a8914820705440a182b7036618e415e80710c9e0cac62b8102857b2604155890c8207040c4c6886312e506ce0d988ee85730bfc4c041b382860adc0a881b322f22104417856913022894622892a856f004c47b410382a206cc26386bd082e14dc41f888502050996358890e8287050c09c41b38026140c283898e82a3004c10e876102860afc31c8139802601fe10e87608047004c1d789988043151474d401b80e2112c09c40138026006c29a802b04ca0af200dc21d002600840388023057e006c21f84170d7a18d4327896112262674301898a8037008c00982bf06120874010801b057226844b482cd020a2114388893c8037087400980211212246c167801a80470994015401b8026008448a890f123624442818150802701fc0a2801300e20cac19480a51485004e03f802b0aba15940118071028a1d3c2e981090a420b1c08f8b7300260cac194801b014a105409e806f03de07d438c81c90482186c461407f805601fc01086390ebd04a60848145042d008e03880130656008c2b885171f9500863a186f900e214bc232832b0a4213fc07f8b7f056e1d1c015802104ca0afa010c02100e215c432a876f0d7a3fbc0488417036620f45a58129162a03c44a841b3957a435c4c6402180e2004c0118021003624544848913121e3ecc42487f10366209c48142bf9162264a15bc53516fe0adc15ec8dd11e6040445f42b780e215b42b883290aba220c48b42658c52147c7f2425b858a073210ec07f0055085e0409106842b0b1c01541cd839a00aa0e7c071064e0cac87f4147861214ea0a1c071088a04e632786bc81e713ec275844d07d502860e7802b858a00aa04bc8490fe24422015c0a113d2025c4ec802b01e627847d9883f110a21644f340f3853e051a050c09713b2051c08485330056148409c86f901422784231874313ce2794263820d0d5a210c43d80f30e4a17fc55d85d7068617044ed40f381421b144f040a1805614d404b8521164a00ac7d9884310f6051c09c88c716fe1be4290809713b2042406887c30d561c943a185ff13ce279421f820d0cea472c06f80e30dc218d424682c901421dd204bc09701e627a43a389ea81e7025c4f5802b0a0e051c0a182e1201a0ba44eb84b901e6137c4b7825b044e1bfc3508b850e8227843a581f713ce1ac44f28e510da23a5c21f891883670b2c3b441478056279c26389a7027206cc4eb91170f062d2c4f2883d0e86051a0d9c139134e06cc4ec802b13ce00243a3874b13d2279465f843f108621ec4df87f90c6a3fbc27484fd024106ce01589e70012013416689e906761be43a189df13ca123441381b2827327ac04bc139012e27840158215099a276c58188ae842b025c4f081390056414410b41398272269a0a3c89b13d104e604b829f13c104561628eac812f00ac25f85030a7220f45c1809713b22f944f3409788d60bd42d28097022a0b844d34115822a191c0154115827200ac4fc8fb30056140c3028a6f0212085446689e9022a))) (q (q (ReplayFast.packedGroup 6 0x12641dc84f909be05340a287490eaa0bfa198c45107be0fb418b808105ce039c42a815309be087c06f8241049a08dc0208499077213e40a681450e921d5410981cd06620bfe4aa82ff21da0c2c17982331bba35f405b8cce86631d248f68055093607bc13e830b04663bda18bc08107be084c0e8430b8a9218dc50642db989a31443858c4282eb13d4279849702ea3312088c1111b9e385c0568f328563014401040b385b602cc6d180b91bfd02ce0599032844b04bc01384bf074e3462111c06b0f4904fe097804f074e11d468c412f827e0c5a039c64f089601cc20883bf09f6139c209836306ca0ed423f875502ae04bc24682210049087e07180df004904be3a781570426123410f80250446037c0df812f0d31088e0748e80844303d414c421f856205ac2ec416781be038c01040cf8106055c01082df044901ce03981d703d207b4041864f0896055c0678167075e08fc110821f0621088622583af047e088c25b8221050d088e233864f0446145422583af047e14b420684fb0a8612ec24682de8447112c1d7823f043e0c44110847d04460a1a10fc3630d0e16ea0b3c08103a1033e03981d70102074403981d7014a07a40f68687043a1d24119844b043a0a641ba83311bba3cc405c8f6c80e7075c05281ed0146193c2258749056205ac34c875511fe149c20684e709e613ec10f8233010602040ab8167004201cc06482b880e701cc25291d10d3e1a9484d830b019e41d462f40738a5a12ec2a184cf00e61ffa10fc44b03ae193c04182b103d207b40518157047e059c01082df043e0a1a293c52d094612dc254835d0c3d0ac62cb82b08a07087456a44dd85c60fb225fc4750c1a009a24bcce919ce13fa23ec4a5189d11d6306884c88073cac6e583d71e4d0ec615e8740832f065c6b943a7816602b4682413f816204fa18bcfad01761fb2180c5af0635069e2c281a703423b1a174c6db050d069e0d3858485b739946e180ab1c090b1e21a8437148d04fe3068fad01523752090c2c5024104c633a91e30a79049609f81250cd204c2158c5910d3108d62dd81fe805706bc044401d803a00ac52882350a2a146c5238a3f097e0b6c3588a4e846b08d41588a46846b00ac528821d14160b1c4db823514a60514011906f01a2293c4fc828d233e3f4a158c2c7136e042415889f905d2048e162812285d30b1c4db823514a60bbc07c8f8301360424476848d0652242a158c21d141600ac52882c7136e042400e823514a6137451a8c1710921fc41808a4e850b0b147bc4211858a3302015c21d046a294c10a8745042200ac0688b2a84230ec411a8a53149e007416389b70e8a291c10e8a0b042228a443988490fe2148437c810911da0c044fc82f105d203e487d8467081500ae10a823514a60b1c4db8745148e08745058211145221cc420882f0a421be44768725149e1aac26387c31fe228fc01589f88423085411a8a53058e26dc3a28a470a421be4084853111da0e9c8f382e30d5603443e18a3f0d02084407280e108fa0ee41dd82bf11960c34142401d85620b1c4db81091e2e28fc16389b702120ac411a8a530806294437c8497028a291c00e83a70f3e479a00eca3f046a294c16389b7056208742018a51092e05145238fb3107e3f6425f85030a421be451485290a4e2cac06887c3226a11d43558a1b065a1c9417888ed083208d452983b1057e007437c82c7136e04243a084dd062e220c22c84a7096e18b41ce4529858e26dc29081090919149e10e82c7136e0ac424b8145046a294c5058a471f66210441784bf0a421be4084853111da0c3417884dd062e293c4158c850ca217bc4148725198e27e224bc2c7129226da201c21d0566282a187c2c51d110b1e10e8a0b061e291c1638a5108060acc08282c714a2293c24b86eb0d561ac460e8a3e892f0a444e74403859a282a187c21d058e14d40938a0b02920c3a163c23514a61be41628521058e1b0c1d88724858f08d452982c70e8a291a163c2c70c6a08d45298403127d0b1e11a8a53058e293c2908a0b058a1be44768745148e131c293872510461aac51f8fb3108220bc7f884968a4f08d45298a4f0e8a291c00486f911da106444c82bf147e1d04164823514a61d14523852111da19c424bc2c313f10b1e11a874714a508d611a82c7136d08d610e8a0b0de60b3c2938a290a5214148e78873090620f44fc8817170603e439584971cf20bac51a82351f0514a60948a468a4f04242938a470102051445645278a6a0874869451982120bd616288ac858f1c9c16382f50eb2293c3af81270a6a25348748099146a143e17188fe858f0874505402b858e00aa1a1c34300550846108802a8a132e2401542e785ce00aa275ca650055137e2a6802a898b1904015449b90d600aa18dc31b00551266429802a891f1d9c015448d92ee00aa188c31100551216857802a88f3411401544739b3a00aa238caf3005510ee21d802a85870b0c015446f890a00aa149c29300550b86170802a88cb32740154445906e00aa21cd1970055094e129802a885f186401544198c2e00aa0e0c1c10055059e0b3802a836b06d401541b7836e00aa0d8c1b1005506be0d7802a87ff18540154213842600aa1efc623005507460e8802a87a7189c01543b18c4a00aa1d7c61d005505a60b4802a838f071c01543a78b92) (ReplayFast.packedGroup 6 0x379c0568f87058a097c2ae80491c4e158c0da8f210ffa1eec8038de7007601b402a807503060da41c68f8b1f0211f4018857b04fe0ce22aec2c50092389c6c780a91bcd097e16280491c4e3cfc0c6c0ab1bcd012616285691b1e012479f818d0399012616285691b1e077478181911ed60b142b18d8f03ba3c0c02485651bce075c0f08f211ef6179c03d81ad0f761ecc0bb825f0ab915a654c85628acb0b142d385648ac7158c0d2c1a503a30b140e841a5858a06922b2c1dd1e05158e1628e271bce15942b180a91b1d158e16281d10d2a0b1405081d11db63e2c2b481890ac515a616280a103a2074c1628edb1f1615f46f3802f0ad115ae1b487168ad315d47814565858a389c6f380ad1f0d158e0e98f028abb08ac7af44ab84563daa13fc2c50486090413f8f92831b0b140c681e91e0508d625582348aa30b14743412b858a04aa26fc2c50ca506660cc85511d69064e0c9855c834f069c26f455da3ca15743968d448abb06843d045579b0a35fc1eb8d068aa742547ba41418a66042431d814082373254074811a8a9b327c6758c8b0cb6324a2a4c6bb0d8207fa29ec2b7115914e67ba909710a907d67278ab90cb607d472342358952119c11a452996aa2cba0c9d1e5033e064a198c3311dfe062476a45279be237bc32d8df28a13381c705865b1c11139682f8d2289bf360c6008d44897f12fc33386611dd512fe771865b1dc9127e0c38d8688f30afc3a0447583660f3a222c0310b020f5c80c43cd84261d82174c2df05d10e660f681f10ff50cc632d84748503054c0ab8070844f0954409822683470a040d140e581ca046a129c32b20f60092077c0ef04a50c2e4cb811d12fa288217dc0f505f50bfe195897885f7042418c42db9ed22c646ed4195832a3ac20acc15905fd0a0e1418eed030e359a141c1a103123542140c2811e0e061c6c9428183420cc20fac1a10312357a0d1c1a31dbd06a60ca8e3c834b075c05041a39d7206546a44193832606a469f418b8d8e2cfa0bfc1d9014105d676390671ddd05ce1508d6682df0b1407391e682bb13dc44682b682b705cc5ef8beb079a2f8a09dc191103d00ce27b84e5024100a616280330052118c126813a806700cc01484631eea13dc12091e6806700a40198463046e04ee7ba84f723cd00ce019816b000e14a4044846300523dd4019815308ce0c6c25584ad02fd00ce10e84f509ca1c9423180291eea13cc1f78509089a1d82014c4bf058a05c4126815b005200cc09d8c87192e28b41eb8bca827712fc16281710482093411b815b005200cc09d85ff02d2054c27b846709ca057414181a50346062c0ba82db0b6207fc0b781f5036217f20b7c16f177507d660d81f505010a0e0ae8033043a05c412682c5097e0a0c2938aca850705741b484bf058a05c4120824d02b600a4019813b0bfe0bf417d8cbd1972160423c852709be29cc03c81ed1805057625f82c502e20904126815b005200cc09d821d02ba0bf465e8bd707ae2b9a0aec5ff16622b540d281a302ba2f7c66c8ba9073205ca0aec3cd07ae2f8c5f38399170d04ee10e8ca718f232b465a870b17a60f5c5738b30805305c411b824d04820b1427a84e50e4a05ac003852902e208dc1208029095612b41418089843a0c2a014c4f502e20b1412684e50e4a054c23382530952127c2d88028806705c411b8241095612b40198281050602240f38006811305c411b815b058a05740b88237058a0904019803f088a06ac25584ad05060a0427b84f308d207cc044813b0a79111601f82a1035612ac2568283050213dc279846903e6022409d8548806700cc29c80068067056c0b4821d02e208dc120803f058a05ac6648c8f1962329417e844500663132222c46708d211122a4cb9b015e2ffa29ecba3015e300a29cc171046e090429c402980520e8a29cc2c5043a0c2c294c529194d056e0b88237058a0da40da81c1000e056c29c8cbd098a2f5a29cc5390542328229cc4c50a7114ee10e89c28a730a845e745298542326a0b8c2c502e1149e26f83d719be1c2c65e44df97ae1c2c5f844c58b020f5c57c44bf8936113422784f309ca0fc610e83f105c61d8224dc4f309ca0faa24cc17d0b75109e0d48426892f06142ba447f911a01b223ecf6b03263c0a23bc03f023511d623a8ed303123bf223ac193033e3afc32d8ec08837106c85144738a0a413a228d0eb0ebd0d2e21e885c842b08541a5433b806e2f52040c08106750f6e0ac86a103fd09d61628274874f0874262432985221b9a156c1550651047609483db074e0b3c040869d12b2041445087df023a0acc6ca87b9055a08142ff81ab039904763a7814d0a6a04721edc14d0e9e0e9c16789b90a6a0404366811d0a1a0acc61788110f6d0ed6188821303890c5e18b81c6874f04a40a689af029a0e9c512874f0a6a0ed408e82d505663a521dac14d14550e9e0a68a2b04c61d3c0a68535023a098c0a689af029a0b541ed88bb0fe21c444e342f7902a11dc17b9186866306246ac43178d1e028217fc56f0d9209520a6c451029a133c265831710aa0b9e1ef83ec82db076c0f08062829b0cc40b6808108a20b9c1ef83ed062e039c120823709be11cc0a681450eaa084c0e682ff23da481c24d81ef04fa0c2c08842ff88a20f7c1f6831701020b9c073885501be090412681530082)) (q (ReplayFast.packedGroup 6 0xf3610e83cc873308741cc418b843a062a228c21d08a1187610e861c8467087411942bd843a0af2391c21d152d171e10e85c6892b087424a4721843a2d0238bc21d0e451c0610e87288dff08743fd46fd843a20a237dc21d20511bbe10e89248dd7087449046e9843a2b42373c21d120d1b9610e8922829308740a446e1843a235236cc21d11a11b4e10e8aca8d9f087459746c7843a2cda360c21d16751af610e8a048d77087456646b5843a2a1a357c21d16691ab610e8a068d2b087459c468f843a2972340c21d159d19fe10e8ad28cf3087456b4677843a280a338c21d141919b610e8a088ccf08744f64661843a284232bc21d0eb5194e10e875c8ca308743af464f843a259a324c21d1689191e10e8a8c8c8708745444641843a29fa31ec21d151d112e10e8a90886308744d542f3843a0bca1d7c21d16850c2e10e8b3c80e71afc0ff406f80de084c039825a80df1a1c03788870252087404b87490896053429a830b009e10c4517811d092901be1d7844b029a1a3c33c81030c7a00ec28a806f20c644448928051077e03a415c406f80de43e41b284128c7b1a3c03981c68353393c0d081a8819b1c34066457188c600a442a4047843a011a08dc51b023514062b8868d01720a52185c21d0615135e10e84e30a660524090447d8742025a0acc55f02a60562214c1e9038d0a96152809688431cbc73142ab876e09868a1809684370b2c146847c81e3096c0e385970c55025e078821b0842025c50e40f184c203c43a18a1e8437086c078c0f10039086e1308743043628642108a1f0556287210dc14d0a6a268a078c0f1043604a450c421b8842086c1658953143903c64d68421041a086c0788a1d051a135a10dc9ef043609861308a208437108450e821b078e271210dc429135a051410d4429a0de26b2183c6090001086e1e58091084219642148a190a02285410d845b041a0c1c3208421041a1964280845b08520f2c17786f917b618f47a14307860e15e414481dd112d190621082b3143d0bee0f281f105f518f610e8421041a1964280845b08520f2c36d88290732079417dcf15053a15e2130c26105f6108c10e87270eb208743938421023a1d6a2fbc0b50ae910a650c84291cf2285217dc42104c2051417d426184c2108428782fb85f62872287c11d0039098621089ad0bee14d4538820d04c2365450a850f143d17de2458a188877142c35885f688430874500431585c60c5217dcbe51172366450c8cbf1f5e3ecc2828a1f142e10ec50942638a420b0a04bc263012e0bec5498a95084232fa17dc21d0a36098c073861c812f098c50c809705f640e451042fb812e0b3c510409784c6025c17d89ee891b03d4084848c85f704e4084870505ee13a417d448d891a0c6217bc21d20aa43ea04bca19012e32fa131c263234e285c4d686b10046051406882f7188e28847ec906f11223fc44f7426384c626b217dc48d05f518ee084853321f62f041e54499843a283a14cc21d05310d9e1b384988c730f7c0e84637835e071a294c109063907ae0f580708137026c0d78fd681fb321407e423b843a14a421a823a8c530b3c2dc8f248c4f054c0ab82148c4b13ec091462389d213f409045b38b66195a162c2c5168d046e162811a8a7b0b1429e40e5858a039216dc2c505b50a06162828084530b141144477858a11da1dac2c507690c5e16283168c430b148f34439858a10e230fc2c51929121616284848c3b0b145924103858a040a049c2c50125186616288a28c2f0b1458241c5858a0712275c2c509d518561628b1c8c270b1484343a7858a0e9a306c2c518c9123e162848e8c070b1484c4601858a3e222fec2c51ef90a4e16282928bef0b147a045e3858a23a22eec2c51e2517661628ca285730b1415c45d7858a37922e9c2c51e7517261628f7e8b7f0b1471245b5858a3a2a050c2c5014101c616280708b530b1463e45a5858a3e122c0c2c51b1915e61628f3c8aeb0b146f14573858a34222b8c2c51b7d15b61628ed68ad30b146c54565858a37422b1c2c51ad515761628dae8a9f0b1478e44e1858a3472255c2c51af511f61628f6686630b14640430f87763f1212ec88304b90af62fb87c4852b0b1474241c7858a071a13fc10d17d1097e198819f097d07f655c81fd1295097615f87fa821f043c0f091b084430b1427041cd85ba0af43ad418d85da0ba20c1c22d078105fe36490bf1641012610e875880030b140248f3f000206347134001858a00047c881f1058a0734024c2c500023e440c182c51bce012478180011f2202b40548f871b1e05fc0da867f1f16078c110847d04563242110c2c51ef600047c8867f1f163c842a787d7192208e47c984ab04ba1b8414a417f858a00040bf8f90830707947134049858a00040ef8f9080030b140008f870ac6379c02480b71532363a024c2c51bce00047c380ad1c4d000616280491b1e000479f80b51bcd015610e822080930b140008f3f0ac6379c54c80ab1c4d00062b181b5058a3c8416285e71bce01ec0d687bb0f7e1ecc3c280551b1e000480582c5061e087402a8d8f0bce379c03d81ad0f8220ec2a28697151611647c583f50b42434c3214001858a0124000802d0062299c71d8f811e060e348044055858a379c02a8f0303ba02a47134055858a01241f9807b1bcd012616280491c4e) (ReplayFast.packedGroup 6 0x133404b436186c2025a1afc35f012d033e36b80ce838b0a040e2404580a201121ccc65900fd0dce382860e8037006c1b98d4f03223b521b9c185093d0c76229809680b71474171805a8633113404b42b18562342c0568d1e856302c405b8db0815f38a46f480a91b21008601082b1015e02d46d842b19a1602ac68f427b81f60ae212fc66b0cba3ce20e1c4f1024501d603a852107060e441c68373074e3aac01e90db0d72097c14c803d1d560e9c1b9838d07220e0c86d86b904be1b0c86c86f909f213d4309855f06d2011c13988e104d2408457a831d081e0744050871b0292084c0ec839903861c5c15e860104d60a6c7b2426b897e0624785865b1e19070e7cc88751bd23c1476e8b27038509a6135826884bf1b0c128804721b213d42ad888b04ee127437c84f90c26157c1d0827b04be1d3c18c81490c45097e3288547028a074405082b103b2103c1cc801d164e0af412f821d1dc10e86023847e86e7057c86d911e86df044436e808883ef0e8404b836f06e607dc6b8437386da0dcc6b7436f8742025c7a58d7306de3d221d3cf7515b622721d1c74d1a6909d61f28480819b033413a4399803a0e5e21b842b14450dc66f68d0d1bde0e843a5436b888e025a193c28d06d50ba60d881c685c314d424a811d154d0b5e37f86508553262452f800915c90a4e37282b3126d069e106853a832f069c2138585032e353212ec5af0b56104a0ccc19902e9091616582d70d1d08f61598a6a8477087c15c41f79e8e0dc47a541f38c5a19442ac825c833702c405b855c827715a409d85be82d310f42b48151827610f42df413b816202a42ba40bb8746025a059c44f012d016e37c90d8805300a402d8579016e159202dc0bb0bed00a62b18569017215ca010cd6d1ba602a470c40138576008401c8af50552004c05980290d1a01fa014c2bb00260aa4010807501660e5c01c806d03a2096c014816900b606c44998656810706bc10f405b88fe13c426b402183e60082019c0df01c6145a010c0330e620aec010824104f9008601987310c460aa408182bb0276037c12080e3048a07440e380210be2020c0f481f100b21ffc02d815105d20a620a8c233057a43b436e819b06220c6c83f413b8f1e00ca02dc741050e08ca019c77f02760a2415d80e30066037c073804703ee1cc431180130206024c17a851f0a7a0c3c02d829303da0cac247825b038e0f7c11b871304760afc0a883130e4108ee1448327011104ee15d80e301be1cc4081832b02760aec14480e301be07dc3988623002607b412d823d0a020bf411d83cf05c211520f9c2bb01c6037c39881030a2d04ee14481f70e6234bc6dd81ed03e607e47298e49027639aa170c2bb01ce038c1ef848105c208dc126810307321aa4188868d1cdd0e6625284b51cd90b860fb873104fb07b40e341f78efe1cc4154801302060aec1cc81c7046e022413e82e103ee087c30f84e909b2195a1ccc2bb01ce178c39882a9002603440b3805b05c208dc39985030dd21a04462867e85c31cc402d827d01121dfa154c0130576233427e810b05c211dc12684710256050c11e82bb05c211dc46684fd049a04ac0a1847102060adc009809305510b8600988cd0216043408180930576074421c874708ca087c11e82a980a202cc3ce84590e3a19541d3423d82061cc4195845908e903ce15f839880270b8410b827903a20aa428a8103057600e415b84cf01e608f4216908b0b26012410b810d08ae0f0417686db0f1e004a079c3e501e601d2170c51505520b84267c4cf0a8d0b8610b827905760aa40818039056e074427b871d0a5a150444682e105320944352888a8553085c08681030576087c10b84fd04f2071c0e881290e6207a40f881ed0ffe0aa42ad85930b16212c15e84d908af0a6444542a9842e09e428a84fd0252071c39881ed0ffe07c40e885f102060aa43a087008553129449985470e4a08cc34682e10c5509e610b84f7025214b408182bb08ee093411b82b702d2090429c82a90efe1cc40f4805d00b209e425d873103da115c3ff827d0e9208ca29cc539099f133c03a45398a2a151c10b84f70a5a040c23b82b7111a0aec126816900ea4414223845718a6096c2f587390b65115e0b5861303620ffe49980488553096c15d8477042e05a407385390482040c15b823709ee145429680930efe1cc402e805900b609e42a384bb07fe1a3449980a30e4a33dc15443ff821604342b083ff085e17ac1298457051e0e8a13cc2790111095e2d181892371095612a82568eab10dc2158adc8ea701fc32886f902551d4625382df1ffd19f633e8ac48baf0afc32b425584d6095215ac71d00fd08ae11587551b9108ae0da8dcd038237d42eb87530f761ef43a887b30fca0a741508db51bd6376402581e3047208ac6fb8df91bc2169c902870b02ee0a2c15a47558bae06d46e681db053a37aa3a8c1b51b9a175c14e87508ea717942eb8851053a36d43a8c1e11bd51d3670180a91b811d2e1b880968423050c3284007800e333414e82108e8f0b8c0e8442d83a210b40e3473583820fb20c1c0130306087a009c46500250d761ae80968e5f1484246472d899e025a17bc2f709d21232395c1f103ca071a394c1550016005402d831c8e4b0f7c1718048843b3dbc0c28f0882b715c40ad41cd843a073212ec21d04b9)))) (q (q (q (ReplayFast.packedGroup 6 0x35fc68d857b08120ce422c83c314e5083e2568d83041e186c6b482071b0a19a400e84ab0d06361c1188ac30fe908c66c284ab0e16362425582391aea0a8414d848f1ac5083e6b48d831b0a19a400e820f0d0613ca107cd8505f21ba412d8d690cd200743418d87082e341c0558d1b0dd61bbc2f085a10aee19a42558231041e1c2c38483fd03da1f1c41f8d7d0f9a213c14d87790d96118217ccd6909560be46be8d0704b602ac0f68d1a895b360c25681d089e735a46c18d850cd2007441c8d30895b35a425684e18d1a0072256cd070156346c331872b1b0d129e19d8d7e891f079c6be43bb81ce3d6a192c4ab1ac603dc10fc1e302a107e60ec80f682cf0a846ba4151853a35f209ec5451a6103de6b48d0701ee096c0f8815081ef04f468d81f1038e07e407b41518156346a09ecd690156341a08bcd070172360207bcd7d095605ac071c29d1ac5032668d8d630ffa361a043c6a30bf1020e0528086806700cc04e815701ee020a04ec12901c6021c019809d061a054c18b809b94621942043c0870426045c09484590366019401980f720ea123c2708129021204cc466807e810f019408b803301ee04a40e3803f0136116404381330025021e04381c6813701940e3825b007e00cc07b801302661a34043c06d0449019601980f702ce00cc2568109022e021c299813d023213fc06480f915be055c09480f702a2084c00e845920ea123c01984b7094e026c186806500820e7a0a8c1570252045c0438033097212dc25684a702a200e40d7832482a304fc22c868d03a200fc04d8324822f0eec0848151027a13cc08b803301ee087a279c10902a204f40a28033097212dc25684a70776038c10983250c4e01fa001c00309c304ec057846d853a12420a8c0330266146206fc42b087e2c6a019cfb11f06038c06f846d01be038c7d88f83006605447c181d709e62db405084d78e3201fa019c0df01c63ec408c8b6d1f06135c270803302a6055c050403380663e0a270c4e109e7054c28b44e183ae029428b807f0c4e11640848533042a10640d980071bf613fa26bc0df01c63ec40a88f82893b021c8e1825a891f06cc22c804e858f0074163843f12f511b61098151822e145a032c065087a0544057829b08d3387c0548dd687d31cb4265835284bf2e7412f8c2b1e650f9e7178e2b0cb638b219cc68308120da219bc35d06d6123c0f2891685cb022414c823305e63db2158c72d06ba111a015c46909e613dc0158024854b139c27c90d8852b07bc038422f8ae602b427041619a0602b468b415985ca0a940ac40af856202ba0afcf1b05423d72098c35f012d037633d859707ca0e9c8f7400587d2140472d80050026057c0b087a3203e037488e81df1d460aec3fe90611c09037614a8e7d02c21eac3ca8013040a125c00e85011c86037474c8589006e16f41d2822f09c60cdc19c8ea500fe1d4c1e1846d0bfe04c42118702852b05843d1901f000a004c1f485011c86396c0c28e4d03be3a8c0ee87fd1c0908be1f48295045e135a0b0c5011c86037419d8e98800b0fa472d8295053a0f9c7328e8f000a078c75140058a02390c06e8e9907d205843d18e5b000a076c72643e78a020fa410281c681bb14041f481c707ce1efc3c280dd0786140472183e91cb62a6c6e143e787d2396c14a8dc300f606b42f3829d0a063a8a06ec0dd1d56057e69c83e90a02390c72d80131b8602a470281dd1c9a0c7c0f28ea281bb004c28083e91cb60a540508dc301ba0a74747811502be34e405481e11c09037628083e901423a7c109801d01ba08541f3849d00fd11ae1b0888d012d03762808e430afa17141f485011c86396c0508dc30b2a47d43d4879301ba0f0c55640dd8a02390c0178351069a010423580dd1c69140e0f18e8e8a030fa414a82bb046e135a1f4c50107d1125e109801287d3370c14a8e43005e004c0eb81b703b2074c10981d51c0a3a847518e4d003a3a3c05485830bc2196c14d8d391d3e39d41f484971cf90fa614a822f074a3a941c9870b07d23a62280c1b5002513d6369814d0dd1138e28a872d0a8d135e72d82a11ce9134634381d0899f223488d4125824a1a6400e41c389c6070a266c0db06ba2bd4036840f09e6223225fc4e70c4912963a4801c893f0e7403a809683070bb436d818287d70d741b58aa885cb147c396831907d60b941a08024893b1cb418c854685cb0cfc36d853101f60d8427784bb08ce0b92247c3b7087511de285910a88eb052408f44718c420aec22dc109029111562cc835288a71d0c00e444f842600721bbc42706ba0e72108c6cd06ee0c1435587e9170617cc376821102551136583862088930d7420941398a4204e41614447812e316c1cf43bb8776026a21dc35d081d0956261843a82bb13c40ae423d847a1a3a0d4c0650351089e12a8226861f147c187441b8a0a106a1b4c36908b511061b484d0869b0da41a6435386d20d4a1a7c369069d0e961b485da812f0e9404b439d873a025a1cfc39f012d0d161a280968873110404b44278892025a1c5c38b012d0e361c68096867b0cf404b43418682025a1c7c38f012d0e1e1c3809687070e0c04b43818702025a1bfc37f012d0f3e2e78096867f0cfc04b4347868e025a1e0c5d1012d0e561ca8096870b0e1404b43938726025a1c4c389012d0e461c880968743) (ReplayFast.packedGroup 6 0x194208bc149024103960378535047a039408e82b315f9039627a86790f621aea064c0c90b2a0f941a683510a8a0392088c97d13a626946ca853a819303242b580e18a8a0aea064c035183a028406481af0a8a00d423283530ab6157c15d818308ad032606382130192151417a86130091032660e834f0a8a1192063c03503a102763628454811f196c2da4017802e038415c4087897613fc39f808680d3109c00e403580d23dd404780350087151408a403580d23dd42ce804306a20e8440d80e70faa0e9c2b88153006a027404b83610571027686786bf008e054c668806d15ea223404e84ed04261a640a9836f0621027602486db0e721cec0448111036a080a01ac08f0b3a010c3ea80691eea0d441d090cf0d7e08e440d80e7074e011c2b8815307260e0433e80c7013a06d4349828f057217f400e80491fde16b43ee808905b6176401a815f092219741508f58818f1a1c0b2409d8cfa011c0a9809d097609ec044825f003a0f3c0e2409d8046011c25c8cf70e920b82047c0691eea0a7c0348f7502920452034c0430b3a02741f480690482023c1a9824305320534237862100aa137c02484fb02b101a604e806901920c641718511062a2c1c06382a481930274034833d065a032407bc1290a220c6435684990862117c28586f10ce2095435884c31042181c23b40c98252053400e80c913a6038e4dd83c714a903260a6801d041a04a42888319056603244e580e306060b344d240e38fd622143f482b30de2142c38a85ff07de0ea45e189a48193053409480b9856600741068049017208244dc810505a20b344fd8b0b07d628da05cc9b3078e2902034c09d029a0e942ce804306a602e43628239013a053400e80db087a01a406480e300d6274c29d8279041a0acc3b640e3829a007401a85811ae60bf4105853a8193053400e85c501c501a606d814d003a0f0c0e081b5019201a4071c5c113a101a606d822b01ba1604000814700d241f206ec9d3056614ea064c5c500d635e40b98580817316740218353183a027605c80dd038206d4021859d0faa18742ce80430faa011c2b8815301ce0d4c06485cd160e0c3c090823b02920d8404e813502d903262ce804301ce0d4c12680c881bb02e4021859d00260524084816f0c420d4c1268033026e08941f280c981661d4a05cc0db071a02e422680db071a010c03680470ae20e44446859d02a609343ea80b90b9a0fbc86c83b90bad02e61ef820e81570de4244837c811f090c1208ff880f30afc0244035895602ac01781b51ac60a846ba80ab005e341c0e08d85036a358c2f280791b1212ac385807b088a35fc2bf80350c1e0f0c7ba8237212900d6055802f038236140da8d631a0e01ec01a402d815600bc68381c11b0a06d46b185e500f23624255870b00f611146bf857f0cb20a847df8d7510ca08dc3c28d25005a023c1e18552805f02ac10984ab00f236246a28587003a03246c2870b0172361c2f0865b0cba360c6c08d07005e0d543d687770c1e0f0c2ab81bb19da0e2c020901d08b902e605c80aa819312ac03c8d891a8a161c05581b71ac6341c01783550f46407c06e821f0191037605581b71ac6351403c8d890b0e341c01783550f46407c03d80ab03ca06b42f38d8680f304f405580dd01c63614683807905760f446c08545079901e607b8d63015606d46a281170f561e14683802f00f1054634b801c827b03dc6b180ab1a0e06d46a2802f022e1eac3c2813d0bea0f0c03c413d822e1eac3c280f71ac602ac0da8d451a0e00bc071855700f3023c03c81d71a35045e07b8d63015606d46a28d07005e038c6c2858306a903de07181ab0142045c25540e38156070405580e3036e358a071c4ab02ce02ac6a28d0700f6038c6c1868b01ee10bc2f585ed0bde361c0a881db1aaa2f843e4813c82a30544255413d803a1a8403d8ba10b4e2f843dd87bf0f661e1454d84371b0204f415788e30376129a09ec0ab095609640bb804b053a0ad468d40f781561a2c6a28d0700f606ac2c980dd064a18ac6c383c30ee5038e6a28d07005e164c06e857d06aa3514683807b03561e8c3d5901f0f0a2a6c1e183170c56177c0d640dd8e3a02ac25580dd036a045c6b140dd9b0a038c6c18d4501ee358c10a80dd0cb6361c055821f095503760718d830aee1c14055801d1f7e1a5c43080dd1ffa17d44238d2481ef36146a280ab1a0e00bc07b86590d2e1a146c08d8707a217840e540f781c6360c055801d0cb607646c340e3815603dc349871d1b0a08c46a2858301c6360412d8d7f027a1e8c3d6901f0eee0be40fc85571b0e17841b942f9815612ac6b1832501920a7415ac1e11af9038e05586931b0a0074255865d1b0e1bec0fc80e31af9096e1d2838a8463007405581b5158a341c6b183a51b0e131432e8d7f0716360209ec33b1a8903de09e874f003a02ac6c0871d1b0a19746c380b983b20c92055cd69015603dc6c380b91b0208c46c2865f0d220072118c0b91b0204f405580b91b021a2415a80ab01ee02e46c086890b162e845cf88d900fe194420c82e30e320afc22e8741072a0e1425d877f026a0522107c2e300fd02e605c8d68822f08e40b340ab9ad202ac08b40b98172341a06ecd811b0635fc1b6847c8157360c6b484ad041e1a3400e816b0cc6358c6c38d070efe0374055807b0a8a)) (q (ReplayFast.packedGroup 6 0xd1400b802505fe016424e8159096216b418980d904ca044c809415980b2118c7f387dd09e204820a3c0210702010c041803503a2021c7ad874707be4294053805900f213bc3a08135806a07443928f5a810f00840218083006a07440e18171097e1034053800b0fba1ae415f872480e700d40e8805b0192014c0fd81af040200840218073069a021c1ef85af23ad01ce01080430192014c10081fb035e016c041803504920ba428d80e70386404c09184fb01b2029c20685af00e5036623180590fba463415f83130dbd020e251838f010e11ec04182ba810f0d341a990a52299020e265814880b70324029820104920084021803505d2020c08484250c42016c043838f053e0d32043c02100861c3404781230a42195a02dc6210042010c01a85dd0d720d3401e81d102461484315805b0262023c32b405b806a1342029c0c900a60bc402d8087028201d40948656810f146c2318109006a18dc29980210a32071c3a381030c4204d409b81d1027e03a423d83e100ae021a029c0c900a6016e01a81c7035e0ba40a08035038e055c0108043007a47b43ea83530d72049411a83910e8e0f7c02d852d00f2223411d405b824a00f402180790ca60574298873701b1014e0a0803d0a3600d431b802100860ba40818017004a016c03a842d002605240298749183a1afc1da86dd05e5016e081803503a20084021874707be016c03c805280b700d40e883df007a016c19e4141804200d409ec1c7026707b409f40c9806a008408780c90237079c0e341158b6204c2087c03d01f7071c0f4813e8193032401a81c703d2008466880ae819303241648035021200cc39485fd01f6060421490a681f70b242db817b0e82270416582d90cf10326064817b0325032616481550042010c01a82e9057a023e15f83b0808716542c78124804303241c58021063a00740218545022a18cc08a80210a8a14fc08d861f0086032418e801d06d60c641c5837f0712105c01a810f01f6023c16482bd048a1d144e0829309b2060c63b410f804640ac08780410bea0c842b7845681f714b40478a3b03c21424099874501f60bcc138827704a217d41274133a41608f208ac043006a045401a804303a104760f182948237010c064838b071a00d408d81331096078c08e413383be07aa08ec84b0452068c0ec814682370324010831d003a1514021838b071a00d40fa80210086032418e801d0a5a0e2c1bf838d071200d408d854d02b1046e01a804303a6028208ac1d90141010e06480210632010c7ad80e08087010c01040fb89ee085a079c0fb09761b6c024409d85660c1a047c551011e0002031c11508b60a5a010c0c906fe0e2401a811b036206bc09e811d09d6008420380630b2a09d47ad809d0026002c00781c30bfa03cc084813309fe12ec29082270d3e1b22079c157014e109c079865080c704740634021806a0474275813d0236018c064802104ea0742010c37f071a0d1c02081d1032a17f43468459085a105438f81ef0caa0504010411d827a046c064837f0426075c0ec811d068e0d040ca8166823b046c0ec81d703aa074c10981af02ae03241bf838d0a52059422c816f09fa0adc1d9811c82df052417a4165882a0524049413d81920cf409e8459006a0e241c68063023606bc1a2816502ae146c08581aa827b00d4109813c82db1afc867416582ae07640f781f10a52059433d81d082cb116432a8021857a008208dc03502da046c0e3821308b21954328411b806a068408d803502de084c0dd816502da46540a482ba823700d40b6816f042611640dd80a302ca032400e806302e60e240de8149023506f649486e5125e41442828293066506ee064837f006a05b40b7821308b2105427d84e7071206a40ca81aba19e17d409141a9806a06862ca80a0832b13ec2739195024505ce01a81c702e60b2401a816d00c6084c0f28459080a19543298521057a00cc2fe814082e705bc01a816d02e602820c9c245138105ce1dd859504260b2403180c9071205cc315859b0a42404c091827502120af48e986fe82e7084c20c807e82df00d40e34147853a0a0c6a081951d89045e091809b8a4201fa031c06301920e2c1c68035022e05240a34063806a03241c5838d022e212c34b816500c607640b6809b08b105960eb80a502da1162031c0c907160e3401a811710961a5c031815f85e21942031c0c907160e3401a811710961a5c1bf82031f7a055c0d7809b08b20d04012830d00c5045e08b80c906fe057c10981dd03be074c0b2816f0212116420a84e70245059e20a845882cb057c064837f03a6077c0ee8213022e05bc22c841509ce13ec23a415f81920e2c1c6803502be00d40648389071a0dfc1c5861102b3065c1398298822f05940ac811701920dfc0b381dd03be074c0b78459012610520b7c03502db0f940504167822e004a0b2c117092d057e0de8c8b184e06845cb4159822e03241c58035071a051a08bc0c907160e3401a81170326052401982eb0531045e0898041006a045c0e8829704e9045e0ed8116828f393c0d4860a813b118c8ca817080b701fc328809d00b504860a490c2821713ec0858252819304840648035027b1a340e841218426032208bc03302910326064803506d211741f283e309d602840ea81d703b2448425b8f83022e13f425a811d8e82) (ReplayFast.packedGroup 6 0x16c0c38b8a80b7384c0548dc680af09ac296894b1f2e1804770821d19c20a6c7b280050a8601b402b82690531014e007804b0406005c0db81af005a0034109801d004214ec0298b270a4602ba029c15705960af44e0818d0db63fbc16f8c7b045a17f2025c0530a76014c00b81d5005a003c109801d004200d402d8ee51c223aec76185a700961ff43dd87b302ee096402e8ee10b86191c04c86c680bb0e941c9804f03220172029c01703aa00b40078021006a014c02d8ee51c223aec76185a700961ff43dd87b302ee0964145805d85323b3a02dc02d0a5a003c00680170426008402d858f074a0e041f48393009e061c0ce805c80b700d40108017001e00b40ea852d042600744a5805b0b8a067c0c4872d070601766248ef904e20a6202dc00f004200b47d18f091c56087479485a700961ff43dd87b302ee096414c4053802e0754164802d001e084c00e8205004200d44e489a5132202643c380bf1c2638447178e15063e0302016c01704260074010843d08920fe400dc01d08561af421589c913620f1c51b400f8036005c0ee802104260074007843d0892074c0ed800d005a014c0bc8155056e0ab413f82970d71014e00b81d3035100b6668801d087a0084030802d00a61cb42c7809680a70084016801d087a0fa42ea8096805b007421f842b0d5e037c16580ae8037005c0108213003a003c21e81db001a16dc66881150e5a0b5a007c01703a6076c0ee800d00423344001400d802e084c00e8021007a00340ee81db03a602bc007843d068211241cb400f809e11b409d400d8082003400b82130576010c0a4400d8036163c020803d001a002c00b8213004200d4296800f0a2615641d285d5071e0e041a083450b5a1d1401681710bfa12fc094918d081a03f415e80a7015e075413781bf014100b6010800f0036005c10983a50e8a0d041c085350082007410284bf025212542068aa706b20b3c4dc812d146d003e01a801704260104007805a8037010401e800f002e084c00e8205004200d400d84bf005a0d043108315087a04240278053022100b60208017006a0084109801d0036070c25f85fd057600b44718109134a271c84189d0805b010400b80350042084c00e801b0bfa0aec01e800f00220034005802d00b6150c02f8745069a017202fc5950b32020202ec129057a084c00e8131012e0d743aa80a705ca02bc0ea80ef0141016e02480538bfa3fbc14c887c805b010400b85fd005a0d342ca859902560f32016c041002e00d40108213003a006c15d832d005a12d41ae804300fe1944109801d0dfe356c154898903aa270423980a1107a20fc2ff8b4b101e445c20d8a608087042408b402d8082005c0108213097e17f415d803d012e0524084809b0941006e020803d129610f41a0839706ba12fc2064017804200d400b801b005a00f4087884a805b006c00b803505d200b4021817b00a60a640cb40538036005c016803505d2010c0be806c8087159c0108043006a240442583750e1a08d402985bb099e0d7a029c6dd0531011e1718074805b006c00b8035005a0dd414c80350036005c016884b0042010c174804708ce071c029820100a2033a029c0350036005c1ba884b12020084092804305da1c9435c835107420e0c1384047820607fa016c021008600d4174815503fe00b436b888f181e04fa016c0350042005c00d802d008e010c174815503fe119c092805307d2017c08d808f00921c9416e871d00ea1aa4133819680a7046c16b402d8042006c09283df00861ae41a883a1006a0ba40aa816d03fd006e00b8021008600d4174805300b6017475586b906a2118c00d802d02aa07fc041808709661d440d7880b00e1021e231804702c5020e18986a50d3e0a64128402d8baa0e041c7803505d22fdc1fb828100e207fc0e681af005a12ec2eb869f23c24362016c2df01120a640cc802c8037016c010804300ba0d447558053002e00d42b385b1079e007432881f30e6e3fbc14c8089226e006c332817480bb00d402e86390749017601a80210086017431c85d480bb0e4c0818035038e014c0108043079e04cc0f9405b80a600840218035002200f40e881410d0e07ca029c03500a6016c39281d080b700d42688053009243ac01080350086017475585af00b60ba40e39195035e050409f8425010d01be1e7801c80bb0084021803509a2175202dc157038d014e081802100861d14029805d00b616c43a485d480bb0e940a6835080b7008402180350e8a014c1c98381027a008402183e9006a0ba415f81fb040211e44b681af09f20164186840d014d014e01a82e9057e00f40e881410e9233d41d28340808b0afc2dd808e805301d421640178192014c0fd8021002e092401a82e90086016c0d782010106011401480cd08a210b2014c125028600a2022c2bf011e11e41b380e90bf900a628d8657099601bc02280a70052017407280968107032402981fb0042005c0928043049208040d7803505d2016c04185fd08f203341a686b9001603640a1865700de029a06cc42d0ca21cb424f835d014d033601087250249020e06480530042005c09280430492080401a82e9002601047ad811302320f8457a80cd011e04d2039c7d50571005e02d80c900a607ec0d7820104920084021803505d2020c0398381028e118c28d8013067a))) (q (q (ReplayFast.packedGroup 6 0xc405081c707a6017421e801908fa02dc04780af00b20a7405840198166005421e872d0062003c29680a900e2003401e806d0032007405cc46711060122038c0310166003c2968015015201c202ec0a107a600c4059800f0a5a0054054805d01b61cb405c8071893601c416240b98166036c3968031001e14b400a80a9016e00f40368007003901760e380430062017423e80b7011e000a02ec031009e01ac00a8043015200c44e885c100ba169205bc00d006a078c0f781c6816700540548398816312440b0404b8e7a012a047c1e50019009631b80248087005405480310162003c021839b011e0e4c24d83ed058a162c038c039003a01b202cc13b033608ba021c015016602a4018839900e2016439680430b1e01ea059c08f002902c62968531009500562278031002902b609b803280f701ec00640a985c600c405484dd005a0284055c1d9001902a617180310035028e396839c808b0d8405d401d8cb2011200ac0150039005e32c801680531964014409f8cb203ca04dc659235501e632c80788133196422c40978cb20b1a047c659074902261e0801c810f0ddc00e40858cb203c2041c1430039020611f801c80ff196437e407d8cb2030a03dc659201d01d632c86fa80e719640dc40718cb218b2032c65920fd0186322801c80bf21e400e40598cb2326202ac64d0039012632c80488097196432940478cb21942022c01900f22232018c0450632036c02c80450252110c0a6852d0a3e00842a2854105ea180c30f84f707a610bc0258059008a004c0108603036e011c18c83c30c2a01740188d2d1a6e015419d87ab0f0a1e8c80f861507860a7454d87fd0746078c68740319a2e3484689803119f5017603580dc80b3011401082e30a8a180a025c0a707fe1c1a023c0450a8a008430181c1002501160108471008e012c02280b300fd011e02280b3008e01fa02acd291bfa02a46dc404b849a1212023c471008a10e4059802105c60854249816f0ca20bc40324045808a147c0108369076e0fc2018c031153616248ea8780808b00841ef8603029200841ef822104260744586803305e2195c126861880870fb4180839e805b00d439a401f8e5a0e7a00dc0c707d9005e2d685d4802b0b9c1ef80c6801f147c21780ea801b008401a801704260034007801503c2075c016852d005e010c396833f066e109457a80a1085e01140988097096e12d42548361014e007c187808f06361a9c143823300363d8414282a11e4501160178035002e00540eb80a1085e17fc0168205042600340f080430042109419f833d042a0244196804505121c9402380f70bd202e44dd40478426011c4e94045802e084c006801503c2075c016802f008600d40108425067a085400e832d008a274c07180f6808b00bc00b8213001a003c00a81e103ae00b4021833d067e00d40508725085e08542ff8af5065a0114023c9cb193211e437885fd01a22b1c4e840458c2e0acc07b4043806a010c0d083528087007401a82150a5a024419684630692132c050842f0086230403c87dd01ce01ca021c43d075a1e2403585c5100a02aa017c017002a075c0068035005e06841a8402f805a14b400b801503ae07840068213004200d4396802f0a2a109457a8045012e111c2318047014e010c05040478b1e01647c685d48087118c0868085008501162548361014e043404280a109fe2aec38c82470901010e27f8719111100be00a802106ba103427c802d0e5a0ef4051800d00da025c158858f002a005c0f0800d04263264195847900aa2274024402d802e0054007800d042600740108035005a10f421b843f005e16542c7833f03662b84051806d03f900be00b8213005a0054006802f03660b1c35c809f014a042c090402f805e008400b8213003a00b421e842b087e00540eb81e1001e003401a8215014218fc21782ab130a08d402180450ca5010e3ea84af06c20adc26b84fe805f005c109801503c232640f9402d802e00540f0802d042605240198042805b00840024015804200b400a8053002a00b400b8213003a008421e842b087e11243578aa515d20f1c5b34015801a00bc0368017001a00b40178213002a006429481d505e2011c01a80a0808f011c329402f805a003c00b8213005e012c101815f0042014e0a480048097012c2c7802d001a005c1098157036206bc0ea85290292188c23c8650805f00bc025858f005a003400b8213003a008401a843d086e10ac21f844916a21f541f78b07014212fc0b781d5006500be025802d001e005c109801d004200d40db8053087a10dc215843f08922ba45a88215005e017405b8da5030e369a02ecd131a2a1adc0c28d1a805f02b405881cf0d6e00ba029c00f002e06dc101804b0426008401a804f16ae124402d805700d6061c0c8838f070230cc6188ecf04e20172025c02d001e005c1098021006a012c0db8053009e252c5ab849100b6015e1f9807d00f636ca029c01d087a10dc215843f08922ba45a886af045208541598b68809700b4007801704260074010803503fa012c029842b1581014e00b80210426007402783e70152149a025c00d0042012a016c00d004200b4025c4130822112443884a306ca0efc1a783510abe16641bd402d80420fe4016800f001a005c109801d004200d40258203036e014c02b8a79009e) (ReplayFast.packedGroup 6 0x1be034806f0a7501861b5826080bf00c402f8745149200c402f874505960964009828d14620bc404c82991ed9017e034805f051a32dc0948a4c80bf04a45244031805200c416585050026030c290848314ae0bc401dc1090066048a018c2cb005221cc42487f1107a2d2c0618f251f5629a2014c02900620b2c0618062806301940188745007500c6014806900620b4c02f85b90609017e1468062805300ec014805f00ca0184815802e80c301843a2803080c301a416a869d0fd20c140448062805300a402f404b81320012014c03b0a6a004c01486f9000e052400288270131001e37c852101f2042403f83cb05de02d40f8809b000d00a6018852100261f4c0178061091900060258000801f00040078028813f027c000409d813a000204dc00f01360002067c00f06a10266000800f01310336007834c8193003c24f40c7801e111a042c00f010a0002062c1690001030e4a9800081830d2c00040bf801e2a9a05ec00f0e0502ee00785c68173003c24a40b786b6000205ac00f081502ce194800080ff01fc00040b18f060002057c48b000101f603e800080eb01d400040a984320002051c00f1eb5025e20080008113003c3cb408799aa0002041c3c7000102061fd800080f72adc00040798c5e000203bcc09000101ce000800f10d901c68bc800080df082c0004069841a0002033c609000101960078a2680c7003c5154061801e236a02fc00f13e1017620e800080b310cc0004055886e0002024c43f0001011e2e0800080870e64000403d801e19da01dc00f145900be00789ae805b19cc00040258092000200bc6750001004e000800f002e004c01281c914620522012c001001e00bc00b843d082e1cb43a2802d06ba195400682610892028c1de829900ca00ec01e802503da0784042403d8daa0afc0bf88d8807716440d24025804a1d02017c001002e10f401783eb005900be00b800f0002105c21e81c90caa209c012c4f904c1005e0008049000210f4016835d004a003c0008417087a1cb424f802d0a5a005c00f807300f5005e000843d082e005c01d8039097e0984395843a802f000421e8417099a2bd400b843b0b1a162c152402d801e0e5c00040258002003c21b843f144d007602380008027000421e841709c6011c000800f086e10fc21e841709c61b3c10680970026108c54e800f16b61b3c1318105064e2c5a009c001087a105c2718398800300bc007801d007a20f45c1802d04da0094184852101060004009844f00860a0424687228087009429080010026113c14082c117ca12344fd403d801e00b4136824b004900be0008727005a195a00ec02d00c500060168063001e009400086770a0a10d433884c70a6e2104417866108a61264356801d0cce134c29d401d801e000433b80250a0a10d42638537107e3f64330845309321ac41e283350c96221436c86e10a4a004c1e586f101223c4438780c5020e0f5c06980bd0f1a1d8c033853a8003000400e8453002623d401682f7001e0094516887310921fc452a89fd05961c444e9401d801e009451788731092295c3f8801d13fe0b2c38889d4803b000452c80130a4223ec246400180022754012801b10e621243f8883f110a003c012850700260bc402a8033005e0acc69186ab003a24c401e8859221227d201ec9fb14820b2c306401d80aa113c00982f104921c1401682f68037003c4e340018002003c1038025145632fc14888490fe201da000c44f040e0acc01284350af20084270801d00360002012c043004a016401680130cae003c177863b006617f2012c00f0026016407c803d005a2924513866d11ce28f40218a4b0d6230bc42c8a4d114222ac36d82ef0796205c3f9809107b219bc19680251466107c2fd91a906ae18d44b64043805a14840218059805a01745258453149a19b402c89f680bb003c0168a270a1a29244fb86d1216600f43368a75147a433c35584e5169900f602e8013007a00b4473848c807b00b401e83a1147a2924274852114960184007802d144e19b4617805f149901860168521149619b44fb90b3100d01760168a49007a0e8451e866d13ee1b448598a751496114c52680598c52273201ec013007a0bc4016866d007a114c52584410a360acc524805913ee0a6410d4059805a010e473848d002500f60168441007a12f432b800f005a2934524866d090e0b3c14490d5042100f601680e7088100c60078a2e804b14bc043806906ba0224037806101020092009c02d0292004a016c00f0a6a04a424a850f094a2a9a015c00f025214d424a4025a07607fa00ec1510ba5006e1eb85648033005432140098d6a00243634015801e1b3c080830a8027113c009400f802a010c018800f006a00b400c843d0036009c0fb80b506e1006e06d8019801e02cc018803507da0f4c021872d00e211f2007c0310166003c2968015015200640ab8059003a003401e872b03b2006c1e983e900f20574310805d070602bc012802b09a902be00e805d0166016401e8031003200340ec801b07a60fa40ab800f0152005403c852d008602e4235401d816600c42888059058a00e400c83ed07a6126c0d78157001e14b400a80a900ba1cb400e823a80bb036c02cc019002a010c0188059001a0fb423e81b7087a07dc07d818f034d0166018872b03b204fa00cc0150086)) (q (ReplayFast.packedGroup 6 0x26a2004c0391349001e0948003001214840098a310032008c01d82c9000e1a6c4fd4013800600240848521024600cc1788013000600240118071107a2e0c00d803113fd006e0148fc113e5006600180090027001c4fb4009a056007409c8002800b006409381490006006c00c801310921fc4037801f0012008437c80310092001404c8827006a27ea010c01b00de004c42487f1003e00240578a570042275200dc019024e02f200cc0030e8a000c0938535017e006400d90eb14821304013869d100203044e840198a6a003400d8127017e00ac51b400d86d60002001c019008614d4001801b001900660948042800f006402f8006806300640188006807f030c003403d92ae001a01cc0b3000d006e080801a806f2f9400340359fe6001a013c32f003500961d5801a8047141400d40218522001a00fc2cd000d00461658006801f017400d400d80322952005c2cf000d00261828006800700644dd400180060034000844904c2002405680928003000c094800d000210ec25f8075006500060948009006602b42118000801304a408481230a42010a001c007003600341ae805500d2005400184bf00c210ec8c481e505f61082001c00d002a1cb41ae80110016003c00c800b002a0034396835d000614bc02884cd008a002406489ba80131ce4006843b00120092008c01b001a0d7402a80050292004401c8041003d004600d800d00aa00140a4872d06ba01b4007c0e7018d0036001800d0036036c11189a4801b02945188e7907f2006c02a80db009e088c4be89c1139a172c00d400984ba2fbc03e82a48007001c00d806900aa000c00680350012006c0038003001a0154007803502b606d42018021059a0042010c1e1003600fc0a980550a5e078c224841312f2128c25a80cb099e009c06282a108d1003e00d8007001a000c02a800f006a12fc166801103c2078c20840118036008c7ca400f800e006c02a8069006a00260048dd4801b001c00d800300aa01a429581c102d600d42bc8c891e8e375478a8323011602341ea83c9029e003471b84bf020a0a9c007882d012202543cc843b10ae0cbc07680d4801f001c2958105162a0a9c86e400d8006001c00d8055038201a40b58f150af20a8411b8f2e8007000c007800d01ce028a006c003001e165425f800d082210ec20785eb00e6033c06684a306c600442a49012801b00340478002801f028400680ab0005003600d800700060154034800f059a3d0c08e800c801f001c00d805500d216540e3800f1ae204bc0f8800c8007001c00d805500d2000c7a38021038e006c003805500d200dc1668f42806f001c00d801900d201546ea83c907aa17c47648037029616241918c890af214ac082827d0676386c3d187a907ba2afc07688570f322d2c416883d05461bd437b80711e5e1554080859f0d663d442c983da80430744001c01b00aa008401e81b70096013c248800303c6076c2248b5700b601ac02b400380360154001404b800e00f402281e303be0b3400d80551c523b747ca8f05012a00dc12b8bef1f2d011606d8448807b001c00d8055007a0b340228f94807b001c166803d008b0754050403d80360154011cf9907ae37a2010c007003601540f0809100d214ac1668105162a3e54665828501ae1e641ea83c907ae20b47cc82a7036e3c8a00cc01b00aa006c003809d000e0acc0038019008a006c00c8575007a17240db808b0042008a022c0690af1008e00c80230a9d00f6382807e8047001c00d8705035a01e42ef85e71152021443d820500f5008600387bb1ffa01a42bc81c1067615b200cc089007a151400d8007011201a4396836b0046008415980a90b7a01141c38217000e006c03c88a10de20acc04480690a5a0064286870501fe13dc15d8039009606dc668847f00da2bd4101873b013e0bca025c01b0ba616a419888350ac9011604485150c3e1cb400c8045014e185201ec007003600840448067007a012c15984db01a20382025c01b011214d402581011481012e00c89b2807b2ed404440238036001c31a806900f621dc4428078803304a4044401580360154029401390e6006a004c01b19523d32003c023001214d400e86f90ce200542638007104e02c43334009802a049c00980090031008e00d8671002a20940214015800e004c00a864714620eba00ac0150046022431e803d00360054011801900b214143188841105e131c32080870d1d008e0038a310026198200ac1290861001e00a804d000d00560038023006600541788024802b001c09480070a6a004c004c7450175001e33680070ce2199c00d850500ee14ea003c01b0112004c00a804b0d821a543578059000e0022025c043002a012c00d805d000e0522025c0150112004c0c5864f0e5e192200ac01b00c6005402c804a80c70224881863d007b1b9c0098263089500ae04b8830802700ac00981450099004e00d80130cda1414014860509061af42188e790ccd00ae00d8055007a1ab4015866d015e435c218883d02122e0c8808722809b14d405c403d81ce146c08f8109086202bc336854b00422aca014c01b0a0a0eac040401b807a006c014402f8de602da00dc04d003602240a2802e803700f403180830035013604d80650252013204dc5350111013601e802f009a018a044c705008501fe2ca80730019) (q (ReplayFast.packedGroup 2 0x105c2a28047099200bc0378343002e1b8c01e802d0bfe1aac07a84650c6a0a941294009800a001c4dc8011137a26c40078025001100460018005000e26e43a289b50022004c01f89a880270bb40018007000a1be426c80130caa26c2009c0030e8a001c1fa8099002900460018007000a22f429080110586) (ReplayFast.packedGroup 1 0x3000a001c4dc88bd002226f400e86cd006e002c45a88b7105e21ec0048001001a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok30122 : (runProg 6 (evenMask 217) (s30122,get4 s30122 0) p30122).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H4_R1_H1_R1_H1_R1.H2 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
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
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z482 := (m.lowC 9 0 [8, 11, 13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z710 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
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
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1960 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1997 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2089 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2169 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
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
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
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
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6408 := (m.poolC false [20, 24] [46] 0 1 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6516 := (m.poolC false [24, 51] [46] 0 1 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6693 := (m.poolC false [53, 57] [40] 0 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 39] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 17, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [29, 33, 57] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h8 h12 h16 h22 h29 h64 h70 h76 h78 h84 h87 h90 h124 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := posOk (f:=f) (i:=29) ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mpr h29)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u93 := (R u29 Z1466 29)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s30122 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3652,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1199 87),(R (R Z5012 u12 12) u76 76),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z2021,Z6132,Z2021,Z2021⟩,⟨Z2736,(R Z7059 u16 16),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z231 65),Z3835,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1409,(R Z5255 u124 124),Z1409,Z1409⟩,⟨Z2203,Z6459,Z2203,Z2203⟩,⟨Z2873,(R Z7360 u16 16),Z2873,Z2873⟩⟩,⟨⟨(R u45 Z631 45),(R Z4192 u84 84),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R Z1648 u16 16) u64 64),(R (R Z5451 u22 22) u124 124),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨Z2329,(R Z6717 u70 70),Z2329,Z2329⟩,⟨(R u109 Z3145 109),Z7534,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z986 u84 84),(R Z4640 u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1866,(R Z5867 u124 124),Z1866,Z1866⟩,⟨(R u49 Z2528 49),Z6842,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3375,Z7778,Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3707,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1284 90),(R (R Z5028 u12 12) u76 76),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z2054,(R Z6284 u16 16),Z2054,Z2054⟩,⟨Z2775,Z7128,Z2775,Z2775⟩⟩,⟨⟨(R u87 Z343 87),Z3873,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u29 Z1471 29),(R Z5289 u124 124),(R u29 Z1471 29),(R u29 Z1471 29)⟩,⟨(R u107 Z2227 107),Z6506,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u113 Z2928 113),(R Z7384 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u78 (R Z721 u70 70) 78),(R Z4273 u84 84),(R u78 (R Z721 u70 70) 78),(R u78 (R Z721 u70 70) 78)⟩,⟨Z1672,Z5700,Z1672,Z1672⟩,⟨(R u109 (R u78 Z2365 78) 109),Z6741,(R u109 (R u78 Z2365 78) 109),(R u109 (R u78 Z2365 78) 109)⟩,⟨(R u128 Z3199 128),Z7601,(R u128 Z3199 128),(R u128 Z3199 128)⟩⟩,⟨⟨Z1005,(R Z4728 u124 124),Z1005,Z1005⟩,⟨Z1886,Z5992,Z1886,Z1886⟩,⟨(R u49 Z2576 49),Z6875,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3467,Z7833,Z3467,Z3467⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3760,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u90 Z1347 90),(R (R (R Z5044 u12 12) u76 76) u124 124),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨Z2076,Z6364,Z2076,Z2076⟩,⟨(R Z2810 u23 23),(R Z7297 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R (R u8 Z378 8) u16 16),(R (R (R Z4058 u12 12) u76 76) u84 84),(R (R u8 Z378 8) u16 16),(R (R u8 Z378 8) u16 16)⟩,⟨(R u90 (R u78 Z1562 78) 90),(R (R (R Z5324 u22 22) u84 84) u124 124),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R u43 Z2244 43),Z6578,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2989,Z7408,Z2989,Z2989⟩⟩,⟨⟨Z776,(R Z4336 u22 22),Z776,Z776⟩,⟨Z1770,Z5785,Z1770,Z1770⟩,⟨(R u128 Z2478 128),Z6780,(R u128 Z2478 128),(R u128 Z2478 128)⟩,⟨Z3263,Z7660,Z3263,Z3263⟩⟩,⟨⟨Z1134,(R (R (R Z4940 u12 12) u76 76) u84 84),Z1134,Z1134⟩,⟨Z1939,(R (R Z6040 u16 16) u70 70),Z1939,Z1939⟩,⟨Z2645,(R (R Z6924 u16 16) u70 70),Z2645,Z2645⟩,Z3525⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3813,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1383,(R Z5201 u84 84),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2114 43) 45),Z6414,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,(R Z7334 u16 16),Z2846,Z2846⟩⟩,⟨⟨(R u78 Z492 78),(R (R Z4096 u12 12) u76 76),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1604,(R Z5392 u84 84),Z1604,Z1604⟩,⟨(R u45 Z2312 45),Z6654,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3067,Z7474,Z3067,Z3067⟩⟩,⟨⟨(R Z906 u22 22),Z4576,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1819 107),(R Z5836 u124 124),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2511 113),Z6803,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u128 (R Z3316 u124 124) 128),Z7706,(R u128 (R Z3316 u124 124) 128),(R u128 (R Z3316 u124 124) 128)⟩⟩,⟨⟨(R u87 Z1182 87),(R (R (R Z4960 u12 12) u22 22) u76 76),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1975,(R Z6076 u70 70),Z1975,Z1975⟩,⟨(R u49 Z2682 49),(R Z6996 u70 70),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3598⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3658,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1219,(R (R Z5016 u12 12) u76 76),Z1219,Z1219⟩,⟨Z2032,Z6156,Z2032,Z2032⟩,⟨Z2748,(R Z7064 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R Z244 u70 70),Z3847,(R Z244 u70 70),(R Z244 u70 70)⟩,⟨Z1413,Z5272,Z1413,Z1413⟩,⟨(R u43 Z2212 43),Z6469,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2878,(R Z7366 u16 16),Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4216,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1656,(R (R Z5491 u22 22) u124 124),Z1656,Z1656⟩,⟨(R u45 Z2334 45),(R Z6722 u70 70),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3167,Z7552,Z3167,Z3167⟩⟩,⟨⟨Z993,Z4676,Z993,Z993⟩,⟨Z1874,(R Z5956 u70 70),Z1874,Z1874⟩,⟨(R u49 Z2532 49),Z6846,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3394,Z7784,Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3713,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u90 Z1334 90),(R (R Z5032 u12 12) u76 76),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u8 Z2058 8),Z6304,(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2780,Z7146,Z2780,Z2780⟩⟩,⟨⟨(R u8 Z354 8),Z3877,(R u8 Z354 8),(R u8 Z354 8)⟩,⟨(R u29 Z1477 29),Z5297,(R u29 Z1477 29),(R u29 Z1477 29)⟩,⟨(R u107 Z2232 107),Z6536,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2942,(R Z7389 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R Z746 u16 16),(R Z4282 u84 84),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5706 u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3232 u64 64),Z7618,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨Z1009,(R (R Z4925 u12 12) u76 76),Z1009,Z1009⟩,⟨Z1890,Z6002,Z1890,Z1890⟩,⟨(R u49 Z2591 49),(R Z6888 u70 70),(R u49 Z2591 49),(R u49 Z2591 49)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3764,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u90 Z1351 90),(R (R (R Z5048 u12 12) u76 76) u124 124),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨Z2081,Z6378,Z2081,Z2081⟩,⟨Z2819,(R Z7308 u16 16),Z2819,Z2819⟩⟩,⟨⟨(R u65 Z434 65),(R (R (R Z4063 u12 12) u22 22) u76 76),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1572,(R Z5362 u84 84),Z1572,Z1572⟩,⟨(R u43 Z2250 43),Z6586,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R Z2993 u124 124),Z7428,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R (R Z828 u72 72) u76 76),(R Z4356 u22 22),(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1774,Z5792,Z1774,Z1774⟩,⟨(R u49 Z2490 49),Z6785,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R u128 Z3298 128),Z7668,(R u128 Z3298 128),(R u128 Z3298 128)⟩⟩,⟨⟨Z1143,(R (R (R Z4945 u12 12) u76 76) u84 84),Z1143,Z1143⟩,⟨Z1950,(R Z6052 u70 70),Z1950,Z1950⟩,⟨Z2650,(R Z6954 u70 70),Z2650,Z2650⟩,Z3553⟩⟩,⟨⟨⟨(R u8 Z154 8),Z3818,(R u8 Z154 8),(R u8 Z154 8)⟩,⟨Z1389,(R (R Z5205 u84 84) u124 124),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6426,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2853,(R Z7339 u16 16),Z2853,Z2853⟩⟩,⟨⟨(R u90 Z505 90),(R (R Z4103 u12 12) u76 76),(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1608,(R Z5398 u84 84),Z1608,Z1608⟩,⟨(R u109 Z2316 109),Z6676,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3077 u64 64),Z7480,(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨(R u90 Z927 90),Z4588,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1837,Z5845,Z1837,Z1837⟩,⟨(R u113 Z2515 113),Z6819,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3321,Z7735,Z3321,Z3321⟩⟩,⟨⟨(R u87 Z1186 87),(R (R (R Z4964 u12 12) u22 22) u76 76),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1990,(R Z6084 u70 70),Z1990,Z1990⟩,⟨(R u49 Z2700 49),(R Z7010 u70 70),(R u49 Z2700 49),(R u49 Z2700 49)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3674,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u87 Z1229 87),(R (R Z5020 u12 12) u76 76),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2046,(R Z6236 u16 16),Z2046,Z2046⟩,⟨(R Z2760 u22 22),Z7076,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨Z300,Z3859,Z300,Z300⟩,⟨Z1431,Z5276,Z1431,Z1431⟩,⟨(R u43 Z2217 43),Z6480,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u128 Z2883 128),(R Z7372 u16 16),(R u128 Z2883 128),(R u128 Z2883 128)⟩⟩,⟨⟨(R u109 Z659 109),Z4236,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u128 Z1661 128),(R (R Z5507 u22 22) u124 124),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 Z2357 109),(R Z6732 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R Z3180 u64 64),Z7558,(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨Z997,Z4696,Z997,Z997⟩,⟨Z1878,Z5976,Z1878,Z1878⟩,⟨(R u113 Z2552 113),Z6857,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3415,Z7791,Z3415,Z3415⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3724,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1338 90),(R (R Z5036 u12 12) u76 76),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u8 Z2062 8),Z6326,(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2784,Z7165,Z2784,Z2784⟩⟩,⟨⟨(R u8 Z360 8),Z3881,(R u8 Z360 8),(R u8 Z360 8)⟩,⟨Z1519,Z5309,Z1519,Z1519⟩,⟨(R u107 Z2236 107),Z6554,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2958,Z7398,Z2958,Z2958⟩⟩,⟨⟨Z750,(R Z4296 u84 84),Z750,Z750⟩,⟨Z1744,Z5766,Z1744,Z1744⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6769 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3237,Z7644,Z3237,Z3237⟩⟩,⟨⟨(R u87 Z1072 87),(R (R Z4930 u12 12) u76 76),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u45 Z1904 45),Z6008,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2605 113),(R Z6893 u70 70),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3773,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u90 Z1355 90),(R (R Z5052 u12 12) u76 76),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨Z2089,Z6394,Z2089,Z2089⟩,⟨(R u87 Z2828 87),(R Z7318 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z459,(R (R Z4081 u12 12) u76 76),Z459,Z459⟩,⟨Z1578,(R Z5377 u84 84),Z1578,Z1578⟩,⟨(R (R Z2294 u76 76) u124 124),Z6616,(R (R Z2294 u76 76) u124 124),(R (R Z2294 u76 76) u124 124)⟩,⟨(R u43 Z3009 43),Z7448,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4476,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1780,Z5818,Z1780,Z1780⟩,⟨(R u49 Z2496 49),Z6793,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u128 Z3305 128),Z7676,(R u128 Z3305 128),(R u128 Z3305 128)⟩⟩,⟨⟨(R Z1147 u70 70),(R (R (R (R Z4949 u12 12) u76 76) u84 84) u124 124),(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨Z1959,(R Z6060 u70 70),Z1959,Z1959⟩,⟨Z2666,(R Z6973 u70 70),Z2666,Z2666⟩,Z3574⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),Z3824,(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1393,(R Z5214 u22 22),Z1393,Z1393⟩,⟨Z2175,Z6438,Z2175,Z2175⟩,⟨(R Z2864 u64 64),(R Z7344 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4110 u12 12) u76 76) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u87 Z1618 87),(R (R Z5409 u84 84) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 Z2321 109),Z6684,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u45 (R u29 Z3115 29) 45),Z7506,(R u45 (R u29 Z3115 29) 45),(R u45 (R u29 Z3115 29) 45)⟩⟩,⟨⟨(R Z958 u23 23),Z4608,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1853,Z5856,Z1853,Z1853⟩,⟨(R u113 Z2520 113),Z6823,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3325,Z7755,Z3325,Z3325⟩⟩,⟨⟨(R u87 Z1190 87),(R (R Z4994 u12 12) u76 76),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R Z1994 u70 70),(R Z6094 u70 70),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R u113 Z2714 113),(R Z7023 u70 70),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3682,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5024 u12 12) u76 76),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨Z2050,(R Z6256 u16 16),Z2050,Z2050⟩,⟨Z2770,Z7110,Z2770,Z2770⟩⟩,⟨⟨(R u8 Z309 8),Z3863,(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R (R (R Z1464 u76 76) u84 84) u124 124),Z5284,(R (R (R Z1464 u76 76) u84 84) u124 124),(R (R (R Z1464 u76 76) u84 84) u124 124)⟩,⟨(R u43 Z2223 43),Z6488,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2889,(R Z7377 u16 16),Z2889,Z2889⟩⟩,⟨⟨(R u78 Z710 78),Z4248,(R u78 Z710 78),(R u78 Z710 78)⟩,⟨Z1668,Z5685,Z1668,Z1668⟩,⟨(R u109 Z2361 109),Z6736,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u128 Z3186 128),Z7593,(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩,⟨⟨Z1001,(R Z4712 u124 124),Z1001,Z1001⟩,⟨Z1882,Z5984,Z1882,Z1882⟩,⟨(R u113 Z2556 113),Z6870,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3462,Z7804,Z3462,Z3462⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3739,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1342 90),(R (R Z5040 u12 12) u76 76),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2066,Z6350,Z2066,Z2066⟩,⟨Z2792,Z7257,Z2792,Z2792⟩⟩,⟨⟨(R u8 Z369 8),Z3885,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R (R Z5317 u22 22) u84 84),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R u107 Z2240 107),Z6570,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R Z2972 u26 26),Z7403,(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩,⟨⟨Z772,(R Z4308 u84 84),Z772,Z772⟩,⟨Z1755,Z5772,Z1755,Z1755⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6773 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R u128 Z3242 128),Z7649,(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩,⟨⟨Z1126,(R (R (R Z4934 u12 12) u76 76) u124 124),Z1126,Z1126⟩,⟨(R u109 Z1924 109),Z6020,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2617 113),(R (R Z6917 u16 16) u70 70),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3795,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1360,(R (R Z5056 u12 12) u76 76),Z1360,Z1360⟩,⟨(R Z2099 u72 72),Z6406,(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨Z2840,(R Z7324 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R (R Z483 u12 12) u26 26),(R (R Z4088 u12 12) u76 76),(R (R Z483 u12 12) u26 26),(R (R Z483 u12 12) u26 26)⟩,⟨(R u29 Z1585 29),(R Z5382 u84 84),(R u29 Z1585 29),(R u29 Z1585 29)⟩,⟨(R u45 Z2301 45),Z6634,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3042 107),Z7456,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4508,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u43 Z1789 43),Z5828,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2507 113),Z6798,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u128 (R Z3312 u124 124) 128),Z7691,(R u128 (R Z3312 u124 124) 128),(R u128 (R Z3312 u124 124) 128)⟩⟩,⟨⟨(R u87 Z1178 87),(R (R (R Z4956 u12 12) u22 22) u76 76),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1964,(R Z6068 u70 70),Z1964,Z1964⟩,⟨(R (R Z2678 u84 84) u124 124),(R Z6987 u70 70),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩,Z3582⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3828,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1399,(R (R Z5219 u22 22) u124 124),Z1399,Z1399⟩,⟨Z2179,Z6454,Z2179,Z2179⟩,⟨(R u128 Z2868 128),(R Z7353 u16 16),(R u128 Z2868 128),(R u128 Z2868 128)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4117 u12 12) u76 76),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1627,(R Z5413 u84 84),Z1627,Z1627⟩,⟨(R u109 Z2325 109),Z6696,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u109 Z3134 109),Z7525,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u87 Z979 87),Z4628,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1860,(R Z5860 u124 124),Z1860,Z1860⟩,⟨(R u49 Z2524 49),Z6834,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3331,Z7770,Z3331,Z3331⟩⟩,⟨⟨(R u87 Z1194 87),(R (R Z4998 u12 12) u76 76),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2006,Z6116,Z2006,Z2006⟩,⟨(R u113 Z2725 113),(R Z7029 u70 70),(R u113 Z2725 113),(R u113 Z2725 113)⟩,Z3635⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3653,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1200 87),(R (R Z5013 u12 12) u76 76),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z2022,Z6134,Z2022,Z2022⟩,⟨Z2737,(R Z7060 u16 16),Z2737,Z2737⟩⟩,⟨⟨(R u65 Z232 65),Z3842,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1410,Z5256,Z1410,Z1410⟩,⟨Z2204,Z6460,Z2204,Z2204⟩,⟨(R u128 Z2874 128),(R Z7362 u16 16),(R u128 Z2874 128),(R u128 Z2874 128)⟩⟩,⟨⟨(R u45 Z633 45),Z4206,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨(R (R Z1649 u16 16) u64 64),(R Z5452 u22 22),(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u45 Z2330 45),(R Z6718 u70 70),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3153 u93 93),Z7535,(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z990,Z4644,Z990,Z990⟩,⟨Z1867,(R Z5870 u124 124),Z1867,Z1867⟩,⟨(R u49 Z2529 49),Z6843,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3376,Z7780,Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1290 90),(R (R Z5029 u12 12) u76 76),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨Z2055,Z6296,Z2055,Z2055⟩,⟨Z2776,Z7131,Z2776,Z2776⟩⟩,⟨⟨(R u87 Z345 87),Z3874,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u29 Z1473 29),Z5291,(R u29 Z1473 29),(R u29 Z1473 29)⟩,⟨(R u107 Z2228 107),Z6516,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2930 113),(R Z7385 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),(R Z4274 u84 84),(R u78 (R Z722 u70 70) 78),(R u78 (R Z722 u70 70) 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5701,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2382,Z6742,Z2382,Z2382⟩,⟨Z3202,Z7606,Z3202,Z3202⟩⟩,⟨⟨Z1006,Z4732,Z1006,Z1006⟩,⟨Z1887,Z5994,Z1887,Z1887⟩,⟨(R u49 Z2579 49),(R (R Z6885 u16 16) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3488,Z7834,Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3761,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u90 Z1348 90),(R (R Z5045 u12 12) u76 76),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2077,Z6366,Z2077,Z2077⟩,⟨(R Z2813 u23 23),(R Z7301 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z406,(R (R (R Z4060 u12 12) u76 76) u84 84),Z406,Z406⟩,⟨(R u90 Z1563 90),(R (R Z5325 u22 22) u84 84),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u43 Z2245 43),Z6580,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u90 Z2990 90),Z7417,(R u90 Z2990 90),(R u90 Z2990 90)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4340 u22 22),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1771,(R Z5787 u124 124),Z1771,Z1771⟩,⟨(R u128 Z2480 128),Z6781,(R u128 Z2480 128),(R u128 Z2480 128)⟩,⟨(R u128 Z3292 128),Z7661,(R u128 Z3292 128),(R u128 Z3292 128)⟩⟩,⟨⟨Z1136,(R (R (R Z4942 u12 12) u76 76) u84 84),Z1136,Z1136⟩,⟨Z1943,(R Z6044 u70 70),Z1943,Z1943⟩,⟨Z2646,(R (R Z6926 u16 16) u70 70),Z2646,Z2646⟩,Z3545⟩⟩,⟨⟨⟨Z139,Z3814,Z139,Z139⟩,⟨Z1384,(R Z5202 u84 84),Z1384,Z1384⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6418,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2847,(R Z7335 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),(R (R Z4100 u12 12) u76 76),(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨Z1605,(R Z5393 u84 84),Z1605,Z1605⟩,⟨(R u109 Z2313 109),Z6658,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R Z3073 u64 64),Z7475,(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨(R Z907 u26 26),(R Z4580 u124 124),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u107 Z1827 107),(R Z5840 u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2512 113),Z6808,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3317,Z7708,Z3317,Z3317⟩⟩,⟨⟨(R u87 Z1183 87),(R (R (R Z4961 u12 12) u22 22) u76 76),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1980,(R Z6078 u70 70),Z1980,Z1980⟩,⟨(R u49 Z2687 49),(R Z7003 u70 70),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3668,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u8 Z1220 8),(R (R Z5017 u12 12) u76 76),(R u8 Z1220 8),(R u8 Z1220 8)⟩,⟨Z2038,Z6160,Z2038,Z2038⟩,⟨(R Z2756 u22 22),(R Z7065 u16 16),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨(R u8 Z251 8),Z3848,(R u8 Z251 8),(R u8 Z251 8)⟩,⟨Z1418,Z5273,Z1418,Z1418⟩,⟨(R u43 Z2213 43),Z6474,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2879,(R Z7367 u16 16),Z2879,Z2879⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1657,(R Z5495 u22 22),Z1657,Z1657⟩,⟨(R u45 Z2335 45),(R Z6723 u70 70),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,Z7553,Z3176,Z3176⟩⟩,⟨⟨Z994,Z4680,Z994,Z994⟩,⟨Z1875,(R Z5968 u16 16),Z1875,Z1875⟩,⟨(R u113 Z2549 113),Z6850,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3399,Z7787,Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u90 Z1335 90),(R (R (R Z5033 u12 12) u76 76) u124 124),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u8 Z2059 8),Z6312,(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2781,Z7158,Z2781,Z2781⟩⟩,⟨⟨(R u8 Z356 8),Z3878,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨(R u29 Z1489 29),Z5299,(R u29 Z1489 29),(R u29 Z1489 29)⟩,⟨(R u107 Z2233 107),Z6540,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2946,(R Z7392 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R Z747 u16 16),(R Z4284 u84 84),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5707,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3234 u64 64),Z7619,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z4927 u12 12) u76 76),Z1042,Z1042⟩,⟨(R u45 Z1892 45),Z6005,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2602 113),(R Z6889 u70 70),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3495⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3765,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u90 Z1352 90),(R (R Z5049 u12 12) u76 76),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨Z2083,Z6384,Z2083,Z2083⟩,⟨(R u87 Z2820 87),(R Z7310 u16 16),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4073 u12 12) u76 76),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u29 Z1573 29),(R Z5374 u84 84),(R u29 Z1573 29),(R u29 Z1573 29)⟩,⟨(R u107 Z2269 107),Z6605,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u43 Z3002 43),Z7429,(R u43 Z3002 43),(R u43 Z3002 43)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4360 u22 22) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1775,Z5798,Z1775,Z1775⟩,⟨(R u49 Z2491 49),Z6787,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R u128 Z3299 128),Z7673,(R u128 Z3299 128),(R u128 Z3299 128)⟩⟩,⟨⟨(R Z1144 u70 70),(R (R (R Z4946 u12 12) u76 76) u84 84),(R Z1144 u70 70),(R Z1144 u70 70)⟩,⟨Z1953,(R Z6054 u70 70),Z1953,Z1953⟩,⟨Z2651,(R Z6965 u70 70),Z2651,Z2651⟩,Z3555⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3820,(R u8 Z160 8),(R u8 Z160 8)⟩,⟨Z1390,(R Z5206 u84 84),Z1390,Z1390⟩,⟨Z2155,Z6430,Z2155,Z2155⟩,⟨Z2856,(R Z7340 u16 16),Z2856,Z2856⟩⟩,⟨⟨Z512,(R (R Z4104 u12 12) u76 76),Z512,Z512⟩,⟨(R u87 Z1615 87),(R Z5402 u84 84),(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u109 Z2317 109),Z6678,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3078 u64 64),Z7483,(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨(R Z932 u84 84),Z4592,(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1843,Z5846,Z1843,Z1843⟩,⟨(R u113 Z2516 113),Z6820,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3322,Z7737,Z3322,Z3322⟩⟩,⟨⟨(R u87 Z1187 87),(R (R (R Z4965 u12 12) u22 22) u76 76),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R Z1991 u70 70),(R Z6086 u70 70),(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R u113 Z2708 113),(R Z7011 u70 70),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3675,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u87 Z1231 87),(R (R Z5021 u12 12) u76 76),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2047,(R Z6240 u16 16),Z2047,Z2047⟩,⟨Z2763,Z7089,Z2763,Z2763⟩⟩,⟨⟨(R u8 Z302 8),Z3860,(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R (R Z1434 u12 12) u26 26),Z5279,(R (R Z1434 u12 12) u26 26),(R (R Z1434 u12 12) u26 26)⟩,⟨(R u43 Z2218 43),Z6482,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u128 Z2884 128),(R Z7373 u16 16),(R u128 Z2884 128),(R u128 Z2884 128)⟩⟩,⟨⟨(R u78 Z698 78),Z4240,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1662,Z5671,Z1662,Z1662⟩,⟨(R u109 Z2358 109),Z6733,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3181 u64 64),Z7568,(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z998,(R Z4700 u124 124),Z998,Z998⟩,⟨Z1879,Z5978,Z1879,Z1879⟩,⟨(R u113 Z2553 113),Z6858,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3417,Z7792,Z3417,Z3417⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3733,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1339 90),(R (R Z5037 u12 12) u76 76),(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨Z2063,Z6328,Z2063,Z2063⟩,⟨Z2786,(R Z7178 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u8 Z363 8),Z3882,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u29 Z1523 29),(R Z5310 u124 124),(R u29 Z1523 29),(R u29 Z1523 29)⟩,⟨(R u107 Z2237 107),Z6556,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z2968 u26 26),Z7399,(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩,⟨⟨Z755,(R Z4300 u84 84),Z755,Z755⟩,⟨Z1746,Z5767,Z1746,Z1746⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6770 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R u128 Z3238 128),Z7646,(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩,⟨⟨(R Z1093 u93 93),(R (R Z4931 u12 12) u76 76),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨(R u45 Z1905 45),Z6010,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u113 Z2612 113),(R Z6895 u70 70),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3774,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u90 Z1356 90),(R (R Z5053 u12 12) u76 76),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨Z2092,Z6396,Z2092,Z2092⟩,⟨(R u87 Z2831 87),(R Z7320 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R (R (R Z480 u12 12) u14 14) u26 26),(R (R Z4082 u12 12) u76 76),(R (R (R Z480 u12 12) u14 14) u26 26),(R (R (R Z480 u12 12) u14 14) u26 26)⟩,⟨Z1579,(R (R Z5379 u84 84) u124 124),Z1579,Z1579⟩,⟨(R u45 Z2298 45),Z6620,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u43 Z3018 43),Z7449,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4484,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1781,Z5819,Z1781,Z1781⟩,⟨(R u49 Z2499 49),Z6794,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨(R u128 Z3306 128),Z7678,(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩,⟨⟨(R u87 Z1175 87),(R (R (R Z4950 u12 12) u76 76) u84 84),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1960,(R Z6062 u70 70),Z1960,Z1960⟩,⟨(R Z2675 u124 124),(R Z6974 u70 70),(R Z2675 u124 124),(R Z2675 u124 124)⟩,Z3575⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),Z3825,(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨Z1394,(R Z5215 u22 22),Z1394,Z1394⟩,⟨Z2176,Z6442,Z2176,Z2176⟩,⟨(R Z2865 u64 64),(R Z7345 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R (R (R Z4112 u12 12) u76 76) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1621 u93 93),(R Z5410 u84 84),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 Z2322 109),Z6690,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 (R u29 Z3121 29) 45),Z7507,(R u45 (R u29 Z3121 29) 45),(R u45 (R u29 Z3121 29) 45)⟩⟩,⟨⟨(R Z959 u23 23),(R Z4612 u124 124),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1856,(R Z5857 u124 124),Z1856,Z1856⟩,⟨(R u113 Z2521 113),Z6824,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3326,Z7756,Z3326,Z3326⟩⟩,⟨⟨(R u87 Z1191 87),(R (R Z4995 u12 12) u76 76),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R Z1995 u70 70),(R Z6096 u70 70),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R u113 Z2718 113),(R Z7024 u70 70),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3683,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1254,(R (R Z5025 u12 12) u76 76),Z1254,Z1254⟩,⟨Z2051,(R Z6260 u16 16),Z2051,Z2051⟩,⟨Z2772,Z7112,Z2772,Z2772⟩⟩,⟨⟨(R u87 Z340 87),Z3864,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u29 Z1467 29),Z5286,(R u29 Z1467 29),(R u29 Z1467 29)⟩,⟨(R u43 Z2224 43),Z6494,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z7378 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u78 (R Z718 u70 70) 78),Z4252,(R u78 (R Z718 u70 70) 78),(R u78 (R Z718 u70 70) 78)⟩,⟨(R u128 Z1669 128),Z5688,(R u128 Z1669 128),(R u128 Z1669 128)⟩,⟨(R u109 (R u78 Z2362 78) 109),Z6738,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨(R u128 Z3188 128),Z7594,(R u128 Z3188 128),(R u128 Z3188 128)⟩⟩,⟨⟨Z1002,Z4716,Z1002,Z1002⟩,⟨Z1883,Z5986,Z1883,Z1883⟩,⟨(R u113 Z2557 113),Z6871,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3463,Z7805,Z3463,Z3463⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3756,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1344 90),(R (R Z5041 u12 12) u76 76),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u8 Z2067 8),Z6352,(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨Z2793,Z7261,Z2793,Z2793⟩⟩,⟨⟨(R u8 Z372 8),Z3886,(R u8 Z372 8),(R u8 Z372 8)⟩,⟨(R u78 Z1559 78),(R (R Z5319 u22 22) u84 84),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u107 Z2241 107),Z6572,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2978,Z7405,Z2978,Z2978⟩⟩,⟨⟨Z773,(R Z4310 u84 84),Z773,Z773⟩,⟨Z1756,Z5773,Z1756,Z1756⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6774 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨(R u128 Z3244 128),Z7653,(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩,⟨⟨Z1128,(R (R Z4935 u12 12) u76 76),Z1128,Z1128⟩,⟨(R u109 Z1925 109),Z6022,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2626,(R (R Z6920 u16 16) u70 70),Z2626,Z2626⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3800,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1362,(R Z5196 u84 84),Z1362,Z1362⟩,⟨(R Z2100 u72 72),Z6408,(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨Z2841,(R Z7326 u16 16),Z2841,Z2841⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),(R (R Z4090 u12 12) u76 76),(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R u29 Z1588 29),(R (R Z5387 u84 84) u124 124),(R u29 Z1588 29),(R u29 Z1588 29)⟩,⟨(R u45 Z2309 45),Z6638,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3044 107),Z7457,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z883,Z4556,Z883,Z883⟩,⟨(R u43 Z1801 43),(R Z5829 u124 124),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2508 113),Z6800,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7693,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩,⟨⟨(R u87 Z1179 87),(R (R (R Z4957 u12 12) u22 22) u76 76),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1966,(R Z6070 u70 70),Z1966,Z1966⟩,⟨(R (R Z2679 u84 84) u124 124),(R Z6992 u70 70),(R (R Z2679 u84 84) u124 124),(R (R Z2679 u84 84) u124 124)⟩,Z3587⟩⟩,⟨⟨⟨(R u1 Z200 1),Z3829,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1401,(R Z5220 u22 22),Z1401,Z1401⟩,⟨Z2196,Z6456,Z2196,Z2196⟩,⟨Z2869,(R Z7354 u16 16),Z2869,Z2869⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4118 u12 12) u76 76),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1630,(R (R Z5416 u84 84) u124 124),Z1630,Z1630⟩,⟨(R u109 Z2326 109),(R Z6713 u70 70),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3137 109),Z7526,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u87 Z980 87),Z4630,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1862,(R Z5861 u124 124),Z1862,Z1862⟩,⟨(R u49 Z2525 49),Z6839,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3341,Z7772,Z3341,Z3341⟩⟩,⟨⟨(R u87 Z1196 87),(R (R (R Z4999 u12 12) u76 76) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2017,Z6118,Z2017,Z2017⟩,⟨(R u113 Z2726 113),(R Z7032 u70 70),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3637⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3654,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1201,(R (R Z5014 u12 12) u76 76),Z1201,Z1201⟩,⟨Z2025,Z6140,Z2025,Z2025⟩,⟨Z2745,(R Z7062 u16 16),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z233 65),Z3843,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1411,Z5257,Z1411,Z1411⟩,⟨Z2206,Z6464,Z2206,Z2206⟩,⟨(R u128 Z2875 128),(R Z7364 u16 16),(R u128 Z2875 128),(R u128 Z2875 128)⟩⟩,⟨⟨(R u45 (R u29 Z634 29) 45),Z4208,(R u45 (R u29 Z634 29) 45),(R u45 (R u29 Z634 29) 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5473 u22 22),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),(R Z6719 u70 70),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3158,Z7540,Z3158,Z3158⟩⟩,⟨⟨Z991,Z4654,Z991,Z991⟩,⟨Z1869,(R Z5872 u124 124),Z1869,Z1869⟩,⟨(R u49 Z2530 49),Z6844,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3378,Z7782,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3710,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1296,(R (R Z5030 u12 12) u76 76),Z1296,Z1296⟩,⟨(R u8 Z2056 8),Z6298,(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2778,Z7139,Z2778,Z2778⟩⟩,⟨⟨(R u87 Z346 87),Z3875,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u29 Z1474 29),Z5293,(R u29 Z1474 29),(R u29 Z1474 29)⟩,⟨(R u107 Z2229 107),Z6518,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u113 Z2934 113),(R Z7386 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u78 (R Z723 u70 70) 78),(R Z4275 u84 84),(R u78 (R Z723 u70 70) 78),(R u78 (R Z723 u70 70) 78)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5703,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6754,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3209,Z7608,Z3209,Z3209⟩⟩,⟨⟨Z1007,(R (R (R Z4921 u12 12) u76 76) u84 84),Z1007,Z1007⟩,⟨Z1888,Z5996,Z1888,Z1888⟩,⟨(R u49 Z2586 49),(R Z6886 u70 70),(R u49 Z2586 49),(R u49 Z2586 49)⟩,⟨Z3489,Z7837,Z3489,Z3489⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3762,(R Z87 u70 70),(R Z87 u70 70)⟩,⟨(R u90 Z1349 90),(R (R Z5046 u12 12) u76 76),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2078,Z6368,Z2078,Z2078⟩,⟨Z2816,(R Z7302 u16 16),Z2816,Z2816⟩⟩,⟨⟨(R u1 Z411 1),(R (R (R Z4061 u12 12) u22 22) u76 76),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z5353 u84 84),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R u43 Z2247 43),Z6582,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u90 Z2991 90),Z7418,(R u90 Z2991 90),(R u90 Z2991 90)⟩⟩,⟨⟨(R u78 Z807 78),(R Z4344 u22 22),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1772,Z5788,Z1772,Z1772⟩,⟨(R u128 Z2481 128),Z6783,(R u128 Z2481 128),(R u128 Z2481 128)⟩,⟨(R u128 Z3293 128),Z7662,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩,⟨⟨Z1139,(R (R (R Z4943 u12 12) u76 76) u84 84),Z1139,Z1139⟩,⟨Z1946,(R Z6048 u70 70),Z1946,Z1946⟩,⟨Z2647,(R Z6940 u70 70),Z2647,Z2647⟩,Z3546⟩⟩,⟨⟨⟨Z141,Z3816,Z141,Z141⟩,⟨Z1385,(R Z5203 u84 84),Z1385,Z1385⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6420,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2850,(R Z7337 u16 16),Z2850,Z2850⟩⟩,⟨⟨(R u78 Z503 78),(R (R Z4101 u12 12) u76 76),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u87 Z1606 87),(R (R Z5394 u84 84) u124 124),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2314 109),Z6664,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R Z3074 u64 64),Z7476,(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z4584,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u107 Z1828 107),Z5843,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2513 113),Z6812,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3318,Z7718,Z3318,Z3318⟩⟩,⟨⟨(R u87 Z1184 87),(R (R (R Z4962 u12 12) u22 22) u76 76),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1981,(R Z6080 u70 70),Z1981,Z1981⟩,⟨(R u49 Z2688 49),(R Z7004 u70 70),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3670,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u8 Z1221 8),(R (R (R Z5018 u12 12) u76 76) u124 124),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨Z2043,Z6182,Z2043,Z2043⟩,⟨(R Z2757 u22 22),Z7068,(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u8 Z260 8),Z3854,(R u8 Z260 8),(R u8 Z260 8)⟩,⟨Z1420,(R Z5274 u124 124),Z1420,Z1420⟩,⟨(R u43 Z2214 43),Z6476,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u128 Z2880 128),(R Z7368 u16 16),(R u128 Z2880 128),(R u128 Z2880 128)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4224,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u128 Z1658 128),(R (R Z5500 u22 22) u124 124),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u45 Z2337 45),(R Z6725 u70 70),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3177,Z7554,Z3177,Z3177⟩⟩,⟨⟨Z995,(R Z4684 u124 124),Z995,Z995⟩,⟨Z1876,Z5970,Z1876,Z1876⟩,⟨(R u113 Z2550 113),Z6851,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3412,Z7788,Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1336 90),(R (R Z5034 u12 12) u76 76),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2060,Z6316,Z2060,Z2060⟩,⟨Z2782,Z7159,Z2782,Z2782⟩⟩,⟨⟨(R u8 Z357 8),Z3879,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨(R u29 Z1490 29),(R Z5300 u124 124),(R u29 Z1490 29),(R u29 Z1490 29)⟩,⟨(R u107 Z2234 107),Z6542,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2947,(R Z7393 u16 16),Z2947,Z2947⟩⟩,⟨⟨(R Z748 u16 16),(R Z4292 u84 84),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1731,Z5761,Z1731,Z1731⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6766 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3235 u64 64),Z7633,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R (R Z4928 u12 12) u76 76),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u45 Z1898 45),Z6006,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u113 Z2603 113),(R Z6891 u70 70),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3496⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3767,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u90 Z1353 90),(R (R Z5050 u12 12) u76 76),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2086,Z6386,Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R Z7314 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4075 u12 12) u76 76),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u29 Z1575 29),(R Z5375 u84 84),(R u29 Z1575 29),(R u29 Z1575 29)⟩,⟨(R u107 Z2270 107),Z6606,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u43 Z3005 43),Z7444,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4364 u22 22),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1778,(R Z5814 u124 124),Z1778,Z1778⟩,⟨(R u49 Z2494 49),Z6788,(R u49 Z2494 49),(R u49 Z2494 49)⟩,⟨(R u128 Z3300 128),Z7674,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩,⟨⟨(R Z1145 u70 70),(R (R (R Z4947 u12 12) u76 76) u84 84),(R Z1145 u70 70),(R Z1145 u70 70)⟩,⟨Z1955,(R Z6056 u70 70),Z1955,Z1955⟩,⟨Z2652,(R Z6966 u70 70),Z2652,Z2652⟩,Z3557⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z3821,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1391,(R Z5207 u84 84),Z1391,Z1391⟩,⟨Z2169,Z6432,Z2169,Z2169⟩,⟨Z2859,(R Z7341 u16 16),Z2859,Z2859⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4106 u12 12) u76 76),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u87 Z1616 87),(R (R Z5405 u84 84) u124 124),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u109 Z2319 109),Z6680,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3105,Z7496,Z3105,Z3105⟩⟩,⟨⟨Z936,Z4600,Z936,Z936⟩,⟨Z1849,(R Z5850 u124 124),Z1849,Z1849⟩,⟨(R u113 Z2518 113),Z6821,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3323,Z7742,Z3323,Z3323⟩⟩,⟨⟨(R u87 Z1188 87),(R (R Z4992 u12 12) u76 76),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z1992 u70 70),(R Z6088 u70 70),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨(R u113 Z2712 113),(R Z7016 u70 70),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3677,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u87 Z1236 87),(R (R Z5022 u12 12) u76 76),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2048,(R Z6242 u16 16),Z2048,Z2048⟩,⟨Z2764,Z7101,Z2764,Z2764⟩⟩,⟨⟨(R u8 Z305 8),Z3861,(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R (R Z1437 u12 12) u26 26),Z5280,(R (R Z1437 u12 12) u26 26),(R (R Z1437 u12 12) u26 26)⟩,⟨(R u43 Z2221 43),Z6484,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2885,(R Z7374 u16 16),Z2885,Z2885⟩⟩,⟨⟨(R u78 Z700 78),(R Z4244 u124 124),(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1665,(R Z5677 u124 124),Z1665,Z1665⟩,⟨(R u109 (R u78 Z2359 78) 109),Z6734,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩,⟨(R Z3182 u64 64),Z7572,(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z999,Z4704,Z999,Z999⟩,⟨Z1880,Z5980,Z1880,Z1880⟩,⟨(R u113 Z2554 113),Z6863,(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3418,Z7797,Z3418,Z3418⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3735,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1340 90),(R (R Z5038 u12 12) u76 76),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u8 Z2064 8),Z6330,(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2787,(R Z7182 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u8 Z365 8),Z3883,(R u8 Z365 8),(R u8 Z365 8)⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5311 u124 124),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u107 Z2238 107),Z6562,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R Z2970 u26 26),Z7401,(R Z2970 u26 26),(R Z2970 u26 26)⟩⟩,⟨⟨Z756,(R (R Z4304 u84 84) u124 124),Z756,Z756⟩,⟨Z1749,Z5769,Z1749,Z1749⟩,⟨Z2435,(R Z6771 u16 16),Z2435,Z2435⟩,⟨(R u128 Z3239 128),Z7647,(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩,⟨⟨Z1122,(R (R Z4932 u12 12) u76 76),Z1122,Z1122⟩,⟨Z1913,Z6012,Z1913,Z1913⟩,⟨(R u113 Z2614 113),(R Z6896 u70 70),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3793,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u90 Z1358 90),(R (R (R Z5054 u12 12) u76 76) u124 124),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R Z2097 u72 72),Z6402,(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨(R u87 Z2833 87),(R Z7321 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R (R Z481 u12 12) u14 14),(R (R Z4083 u12 12) u76 76),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1582,(R Z5380 u84 84),Z1582,Z1582⟩,⟨(R u45 Z2299 45),Z6624,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),Z7450,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4492,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1782,(R Z5825 u124 124),Z1782,Z1782⟩,⟨(R u49 Z2505 49),Z6796,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u128 Z3310 128),Z7679,(R u128 Z3310 128),(R u128 Z3310 128)⟩⟩,⟨⟨(R u87 Z1176 87),(R (R (R Z4951 u12 12) u76 76) u84 84),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1961,(R Z6064 u70 70),Z1961,Z1961⟩,⟨(R (R Z2676 u84 84) u124 124),(R Z6976 u70 70),(R (R Z2676 u84 84) u124 124),(R (R Z2676 u84 84) u124 124)⟩,Z3578⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),Z3826,(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1395,(R Z5216 u22 22),Z1395,Z1395⟩,⟨Z2177,Z6450,Z2177,Z2177⟩,⟨(R Z2866 u64 64),(R Z7347 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4114 u12 12) u76 76),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1625,(R Z5411 u84 84),Z1625,Z1625⟩,⟨(R u109 Z2323 109),Z6692,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 (R u29 Z3124 29) 45),Z7522,(R u45 (R u29 Z3124 29) 45),(R u45 (R u29 Z3124 29) 45)⟩⟩,⟨⟨Z960,Z4616,Z960,Z960⟩,⟨Z1858,Z5858,Z1858,Z1858⟩,⟨Z2522,Z6829,Z2522,Z2522⟩,⟨Z3327,Z7763,Z3327,Z3327⟩⟩,⟨⟨(R u87 Z1192 87),(R (R Z4996 u12 12) u76 76),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1996,(R Z6108 u16 16),Z1996,Z1996⟩,⟨(R u113 Z2719 113),(R Z7027 u70 70),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3684,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z1278 u26 26),(R (R (R Z5026 u12 12) u76 76) u124 124),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z2052,(R Z6264 u16 16),Z2052,Z2052⟩,⟨Z2773,Z7113,Z2773,Z2773⟩⟩,⟨⟨Z341,Z3866,Z341,Z341⟩,⟨(R u29 Z1468 29),Z5287,(R u29 Z1468 29),(R u29 Z1468 29)⟩,⟨(R u43 Z2225 43),Z6496,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2916,(R Z7379 u16 16),Z2916,Z2916⟩⟩,⟨⟨(R u78 (R Z719 u70 70) 78),(R Z4266 u84 84),(R u78 (R Z719 u70 70) 78),(R u78 (R Z719 u70 70) 78)⟩,⟨(R u128 Z1670 128),Z5696,(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 Z2363 109),Z6739,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R u128 Z3195 128),Z7599,(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩,⟨⟨Z1003,Z4720,Z1003,Z1003⟩,⟨Z1884,Z5988,Z1884,Z1884⟩,⟨(R u113 Z2558 113),Z6872,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3464,Z7818,Z3464,Z3464⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3758,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1345 90),(R (R Z5042 u12 12) u76 76),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u8 Z2068 8),Z6356,(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨Z2795,(R Z7293 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),(R (R Z4054 u12 12) u76 76),(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1560,(R (R Z5321 u22 22) u84 84),Z1560,Z1560⟩,⟨Z2242,Z6574,Z2242,Z2242⟩,⟨(R u90 Z2979 90),Z7406,(R u90 Z2979 90),(R u90 Z2979 90)⟩⟩,⟨⟨Z774,(R Z4312 u84 84),Z774,Z774⟩,⟨Z1768,(R Z5780 u124 124),Z1768,Z1768⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6776 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R u128 Z3246 128),Z7654,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩,⟨⟨Z1130,(R (R Z4936 u12 12) u76 76),Z1130,Z1130⟩,⟨(R u109 Z1930 109),(R Z6032 u70 70),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2628,(R (R Z6922 u16 16) u70 70),Z2628,Z2628⟩,Z3522⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3810,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1365,(R Z5198 u84 84),Z1365,Z1365⟩,⟨(R Z2101 u72 72),Z6410,(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2843,(R Z7330 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R (R Z485 u12 12) u14 14) u26 26),(R (R Z4092 u12 12) u76 76),(R (R (R Z485 u12 12) u14 14) u26 26),(R (R (R Z485 u12 12) u14 14) u26 26)⟩,⟨Z1591,(R Z5390 u84 84),Z1591,Z1591⟩,⟨(R u45 Z2310 45),Z6640,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3045 107),Z7462,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R (R Z904 u22 22) u26 26),Z4560,(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u107 Z1815 107),Z5831,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2509 113),Z6801,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R u128 Z3314 128),Z7694,(R u128 Z3314 128),(R u128 Z3314 128)⟩⟩,⟨⟨(R u87 Z1180 87),(R (R (R Z4958 u12 12) u22 22) u76 76),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1967,(R Z6072 u70 70),Z1967,Z1967⟩,⟨(R (R Z2680 u84 84) u124 124),(R Z6993 u70 70),(R (R Z2680 u84 84) u124 124),(R (R Z2680 u84 84) u124 124)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z206 1),Z3830,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1407,(R Z5221 u22 22),Z1407,Z1407⟩,⟨Z2201,Z6457,Z2201,Z2201⟩,⟨(R u128 Z2871 128),(R Z7356 u16 16),(R u128 Z2871 128),(R u128 Z2871 128)⟩⟩,⟨⟨(R Z559 u76 76),(R (R Z4119 u12 12) u76 76),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1636,(R Z5417 u84 84),Z1636,Z1636⟩,⟨(R u109 Z2327 109),(R (R Z6715 u16 16) u70 70),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3139 109),Z7527,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u87 Z981 87),Z4632,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1863,Z5865,Z1863,Z1863⟩,⟨(R u49 Z2526 49),Z6840,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3372,Z7774,Z3372,Z3372⟩⟩,⟨⟨(R u87 Z1197 87),(R (R Z5000 u12 12) u76 76),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2018,Z6124,Z2018,Z2018⟩,⟨Z2731,(R Z7053 u16 16),Z2731,Z2731⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3656,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u8 Z1218 8),(R (R Z5015 u12 12) u76 76),(R u8 Z1218 8),(R u8 Z1218 8)⟩,⟨Z2026,Z6152,Z2026,Z2026⟩,⟨Z2746,(R Z7063 u16 16),Z2746,Z2746⟩⟩,⟨⟨(R u65 Z239 65),Z3845,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1412,Z5270,Z1412,Z1412⟩,⟨(R u43 Z2210 43),Z6466,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u128 Z2877 128),(R Z7365 u16 16),(R u128 Z2877 128),(R u128 Z2877 128)⟩⟩,⟨⟨(R u45 (R u29 Z638 29) 45),Z4214,(R u45 (R u29 Z638 29) 45),(R u45 (R u29 Z638 29) 45)⟩,⟨(R (R Z1651 u16 16) u64 64),(R Z5482 u22 22),(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u45 Z2332 45),(R Z6721 u70 70),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3165,Z7541,Z3165,Z3165⟩⟩,⟨⟨Z992,Z4656,Z992,Z992⟩,⟨Z1870,(R Z5954 u70 70),Z1870,Z1870⟩,⟨(R u49 Z2531 49),Z6845,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3392,Z7783,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z35,Z3712,Z35,Z35⟩,⟨(R Z1306 u93 93),(R (R Z5031 u12 12) u76 76),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2057,Z6302,Z2057,Z2057⟩,⟨Z2779,Z7141,Z2779,Z2779⟩⟩,⟨⟨(R Z348 u72 72),Z3876,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨(R u29 Z1475 29),(R Z5295 u124 124),(R u29 Z1475 29),(R u29 Z1475 29)⟩,⟨(R u107 Z2230 107),Z6534,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R Z7388 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z724,(R Z4280 u84 84),Z724,Z724⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5704,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6758,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3211,Z7612,Z3211,Z3211⟩⟩,⟨⟨Z1008,(R (R (R Z4922 u12 12) u22 22) u76 76),Z1008,Z1008⟩,⟨Z1889,Z6000,Z1889,Z1889⟩,⟨(R u49 Z2588 49),(R Z6887 u70 70),(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3491,Z7843,Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z88,Z3763,Z88,Z88⟩,⟨(R u90 Z1350 90),(R (R Z5047 u12 12) u76 76),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨Z2080,Z6372,Z2080,Z2080⟩,⟨(R u87 Z2817 87),(R Z7303 u16 16),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u1 Z414 1),(R (R (R Z4062 u12 12) u22 22) u76 76),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u78 Z1565 78),(R Z5357 u84 84),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u43 Z2248 43),Z6584,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u90 Z2992 90),Z7424,(R u90 Z2992 90),(R u90 Z2992 90)⟩⟩,⟨⟨(R u78 Z819 78),(R Z4352 u22 22),(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1773,Z5789,Z1773,Z1773⟩,⟨Z2483,Z6784,Z2483,Z2483⟩,⟨(R u128 Z3294 128),Z7667,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩,⟨⟨(R Z1142 u70 70),(R (R (R Z4944 u12 12) u76 76) u84 84),(R Z1142 u70 70),(R Z1142 u70 70)⟩,⟨Z1949,(R Z6050 u70 70),Z1949,Z1949⟩,⟨Z2648,(R Z6953 u70 70),Z2648,Z2648⟩,Z3547⟩⟩,⟨⟨⟨(R u8 Z147 8),Z3817,(R u8 Z147 8),(R u8 Z147 8)⟩,⟨Z1388,(R Z5204 u84 84),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6422,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2852,(R Z7338 u16 16),Z2852,Z2852⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),(R (R Z4102 u12 12) u76 76),(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨(R u87 Z1607 87),(R Z5395 u84 84),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2315 109),Z6674,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R Z3075 u64 64),Z7479,(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨(R u90 Z926 90),Z4586,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R u107 Z1830 107),(R Z5844 u124 124),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2514 113),Z6813,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3320,Z7733,Z3320,Z3320⟩⟩,⟨⟨(R u87 Z1185 87),(R (R (R (R Z4963 u12 12) u22 22) u76 76) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1986,(R Z6082 u70 70),Z1986,Z1986⟩,⟨(R u49 Z2694 49),(R Z7005 u70 70),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3672,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1223 u22 22) u23 23),(R (R Z5019 u12 12) u76 76),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨Z2044,Z6220,Z2044,Z2044⟩,⟨(R Z2759 u22 22),Z7074,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨(R (R Z272 u14 14) u22 22),Z3858,(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1422,Z5275,Z1422,Z1422⟩,⟨(R u43 Z2216 43),Z6478,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u128 Z2881 128),(R Z7371 u16 16),(R u128 Z2881 128),(R u128 Z2881 128)⟩⟩,⟨⟨(R u109 Z657 109),Z4232,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u128 Z1660 128),(R Z5505 u22 22),(R u128 Z1660 128),(R u128 Z1660 128)⟩,⟨(R u109 Z2356 109),(R Z6728 u70 70),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R Z3179 u64 64),Z7557,(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z996,Z4688,Z996,Z996⟩,⟨Z1877,Z5972,Z1877,Z1877⟩,⟨(R u113 Z2551 113),Z6852,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3413,Z7789,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3721,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1337 90),(R (R Z5035 u12 12) u76 76),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2061,Z6320,Z2061,Z2061⟩,⟨Z2783,Z7160,Z2783,Z2783⟩⟩,⟨⟨(R u8 Z359 8),Z3880,(R u8 Z359 8),(R u8 Z359 8)⟩,⟨(R u29 Z1492 29),(R Z5304 u124 124),(R u29 Z1492 29),(R u29 Z1492 29)⟩,⟨(R u107 Z2235 107),Z6552,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2949,(R Z7395 u16 16),Z2949,Z2949⟩⟩,⟨⟨(R Z749 u16 16),(R Z4294 u84 84),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1742,Z5763,Z1742,Z1742⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6767 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3236 u64 64),Z7637,(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u87 Z1071 87),(R (R Z4929 u12 12) u76 76),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u45 Z1899 45),Z6007,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2604 113),(R Z6892 u70 70),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3769,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u90 Z1354 90),(R (R (R Z5051 u12 12) u76 76) u124 124),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨Z2087,Z6388,Z2087,Z2087⟩,⟨(R u87 Z2823 87),(R Z7315 u16 16),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z455,(R (R Z4076 u12 12) u76 76),Z455,Z455⟩,⟨(R u29 Z1576 29),(R Z5376 u84 84),(R u29 Z1576 29),(R u29 Z1576 29)⟩,⟨(R u107 Z2273 107),Z6612,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3007 43),Z7447,(R u43 Z3007 43),(R u43 Z3007 43)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4368 u22 22),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1779,(R Z5815 u124 124),Z1779,Z1779⟩,⟨(R u49 Z2495 49),Z6790,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u128 Z3304 128),Z7675,(R u128 Z3304 128),(R u128 Z3304 128)⟩⟩,⟨⟨(R Z1146 u70 70),(R (R (R Z4948 u12 12) u76 76) u84 84),(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z1956,(R Z6058 u70 70),Z1956,Z1956⟩,⟨Z2660,(R Z6972 u70 70),Z2660,Z2660⟩,Z3572⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z3823,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1392,(R Z5210 u22 22),Z1392,Z1392⟩,⟨Z2174,Z6434,Z2174,Z2174⟩,⟨(R Z2861 u64 64),(R Z7343 u16 16),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u43 Z530 43),(R (R Z4108 u12 12) u76 76),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1617,(R Z5407 u84 84),Z1617,Z1617⟩,⟨(R u109 Z2320 109),Z6682,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u45 Z3108 45),Z7502,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R Z957 u23 23),Z4604,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1850,(R Z5851 u124 124),Z1850,Z1850⟩,⟨(R u113 Z2519 113),Z6822,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,Z7754,Z3324,Z3324⟩⟩,⟨⟨(R u87 Z1189 87),(R (R Z4993 u12 12) u76 76),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R Z1993 u70 70),(R Z6092 u70 70),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R u113 Z2713 113),(R Z7022 u70 70),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3680,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1242,(R (R Z5023 u12 12) u76 76),Z1242,Z1242⟩,⟨Z2049,(R Z6248 u16 16),Z2049,Z2049⟩,⟨Z2769,Z7108,Z2769,Z2769⟩⟩,⟨⟨(R u8 Z307 8),Z3862,(R u8 Z307 8),(R u8 Z307 8)⟩,⟨(R u90 Z1440 90),(R Z5282 u124 124),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u43 Z2222 43),Z6486,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u128 Z2886 128),(R Z7375 u16 16),(R u128 Z2886 128),(R u128 Z2886 128)⟩⟩,⟨⟨(R u78 Z709 78),Z4246,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R u128 Z1667 128),Z5682,(R u128 Z1667 128),(R u128 Z1667 128)⟩,⟨(R u109 Z2360 109),Z6735,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3184 u64 64),Z7584,(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z1000,Z4708,Z1000,Z1000⟩,⟨Z1881,Z5982,Z1881,Z1881⟩,⟨(R u113 Z2555 113),Z6869,(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3460,Z7803,Z3460,Z3460⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3737,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1341 90),(R (R (R Z5039 u12 12) u76 76) u124 124),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u8 Z2065 8),Z6332,(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨Z2789,Z7232,Z2789,Z2789⟩⟩,⟨⟨(R u8 Z366 8),Z3884,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨(R u90 Z1556 90),Z5312,(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u107 Z2239 107),Z6564,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R Z2971 u26 26),Z7402,(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z758,(R Z4306 u84 84),Z758,Z758⟩,⟨Z1754,(R Z5771 u124 124),Z1754,Z1754⟩,⟨(R Z2457 u16 16),(R Z6772 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R u128 Z3241 128),Z7648,(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩,⟨⟨Z1125,(R (R Z4933 u12 12) u76 76),Z1125,Z1125⟩,⟨(R u109 Z1918 109),Z6016,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2616 113),(R Z6898 u70 70),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3794,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u90 Z1359 90),(R (R (R Z5055 u12 12) u76 76) u124 124),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R Z2098 u72 72),Z6404,(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨Z2834,(R Z7323 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R (R Z482 u12 12) u14 14) u26 26),(R (R Z4084 u12 12) u76 76),(R (R (R Z482 u12 12) u14 14) u26 26),(R (R (R Z482 u12 12) u14 14) u26 26)⟩,⟨(R u29 Z1584 29),(R Z5381 u84 84),(R u29 Z1584 29),(R u29 Z1584 29)⟩,⟨(R u45 Z2300 45),Z6630,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3041 107),Z7455,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4496,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1784,Z5827,Z1784,Z1784⟩,⟨(R u113 Z2506 113),Z6797,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u128 (R Z3311 u124 124) 128),Z7682,(R u128 (R Z3311 u124 124) 128),(R u128 (R Z3311 u124 124) 128)⟩⟩,⟨⟨(R u87 Z1177 87),(R (R (R Z4954 u12 12) u22 22) u76 76),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1962,(R Z6066 u70 70),Z1962,Z1962⟩,⟨(R Z2677 u84 84),(R Z6986 u70 70),(R Z2677 u84 84),(R Z2677 u84 84)⟩,Z3581⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),Z3827,(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1398,(R Z5218 u22 22),Z1398,Z1398⟩,⟨Z2178,Z6452,Z2178,Z2178⟩,⟨Z2867,(R Z7351 u16 16),Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4116 u12 12) u76 76),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1626,(R (R Z5412 u84 84) u124 124),Z1626,Z1626⟩,⟨(R u109 Z2324 109),Z6693,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 (R u29 Z3125 29) 45),Z7523,(R u45 (R u29 Z3125 29) 45),(R u45 (R u29 Z3125 29) 45)⟩⟩,⟨⟨(R Z962 u23 23),Z4620,(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1859,Z5859,Z1859,Z1859⟩,⟨(R u49 Z2523 49),Z6833,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3328,Z7769,Z3328,Z3328⟩⟩,⟨⟨(R u87 Z1193 87),(R (R Z4997 u12 12) u76 76),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1997,Z6112,Z1997,Z1997⟩,⟨(R u113 Z2720 113),(R Z7028 u70 70),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3688,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1283 90),(R (R Z5027 u12 12) u76 76),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨(R u8 Z2053 8),(R Z6276 u16 16),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2774,Z7122,Z2774,Z2774⟩⟩,⟨⟨(R u87 Z342 87),Z3868,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u29 Z1469 29),Z5288,(R u29 Z1469 29),(R u29 Z1469 29)⟩,⟨(R u107 Z2226 107),Z6504,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2921 113),(R Z7383 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u78 Z720 78),(R Z4268 u84 84),(R u78 Z720 78),(R u78 Z720 78)⟩,⟨(R u128 Z1671 128),(R Z5699 u124 124),(R u128 Z1671 128),(R u128 Z1671 128)⟩,⟨(R u109 (R u78 Z2364 78) 109),Z6740,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨(R u128 Z3198 128),Z7600,(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩,⟨⟨Z1004,(R Z4724 u124 124),Z1004,Z1004⟩,⟨Z1885,Z5990,Z1885,Z1885⟩,⟨Z2575,Z6874,Z2575,Z2575⟩,⟨Z3465,Z7828,Z3465,Z3465⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3759,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1346 90),(R (R Z5043 u12 12) u76 76),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u8 Z2069 8),Z6360,(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2809 u23 23),(R Z7295 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R (R u8 Z377 8) u16 16),(R (R Z4056 u12 12) u76 76),(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u78 Z1561 78),(R (R Z5323 u22 22) u84 84),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u43 Z2243 43),Z6577,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u90 Z2982 90),Z7407,(R u90 Z2982 90),(R u90 Z2982 90)⟩⟩,⟨⟨Z775,(R Z4324 u22 22),Z775,Z775⟩,⟨Z1769,Z5782,Z1769,Z1769⟩,⟨(R u128 Z2475 128),Z6779,(R u128 Z2475 128),(R u128 Z2475 128)⟩,⟨Z3250,Z7656,Z3250,Z3250⟩⟩,⟨⟨Z1132,(R (R (R (R Z4937 u12 12) u22 22) u76 76) u84 84),Z1132,Z1132⟩,⟨(R u109 Z1931 109),(R Z6036 u70 70),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2639,(R (R Z6923 u16 16) u70 70),Z2639,Z2639⟩,Z3524⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3811,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1371,(R Z5200 u84 84),Z1371,Z1371⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6412,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R Z7333 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),(R (R Z4094 u12 12) u76 76),(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u87 Z1603 87),(R Z5391 u84 84),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2311 45),Z6646,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3047 u124 124),Z7463,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z4568,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,⟨(R u107 Z1818 107),Z5834,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2510 113),Z6802,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R u128 (R Z3315 u124 124) 128),Z7701,(R u128 (R Z3315 u124 124) 128),(R u128 (R Z3315 u124 124) 128)⟩⟩,⟨⟨(R u87 Z1181 87),(R (R (R Z4959 u12 12) u22 22) u76 76),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1969,(R Z6074 u70 70),Z1969,Z1969⟩,⟨Z2681,(R Z6995 u70 70),Z2681,Z2681⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3831,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1408,Z5248,Z1408,Z1408⟩,⟨Z2202,Z6458,Z2202,Z2202⟩,⟨Z2872,(R Z7358 u16 16),Z2872,Z2872⟩⟩,⟨⟨Z618,(R (R Z4120 u12 12) u76 76),Z618,Z618⟩,⟨(R Z1647 u64 64),(R Z5447 u22 22),(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u109 Z2328 109),(R Z6716 u70 70),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u109 Z3143 109),Z7528,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z982,Z4636,Z982,Z982⟩,⟨Z1864,(R Z5866 u124 124),Z1864,Z1864⟩,⟨(R u49 Z2527 49),Z6841,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3373,Z7776,Z3373,Z3373⟩⟩,⟨⟨(R u87 Z1198 87),(R (R Z5001 u12 12) u76 76),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2020,Z6126,Z2020,Z2020⟩,⟨Z2734,(R Z7056 u16 16),Z2734,Z2734⟩,Z3641⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p30122 ok30122)
