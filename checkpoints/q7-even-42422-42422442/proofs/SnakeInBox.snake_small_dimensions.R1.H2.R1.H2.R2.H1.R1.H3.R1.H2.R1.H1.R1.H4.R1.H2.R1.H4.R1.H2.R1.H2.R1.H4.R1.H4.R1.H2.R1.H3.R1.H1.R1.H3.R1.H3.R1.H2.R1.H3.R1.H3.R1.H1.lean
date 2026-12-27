import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1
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
private def s33094 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522845) (lf 57349) (lf 57349)) (node (lf 34636696838159) (lf 1008922877850550356) (lf 34636696838159) (lf 34636696838159)) (node (lf 1597507) (lf 109963645616186) (lf 1597507) (lf 1597507)) (node (lf 1810637) (lf 8707655913298387664908) (lf 1810637) (lf 1810637))) (node (node (lf 9740205138888510980100) (lf 3490127) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 11611234443) (lf 7600977371862391160848) (lf 11611234443) (lf 11611234443)) (node (lf 8560262142083443753096) (lf 1008918473160097844) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16443547845) (lf 9002812830075578630164) (lf 16443547845) (lf 16443547845))) (node (node (lf 10671480967) (lf 900827137522073616) (lf 10671480967) (lf 10671480967)) (node (lf 1369129474381414416) (lf 10603446300) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 5436465229) (lf 140752454795278) (lf 5436465229) (lf 5436465229)) (node (lf 7449976881) (lf 1044942876427747396) (lf 7449976881) (lf 7449976881))) (node (node (lf 83418980840616371454885892) (lf 13826023502) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 4362543157) (lf 102265185058846) (lf 4362543157) (lf 4362543157)) (node (lf 2023641) (lf 1062937482117349384) (lf 2023641) (lf 2023641)) (node (lf 17248985325) (lf 8707691958588081111082) (lf 17248985325) (lf 17248985325)))) (node (node (node (lf 1597575) (lf 3260711) (lf 1597575) (lf 1597575)) (node (lf 123705863954577) (lf 9663905808) (lf 123705863954577) (lf 123705863954577)) (node (lf 125908377247941) (lf 139651399532616) (lf 125908377247941) (lf 125908377247941)) (node (lf 123709622460577) (lf 1153049057351761932) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 2885787659) (lf 3473761) (lf 2885787659) (lf 2885787659)) (node (lf 59926403964941) (lf 7822131139562495524888) (lf 59926403964941) (lf 59926403964941)) (node (lf 51132458639373) (lf 8265006136212335362102) (lf 51132458639373) (lf 51132458639373)) (node (lf 9076870068535266164902) (lf 828752502127525924) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 10035389090457605750792) (lf 954870333587488792) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 837769598262853778) (lf 94561490010140) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 6510223377) (lf 17181179987) (lf 6510223377) (lf 6510223377)) (node (lf 16577896691) (lf 7674593222366639472676) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 1144021519279570988) (lf 10268893331) (lf 10268893331)) (node (lf 34638576115755) (lf 954849988058710046) (lf 34638576115755) (lf 34638576115755)) (node (lf 5973385241) (lf 7674728314962298044424) (lf 5973385241) (lf 5973385241)) (node (lf 141304358985967) (lf 1153029268558086192) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 4630683653) (lf 3506487) (lf 4630683653) (lf 4630683653)) (node (lf 1351843) (lf 94567664025616) (lf 1351843) (lf 1351843)) (node (lf 13490512007) (lf 954857684640104492) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 8707655914397899292686) (lf 1925349) (lf 1925349))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 130303739125901) (lf 900803493190074392) (lf 130303739125901) (lf 130303739125901)) (node (lf 121510062301325) (lf 9371900854828492554298) (lf 121510062301325) (lf 121510062301325)) (node (lf 15906726091) (lf 882798996190953514) (lf 15906726091) (lf 15906726091))) (node (node (lf 97317584773257) (lf 107215269134364) (lf 97317584773257) (lf 97317584773257)) (node (lf 3825639445) (lf 918834384642424860) (lf 3825639445) (lf 3825639445)) (node (lf 1008921229187940496) (lf 950360687853895722) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 8523800631) (lf 6789203550022498926628) (lf 8523800631) (lf 8523800631))) (node (node (lf 10330573028832560988168) (lf 116561319460916) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 4362510365) (lf 7822320294045380313118) (lf 4362510365) (lf 4362510365)) (node (lf 680011) (lf 792721504743063564) (lf 680011) (lf 680011)) (node (lf 3252619) (lf 1153029268692303922) (lf 3252619) (lf 3252619)))) (node (node (node (lf 4764803079) (lf 3195205) (lf 4764803079) (lf 4764803079)) (node (lf 1324114369164140578) (lf 918813493921480720) (lf 1324114369164140578) (lf 1324114369164140578)) (node (lf 114912455614661) (lf 918836583665713204) (lf 114912455614661) (lf 114912455614661)) (node (lf 7852597349) (lf 7674584206371291693076) (lf 7852597349) (lf 7852597349))) (node (node (lf 918828891447050372) (lf 3359103) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040468623) (lf 7822257240352062128152) (lf 16040468623) (lf 16040468623)) (node (lf 100948774286038799349235726) (lf 9371900862525073948744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 130307497500845) (lf 936846589766008882) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013707411) (lf 1008913529518686238) (lf 12013707411) (lf 12013707411)) (node (lf 135802102669491) (lf 918844280247222300) (lf 135802102669491) (lf 135802102669491)) (node (lf 9003002018649834406084) (lf 17181696062) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8523833459) (lf 8707908128071660404772) (lf 8523833459) (lf 8523833459))) (node (node (lf 7969822186296669536392) (lf 900827140340645946) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 11732696719620923932726) (lf 12885426228) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 2056395) (lf 8707601870102859120652) (lf 2056395) (lf 2056395)) (node (lf 3440913) (lf 140753461166142) (lf 3440913) (lf 3440913))))) (node (node (node (node (lf 90119) (lf 3473695) (lf 90119) (lf 90119)) (node (lf 10551960982613777367054) (lf 5829855753602429288464) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630403) (lf 123157785346106) (lf 1630403) (lf 1630403)) (node (lf 778271) (lf 828739301411323916) (lf 778271) (lf 778271))) (node (node (lf 110511187370119) (lf 3424597) (lf 110511187370119) (lf 110511187370119)) (node (lf 12550758539) (lf 10200776728) (lf 12550758539) (lf 12550758539)) (node (lf 5167996939) (lf 1144027563506122804) (lf 5167996939) (lf 5167996939)) (node (lf 1892455) (lf 9002839851673342902292) (lf 1892455) (lf 1892455))) (node (node (lf 1187857) (lf 107212584484888) (lf 1187857) (lf 1187857)) (node (lf 106114751766673) (lf 954849988058529820) (lf 106114751766673) (lf 106114751766673)) (node (lf 44535523123217) (lf 122606553661476) (lf 44535523123217) (lf 44535523123217)) (node (lf 7315726417) (lf 1062963872007028816) (lf 7315726417) (lf 7315726417))) (node (node (lf 83572884127876) (lf 17047249022) (lf 83572884127876) (lf 83572884127876)) (node (lf 106115288719513) (lf 113260301500446) (lf 106115288719513) (lf 106115288719513)) (node (lf 1728663) (lf 7674584199774221926408) (lf 1728663) (lf 1728663)) (node (lf 1153058959936815324) (lf 1153035865225297962) (lf 1153058959936815324) (lf 1153058959936815324)))) (node (node (node (lf 1335443) (lf 3195179) (lf 1335443) (lf 1335443)) (node (lf 123708011454617) (lf 900799095143366672) (lf 123708011454617) (lf 123708011454617)) (node (lf 7822338331541218279556) (lf 116562057658446) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 1153055654421626892) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 11476770955) (lf 3162467) (lf 11476770955) (lf 11476770955)) (node (lf 3288702989) (lf 102264782405656) (lf 3288702989) (lf 3288702989)) (node (lf 100344827885064449117683724) (lf 8265096208204882935862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 128108541542600) (lf 1062939682751217700) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015053) (lf 1335324) (lf 97316511015053) (lf 97316511015053)) (node (lf 8929061901273685835922) (lf 100059182432284) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 123709085573321) (lf 950356289404665892) (lf 123709085573321) (lf 123709085573321)) (node (lf 9224480056519836713138) (lf 7674611236765148987428) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 107214597963828) (lf 10671546515) (lf 10671546515)) (node (lf 137451504287914) (lf 7379517371482252951582) (lf 137451504287914) (lf 137451504287914)) (node (lf 729161) (lf 9002947931467330224136) (lf 729161) (lf 729161)) (node (lf 1153061708850118878) (lf 1153035865627951152) (lf 1153061708850118878) (lf 1153061708850118878)))) (node (node (node (lf 11074084997) (lf 3277113) (lf 11074084997) (lf 11074084997)) (node (lf 1351717) (lf 105562780467216) (lf 1351717) (lf 1351717)) (node (lf 8486430125394151096454) (lf 7822320301741961707564) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 738678309751390228) (lf 1925351) (lf 1925351))) (node (node (lf 81000834017453136196747268) (lf 3252619) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739076749) (lf 1008889885857579032) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886822541) (lf 7600977398250670227520) (lf 130305886822541) (lf 130305886822541)) (node (lf 16040943787) (lf 140748898172970) (lf 16040943787) (lf 16040943787))) (node (node (lf 6493974569610265067656) (lf 116559171977244) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 7852171301) (lf 864793387331960860) (lf 7852171301) (lf 7852171301)) (node (lf 1728707) (lf 1044951123436044330) (lf 1728707) (lf 1728707)) (node (lf 17114783927) (lf 828752495550857252) (lf 17114783927) (lf 17114783927))) (node (node (lf 101715631349911) (lf 139646432993332) (lf 101715631349911) (lf 101715631349911)) (node (lf 1423172670513905708) (lf 11543150636) (lf 1423172670513905708) (lf 1423172670513905708)) (node (lf 1007643) (lf 1044923083876270092) (lf 1007643) (lf 1007643)) (node (lf 3350935) (lf 1153055656971763762) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10134560903) (lf 3162439) (lf 10134560903) (lf 10134560903)) (node (lf 12282290311) (lf 6863008529720864587792) (lf 12282290311) (lf 12282290311)) (node (lf 128106595147913) (lf 1144016568389681204) (lf 128106595147913) (lf 128106595147913)) (node (lf 7315693637) (lf 1153011674492731412) (lf 7315693637) (lf 7315693637))) (node (node (lf 43431850270731) (lf 3473791) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040386703) (lf 7527136356769936703512) (lf 16040386703) (lf 16040386703)) (node (lf 131405666967751) (lf 936823494854443016) (lf 131405666967751) (lf 131405666967751)) (node (lf 8523735119) (lf 101165807681592) (lf 8523735119) (lf 8523735119))) (node (node (lf 1220629) (lf 13087637548) (lf 1220629) (lf 1220629)) (node (lf 1107986675685277862) (lf 1144024264971190300) (lf 1107986675685277862) (lf 1107986675685277862)) (node (lf 9003002017000365523092) (lf 140753059438696) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2089211) (lf 8707655927592038826022) (lf 2089211) (lf 2089211))) (node (node (lf 2080612379) (lf 1144021520219095098) (lf 2080612379) (lf 2080612379)) (node (lf 35738356228145) (lf 14227767348) (lf 35738356228145) (lf 35738356228145)) (node (lf 1810525) (lf 6494019602851450667020) (lf 1810525) (lf 1810525)) (node (lf 3391763) (lf 8707908152260916215888) (lf 3391763) (lf 3391763))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195173) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 999887088878043286) (lf 6862873421732043227152) (lf 999887088878043286) (lf 999887088878043286)) (node (lf 97926681079912863791333380) (lf 113262583201856) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1826975) (lf 1153022669072302092) (lf 1826975) (lf 1826975))) (node (node (lf 684626317392527492) (lf 3424599) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26941055131685) (lf 900803493189877784) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980235) (lf 7084387493895012302902) (lf 13758980235) (lf 13758980235)) (node (lf 16040927463) (lf 1153035863748902932) (lf 16040927463) (lf 16040927463))) (node (node (lf 26939175854089) (lf 89620398637080) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 12482723868) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 53331750395977) (lf 116011631378500) (lf 53331750395977) (lf 53331750395977)) (node (lf 1657385143260479568) (lf 1071984265401319528) (lf 1657385143260479568) (lf 1657385143260479568))) (node (node (lf 116558434312324) (lf 107213926858796) (lf 116558434312324) (lf 116558434312324)) (node (lf 12416630936) (lf 774706000816341022) (lf 12416630936) (lf 12416630936)) (node (lf 2023623) (lf 6494019600652427411464) (lf 2023623) (lf 2023623)) (node (lf 137455329968348) (lf 7674674293757002055728) (lf 137455329968348) (lf 137455329968348)))) (node (node (node (lf 872488965) (lf 3211569) (lf 872488965) (lf 872488965)) (node (lf 1008911880453079192) (lf 1143993478645252112) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1630279) (lf 139652204838996) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 87970460188686) (lf 843877) (lf 843877))) (node (node (lf 13624270987) (lf 3178861) (lf 13624270987) (lf 13624270987)) (node (lf 7315234853) (lf 123155503644696) (lf 7315234853) (lf 7315234853)) (node (lf 130306155323595) (lf 7527136375461634375738) (lf 130306155323595) (lf 130306155323595)) (node (lf 15638249672) (lf 936839992696242214) (lf 15638249672) (lf 15638249672))) (node (node (lf 97317584773263) (lf 3489947676) (lf 97317584773263) (lf 97317584773263)) (node (lf 64325255864371) (lf 112155286732828) (lf 64325255864371) (lf 64325255864371)) (node (lf 114912724066449) (lf 1062972118612672548) (lf 114912724066449) (lf 114912724066449)) (node (lf 7852433461) (lf 6789194542823244169252) (lf 7852433461) (lf 7852433461))) (node (node (lf 12282159239) (lf 107214866432052) (lf 12282159239) (lf 12282159239)) (node (lf 1126002723126591642) (lf 7379535385880762466334) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 14564368585) (lf 720657313635139596) (lf 14564368585) (lf 14564368585)) (node (lf 141304358772929) (lf 8781713125362212110384) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 13221601413) (lf 3350935) (lf 13221601413) (lf 13221601413)) (node (lf 10773348927598900822020) (lf 116557896908816) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 57729796874309) (lf 900819985864507444) (lf 57729796874309) (lf 57729796874309)) (node (lf 1990891) (lf 936836693356052500) (lf 1990891) (lf 1990891))) (node (node (lf 95117487743109) (lf 3449251) (lf 95117487743109) (lf 95117487743109)) (node (lf 1062946280693907596) (lf 7600878297068635340824) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8707800064226900869260) (lf 7822347334334842257472) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1941613) (lf 936845490254381104) (lf 1941613) (lf 1941613))) (node (node (lf 7674638256168252833928) (lf 13087522846) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 34638441930791) (lf 954865381221548060) (lf 34638441930791) (lf 34638441930791)) (node (lf 51132995510293) (lf 140751649718314) (lf 51132995510293) (lf 51132995510293)) (node (lf 7986913337) (lf 9002839860469435924516) (lf 7986913337) (lf 7986913337))) (node (node (lf 101715094446217) (lf 878307492667850806) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 109962706092076) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 140748226920460) (lf 1810635) (lf 1810635)) (node (lf 3178761) (lf 8707800052675719594040) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208351879) (lf 3457353) (lf 11208351879) (lf 11208351879)) (node (lf 1035927981061849222) (lf 7527109330774125920272) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 954868679756480564) (lf 128106595131529) (lf 128106595131529)) (node (lf 6778560549) (lf 6567806583544469602324) (lf 6778560549) (lf 6778560549))) (node (node (lf 9731956875) (lf 107212047613968) (lf 9731956875) (lf 9731956875)) (node (lf 130853696258190) (lf 7822320290746845429784) (lf 130853696258190) (lf 130853696258190)) (node (lf 8781650092566125297862) (lf 140752454746120) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 16040943823) (lf 1071957877122252856) (lf 16040943823) (lf 16040943823))) (node (node (lf 15944596496389) (lf 12483584058) (lf 15944596496389) (lf 15944596496389)) (node (lf 1515577) (lf 954876376337989660) (lf 1515577) (lf 1515577)) (node (lf 680007) (lf 1152998479547695112) (lf 680007) (lf 680007)) (node (lf 17114816755) (lf 6789194546121779052586) (lf 17114816755) (lf 17114816755))) (node (node (lf 10671579275) (lf 1008913531800387648) (lf 10671579275) (lf 10671579275)) (node (lf 141300197695665) (lf 105565330604086) (lf 141300197695665) (lf 141300197695665)) (node (lf 6241820749) (lf 8560054939110678544396) (lf 6241820749) (lf 6241820749)) (node (lf 3408153) (lf 8781713142954398154832) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1335429) (lf 3326245) (lf 1335429) (lf 1335429)) (node (lf 88521357598865) (lf 7600743184681767469072) (lf 88521357598865) (lf 88521357598865)) (node (lf 125907840344261) (lf 112163608428616) (lf 125907840344261) (lf 125907840344261)) (node (lf 1585320401457348696) (lf 8707800028486463782924) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 900803498022609030) (lf 3318163) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 24741897609229) (lf 1008889885857382424) (lf 24741897609229) (lf 24741897609229)) (node (lf 1679437) (lf 8264979114614571089974) (lf 1679437) (lf 1679437)) (node (lf 16040911047) (lf 747687708834709540) (lf 16040911047) (lf 16040911047))) (node (node (lf 44531361882121) (lf 878304192119652376) (lf 44531361882121) (lf 44531361882121)) (node (lf 102816619585683) (lf 13825064988) (lf 102816619585683) (lf 102816619585683)) (node (lf 53331750395921) (lf 130852622024787) (lf 53331750395921) (lf 53331750395921)) (node (lf 1990771) (lf 140753327358060) (lf 1990771) (lf 1990771))) (node (node (lf 3691192343) (lf 900827139401121836) (lf 3691192343) (lf 3691192343)) (node (lf 4228341811) (lf 864777994169122846) (lf 4228341811) (lf 4228341811)) (node (lf 1777753) (lf 7674647250169005228040) (lf 1777753) (lf 1777753)) (node (lf 14093884496544902398014) (lf 936845484885524528) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 1409392645) (lf 3277107) (lf 1409392645) (lf 1409392645)) (node (lf 303139) (lf 6862900443329807499280) (lf 303139) (lf 303139)) (node (lf 6912860231) (lf 864785690750517292) (lf 6912860231) (lf 6912860231)) (node (lf 843811) (lf 1071944681774759950) (lf 843811) (lf 843811))) (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 97318390292621) (lf 7600833261072361553944) (lf 97318390292621) (lf 97318390292621)) (node (lf 130305886871693) (lf 9371810782835944980538) (lf 130305886871693) (lf 130305886871693)) (node (lf 7315742763) (lf 792727003643379754) (lf 7315742763) (lf 7315742763))) (node (node (lf 114908697043081) (lf 100066497314844) (lf 114908697043081) (lf 114908697043081)) (node (lf 29140480991253) (lf 139646432870428) (lf 29140480991253) (lf 29140480991253)) (node (lf 8265082710607389065360) (lf 140752454991910) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 134706416615636) (lf 8560081973902582349860) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 10330428896601853558792) (lf 109964249595956) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 3959857197) (lf 9371783745845017919518) (lf 3959857197) (lf 3959857197)) (node (lf 14564270233) (lf 8707529812508821061644) (lf 14564270233) (lf 14564270233)) (node (lf 3187075) (lf 1153055656837546032) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7231862348606289805445) (lf 3506497) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284114751620) (lf 819734300642934800) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 99135754527527676485877828) (lf 1008906378532012084) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1990819) (lf 6272631656766815633428) (lf 1990819) (lf 1990819))) (node (node (lf 774698310208405636) (lf 3187075) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879669903) (lf 7084387477402337886232) (lf 11879669903) (lf 11879669903)) (node (lf 1695823) (lf 7600977402648716738632) (lf 1695823) (lf 1695823)) (node (lf 15906726061) (lf 1098975076840013872) (lf 15906726061) (lf 15906726061))) (node (node (lf 3422724115) (lf 878307491057238046) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 927847081589604380) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 102762974726248130400632852) (lf 1062972119417978928) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1693418338862694456) (lf 8560226089090658467876) (lf 1693418338862694456) (lf 1693418338862694456))) (node (node (lf 119309428007049) (lf 1008913531129298998) (lf 119309428007049) (lf 119309428007049)) (node (lf 34638576148511) (lf 123156845821996) (lf 34638576148511) (lf 34638576148511)) (node (lf 1826971) (lf 6789140486433576091660) (lf 1826971) (lf 1826971)) (node (lf 3178765) (lf 1153055657374416952) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3539277) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 10994736873683535806474) (lf 9371810759746200797200) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 7969930299079227113608) (lf 927851479636181044) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241445) (lf 8707655917696434176020) (lf 15638241445) (lf 15638241445))) (node (node (lf 113810124972175) (lf 819744752043212816) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 7822347312344609701912) (lf 35737416605713) (lf 35737416605713)) (node (lf 8781650092016033906830) (lf 950356287794053132) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 17114718415) (lf 127554087092286) (lf 17114718415) (lf 17114718415))) (node (node (lf 46731190509573) (lf 13423108168) (lf 46731190509573) (lf 46731190509573)) (node (lf 35737953558553) (lf 1144030862041055260) (lf 35737953558553) (lf 35737953558553)) (node (lf 103367511432038938879508502) (lf 738678308946083848) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16846250171) (lf 1153018273038991402) (lf 16846250171) (lf 16846250171))) (node (node (lf 837756402512576650) (lf 1008916280780783688) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 140750441873584) (lf 116560447045686) (lf 140750441873584) (lf 140750441873584)) (node (lf 15101305037) (lf 792710504392294412) (lf 15101305037) (lf 15101305037)) (node (lf 3522841) (lf 1153055660595642472) (lf 3522841) (lf 3522841)))))) (node (node (node (node (node (lf 90117) (lf 3359007) (lf 90117) (lf 90117)) (node (lf 10551960965571011592206) (lf 1144030866671910996) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 565315) (lf 112162668904506) (lf 565315) (lf 565315)) (node (lf 794719) (lf 9002803818478277361676) (lf 794719) (lf 794719))) (node (node (lf 9740205143286557491204) (lf 3539279) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 15772000427) (lf 8265060158517142978576) (lf 15772000427) (lf 15772000427)) (node (lf 1663051) (lf 1144026463994478644) (lf 1663051) (lf 1663051)) (node (lf 16443547813) (lf 1153019371074240532) (lf 16443547813) (lf 16443547813))) (node (node (lf 13892706439) (lf 918841536031588368) (lf 13892706439) (lf 13892706439)) (node (lf 12953460909) (lf 86864908501020) (lf 12953460909) (lf 12953460909)) (node (lf 44535523155985) (lf 116009215361044) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449944145) (lf 1062957274937262148) (lf 7449944145) (lf 7449944145))) (node (node (lf 83418980840616371656237060) (lf 14228676692) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 3825639449) (lf 105563719991326) (lf 3825639449) (lf 3825639449)) (node (lf 1777815) (lf 140748226887688) (lf 1777815) (lf 1777815)) (node (lf 17248985309) (lf 9002839863767970807850) (lf 17248985309) (lf 17248985309)))) (node (node (node (lf 1204363) (lf 3309863) (lf 1204363) (lf 1204363)) (node (lf 123708011454623) (lf 79168327090192) (lf 123708011454623) (lf 123708011454623)) (node (lf 117111747289221) (lf 116561923440716) (lf 117111747289221) (lf 117111747289221)) (node (lf 141302345441441) (lf 9003074034455920082956) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 2885804043) (lf 3490145) (lf 2885804043) (lf 2885804043)) (node (lf 3288703013) (lf 94568200896536) (lf 3288703013) (lf 3288703013)) (node (lf 59928551661581) (lf 9371810780636921724982) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 882795697656070180) (lf 1908841) (lf 1908841))) (node (node (lf 10035389090457605734408) (lf 1008913529116033048) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 1089973376620322978) (lf 900814488306286620) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 114912858317001) (lf 17181696160) (lf 114912858317001) (lf 114912858317001)) (node (lf 16443662515) (lf 6494019616045590200356) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671562903) (lf 100059182432291) (lf 10671562903) (lf 10671562903)) (node (lf 102816351084699) (lf 1008893184392462366) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510288969) (lf 8560226073697495678984) (lf 6510288969) (lf 6510288969)) (node (lf 9445881521099734106334) (lf 8560226095687728234544) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 4630814725) (lf 3522871) (lf 4630814725) (lf 4630814725)) (node (lf 1368227) (lf 9664102416) (lf 1368227) (lf 1368227)) (node (lf 15503843527) (lf 1008900880973856812) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 9002803819577788989454) (lf 1990885) (lf 1990885))) (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 97318390243469) (lf 918817891967991832) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306155323533) (lf 9371954898024021098554) (lf 130306155323533) (lf 130306155323533)) (node (lf 15906726059) (lf 936842191719497770) (lf 15906726059) (lf 15906726059))) (node (node (lf 114909770817673) (lf 109964249595932) (lf 114909770817673) (lf 114909770817673)) (node (lf 7852204085) (lf 927841584031383580) (lf 7852204085) (lf 7852204085)) (node (lf 696403) (lf 116009885745194) (lf 696403) (lf 696403)) (node (lf 17114783987) (lf 8707664933691781955620) (lf 17114783987) (lf 17114783987))) (node (node (lf 10330573028832560971784) (lf 123158389325876) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 4362444829) (lf 9371846796239801221150) (lf 4362444829) (lf 4362444829)) (node (lf 1007699) (lf 828750301762093068) (lf 1007699) (lf 1007699)) (node (lf 3260675) (lf 8560226096787239862322) (lf 3260675) (lf 3260675)))) (node (node (node (lf 2617368583) (lf 3227973) (lf 2617368583) (lf 2617368583)) (node (lf 1324114368157466630) (lf 927820693310439440) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 128106595147973) (lf 927843783054671924) (lf 128106595147973) (lf 128106595147973)) (node (lf 7047258181) (lf 8560027921910960783380) (lf 7047258181) (lf 7047258181))) (node (node (lf 918828891648401540) (lf 3383707) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11476983951) (lf 8264979098121896673304) (lf 11476983951) (lf 11476983951)) (node (lf 100949364644900102929465358) (lf 8265069198701746569292) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 15906480301) (lf 1071954578587369522) (lf 15906480301) (lf 15906480301))) (node (node (lf 12013723795) (lf 1144003926154002462) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 927851479636181020) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 140752455237700) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523833451) (lf 1153049058962374692) (lf 8523833451) (lf 8523833451))) (node (node (lf 7969822190145161576584) (lf 918841538850160698) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1581121) (lf 13422362676) (lf 1581121) (lf 1581121)) (node (lf 1663131) (lf 9002749775282748817420) (lf 1663131) (lf 1663131)) (node (lf 3457297) (lf 8560226106682844512324) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 155655) (lf 3490079) (lf 155655) (lf 155655)) (node (lf 86441664369572064459407374) (lf 83572547584016) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1663171) (lf 139650460008506) (lf 1663171) (lf 1663171)) (node (lf 1843423) (lf 7674674273965792755724) (lf 1843423) (lf 1843423))) (node (node (lf 84122371432581) (lf 3473749) (lf 84122371432581) (lf 84122371432581)) (node (lf 15772115115) (lf 83566373601304) (lf 15772115115) (lf 15772115115)) (node (lf 5302214667) (lf 1008922871206674484) (lf 5302214667) (lf 5302214667)) (node (lf 7449944167) (lf 1153022669609173012) (lf 7449944167) (lf 7449944167))) (node (node (lf 9346855575561) (lf 878288798956634136) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995944592) (lf 11543085084) (lf 105564995944592) (lf 105564995944592)) (node (lf 6510223439) (lf 116009886548010) (lf 6510223439) (lf 6510223439)) (node (lf 7315726385) (lf 1071971071261786192) (lf 7315726385) (lf 7315726385))) (node (node (lf 954846693886673028) (lf 94561490010147) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 105565532897432) (lf 116558836432926) (lf 105565532897432) (lf 105565532897432)) (node (lf 1827015) (lf 8707601867903835865096) (lf 1827015) (lf 1827015)) (node (lf 140754267570412) (lf 8707908131370195288106) (lf 140754267570412) (lf 140754267570412)))) (node (node (node (lf 1597587) (lf 3244331) (lf 1597587) (lf 1597587)) (node (lf 123708011454609) (lf 918813493921284112) (lf 123708011454609) (lf 123708011454609)) (node (lf 8412634141899923931268) (lf 123159127523406) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9445746397716005191840) (lf 6493920524759159963662) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 13624254603) (lf 3228003) (lf 13624254603) (lf 13624254603)) (node (lf 7315267629) (lf 105563317338136) (lf 7315267629) (lf 7315267629)) (node (lf 100344827939109294114947084) (lf 9371900852629469298742) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15638249700) (lf 1071946882005975076) (lf 15638249700) (lf 15638249700))) (node (node (lf 114908697059469) (lf 1597468) (lf 114908697059469) (lf 114908697059469)) (node (lf 3825639475) (lf 102258474123292) (lf 3825639475) (lf 3825639475)) (node (lf 114912858284177) (lf 1004399484933111844) (lf 114912858284177) (lf 114912858284177)) (node (lf 2007157) (lf 8560054952304818077732) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 102258474123299) (lf 12282159251) (lf 12282159251)) (node (lf 137451504287898) (lf 7600878300367170224158) (lf 137451504287898) (lf 137451504287898)) (node (lf 5973286937) (lf 1153035862943596552) (lf 5973286937) (lf 5973286937)) (node (lf 1148555360443678942) (lf 8707908134668730171440) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 13221568645) (lf 3178813) (lf 13221568645) (lf 13221568645)) (node (lf 10773132750418740527108) (lf 109960827043856) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 1646665) (lf 9371900847131911159852) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 792721505279934484) (lf 1990887) (lf 1990887))) (node (node (lf 95117487743115) (lf 3375481) (lf 95117487743115) (lf 95117487743115)) (node (lf 792728653582860428) (lf 1143997876691959832) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 130306960629901) (lf 7822338327135587500096) (lf 130306960629901) (lf 130306960629901)) (node (lf 16846250155) (lf 828759099197292592) (lf 16846250155) (lf 16846250155))) (node (node (lf 7674566190327676371080) (lf 116561319460892) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 7852171285) (lf 900822184887795740) (lf 7852171285) (lf 7852171285)) (node (lf 1990867) (lf 1062965521945559082) (lf 1990867) (lf 1990867)) (node (lf 16577781943) (lf 7674674287159932289060) (lf 16577781943) (lf 16577781943))) (node (node (lf 101715094462601) (lf 139651063988276) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423169371576303644) (lf 100067101294636) (lf 1423169371576303644) (lf 1423169371576303644)) (node (lf 104576584825608356753915930) (lf 1062937482385784844) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3482023) (lf 936849882932035640) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11208302727) (lf 3342663) (lf 11208302727) (lf 11208302727)) (node (lf 15503646887) (lf 7084369458605781860368) (lf 15503646887) (lf 15503646887)) (node (lf 128107132035269) (lf 900825483422728244) (lf 128107132035269) (lf 128107132035269)) (node (lf 7315693605) (lf 6789149498030877360148) (lf 7315693605) (lf 7315693605))) (node (node (lf 17043571204103) (lf 3506559) (lf 17043571204103) (lf 17043571204103)) (node (lf 96768433111182) (lf 7600923333064909127704) (lf 96768433111182) (lf 96768433111182)) (node (lf 131405666967695) (lf 950373879711924232) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584176538450182222) (lf 936849888300892216) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 15944596496403) (lf 1335348) (lf 15944596496403) (lf 15944596496403)) (node (lf 1107986675685277846) (lf 927853678659469340) (lf 1107986675685277846) (lf 1107986675685277846)) (node (lf 729159) (lf 140753462091886) (lf 729159) (lf 729159)) (node (lf 2056435) (lf 8560226090190170095654) (lf 2056435) (lf 2056435))) (node (node (lf 3959660571) (lf 900827140743299136) (lf 3959660571) (lf 3959660571)) (node (lf 4362543153) (lf 15033172020) (lf 4362543153) (lf 4362543153)) (node (lf 6510321749) (lf 6567806579146423091212) (lf 6510321749) (lf 6510321749)) (node (lf 3227925) (lf 8781695128555888640080) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1106053) (lf 3227941) (lf 1106053) (lf 1106053)) (node (lf 999887088878043278) (lf 7084234350616960499728) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 97926681115941660810297348) (lf 116561118134336) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1843297) (lf 1062926485121646604) (lf 1843297) (lf 1843297))) (node (node (lf 7379382255801213173892) (lf 3359067) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 3288703019) (lf 918817891967795224) (lf 3288703019) (lf 3288703019)) (node (lf 15772278987) (lf 7379535399074901999670) (lf 15772278987) (lf 15772278987)) (node (lf 16577798375) (lf 1153049057888632852) (lf 16577798375) (lf 16577798375))) (node (node (lf 44531361898505) (lf 107212584681496) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031319406406334308386) (lf 12885426204) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 5436448841) (lf 127557510103144) (lf 5436448841) (lf 5436448841)) (node (lf 1657385143260282928) (lf 1099005863165591656) (lf 1657385143260282928) (lf 1657385143260282928))) (node (node (lf 1237015) (lf 819749701120606252) (lf 1237015) (lf 1237015)) (node (lf 105565532897432) (lf 7822194193255813709854) (lf 105565532897432) (lf 105565532897432)) (node (lf 1630359) (lf 7674611221371986198536) (lf 1630359) (lf 1630359)) (node (lf 140753864851676) (lf 8560118009296671146032) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1409359877) (lf 3162419) (lf 1409359877) (lf 1409359877)) (node (lf 1008911880453079184) (lf 86871082516496) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 5302198343) (lf 139653010145376) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 936836692953399310) (lf 876645) (lf 876645))) (node (node (lf 11476885643) (lf 3244397) (lf 11476885643) (lf 11476885643)) (node (lf 59926403915789) (lf 139648178307096) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082829) (lf 7600923351756606799930) (lf 114912724082829) (lf 114912724082829)) (node (lf 15638233288) (lf 1044926383753330726) (lf 15638233288) (lf 15638233288))) (node (node (lf 114909770817679) (lf 10939170844) (lf 114909770817679) (lf 114909770817679)) (node (lf 3557187621) (lf 113254932578332) (lf 3557187621) (lf 3557187621)) (node (lf 123709085556881) (lf 140751649669156) (lf 123709085556881) (lf 123709085556881)) (node (lf 13724904574675183108148) (lf 792723698531827748) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1253401) (lf 107215269134388) (lf 1253401) (lf 1253401)) (node (lf 4362559541) (lf 7527109338470707314718) (lf 4362559541) (lf 4362559541)) (node (lf 14564368537) (lf 6051198665889813790732) (lf 14564368537) (lf 14564368537)) (node (lf 17248821441) (lf 9003074054247129382960) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 11074183301) (lf 3375425) (lf 11074183301) (lf 11074183301)) (node (lf 88255274414894044026257412) (lf 123154966773776) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 44535120437257) (lf 918834384642424884) (lf 44535120437257) (lf 44535120437257)) (node (lf 1925315) (lf 1071944682177413140) (lf 1925315) (lf 1925315))) (node (node (lf 112709673787525) (lf 3473785) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062944631225090188) (lf 7822239225953552613400) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854109071898132620) (lf 9371873836529263165504) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315497005) (lf 1044931881311469616) (lf 7315497005) (lf 7315497005))) (node (node (lf 1204243) (lf 89620801290270) (lf 1204243) (lf 1204243)) (node (lf 34638307680295) (lf 1144016568389681180) (lf 34638307680295) (lf 34638307680295)) (node (lf 64327135043605) (lf 140752455024682) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852597305) (lf 1153022670682914852) (lf 7852597305) (lf 7852597305))) (node (node (lf 119309428007061) (lf 900827140072210486) (lf 119309428007061) (lf 119309428007061)) (node (lf 35738356211743) (lf 112161729380396) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056413) (lf 6272631652368769122316) (lf 2056413) (lf 2056413)) (node (lf 3211529) (lf 8707908139066776682552) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13355835527) (lf 3375437) (lf 13355835527) (lf 13355835527)) (node (lf 1400875) (lf 8264979093723850162192) (lf 1400875) (lf 1400875)) (node (lf 128107668971721) (lf 1008911876090232884) (lf 128107668971721) (lf 128107668971721)) (node (lf 15906709733) (lf 6789167512429386874900) (lf 15906709733) (lf 15906709733))) (node (node (lf 9731956871) (lf 13087408144) (lf 9731956871) (lf 9731956871)) (node (lf 130853696225422) (lf 8265042148516679974936) (lf 130853696225422) (lf 130853696225422)) (node (lf 8191291231262545068174) (lf 950349690724188172) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 1098979474886524984) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 29139004497941) (lf 13087752250) (lf 29139004497941) (lf 29139004497941)) (node (lf 35737953558581) (lf 1008919572671741980) (lf 35737953558581) (lf 35737953558581)) (node (lf 974919) (lf 7674485120582419595272) (lf 974919) (lf 974919)) (node (lf 17114816747) (lf 7674638261661448142890) (lf 17114816747) (lf 17114816747))) (node (node (lf 12550660251) (lf 1144021520621748288) (lf 12550660251) (lf 12550660251)) (node (lf 141300197695649) (lf 109963377180726) (lf 141300197695649) (lf 141300197695649)) (node (lf 6241820701) (lf 8707628891700623392780) (lf 6241820701) (lf 6241820701)) (node (lf 3424537) (lf 1153052360450097232) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1597573) (lf 3162407) (lf 1597573) (lf 1597573)) (node (lf 106113677910169) (lf 8264825971336519286800) (lf 106113677910169) (lf 106113677910169)) (node (lf 112713432342661) (lf 113263120072776) (lf 112713432342661) (lf 112713432342661)) (node (lf 1585320401457348688) (lf 9002947933666353479692) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 900803498022609028) (lf 3375457) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 59926403964965) (lf 1143997876691763224) (lf 59926403964965) (lf 59926403964965)) (node (lf 42336231399437) (lf 9371783759039157452854) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911015) (lf 765702107344224292) (lf 16040911015) (lf 16040911015))) (node (node (lf 44533509398541) (lf 878307490654584856) (lf 44533509398541) (lf 44533509398541)) (node (lf 133603213631667) (lf 14227767324) (lf 133603213631667) (lf 133603213631667)) (node (lf 5436448785) (lf 130856044986478) (lf 5436448785) (lf 5436448785)) (node (lf 8255348851) (lf 1099009161700474990) (lf 8255348851) (lf 8255348851))) (node (node (lf 2080563219) (lf 918841537910636588) (lf 2080563219) (lf 2080563219)) (node (lf 4228341803) (lf 900806791724957726) (lf 4228341803) (lf 4228341803)) (node (lf 6510288981) (lf 7674674271766769500168) (lf 6510288981) (lf 6510288981)) (node (lf 14093884496544365527102) (lf 1062946276330946608) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 2483134469) (lf 3326259) (lf 2483134469) (lf 2483134469)) (node (lf 319523) (lf 7084261372214724771856) (lf 319523) (lf 319523)) (node (lf 98531217785703672605851654) (lf 900814488306352172) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 942187) (lf 140748226936846) (lf 942187) (lf 942187))) (node (node (lf 15944059559941) (lf 3375473) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577771) (lf 9371720692151699734552) (lf 130304007577771) (lf 130304007577771)) (node (lf 130306155323589) (lf 7822320309438543102010) (lf 130306155323589) (lf 130306155323589)) (node (lf 8255299691) (lf 801734202898137130) (lf 8255299691) (lf 8255299691))) (node (node (lf 97317584773261) (lf 107214597963804) (lf 97317584773261) (lf 97317584773261)) (node (lf 64324987412517) (lf 837769590141796380) (lf 64324987412517) (lf 64324987412517)) (node (lf 941365585509941392) (lf 950356289807319082) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 2023543) (lf 8707655926492527198244) (lf 2023543) (lf 2023543))) (node (node (lf 10330573011789929414664) (lf 112163272884276) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 3959857181) (lf 7600923336363444011038) (lf 3959857181) (lf 3959857181)) (node (lf 761931) (lf 9002677717688710758412) (lf 761931) (lf 761931)) (node (lf 3195139) (lf 8707691962986127622194) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1105927) (lf 3522881) (lf 1105927) (lf 1105927)) (node (lf 125355399856260) (lf 837748699420852240) (lf 125355399856260) (lf 125355399856260)) (node (lf 99135164195684672269221896) (lf 1144014369366392884) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1597603) (lf 6493992585651732906004) (lf 1597603) (lf 1597603))) (node (node (lf 918813498284261508) (lf 3219847) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040468651) (lf 7379535382582227583000) (lf 16040468651) (lf 16040468651)) (node (lf 61028331806735) (lf 7822338331533634011208) (lf 61028331806735) (lf 61028331806735)) (node (lf 130307900154029) (lf 140749300826160) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 82814444134824463330082835) (lf 900827138461597726) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 93696104730988573316399126) (lf 954868679756480540) (lf 93696104730988573316399126) (lf 93696104730988573316399126)) (node (lf 134704738771093) (lf 140751649767472) (lf 134704738771093) (lf 134704738771093)) (node (lf 1693418338057388088) (lf 8707800041680603316260) (lf 1693418338057388088) (lf 1693418338057388088))) (node (node (lf 6789122479188201341064) (lf 1144014371850010678) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823216705591) (lf 139649520484396) (lf 69823216705591) (lf 69823216705591)) (node (lf 1728715) (lf 738667308863750156) (lf 1728715) (lf 1728715)) (node (lf 3244301) (lf 1044949469739221054) (lf 3244301) (lf 3244301)))) (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 90068884532266470469812234) (lf 7527172381168909221904) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8560226109437932765320) (lf 954873077803057204) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16443613413) (lf 1153018271562596372) (lf 16443613413) (lf 16443613413))) (node (node (lf 13892722831) (lf 878301992559493136) (lf 13892722831) (lf 13892722831)) (node (lf 4362477613) (lf 8265096191712208519192) (lf 4362477613) (lf 4362477613)) (node (lf 1712209) (lf 1004399483322499084) (lf 1712209) (lf 1712209)) (node (lf 1144045712696983758) (lf 130852622024766) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 46732801187861) (lf 13691543628) (lf 46732801187861) (lf 46732801187861)) (node (lf 4362543159) (lf 94568603549726) (lf 4362543159) (lf 4362543159)) (node (lf 1777875) (lf 828750301493657608) (lf 1777875) (lf 1777875)) (node (lf 17249034485) (lf 6789203553321033809962) (lf 17249034485) (lf 17249034485))) (node (node (lf 1946329101) (lf 1144024269602144328) (lf 1946329101) (lf 1946329101)) (node (lf 140750441873568) (lf 123157516910646) (lf 140750441873568) (lf 140750441873568)) (node (lf 1843421) (lf 7231916387398939181068) (lf 1843421) (lf 1843421)) (lf 3375389))))) (node (node (node (node (node (lf 155653) (lf 3408159) (lf 155653) (lf 155653)) (node (lf 10551960982613777399830) (lf 1144037463741677664) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 581699) (lf 113262180548666) (lf 581699) (lf 581699)) (node (lf 778319) (lf 1153018271025725452) (lf 778319) (lf 778319))) (node (node (lf 84122371432583) (lf 3375445) (lf 84122371432583) (lf 84122371432583)) (node (lf 102815948431499) (lf 8265069165716397735952) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302231115) (lf 954876376337989684) (lf 5302231115) (lf 5302231115)) (node (lf 15369543845) (lf 8560117993903508357140) (lf 15369543845) (lf 15369543845))) (node (node (lf 13892837519) (lf 1008913528579162128) (lf 13892837519) (lf 13892837519)) (node (lf 11879686289) (lf 900806791724777500) (lf 11879686289) (lf 11879686289)) (node (lf 53331750412361) (lf 950352989795991572) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449944113) (lf 140750643003460) (lf 7449944113) (lf 7449944113))) (node (node (lf 117108257235091) (lf 15033720928) (lf 117108257235091) (lf 117108257235091)) (node (lf 4362543129) (lf 109961766567966) (lf 4362543129) (lf 4362543129)) (node (lf 1728711) (lf 6272631650169745866760) (lf 1728711) (lf 1728711)) (node (lf 17248919773) (lf 1153022671085568042) (lf 17248919773) (lf 17248919773)))) (node (node (node (lf 1335435) (lf 3326247) (lf 1335435) (lf 1335435)) (node (lf 106113677861009) (lf 819734300642738192) (lf 106113677861009) (lf 106113677861009)) (node (lf 125908377182341) (lf 123158993305676) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345375905) (lf 1153051256375050252) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 9597722763) (lf 3514795) (lf 9597722763) (lf 9597722763)) (node (lf 26941055082509) (lf 10200973336) (lf 26941055082509) (lf 26941055082509)) (node (lf 100344827939109294114947140) (lf 7822320307239519846454) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 860263) (lf 936838893184614436) (lf 860263) (lf 860263))) (node (node (lf 79724190736521) (lf 1144021517937393688) (lf 79724190736521) (lf 79724190736521)) (node (lf 1089971177395601554) (lf 954857684640038940) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 123709085573325) (lf 950352990869733412) (lf 123709085573325) (lf 123709085573325)) (node (lf 16577880243) (lf 6567806592340562624548) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 100066497314868) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 1144001175226843166) (lf 138001260109995) (lf 138001260109995)) (node (lf 794713) (lf 8707800026287440527368) (lf 794713) (lf 794713)) (node (lf 1153061709118619870) (lf 8707800048277673082928) (lf 1153061709118619870) (lf 1153061709118619870)))) (node (node (node (lf 9463472261) (lf 3178809) (lf 9463472261) (lf 9463472261)) (node (lf 1400995) (lf 100065222246416) (lf 1400995) (lf 1400995)) (node (lf 13893165191) (lf 1144008871808237612) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 8560226076996030562318) (lf 1876163) (lf 1876163))) (node (node (lf 80999653353768227677749252) (lf 3228021) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 130304007577765) (lf 927825091356950552) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 7822320312737077985344) (lf 130306960629957) (lf 130306960629957)) (node (lf 16846282987) (lf 1044928582776586282) (lf 16846282987) (lf 16846282987))) (node (node (lf 114910844559497) (lf 112163272884252) (lf 114910844559497) (lf 114910844559497)) (node (lf 64325255864341) (lf 954863182198259740) (lf 64325255864341) (lf 64325255864341)) (node (lf 679955) (lf 950367284923760682) (lf 679955) (lf 679955)) (node (lf 16577880247) (lf 9002812838871671652388) (lf 16577880247) (lf 16577880247))) (node (node (lf 88520954929301) (lf 139646432870435) (lf 88520954929301) (lf 88520954929301)) (node (lf 3557138461) (lf 7822347315643144585246) (lf 3557138461) (lf 3557138461)) (node (lf 1007691) (lf 882793497290637324) (lf 1007691) (lf 1007691)) (node (lf 3285391) (lf 1153035865762168882) (lf 3285391) (lf 3285391)))) (node (node (node (lf 4765048839) (lf 3293509) (lf 4765048839) (lf 4765048839)) (node (lf 10847144912192639614982) (lf 1008885487811067920) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 110514274869385) (lf 954865381221548084) (lf 110514274869385) (lf 110514274869385)) (node (lf 7047258149) (lf 8707601874500905631764) (lf 7047258149) (lf 7047258149))) (node (node (lf 1171471) (lf 3408255) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 9371783742546483036184) (lf 16040419495) (lf 16040419495)) (node (lf 100949364644900102929432590) (lf 9371954912317672259668) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1067481769849749676) (lf 1098976176351641650) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013756563) (lf 1144021518340046878) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669479) (lf 954873077803057180) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 140752455336016) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523833403) (lf 1153051257985663012) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969822190145161560200) (lf 954870335869190202) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 4362592313) (lf 13690830900) (lf 4362592313) (lf 4362592313)) (node (lf 2056347) (lf 1153011673955860492) (lf 2056347) (lf 2056347)) (node (lf 3522833) (lf 1153049061109858372) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 155659) (lf 3522847) (lf 155659) (lf 155659)) (node (lf 88521357615247) (lf 6346364587667236257808) (lf 88521357615247) (lf 88521357615247)) (node (lf 1613893) (lf 109964048269376) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 8560117989505461846028) (lf 1827023) (lf 1827023))) (node (node (lf 110511187370117) (lf 3539285) (lf 110511187370117) (lf 110511187370117)) (node (lf 8633913990596238000266) (lf 837753097467166744) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 13893214411) (lf 1144030862041055284) (lf 13893214411) (lf 13893214411)) (node (lf 7047274535) (lf 1044916484390240276) (lf 7047274535) (lf 7047274535))) (node (node (lf 26939175854093) (lf 13087473688) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 426012) (lf 1466419) (lf 1466419)) (node (lf 53331750412305) (lf 122607358967856) (lf 53331750412305) (lf 53331750412305)) (node (lf 7315529777) (lf 140751448309840) (lf 7315529777) (lf 7315529777))) (node (node (lf 116558434312338) (lf 94568939159596) (lf 116558434312338) (lf 116558434312338)) (node (lf 12886417590) (lf 123155906297886) (lf 12886417590) (lf 12886417590)) (node (lf 2023647) (lf 1153011673687425032) (lf 2023647) (lf 2023647)) (node (lf 140754267570396) (lf 1153049059365027882) (lf 140754267570396) (lf 140754267570396)))) (node (node (node (lf 7158066364012550996100) (lf 3260715) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 864779649745617040) (lf 927820693310242832) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 8412670170696942895236) (lf 139651802185806) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9445746397716005126304) (lf 7674512145478718750734) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 10403045515) (lf 3309923) (lf 10403045515) (lf 10403045515)) (node (lf 59926672416781) (lf 109961363914776) (lf 59926672416781) (lf 59926672416781)) (node (lf 100344827939109294114897932) (lf 9371954895824997842998) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 128108541542600) (lf 1098968479770247204) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 88520417992841) (lf 94568939094044) (lf 88520417992841) (lf 88520417992841)) (node (lf 31339638579237) (lf 105557411659804) (lf 31339638579237) (lf 31339638579237)) (node (lf 123709085573265) (lf 1004417077119418404) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852679253) (lf 8707628904894762926116) (lf 7852679253) (lf 7852679253))) (node (node (lf 10671546503) (lf 102265520603188) (lf 10671546503) (lf 10671546503)) (node (lf 137451504222362) (lf 7822239229252087496734) (lf 137451504222362) (lf 137451504222362)) (node (lf 729113) (lf 1153049057083326472) (lf 729113) (lf 729113)) (node (lf 17249067233) (lf 8781695110963702595632) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 10000375941) (lf 3244349) (lf 10000375941) (lf 10000375941)) (node (lf 10773348927599370608674) (lf 112159850332176) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 57729259987013) (lf 837769590141796404) (lf 57729259987013) (lf 57729259987013)) (node (lf 1892547) (lf 801728704534691860) (lf 1892547) (lf 1892547))) (node (node (lf 112709673787531) (lf 3408249) (lf 112709673787531) (lf 112709673787531)) (node (lf 1062946280693907620) (lf 6863008534118911098904) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 8707854109071898132676) (lf 8265060184905422045248) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 15772246187) (lf 96767761170480) (lf 15772246187) (lf 15772246187))) (node (node (lf 7674638247921714299016) (lf 123158389325852) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 64324987297813) (lf 918836583665713180) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728659) (lf 1071972721200316458) (lf 1728659) (lf 1728659)) (node (lf 1144050111280365750) (lf 8560118002699601379364) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 88520954912905) (lf 837769597188259894) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423172670111186972) (lf 102266124582956) (lf 1423172670111186972) (lf 1423172670111186972)) (node (lf 1827037) (lf 1071944681640542220) (lf 1827037) (lf 1827037)) (node (lf 3514795) (lf 1153029269094957112) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13355786375) (lf 3408201) (lf 13355786375) (lf 13355786375)) (node (lf 15503515783) (lf 9371765723749927010320) (lf 15503515783) (lf 15503515783)) (node (lf 114912455598217) (lf 918839882200645684) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852564549) (lf 7674593213570546450452) (lf 7852564549) (lf 7852564549))) (node (node (lf 43432789811215) (lf 3539327) (lf 43432789811215) (lf 43432789811215)) (node (lf 130853696258214) (lf 7822284261949826400280) (lf 130853696258214) (lf 130853696258214)) (node (lf 131405532717199) (lf 936823495659749384) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 1044936279357980728) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46730922074131) (lf 1597492) (lf 46730922074131) (lf 46730922074131)) (node (lf 1107986675685179542) (lf 954875276826345500) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 974937) (lf 7674476113383164837896) (lf 974937) (lf 974937)) (node (lf 2056427) (lf 1153035864956862502) (lf 2056427) (lf 2056427))) (node (node (lf 3959676955) (lf 918841539252813888) (lf 3959676955) (lf 3959676955)) (node (lf 1441187619047669808) (lf 17046683700) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321741) (lf 6789167508031340363788) (lf 6510321741) (lf 6510321741)) (node (lf 3277077) (lf 9003056057440805912656) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138821) (lf 3260709) (lf 1138821) (lf 1138821)) (node (lf 999887088878010510) (lf 7379382255796850196496) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 97926681115943859833552900) (lf 123158187999296) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 12986944728738600517712) (lf 140746884104204) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900799099506311300) (lf 3391835) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 26941055131661) (lf 927825091356753944) (lf 26941055131661) (lf 26941055131661)) (node (lf 13893197963) (lf 7527109351664846848054) (lf 13893197963) (lf 13893197963)) (node (lf 15638257863) (lf 9003074038853966594068) (lf 15638257863) (lf 15638257863))) (node (node (lf 44533509398543) (lf 878301993096364056) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319405306755432466) (lf 13422362652) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 44535388905489) (lf 127558315409512) (lf 44535388905489) (lf 44535388905489)) (node (lf 1657385142991847472) (lf 140753058922600) (lf 1657385142991847472) (lf 1657385142991847472))) (node (node (lf 2080579607) (lf 878301994438541356) (lf 2080579607) (lf 2080579607)) (node (lf 12886417560) (lf 819741997224329246) (lf 12886417560) (lf 12886417560)) (node (lf 2023575) (lf 7674638242969750470664) (lf 2023575) (lf 2023575)) (node (lf 2089087) (lf 8707691961886615994416) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3195187) (lf 2483101701) (lf 2483101701)) (node (lf 8265006124671624741008) (lf 711647909451644944) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 6912811079) (lf 819749693805723692) (lf 6912811079) (lf 6912811079)) (node (lf 876647) (lf 1044923084010487822) (lf 876647) (lf 876647))) (node (node (lf 13624500363) (lf 3309933) (lf 13624500363) (lf 13624500363)) (node (lf 7315234829) (lf 774702702281457688) (lf 7315234829) (lf 7315234829)) (node (lf 130305886871749) (lf 7822284280641524072506) (lf 130305886871749) (lf 130305886871749)) (node (lf 1925227) (lf 1062940782262845478) (lf 1925227) (lf 1925227))) (node (node (lf 88520417976457) (lf 4496719900) (lf 88520417976457) (lf 88520417976457)) (node (lf 3557187605) (lf 116553870114844) (lf 3557187605) (lf 3557187605)) (node (lf 123709085524113) (lf 140752454975524) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662549) (lf 7231916400593078714404) (lf 16443662549) (lf 16443662549))) (node (node (lf 31337759301641) (lf 109955995041827) (lf 31337759301641) (lf 31337759301641)) (node (lf 4362559533) (lf 7822257243650597011486) (lf 4362559533) (lf 4362559533)) (node (lf 15101272265) (lf 6493920523659648335884) (lf 15101272265) (lf 15101272265)) (node (lf 141304291655872) (lf 1153051258790969392) (lf 141304291655872) (lf 141304291655872)))) (node (node (node (lf 13221666949) (lf 3440961) (lf 13221666949) (lf 13221666949)) (node (lf 94569074278532) (lf 139647641436176) (lf 94569074278532) (lf 94569074278532)) (node (lf 57729259970569) (lf 927841584031383604) (lf 57729259970569) (lf 57729259970569)) (node (lf 1925283) (lf 1098966279941685268) (lf 1925283) (lf 1925283))) (node (node (lf 112711552868493) (lf 3506553) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062946280693858444) (lf 8264961083723387158552) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 8707854107422429315212) (lf 8265096213702441074752) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 13429720636300764741676) (lf 1062946279820984368) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 1543675923) (lf 107212987334686) (lf 1543675923) (lf 1543675923)) (node (lf 93696104730989123407855638) (lf 900825483422728220) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 102762974726248130400632900) (lf 1004417077924724784) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1693418338862825560) (lf 1044925280483262500) (lf 1693418338862825560) (lf 1693418338862825560))) (node (node (lf 101715631349897) (lf 918841538581725238) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956087) (lf 113261241024556) (lf 69823350956087) (lf 69823350956087)) (node (lf 1810587) (lf 6493992581253686394892) (lf 1810587) (lf 1810587)) (node (lf 3293449) (lf 1153049060304551992) (lf 3293449) (lf 3293449)))) (node (node (node (lf 11208417415) (lf 3391821) (lf 11208417415) (lf 11208417415)) (node (lf 10994520700901422022666) (lf 9371783738148436525072) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107132035209) (lf 1144019866924613684) (lf 128107132035209) (lf 128107132035209)) (node (lf 16443580645) (lf 7674611227969055965204) (lf 16443580645) (lf 16443580645))) (node (node (lf 113809185431687) (lf 89619861766160) (lf 113809185431687) (lf 113809185431687)) (node (lf 130853293572238) (lf 9371846792941266337816) (lf 130853293572238) (lf 130853293572238)) (node (lf 8781650092566125297806) (lf 1004392886252634124) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 17114718439) (lf 140749837697080) (lf 17114718439) (lf 17114718439))) (node (node (lf 46731190542357) (lf 12886237248) (lf 46731190542357) (lf 46731190542357)) (node (lf 31339772813337) (lf 1144027563506122780) (lf 31339772813337) (lf 31339772813337)) (node (lf 581655) (lf 7674512142180183867400) (lf 581655) (lf 581655)) (node (lf 17114816699) (lf 8560081977201117233194) (lf 17114816699) (lf 17114816699))) (node (node (lf 12550627475) (lf 918844288233209928) (lf 12550627475) (lf 12550627475)) (node (lf 141300197630113) (lf 112162400469046) (lf 141300197630113) (lf 141300197630113)) (node (lf 6241755165) (lf 1153014972490792972) (lf 6241755165) (lf 6241755165)) (node (lf 3473689) (lf 8781713156148537688168) (lf 3473689) (lf 3473689))))) (node (node (node (node (lf 1138823) (lf 3211559) (lf 1138823) (lf 1138823)) (node (lf 123705863954585) (lf 9371630615761105649680) (lf 123705863954585) (lf 123705863954585)) (node (lf 125908377215173) (lf 116561655005256) (lf 125908377215173) (lf 125908377215173)) (node (lf 1585320401457315920) (lf 1153035863212032012) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 1138699) (lf 3408225) (lf 1138699) (lf 1138699)) (node (lf 3020251149) (lf 86871619387416) (lf 3020251149) (lf 3020251149)) (node (lf 59928820162629) (lf 7527136373262611120182) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 792723705108496420) (lf 16577781927) (lf 16577781927))) (node (node (lf 44533509398537) (lf 900827138058944536) (lf 44533509398537) (lf 44533509398537)) (node (lf 133602945163411) (lf 15033171996) (lf 133602945163411) (lf 133602945163411)) (node (lf 6510223433) (lf 130856850292846) (lf 6510223433) (lf 6510223433)) (node (lf 7852679219) (lf 140753461575790) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080563207) (lf 954870334929666092) (lf 2080563207) (lf 2080563207)) (node (lf 3959840811) (lf 918821190502875166) (lf 3959840811) (lf 3959840811)) (node (lf 5973385289) (lf 936823494652968968) (lf 5973385289) (lf 5973385289)) (node (lf 14093884494345342271550) (lf 140749300023344) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 4630618117) (lf 4630618117)) (node (lf 352291) (lf 7379409277394614468624) (lf 352291) (lf 352291)) (node (lf 13893181639) (lf 918828887084269612) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 6493992582353198022670) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 95119232770189) (lf 837753097467363352) (lf 95119232770189) (lf 95119232770189)) (node (lf 114912724033677) (lf 7822347331036307374138) (lf 114912724033677) (lf 114912724033677)) (node (lf 7449960491) (lf 828755800662409258) (lf 7449960491) (lf 7449960491))) (node (node (lf 114909770817677) (lf 102265520603164) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987412501) (lf 864791188308672540) (lf 64324987412501) (lf 64324987412501)) (node (lf 1008921229322190992) (lf 1004399485335765034) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 1040503) (lf 9002803831672416895012) (lf 1040503) (lf 1040503))) (node (node (lf 10330573028832560988180) (lf 116553870114851) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 3959791645) (lf 7822284265248361283614) (lf 3959791645) (lf 3959791645)) (node (lf 1007709) (lf 738678309214519308) (lf 1007709) (lf 1007709)) (node (lf 3219847) (lf 9002839868166017318962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 1006706695) (lf 3547567) (lf 1006706695) (lf 1006706695)) (node (lf 1368103) (lf 864770297587728400) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877768) (lf 864793387331960884) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 8929278100447367282850) (lf 6567779561946705330196) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 7527046280383705464964) (lf 3277179) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879637135) (lf 7527109335172172431384) (lf 11879637135) (lf 11879637135)) (node (lf 61028197523471) (lf 8265060189303468556360) (lf 61028197523471) (lf 61028197523471)) (node (lf 15906676941) (lf 828760198708920370) (lf 15906676941) (lf 15906676941))) (node (node (lf 10134659219) (lf 918841536971112478) (lf 10134659219) (lf 10134659219)) (node (lf 101717107957927) (lf 1008911876090232860) (lf 101717107957927) (lf 101717107957927)) (node (lf 121510330671253) (lf 140752455073840) (lf 121510330671253) (lf 121510330671253)) (node (lf 1693417238545760312) (lf 9002947946860493013028) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 7969714099905612644488) (lf 1144021519950659638) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 69823216705567) (lf 12214255668) (lf 69823216705567) (lf 69823216705567)) (node (lf 2056403) (lf 7674584201973245181964) (lf 2056403) (lf 2056403)) (node (lf 3293453) (lf 1071971067906097214) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133852274697) (lf 3440975) (lf 40133852274697) (lf 40133852274697)) (node (lf 10994736881380117200906) (lf 7600959357463881646096) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8560262138234951729288) (lf 1008916274136809524) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15906676933) (lf 6789203541226405904404) (lf 15906676933) (lf 15906676933))) (node (node (lf 10671480971) (lf 878304191582781456) (lf 10671480971) (lf 10671480971)) (node (lf 3288702993) (lf 9371900836136794882072) (lf 3288702993) (lf 3288702993)) (node (lf 44535523156041) (lf 140752454778892) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976937) (lf 17181179966) (lf 7449976937) (lf 7449976937))) (node (node (lf 83417800140907063963435012) (lf 13691805772) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 3825655833) (lf 10603626526) (lf 3825655833) (lf 3825655833)) (node (lf 1827033) (lf 936836692550746120) (lf 1827033) (lf 1827033)) (node (lf 17249034477) (lf 8707664936990316838954) (lf 17249034477) (lf 17249034477))) (node (node (lf 10478164980977407000588) (lf 1008918479804039244) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 140750441808032) (lf 139650191573046) (lf 140750441808032) (lf 140750441808032)) (node (lf 14832804045) (lf 7674638245168773726220) (lf 14832804045) (lf 14832804045)) (lf 3391773))))) (node (node (node (node (node (lf 548869) (lf 3440927) (lf 548869) (lf 548869)) (node (lf 10551960982613777399822) (lf 684626310076760080) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1614019) (lf 116560715481146) (lf 1614019) (lf 1614019)) (node (lf 1040479) (lf 8707664920497642422284) (lf 1040479) (lf 1040479))) (node (node (lf 110510650499207) (lf 3391829) (lf 110510650499207) (lf 110510650499207)) (node (lf 129205167038635) (lf 9371954874934276915216) (lf 129205167038635) (lf 129205167038635)) (node (lf 7181279307) (lf 1008919572671742004) (lf 7181279307) (lf 7181279307)) (node (lf 9003074085041038983332) (lf 8707691946493453205524) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7600770206283894702214) (lf 1144021517400522768) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 927828389891653660) (lf 12953460881) (lf 12953460881)) (node (lf 5436465225) (lf 140752454844436) (lf 5436465225) (lf 5436465225)) (node (lf 7449747505) (lf 1044949473497514064) (lf 7449747505) (lf 7449747505))) (node (node (lf 117108257235077) (lf 15033983072) (lf 117108257235077) (lf 117108257235077)) (node (lf 11511056563710617616408) (lf 112160789856286) (lf 11511056563710617616408) (lf 11511056563710617616408)) (node (lf 2023635) (lf 6493992579054663139336) (lf 2023635) (lf 2023635)) (node (lf 16443613405) (lf 8560226092389193351210) (lf 16443613405) (lf 16443613405)))) (node (node (node (lf 1597579) (lf 3162411) (lf 1597579) (lf 1597579)) (node (lf 123705863905425) (lf 837748699420655632) (lf 123705863905425) (lf 123705863905425)) (node (lf 8412670172896167502018) (lf 139651667968076) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9445746397716005191888) (lf 1153052355886694412) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 10403029131) (lf 3539297) (lf 10403029131) (lf 10403029131)) (node (lf 59926672416805) (lf 100065759117336) (lf 59926672416805) (lf 59926672416805)) (node (lf 100344237589254090412032012) (lf 7822347328837284118582) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 860233) (lf 1044925284241702948) (lf 860233) (lf 860233))) (node (node (lf 88520417992845) (lf 107212987154460) (lf 88520417992845) (lf 88520417992845)) (node (lf 1089973376418857106) (lf 1008900880973791260) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 114912858316945) (lf 1004396186398179364) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 6789167521225479897124) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 100060054863924) (lf 12282175639) (lf 12282175639)) (node (lf 102816283967642) (lf 6863008537417445982238) (lf 102816283967642) (lf 102816283967642)) (node (lf 6510288921) (lf 8781587002582412951560) (lf 6510288921) (lf 6510288921)) (node (lf 1153061709118554334) (lf 8781587024572645507120) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 10000343173) (lf 3227961) (lf 10000343173) (lf 10000343173)) (node (lf 1466531) (lf 102264245534736) (lf 1466531) (lf 1466531)) (node (lf 15503777927) (lf 7822239236948668891180) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 1153052356020912142) (lf 1876131) (lf 1876131))) (node (node (lf 81000834017446539126980612) (lf 3277173) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 130304007577741) (lf 954846689523826712) (lf 130304007577741) (lf 130304007577741)) (node (lf 121509793800333) (lf 8265042170506912530496) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040943819) (lf 1062942981286101034) (lf 16040943819) (lf 16040943819))) (node (node (lf 114910844690577) (lf 113260637044764) (lf 114910844690577) (lf 114910844690577)) (node (lf 3557072917) (lf 1144014369366392860) (lf 3557072917) (lf 3557072917)) (node (lf 1745107) (lf 950373881993625642) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 1153019372147982372) (lf 17114783975) (lf 17114783975))) (node (node (lf 101715094462613) (lf 139648916504628) (lf 101715094462613) (lf 101715094462613)) (node (lf 11658630516849915559964) (lf 9371900839435329765406) (lf 11658630516849915559964) (lf 11658630516849915559964)) (node (lf 614427) (lf 936836692819181580) (lf 614427) (lf 614427)) (node (lf 3293443) (lf 9003074055346641010738) (lf 3293443) (lf 3293443)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 10847144912192639614982) (lf 1143993478645448720) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 128107132035271) (lf 1008908577555300404) (lf 128107132035271) (lf 128107132035271)) (node (lf 7852630117) (lf 9002749779680795328532) (lf 7852630117) (lf 7852630117))) (node (node (lf 17043571204107) (lf 3441023) (lf 17043571204107) (lf 17043571204107)) (node (lf 16040419471) (lf 7379562404179991855128) (lf 16040419471) (lf 16040419471)) (node (lf 100949364644899552838074382) (lf 950352988990685192) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 1957999) (lf 140749435043890) (lf 1957999) (lf 1957999))) (node (node (lf 7748434236364146507923) (lf 11544059948) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 828762948696850582) (lf 1008916274136809500) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 9002984002601856041108) (lf 1071984262045827155) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 13946306040905086091322) (lf 1153055656032239652) (lf 13946306040905086091322) (lf 13946306040905086091322))) (node (node (lf 1269787) (lf 1008913531397734458) (lf 1269787) (lf 1269787)) (node (lf 4362592305) (lf 13825065012) (lf 4362592305) (lf 4362592305)) (node (lf 9224371956932425629850) (lf 1153012773467504652) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3358995) (lf 1153052359644790852) (lf 3358995) (lf 3358995))))) (node (node (node (node (lf 548883) (lf 3178789) (lf 548883) (lf 548883)) (node (lf 8191075032088930599054) (lf 684626311687372816) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 46734412161093) (lf 112163071557696) (lf 46734412161093) (lf 46734412161093)) (node (lf 2089183) (lf 8707691942095406694412) (lf 2089183) (lf 2089183))) (node (node (lf 110511187435657) (lf 3359063) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 864774695634042904) (lf 1417261) (lf 1417261)) (node (lf 15772262603) (lf 1144037459110920244) (lf 15772262603) (lf 15772262603)) (node (lf 7449927719) (lf 8781587009179482718228) (lf 7449927719) (lf 7449927719))) (node (node (lf 44531361898509) (lf 878296495538143256) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 12214255644) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436465169) (lf 101165807951928) (lf 5436465169) (lf 5436465169)) (node (lf 7047094321) (lf 1062977066146562152) (lf 7047094321) (lf 7047094321))) (node (node (lf 116558232961156) (lf 94562496708652) (lf 116558232961156) (lf 116558232961156)) (node (lf 105565532897432) (lf 139648580960286) (lf 105565532897432) (lf 105565532897432)) (node (lf 1826967) (lf 7674593206973476683784) (lf 1826967) (lf 1826967)) (node (lf 140754267504860) (lf 1153051258388316202) (lf 140754267504860) (lf 140754267504860)))) (node (node (node (lf 1089541) (lf 3326251) (lf 1089541) (lf 1089541)) (node (lf 1008894837821472912) (lf 1008885487810871312) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 8412670172895966150788) (lf 123159530176596) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397715736690848) (lf 828750301896310798) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 11476787339) (lf 3342691) (lf 11476787339) (lf 11476787339)) (node (lf 3020201997) (lf 116558433779736) (lf 3020201997) (lf 3020201997)) (node (lf 114912724082885) (lf 7379562422871689527354) (lf 114912724082885) (lf 114912724082885)) (node (lf 128108541542600) (lf 140748495519780) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 97316511015049) (lf 107213926793244) (lf 97316511015049) (lf 97316511015049)) (node (lf 31339638579221) (lf 109955995041820) (lf 31339638579221) (lf 31339638579221)) (node (lf 123709085556937) (lf 1062965521542905892) (lf 123709085556937) (lf 123709085556937)) (node (lf 7852564565) (lf 1153014974101405732) (lf 7852564565) (lf 7852564565))) (node (node (lf 12282224791) (lf 102259078152244) (lf 12282224791) (lf 12282224791)) (node (lf 1126002723126591642) (lf 9371765731446508404766) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 15101272277) (lf 720654015100207116) (lf 15101272277) (lf 15101272277)) (node (lf 17249067201) (lf 1153049059767681072) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11074117765) (lf 3244351) (lf 11074117765) (lf 11074117765)) (node (lf 10773348923200854310916) (lf 113259361976336) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 40136939708425) (lf 864791188308672564) (lf 40136939708425) (lf 40136939708425)) (node (lf 1892515) (lf 828750302298963988) (lf 1892515) (lf 1892515))) (node (node (lf 112711552835723) (lf 3424633) (lf 112711552835723) (lf 112711552835723)) (node (lf 8707655931444491223180) (lf 7084369463003828371480) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 8117504253868195217548) (lf 9371864829330008408128) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 9224444023324234301610) (lf 882802294725836848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 7674638256168252850312) (lf 139651063988252) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1499191) (lf 927843783054671900) (lf 1499191) (lf 1499191)) (node (lf 1744981) (lf 1098994318964588586) (lf 1744981) (lf 1744981)) (node (lf 7986913385) (lf 8707691955289546227748) (lf 7986913385) (lf 7986913385))) (node (node (lf 101715631349909) (lf 878304194132918326) (lf 101715631349909) (lf 101715631349909)) (node (lf 35738356244511) (lf 105564659515436) (lf 35738356244511) (lf 35738356244511)) (node (lf 1810643) (lf 1098966279404814348) (lf 1810643) (lf 1810643)) (node (lf 3547567) (lf 8560226100085774745656) (lf 3547567) (lf 3547567)))) (node (node (node (lf 10134610055) (lf 3424585) (lf 10134610055) (lf 10134610055)) (node (lf 127005875298439) (lf 7084387473004291375120) (lf 127005875298439) (lf 127005875298439)) (node (lf 128107668906181) (lf 927847081589604404) (lf 128107668906181) (lf 128107668906181)) (node (lf 7852564517) (lf 6494019607249497178132) (lf 7852564517) (lf 7852564517))) (node (node (lf 43432789794827) (lf 878285499884830736) (lf 43432789794827) (lf 43432789794827)) (node (lf 1071953479747289230) (lf 9371810764144247308312) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 131405532684431) (lf 1004417075240370184) (lf 131405532684431) (lf 131405532684431)) (node (lf 17114718443) (lf 1062950677867495480) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190509587) (lf 12215148598) (lf 46731190509587) (lf 46731190509587)) (node (lf 1107986125593821334) (lf 1144026463994478620) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 729111) (lf 8559919828922833928200) (lf 729111) (lf 729111)) (node (lf 2056379) (lf 6567833617236861780010) (lf 2056379) (lf 2056379))) (node (node (lf 10671579283) (lf 954870336271843392) (lf 10671579283) (lf 10671579283)) (node (lf 106115288670369) (lf 102266795671606) (lf 106115288670369) (lf 106115288670369)) (node (lf 6510321693) (lf 7674611223571009454092) (lf 6510321693) (lf 6510321693)) (node (lf 3375385) (lf 1153049061915164752) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204357) (lf 3309861) (lf 1204357) (lf 1204357)) (node (lf 999886538786652302) (lf 7526956208386795044880) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 117111747322053) (lf 139650862661696) (lf 117111747322053) (lf 117111747322053)) (node (lf 12986944728738600517712) (lf 8707745985290935238668) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 900803497552822404) (lf 3539291) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 3020251173) (lf 954846689523630104) (lf 3020251173) (lf 3020251173)) (node (lf 8634004080183119200394) (lf 7822257256844736544822) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638257831) (lf 1153052356423565332) (lf 15638257831) (lf 15638257831))) (node (node (lf 26939175837705) (lf 837759151089598488) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319406406267060242) (lf 13690830876) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 6510223437) (lf 129757338665068) (lf 6510223437) (lf 6510223437)) (node (lf 1657384043480219696) (lf 1071986464424575084) (lf 1657384043480219696) (lf 1657384043480219696))) (node (node (lf 1677910023) (lf 837764099630121004) (lf 1677910023) (lf 1677910023)) (node (lf 1531963) (lf 837756396002246686) (lf 1531963) (lf 1531963)) (node (lf 9076798002143725928598) (lf 8707655911099364409352) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14093884496544902529118) (lf 9002839867066505691184) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630585349) (lf 3227955) (lf 4630585349) (lf 4630585349)) (node (lf 1008911880453030032) (lf 6715326490739862650896) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 4899528711) (lf 837764092583641132) (lf 4899528711) (lf 4899528711)) (node (lf 942183) (lf 1062937482520002574) (lf 942183) (lf 942183))) (node (node (lf 7453250302387237781643) (lf 3260783) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 97318390292645) (lf 6862963498122637312024) (lf 97318390292645) (lf 97318390292645)) (node (lf 112713566560397) (lf 8265006138411358617658) (lf 112713566560397) (lf 112713566560397)) (node (lf 7449976939) (lf 140748629737510) (lf 7449976939) (lf 7449976939))) (node (node (lf 97316510998665) (lf 13086654492) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852171315) (lf 123151745187868) (lf 7852171315) (lf 7852171315)) (node (lf 1008921229322191048) (lf 950352991003951142) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 16443547861) (lf 7674638258362913259556) (lf 16443547861) (lf 16443547861))) (node (node (lf 31337759285257) (lf 109955995164724) (lf 31337759285257) (lf 31337759285257)) (node (lf 4362559517) (lf 8264979101420431556638) (lf 4362559517) (lf 4362559517)) (node (lf 15101272217) (lf 7674512144379207122956) (lf 15101272217) (lf 15101272217)) (node (lf 3162371) (lf 1153052358302613552) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221798021) (lf 3473729) (lf 13221798021) (lf 13221798021)) (node (lf 125355869642914) (lf 7527046280379342618640) (lf 125355869642914) (lf 125355869642914)) (node (lf 57729796874249) (lf 954863182198259764) (lf 57729796874249) (lf 57729796874249)) (node (lf 1990851) (lf 140748226986004) (lf 1990851) (lf 1990851))) (node (node (lf 112711552835717) (lf 3539321) (lf 112711552835717) (lf 112711552835717)) (node (lf 11879669927) (lf 9371765728147973521432) (lf 11879669927) (lf 11879669927)) (node (lf 8707854109071898083468) (lf 9371900858127027437632) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 15906726093) (lf 1071953479075741744) (lf 15906726093) (lf 15906726093))) (node (node (lf 1812111379) (lf 878301993499017246) (lf 1812111379) (lf 1812111379)) (node (lf 93696104703966975552176150) (lf 918839882200645660) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 102762089264516544363790356) (lf 1062965522348212272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693418338862825528) (lf 1062939679261179940) (lf 1693418338862825528) (lf 1693418338862825528))) (node (node (lf 119309428072601) (lf 954870335600754742) (lf 119309428072601) (lf 119309428072601)) (node (lf 69823350956063) (lf 116559775957036) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056415) (lf 6567779557548658819084) (lf 2056415) (lf 2056415)) (node (lf 3326217) (lf 9003074058645175894072) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13356032135) (lf 3457357) (lf 13356032135) (lf 13356032135)) (node (lf 10994736881380184383522) (lf 7527136352371890192400) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 8560262142083443769540) (lf 918844280247222324) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241477) (lf 9002776801278559600660) (lf 15638241477) (lf 15638241477))) (node (node (lf 10671497359) (lf 107212047810576) (lf 10671497359) (lf 10671497359)) (node (lf 1450033) (lf 8265060162915189489688) (lf 1450033) (lf 1450033)) (node (lf 8781650092566125265038) (lf 950352989259120652) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 16040911055) (lf 114359947362366) (lf 16040911055) (lf 16040911055))) (node (node (lf 46732801155093) (lf 13087801408) (lf 46732801155093) (lf 46732801155093)) (node (lf 3825655861) (lf 1008922871206674460) (lf 3825655861) (lf 3825655861)) (node (lf 974871) (lf 1153002877594271752) (lf 974871) (lf 974871)) (node (lf 16846315707) (lf 8707655929791062081578) (lf 16846315707) (lf 16846315707))) (node (node (lf 12550627467) (lf 954873085252239432) (lf 12550627467) (lf 12550627467)) (node (lf 106115221553312) (lf 113261912113206) (lf 106115221553312) (lf 106115221553312)) (node (lf 15101305045) (lf 6789194529629104635916) (lf 15101305045) (lf 15101305045)) (node (lf 3490073) (lf 1153052362060709992) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1204359) (lf 3227943) (lf 1204359) (lf 1204359)) (node (lf 106113677910161) (lf 711647907975233552) (lf 106113677910161) (lf 106113677910161)) (node (lf 117111478853765) (lf 123158724870216) (lf 117111478853765) (lf 117111478853765)) (node (lf 141302345474209) (lf 8707908114877520871436) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 1006739467) (lf 3440993) (lf 1006739467) (lf 1006739467)) (node (lf 7315234859) (lf 711652307498156056) (lf 7315234859) (lf 7315234859)) (node (lf 44535388872717) (lf 7822284278442500816950) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 801730904363253796) (lf 15503777959) (lf 15503777959))) (node (node (lf 10035389090457605750796) (lf 918841536568459288) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 133603213598867) (lf 17046683676) (lf 133603213598867) (lf 133603213598867)) (node (lf 5436416017) (lf 134154579869812) (lf 5436416017) (lf 5436416017)) (node (lf 8255332403) (lf 6494001601647080685604) (lf 8255332403) (lf 8255332403))) (node (node (lf 3691241495) (lf 1008913530458210348) (lf 3691241495) (lf 3691241495)) (node (lf 3959840795) (lf 927828389891833886) (lf 3959840795) (lf 3959840795)) (node (lf 729173) (lf 140746615668744) (lf 729173) (lf 729173)) (node (lf 115457101795695841518534718) (lf 8707746005082144538672) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 2483200005) (lf 2483200005)) (node (lf 417827) (lf 9371657637358869921808) (lf 417827) (lf 417827)) (node (lf 15503794375) (lf 927836086473228332) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 7231916388498450808846) (lf 1892581) (lf 1892581))) (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 130303739125925) (lf 864774695634239512) (lf 130303739125925) (lf 130303739125925)) (node (lf 130306960662733) (lf 9371873833230728282170) (lf 130306960662733) (lf 130306960662733)) (node (lf 16040960235) (lf 93469226287146) (lf 16040960235) (lf 16040960235))) (node (node (lf 114910844559501) (lf 107214866432028) (lf 114910844559501) (lf 114910844559501)) (node (lf 3825639461) (lf 900819985864507420) (lf 3825639461) (lf 3825639461)) (node (lf 1008921229322158224) (lf 950357389318963242) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 974903) (lf 1153018272636338212) (lf 974903) (lf 974903))) (node (node (lf 84628054252196339615170568) (lf 116553870237748) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 4362510381) (lf 9371810767442782191646) (lf 4362510381) (lf 4362510381)) (node (lf 761883) (lf 765699906978791436) (lf 761883) (lf 761883)) (node (lf 3227907) (lf 140749434241074) (lf 3227907) (lf 3227907)))) (node (node (node (lf 2617319431) (lf 3178821) (lf 2617319431) (lf 2617319431)) (node (lf 1324087979878400006) (lf 900799095143563280) (lf 1324087979878400006) (lf 1324087979878400006)) (node (lf 99135754527527676485861384) (lf 900822184887795764) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1876069) (lf 6789140490831622602772) (lf 1876069) (lf 1876069))) (node (node (lf 918828891648401546) (lf 3416479) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468647) (lf 7600896311467144855576) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465414) (lf 7822347338732888768584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 15906676909) (lf 97867272798258) (lf 15906676909) (lf 15906676909))) (node (node (lf 10403094675) (lf 954870333990141982) (lf 10403094675) (lf 10403094675)) (node (lf 101717107957911) (lf 1144019866924613660) (lf 101717107957911) (lf 101717107957911)) (node (lf 134704470204565) (lf 140752455090226) (lf 134704470204565) (lf 134704470204565)) (node (lf 2056315) (lf 1153035864822644772) (lf 2056315) (lf 2056315))) (node (node (lf 7969822190145161576596) (lf 878307492936286266) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823216672799) (lf 12482723892) (lf 69823216672799) (lf 69823216672799)) (node (lf 1728667) (lf 8560027917512914272268) (lf 1728667) (lf 1728667)) (node (lf 3375377) (lf 140753058463806) (lf 3375377) (lf 3375377)))) (node (node (node (lf 79791760533807327459983364) (lf 3457359) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 12550774955) (lf 8265042144118633463824) (lf 12550774955) (lf 12550774955)) (node (lf 8560262142083443769480) (lf 1144024264971190324) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906676901) (lf 8707664924895688933396) (lf 15906676901) (lf 15906676901))) (node (node (lf 13892706443) (lf 878307490117713936) (lf 13892706443) (lf 13892706443)) (node (lf 4362477585) (lf 9371954879332323426328) (lf 4362477585) (lf 4362477585)) (node (lf 53331750412365) (lf 950352989393338382) (lf 53331750412365) (lf 53331750412365)) (node (lf 7449976913) (lf 936856485370658884) (lf 7449976913) (lf 7449976913))) (node (node (lf 83418980840614172431630340) (lf 13825761358) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 35737953542169) (lf 100066161770526) (lf 35737953542169) (lf 35737953542169)) (node (lf 1777863) (lf 1044923083607834632) (lf 1777863) (lf 1777863)) (node (lf 16846332141) (lf 9002812842170206535722) (lf 16846332141) (lf 16846332141))) (node (node (lf 1302559) (lf 1144026468625399884) (lf 1302559) (lf 1302559)) (node (lf 1153027619828400288) (lf 105565599039546) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 1810645) (lf 8560081960708442816524) (lf 1810645) (lf 1810645)) (lf 3440925))))))
set_option maxRecDepth 524288 in
private def p33094 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1a3c0318da705ce35ca12cc54f0aa6368412bc40704ab13242174183898a12d42f34155856e3654120825504ae36a412c8793005e013c02b80531ada36840aa8d7482af2364419415583f6199c15b8d9519da33a40aa8a57079905562a9866d080621343e087eb10c623140c0818308261054399815502ae16ac250849b0e36172c44b81c10f9f1f3c3fc50c3848219fc12d50bb8e66126485d47938482096c33c867f0f26368a860d0ad07291e4e6d282b70e1636523c5c78b0ba61e4a12cc2571b520964336908b1b4142ee2a78553085e3682858c0730b2d0966858867f0482096412d508d880e10ba12cc2591ada0adc6ca83eb04ae36a4333802f00ae014c6d08d75080607ec2a983cd109a1f04431908ca17301dc2cb50b78c02134a850d0a1079109660278259059242c685c90b0a16b363c859c6970d5542c66d282b72161428e24c80da84b30adc6ca824104b219e433f8da30e16369212bc2570d060adc85282bf216541d646d883084af1a0c12082570d060adc8598d930d06090483a8397073a3664841801704b541d61648d6d1b2608f43418667056e3654120825b00a635d48518a5787ce3672333c24120ea199c1cb90bb14ae096c00b90b71b5242d484182bf1b320e746c950b78482295c12d8053216d295e83a86670cfe295c85f8d92a177090412b867f217542fe1cd8d9ca16f0d2c6ba509d91b2206a83ac23d1b26090452b867f057e095a52bd0b5217642dc6d44667856e3654120866704ab0a3c12b82550cfe013c6d282ad1ad9199e12086670cfe096c0298d7506964272333d08b1b42100c1208da5216a36a43338a57217642dc6c990b904b600bc02780531ada35d405084a320ea423c13d50b99b4a0adc85c8d94a117090402b908aa17b199c25186d4a177369415b8d950482095c85cc6790e16368a52bd0b51b52369415b8d9504821adc35c8da71b2642dc83f82551b42013c6b684d105ce128c52b50b784820cdc1a58d991aea014c0b0825b0c8609fc19350b5856e1a0c859cda52163365438590071b4642be34886aa903f1f0440f47c98c7a1f2445750ad839e35f2277c40900e613bc34c8448a1571ae413b426f8cba00b4137865d005a1d2c0d8836ca1532074853c8db10514296120868304ad1f163e28838a14707ec050829d078e09d4850d08f1095427e1208258a13b36a484dc7811b551a1620380570d0a10aa84cc23b04c11ee63dc90979036098284ac6792127090412b50918dca1924355508f91b2209a454c6c30dc90ade15b88a8a11b104c3a9844b0d62368a83bc81d11b620d23ecc13b1af9135e2c1836c89a3135c2e884d0856f090416282c3056e36946b68d930fb241dc6d0908b8d0a096a3eec8990fb942262d890878bfe1592842c8c910c541de1618d6d007a0b146d284a30cd2100c15b8d930fb2028435c823d051e090412d86430d0636a436a88b111661ee43e0882710c609ec20a8397073a154c6cc90771ae91f6605086b9047a0a3c1208017005e015c0298da11aea100c33484a303f603243ec87db0f721f04413886304f610541cb839d0aa636646d490838e460c9a454c24120fe3684840825700a635d40278d6d005e005c20182410c86197c33c867f0d06368c6d28da90946154c20a885f10c61ee43e0881b11521f6c8418d9301420a840fd80c8a1070b6c16c82d71b4e35cc6c786b70d16018c11d863d04ce1c741a783251b3142061208254a0ff090402b868504b141f64648812a0f719ac01f8252a0f31b3405a828ca0ef058419350758fb2217c064817b0829295e6b682f71ae605340868a56a0e717dc2d78628a0e308f40318262a0df1f7c836c8e3100541ae33b86a8a0d319f43c450678af2201c4688890a0cb1c8c39c50639b120d1c6ba4a7d94fa147c289906294fb4194831850114f9419628d850f19b12a9e1bd8385154d418e540850714f5418602f868d04c5417e05a85e6a0bb1cf43ad87cd87da233c46888548f971a9c5c241bf91a623543e587cd10e21fdc22e8575037d416e4608870a0b3182c2da85350c511ace3538b9a8d631acc31f86b0a0af182c292848d09e540de30690369fa73cec24e8f3688df02a415c80d888c711bc23185969f273e4c387870d1fa53e4e7c987091f2941563bc87770cb9414e811821720a307c401644818d1a099223dc4810afe11ea363c4070abe1a0421746c58d8e1b142f3504f8b720782826c5b903c5412e44e904991be221a823c5f30aae22260fe88890fff23443ff50458bde07f430b90438ffa237c44e5041890a129a24ac49509f122063e68880a07f183421e848d0a4613ca81ec76f207709fc1d650398c1614a481bc43d09ed40d621e860b0a5213ca819c7750f4d40c6305852f0bf2189a817c76f0f2140b630787490eea1eac815c2e7075940a60e090279006238c3f750258f320ea640588a511d5079636685e683b707942c181da874f0ea42f283a6a04706a40f78216a04319d4354501f8dae407636e865ca0370bfc28d80bf023d406630481e9201d405e36c86df0cb940560f98210a0270c3c1aa50118b5a0df43ac500f87a64022806c6030b3617ac30c500b842207bc0c45009833e0812803cda71b4a1c046ca50058c0614842d3861ca007029c05585e6a00308f41cd82769fff05841924ffd8472093a7fdc04d01b5) (ReplayFast.packedGroup 6 0xc92250c4a10d86054c12386e50c860c9283dd09d101d295e33990908fdb203c46c882704ed1fae0aa8a571b1112861d6817c88c71f6407141538046005c0b28153051e05f40aa8d8919d633bc1578297056235b46c98da5074a096607081818972132c2f3415382aa36240b08d75007e05f40b281530056005c0118397078e08e46758cef20c609646d28463094236a433d876f0796213446488130fd6094c0c086710a9e434a250c1551b1200fc11c866f04a6204c40a88c9117221343f684a08f7310fc23f446383f635f46b6813b058e036212cc16102aa418c6ba8017004605f41cb83c71b1208e4335907b10262324459884d079607ec6be8d6d027611bc06d8d930932435a0bfc0a31b4e0b846b9417d878e437c1e381551b12091c23183230e4636a419081611aea0d3486d82390cde00fc129881511721fb40b2815302fa0e3c0fd81b31ada09640bf446386ba363c1b0835f069e436c1e3824702aa36246758cef08c636a4391908302c235d4831803f0f72425c6d190df1871425e0aa8d8904721994346909704a530e61ca87390bfe4312231cd9d06c20d7c86d83c702aa3624677834921ca439c6d1846316562cb41cd83d11b262ce43b482db0f55118e0aa8d890692118c62e8c390736364c15c8d6d03f643046ba50ed839e0e52231c1551b120d243958ceb19de0edc6be86b1072a118c2dc81cf1b42159c6ba855318c943ae5f090e997be0edc58650e782aa36241ae8d8f069e436c34683cd212f203c46c9096a1cb437c1e350e382c243860268188a1bf0fc46d5509782aa362411c9096a18b16cc86285628f7305546c482390cbe19d41298da3101e1a343dc50dd82aa362411c8ceb19de10b42318da30d1a09820bed0db048e05546c4823906460c84391815302c236a46ba866f007e0d34129881511721fb40be81b3071d436e0aa8d89048e0f1c868c2af052e0ac46b68d931b4a02a436190d0a1b3018c13350a3873609dc13a86350012099a12cc02b002e008c0aa8d89047219bc01f8253102623244598ceb19de153c2a98da121b2364c12c867d1b4a35f435c813b21461b5286cc2b921a241e432086cb085e131c2f342598aa636842a7802b002e05546c4866f085e096424c8da521af1ae436a50d58d261972868c2b905194336220802ca17f192c32186aa8c67100c2a98412878f36541e386331b2a0f1c1728da7200e1c1485dcda3216719cc859485f9ae6028c42f46339b2605546c482910c66203c46c882710be028c6b982e91b4e3674800c6bd2001217e0aa8d89217e431a1e3cd95078e236440786328f7b05840c7463382aa362411c82a3079a36a43198da50cd609341279063005e010c0b090cd1b4118ce12387230f7a05546c4823919d633bc33d82550496093c83186710cca3ffc6d08da306c2101c02a855f08c610b212ac67b02aa36240178043007e00ec6d08d751ada101c2af8254879b08e4337834904990f1e6c78d95078e209c40d81551b1208e41a7885f04be18d4347800900c6369c6b9863304f20f32319c1551b120a441e6c2e71b250f1e6ca824702aa36241e38321064a1c8c6d482a302aa36243378397047236741f38349219609321e3c8271b2a091c0aa8d890472008c00b802b02a605940b08d75007e0f341e383230c86194438c87270e4636a4337834d04a2204c40a88c9117222cc3f688c70c66434414681551b120d3433790d51b4a42ec36a50d582aa36241a6803f19d633bc1608d6d03f606042a7855321a736840c1842ea1a305546c48239104e364c85f82768c6705546c4828f05220a346c943c782aa3624151839702aa36246ba803f047209dc6c98d9d20c60f9c12588111026236c4648831109a0c041e3810903f635b413f80d8879b05546c481611aea00fc413881b1b1e365411c86330c6a098c00480631ae60f341cb8d9d20c60a8c1f382512197204c46490c9909a0f22863c239052209d21e6c1611aea008c6ca824706461c8c6d490c71b4a05546c4834d02aa362401f82390c66094440988c9109a1ad41e68d93052242fc13a43cd851a0b046ce828f1ada07ec1f383cca18f1ae435b8d9305ce369a42fc1551b1208e41a7835d04c2363a139c0a102aa36246ce823904e60e6c13a4273901e05546c4803b047209cc12547bd86be058c192427384e6363c41487bd103a203c0aa8d890076217c6ce41d38cee0e341ca835f06c2074c862c4630b2e1a54357485f82aa362411c885f1b523ff43188261069e0d4c6cc82470e463ffc8314ce98b62165a42fc15506923622139c80f04e605546c4803b0172090c6748da30d2e431c6cc90c5219643246d0885f1b4a42f633986aa90bf100c0aa8d89007622c442f86b9094642f42088da908964082864c15521920b4a867c055219b157c0c750c98d2e090c0aa8d8921920d246d450cb82aa3624335866f0ce236946d48da121931c8c2039016a18b1a5c0aa8d8904724312863cce91b461a5c40781551b1200ec11c8ced218b094c32f86aa99db05541998d8899d3203c0aa8d890076295e3328ffc918b01dc13846c780aa1b1a44bc1f703ea00b2431c00904f11fe6300878c8f83238c46547bb9056207c83847b78d7a369a3c9c7b700211c6e0fa83aa8ccf1eec00844c58e4636a2250c17d078e06cc1f1838e856f08ec1a8826104be)) (q (ReplayFast.packedGroup 6 0x1a240be83531b1e0b7c6d3868b04c105f6344817d1b4e0b7c6c7868d04c3368c12ac6750d5505f631b8d9d019236640aa8d8904721a3c6c782d705ba364c6b983a1014609f441588c9106e0c5c18984c502b20cb46ba90c11b35001e6ce80c91b3205546c4823904aa369400388af10a22094417817d1b260b6416b8d731b1e018c1a98266800f09546d28d9d019236640aa8d89000e236c4088829106a05f46c9839902aa362415880c91b32367416b8d8f06a605546c4833304720c44002825282fb08e41d0829b2155001e40e80071b4619d412a8da51b3a03246cc81551b1208e435586971b1e0d4c133800100c635cc16c8d93053605f2003c1551b1208e41308007008600fc31e8da11aea1c64340855f0e7109ee09480d884c336740648d9902aa362411c833302fa0a5c6c982d905ae35cc6c7806306a609ec240425584aa05546c4817d055e35b414787d9098a0c2a0bec0c91b3205546c483331b3a0e6411c8253101e236440d882704ee15746c98d8f05b20d4c86c8d7281c7099c004827c819336741f48d8f01c605f440788d9104e206c0648d9b02aa362411c8351056e098412f8d930c6a218a1f4c3e91b39038e0718d9502aa0a8c6c443e98192366c0718d9507d2118c12386b71b260b8c1728d73094235b43ed9006894305546c480e3094236523edc6c301520b0414646b781c636540aa8d89052205f440788d9104e1adc174885e8d6f36540aa8d89052240046d344a1854a04340be830120ea2042231c1551b12038c6ca82a302fa03246cd8d9d07d20e5c19f90ca82fb03246cd81551b120cfc1e641538166179a071c4a108c61f6c6b681551b1233ac67782b1052e36946c983a3074a06043ec84630fb635b40be80c91b3605546c482390152037419f802f00a23684338827b02a5037e06f801501c5157616b817f1b25118e2628d9d02fa03242318d9a89431284262cd7d07ea36aa250cd9d0192366c0be824708c605548688d8888c70f945e7442f8472211442488d91172206c40a826104be18c4000825082fb0a3c0648d9b02aa362411c833f085e364c15d82b91b4a05f46b643c7848e0f1a217c0c91b36118c2178d8e88c703246cd81551b120cfc147823905ba35cc6ce80a307ca0e6c8508274879b05546c48239079910be0aa8d89051e08e46ce8351067e131446c880f079b09341e6824b0cd636a412a8da4878f05848414273814609e20e9c5f70ac905f6335803b04a6203c46c881b02a70b5c6c782b71b3903261e390df01920d746c78d9d02fa0c6c1b0835f069e0f1c0aa8d890472074c6ba9063007e09cc6c9815305b60b646d38d730d1e018c133827b90362364407825082a705546c48ceb19de19bc332815284e705546c48d75007e418c11c8ceb19de0a5c26288d9101e094c3f5866f02a7368c0a98da883a703241ae8d8f1b3a0d3c1e381551b1208e421781d3051e0aec1638d931ada131446c827283a710bc0be81551b1233ac67784631b4212846c9829719de33ac1e3817d085e118c6d084a11b2603241ae8d8f1b3a0d3c0aa8d890472131446c880f04f61fac0e98da284f705546c4803b1ada132413d44a18cfa0e8c1d286c303061b92231c42f01920d746c78d9d02fa0c6c1a781551b1208e42068671008612846c9829708c6203c46c84c59036209c851446382aa362411c82530fd60d246d18da90ce6118a0bfc1551b120a5c11c817e89430f1c16c830b0fb243b40a5442f81920d746c78d9d02fa0c641b0835f069e0f1c12381551b1208e46d2866b05621284407881311b2232440d8827116610bc8518d6d1b260e942628da109460b6c6d386b70da913161a784070aba0a24262455d8abe15743c847338c6a099a262c1551b1208e402a802d00b6437413386770d1a368a250c1551b1203240be8319094200ec2178d6c894305546c482b10cd603240be831b047233ac67782530fd60d246d18da90cea074c231c7390d561ac42ad869508f110be02690ad031109ee026846282a719d461c40c982aa36240648da5056205546c4827b1ada00ec0a990971b5219bc0be8397048e08e426282531026205446488b9109a231c1e581fb212235d42a78fff0e321cca13dc0c91b4a05546c48153212e36a4337817d072e0f1c11c842f0572364c26284a1019236941e3842f0572364c35c8153098a05546c4817d072e08e4001827b104e236442583c907c60e32217c0c902a6425c12381551b121fb40178043007e36846ba84071ffe190c39387910c0217fc21750c58bce400c86247ed82a613143f650c5896e03823f6c1551b12054c84b8da90cde05f41cb83c70472094c40988c9109a0f241f18d7d02760c2a250c6b90fda094a064c1551b12054c84b8da90cde05f41cb83c70472128406481f70746364c6ce84c5052e4314129880f11b2209c0bfd00102fe09d2862c1551b1200bc021803b1b4235b426482c701c1425e1238723064912863b7817c8193054c1e381551b1233ac67784a10932060c0c08da11ada19c402190970fb603243ed81551b12010c338840302a608e4262909104a6153c40b841510cb226443247db82aa0abc6c440c982aa362411c80c90fb6232440984c504a5425e050809f1b260b646b9509183f635d46be81cf031912860be83c709420aec1d644c5848e05546c48349098a) (ReplayFast.packedGroup 6 0x18241bd90191006238c3f7889b105e2f642db85af15462f5c687c17503791136585844d179e343c5ec90138c164372687cb0b089a2f3c0cf81e90c1216944b4c5ef0c32226c47188032012080c1ef83d917b62f3430787af07fa40cc18386f9148203b45ea48878e7e0ddc809444d8c1240641e9880311c6214c465889b089a2f6c30790e7105f16942f78618889b0dec39f90df07da2f6486982ff14810e865858bcb0e7e0e842c085830b3220bc5ec85b50b6e16bc5e88aa317ae06641be85430be605d40de868b0fde1fc439588e311be238444385fb0aae11346ca87b3179a363c3c68bdb0ebe181c84d444d97962a8c0cc837d037a1fdc45288d50fde238c447873f0726343c2bc844d0eb520be5e585990b0616042f7882f1b2a2f344b38bdb0f5e363a4b3c6030e7e1d941ed8799104e1862417cbcb179e437c5ed90e5105d0e86585908712d22f6c4b3902b179a1ebc3b48efd0c221e943d385950e861bbc10882b7051a07bc764832907423b9a815c6110eea07cc8488213205635b2843cb0b12d22f6c308908721cf436c5ec50e597962f3c1bd861103e6365418b82130b2a0e4c6b680f705c2290417f8ecaa10f2f3c4178bcb179e0dec39f85a50c0617bc30c88a3114a23543ac872b113e23443f986111b2a0c5c0c98589154606f40ba8169210e2f5a4b4c611179643944b490dd17b125a630386110e7e259c4b485a50bde186444d88a3113e238c45288d1107a238446a87f321ce0f6c5e681f31b2a0c5c10981930b1206b40d48aa301ee03f41be8da720220704520802d02d205d4395807d17ae2f4420f8566a1cf181c39f87990ebe1d945e681f31b2a064c0d183ab15460c341be8354a1cb18445e58bcf07aa0edc5e681f304222f2c5e7837b03460e4c77450df86f60f54303873f0b4a17bc30c889b1146238c45288e110b223543ce83ed0e0a1d6a86ec7b321b1436e3d690d98bf618aa869c5fb20b22f44868c5a921971a9c3ad50c1a0aa430231dc3dd03da18ea30ac5a30a3a1852863c0f9207d43061d583ad0636202a85dc6970d5942d6801802ca15b15cc22e50a3860e0fe2850c07d0375426e1ed8798a12316342ca90148fb317bc3ec507581ee08da839c5d50bca1e420e9c54703a5418e3ec8195114e0814406c85d101940b62fc85330c51401e6cd8bcca00317943c64da986923d1a41fc8d1107d369e2f785a70fb206f46d2c89f1b4323443f94d9d8bf6366e3b7878c9b33214c42c88e3114a200c45182050b7e18621e6c3cd11c1365630890149b27184418b4d8f8c1e08442f287a4907320e44014d898ee61dc432e4d75809a062401180e09ae7152c3b887289adb183c3ba87aa99df10c42cb4ced8a8e1592675c4170ac130e6293848d099d231e77483eb1d9923162a38560915f229445148ab89421fc204dd0270379026604c8013013521b630787a490c71a4442fc6730d59212e373871490931bbc37a865c908b039481684e503ce15d4101484386ea0d52419c607106520e6471889a8c77181c31d48378c2220d60d782109067186444d88e30c77200c470863a905f0edc5e6482d87762f22345c5a10a861a2a415c85d108520a645188a510b1209e44d882191c6238240dc10b03f920561e08bc89027181c3a083df0f31202e145865c8fdb06bc80a47eb84d60dba3ecc5a70c311ede21e847e8e67412c2ac47198c120f3c0f682048d6f221c46f886c8d3b150c2cd855920964032345c559037a197e44388df0fe118ee10285770f31157634887a2898b229440544a191be1ff2240c75908c7228c45288d487d3200c1e6c8e310a50cee1e9837b1dd10c5e0d190148623182c83942b783e20842127c043049d09f62fe84170ac509de1c285ad0381099e34f869d0b2d05563ba80c98e921e92007d0970e4600ac32e400d84861a7c46240078ca219540b28326800b05546c480051b2a0a8c003400b809a0382003c007000a36540648d9902aa362411c800f0016363c1338da3079a203c46c8827106609dc18a800d218e09f213bc00f000a36540aa8d8904ce368c1e6880f11b2209c0058d8f000e08e431d827704fb364c17287051b4d099e00781551b1208e4133827d0cbe19dc12980431b4109f6007800b2169099e0078d9d000a36541f3800721950986141865c82ff23540bec8a50fed038e05480d8801705546c480c91b3236741a9800704720f3440788d9103620cc12f800b0621003e0648ced1b31001e6ce80c907323662002cd9d019236641cc80c91b32001c6d4871d02aa3624337833b047205fc6c980e31b1e0b7c16e817d1b4e35cc051827d10562324409883711560c54002800f04a618f414d868b21763692071c17f1b2603246cc80071b521c740aa8d890676367411c8353062620e445c8821105a09846b982e11b4e1af434780e284c3028c031873304f905fe0648d99000e36a438e81551b120cec6ce823905b20b5c16d8d731b1e369c1a980630d1e0c4c83b8266800f05546c4817f000e19ac84d8da482ff36740648d9902aa362411c863502fa363c1a982611b4e0b6c1708d931ae60e840318267103a236c414817e84c303246cc8d9d073205546c4823902fa363c31a80c91b3236741a986bd1b260b646b9806304ce207446d88350c760ccc189417d85ae0b7c3db8d92800f36740648d99000e))) (q (q (ReplayFast.packedGroup 6 0x44d63c084d09617151c39b8b0a8abb1d1c2ae51338ed20322898c60d087a165a897c1df03c60614872512d8c1617e429786288f4b183c3ba87a4a2571adc22c47d98c061f62438c8c10ae621c422e512988f611e433a86950d551866301861882ff07040bf875aa24f1234892c5f90a4a1332891c21d0fd9448616b83a6a23f18240ca8204879b0f341f6511d82d233b26d2c76d0ed61972437c8d110dd21766d281b89003217440050018baa400288dc75b11962386471860711c21e6286cc60b21b144663b2860707b61d043cc48338bde1d940f583dd1066445e2b7856d1059445605f8dc6a22704f426651118e92183c37387aaa21f16943b283dd1065443639f875a81931844064456181a600b22abc5430aad10762b08bcd083a1b92885c1730be61cc434551098be6441e0ba868a87d318241f451058aee1d6a881c6bf211144062078fe4a1ff10cc22e50fd90f61f7a87dc5f521fd43d638b88bd919e234445e5063844e4162401c80311c6232c3ad5025881e11623e3c01111321f1a80ac5ef03d240263049062a00f06540de4d0f8a8e17fc8034ceb8c120f7c8044bdb8eaa2f66395879097af076c0ee81a707192f562c981dc97a71ac478a47e590ba1f9243dc8e310f5070e02280d88373070c2b781b8862f182c10e831697a3150c2cf817b0e6217cc2ac4bcd8a8e33aa5bdc0bf0a06047a13ec54704f922fe46088be8743180c1d04b0b883a1582551c1af114707cc308901520ea085a414c85307d920562d08d0e8acb0b8c1b6444d8c021e3a1d0c829105d04861d0812111462f6a0aac60b0f5a0552090c56502421cf440a822904462c2c5518b7b032a07a42268bcd17931d94520c3dd105b181c812444d902a15940908b0b04462dec1148aa3032a1cf43d985fb0ede1e34226872b0ffe0e0c5e447ff8b5a20b23f9c5f5017e1fcc3ff81fc914b439c3ac45658aca2f6c1d088a3a1e2205231dc611035e07cc10b456597b220542d28603161617bc30c889f11a221bc44d88e311c21cf409083a10aca2f343b2863b0f2e2dec3738611043e06bc10d8a4115461ba42908bd5020a085c2f184f9086210f45e887fd80fa1a9c22e456596161cf42b28aa317921dbc5ec85a50c0617bc30c889f11a21fcc1c18173090206f45eb81950a8e17fc5bd861103e643d487d4565902a2f642d286030bde186444d88e30e7a048410d822516f6290429090fd17aa2f242b28121102a08945208bd90a42086c5bd81e90b4a180c2f786191146229446a889d11be1ff41a08343067e07f43aa80b9017e1a8c3538bd317a2180424685230b7210f4267847f20fe073473045658242205410d8b7b03d208945208bd90b4a180c2f786191146229446a889d11be1ff43ad875909021a9c3958bd717a2151c2ff85b30ac2159420b816917a643fe05f81fca1fb238443d86e901da1e5c2e284e2a1f720541d08bd90b4a180c2f78619113e23443f9889b11c621ec090821f035e086c0f9821714822a8c072810517aa2f2428684e1070605cc2ba81bca1f312342f350f7830a00b287ac4830bcd43763ac834b037912062d2900d0e621202416c1bd02fe1d62090cb0b024220b21b4c2d706cf0d9c2ca836882430e843f68b7b102a048430590dd0f6617ec2d785b71b360fec5eb8aa30e560dc4879c5f302ea0654345412182422c2a856d0ad0ea94096812820482430484416c82d179943c63a4902aa1df069c2d981dea057183c3d7902a8c771d9431d48358ba617541d5412197b20484551844d102a169430185ef0c32226c471880307421fb45bd81e9032a080c44f88d10fe6227446f87fd1b4e06ec0fe837102160fdc1838a40824320541d087ed16f62f642d286030bde1864453885d0fca228c45288c311aa0e241fd83f70f5e0bdc5ed873d060e290429081210b6616e45eb8bd10d4e2f2439887548243290440a83a10712069c0f1807b0242048c07280ed017e2f545e9860d106a40fc3738bd10d4e1c5241aca41102a0e841c481a703c6077c03d8047024602fc5e9848d207e13e422280948fdb18443f643e9840a0fa41f645cd8baa173441a50ed811e4132873d0491199439604580850059437e1c090d38e621d623e0c7c106a920f6471883ca1371bbc84447338a8617ac80687310e651f063e0883ca1232084465488f91c6223c2bc50898e861d1c32e50878f1a1e3c35f867b0dc920a641483eca067172440950078b6615925e5c6a71dd925a61998ea090b7217442d487f91d21fde460887e87432f2c58583a1102a421c5bd8969148240cc5ec822915461ecc1be85ad033e07a4304873f0bf611340de87ef0fee238c452880311aa402480883d90e56401a819c19f03d218242d285ef0c32226c47188032012080c1ef83d901da2f6c5e68bd50c1e1be43d7903292d3421c5bd819f0c1208ac1128bd915460df44b450878e7e087c111821b14822f6455186030b4a17bc30c819906fa228c44f8da7114a23440b4817511aa1fcc5eb87590382151c395807d21122f42815c7690f492f3e03e81c0902b2f3c40a8b0a92d3369c226c17317910e865858bcb07422dec30481e9033e11342cc902b179e25a45ec85b70b5e2a8c5eb837d02ea17cc0de868b0fde1cac47188030bf61ecc8048d9b07b22f324b4d02b179e16640cf81e90c1225a2815c599033e) (ReplayFast.packedGroup 6 0x482e33e842aa4131a9c2d4873d0c0e121421986e909be21f43fb91ff11d2170c3cb4ceb83d233aa903c1e9040948162248596a2d3067c8b451758aaa45d42565203a1ce1d52900c0bf081e37128d0c87d11ce46828ffc86910de15e43ad845d032647ce1b891f2a3bb477410151fd888a040c82b51fb96f61c0425548d7901a235a821d0430c3147e605280d8a3ef0ddc3ac51f590d21d628f9c07b03c547c60d381e2a3df10f4278442980a210a28f6c681085947ae0768206a37710cc82351738bd6166c288840f22e545de8bb85588c7b10b433e84d281fb03f4080802c891346ec3c844878912121c31e51e99072185a8f3c31b0e5147962bf859303c1212e0728111109613e28f1c48d09f147862ca81e2a3bf1fdc45051dd8aea13828edc4ff208d47661ec81ed229d475e37484e509c615d48eac5c70405474e21e853ca3a31afc37251cf881a1cac46251338f5a44ca8d4c0bf235147360cc837d1029472e2f08790a393103425351c78fee23a43ce48a5914a15628e2c6e70f2d470e1ee911ea383014421551bf8e4e3ffa8dec4df10fe1e5a8c8d0490ab1233e2ca821088bf10cc076845f119d45668ac855888bf21bc22e445b8b561cac2b4840d08be464422d51bb8bc213528dcc7490f5545a60f69168a3571cf48d551b7803e06228dac7f7101146ce6d285e6a363169c0bb9164a35f0e0c0de91ad8aee1d628d5c6e90f2d46a62fa84a110a207f42e384a6a34f013406c51a597a21cc445251a3a03e1e428d0c4df233f17143cb519d8b921e628cdc289075946668368821206740cc67548d98b5e23628cbc73d0f2d46560f98216a327008c0c446b78d6e1552467c80710fa233a8c8c5750ea607028c7c765231b1cf43cc511d8e564472276c6c509da125a886c37d2219462e21e84f2a3131da43da51878922133a8c2c19906fa0702856c6a72159460e2c18216a303029407048d18362234289acbcd082e44d28bfc0fb029d45f60ca81e9040545ee8258554a2f317bc30c81e9113641b41015177a092227430c44a5881e155c252917590d6222a8b2c5eb0e6245928b9c557209245c644e8616a25717c4207912b0aad220626f87111102230a8b7c1a9005945b6340842aa2d7123427851698eca0f6441651678b8e13828b2c617209615628b1c6d10f1518f63e3863ca2c31eb48a9515f8e9221b28aec6fd09bd456e6d088690b5a441440a51598cbe06ea8abc0a901c1443e8878754a0a721a482990ab081a1cac2b451558d920a328a9c74922831da4436512f88c61872887c57308b142ae353875ca0a721bc43486a708b215cc3ad5047890a137a822c0550855402e07b863a9b4f12342794d998962179a471c6e909bd05b633b8426806700cc0b687d38102199e33387d291bf011c025856291bb06c446dc06d0b2d23662fb862691a306ac01648cf8c0a4502464c5b3225d10762a3841c9183180c6d348b98c0636620dfc5ab037d22b630890529133150c82348958c064112449c611201522460f6910e8d3b17ac34e48778b4a259a007c247001d21d63d783fc849f19c4127482f8c0620ba139c23b04e508f611e90aa840f1824103425f8476097a30ec6030c390c4e11f8312862b08fc18a42638476098a13cc23d04f109d611e82748823100c20844138806104a20ac4030829093611c824c84a708e412944e18c0a13822acc5430ab115562a185548c37180c30d47998c0e1e62105c6090415080e304820284131824104479b8c0e1e6a3cbc6070f2d1e7e303879e89cf181427344e58c0a139226fc60509bd138e30284e284a308e4128424b8472092a3dfc8c90f7d211e46488468ccf236c333486191b62182408c8db102121ae46088768fc723043f1457991a215e2434c8d1119d1fa646f87e88f87237c3e1485191be21d22e5c8e30b95056e471815a8fcf21443f3486790a2219a3eac8990fa91d9e45c87668877236421d479391b21e4a3b3c8dd0ecd18f6456863c8b97224c2e547e9912a172a2bcc8910af110ee434843a8fcf21ac21d415b8fce056a3e1c7e902b500463e180108f7f1efc0084a418eca07b452051518d1a099611d82648c2b180c30a514f833e08163048204a29b169c30bc6030c2d0d7e011832682c71c8c0b1835f06492f362d885fd17991e76303879ca0231cfc808500f8c12403a585c5ff16151576307855ca05b182c81642b78c220ada86dc60f21b5452e3419064a107091c84144958c1a125212dc24104b5109e2038426885b101c21647298a961ca20b3c54d02cd09c612182708c5b182c316462b8c1618aa314c60b0c51189e30586268ad3151c2b445638a8e158a2b3c5470acd125e20584968853101c2145149814e3fea215c407085513ce30684f28c5f182c317444988121122146c245051913d630684f489e3183427844f78c1a13da27cc60d09f11eae30787aa8f47183c3d147a78c1e1e9a193c247064d0ca61238328864b091c1924321848e0c82191c24706453ffe1238ffe842b184410a420f8c22083a108c6110421084e30882128f53183c3d4512d8b6a44b26b9c7431ae51f6e12287daa0f3091483c50318b6a40c2811c6112045451e0d081dca28b03ec82b42178c22085a8a1c43f0b2d450610185c709c144fe21e852b08fd44f624684d2a27742443ac513984d61a8289bc0450121)) (q (ReplayFast.packedGroup 6 0x4c4c2c3860f125a0c2437183fd044a087c7038243004a07e498482ea925b0c1c3d787690f4e1e3c35f916f20560ff41128e07125a263298fc28f07fa4a1c10f900303f2096298ec5250c4d4c56114901294e34c5406180bd14e14c6e9228bdea2c705ec8b1524598122fbc5888c070b4a491291ed23d0d554c4e989830d210e2f7c98cc3c516214c5e6df82971b794c5651380c116994c4e1dc9311877a2c32985c04f21014bde1fe83f9044a0e42881d02b0b021ebc3b487a722de1e3c7be9102a10f40ac2c087af0ed21e9c1d38835048a1b248b790871c0e101c16d856310ea073c1fc5267a056161c2c087690f5e183c06f8601261a45ba8f4d1e90405381e2c087690bfe3df47035069a006469a7bec5ff0e6e41a44624e079c0e009c97b4f43a4ce1d6a703c5ff0ed2422439b930b0f110a867be82a105360a6470342a19e860a846eb4f7d9efa3c941598deaa61f008c0c752f78b024bf4981908900424bda496c997077624b2986d003237e0362985c58125a2231433e9302a61313b42f35307932224dc05e88f6a60b060406c8d8f03f14c0e014802b21114c0633f9092a5ff01340c752fd8032006c84452fb8bee16bc31546938d261d3297cc79524c9285e2908517142d4bde0c4802d080e158a97ac4e30b76185a979c5ed0c2d4bc62f685170c2d4bbe3958bcca5db02a406d52eb85463792974c0530ad14b9e02980570ac54b968978c5ea4b7067c39f85a507be496c919d2330c313ea67d4813d1c0944764348da1223944be2d2851d225e432a971c8bf0e254b862d2880720da21a444d875b0e1e187293ad27511394b7e1238245074e26b296ec5ad037944762d6911d202117162e284dea23b44740de52db8b5e17dc968c8c525a233b240dc3f320561da440d87430e8e4b6680b878ea5af0c8c393872510d94b560f9822ea5a733b4462816125a301540c445d38ba617541d6522787be489c67550918eb242443cb52cf89ee13d42c992cd8bc6085a13ec5b104f94b2e28d80bf1bf946fe02680510ac541461d691bf074d06b69568215042606b482852c9a1121ea2963c0f101e600b2939c04f24e54b16436909ba1361e9a961c5a70c3145c610f8d8ea083103c2f5904110a245c2960c76520954afe0f983aaa57b07cc10952bb8b06164c23e52b9a022118c3ec52b7832a492295ac44501ea13ca959d07b04c54ac63288738a29f4ac419a914ea56339341a38e9ea55f44645e350dd8c32227c4348da121b94ab60f781a9042145de2f59176a5571d041aa481990321042954c27f05a1407635f901ca54f1804371878ea2c7166c2f98519017e185c44a889d0b8e214482484ab22c61562952c6e309a94a263989288a54713ac29e52a18332230294fc48509c546962cf91a4a51305ec4524887910e4a248ec529d84fe0e9a94dc76f07554a66374879ca52f07d41925213833206545ca516fa0561da43a1878d24261e3a8aec1ad22dd238e28984850866238a252c513090a4574252529581ee084a947c5f9251d026e0ba85a103d2026a949c52d0c59233e3d888ce9b1f03dc10a48cf919e18ac2c085831b1d233e2ea85d3119e21b2948c5b50a6a18ba883c5f30332441a947c5330c594a360828212910f067c443528b8ca21b92944c4c5108145d62f8840f22e9453e1998e48910f0f64443409b833e026c8a74fc594fa14fc7e25287a50e0a8c14b82af1bd14a1e9438dd5053a3c8a943c2930552374a942d23d0d52192c39c528380a61a0c84f44738b4a11ca940c1950136447a93fc76b0f1d49f602a908ca4f716f430c44738b3e16b457d446788e6119c2cb52798d2a1a4c2cb52778d061ce293ac851095548f633a923ca4b30a5c1518f789b53496419b8da8a4b349647b3525fa4ba497a938c73124e1412e8258616a4bb0cdc92e52738cfe0b2484f52718bd6229292fd25f1dc949be2cf87310be22292936c59f0be21cc439f88a4a4d71cf439f8caaa4d31d64933c4630c2d499639e873f15ad498e39e873f195949862d688691b421d6c2bb81bc8147028c13a525f86663ab292ec3491d3d357e69a83331abd496e2df85bd105949661998fc8a4af09fc1654287850e1972415c82b11d949562da862aa4a7424488c513b8e7e44ec88c52518a42186a927c5a5112948b69168476a49b05cc460523582e648d25e4c73d032a07a45e4504b91c2226a0c8d04b17a106360c880170319492e28c80bf112949260ba88c0a48f05d490ac19906fa23028acc37107f1421e3b492151b35206e3b4908720561e343c786d70cf64222400c19503d216840ba85f322b21564442888d20da200440d8202a2c71cac8b1524582f61cc41bb88a4a48705cc1c188c0a48305cc1ba88c0a47f013c06c523d8ce61e2a91dd1b509c948e62e88626a46f0e0c240523586ea06f2919d199113548c61aa883d0fdd48be0359136a45b012c846522b8816179a914c5eb0c2d489e1d4879ca10f1da484387a6a44b1be43d45223a0da4762910c595042d487e134802ca43b0f640f6889b20da453a90dcf2307ea3cba90cc841107e1314819c8e72065485e39e8758a42b1e3c33d902b22061e9a909c67b0e71484633d920f8d7e1972906c7750755475607691d509c5470e14583ac9f4303b41014e7b83da470a40cc86710311bce7d085531cf51bb637986ed0cb9) (q (ReplayFast.packedGroup 6 0x18449968b83265f0f7460b532d8c1e18441e783d1171d4cae02f9294a653017c13253278c1e182c3da4f9199b23e44615502b8c1a1844052902aa64b183430584c3027214f2815c12520554c8e0319294a643018c12f531f87b60f745bf530597fe2e041eb8c0aa5ef018c13152e38d22183430786bf0df5207e40f8262a52b1a3c13152298db619728efc0630d1a098a8d9c1e90bde07f28bacc1518221414606516f8bb2175c81d509b8b4a1872848c59b2451421e3058611046540ae0338106a03b00ec125462b8b6e18aa1adc19f07be48641ad4fd1806a3ff273ecfd11cfa0d1c7a04fd1866a0ccc72f4fc98b6e089c8164fc5886614142704fc3843e4a527e0c1050c753efe183822507ed336628b8cd89f2314042838cdc99b3142c28e8cd89edf18048d9447188e219dc025842c9daf16748ba40ad82be02b40164dd78b4618724cbc50b0dd2265c3cb856d0ae6185c8ef84de932f23a447587f7115e137c2b58616931b1ba44718741238d260e2d9808b030e0772496c5a30a3a412a40dcfd11f221c2c7e747a78d8619fc15f86e48e873c5c76b870b1e210a86353894282871cf4848400fa0561d0c3d7800f0f16206c15086450ed21e3c2ff8738801f003c300881b0542191432986e5205617544c185fb080e00ac49687470e861ebc3b487a721e242f437c8303207a0ff4194822502863f124c1c00f0c02206c15086530c8a1b9400785ff10360a8401587870baa24b481587430f5e43c44c1903d0651260e015801b0316101c7e48fc113063a0a007c00f10360a8481584070ca619142c087af22de158c4c683030dc9003e3b487af0c1e206c150840b2056161c2f386450f4e1b8c00789970746421a007c6e310360a8400d8645213e1b8c3b487af0c1e206c150840b2056161c2f3878d0036194c01580270c8a1d1c2ca90f11bae3dbc00783a726093dbe06c821f03f2003c1d34dd790360a84815802b125a1d0c8788121064a375a4bcc5a512f218726f5c8bf114125e697188a0903724b43d78769048e0904122897910363efc6f58dd7024137ae00c802501ba3dbc264878e903737ac147881a9bd7091412082430f5e0c241fe82cb024e0baa4bcc245048240ac39d85910b021ebc6f58fbf06120b2c1fe83f9045604d409e837108f2261489789789f7f04841228247074e1954120802900320094323892d2056161c2ca87af0ed2183c6eb8f6f0f1e1b9498f813b26093dbe00c80250c020382792c019004a03626f5c245048200640128247125a206c14780d91bad206e12282410032009440d82f702420b3416586e301b5206e1228247074e24b44b881211036091c49687af1f7d206e122824707360c0c7b742a1925a40ac3a387430f5e1da43d390f105420ff41fc8f25203a48f484d89930df2206c2ea85fb251237ac0a1853725ee29f47d18f591f860a8c191903d0241050e2c8858102854a2633e86810f1537ae3d782a107f20ff440d85fb0ed21e9c37c909b132640ac3a3923d0b2216046f5814388fa11dc0a1853ca08314448204deb8f5e1da484d899305420fe41fe881b0bf617a48158f250e7643c41b892fd26421cc49448deaa64330bc8978c1ca513167c94452fd8d4e2f8a881d1031e7e0abc70252459e7a0abc701510385460aa46f2501d8e8e1d0c93b878b0d7e405c9224f759eea0a4c1518f2a9eeb3ce414b8f749bff40746ff82a31bbd407615782a91e713c962ff910285430c0c1504de79bce0d4470a4deb961e2c5c58e837725f9264e30086dd0f1d0a86090909b20561d1c3a187af0ed21e9c14782a1203a264c18380de9baf375c14b82af1bd5375e792829d1bad264e3d782a10cfe264c98dd2d71e5e0abc6fa52d7853a0a5c6f25267853a0a5c6ee4def9bde0abc79442a1851e24b43d787690f4e43c43c7878b0d06499c16d85d325ae0a82933c30724cd426e81587af0ed2426a989d313053a0abc79653139be60a5c6f053098cfe1e2a981c0150046062a97ec5a50a2e49a24e6c9cd139e42227c6cf8d052e3d8a970c027003603824cbc2450d92265c14649f98d4e27e2922c67f25fa427a8b1d16305460aac7ab51639e660ac47cd4e078cfe427a4c1c5531305265e0139088925b40ac3a187af125a17fc4cb86470e7225ac120830d1b51265e8788e07132e0c3c1dd8b0e9f3b1f944534997932e24b42ff931320561d1c3a187af024225b480b878b0e721a0c18182cc9c0f0c3449688350bf617fc2f4902b0e7643c498d4bf5843608424cbc30d125a20d430085fb0bfe17a4815873b0f5e43c44c983fd07f24bdc1b883910436265c922830f17f22fd45878a4522c62fea4cbcbdf16fa2fac5ee91d907b24b847ce49938f5e1da416d87a6925b40ac2c087af0ed21e9c8b7878f0d7e24b41229103080e158c16d898da0561ebc1fe83f9039e381a496c30d074e40ac3d787690f4e1e3c35f858122de3df498185870b2a183c49691031c0e009c20585e703f2086c1fe82e1042924b6496902b0f5e1da43d3878f0d7e16048b78f7d25fa4c4c012824113262634371899693270c341d387af0ed21e3c98990f113261b8c3d7916f205616043b487a70f1e1afc7be92fd21e24c4c18683a713260904012892d132f036c18182ca9327264c1878996925b0c341d3902b0f5e1da43d3878f0d7e16048b78f7d2606) (ReplayFast.packedGroup 6 0x191432686a8a88b49e435454438e7e22962cf88a4a883069c1b647c1866a1f02a1fc36d06ce1d14193543d8d4e4402a1dd289084d50e639e876507ba446a91ec55d247950de029825aa86b19ec8c25433a4320f7c1aa519d8eb2232c8368821233a447aa18c52b22fd50be0b08326a85b4fe4564542b8e961d1480b542989d614daa13c5af03a645b49a8528b8da60bf40608e00888311042764cc38c864a2a656c6c3051912b6123831904dd12a625485bb09590f6666183dd07b232b2661ccc307be3262a12c7af27f9508e0b083aaa8430d74175541fa83e2b2c1be8c5aa83f0e0c1bb8ad6a83b1be46b6541b8b02160c1b55419832a1ffaa0bc19507061cf43ff47b18f62457aa0ac73f0e7a2ff2a01d4031561504e134836ca82306547d0540f8afa179aa06c67b0cfa15a2a05c30307ed502627f92f281eb03d40a74285850a0eb2a03c27f27d95016341825aa8070e0c5f55033900e40caa00cf7905463cba9ffc44509f14ff63b4878ea7f709fc17853f98e7a4f629d5c60d087a13b2176c27f05d913de9d584f727ef040c01653f58b4a17b4398917aa7e70d1c7574c93992601f453444d78b02135a8c7c3dd231d0a06179828105e14fc62d28619113e21a46d091aea3a711f48e9847aa7c317b428893e0a3ef1cfc8fb53ef80d602528bdc511081e45ec30b53ed874e4fae1ae82eca7d313d427c843d0a814f9e2f386c527cd417e307877520be0eb29f3c6f9092d4ac632092b0a7cb1cc42ac53e38f2210762d8841ca7c3115425653df8bda4b0a5ecc6d117b14f7646f81dca7b70e041c28ac0a7b3065452053d78d4e47fa3dbc5b50a521eda82ec3d711c215bc82e51b5890a03b410191b509c143d687a875aa7ab0bec09053cf832a1cf49e793cda0da20849e653d383da0f3c1f453d1864e0dba9e7c3850b5a232c3f78759069648da470c73d07ae0fb41f488530b9223829e6c3d7279746342e4911e879b0f441e69396a7930f3c0ca9343204e09da0bfc5ad02fd45063d69140a78f121421993a4a78b3cec14b8f76a78710242a48596a7831b4c38953bf8c1e151c2ff876920054ef606580d10059451e2d98185228d4eee16f87aaa77303cc13493b4a76f0b5c1b64e039c06154c6da41678342059a79acf3505623e7a7ecc1a500f12f562bf8bd49f9b3f6474585531f994ed62208078a703023c9c69380a76711fc23c86772119434e2cf90d2950b146c28b850115094ec62a185f10fd125264a4894b005924e649d893900594ebe3538b148d6f1adc22c47578eae15b43ae53ad8dd21e7443f929ea75703fc24a53a9834a02240ee53a781f6462e295918aa74b1cf43b286e923794e8e3b4886d258a16047be53a18b6a14a4314539f835e08529cec6071042223c2e1918ca73714b4314857f0b0613cc2f1820e8cab193c12182450caa1bec17653698d4e2ab24e6c74913993e4e2f7923290373e4c40d5235833248d2865c5a3219545962d29164a157168c85551858d864da2136c24304d942be33a90aea21b16b488647c38b5a46122a2c5450f85056e2a2815a8fcf10143f3443b880a10ea9ccc69121794c762fc931c97eb068c5fa424f8092420211cc239049d33a60d18ce8a6a316bc9a853158b6e4c52467c223119d2c2e2d88b0aa72f1d941e8918ca72b1ba42e2879a99d3086c6ca44ed8a8e33a2232c5050866137a058c5e7016213b2036c06d08ca1122435c519095a21ac848539383e618443b786010bcd4e460f9820e9f8b12147e248c7918e0f941f38eca9fd7101c204864d0c8a16c47f5538f860e0fda9c6c64d0c8a1aaa892c407081644929c5c5af0bee23129c4c40b081214b407d84f2a70f101c204864d0c8a16d429a8feb8d5611da7f4cfe91f461c047f553858bca1e3a9c1c6a712394e0620384090b7211f2933d2bb209937be9338deea6ff0c0c1fc537d87ba1e649bdc57704094de618483fea6ef092415893129daf145476b53758ede1e3a9b9c60f0a9210249b6c74926d94dc63b785e6a3d70f748f552758bda13fc2429275212121ae43588a0a6df16e423c536d834e165a9b5c1af06d94da615d86e4a6cf27b420789eea46f0e1496e512b8e7a48da252c4330bea16ac20781750aae44ac442887b09494d462fb8562a4a716dc86d50098fb2209e41391189ab301249a84d3d8b7a17248044d2b8b5a494c8864d279a560a4c1518d269a5734ac14b8d3c9a6334c415182b11ab134c669582ab1a61095e028867d04ad355615181209a5b35546965365a64e1e3268bc2971aa5342668b82b11a114d8e1238245075d0d6e3a0835a9a1b34341518d08a0c308ec8305361826e0c2a917c137245d4d7e03580909aab0a8c6aa535d82421ed49adcd5d054634d29acc8b907d94d5e122828d0ca600b29aac01901c14d4e993878ea6a3427c33f8790a69f04ec119533fa67e09429a6cd53053233f267dc71d062933d69a58cfb054633d29a5c2af055234aa9a4c2a502414d1e1548120a68b41ec12f534383da447a820c5a920814d06024909ea67f1f5440b533d8c921b9299dc4cd01b54ce623a8094a66f287c5128a3124b628ba136c64d04da00b290fc69704e10a06140921ea66b1ed43c646b98d7209e2999c86f21fd05fe0ca817ea663011c04a532da4b62c028b4c74122d14c8e83d9322a60b183c30893050c1e))))) (q (q (q (ReplayFast.packedGroup 6 0x260c2768441226210c401693bf164e52d45a64b27969e17b430c889b10f644448ed49b598020edc58a4033806617ec82c89b5006617ec82c81950b5a0e145938b3f233a4f349e7872b0fde2cbc803881502d2074c63d4b3f98fe0f045b44b278f5a473a579c38f1de9251e86d8581228124d639581d28fa707a40b99280806700cc3e98ac907822a62498c73523cd1f4e1c287d300660e141ca83e71d960c14a698b37077e2c9a420c3c3133d1c661d983b7166d00ce01987188fa70e547744719872a231c1828aa50ddf0efc09040ef870216941e98315066e2102043c08703624ee2019c7d30e3200cc1c287b5169500ce2d2876f072e00cc96193df105e403430e85bf167e1bbc5a2850b01dd1bbe27d8feb0a161bbc8dc87ab16822d0c2c8916a8ddf2c2c37c86ef0dea2dac4a380618cba1cd45e64033870a16940ca889f10d2368480381691db600cc926924917d100ce2d28385113e21a46d0900702d23b6c1cb8af30ede042458d817712622ca449a91b90dce1be4599850b00662cc429894928067142c2d28195113e36840e09007113621ec8ed929f00c200ca76dc76f161617fc2d88ced0ac61cac39a84070eb21cec3d5884918a3091c12283a696a70c1476d47c1905e40345bc40efa9162dc2019c0ef00651c661c281950f820ecc9e483b5076e1c649e9807b164241b417b89b711364f7c59847c1a93e0e140ca87c118d249345a947c18ed20e140ca85a528fa49343e0893d127e2cec8dc86f9169e142c30e91b1113e2d446d08b0b0bfe16c4803884902d23142a3ec769032a2cac4d689b1202a2304924947d02d231948dc8b0b0bfe16c44248c518e6a33b25a5c3951de92cfe8078af3100d2c8e39a94a095e70e143e09482936f14c4a4d47d38fa631f41e08b668fa71f4c4dacac107822a423e9d3db032a527c3e98b69249a31fa3e9caf327b62d2c3b7819502122c8c0f4882f249a4054460889b113e26d44db83d302d605c48368da118a2080c0e091b90df2017463c80ef0fa52c8e57993db16961dbc59787c1167e1d243d58b230c3a142c37c8b6296471d243b787ab0dce2cbc0ca86091136227c836887b1b42070403d86f916c6142ca6a83bf16460c1406a88450291535629b9492969706545a583b7249a317a5a5cb2f07662d2aa69c3c302412bce2d285ad15e553460fd8dd0a99f21a48fb54cda56a225aa5ac4912969532e078814ea9931d246b6836f05ca0ec2a63c28905e9531633e867b1189530e8ec8bfea983476c5ac54bf809a062aa5ec883101a080aa5dc3bd0241369e2938da6a9730df45f851c9890a4722a5bc423099d40a60ca9029040552d62988417099d52ce033802ca4f70dec5874899817e103c44c518da4f6463231ec63d099d52c625e842887d30f4c0cf83e8a95f14cc18854ad907e52ae1aa94a9861a4a728cdd19b005921c64388206a94f19140165483832a520aa52c16924c147ae0f691ea97a71a9c5e9427784ee201aa51d1bf01b5016620f88df237e4b9c02c51bb89fa46eaa50c8492371527e2d283d70e7a06549e68d3d291b226ca46882ca93b105c23d549b81aa0542a4cc5250c51525e29a8310a92b16dc3145493872a3baaa48c4212715523e1f3871490831cfc0cf8355108222bc262948e862b0c5446588d520da22bca47d00f291b16fc30c52698b4a49a28d6c56f235913a63078749034e35b42748596a9171be48dc5489870a401aa43c6a70b5221a422c857321a1222e289888aa90b09fc2e954838e7e0f4c13b54818b521a9ca1c547fa4123342a3ec3cf07a63132a3dc6a7183951e663a8377194551de3538c0c8f9b0f5c3e64a6b94ba0ddc535488b8be2103c353888aa8eb06942205465a8ca179aa39c57504091f3639e88e10ade1f32a38c19f11c1450e3a59142a8df183421e854b0e8a165aa36c8df03c151ae3a48d6ca8c719f4213488b8b52222a9d9c0e528c51ede21e852b27651a0621e85290b6a1edc23b86810eba1e42a34c4830fd150e639e83dd0eca50e48c688e710d20d0c3aa546785f64f02812c513204905b60b68aec90f3146c0608879283151762da85290c4d47d639e93971482239c2b791f4a21f1a14a2e842a91171554445904920b6233488747cd8f9a1d62a32c77520be0eb4366c6cd092d05b6207816ca8c70bdc0a454618d4e44320e9c5af03a5517e2da843d0a5211e2866c4092199517633e82cc90f3047c3f28878a8b71dbc1d6903d05161b92a2ac7df023d509e2d791bf284d48b66d29454a39f3bd48b0838e8f6f14a421e85b5245a1eda3aec67d0ce611da22cc86910de1d748e78458a33b0e142d6873d07ae467227bc43d09ed506628d80c10da612aa837c0e50dce40e2438d06f023d05b677f816d1e0d05fe0bf88710fe946d630491b48ae315c43f451b5890a03b428191b5040615c496ec7e91009404629692b48e3b14b418843158e7e0dec3ac4277870a21a46d0883f221a404491b827706aa0d6438e8159062941de3ea8080862b0c5483b90608f830f4c3e052318e6e33b23e0c73f032a1f041a5833724624b723e0c73f032a40443e09418a8b31cdc36f8790a79741b441093caa8af14ac81b54558f1e1e3439a9016917b1d5c45e8710a8a715c48235451809e5012a27c3471ea151361338270a897177c2cb54498c9a195c3a693c2a88f) (ReplayFast.packedGroup 6 0x1c6638c87b50b4a00cc1c68b131dea51e47c98bf08e3300cc607816d034e43b41b88b0b0bfe2da412d85a5006617b43da86191d5e227c4348be106921d6439e8c168573238c019816d0572023c60642b9857200cc60742b98bda16940b6803305720e340ed81691182303487681a1162607a438c818f009a014c28b8b4f112923060b682b9071a076c0b485ed0b4a00cc0c38c0d1616096c38c8b130c32227425091b301722d3a38cc5a50066230215cc5ed0b4a1da40b68033034e0ae460685b917ae05a438c8983031e013402984410c32227425091b3169f030c5a7471982da16e45eb81690066145c220871922ca2f8238ccc71077632d2220c51702da16e45eb8169006611048b28b2c888300cc5ad42b982da1c6422082b88e3305b40d385b317ae05a430787490a8e165c21885ed0b4a1da40198c0d22622f6c30c889b113a21ec25091b30172030c090871918de0eec6594719890a0c1438c4bdb8bda169428b861724ae226a5e5cc9d1f262d5a574c58123c12b9e44b919a91c700cc60a48c18c32226c83694c300662fc23c4c6e3024105b6a47816d0c024bbc019878920b214cc81683110afe06344608c1302ea22047288507228a31ba460cc6b198a22060ca88808f1300cc3c4844b23ea0e545e548818706442a3c4c78925de00cc0c691f5072a393c0b9817518e11e26977819502da00cc3c4853104fa05a4a3991f5226a230406a949318e51e8e00c802903111e260ca8cc7248631aa0b6c03327be17ec82c949f15d22b9c28986a70f122bbc3d18aeb0a5a0c440b647a38e7a16a43538513090a10cc37488e3110246f443e86d10ebe21a45ed47898bf6416457386a70a261da43d690db25f618b42c08aed0a5a1e8c4458aeb0dce1cac24284330f121b44440549f8066303c01993df0bf641644a38c0d032a18242d686b1293e144c353852d1e0d026e1ef809aa93f305c608873d2791526e0198c0ca9270f14090548f80662aaa9efc03327be2aaaa41c7b50f1d51f680180e0a8e70e549118ef4a7bf4bbc01993d3832a30549218be0a793144c47186e9090a10cc43e91bd0b8615e29dccced0ad216c434253b38bd605dc39893f0a6e719f484652ef80662c4a92bc87b23721b9c37c94c0a4472aac8fac38317c14636764829f1e31235e39f837b11ad408609282ca8abb157442f90210f114446300902e983303540a44bfd888e01e2159c2b31da92c9e28e861c8ddb232c59388d4806700cc2258bfd0d621bb435383c307d64442376c0330d4e1bb4019844b0d622ff48c691da8ddb1bb45fe91f51831235e80c88d721a147d692987c0a20b0edc5ef46ed97fa20bc019844b0d6207a42d486a707861bb488251db87822fb28b6c56322da33b25fec03318322ff48ed91f507022c328fac6130ede112c35893af1e2a44bc28e87b50e76375c4508ef90f5622fc373948ea3b72c742fd8fc90b6e494c3148b1f09f614b458b92091631441644d889f20da21a48828204a39f422c16a511b8e7a446a376c12107ce1bb28c8c053210146361eb8ef8a2232d4c7694c2188961ed45e94c198066112c1ca831517971ac45e54bfd8066112c35893af16220f3c77c431587020e145524033862a17ec01985b70c5214b427d905924a63f2458a81e91842306c60c873d07ae1ba43ce88e911d61fdc2629473208d2d2e1e089c286771f0458e4315862a0cec3e0c3c117d513be0cf873f07a640641e18807295a048219dcb1d062b13bc0198315067620bc44d906d0f822ff4417889b20da2d2c0f485a50b72023c1d08207040a0bdc0728193029e05240ee84fb01723b2e0b4889497fb40641eb8bfc96a70c1409047c1905e2274250889b20da2d2c0f485b9011e069c0ee816923660f0c05c81210f6a3b2c1f38b528e6716943e08b3916f222742f5873123210cee3da8efd07ae2c7a18ac03309de0c54399833b105e226c8368feba0323b6e1e08bdc969720bc44d906d03d20dc4876819316953b2e1d093b3040d3366182827f05d50cee01984ef062a1ccc66c833b161d33662778033062a1ccc1c64b698b72061c02c47338b72023c3b781a703ba05a42208983031e0134029873307862d3e5a681208e671694586873316352d3618292569307057c0b094c88883069c3a484e91ada16e49b9860f0ede151c58585ff09da11044c1843f112e1b14a64831b0cb92c9e41088af231926d62c0836a8ddb0c1476944ef962a0f045f144e9848e090c1b742b98e9235b42a381a70c1e16cc2cb84ef03ba05a49b989830bfe1dbc274814b029e02e49df80e1058e0ae43c883ad074e079c4da87350e6e091c3768cd8936b1ac42d28895275e3c1a274c5b30a8e13a429b47198292054407284fb09c10c5618a871918110c5601989b5164e2cfc1db8b4d0b4a2da42f585ed062a0e045a74b698c32224444d9223168d2d360d390ed06e20edc5a685eb0bda2d3e1d98b39166a2cc497791f4969b22441d98b38967f2f7c1e08b10862b169459f85eb0bde17b459a8b2916624bbc18a4b3f8c32226c83691d9076e2ca2593cb2716770edc1d98b0c964f00cc5938b3f01de0f0459d4b3f80662c9c59f4b4b87ca081259fcc4d165620e680c8839105d2c9e2d285b9011e069c0ee816917be0f04593873316a12c9e49e85b926e61d240d387690c1e023c2a385ff228e)) (q (ReplayFast.packedGroup 6 0x4f72191c723064551e60d1917080630174018810b010151ce331906110c31044430881c9bc307540484dd59bc23752a32c1f30eea183ca3253ff8ade15d422e4fbd8b5615d40da845c80b316c402c46cb8d960a327a8cf511e8a0cfc7de4f5186560ccc7a8493590f6208427140c582d224d201cc03903f603129cdc06b012d378615182b1055e38026eacde105560ad46ea4de19e760aa46f0537b9d5a39242a98ea2a5eb099c90250fd8ed217ec3d6878c86b31d041ac4bdb90f641b45ed4b7b8bda146430d4573a1fa2dea272c15f0311138e27284e30ae6467a43fc0f9273608842e885d509e6164c10745bb871243b2273c50d0ad6226c9bd85ba8413082410385750aee171c2e484e710fe1e7a8fdc4850a0603b42fa80bf03d2080c97a8805101221443f191faa7ef068c10e8214a7cb005c00983250c9609c29efc45508213a2615f8e069cbf3a241a48e5ea7af05d494053cb832a490a9cac5ef10ed445e2f786189b1307b41e7820699a73624a504ccb83da1d9488b861c997f32fc1ee83cf19a532fe65983d7197d32e63748cb88ad721ec8368cca8833202420c87f70ad613922ddc61b0c3a16ec9ca539b84424e6a0b3c1f502cd479e3a291e6a75316e49d451ff8b5247fa422c605108943762d390dca23b0df488e52098a024822425c11310954c362a3930ca35f16b48d744a58a0212929e0c48f0d9d47162188573238a13e28e7d1cf09a94df60f6882120da1d949be51cb833e472a9cac56f25e94dee2df861aa5eb03b4a5e84e2999303b4286861b11361eac836887b0dce3322938d19924e1459e2869166a5df41b4410879b0f3a17249bd52c385a2430c16552719136186a92bca5100fa3072915c27f060a0b42256c31b0959480e2a6854b064947d63ce8573272947ce14480b6a3c340fc1708cc4a3bb12349ff51d7a07e31ba8eac8af098a4b0c2df911e905b169c0ca83df0e8248cc69e85bf1059472e3a0882ca2cf21ec83680ed0412081c2ba9166a05b169481651c78e9213a4a5046ed8b4a1bb28d0c381070a2b2a8cdc2a31ebd453669e81950b4a1cf49e5948ca28b164c1b64c9d8b724aec0f043cb8b4a3272077c0ef079544a62c1836ea2170dec1e983eca1f3142c64250e78a9248aa85ac5210c3942b62a5873882cf0c640b350ab8112413a829c0fb0a4e410e24684f4903f1b8c3c848038e6247da1e5c37b0b4a067c1e988b907da1cfc17d83cb0c3218742df870f1006403a1e5c73f033e226c44f906d107a21a48ec820906b21d6c1e580630d1a207c426502d8bd64f9277ac4d109a6157c8e54eed8c1a43e2211c4230ac5345607691d69a2706043c84cef8b4a1a9c593851d113e52948294cd5898612e427840ff81fe4fda664ccc90a1a4752665c0ed1995333e17e93c0999b01f48564ccba3aa33262ba84e4998f0bf438b4cc5891a148c8f74c9d8706401a636c50d0bda185c44d906d10f630862428bdb81da4772220c20323aa16fc43d889b22991066404906d0fee226c97a42b988321332019c03302da0ae47e4844118292d5e3988bd121ce1d5a220cc6d08811c660b48b5e88b30f145f0444182da0ae47e48033182a116422580330d621a9c2208b13071a16a42f786191dda227c4348be106861c62220c03308b21a9c22586b10b520ae4300816d1f92069c5ed84fb16ae17bc30b8c211a2a344c44f8749193a16a42d98cef08812d5e15c8bdb0a4e13ec22c860102da00cc5ab8c9d98262f84398909122ca227c0b4886903b60dc48554b57834e16cc0f1837116b2521c43e889f0c2a16ec5ab846497b71164353844b0d622f6a636c07b057211642d4844b00664bbc35886a70bde186444f886f0a3a3c1c87f852718212f6e28e8f0697974eec1b64b5f8bde410c8d94b578dce1ba45af876923712d3e1348fd88ab3480c2ac445982da0ae47e48033182a11640198b13182623060c88be0912b1b8ca5d4459857200cc22c8531181911660b685b30572526c0478bcd082e44a215cc16d0066182422c88c1057216a444a8ccd199617ec2db92530c52150c66784fb0a5a1cf466484330dd24f5c8d04895857223040b68033169e17ec2db92530c5213ec2968b57112a51fc66b4b57982e48246374b4f8572230422c803318e6335444ac73111150ae601982b90bf622524c1c589034a42d2460c0331182303a471c3bb19712306019816d08b216cc4608c15062214b427d88e324123042471c8e30066305a221c4430b2d238e0b6803308b2494c60a48c1806617fc15c8895a0b2303222cc45900662f8444a8ccb16ae06460c8900c912b00cc30982b908b22f849fa8c1288b3184c15c85a502da00cc2ff845911822d5c2f788950c31230622c816d0bfe184c15c85a5006614442f68617112b227c43485b3089616945f087190e562314676908b00aa10ac3218fff24bd1c668fb8bf088b300cc0b68613057230842ff85b3034e151c2d2860f0e92165c21886a708b22d5c2f78619113e147422044598b4a14442f68617113e110643785b308b247cc22e43a98dd2471c82342b980660ae460a420b8752082a15cc2b900661694a4d87190882225238cc71902da16e404785a50066069c87681dd06e205a42208ccf18da332c39e9270888305b438c808f0b4a00cc2f684410c322f8444e904917a2304a44acbcb199d) (ReplayFast.packedGroup 6 0x164c2c2927908d21ab2270c4850ae61382a0ac73d0f394f9e1c0873d0e6222929d6c7ad27454e7694382cb0241217642e8618a6db1cc41c188a482a741e436181530519042e08581baa65305a40e9532383d20fa2989c0a701b54bce2a58326a4fb01ac998526fa7aa048417e8a4880ff219c3eb807ea4db183c9b6526b9d3a3ae414c8dc085df090c12282ee930706844c147a18c1e1e849f350d38e7a434a92fc0df0c02400a91ec7692479397e72f834b289d3d061a48f40a4bb0cdc7a8525781120234142c02d112e0a122b5c50f0ad5488610c8d9283af1804371902e8393075c0e48596a0f700d4994907b1ff9461e39e846286d30fc41b451478bf2526289fc2d907ed43b61be90d0a1af06bc10d8bf507ee0854a4d82dd0b020db2846c1f3207941d639590fca09b0694044904c9fc306641be81bc9997332c9be889a9fbb48843d54fd991be45b2778c0cf01ae00b2775c1af1c5f084483a821689eb0fdc7ec8ea105620a5c1578eef1d7a370c16c8e2f05b60c1c77880df08de130c25c80451dd613d46bd811309b6293a7eccfdd1c9e07ec6e1804f1fb13f760298fd9a13e19fc777829f056a3af46e1830708dd1eee3dd82729e8f50342b48ced099216c48e04e559e8e393c1a18e549e8f0d041a58ef29e8b495c5574efb8cee10b275fc49d08a61042317c5b70c5d058e358867502c61c8c35592790b621ce21cec28f0dc901d61cc839d1d7d0036006827100ea165a741d32304a13a0600e8015012939a6734834706920ccc7404e699cd20cd41a58f449cd3397419b8e669ba74c4c15a829f1ba52f3e022846e970f19941284b6d9fba3bec3128fe096d714d42da8626968f089c3154b438b562f3a5a0c5b9219a00b40448478936f03b42b59454930b08a4315497f90f641b40f48c2090ff14b443f497b811e16e42fe841704fa14c45b48479030a4334066918692df1d04a1947bd8536435a136c26d1cd20cd47a3426d868e0ccc741420f887e11f207ac49309f100a6014929d041d00a61078fbf27020e2401480f5044a023c2dc87bd12de07740d083250c86192c136908b169925be11280f500524e043de820f02c2063c0298b4c8f7b03443de897a841f083c4b743a98a020ea24bdc08f0b724ea40ee81a1277925be98a8875963a1ede5f583bb18111cce0af81f88d8f226c130c6e91269083e2d28225011e0c244db80f500524e0410781a503424ef44b581510a5613ec0a480e5034e068c0c986171136227443d904904c21b1c8f48bd116f91b1e58080e5044a1b1c5a18b41253e1ba40078b468d8f1cfc43a93ac84c32e2ca528b1a841f089404783090b72077410780d100a60b542dc808f044a43b41c4820f03ba0c24068815109f605a41b880f5136e09842f787330d46003c3634733811e16e411281dd041e015423e843f0b2243b41c4805301a2005c9c08029202e1dac1848b4d06420ff43c0872884c30dc41c48b0f161a2c6c9368b16841f083c112808f061226dc2dc80f50f6e07740b490ed071245c41b88309136e1ccc3ca826112de25ec58742618a2e09824bdc97b16da4594598497b87be067c39e85a50f2a4bcc44d8821273a2c649d684dd0f391cce0078732841f45c4007820f0c7e08948768389011e16e40ee80f5031e007c13885ef0c820c244db87b702d20dc42d2896f03d22d7c30c80b91136227c0a4906d10d21bec0728203033e46b41768bdd0e620eec603496fa82a2e2c5c3926f16f91b1e7a186151e86459493542618a162daa107c22521da0e241b8808f0b72077407a8309136e49f4107843f08fa11e435184fb0d8e49e4307826112d717ac2f68c228d8f15340c74261a82a3d0a107c22521da023c2dc81dd01ea063c0b0815f0a9a008c12d8309136e49f43db8169270200a436380b904c20b346d290170d5611ec23e84fb025616442c5820f12d50986112808f061226dc2dc81dd01ea49f40c780230a9a057c0b086c70f6e02e4112808f061226dc2dc81dd01ea49f40b490ed270200a4355847b08fa13ec09585910b16083c6d2826112d70e241b886510e52125c39585e70bd225ac2d292690e7e2d7c5bf496b961e510c58d46c784b608940478309136e16e407a87b7270200a416a92c30d561b0c23e84970cba16442c5876b0e521e1c2f3402981ea08940478309136e16e4323864f003200a4846826d031e0772136c08f0d564aea07ac0f5044a525c4c280f50482193c3238247044a023c18489b70b7209b41b883890d5644fc4bf896b12de25ec280873f0bda4974934426d8482193c3238247209a076c35592bb0d8e497c4b540f5a70208940479147061226dca5080d101964ef486693a9161617fca4f86c7011e089418493bd01ea034406590cd258e3f641368da50f221e3436c82c10f5e1bec1784f438b4a3d0a07ac52b01e946ce2f791b30942227430d51e983d216942f791e8a94b16948bc54a1811e08941848149228e17fc5b492c6a75b16940cf93ad22f22c7a9d6c5a507be3e4c58c93ad162d527e04785b908f211f409586ab0d2e3f6282cc22120b13e767ce811e84eb09d48549098a187430c16890808c2b1cf439f8c5a88c71694353861508c61d52a4dc1e303be019c02380aca91f0904a53825a8cf319e412d548d8a9a151c0c7504181824102a3fc1a3043608529eec5b3030e))) (q (q (ReplayFast.packedGroup 6 0x244a749c17502e627024afc925140640540ca895f249227cc1b8938e9d1f40540ca895f87ca4922220c0d50dc648aa20cc19501da143420c84408c2f1dd4a42951e81274a944c080930c2e142c4af889b2135257e410875f001e253a30bd2a5001e260404985ef0b4a142c30b889b10421d7c4c4495d8b72101c204938d08ed1d7e3b291aa894b538417482148127261c4c092a501264c5425286530c9a1d7c37d895d14061ecc39e86e927b23c74111895e92bb4a9448fd3152a651d7e952839722011296a9989208127550c9528981094a024a2a8c6251d1d12960f5801b0a9e00acaa1818b254a0e5c4c086530c9a1ecc88086fb094a15442da903108b6247ca9c895c8aa3511c2a88175124a4e0c7f645519d263a5c35386e913f512961cb91010036153c015818b0aa2121428085710ebe129449251018bf6182c467952e8ebf17ec30583970b6a4e1c22d95012a821d7c3b493b11249024e00d854f0056062c2a8860b072e24242fd87b30126251488085b5270e116c4789529124e54043af91b4a203101ca23894305424402049c90900360084818944712860a842838fef0a66024c4784551880e17c42f989450f6640c4a2382a11d2615447f25543a62a4a922b8c6050eca15c2aa0d52f12c954fe2d8953d8bfe101c00d802b0312158aa9dc0bd1b9d54e64a28bc913fd3dce7b982a31e5154de3da91549fef02e47fb553585fe0fb26c7c2190346363aa75ca0522f653aa952c977076e24aa7fcc5b924d93fde203840b13aa4a944ca4fed8dd23fda789cff91fda18947895533880e006c015818926a1024e049807d1b593c460d194489c6b3c4471a86e92a6303b4483552f8ed25402a96c549081216cc936552b844252ba9bbd35125064e2a8bdc4070036102c01385f90a5e133c26686e301b13d462cd917a9dbf01d476f4dd3a6ee374a7a0cf511e820d0c7a8552983da07ac4934daf81da36ba9d8c48503da18142f893b1236a201473d8906894b253c50184a513f546d60ca91b4aa4f0f44a92c7650dd21e6aa91c76f2a3d54862d98562aa3f18440f990e6a9e71dbc203801b0cae00ac32287b30f1a06249a88738a9e353c4a79539f843e4e7aa8ec5dd0bae165aa8dcf9d0c2d4e162ea9384909f1efc42755198bfe2312a8bc5f90c4d117e0ca845eaa2b04f406f55138bf6189aa88c4830dce4fa28aac6e91e3908ee11d868f0f9107c610f861101ee50cc7e19171060e45542ef81f10b06165400686490d360a341785155843e03dca198fc3060e0bac17981f122a949060cc924090570f6c3a0882b22315396353911aa7fb1a3413a52f5a5ea116a8fac7ad27f920a617f83d523ea20a22aec7690ab9171621985070dd217148cb505b80fa1a9c28f90d111a6235482d817d29c9543e18c83aaaa1b02fc61e550b8d4e3c42421c5e3099920ae4158199061e210a1b5c74506360daaa84c3891f7d541e1c491f0a6470dec9914bcb8e922f2a1acc19f24320d62104c50f041147d6410887b0dd2143c8fa44e181da0bfc8fd857509c108261eb8208a74b21cc25545718dd2465c9d2857111c90826374880901da08229ebc3d727ad4bd62c19170a47706548fd50b988661ba4076923b1f411fee0f487fb21f542862d590a0930b17e44c24daf817e36ba22fc5ab00fa117a35bc38527ad13f685c92f48763167420784fd08661ada0f2c1e5076154163918ffe8ff31dac3fc8cc292d325a476e48ab91562052356c0370d594f5e0f485a127ad540e2d39234aa03009c01581f921cd1abe32586aea9ff05dc81654fda60242943c548938b622314676841f11254a4e1159292a18b429402b90808c5f089c3174ebf80a2431203fc05d006e19a42298ebf022601faa7dc5b3118953e609b80dea9ef011409b91f899f70a7c67d4633808218caa7ac28f20fd33ee67d8e9b051e1b44985829499f71b44a78415982b233ea13dc0a504f5219e43387d701050a5614a8dbf053e372aa79ce9b053e3aa2a78c2b1052e3b1aa77c29d055e3a6aa76c29d1d890a5615a829d1d8d0a4614a8dbf052236f214ac2a5052a3a6a5a1c28f01bd05fe0ca85ad070a1a9c28f807d02fe2d0a5b7cb6f29d70f0464154e9817a3842a73c227006553969ff8b42915b03f445654e384421fb288ec199223923b61eb92ee9013203447688090fee03b4271c6e909c548e62da8529247247ba974c3d725de20a202bc05725d1538641b85e523714e7e07b939ea33f08dca4d823288cb467c23254df8bde02f4a6ec2f92885536e30086e326e953660ba855682db08c40b654d787ae405293ac0c324e9065e02e81970375535618494c9843e0fdaa61c1f30bcd53061118d950b06116aa5ec0450126007406d54b5881a46a2a56c5f90a4a133aa53c5f302ea07f2a52c7b30c5952860b083a688b7088c80941b988b605a40dc81bb0ea63ef2a4fc5ff0bcd481e8369206a937068c8ca4c218a063082a4cc3a7075a525e0fa9096a8ab1b8c954544f84fe18d2a21cf9d0c351fee4bf87faa86f06541c288e0a86703dc95e53df860e0ff2298c53104fa25ec27245318bc61754298841b01a6133a244c6010dc61222952c601254941c634194369c33091c12183668d5b198c9ef463583e61dd41d645738ae63d6c1618e188ae70b1c1628ddc84e7427484790710c6a09ca234c58b0afe) (ReplayFast.packedGroup 6 0xc1c479423f8bde0fdc1788371074649a47a18ee30cc208fc19b87c910760c4a240c981019214e410c88410ca6193437d892b140a142c240830707ee0dc443c80e523d215dc0ca912f124a4e044fd487985e209fc4d083c51395120650285a513021204064484184322604329864d0bf6210437d887911de25044a787b322a923be29c80c903fe2604013802111de4c544f986e90066041c47f80ed1c7123be2fd801b005654cc0c594f313e6246c4f786e902ea394a467c37d21e521e6064898110f20f8c4a78033041223c243cc0c907c6194c32686fb0c2607fc4c0801b004e0084019810710f216d48bd862901b613ec46789071b5e53aa467c6e907ae2db243cc3e30066511c71a86a713f6082448048418432251a30bd29d024113fe27f894c8bd32d2c4a644ff93b21cfc0cf83d320320dec40383c3107e52ac4cf421984320be617c8976862f54b44d98bd113dd0be649583c112d9086629c80c91302194c326800f0df6086427f85a5062e17a4285861d113641b443d82f88bd3142c3748ff3027a04cc0a393fb1c4e4d1c7db4317819213fc007894f062e089449281952486272a18bc4ff0b4a0324007894f222e226c43d906d062e26022a8c0bd023d13fe10c86530c9a14e400786fb0ede032427f8a050bf64c54115894f0f1a54cc49289070e56200450144ff819207fc4c0801b0056009c01086e909fe4c541159533020e062c7238e9701da23bc478817514a113fe29c89810dd2101c7f380c903fe009c010894d09fe041c098812702663edc7138ff3093e0aa44fe94db133d13fe72380ed120a0c1c178827f0957267c1e289c284331ecc4c386530c9a003c37d80c91302169410c890d044a1206285861d113641b443d831793120be62858d1511e508662d2800f0366065410c953f05f2445c921889b10f620844e585c513710be6a2386050542253c4a186e90e7a10cc43e8d670af1086600d802b004e008410c894f129244ac4b64219832a490c4b640c985f2024c18b8919127e08644f3953313ca05d400d802b031626044a880c913d2194c32686fb0dd2394c11085510a1e23f2064c93f1232233c4ef83850f5a54cc3b480c913ca273c83a9106862f086427f8951062e086417c84ff1246254400d802b0902062c4a68a0102ea185c4ec837d03e6548c2f4840b0a924e4c4fe85ad13023f8488387f10e5621447e189050a0612aa30bc4811402102c2a4939313fa253400d8657004e19143f6821f13861ce448280db0e6202fc6dd44ff92a207cc74942f992a218440d184ff05f2185c2db91232891185e10c895109fe33a418bc9f1129a423442042f992a213fc67481a3043226049108317232a24144f880e50c2e267c17c87752a3e17a42058549272627f4242887889ff254410c809313ce16dc10e90db0bf6260404989e90dd2194c32686fb262a277c10e840712be13fc49f935113ca26c42f9817b27cd257e0d1821d042113fe27f89e1288e542a43ec87d11ce171227fd059225a23f48a4895f1b9908664a8821909fe33a429c494b831215a2497cdd5024113fe29c81f31f8624bc29c81f31302006c20586570a9200ac013864509024e4c3b7952312d6036c27f83ab075a0c9431d80e5211a0b64090909f1baa1e144a58a510e6223da4a5c94b018202f44a2494ba5d6510a27fc50d09fe240a255c01b004e036c4c08485017e12ac368878b0a7a44546db83f302ea382c1be89d6925f14e4240890d125e252c2f789c102e64fc2497c5a5123a4ecc49b491d82ea45da487c5d50bca4cd210cc951043214e6049897284330864240c5ff2a450866a91890f0b0607cc3098981081615249c9821913da27bc81e8e2f244204842dc88ff208227aa10cc40b0a924e4c487891d130224bc10c8945078642344cd42198e7a160c2d28981003600ac013802109fe502444d887b0a72265431d80e51f8a120431d80e50fda07cc3098eeb0b7208644be94df120126560f98613003600ac0138021127240f46ca82171c5e265410c80e529be23ea29cc98109fe102c2a493930b0616040f986130c2210241bd83d51b2a38bc0e482190b7214e47e5497d83e640f44cc492f881615249c985a512f9243e48e85a5130224bc487897d940627fca04889d2092253c5e889ca921f24bc48e89810e7a17a400d802b004e00844be890f0903252449b83810901243e4be81f3121e40f41e1899c921f20bc44e904917a226ec417889d20922f4444f8da103e613fc487863b01ca40f480593071322537447b490f83e61844a2481930346274c81e83c3121d25f62d289ed128227bca04889d20922f444d9492f881615249c945958b2a38ba48ec40b0a924e4c4be87752a3e17fc0f985a5130213fca04889f1142368445f891d0c7646547ee819303461b9c30b89f71fda274c4a09467125d3fb64f79467133927de48d9467121d274e0ba91cd246e274248ec9810b4a502445387e5113e368444d887b09fe1dd4a8f85ff081615249c9861301ca3f1494f86e71ada46e42c085951b2a3fb44f589f71286274c8e6901b123a48844804fed880e10247f68133025a11e27f6c53d12ba08da749c60b081615242fd9370840f07a410348098a1e20224f1ccfb1da915462a88e9692bf24fc05f89e29243467c95e44658dd21192489c95f0dd2394c749892102f6)) (q (ReplayFast.packedGroup 6 0x4546a442519a8e176c2c2880f102e42743ea824b19fe13cc02e8113149e141c040424b85c20b746a6932b1a6d046e3128d0a813b0c1401dc03b0496027409082af19ee0c2c2e7857b027e04ec31440b78a8e276201dcd5102420abc67b80b719ce00d4125811b0cde027401d8251101e205c84e87d5060234dc2ee858727761ed2180c05f20c23524358830b0896042404040b78496027409082af26c233da048c5490a9a090c035802d0bbe176c9178091025e02da12bc83b1a15093622a89308497027400081391a81046e6a7811b0f02354209cc3ef1a15046e4ce8120822b152c2a3897c821b0754685409d9aaa34ea01dc34d0c623412000c0011a6e04e469d83eb0546027401d88111062043418041118a961524339920e821b34ec086811b19fd0436084810d0222045467b8ce71a8e0114035933882371a5c121811b0a96152480b8120823734ec6a58701137100ee09c8d3b05460cfc125824d007619ac6a5409d827234ec6a4809d0e16352a04ec03b013a342a01dc547008600ec6a2825719ed02760008d371362339c03581391a760cfc1518d490cca093440b87dd048615242a3854d0c66012c194846d26e6095c0168d47093233dc04e811b018d18ce4d88ce7027234ec6a482491a8a18cc67b82cb269118ce0228135133e3414319844b08a2351c26186371aa118ce09c8d3b067e0a8c332824d102e21940008d370486152c2a487050c6635346a7869b242126c66a481391a760a8c12485470242275c165845504ae351226dc1471a1504e609c89b11a1504e60008d371a860f942ef85dd075a162416e821719fe16142ed82df09f235342c393bb0272136c5dd86e9177d136e65f83dd1a16136c0768d47028e29e209cccb91965025e02285850af6025c048813908ed2766225845508ae3514a588d4693af00d419f824b102e1f540008d370e0a274c6a682e919fd274e02e811101010ca60258547065126e61748d4c8c6f18942a04631809a5232196c1351a150ca63a991ed1a9d000612e83710a8e161c2c4836d065a000440e8811065219c43358d451a96095c67b82af20390ca6000881d1022161c1b8858904ba0db41968251005e00d401f8ce71a0a09964cf8d0a8003161c1b8858904ba0db41968d4306a2151c1948157101e00048a882651a9218c41288043006a35142388ce68003151c000805f04a22e1c67386711a9211c46a2432d865a480c69f43299a860d442c383710b1209741b685df0bba152c2a6833f075a0ca469f9099073218dc18949b187ea35424d3c0450a92153405294b2934314ec53e8d46933f151c2a681cd0315267615882971a95266e2bd940e9333481c44d4995932a266415582931be526661548995932a0ad414f8de8932b380414e8f769313262428d851714fd262653d852119b9261e0648232930349747a0497d8cea1ce24bbce5f06820cfc1a18e6692df1494119425f84be42a411e496b8d7a4cac854827892bf1d1486a49519c0637ea148c29124d5251e0f9920c8aa30bf42a849398eea4b12498c03728e50f3e1e78cca8cc3010c330491d8b3624722f8c5ad1fc10ec62f883b08b431684a6c483b828237823dec66b0f7919b62f68f50882b19c420a4159867a0562319c66d0c651dde3bb883a92474e24049491380925012366c0b50d992436892809285df16a4666428185de0a02483c38321b909be70c826e920317fc9f148fd8c0e4f22340c5fb0d0123ce2ff8ef491df143c68a45598b3e1562464c501278d21ae2f6886a916b146c6674879833e25ba42cc1f720bd200e2cf88028b47168c59348418b4e401a41dc74512611fae3a587ea862b0c5491145bf8bee509a20ac04308290fa617f83e907da16fc42c88af24a1206680b942b0f9309ac1b64761808a47e23a1cacb02ea2ce2379c77723cd1ae643288b50da919863388819047118160048003268a3ff2156c8b11166423c83e86b90006094a153c2a7055a36f2211c5fd084517a63798fb8842318442f38589042114e650b8a1b0a362bda057c245002a009c05781ac89ff424c8408641002a0a32240c66b1fa110e63a184390e021c1478744399daa1bf4769442f8b7202340ee4401934e1e4a11fc42f070d086607c92bc82f3063c01681a5119102ee2f980bb02f207f2100cdb5054636ca064c5fb0c5a544c2db822c812714e4049800f108208640648981006608044f8894111fe169427380ed22f21b9c0cf946b13a1080629c8093001e210406481ff043200cc0108027020e260447980ed0a1e38cc29e84990a1e0bfc076801b0056009c0108e3107a6080427f89390bde0f0c7fb9442840351ac37384e70bd1024e4208219019207fc4c08653004e193401086fb01260f8c3da8033020e38ec8aa95308127194c32686fb108208644c080932a6e27ca049c8410a721dbc4c0892b012617542ff86010402281450189ff207626843699274840318042ff80c91302086442086530c9a1bec49586e922aa1e0c78d82010a163c2c29b853d003600ac9c0818f1225080650087311385024e4c080c90a72086442086530c9a1bec495876f0126102c2a484810e7a1ba468e92270bce08044ec89c3078a267ca058303280d080639e86e9244e346430285a50a16445c273889b113e208497789352356039410087610ec615e421c8401047e) (q (ReplayFast.packedGroup 6 0x17fc2b445db834e26d40f045cf8b9e39cc7c1833d1ef5173e2e78e77065e3dfa2e7c345066239c22ddd14d151514160b281f884b3005c0b2825889b71dac1af86ca89a7008c00b80d8894b20cc5be449d802a4c3a23ac6f50e8e35b2238c5211f3a4012236c749035e12941b6442d83e60eb219ac335065610b419f83431d3e41c477243359dba25a419a83371c9e41c4779442d9dba0d0472640a3814642a499044278c0a4ff2208c4111d420d1c7274411867e0d0472443eb87d60d241a18ea087d73bcc19f8eac8737180440f43518b4a47da1a6c5210a2e2932196c64304b501d676f807507363aea194c2250116076a0b5c1a5215505661a591f680231cfc95c837d221a05ac3e1805d00221f1c3e2882302b241841ab420b89e213cc37380e504161e7a180c1750fe620520a1c73d0b4a49a42de814285874b9c84042578cd21ae412b4299a006002a132c5ff2461074e9c5904503a5095e334803d0821045e7688d7d022e371a128c31107e62362125c24b154e2aaa125caa72971092628b8a98846b18fc99e41d581420a644b541418bf64e8209cc601099d04763b8877310924b2208dc977285e260208ac5af25a1044600991b6821f00548c9410d834e13f41b740c78cee19d44624095802e025205bc225034e16ea052cb01043a2c7204ecb6b0459025e2a692f281230d0c1a0869c810309fc090404b85aa048201fcbf7185a0f7c5c4403b86a22c3a01cc2d1024100062ee85df075a152c2a683271a7e0004692854700720cdc0254039807233dc01d8ce7000234940278679007d00ee0008d2524e6000469285dd0b9e244c3c840398172152c2a683271a7e00e40008d250076020402992c32321020668281fb1619012e93b8d4e807f352403d80011a4a16142bd908b1a8a11f422a8be28073177c2ee854b0a9a00e41d683268073000469280391a7e00ec2ee85df075e0b146a582c319ee176c2e7908b1a8a13542518c610732350a01dc0011a4a0cd419b8d0520e2353a01cc0011a4a42946a780390002464469240398002349401c90951a9100e668280011a4a00ec6a0907f1a8a154c01c8ce70b0a16242bd86a308aa11f401f81dd07de012c9858cf68097151c62485db0b9e02e40258cdb099e051c185404b81862d9201fc5850af600e4351847d19ce351422a85db0a8e173c7a28d0b0276051c67b8d47099e127c66d403b807234142c4857b06e2078401c8ce7036e0004692854720fe35142a98aae8073000469280490bba173ca028d590002349402494050bba173c16287908003000404e8d048003342c04b8cff007e00e46a4803b000234dc346806325660452000c081028200046a081d501320fbc01c85850af6024402584770bbe162410b811b046900ee0008d410102075404b8cff007e00e46a4803b04920b2c0228135022a203c84e91df26be34da04bc039010200ec0008d410492019c0528d0b03aa02dc04b82ca816f00046a0808103aa3514124803b016e019c01c828f0a9615242c285871076026404b8019089633dc17082dd0d42198425190171a9502960008d410102019c01f804b04ae00e46a48d3b022a02940638d36816f04bc81040a58072352434680810096203c84e803b0492151c69d92f719fe0294216846d0e1e351a052c6470cfa269c1674039813a00e4682409d8102011c1324039813a02040008d410072351c23a810d013100e601d8249007234ec1669399022100e627d803b051e02042a384711a8a010c338834704a6205c43287dd013a176c2e78039014a33dc26781fb093e28ac28f8410814b176c2e78045058e029499d403989f6351414785db0b0a173c67f84f3007233dc1638d4b099a1274208844b134100e6087809f0071027604e8d0b049200ec0408141059502761968081810202dc6a38ce7023a33fc089805d0b0a176c279809d006a04545278a53102e141483b4081807602041828d3a816f020469d8ce7006a02dc0408d3b0002350409c8ce719fe017404e80350bbe16241288d0b022a205c3ea824b0896150429f821712dd092e01a85df0b12020c0d9824a84a3020426d8d3a8497085c11a411d810234ec6738035016f0454407909d0495020605b8d47010204463838d4c810302dc6a380810e1e3522040cce7016e351c08e8035022a205c3ea85470d2209440888243003234dc02f80810896114c77d8d4484a302dc6a3870d1a9502de67382f704a2112c05b86b11a9109466738035022a205c3ea82f7007609244e98cff060233dc16781170102017c69b825121663522180cce7006a045440b87d513a633fc407909d013a04ac1948d4906024a8c6a6932b0e0234dc8598d4a860300ec1478300865300d408a88170faa274c67f880f213a1c146a682e920c234da128cd3b018f0ba43828d4c816f00ec12480b704a20b3a04ec09d018e339a180c499097a19846a2411b8c4a3542063cd3b023600d408a88170fba203c84e803b051e176c2a385cf1a8e04743878d490602112c2298d450cee3bec21380510932134c67b885f018e1a2434b800904c634da180c11d006a045440b87d513a6020467f805f1a6e1a5c17490bd1a9a1bfc6a5411b82363542128c547089611546a284bb28c5027604e8d510236094208ac03b051e0452128cce7006a00ec1478251022b3ff433786651a9e) (ReplayFast.packedGroup 6 0x1886528856d031a0e5c24c80110ffa07fc117860b0bf21ecc81886e30f161e3c48685dd0bc21dac39c863f0c8e4a2434184d5099a09b406b80cf0c42149484188d1003e11242cb836126fd1ff61dd8b7704462c222b6c4990022322c6468ac727f22e84111912d18f61cf482d8371281500460088b1a88bb487485a41c1a6fa226c85a856f0ada290207bd2ad01fa0852008c01101ee07021f6c5ef24a103de007801101ee07c461882a78436068c1538389042a3864082809321ad0a9e3b285ef10ee20bc44d8215104204148d58ca683e330c44198b8a81ef004407b81c1876e304a07bc0111846003c61885ef137a1f6407b81c1113e21bc44d882107760e5c3098765054e294429085a7232e46ac3738c29091a331408291c528f63d1422e8c1c83831f6444d8821273e30c43b28833232e46ac3739053178903de3ec889f1b42169c1f680f714a230c43ec889f10de226c41085a70eca4024290919723561b9c653848d198a04148e287fd194903de1839171043e03dc4df819306e207040f8807b183126fe18394c8937b184c57e876510662a8423989bd273e2944290882f1136227c410886f232e46ac3738af9091a33140828af1238a1a9c7a2845c87db0fb45d68833195526f6569939515f9158630086e328490fb62f78619113641b441091d9255d004658d8011180d084e846812081e3033424881f701e247ca008c01107da084c3098b8b1b2648848cf8a5101ca0414290856101ca4884528908d29be04822b0c5210bde33442b0861b114e1f942a8944f024120e617e94428ac3335c363861a89bf4234a69421387da308c1098c130bde1dbc26f874928d61be41e18121088229446648c2889bf304c30987b529b6534a109c3ed182620e410943ed8022308c2b083ed19d22e8467483e909bd24d637382ec86970d041a5921687db0e2487883e91f7e0fb4528484b89f2024a1f6c3ed105e228445f88a70fca226c43d906d0b4a524c620852111de02f417e8551190a2d7c09180e5091a05a403d903f23ca31ec353884a8ac3158445cc00f186115862b08ce91715158692d83e9188e0f1462b43ed98960f1464640119636004463283ed00220f0465a401187da00443098aa30c260fb41188aaf0022063449a87d9113641b42b0946b07822e840ca81e900661be45288fa11909158649a86130f6a22e42b0493598e24f2c5de48b9a9ae280472b46db8a1624d2271c6db05060b421f6caaf0022308c1f68c0721e21fb431d821f01ca29443ec889b10f620847e08c291862148427143ed87da301a2b0cbc7279632321f6c3e907da2e8426fc3c517250fb60ca924317d10fa637181d7253a0c0c13f8375a2960b3210cc0cd0ac105c62c9919481d3087c10c40118022308c0748171166a2d6c5a88b4506ea2c241df908d16490dd60cc83750b4e0f4c1f488b9077e29441f68b2501aa0bdca2a4171802203a43ec889f1b42137ca81817118c9137e64f82138782315a0b8c7d9113e368444d906d2a0631c480c8ba10786423462040e9952e2bb41e08ac68023308c0088c9716a22b849208c6480231804309876f001e27fc50181f30756480c9c98eed090611cc1c88213043e294450b8b1b0fb2226c43d801118ae148465392430dd215d426f40118fb2227c6d08869113620f40cc9235137e26f487c8c850be21ba449a817101d2004250bc3910c2611cc3b7860103e60eac9018eed075a18440c68a9715a62b1c97c8af90bde0ddc29090b50dd244bc9348f4311362bc439586a3126a1e444bb80e503063a2402492bb2329084e3b781f3075a44fc10949ff93fe32ac5bc92411919280e30984731406285c5a2925b1611285e3ec889b113e41b46d08a17032a33ac9218c56942f2eb491a8ba094072b4c92d8aa0940305cc5d049ff801e2bf24ccc105259a4fa22e1c38921ad17062e185c084ef0edc13b40ef87a6067c0778999105d27de2fd94a48e9b13f4133874c8b8317048de49f387ba54924f4c5f91dd927969a884bd11b1278630883250642480c39394c293b34ad424689a690bb169c42e49d78126183487349d393a60a8c92249d39e7a0aa46f149b99cb60d2c79e49b58a8e46fca3e49b197d62f8c2888be4933b3dcc14b899c8e431c843a646af8c861aba4d3c013003a03824d0c2971b21267e14b82a3068e39ba1d7c76f075d1d1e4cf87471ef1267e14982a91be926767b982931e6d25ae4b5897d852e0a8c75c496b9d3a0a4c74d4969a80249641498f3e89e3102420584f1012524c6498896905260aac79649699e760a7c791493185460ac49e248ab915637dc1558e0e91570ad41548f9490bf02a43ed86cb0f1d20ee1de8c668cc302a4330483181520a3240fcdf90546376a3f9c2af1cb51f768ac90f28f8f19c474147c58f8a3dc41518f268f8b0a5c1498f308f8717fc3b587350f191e7e6ba8f46854f0a9c63246ed8dda485a3b9c1e9032a22aca534025804a4d523b8c69705e51d1e14e8e048e8b008c00b80e08e03151ca4f46b98cb21d14016831d0e5119e6325874b27a119de6218c45164230dc4198b90835b03f40d645598be61cc42ac466f8b660b0a330c04501c1129667d8ec6856712945f642a7974232344488c8a854b0acc1538ea9054a372a159ce9d05663702319c7b3251d18c61ed83df172d0b0e2ff82c28c0b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2faa3f5c6f30fd6079682a81e50cb92c9e8fe889713d11c76113871c91db1b9c4764b25830e108a590c3a7252e0eb20b8c525091a04140b884f2800f001c3624b099ae61e5a4c6c3d513192bf6279809295f70eec6474af9848609141754af781264b1a578c3bb18152bb65ee911917bd2b86082902295a729941dd8a72958f030c5414aaf876e31a2550c741244d122606a8488949b0edc5264a979f26313253cc3c1174929461e08ba2949b0f046344a418c0230e208cc1bb0232529a50bc52522d51f8699987e0940707cc81d49f3820a526a3a1c17b0e85270633990ba937f1d043038ceb033e419a44cc59d11311b863709228937b17e44ccc525227923f616d83ac8cbf17cc40a865f0b412326811832491731d249b548b58ed21eaa424cb7d14862f945f384858a061212260c4b30982179a3f4c01f03424812168c2cd28a20b423cbc6f901262122319c3c1146918861db83c114b517462858baa89530eec5d143d3876e0f0455e40f981f2369a176c5332a2d0ae60ac83c117d10a9e2468cc50de21bdca37865d203e0ae204ec09d24a909de0f4873f03320f0480783d304ed07c622094d282b30044609415189261b3a008c0111635022e45a941901ca5442008c1f1054e33a45c580110ba2308c0458a5102a2003c28c80bf16f646cc44d889f20da21a41768cab191a16940ac41518022174404581f1054e308c5288b7b113e21a428c889b12fe02fc8d98169071238640d3800f095230c4310903d253a0c0c13f85d506360dd440c8151138118860a88c408117174400881f1054e308c2fa8fbf0712145c30d889b113e41b4434808b236622e4176cceb18ae05462d2834a81173efc1c48307044a003c3098c230172030c310929d005209fc961808b27ca05440a4942905d912a66118a5116f6228445f88a70fca22744288519017e184c2fa86d305fa1544a0c8cc7116a12a409180e509061a8c373840d00f64f8464e93e919bd1886623925b189517460f89315185d0dd61ba902e8ae34bb416642a7980e07c42b885d1262a0a9c1dd8c8a8ba3003c1dd8c8c8ae3301c5c588b903e24c544198c2e87970e249c742c9811e50c20f8cb1b079607c4a6082c9155d121605f85f5090a25fc9d242c9879607c43d9876f0bf61e3c3c6867b0022516c23983cb03e21ecc0088c2314a202fc2fd82c928ba15c45c542c983e21ecc3b785fb0f1e00447a280991ae2037c16491491b1a35dc1a38be88ae306548fd8c2888e71ecc11593de879711cc1e541b590fa23f4434886f27fe06d4868447383e21ecc2fd822324aa004461192f514a202fc6e894bd0c410f2e1e58c0703e217ec3d98011184617d42398aa10ae22be4949945d14a202fc0078afd07ba3854a5e8f451b3d15c630484850a02003c57e87650dd227cc47288e90fd21fdca29447383e2004461184730ae207c42fd87b3117218cca2e8a5103e21ecc9fc8bc10e7a0ef482d812106e24dfa2b8c011184611cc52885f50ae2003c2e845718a0612142b845d1a4762f1a239c5fb0f6608ac948929308e61744319d3f9178917463b286070bea12142e88e7b1a424b722e8c8c9178111ce11587b32522003c5e98ce0879707a40f58bb483e32c6c5578c2f0fb2229c3f281f107961dbc0f983ad0022308c8468fc301be294405f851908e6174416c82d7257a0fbc1fa8e111bce2fe22e8cc2314a214643ec88a1117e229c3f2889d10a217d409082fd116a50642a892cb0dce120c0728561a7d214f2239c1f103e63f0c528908d0c7604840728550879730bc5f481730fb2227c6d083cb1715117e2f085e307550c8e2e885e10f1907c66038c2f08e6004461181f125e2226c410800f137e2de45848765223246ac8cb8b4506462dc20f8cc2f08e6004461181f125e2226c410800f15fa20cc3b291192356465c5508ad315f20c8e37381af273e26620f8cc2f001e07c4618900917f107c6007801103e24e7c0d787d91136208461887650e7a1e5c8d586e7133230a2105c1ed0eca0f74105401188be158419180110bf253043b787b30c6627dc584878f29b6294426189bd1725117e0088561225a0c8c2fc81ff262a1dbc3d9863313ee1e3ca6d8a5109f6149426181211ba202f422f4a0182e642824ffc5e10bc640ea2b0c323002208a43d985f9206208ac3b7878d250a3d1404c85608647004498a832315c200442fc89ff225a32ec2d686a70f6618cc4fb8a5109f6149403e8cbd1e2a43fc2ae886f10fa33024ffc32315c22d44008822b044629445da81e9032a1ecc8188cbb00fa147c0078cc1217232f429280991b5526f605e8dd088bf2d94353845e864726f419194ba937b0c8c59283b916691ff63a4922486470c8c98a80108c433d146c14561a8f636b2191c561064515b63d9937e802312640088c2e88bf2a5c5848b6508be2dc2191c56d0c42126400887fd0f6617e40c683970dc61e2c3c783230ed649dc13647fd95f633944158ca88c4312640088c8b18ae323456391190e820f6c47388eb10d213149a18ba1044644b48768c7a8adb1264008856d0c4226f43fe928f185d1ff624c80110ada18843d987fc937f463c5bc49bd84561ff2310cc8d158e4e7c9fc8ba08adb063424c801114a215b431087fd0bf244b437187b30f161e3c3b580991e8a1ce46bb8683068e36323fec3bb16ed) (ReplayFast.packedGroup 6 0x1a3c81988690e7a167c3ac89bf0e5e1014032823b104a098a102c59f02ea52220b8c4910c7903de0ba83850d1615dc452409d8782027488240c9834603da062c7ad0191027604e85af0bee151c305876f09be03143bb81a716da05c439e82cf050e2da48318b0b22860f0447a88f7146a2dc40f48a61040a0f0c531420587ae4a641d488eb0aea13141024287859e05c404e84df07c60f0414394e714850a1e2d78a3517363f2438e8227050e2e72167c09d018a2db40d38777072e16bc2fb85470c160f042708b691616450c27b852912ba4b7c16744e187822f8c062817109c20f5c04e81a70b5e17dc2a386a70a3e13dc2218b790abb3f7c7ed86251df113de0b884e104120f045f344e18782137c5be43d38dd21c5445d887b104217121e1c529059f197437884f682e303140aec15523b5031604e83e3018a539c0ae83c102e22e1c52c8aa110f2235ca6986e70dd20c3452f827f14c60ebc29485e323dd05c606283c105fe4c8c5ee415d87c6027406294e702ba0f0453388f511ee4eb20aec0c505fe4c8c1e089a518b626a49d640c589be02742d785f7018a05740b883c1173a28d4831871d044e2e6c143d209173d05c60ae84df013a17dc1e08a35174a1eb45a3415d818a137c5c485af0bee057453c83c1173a2e5428d83d5105254d45cf885310aa215c41094870fc650545cd906f2035057626f83c112a625549d640c5813a137c7e48633013a2c9426f8b890ede151c062815d07822e544a9895510522c9c5cf40c58ede03120aec4df14f104568e49350818b1eb45dd409daa6616bc2fb83e3022a0f040f8809d02220e140628287076e1fac5cb8953059e2e54043815d29a60c1413f8170859f1cf42d785f707aa447447392990f3a2e7c37380fb20710a1e062811107c617dc08a81f1013a1eb41e095330b5e2abc5d289c717160f0c62d8121010e0c1413f815d02e34a7481e92d309ca1e0416740c582220e141f185f7022a07c404e87ad078203141168a15028205c45d28c8309c232220f8c3c109be44120bfc287075905763b78059112e543c573411582220e141e0811502ba05fc1db87eb172d05fe08883c102ba07c42fb8aaf0f5a15740bf41f18d4e29aa0bfc7ad070a3f548b0839082bb04541e08111070a05740b8c7eb16f905761e08111070a17dc1f18bed0f5a15740aa838f25fa3f5208ac3c102220e1426f81150e7a0edc535905b21a2296c434887f10fa318a08ac3c109be16bc08a822121b62aba08ac0c502220f0426f83850bee0f8c2df8a4d0f5a1574899838f1c223f543538c77017e297a088c3c115490316a9985af0bee151c30580c5206214bc585827d179a105c89a810f02221e8c39a8781099a46fc016848f02ba189a062c17f0b5e0f8c0b88b65018a0e041c28aa727b6468450783d30d4e1cf42d489112a661dbc4f48ac510fa21a43aa872b022903161f185af02e22d940bf95330ffe0f045d68a1503e20edc3f58b970d66254c3b780c513d221f45cf41f1876e07c46344a15946a1fac53347ff82fe0f0450794d308820f4a0b8c17f2a5605c41c08385141d05c6a95817f0bee0f8c3ff87ad0aba44cc1c7817114be1a9c7ea417187c61ffc899838f0f5a17dc0bf952b02e254cc0b98e8b0f464e8a3ffc5f702fe54ac0b885470782297c53386a7076e031452d887d03e61dbc7768a6282e30f8c50a86a702e228743d6855d22660e3c7ea41718e7a43444658869104221f49cb8a1902e228420bfd5330b5e17dc2a3860b07c604240bf912d206214bc585827d179a105c1169135021e1e8c39a8781099a46fc247915d0c4f197421f927908ed05fe08485af07c6189c1168b65228e05fc1c0838517261ffc8d0417f8b5e0f8c0848627045a451c5b28bb507822eb40bf905b0e7a2e925d6cb9b0fd631fa3ffc2091589189e31391330ffe0e1426f8bac94d70edc62f47ff89be0f4a313c1090b5e0f8c553838f0c4e08b45b29147176a29aca69831103ae1cac1e092130c2a1ffc0b481fb26a212f46e14bb587822a7c56282091595189e1f1838f154e16bc5da931d0c4e29ac3b48bbba54e534a313c5af0bee189c2a3939329b612cca748120976b2a9c3d684df07a62eb6526873d076e0f0482d8c5e94d729341db83c118c620a462645bf8b5e17dc8df80db021e16fa156c29b05591fee28187fa86b30f7c1ac497f970e29aa26dc3a509b51d86281897e824b04943b045a18be61682592c5b3164906e62d481b89757314492b4ae798a22b9a177c51f05dd138628084e09307163c4c144f5851e13d227bc4f109ed1fe63fc878a974305dc9b64b9387020e1454f447fa19a11fa5c8d00329452e2e2fb85af223a201c80c47eb8b5a07a48ce83d70e564ca494041158bee04540fa81ab0fd52e261bd83811729133e80184ce970f0dec1c08a58818b21a493080c50ead2dee83f93768a1301f4284812296f3031c35447eb8bee16bc2a3860b29224b4c3f54b778f0223125b8c5f70a8e182c818841716d214bc89a900316812db60c2816693d314cc2fb8547091a27a480881f5043252dc44b4b65a1b61eb4176822c915b061c0d380f70346061c0c281cf115a09a4a1f44438c1a1d2c2214b5b85a2075a167d1bf25ce0b3a5a8c4090816212a5a5c7690bfe09945918cec823b04749624b45948e0eec5214b358776)) (q (ReplayFast.packedGroup 6 0x95e2518256916f1f6444f8da110de21a444e90491136169c301851d0d4e43447de844e81fb041404980fc8ef31de48e148a987da226c072810504c22b449ca8ade914b4a1c6568dd4813b0394082809d143121c6072810510e122160f992bd251a0394438c55104c22ae2436c3f11da5215e2f780bd0a42546a212c4250c09215642a851d195d113e2a181750b42223c22781ba90ab142c28b8cb3218e32c2263c94d00ca27c2152c4c71d7d0a461478291195a0a92124c24915251ff673c8f9f0aa63eca236c11d0ffa024a0b6c1ff02d90bbe10d846c8373147c03e886910de36840dc82ee837b1cfc0de48538c762322425ca3b00ca287a421c70f1f35209656c9119159d203e5c1932f17fd06fe28f86a700fa06fc86841ada55a06b23ffc52f29391fd6032927a8fd7019417f8a2084c3143c13046b38a2e29da1b2c4c30d650d8e1b183648fc7134c0fc47c18f82054a3efcda50e52405a3e0d2d50bcd0766204840b15f9072e792901f01bd01ae03581cb07120764a26429b8026007406c4273853609ca3d8c7330ac50af605482bd247d1e8e1be8ac889031da4953427384e6203c240406980d2236a3b3c28f01b11d6e2ea88428bc3178485b474f8a7e47742a046bb8cae102c3cb86ba8e3f04dc02293ee8e3b147c4c446eb8036248c06d46db8aa6004235fca170afe4c72037c107216201bc08346bb8812212a234c6bf0ce61a441858469001e13cc37d405f8ce2010c02f845310c24a5235bc2c729f11ace09f82c701bd0d961b285968d171484345468f86ba20d2162c67f058a4d02345c5170a3a29ea31ec67d238118ce5108a8900fa2c52313c28f061518862898a828c1301f460f45c58ed21ec22e0cdb11b8a154c6e745bfa71612ec1884577815e32b22b5c28f205e1e44365893089cb062427294228aab117c83c44f782760c42176c28f16f616bc2fb88d925f60bb409e8147075113a6127908100a6076a1d4c28f0751137e10f87ec89371d2c3e444338a4e1234a668eec87cf08ec6ea43c18a3e31aa1dbc16125fd0ea66ea9287298a22a21adc30519b209ac27741ef954207bc1ad43a1844a502a1bdc65716410d662a38b908507292403e8c0c82ff41540bf42778e7a1ba413b84330b8109de39e86070d4e21f421991fe840f088c1fe41f785060b4a064c1a30b9a4f7406441ef84ba24d20dec3772349047e05f8c0e80cb0194a69411180a21332032c065022206cc1f181f7046207bc10387690e9246e437c811f0bde0f040de83b700663a3c15c827718c6332452d42778ed246e437c80930dea40f43bb8c51202e07c483941bd878207dc5be411f840e07bc3b491b90df21b9c032811103660f8c0fb82310b5a0e141e08ba3190e00cc0ca8a6505fe143c076856b0fbe1fbc08f81fb0379081e1f383c10222081ca6b8bec840f0f9c1e0882f113e21a40fb81110b5a0e1403283e3174a0ea426f921683ef01941f18111036607bc1e08aa321d507c639b8b2283df0edc0f841a9835207bc71741f19db604442d683850e7e066413b81f7105e490c924889f057221a42ff81f1223a16c4972908d0d6507de03281f70782319a0fbc11104ee01948468a5083e31cfc1bd875a82230edc1e08bdf09360f041ac8111034e0f9c0f881f709d220bc44d906d040e039457c83a128d611d437c84f6874320bc44d906d040e0394a6993fb11da2fb20fbc30529a507c624d83c106b204440d383e703e201941f1823303ee0e84274c3d717da51ac3a484750df213a427bc09329a613be13f929d207a0c6c80b82d120e50e86417889b20da081c76680e527aa09fc94e9421118d07de0f8806507c608cc24d876f07820d6408881a707ce20bc44f8869061609fc94e903d18a20c6418d85df03ee0e841eb8bed28d62f2c3cb83710dbe41cc39587370d061d5c16992fd25fe10bc8668ff887430bdc03283e31dfa0e843da8371179513860a6823289bf1cac26ec90f2079127e7c98bdc89370f9c417889b20da3fac1ac44898e66179a202c13b026e07721f3c0650f810f4e03d904f18f10f0e2308596859f02f4563423b81be17f49864205a4160b520ebc0c70d5505c600a817082bb16c496840f78ed2522a04ec6e90db5019604e83590c1207a403282b90a86167c2f9815d070a06541db82050d6e03dc3b993d70cbe1fbc3fa83e70e561cb4a69840d20da22fc87e848922fa2dbc251849b093e172c38987170d761d9c352874f116e223c26e86ea82bb0d6403283e329ce0442032c0650782290a032c2cf02ba0d6404e82b90be6534c17f83b707ae1adc10483c100ca075c5f392df207a4a742ef85e3063607a42fd8aa517ca25b42db81a7017e146c2218871202e039481790350e56222c5f141d78b3e0f5c2fd86e303ae1cac5f38525091a266426680d7081a47b42aa8cc5110a1b9c977406582ba0d6404e82b91db6150c1eb81e906f62a8443c91cb0d761c7c032415d82ba18840ae83590bf60bfc991823b0f5a1da41db94d30f1e1b7c36c89cd10d908ee526815d8782057411d815514cd08ee0ae835907820f8c52c897f09dd05760ae835905fe4c8c1e08c5b0f5a0f041ac82ff264626944d485fb127211d4321823a87530edc5cb435983e20f045be42cf878243a2143c5070d4e0f4a07bc5f301ed08eea69937518a2405a032caa106b2) (ReplayFast.packedGroup 6 0x3942f7908d024202f4290883883fb1efc86441a396863812080c06b00b201240329221149101ae035804900ca2ffa038c4350b3901ae032804907762f82033c5210d6501862b882d48093003c130805900e207440308ce90436068c3088bf5255a085415b85df0642019c035804902020fc48a78efd1dce3adc1cc83531899040602c826100e2086c95681a3056e085403380490c222fd42ef806b19d2018419081d103fa042430981050caa148407e808d0a7e3b847588ef71d4a39441a9833917b901c602c821b0346085411b805919d2018410d92ad06422fd42f285e30bbe17540d182b7042a07f408486110c2601c408281010126195401693dd00221484140820f009e014c08b842f0a7d083e29080930212184c174853f0a7a16e4217841b08fa083c0b4804d0b221a7414884d50e56048439486e085d33b847588ef71d4a0d4c1998bdc85031ac485f869308ce10bc026811680e301645fa85df0436068c10a810900c2184430982e900e2041490f944d0b72148429f8f071e161c1476840498092523a11bc2f701ca07f42f7823684c3016410d81a3042a03940fe85ef07ee0bdc11bc303024202f4290944283fb0164674807b168906e637e8fa6813b534472b407ba8f20162030c05907120bbc03d8059043617340d1806127ba215203dc0590436068c10a85cd255a0e2470c807b27ba03f203dc0590022403444d88210436068c10a8ce9020a02745f640618436068c10a92ad0712386407e405980c207f40b9805900f60c540dc41fd80b2232203dc07b0ed20184309857500ca016411b87ed106e079c47185a702e61f641dd889f14de21a46d091af24960f143958cb1037f0e6c09041b98c26019440a407b8c2615d402c82370f6a01ec18a8af280f701ec30980590fb2227c6d088690aea019411b806102e61ed472b818d077606bc3f688d914de0e0c8d7873d20b61cac2ff8893195d01ee03086130aea019402c823714262bbc1f6889b00f6208441292bd01ca04141308aea80f71fb4397406191b60166007805900c21f6444f8da10b4e06e491a817310d201ec0f9876f07560e0c9d991af24c21a9c008872b0bfe4b4c2d88bf2837301840dc924700221f642ff889f10d2443488e85b125f906e602c8bdc80f7016403085a70aea17bc3ec889d113e21a46d0807b02e60eec91a8c9b14d244ac1c191af002221743958c93179a16c464a9519081a14648d4407b80c201643ec889b10422bb45f6405980f623d402c407b8aea018402c83bb148e1f6444f8da102e621a444e83bb0bde184c605852122560e0c39e91af24c206fc008885d0e561a8c600807b179a16c48e994b5180505764b4885f22050166030815d00b207cc31d80e5207a1f6445387e5024214842a8405982ba01843ec889d0942226c41085a70bde2f7c0f583bd02422fb4181805903fa492c05c809d17ca1804371848d239d016603087d9113e2f7c1de812106061d9444d882102d205d400885ff013a465c0dc81050dce2f8c8118059050105762ba8a42813b2f7c3af8be680c3003c03081f30ede0eac04e815d15962b5c0de83770b4a49944178011113e17fc43491f70e564b4c2d8912f15e9057603081f3207a0d2c3b783ab013a480c2ba86110c260fb4290889b113a229c82487e5110a05748ca90230b060c9484b86430ff20fd42438bd1002217fc9694487a07a1dbc1d68ab5017a0bf4243878528b606043e084b11bf9121e55a87910c022b0c06f928a869701840f98575141e40f41e28a0c813b01840f9809d159640f41e28aba813b018431d81f3013a40f4417889b114e1f940aec52110e10276030863b0aea20bc04e889a80c3003c34288a315ca0184566857514222a942f783ed113e21a42ff85a51152235c8fb9023090e1cac0ae4061954a15d4417889f10d216940d78a111232245c2a386110bde14841e28ab70b8e0d2c927924b01722b7418184e311ae2b6c2d891431616018246bc73d230e0d0c86545c783ce171c2e48217132e041456f48a3954a21560c880108d0b0eec552457591da1a1430980650aea0c5446b8173102b0eec92692a10326228c6484575a01620543b491b90dce1d240d788ed0d0a019448781730fb20eec44d889d113e21ec82488691b420e0c92194ff235e15d465a872b0a8e17fc42a8cef195e2f342d891311962411c659490f91da1a1447148ed8d0a236a471c0650e5d205646b85a70d0a01943ec889f1b42238c4768815077648d464888f5a11a524a40ac7d9113e36843098065189e06648048c5d1146160c18a881518e217fc88e48ed80ca31d491a8ca291b3019446c48e38d0a184c77588d70bde236c0b9890f0e564fc246dc06517c123664718c7491af1a14464c065157e0eec56c908d024201941e28abe8e5f0eec56c4685a73e087c183839107ed19b628e86a71e851446371878a894f0eec64d448795820eec56d443781723b2c7a342058d0a081221ac5ef22e6103c288866d086a10dc0b784a70e5a1cbc24348c780ca2fc245dce211c221d4c71447e3814e1f8a375c0270dd516762ce90248e3b042438e481993b20a6a156c66b0559109639b84248c7b132431e42a78a460a9a0bcc17903111fa670c881884b3008c12c431780ca0c5a140cb5105011ae62a687e8812f04f44b74007812e001a251c6570d71))) (q (q (ReplayFast.packedGroup 6 0x4b442cc85b101320c4c140832d022e2e343049028822f0d3408b432d956214e408bc437022d0c4e5808a890c6640a2177c011050a00c45c68beb11022ac2174c78105a10afe3718b5a856f1cac008818d0e720c6c1d382bf04da2a9458690f316f90a469268ab2850b2a2458f8b0d22562c72140ca531416290c9e58a32811b1dbc007908d04fe0c0c0b38391011a4c5400880ed033700c40cd40ed81da2c7211bd007204e45f2037c60b0a8e16bc12884eb00dd083e84487a483fb190c19241bb963e2a24580882d161d03b658f932d161d011e02384e48047009c01140eb8b6603b40754023803a0054011808a83372fac5fd81bd1639065e2858521145905be0b783f307de3eba0b7c86d1e29059e13f903b292e0e9a0abd2d30e364b42091d3f31cad03b68459071280a158c00b9097106903ae2d9908b29f6159c41a8187065a3ffa046c5d30b6653ec676908b00aa4144165808d0599039e30991d30d16150497e8fee8177015c5a6408d89924c4a045cc51050901c604980fb02b5007e00f81e0807b06545004031806200442cd85ef0c322274250820f03d202ec8248bd1001e01940768281072e00f403889c51392316c641819f18da492c8bc8c8902de03ac073808b03f901c600780110b3617bc0188619113a41245e8803d05020e5c076820f021607a444f8869113601948cc819718a6022c05f924b03360f2413f8303253a21342e98375108e1b441c3886b0aa6485a01ec2810ede0e5c07680310022166c2f78619113a128410781e90176042c8248bd1113e21bc428889b001e01941a7803d1596272c4e289c902ae320c1c481a7191202fc925808b00e205a46228c7f02ce2eac827403d850200c4008859b0bde1864107810b113a41245e8803d04fe0c0c94e85d306360dd45528389034e25b43f4403d806200442cd85ef0c32226c836887b041e23bc39e82810ede03b4085889d20922f4444f886902460e240d3823705222d7c0b4803d02ce02340dd4291817a543211bc0931322022c4dd41bb8062042407680df0a4200442cd85ef0c322274250820f03d202ec8248bd1113e21bc42886130a8206ec4c5898f187a30ec05f8070837702f417e823682472b14561808b156903b601885210022166c2f78619113a128410781e90176042c8248bd1114222fc45387e5113e21a400785430c061804140876f07d20a440cd8615017a0bf442b81bb16be048c07680eb01ce1a94353816f01061f4421d8579033e268c200429185020fa4008859b0bde186444e904917a2003c5f680310022166c2f78619113641b443d820f11de1cf41408c510ede1804290810b113a41245e888a1117e229c3f2889f10d22a941c481a7056e067461f8291017a1c620cec52312ba067215bc2810bde00442cd80310c3222748248bd1041e042c3b7873d154a0e240d3849b18a2180429088a1117e227c43482b7132230ec8c3872b0de602da15bd2fd03750a4661f80bd05fa06ec09186a707a50a06008859b0bde186444e904917a2003c5f680110b3617bc30c820f113a41245e8826190662f7a0cec1a70339022e2f78619114222fc44e88510212184c17e808b10ad095e3b781be846f37f41fa8e1c83771d545ec8cc6833b16e413040718d4e01c204acb97172a259c5d2401f803e02520abc50d02ad066e61a92331889065e30c889b10f641b491988ef18a90236827816b011a2b9a0abd06d22ce2f6c7d0848b07c206740cd884e823305d440288070942368408c410b913e368444e84a1113641b40f48175032a45f408594a6806300440c88031148502de30091a2807b05a400881df0b7200f204fc2a90fe500c6008819100620044107859b0bde003c5ee923317d900f635892fd0eaa07ec39585531b923c0421484c9222100c600881912a12004411b8aa5041e0044806889f1b42166c0ca81bb113641b48be8197256e17bc44e90490aae100c34e8b5f016e003c45088bf10420e5c2a18603013e1d443a9803d0062223c31c89c50fae1f9c2858156846f05d4552420f8022064402c8b7c82b7191435d40b7801e02da080c22526f102de00880b70202056c0c88c6882b7166c7c981910e7a26ac4d78a5b189a056ca848abc82b7064445b803da01a227c6d0889d2092128444d906d03d2166c0ba891d032a45f4a5385a10be200f204fc6a7123a22dc3a8915a807b1cb40dd8197013e00f401841578dd246ac3888763056a095a01ec03d0fa2055c3c983130a89040605b8059170102de0088101016e4034419889b0776299c836822523b20f2c62d40b7820201640ad8ba5147e05ec0de9165175e147405b8bc282b7040402c815b041e1cf42cd80590bde0894a848307059208dc0bd81bd0ba2459211bcb95173e18c428592c082b7040402c85ef02b6542451a82811479056e39e876500b217bc0ad9187125a1cc41ed8b9482b72e6c0de8ba8820307ac2cd85ef0c06040480688331136227444f83bb0e862b2c4e289c920da41246d08b5f10821a742ab9015032a45f41cc8751007a06ec227815b032e027c3338030820307ac2a180590bde180c08082370eca0a441dd900d113620842e5875f09064e9c5cf42918e7a01641dd8a9f116e2e6a140c731230d098630082a6846f0164107c3bb1469040602c83bb1749016602c81010092184c03592211242) (ReplayFast.packedGroup 6 0x8bc10387b7011a01ac70c830321e200c4187806104c22df2030c31f00c207be1dd8b8080c320bc44f8869113621ec83685ff0602069c41988ef03de25cc6028c0116d206749d5942b00c10c7e523883314650c3e5788bec860316cc84592e7280a53ea15fc207163a023418190f1057e2c7c178c5a5216a226c588937d16010afe2d28a1f144e28c415f8a2326fa0f742f69439113628ac84d86e30e12210a15fca1f144e2244518420780d60704046822f034e0c0c81e85d506d645bc3b7937f040e16cc15f835925521fa43c0840729f50afe13f8303057d081e81e85d500d602340d3836b253a09fc18183e906ea1fa400d9313258507be2f788d6826717cc5e8817b111103ce97391bf05a902360e081ef011a03cc1118b7e81e702345fd808d02660124587408d860601ac10381c101e6079c178808d02660c041878c0910562faa187c049200a226c410911916210c06099800f18660ace0248b1e82670704079822e811b0bc40e080f303ce003c0f781330566294c0248a27011a288a159c2b3150d04ce0998a3485e3070407981e7001e07bc178822f06022ac42d28049216a209c546430195fe012454d42f19412286c0248a0683df03cc181806b03de081e3d983f883df07fc11781c083cf40f410387b325a903ce0f3931501e6070410d8b8c83cf03cc98a8bfb001e079c079931503de30cc98a9169181107be181800f262a4a74178830d002206f40f78c8e83cf03cc98a8b1c81e701ac9bf81c104361ebc1fa80f3060200c417881e7174e0eec5ca41e78bde079c1f6889f10d2227429085ff0bde169439f809506ee47dc897872b1a1e53ec0b4840d077646a45d88bcd1765079e51b8a3f10ee28e2079c0f303820fd43d78521060200c41f6889b20da079c01882f10bde0c3c4488bee85e31dbc628827f06f60bc2187c03118b627744ed84a705e317fc18741e78bde067c93891d923d20394605876f04fe4a74590949905e2192c328872503ce343c37d81c527550c060e087af04364c5407640f383820fd43d7821b262a4cdc18080310bfe17bc98a8a6d11f623e444880f3061f1dbc81e827f253a45bc59094990e4a079ca3a8b69112d0c063d7925b14a90b465698a2e856728fc0248a30846f4ee44bb417382e616b41c1823684eb2a2c1be8b2884a32ca41ef8b0282ff415444b802d07560c7c0bf420780d64dfa0e0c06b281506662bf859303c504ce51c8a3f105628da050cbb715c616b43e9800f07b101ae050806b00df0c240cd406b80d604cc03787b680f72bec25483bb285901ae050800f026601ec0378199038201ac19c41c186a62aa20ccc389036617bc2d28199056617bc448832d110e2fb20ccc2d1181648cc5c04133814201bc007813307122c4458f939f15124fe45804133801e0284037837116222c7c5878b0d0eca1d041ed830f0f3220ac4738a89107e00a41aa856f275e446a050c1c10332094410380a1026616bc22d830107762fb2099c01103320704050820704a207ac3d98371026609d4180cbc905670eec5be4275856606545c740a18f664c5405042078332094413a820684a307043d98275033201bc1b88a4705a22f7c0998173170216b444081e9200e00443f787f104a241b4250941121f630142928c028567295488483010e5614446134199838201bc588819902c62c3c2e28b1f0e7a1ecc09993d9160106660378b111442070439f87b30bf64c54544819906e2003c58f83db223234ac47388e911d64ebc41f87f7098a16d4818945d06aa116c58b8b19073e3084580427583824c5413a420787762a941c48bdc82c7058c58741c1840e01bc1a581c100d706cc037839121e21edc035835307760aca1a9cbdf27962e020e0c1b306e228845888b1d161e169c29090f1163e2c3485a91b103821cf43b2889b113e0044580912f104221a42ff8b1523561d642d88b190e562b84968434b840e06cc13ac34f0721081e037820704ea0d2c558838917f50d2e168806b065a43c41c48339956620cc54e432d87762f72168cbef07122aa213ac06f040e01bc13a82d1166a0b4403585a5077611745be42d1981201ac5c0925b001e302a13aca4714a6290c03588871465081e510816306e22c345888b1d161e14842d2873f001e2c7c1ed913b0eca412ca72872b0e6217b458a8011179a2c5a0b3c5ed120d058e1c48a8882670c0c103408d811a2892096c3bb18b103ce5398a7514d2496c51c40a1a2a60e42046c82b140d01be0378309001e0e5c147808d02ce03cc1a784df03360bbc2a3916f04fe4a7422082d127da058c1ae87810db20bac1fe8127025a04cc07d8b4d0df6422c344847b1f223e2470e8f6d014209d2148c5a5105e227c4349217235a0a420cdc7b304560ff20b3c38901e702343b78166811b1dbc0378309001e3144846903d04fe4a742ea81f520021ecc046838906ba0bac07d80f301264ef45738b4d00ae0bba046c391207a40043d9876f073601bc184802903ce00440cd808c862703440c48f46856f2a2458e8cef162908160dd8b1c83cf1dbc1cd85ff29f6343c817863d022f0154102408d961a2c7458b93f5162901be181876f011a008c1c4800f06e2423481e827f253a07d49f6836106ba0bac15f81170f6601bc80093850dbe0ada08bc0e5045e4a8c1fe82ef05d208bc0f385d520e6)) (q (ReplayFast.packedGroup 6 0x5a43958b1f1602505c544408d80ae01ac3f6861307ee0dc41fe802914422c7c54482ef0e7a416c04685b1162901ae02b80290712037c05d806b0cde53f4840930100220fd40278b0d012222aa035c0df00ae01ac1fa8a21161a0e24674892b163e2c04290909b1136227c836887b10d223bc58c80e30022024486940e3834e126c1b58c510ede16cc5b685ff00c23df407f8ae70cba111437880f480d7037c1c481a706d6015c1fc80e3161a0044806889d209217ac014902d0e6205a44bb87811baa0284022904f00d5037e0d383890052126c2748057161a04841fd8c510ede104419a83eb02d21cac3c087830d3a53c400883a30e6e275c860405780ae02ea044cc5106ba09ac40583a680af01643098089045e00c42a380290ede17fc02b8371218a039c1f88d2326ea3abc15782971ba23b2406f823b03020b5c2c0858307460dba073c029006217fc862876f00b2184c11783fd1a1a02342cc80590c2617bc30c889f10d217fc1178547050202f4068925f01b241a402885690e56485c1488bec81a337041518dbc811b17fc3b782c302ae34343c083e680af022402c8613045e0fdc01887770bfe00a406885810b06506c26b849b276e0c6416e82df16a2023483f8056811b16c4358808d29e253bc97e81cb1b91034601480590c2608bc1fb82f707f600c43bb85ff0ede31442f782c32a7a055c39b878129e2342414482db05ae0da41d1828b04760c64860826f0e96126c46f85930d421a8c358841f08f213ec30d88a1117e1c5c15882b51b79022604480ba80c316cc030408981a200c42ff876f0712069c1b58e1916da16cc07183f526ea1e3424d83c501ce07842b188df080e2b9c80f80891fb1039e12a85b3039a157c073896d203d038e2ff80290cde0e2470c85b3034e0fe407181e1030e02843c094fb080e126c096c5ff0396407c1d440e38bfe19bc2d981cd11be343c3c080a081a300c42ff80290cde1dbc0d3803127ba16cc1c491f121de2db41a7849b03ae00a40b481b300b20f8c27a83c501a2413457388f712aa4c1c29091b281a349f497e8eb3047e3a9a05dc029024102866ea80e31261015e85280571295026e35892fd13623fba04ad4ef262d02361f5855b082101ee16d82d916a101be332842680d72c7c8c38b1480c3061ca36402986aa0184184806b011a5324878809500de00a403d8c0900de00a45f5835501360184184806b01a20fe204dc35500de00a40088beb012a01bc014817b17a21cc444690490f9e23348d78ab0811b026c1aa809500de00a4046812d17d60df404a806f0052018403583bb29aa028204dc095005201bc00781ef06aa026c15c81bb01762e8a0ddc095005201bc1aa800f03de026c15c80bb18b2323c3d194a910f1026e93181bb18b2323c56487a301362e8a0ddc5f3037a2e8456a412d825a326204ac06f00522c72037c06f00c100a6035806106120c4c04a90f1299209241aa802917da2df44198353157902562d28313005207042ff8355001e06ec02c85ef012a20bc1a582e9113d0d2e4198a9683830d5400780310052184c0308b39038208da189c029049200c4030830900d60c4c1fb8c5107f217fc81e81f50696049c1ba8b4d24561e0402b434b92da0d6a189c249006217fc1aa876f00c20c2481e827f03ea52648178313169a015c86142e9a83e2b2c62d8cef223a16c463f424980522c3211bc251069507be0e0806082cf254c4aa802c820331fc30a8462805304040b3805903de00a4080835502ce20cc9e58aa88203018403590a302ce00c41aa80d081771dbc030806b088240f413f81f5293202ea014c1670052040400783bb00b22b949e58bb88203018403590a302ce00c401480d180c20c240358441207a09fc0fa82e901771dbc2ff902f046e0c4c05d84e4819717bc9e5926508c62bd2014c167006217fc030830900d6089408087af00520e7c06580d1022e53ec3c0824881a316cc030806b065245b2065c5b301a245b40c280ca873f018418485ff01aa1b8c124c30105a9032e0b480590172032c12485a516bd09264b1896502f1059e0b3839f00c20c2403594c906aa05fe5448b0127f22c420b3c1bb18a20184184806b073e1cf4a64835502fe09241c1912f160a0654220816716c109264848a910a3a375c44d887b1042119454a80fb06b505fe3b781bb00463144030830900d60fe41cf835504924ecc00885ff2a7e2c2c2d883c90f0203cc468849b010e05fa124c5a5121231443098061088227fc1ad8a9304924e9c07292f10d8e2a520ddc0610376070610f81c0879317fc3b7815683770e7c3ca835503750e868788b1e873f003c58f43998f4631621c3c5fd29f50dee586882b16210dd607d8af686ab018403583a086972c0c59b85bb16710ce638e868b0c4229fa196caa5148601f45f1432b9cfa0cfc1a0832b1cb90c7e5198a210fba282a187c5fb13ee495429d43038bfe48b2168c94f00622812159c2d10062288a0f3ca2b00b22a0a030c06b0ada0182046ca9905662b8a030c0610382086c0f3808d10e90ace1dd8ac8840f369496c408d80c2023410381c10436079c13082b3200a226c41081af00920afe39e8b11161a1d943af8383232e2c6489786e7020a2c549678cc5042e178c2b042b3811a43c4159426180922a22103c06100922882030c2bf0382) (q (ReplayFast.packedGroup 6 0x151c2d981a722861d2c2cb84470112193c32685ff0efe03cc31e900321ee158a079c01300060e242a385b3034e450c3a58597088e02243c0866f22060482044c66f0c7e17fc68794fb030a073c822812101e616fc264939d2206022423a87b481e7193c3268dd504320282001c003005217fc07985d726a503ce00985470b66069c3a58597088e000c014864f0c9a03cc16a82cd015200b45b6817fa1d605de0a1816f96260ecc588414380ca045e5f0810587762ffa079c5ff0601026e04d8fa31f561bfc7d6409b81361c243818fb0813706e47d240619fd21c1c3868ff480131c143878ff0800717fc18086e30052004c0d385b30bfe151c04d82c1000653ec030910e8007026c371874b0c9e193400981a70b6606cc2ff85470f021dfc00190032286165c8b68447030a4ef47fd400385820a3c344834f1a6a354c0798d6b0d7a041434b8d3921321eec40e88231a02204485387d5205608e413c8cf11ac6000c004910f0896020a082c58b0e9644e2079cd5d1a6a1a24971869b1ad234e4332907b19e24c943878d6481371b8c01480130bfe0b2c04d87810efe006413f93051ac1026e3718029034e16cc2ff85471a1e53ec08b8061a286175c9b240198b66151c0d384430d9a1d2c327864d2286165c2f3916d088e02cc87b4013834e16cc2ff8547030e2c945b492e71a1e004c0b780610886006407987812a263e4404d401980c2069c2a385b3020a1d2c2cb8699088605bc00c801b0bfe46fc9738187084a343c39a801302862c945b488df002e05dc53e800502fe0b4c3c08f891ebe3db47f981d51c3905fe13f867882ef0c14009409b9ebe026c1a38e9080c316cc00c801b0bfe46fc9738187084a343c39a8061002505be00981871a1e1cd421285ff034e4f745b48b25003600642d98177040e405c0b780f282ef151c2d981a70bfe4f745b48b25088614dc113853a82df051c31b414384ce018632e901703ed004e0c385ff034e16cc0308d0f07124f7497391bf164a006c00c801302861dec0f887b4828716cc2ff8142802717fc0d38061071216cc97391bf27ba2c9400981438242089c18583a88027061c68785ff034e16cc030838925ce005c009908304da04840a18b0c802704840c385ff034e01841c4876f0f1e10942d9810525ce46fc9ee8b250032440c8e88143161a09b41ae801303e60e8c119814982620bd20a1c06508b104162ff81a700c20e240c38d0f0bfe2da4592860d0c1604b43c08104825b175c307860b0bfe520a082c5371f223592009c5ff16d22c9400a80130b66158c20382650eee1dbc0d385470e02041432e81e509260d8490241058c92110c24b409181220ac41578dca812336f415a8ea8811b00a40908057011a2c441dc8b0c8093024402490f1163e16940488e190092015c9cf812d04c204140cb861d11362084588875f163104169cf85a5035e012402b8613020a085c2ea8143201a4bc480285a30022079c4788a290b620a9a0a1c1af0c26226c41082be825b3864a3f81050126170a048c12d0286024402b8fbf02fd050e04883a0825b02448788057163e0bc45104123855e0a7490d408d878a0232044c5ff0a8e1df43ed808881ff17fc2a392871262349c06687810efa12e42448f4681eb41e405487db03f21b2c698870081c7278c14984a4812300a487880570c2601ac33b808d877a2f7a044ccf502a501ae014949280af003c0358057005253f4852824f21024c0484a804f205e174c183808907e6052417384388113015c035802923224204849842509be184c19482ee80d700a4090808d00d60e2402b84df0c2602449ef83ef220625a409e812703b20bbc1b88c510ede17fc3bb93750f1a19ec361872b0cba022417986e70dee2fb40a1850b17cd0246046806b0712015c26f861327be0fbc881935b12d20f14177838906e231443b780290a8e17fc9ba878d0cf61b0c37281810a620ada046c029024201ac02b84df011a0e2430982ee811b01ac1f88389011a02441c483f1011a1dbc30985ff07120dc401480e70f02038c15b40e787e20fcc06fc0df05460ac476a40df9d3a0aac75440918bfe0fcc3b78029078a037c3c0809101c71b0c48040df87e20fcc68680291baa02442d889b5237e139413e40918d624bf40b782a31d4d01ae02b90a300d602440188011031a2c344bb872b0d3a05dc544409180d6015c01480df02424e3c18387770bfe31443b78029011a0a24145809112021e441e486b10b06506c26b849b06320e8c13489d721822b9ca06804d275e37fa06fc06b0052048402b938f060e1ddc2ff854718a21dbc014808d05120a2c048856b12021ac41e283c925fa15f4a0d8dff074606043cf40918bfe1e0439b8dd5027a049c0ec865d0936160c8df88d0811b17fc1d3928712620c643c090e11e8d01ae7df8057801e00a4090805700d6184c046822f0c762c34014876f25aa0eb416c809129fa4c0415e83f311560e0c54440918ede184c035808d25aa0eb4117863b05c603941d5831b18a2015c04883f3220602e45448a2105fa11c2048c1af0052184c26b836d0e9628844958a8905fa0a142388011017204b46ea408d8052048402b8b0d0052023404894fd214a46441f88e548123023402b806b161a00a404883f11d5e048c157810f234e3742048c05700d61fb4586841107d6) (ReplayFast.packedGroup 6 0x22740859049062e074a0dec06513de06f43d681ca83a727440cf917901ca056a085c065098e01644ac859f029205b40858144837b01944f78093037a07040e5c4c7032306444d941c18bf651720dec4070c9a1914354943d13d503de0de862c81bb024c2fd84990036194c013864500524a4c37280dd01ed06f609e812703b1052e1ba81d88293246c0328908828b23c403288fe822f0ac479f410d91e24a2c4a240f7a13e03da082c3bd13cd03de090808900f6375201cc995007103260498407081652b2063c2fd05f623fa05ac94105fe23c2058c2c122ad02b6261951681130b4c6e9812080ef1cf486f40738eca1d040cf81ed28d2082a036c73f2195002617b800900c1019e0338f65053e3cba033c29705623e3a003d52d034e1da40a48006803b01940824007803a069c585952d0ed2001c3bb91c6800f1da48dc87490c1e0074a3a81a727562c2c2d9952d0006019c87880130bfe151c9368b4b03e21e5c45694fb179a1ca4251806d08c24efc0398701016202d4003407380261d24307801d28ea1da4a968003034e4eac0f88b0b23721e5c25193bf0a8e16cc93685ff29f611840368729169622b403390f1015a02cc003c007179613848f8400786ba073c175814b000e0c2a00ec0f70006151c2d9926d0e92183c0d386b9089213f4039801d0c7622e410a810d039e420c687401d8a8e16cc936800308921d24307801d034e1ae403b952d0bfe1da45a581f1237253ec04481f90e021e8425b84af030623ca044c7690bfe1ddc8e394c50f2101de3b485b31efa11b2033c7690bfe1eb43c787c31efa483c3d440438bfe1cdc06384210d0d001e2ff83010712000c00981a70b66151c04480f10606001c96182cd28561b8c80b8781028a1f7c85e93270b2e0d6418e94fb011e1184801847e800f022400380c9000602240788303060a03c4003808900ee17fc18083890006019c39a9327022e010c188411799a61ed2033c2f701e2001c04480770bfe0c041c4879107361b44a15932700860c443da88b50dce04b408b8b5d00ce25e2096c065011503c62ff94588087000c00981a70b6617fc2a3804329f61e44a1583c30289010e2ff85470e6a1e0432e82d320060d649e084bd0f621b12003c08900ee17fc180838906e2000c0d385b3039e343c132872b0e6a19741039017059a0b4c17b80b90276421c1ac93c104fa1b9c857800719a60b7c37882e10f6a0dbc9fb86130e7606f4032812d01e2010c4db80a4837b203ca3b8757119620843ce8e8d1eaa0d1c63a41498cb2191c8e340898712006203bc5ff06020e2400181a70b661dbc3bb807704fe0b341d6812f0dbe1b642ec93c30032197203bc27f0ede069c2d983ad0bb204bc9e181a70a8e16cc3b783ad0bb204bc2cb8c5103e6178c2ff800303ae0bdc3bb830107120dc40099017112e1e44169872b0e6e02e432e86cf0dce01dc039844528ea23740448149027e334c0dcc16f00ca30445c189b7149105be58a8b19050e2c7a0a4c16f00ca052458a416f981a052635388bd1b463e1c7b58e4504e63d62044c4fb011203540968a490a1e3042096c4fb19a60bdc032812d008504be1b083a680ef01dc1b1412d89b20bdc04480d519a6143c078c06510964ba4518408986b213dc7c8408798d631d413b8c6e80872dd49748b06803325d403289288007004c0d385b30bfe151c00180192286182c30785d70bb2010c0448087075a0aec3da9374810f2db4327864d04d603c4348830b010e4b1ca63802c81e310fc13585470b66069c8a185d90bae1d2c47e86a0808702242a385b3034e00648a185d70bfe4c9c3c680f10a8e16cc0d3801922864c9c22580030c9e192c2ff854f025a50bc2af8d63060234d46af80430ce2104c432881704a60a3c11a897b061504b62a385b3034e450c307860b0c2209f46838301046a34d4163834719fa07ec5988b0316722cdc5958b2d0a2e0f3a078c5470b66069c00c812d22850066044801902fd022e0b78b0c8033006400981a70b66151c5b6876f0e961934045844722de165a00cc08900320c2c00140898712069c24d401980060c1c2ff864f0c9a16cc009801922da3f240448b4b0f6902262d98003003203c400985ff22da0c043a581a70a8e022435886e304d604bc2cb86a11a6a0b6c9a68120825f004c2ff85b30032158c0d3874b000645b407880890dc609ac2a38d0f0efe193c326858b0d32111c0c1889702a6052409782f4829305245ea40898f1e547404485e081e304ec09b8bd6803317fc001801901e21e3c3b78305037903c60c281a70c9e193400981b90dc609ac96381bd0ede03c457390e517f906f6875812103770f141dc83bf169106e60018305046900660018305003105162ff87810dc610aca7d40198c9a192c31f81a700321df411a91c71f921ed200cc0030bfe0c0431f8013028a182c0908227295e0c440e9813f0ef600646e941458c9a192c31f81a70bfe05143bd91c70f6905168c4879081e72e0c0328b00811305140a38bd480071d2c0d387c9000619bc1c480890c1e182c9ae4089800619bc079892f01e6004c00183890a8e16cc0d391430e96165c22380890cde17fc0dc876f0ef6217c0d741b981e6004c00185470b66069c3a58597088e19bc327864d0c9217fc801802d16da0a340d7c931024103ce00980030712))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c3368b1905922c52049c06b1f7e024c0d981630322169439f802106e2239c4758869115e200c86592f10022056c58a406b80d6024a0c8c02902424c54049818b878a2c720b3c33507d65414208415b92f62c5a0a5cc1f0a2630920a4c57b0b12078a0a2c1451ec20a5c7c5414585620a7c7954119906a40ba086c10d05460ac47d5410d9ec20aac79c410b85263612082c251167103e67cb83491e6101564bb810500aa03e42c19519031904164bb898102c203e40c4410185620ad46ec40fd867e0d0c7ae40f981f225da077cb0f01de2c0207cc1c507d503de5898373161d03d62c3858d030103a63878ea681bb00a406d812081b303646f282b51ec9036615880d881b73abc14b8ec881b30abc71240cb819603647dd833d1fad03660658345065e3f1a065ce951cfe0cc474340c9950a0324285850f150503265428a810a42338a063c5a507ae1bb2010c0210031030e16681ae8043091412383a7018600a40908021078a24f2010c021018731444d6802902420ef449940b580662e62049c0b501861b0c122822500520484183802b01264c042ff85b3298a1b944bd86b125fa37fc2648b7707f9030e05a802b0052048418380932602151c2ff85b312d2349c943877d0f0246fca3e84c9070d02d60148121060e00ac04980b50b660b0c49840b5801e51e4183802b011a00a409080930bfe16cc1618dd5016a4dd40ae40b5803634c42d985ff0a8e091405491bf0ad6038439a877b0e6e25ec4c180b50e9a030c145865d018e43949638bfd0059031e2d98547030a07d41528562818702a42d9828d01ea192439086b8816b006c122843320a61bc4146409380622c32043c3c7285e1c9c3c84077a5fa3e32038c2af1e5500ae5f585fb262a16dc11392531f9218a483184fb0a5a021c0328b39165e2ccc9048b30804f33a45888b0d004300a41dc81208037024c30680710bfe0be403b800f003625344a7808d12760084493952301b624fc478911911d622bc80289090b663c42010c01b05f201dc4a6808d1276003c92d894e803701c42ff82f9001e101c05a85a5011a031c2d994fb0ac61cac0b4801b222e030c44f89dd299e272a00dc0710bfe101c06394fb0e5602d42f7805905f20234007801b0056009c010896512ae059c39e8377230e49a44ad84fb12b9031e05a805905f202340388407018e05a4302872b0192255c95c890a8193032417c80b5011a16947c98915279626a2064c071080e031c0b486050e5654fc05a85ef00b20be4046800f12ca032c08040c780e254fc17c80b5011a169400780c7222e030c44f89fb13ba24944349460818f02d402c82f9011a255c90a890a81870be405a808d0b4a00a40908093080e2d7c7c980b9017a030c47d8a4113a902d617c8077005212aa03bc91f00e324ac032807100ee131c0c889ee80ef24ac0388077003600ac32d80290242004401880b50296024c329864d0c8a149c29589fd0dca4b8435489f90da6030c70f40b592c207a40148121120a02f409989c280e3024c203801b0056009c3268645004201c429285290d52031c4a4894512860a8420780b4818f031c04980710a4a248c0a280c91205031e032809300e214a429280c713d627d4064c7b301b9031e03286450c9a024c03885290d52149437584070d4e02d49b3802902421ecc05e8e20816b3c043128fe480e3248c03b81d909e20b9c17080d900e22564032892680e301c449181d909e20b840638065016a253a063c92309e201dc0ec82e705c2036400d802b13de031c2cf818b0191036600d8027005204843d980d90e8d03260ec80e512820514116814922fa07a40ba819502323942063c92303b213c417084070c9a191498a895d028a1aa44f586a70a3e3e8c7f180c726ce0484371890c816b0f8c03283d7028a02d4a1b8f991212147c4ae894280f7019c49883f529e101de038801b0816152401380770052048400880c905a2036c06c80e900b2241403d9393020901ee014812100b204144fe80290242194c322876f03e60eb4372807b251503a6014801b004e0364090840b0ca61524322894d011a24ec47880e92122226c4109119127e4e4c3b781f30dca0eb403d810c81d3101c20584fb0a3204e44a240db8052024c00d8653005610240138645004203e407492e10dca0c1c9ab8038819301dc01481210126006c329802b004e191401085fb0f66088ca60862d26ae1494372918c80ef24ac03b84c701ee024c43f81450bf6548c03289ef13be032406d814881ef024c00d840b0056196c07e903481b705d40f5806513d622644f6889512190326032809310fe0514203801b004e16dc10e91470282036c4f6920113d501de038801b0056009c0108059129e252402c85a51282403444f886900ee24da038c0710cae196c3228797003600ac32d80fd16a101c607b80c9129a00ac010801b004e252400789410ed2024c32d8927201a229c42d810b00e21be405a946b221624ea085c927127e07b4049865b0df2056c27891b901ca13ec84d889b20da080c085819f13a1042e6c4900f139d03de32280930f5a070487e872b0192006c32b802b0cb6102401380211292250c44589450f2e285a064c00f00ca024c00d840913de06f44f6860102162434064852520ae1eb437180f723f1042e032859f0cb6131c02c8959201a) (ReplayFast.packedGroup 6 0xabc7a7412382461002201cded052e3762200d2d71be9048e09180ba84d70f54596407180e237c20fec0e303fa0aa415182931d3649cc6df41fd9d720a7414b8dc124e63a7200bc26b04e6005c0fe43e187c202ea1ffc0d101750fb62618b4287d32fac5be8bdd24b62fb21f3c045009a076a1f0c0a903850f7e4248b0c87bb2c0c59c9233165108de11b8b38859f02ec9ba82cf00950f6e78c82b11d5d0f6628b85210a3a142c5988a23165e431c59943d580ca2c3219ac64106690f4e3b783ac812f02ec04b43cf89ea02ea021c6dd00850eae01081d28433091410c41af98a206bc1d587790636056a1e5c2470e46056a105c02104150bc605d82f082f300840bc42598a9a09620f8c76903e10f260e9878e8097375402543c7a4f21ee21e1c9a11b0d0a0e084828300ca18ca1ddc977130206340b092da85070a0c555429f853e3c9c1588f80853f0a5c14f8f4e876b0ed469482ab1a5d0ed615182b11aad0ece5a180d887430e847d243a987520aac1588d868753365c1518d8a87430ac479b40d187420aa406843a181a20abc74e439f8f1213421cdc58122510866348821886971dbc68940ef80ca03bc58e41bb83760d2c1de83b516590df61c083771942016459e43738cea51121b7cdc7055e3a921b4cb5304650d8e838891303c10d8625f8d9886bb1d241b7435b837a35b21aad17500ca026a1a9c185005900d601a87c680e71d040cf88e500e6239a1a5cb2b00ca31721a2c05916250cf60f9929a8137026c5b9850716cd026e28e850b16c5018638b8deb0c39002604d80090e16018219ac649091e075a174d4f509990a3e1df82e880e715e4218807284ef0bcc17a815304ed0986147826084770a3c11d418b851e062a05bc28f016d0cc6147883082430a3c98540f181e20482197c28f1149028614780a08037006c090402380460482152c28f05490576147815c83870a3c0e14329851e4252190c28f0cc10c761478f2485370a3c14d4317851e1f8a189c48102410c2e147855486130a3c8d34305851e11a2181c28f0aed085610a812085f30a3c5bd420b84160482178c4dd02410bae501812085d34a9c09042df851e51f216ec28f23010b561478744804b0a3c01242d3851e2062168c28f134d0b3e147885e859b11040904235851e08d2165c28f09b50a66147829885930a3c83442c7851e48fa092c28f02490b0e14784d284b30a3c12c4153851e054a160c28f24dd0afe1478cac857b0a3ca8a427b851e09ea15dc28f29ed0ade2b98120854f536c09042a1851e240214ac28f1c0d0a461478cc2851b0a3c52b4289851e47e2127c28f049d0a16147928285030a3c20e427f851e35d2005c28f0015058e0b1812084f31b6409040d781ae048213bc2bb0241033e067812084e70a3c849426f851e427a135c28f2101038614780e084cf0a3c1464265a5121cdc9c540d581aa0482130c5df0bb2179405390690386076a12ac3d52555094ea0981ec84a3423437742498b72023c5eb400180020a4c14b8d28848315ac05480c2847704dc0e14057a6b6060201dcbdf263e2fb2014c23b005204841578039055234a405c92871baa003c9a5803b004e4c5488187850efa054c67480571e6603b405e824080770fe412480390052048415782a91e6202e46ea87b30f0208fc4e98f3300761d4c6ff403b807200a409080b91baa1e143c082af05523cc494386c30d6242cc20e8f1f006200ea124c0390052048415782a91e6202341fc87b3280508ee0148121055e00e4154823b07e63a7202bc0290242015c52980bd1639090652a8a4507be08ac519423f95620df45fd423b8052048405c80392205032e5be8beb161a2fb404685a5093d00e601490a5007102de358903114ad0126014812118120ef458e403980520484a7e93012616012427f829507ea00e2024c0292102005c8c89093084a190c31f930120e653f43d9930b047641fc12081210ede02dc008929b064a012411c83f5060e032c2e082cf166d08e611c82a90556385c71185531b7108ee014907f23224294980930b0c0a00a4090878b07e20fcc00885c1055208e63fe82b512a1062e81886e482331dbc21640cb80520484a7e909321021ecc321801701960c94046818a819700a4852919126164c04a7e80cb023213fa065c029024200e41f880cb053e173a115ca5300b22882112c16507460c82041cba3191e0f7c62c407f8052037c090405d805204844988dd50152009c330800b01c200bc02880df024e04f402e808305563cd471e8e5b1b0e3cdc7e9807f190206dc04683911e61020e7ad8be50a2e2faa02ec0290242037c11282a31e6a39e47208fa51b2e19c402e845301063e541f98fb4810706dc99f8082844b00a4158812084331b240ad401b80363bc205bc01b016d083e00d820e835b006c0d6421580360d6a0f8c01b03e1082e00d84ee840f006c10c411d803604720fdc01b12bd05e600d817883ef006c8ae41ef8036260a0f6c01b15cd07ae00d8b4083cf006c8e341e5803612b20ecc01b11a1075e00d8f6e83ab006c44b41d3803636920e5c01b21c906f600d9088835f006c82a41918036407a0b1c01b202d056e00d865c805b006c016409387e24c6a035c22b0f660ffa013c22503663efc1b8819100d6058c0138b010e7e003c58f83df0126204c3ce85bd0dd2)) (q (ReplayFast.packedGroup 6 0x1b0c3ed839d0df61dbc33d82f30f1a1a3c138410b87860a8c08541979a660a8c6ad410b8216361a081ce5b05263962080c74b228a1a82057c29505d1025618b8180812302443c08005017600049ce8d27012202bc04a810104de001405d939d1686130c2648045009a47944bb810326de1ac2081c00501763dd464e92fc8203001405d81fd015e1ecc11740ffa73a02ec00894bf01fd025605d8005012903fe4be937a81931e143be82de815f009c002939d017602bc87094a1019102be05d8091000a4e740578785004e11cc0fe83f30f8a3d1c3d780ff073200c411b40ff804e0234a0140c9a73a09fc07f818c815f009c002939d0176024c04ac3f303f9024e4c090e312ed024600280c280c33d5c1578e12806f1154356803710cd00be01781970a1e2dca02acd95015e07da00acd111a06154c68f400d89f6032481b8338800b1ecc00284fb001a0c1c1fa83f1017600e43d7801529e21e043be805500c21b5c04980910a42307a049d4f1012a13241f5802123c2024c23d82bb008a0bd40d686fb0d3211dc26b83e8812753c404a84c907d642f49cc90bf0d2a0bd415d84790b72135c1f48aa517d62f745f68b2100b20dea00ac0050f5e1ecc18382db05b2005404984fb00aa410c6158521149d024e287850b0dd22a1a00ac2d905b602ec1fa80050072024c3d787b3001a0c1c1f88f171a3a346c75587850f021df400a82af04ee01546e6834b059209847a382ee81271bfc67d82db05623aaa048ca4b00c3147428f8a5280ab0d34612851b14a5014e222810309e500d601a85070a3a321a01acc7d0a1631e2017c197145d0016029803507ea02ec002802f00aa1ac423581010d8600e43c0877d054200440c6937b055e170202ac0bb07ea001402a800500a600d41fa83f101761b0c00a803901261e143d987af0f020fac177828125f900be00283f5017600e41b7401585b24af41814005806a0fd405d927306ca001416d8198800b02ec1f883f5060e003401a805324e62d0c1b2829b226e01840268005005e0054264809103ae0bd495e87da8123041c77f8eb108223a9471987c71e15001600291e10121075e16c81999d860a5c75240918f0225dc1964061860e014c05d80351686132425c84cb06ca0c7400683f508de0a240d682f50f02018437c84f30afe231431482ee80c300d405d83070512003423782f50f021b9c18e83f5035a1d9c1b28053053644dc0028b430992132c93980b90da20fc417b810f0ad225dc0088713118622bc848832d03ae29945d189b7190d014e01a800d060e0fd41f880bb00a60f9c237876705122d0c1b282f5092213243c08387093a076c74083050b7211dc2c981de80a70664048803501760fc41fa805306de1ecc03040939d4e0abc6e4406185b20b6c1f883f5006a1b4418382f7012608fc58e85a500c108fe36183f107ea02ec02987810efa0a841f5803117d5066604882d928fe00d436180bb07e20fd418381990f661ebc3c0877d054208ec01883cf14a61d4ca9d423b963a02340764199812202ec1f883f5006a014c1b782d905b60c1c1fa83f10f66024e29f874f0a82478c2bf859303324cc40ef409187ea02ec1f88035012a014e162805303b500d601c83f501760244121849901260b6416d800d060e0fd41f880bb015211bc11d802f00a208fc225828d052200d47544291856235e47558e991d464cac3348860847f0c1c049846f00a20fd41f883e7015202ec184823b04861ecc16c82db001a0a4429f91e30afe164c2c88423276e08fc1e786331af508fe05d823f006a00c43198d7885233a941588f0880f315fc2c18078806b0cfc1588e371e2e360478180351d690a3675082b11ddd090e18383f5081202ea0ebd12d1685024e1fa8092801b003416b83f5017600e4a78411b860e2d0c05d4093a9e202ea006c00d02360c1c05d82c321c2024a091c77d0301024e183811b01762d0c1b284c9001a48bc93982d707ea0fc420890b3012611ec97e411b85ae04061fa80bb00ab00e404a400d85ae0fd41f880bb00aa003404a8329024500361f883f500aa16e412183070176040400686b7216602ec26484c30b7211dc2c286dd0235040634b810080ab0b5c1fa80bb1382024c1fa83f105ae02ec0eb81db00a602541f380550afa0524183826f96861d9c265877d2005075e162871f012901561f883f503c600e43c0805525f9048ea7a82c524cd014e33f805304dd046e2dc84c3099212e4265847704c2162c0eb4101846a1a7c26184c908ed00360a481e315d2541c2c7800c812753b47628dc9052e49cc753406b8f66046c091806b0176024c08083ef0121024e05d828d0246024c148407180e20a7420f4291851a01ac14880ba87bf3c9c1578dec85234b5c7c2428d81764c542fd812300d60b648c294350cfa09946cd847300220b6c15f9303051a0fbc7e6428da0260c3c2bf8494824702ec091811b817611cc5a1406b81760dc408d828d00d62d0a146c11b0176048e3d9910282371ecc18380bb08160a3420d822301760dc42058b430bf60a4436882f7024650d46cd811b083a0b6c91c83de8247048c05d441f852e377a20ec0bb06e22d0c2fd88bb1b360abc53883bd275e3d8a209c6c10825106e1b883fa88270c8c33d839c88170ecc05d440996860242203c5fb1336544a080c1011c1e) (ReplayFast.packedGroup 6 0xaf40058723012619d410c87710d5500260058723048e001405d8499008e030c69883b5015201241d283a3054a13040c28335001219d410c83cb0d2a1a5c8b582f3024e0a6c18481070d62088c13e802f006208ac2878c2a801302ec0028185018602a4086809306121c3c79a86630011024e05d8005021a06141f980b908e6009c10f8135075211ec22b8b15183e2ab45c2881b0b4e06dc5af4049800a011c06180a901760ed4698824706620cd40b281f9044a088c0468048808f1e0400540158fb60e940c0400b8016003400280bb002a151c2fe8093008e184410f809f273a13247a3804d0592231414485e52305027e049804707e6002c0068015179a17f400280bb00ba040c0588569118a05842c1821705c6135c04f8324808f00540058091008e02c605d805d001a17f42a38005099212d467a877d0bcd011e005877d002a002c00685fd118a15f42b480bb0122017407387b3012608bc1f98547000a0d840c08153016203d4023814c81eb0b8c26b8ffe8163024c005800d002a2f34002809f8d5e04aa049c00b001a005407380050176024c26480d0812717f42b4816121c2034200ac00b001a027c26484b90996024c00880e7000a02ec05880910fb60e9402e8d0d04b2179ca5f80148163002c006809f099212e4265809301ce001405d92ad01fe01743ed83a50421027e058809381ce1ecc005800507e603f404980050176046c008818d12ee03d40468b37159205d404f820081eb0e640188274812702ec02e800d099612e426484c301261f6c05483a501ea266c081822f01a604d4091920303023bb42c58d2d08f200d2091c247063207641294103801a02ec02e87db074a03d425c84cb0c22179c12c85890a96085c2b2832481fb0fcc00880e70f66002c0068005017602449ce821f099612e404982c3297e27840468b3714ca2b240ba82fd02060a5c73740e780161e14005877d001600340738123000a4e7405d8cf502961ecc1b0818302a63bb41c38ce907fe001405d83f30236009c00880050176274c0f0808d0bd600c42cd87af07ba4cdc29080fc83c3001405d81e10e622cdc64382fd017a143c6fe41e18e622992091c00b01ce003425c81230fb602a41d2899b043606042c781e0843716240f0c0270176070c18481dd07e60782091c00d01ce001405d8d270002048a073c027000a02ec2ea85e302ca0174048939d043609841c489e080bb17942ec85df0baa0e8c0a9400b8176039c00280c3009602a405d87b3048218040058b4312ee0172172c17b05710b763d986be84a309440bb4187830e0d4a16ac6490c960d7c133428196120a02168c38107062a3a131c0270319047e01987ca817f047c52440638a0602fa020cc6f0a1e2972004c45100121c2417382e51cf239047b4804100c61a344308262858b306c2878a4a8577009c87041f187aa2f8208ec67b0f0204720e3c2c500421da483882bb072a0e343c081c70e9207c48dc93bb05b60d741db8088858b00843b49071072a0e340e3915f03e246e43c080c300960b941db835c8577457c1c642b58e6e1cd4001815a85630cec60a429da1c2279214cc5ab00fa1f842844295a5621ce41ce927e8527141c7834111809602840888b42830b0e8415582a31eb5037606e8dfc82d31e0402541158bee2da42d785470042182c896852f04fa105c5e68185039a071423d81eb078e19d424883ab099d02fe2fa80bf0ff61d840b4887302290a460018738851b0cc40334281848a0a2c1ad42778466036a030c061056a0ac46ed42719c120abc7a4426f87020ddc5f84243868a305211fc4c3220508ee36e800c812b0cbc00080948297052c15482af1a5108de1fd800507ed07f62ef85dd0759075e09080ba835b151c85640c987aa2afa014c403053a0f7a012d31b0175003601480bb004a00340644029805200e40068025017606b4012800d273906b600284008337001409541999a6634d42f3414b99f20a8c679400d801a1b0c01280bb0f4e0e74339867b02561b0c05d839d0cf619cc3d3800d004a00141f7813d91760abc7a98f670ea63d8a095c0bb13a637fc3a9910307e6046e08d82af05523cc208dcdf70546376206ec2af1e6d02c600283fe801b02c406e802501761e9c1fe811b05b2104c16d83070019046e16c80bb08264364239830f0afe0b6c27c40dd817602c43d38025000a0342006c00d0ac20dba058c025016202ec01280c9800a00e498d40b180724e72012d27301762d0c0588135004a011419080c9035a0242064c0bb01622d0c190813724e625a2058d2730176046c5a1802701921b0c058800f060e0fdc0cd839d009a087c0eb40c981762d0c01382d501ba349c000812b0f0a1df43c0809101920a647a3821f00a203fa095c0bb12d2037600280bb168604ec06e411b823602ec5a18027029604f409581990d861f6c058800f257a066c1ce804d03af10941774199823602ec9398b43029604f44b580ba829702ec11a90bd023602ec9398b43001e066c0cc81d707fa104c4b4821f024e462c36180b10c7a0e74026867b084a004411d85e900620a8c0a58f5e83af0fcc8bf4199823602ec9398b43004e003c0cd819907e61e040a794cb05ba002c028860508f600447c8899d0fb650cc11d8f071ca205d49b441998176003c11a927305a22d0c1fe812712d2))) (q (q (ReplayFast.packedGroup 6 0x35e2071c66b0daa22c4459908f210a08f420a8ec0809f03843c4808901ae062402786010c561e2404480e101ce12cc06787330c16035c071877b0e02063a071c78901120384027860101ce12f406b806a809f03843c4808901860bdc067873301aa02ec11692ff0b6e07340e781c501761e2405e860b019e0354300854703e2008404389810036013c02491fd24f21ffc07140e786225254a5f40e3828605ba070c15f02c20ebc06fc0bb02fd037613583d500b231ca02ec7b504663b247578f191dce1ef419982ac802b017400a40d99b5200b413640d1817e2c4a05ec5fb23e902de33a83ca805b0a140168781220502c606e82a305523772016c2850cf601343bf8787005a08d41ce80b10d86349c16f402d8efe0a1401680570611029e69380010591015e05480a71a4e00040c0402d8dae1e1c3bf8781009a0a144b48331005a009c272402d92d2091406684c3099200b42a6815f00ad00b602680b921c200b41ba8b4703d6072c169814f06aa466c7d440b18a96000412286c302b502be048821f008901e6094813700f1025e7af82971f1100f6119896a804700f41bb802316262c3c012808d1639008e01e87950d620bdc1e280bb181a2924143851f182205dc1e280bb062a09bc0d38371004202047e083a70936174c1b58319015e16dc1a1833f06823c4c1b1876f02c602247538e631eb2008c97f8097294500f639e802105ee02c45ab82b9078a02ec6068a490b520a1c868851f1822232c46988d521ea41b445f817d0da217fc38a86e702860204109876f205e03cc07881510e6a33ac01e815b17e2000c55540b18e7a2c4c58a8025225e2c72057c7b504663c5204fc0bb182e2d4c05d8a490a3e0e3401082f706e22e0ca3b873d0b52520486890f517fe234c36880810ede174c45f902f07a62c4c38a85e3234a1b9c15c86cf0569027637b8cd481273d941518fb480ff0fcc0224077837a01a2038c1f7272101ae0c48387031d0186131830880ab09bc5f040478ede06ea01fd393045900960238025008a003c2fd89f724aa01840068525007e0bdc02a8b3316720a1c5974055804a018402a804525f64c540c6809c80c3009402280610f15011e012804500e2011c4c2806a808f02ec1e283b9004a0114588807707223674012804507fa4bec023873920261c8c890839a80ef01c4012804525f6011c0c683bb20ca0caa038c0bb008e09ca030c025008a4bec02380210e72192c0574055808a003426185f90c5900fe012803b808a0ff2012c0bb00e20be43d9809322060fbc114804701761ecc010807100aa192401d818b01260be405b802505b60b5c080803f04e23f7c97e838326d100fe17b8071045216bc3d995130076003411180bb0042011c02a86490316003c239931d09f605bc01f83c514862a9404f8be325fa0a6201dc02100e2015432487b3012602ec17c85af0bee08a4111800f08e601dc9ba878f01120fbc13382d500fe0184087832b0075024e038822908e602ec161829d168501de05091bf009501c602380bb04e6024c1f780710f6602ec3c5800d206201dc358813c80ef1ecc038878b001a40c404983ef017608a42fd8d9b07761f6c358807680e3024c1f782f70f6608a40c680110446011c007847301761cac0388b43206202c43bf8365015a12e420385830e720c5c39183a706d60cac16d82dd02de2f745be88cf154902c603887b3017611cc5a185f90f1e4dd43b6828c80e31ecc05d80712062003406c40af8bf60f22038c7b300e2011c05d85fb052901c604983ef05ee1ecc114818d008e003c05d8739250a1c8c19592fd00e20b6c16e8be717c60a1c5f6409f948602f45864093813e00343d9903101261cac114818d0022088c023847301761ce49428723063e0bf413692fd1f5d027e3d984730176012c0618b430bf20b3a049c7b30f161ecc05d800d047e003481885f9017625a400680bb1b361f6c0b882be808f11cc05d809305f219fc341809f000a0114312861f045200440c68046815716dc0f1409f81261a0c9844093847611cc05d8093000a011431280090c3e030c1858110812702ec06c864108e602ec5a185f926ea0a3203fc2d705960d9a02ac5f70f661f0c13281d30f1e0644006404fa10e0cd47fd40498e6a1cdc0ad40458176012402780a9008a0c2401380550fb61dbc02684e4808b001402780490176075c06f86c3000a012402281d70012013c05d80df066220d43c0800d09923b3c7258ed91e8e1b6a022c049009e015400587db24e601148a7800b0f661ebc19e80ca808b0014027804900aa002c00684c30176091402680a9061201140a7837502be4a6c3ed40558092001405d812101bd01467878f031b02093475a4045800a02ec02880df0f0202ec024804f000a014406f83f700aa07443ed8009008a52fc0fa929a808b001405d805101be003402a804907ee0744022812509862f349cd82f310c60a8c0748ea480ab001402780490176014406f8245008a1f6c02a800d09961324004914f07c211cc03f87810502032a03fc0bb0cf6503400882a326f5014612780ba809f001405d80e3009249cc4b54049800a02ec01c80d0808f53d411c804f058e2d0c05580ae805f390c71f85531c55002e01c8009800a002c0b4800b0f02001403f80bb0012001400680c3015203840288b43024e) (ReplayFast.packedGroup 6 0xb2431682c30b6e09b401f9082805700dc01080010ede1dac033931b0efe36a4161832680530efc1dc8a49196e148404b806709864c6a010c001001600dc30080210f021df401780290582267c4dc4029814e4e72010c0370056030a008c00b0041000600580010022008601487b4800300440058037007a0f540dd876f0002008404487810066178c1d6403380421dbc7e485330c0204e42068033173207f49c9403384d603240ca80330c46055c63883150cbd008601080d3025204ec06680710169000601b800b007a09ac0dd83d51f920324008939d0186000405c84b909921e049c9938b173231c418a8772807b00dc305801100161804017939d0186000426184c90efa400c4ce83d503862924020945f078100be01b802b8016189a008c00b006e180400880470f190046008800b037600da008c00b006e18043b7844d132600440d6931b12d2130c25c862d272604ec4c34011801600dc06e8277263625a409d80da801700dc01e8069001600bc3bf8011004a4c6c4b484c3012e00ac1838a650a1e147c64391e118f900ae0469498802300f4017877f001601a401486d7004a008401b86012636130c25c8097005600442a387010092400c0268b3707b21ccc030404d804a0ef46348c67011a01642d28c4d1f262e5a017c00b006e4c6c300800b1b360c8c034803d005200dc261802f012e132426180250c0200447a38bcd2a32013401a857f04f613ca008c0250022150c02b8b3916562cdc303808d07b217ac285859b16522c0c59980732231015e0128031107500be300800b1b36057401b400b80d200f401283e3006e18043c080af000a011400580910efa349c9ce805700020c2495f8181098613240e18f4705660564106899d02160bf4089802e80d301a401b806b07722c42035c3c5006d01a601b83c50c0200dc3b7803d0232024498d84b90056130c04b8d9b0dba1b5c0128021035a179c80181f500ba012403082bb06110186264827d0ac6026c2bf809c80bb1ce4030872304d900f603d80368057176468b81988053003c3b4803700524e7406180010986267403b805d007a01a44b4878100d60f545cc896b02da049c015406b81a61324307818100de01ac1c6897680df09640af8e6880d31eb43178315071e1f1201ec0770052030c9ce84c3006e031401e405d80ee00a402e939d006e030c3b480570c1e02540aa803c80bb0084014939d006e030c3b4805701a6076403b86d70dba06f426480010c1e0604261805d28d60e9c0fa831b03ca064434c86911eea0e540f581c9023d017606187690a0a25a43c08d7303cd00a6034838d006e183c3b4807500f20174014806f00d2021c1be80dc810f017403a808707aa02d2043c0370c1e1da403a807900ba00a4034826e805300a414f813701a603340ed814902f2057c0c0407980ea01a401b8315071e3af414b8ea080eb01d403bc0370c6a06ea03ac06f046604c401b813b028e37bc034806f046200ac1c6826f005100ae01583d50a3a142c8eb8c6a80df008405e811d21f901a602e87490ed200dc9dd80691b1e1da401b91b90dea457c010806f01121e040c886f3037501be3a48769277600dc02e8069034e0d7430780210276001c1db8405049201e4358811f040e09640a2406980420e5418a836d005206c40d5820680bb189c01b405b9626305c5508bf080a32cfc5ff4037806e037a027c63f0c960a42021c16f00ca305c6068287182100de3b7803703ea0eb201bc2570e5600dc3c4808901aa02ec08c8043009e08b4028841104d603241ea8a5d17322004638405181760e52027c04304ae04643c480890042006c153803701ae033c06a80c30176013c02891ed00b616042db83d30eb614fca0e87b480b71dbc1d681a50bbe17643ad805b03be0774097806880b718949a74051834a05ac9d485b9219a0f4c09790872895013e12b876f2931010e12b80370176010c84b838d065607c2021c7890112008400d81b1069e095c01b827d0a8e046402d82a70ede0e5c06a80c3017618041e985d9008654842d982b5000e12f41b993c10f6a07c48fe826905c2013c02e80511cea38b40518e6c80bb01bc02e8e6080df017473287091cc5017619f8e6b1d0a01bc739404f8186022405c804f00ba0d041a38f4d0e123d3a02ec34706823d2a027c051068e013a028c2f702de0b14032809e809f3ca4790825f056d010e06a80bb045a07c41ca8410806f1e2404480d701c200dc3088021031e4384a4680df04ae07cc19a83af056a541201bc789017600dc028878901120384027801b0176035401b823301ae06240d2818f291a16cc021873500ba183c3b48797038e4f0403b81e280bb02ec3c4808901aa00dc300849900ba1ed4153808680a31e2c8c481be809f1e2401b82470176022406a823318a201d44b8403781c2013c12b90cf0f12022406b80e1009e095c0c4876f054e180401b8625099a1d6c24783af26c6541415a818e806f1e2404480e125fe1e24044860101c2039c27d912d224e035c027825703121dbc05d80bd01860bdc06a80b903e2008401b81d102ce0ad49e086e7037100de3c4808901ae03840278257031216dc305912d0086151c3b78601004207bca2280e709661c040ea83970156016c01080bb0a9e1e240d98499071a0ad413486b500a2038c7518ea7006e)) (q (ReplayFast.packedGroup 6 0x1dbc0068065003a2e0c00d85fb001e1e542da93a7087a515c2f184930dce1bdc02d81af16161d7422f8681016e40ba00fc005001e1e540068065003a2e0c9fc8bff00323044374805b17c20f140b980e504290076002800d00ca006c60785fb001e21fc82c8c11181a51dc39e85ad0a0206d200dc0050bf60034032853300362e0c43f822120b2304460686b128ee0a4a00dc005001e00340328fc915564fe45ff84590599005612583931f9d003e002800f002a00340328c1728ee1ac400d801d0b5e00643d68769017a3df41768279041e05fa00ec005181a303c2898c13081e1eb487e943b0e563f8c1d8852d1821006e002800d00ca0054606800f181e305c05f8a490036304c87e80bd0e561b4476b401b800a003c0068065017e305c00a86b128ee182c2fb85af00361da4003835900aa0e34706401b800a16bc2fb800d00ca292400780bf182e005435894770c160a0c04c8d6f0ed20d6200ac005001a019460b80150b6a14d43d69512802b0014006806517c2003c6078c17149217ec3d690fd017a070433d86d1182206b42428b8328ca0072007c005001a019460b800500ca1eb422c8312801b0014589800d162e003c58f87ad0ed20a3c1ea400f801e2a24309801b002a029200dc005001a2c5c589800f15123f243f585b70f2a44b48a38042802b00140068b17002a1e24589800f15123f2451085b700320f5c1048b190a4a47f489389bd003615340d0801f088606748358b15275e147c7ed401f800a003458b8b13001e2a247e487eb00121fd4a384015800a2c4c008c3bf07a9003e0028b13070a00443f5801e801b0014589800f0f5a2c7c00a87eb001a2a241c2801fa86e0f345808b1104260efc586400d800a003c00a8a210a362c4c3f587ad163e17ec3058613003e00940138b1b16d22c2c12d8b0d02fe0efc0068b190a524e8421e80a50f9a23841a48193033e02047a584ed025e0022006c025002a288400787ad001a2c7a013c005004a007c0078b13002a1fac51087ad163e12642a78027163200360028b1304122c04414800d0011009e00285fb1626184c9d080a5079a417458886a30ede1a02012c00516260e041ea401f800a003c00a8a210a362c4c3f587ad163e2c5435893af0086007c1f2855c803f0014589873d21a241744658b01104227cc9cb8050802b003c3d68b1f0bf6004454485b7044e418ca4a8b150a5a482458c4011800a17ec5898011162a416407993cf161900460028b13070a1cf486888cb10d221f458c887f279a03ca007c0050bf62c4c0078b1f247a00445108b4716d62a249d78385072a3f52008c005001e2c7c05e90fd0cf62c4c00c82ff002209e40de9140801f00142fd800f28ba2c5400a851516260bfc008800516264ebc358801f00a20f447ef401f800a2c4c35893af0ede0bac07983d70ab900562fd800f28ba2c54510852d0a261ac49d78fee801f00142fd8b131632003c5108b4716d61ba45448b152376263444187f70012203447495271622538c07983d7223e17243cd400f800a2c4c08487eb000a2c4c2fd84990212007c58c86130022003c028876507a21cf43cc88eb098a005200fd2550a7618b200ac00516260f348f58385014a2a22008c0050212126431380c10345003e002876f16260bac10480f2801b0014891808a801700142ca87aa801300144638b0e800b00e40128005060e0024002821f0075002600780110196002c01d8005004e02ec03f8009106a117c01589810656012c0c6855f222609fa005c0bb12d200a40cb935b2206036400a800c800b02ec01c800b000a01fc02280090f661ebc0088c51074e117c3b7929b257e02cc96a801f001a1b0c36e802b0f0200bc0188033033600b435581fb0d2e5102019cd0f070e0a840c384bb00a600d40584031805e002c00280390176207c15480bb001600bc01c8005103e0abc799402f80161ecc3d7807f008a004401c800925364b5405d83a701660c240e185db003e1dbc95f800500560fa200fc00b008a1ecc008803900124a6c96a83a701661dbc95f87af00fe001405d804b22c602845a1830903862c9419585db0059002e00f802f07de00e405d9103003e00bc1f78039017600a400684b90996004400586dd272606b46cd400b801602a405d8767001a00bc012822f164a007c1c484cb002200e400786dd1b3601741f4402f80160ff416b80bb05b600e41ed8eaf1d6e3c7400682af093237445e783ed0992360c786805f1e09002e01c801f0176002c4b4401f8022007c01c80bb0ede00ba00fc025046e003401c801f07f200443b792bf00020b5c1b3800f017603b41e283e8803f004400686011b360fe4008800d0dba1b5c1e5803900020b6401887230e72214c13e822f000616cc19281a1003d00c6a82804f0c7608ba017c44d076500b60828031010500a604982ab022d0046014801080570cac0168980805302ec1dc93188023004498880ba8023003c588804d0175002e1f780da800300a40108001001600dc0088fc9078a0b44015829f0f020eea015c0211f92002c1ca4011802200a60108001001600dc033931b12d204fc094813b0972025c94783bf078a2d7428e850b16aa462c5ac4021805e00840158001001600dc014842d04ed00be010802b132618043c6844d0002002c01b860b035a4c6c26184b9015a) (q (ReplayFast.packedGroup 5 0x140008065161a000c58f821301e60f5c00680071512069c005849b001e0da4105400f87023ba2005c005042603cc000806500062c7c00682b106e20bc439580c6800f0014040800100ca000c58f800d056206cc2d3821301e608c410283d7032a475469e8617161a23ac1bf879b26b23ba437382f727d5000e002800100ca003415880071512002c07980030e92003c6b6941d0dce2c6420c816d1441003e002817e8007000c005c005000201940038a89001a06a40078b110eea07cc31a894705d63bac00582db05f600241bc8b0d0716425c00b80f8801f00141cb817e800f0014000800704a20f52003c005000201943b4800d0562006407980032916001c8dc8b1916361b9c28584e7201a288444d906d10f62cec5888845161a0efc10a4003800200340774001800a2c4c0068243056220bc44f8869113620f48368001001e2aac5c181e90032000c5ff80131826151c00385ff17e20e345f0805501d621640cf873f06a2059c03682030e560cdc1198c0d01ca343c1ab808f030e071412e93b480270014589800d11820ac2001c00500022c4c0068243056220bc44e9049113641b40078aab17064764004800700050006002800d05622c4c417889d20920004001cc1317a22f82000c005001a090c5c182b1162617bc60b889117fe1dbc417889f10d2496c004873d0b4a003c555801916da1ddc2ff800300260c0499a872b00921d641b8800517c21dbc0078aab034e0064129828b0ef207b42c88001002a0dd40428b4e802b0014589801926260f140b18088801f0014006824317064f4c589400d800a0034032800f1706050c002806508b2084a007c005001a019400a8a49003606cc00781ff03d208b400e8c0d028230444049410803b00140d98a49089601f404c86b128ee35fa00dc005001a0194555801b000a0034032801514922f840a183c5003a14a42978c11181e0084031801e80430014006806518222f8400a8a49182605ec3fd801f84262e0a00ec005001a01945f085fb078a050c2db80150c5208745c181e9010200746098133017203441cf908b00410076002800d00ca2f841e281430b6e17ec00a8a490102544c3b7860b022a0c0460780bf06b2146c6ee808906921e0470d401b800a003c0068065155616dc00a860b0e7a51dc2fd8be102860f14011876f0102006c180800106b24e7200dc00500ca304c1728558802b0014007800d00ca17ec00d8c0f002a2aac2db9063044e18a4606852d2412304200ac005001e0034032801d170606cc00d8c0f27f22ffc00f852d01f6009460686b128ee144c00a8005001a019400c84590429009600280fb0a5a) (ReplayFast.packedGroup 1 0x14000812d000600440004003800a185c186821301e600040328003163e2c34003800901ee48640cf8254800f)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33094 : (runProg 6 (evenMask 217) (s33094,get4 s33094 0) p33094).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H3_R1_H2_R1_H3_R1_H3_R1.H1 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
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
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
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
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4286 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4433 := (m.poolC true [25, 35] [16] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6281 := (m.poolC false [15, 54] [40] 0 0 (by decide))
  have Z6282 := (m.poolC false [15, 54] [40] 1 0 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6286 := (m.poolC false [15, 57] [40] 1 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h16 h20 h30 h56 h60 h64 h78 h84 h87 h90 h95 h120 h124 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have good : Claims4 f s33094 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3458,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z741,Z4676,Z741,Z741⟩,⟨Z1678,(R (R Z5364 u20 20) u84 84),Z1678,Z1678⟩,⟨(R u126 (R u109 Z2363 109) 126),Z6978,(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩⟩,⟨⟨(R Z164 u20 20),Z3686,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u87 Z1071 87),Z4876,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1889,(R Z5627 u90 90),Z1889,Z1889⟩,⟨(R u113 Z2556 113),Z7246,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u87 Z343 87),Z4016,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1222 u20 20) u23 23),(R (R (R Z5057 u20 20) u78 78) u84 84),(R (R Z1222 u20 20) u23 23),(R (R Z1222 u20 20) u23 23)⟩,⟨(R u56 Z2052 56),(R Z6168 u64 64),(R u56 Z2052 56),(R u56 Z2052 56)⟩,⟨(R u56 Z2844 56),(R Z7378 u16 16),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨Z484,(R (R Z4288 u20 20) u84 84),Z484,Z484⟩,⟨(R u60 Z1426 60),(R (R Z5197 u20 20) u84 84),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u107 Z2229 107),(R Z6775 u16 16),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u126 Z3195 126),Z7593,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z812,(R (R (R Z4752 u20 20) u78 78) u84 84),Z812,Z812⟩,⟨Z1774,(R (R Z5389 u20 20) u84 84),Z1774,Z1774⟩,⟨Z2479,(R Z7030 u64 64),Z2479,Z2479⟩⟩,⟨⟨(R u1 Z200 1),Z3761,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1105,Z4931,Z1105,Z1105⟩,⟨Z1961,Z5667,Z1961,Z1961⟩,⟨Z2626,(R Z7297 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R Z378 u16 16),Z4100,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R Z1301 u90 90),(R (R Z5089 u78 78) u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨(R u56 Z2069 56),(R (R Z6289 u16 16) u64 64),(R u56 Z2069 56),(R u56 Z2069 56)⟩,⟨(R u113 Z2921 113),Z7405,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z542 107),Z4368,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1477,(R Z5241 u90 90),Z1477,Z1477⟩,⟨(R u43 Z2246 43),Z6863,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3239,(R Z7672 u64 64),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3578,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R (R Z4784 u20 20) u84 84),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1819 107),(R Z5437 u90 90),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),Z7114,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨Z1131,(R Z4982 u90 90),Z1131,Z1131⟩,⟨Z1984,Z5742,Z1984,Z1984⟩,⟨(R u113 Z2713 113),(R Z7325 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z396,(R Z4152 u78 78),Z396,Z396⟩,⟨(R u30 Z1319 30),(R Z5130 u78 78),(R u30 Z1319 30),(R u30 Z1319 30)⟩,⟨(R Z2101 u120 120),Z6410,(R Z2101 u120 120),(R Z2101 u120 120)⟩,⟨(R u43 Z3018 43),Z7434,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z590 u16 16),(R Z4448 u90 90),(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u30 Z1531 30),Z5279,(R u30 Z1531 30),(R u30 Z1531 30)⟩,⟨(R u45 Z2306 45),(R Z6920 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3322,(R Z7717 u64 64),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3633,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z958 u20 20) u23 23),(R Z4830 u90 90),(R (R Z958 u20 20) u23 23),(R (R Z958 u20 20) u23 23)⟩,⟨Z1864,(R Z5600 u90 90),Z1864,Z1864⟩,⟨(R u49 Z2524 49),Z7196,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R Z298 u78 78),Z3880,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1184 87),Z5006,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2018,Z5806,Z2018,Z2018⟩,⟨Z2779,(R Z7347 u16 16),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z440 65),Z4236,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1390,(R Z5157 u78 78),Z1390,Z1390⟩,⟨Z2202,(R (R Z6628 u64 64) u95 95),Z2202,Z2202⟩,⟨(R u45 Z3117 45),Z7479,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z615,Z4520,Z615,Z615⟩,⟨(R Z1594 u23 23),(R (R (R Z5342 u20 20) u84 84) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u109 Z2325 109),Z6942,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3394,(R (R Z7816 u64 64) u95 95),Z3394,Z3394⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3464,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R Z749 u16 16),Z4734,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5368 u20 20) u84 84),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6993 u95 95),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨Z176,Z3710,Z176,Z176⟩,⟨(R u87 Z1082 87),(R (R (R Z4905 u20 20) u78 78) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 Z1899 45),(R Z5637 u90 90),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2575,Z7255,Z2575,Z2575⟩⟩,⟨⟨Z353,(R Z4052 u78 78),Z353,Z353⟩,⟨Z1241,(R Z5067 u78 78),Z1241,Z1241⟩,⟨Z2056,(R Z6236 u16 16),Z2056,Z2056⟩,⟨(R u56 Z2852 56),(R Z7384 u16 16),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R (R Z4312 u20 20) u84 84),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1445,(R (R Z5201 u20 20) u84 84),Z1445,Z1445⟩,⟨(R u107 Z2234 107),Z6787,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u126 Z3205 126),(R Z7622 u64 64),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3519,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z822,(R Z4759 u78 78),Z822,Z822⟩,⟨Z1779,(R (R Z5397 u20 20) u84 84),Z1779,Z1779⟩,⟨Z2483,(R Z7036 u64 64),Z2483,Z2483⟩⟩,⟨⟨(R u65 Z226 65),Z3765,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u30 Z1109 30),(R (R Z4941 u20 20) u84 84),(R u30 Z1109 30),(R u30 Z1109 30)⟩,⟨Z1966,Z5693,Z1966,Z1966⟩,⟨(R (R Z2675 u120 120) u124 124),(R Z7303 u16 16),(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z382,(R (R (R Z4126 u20 20) u78 78) u84 84),Z382,Z382⟩,⟨Z1306,(R (R Z5115 u78 78) u90 90),Z1306,Z1306⟩,⟨Z2080,Z6302,Z2080,Z2080⟩,⟨Z2942,Z7417,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R Z4424 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R Z1514 u94 94) u95 95),Z5249,(R (R Z1514 u94 94) u95 95),(R (R Z1514 u94 94) u95 95)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z6872,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R Z3262 u95 95),(R Z7677 u64 64),(R Z3262 u95 95),(R Z3262 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3585,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z883,(R (R Z4789 u20 20) u84 84),Z883,Z883⟩,⟨Z1833,Z5475,Z1833,Z1833⟩,⟨(R u113 Z2511 113),(R Z7173 u16 16),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z272,Z3854,Z272,Z272⟩,⟨Z1140,(R Z4986 u90 90),Z1140,Z1140⟩,⟨Z1988,Z5761,Z1988,Z1988⟩,⟨(R u113 Z2720 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z400,(R Z4166 u78 78),Z400,Z400⟩,⟨(R u30 Z1325 30),(R Z5138 u78 78),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6430,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u107 Z3044 107),(R Z7445 u95 95),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z597,(R Z4467 u90 90),Z597,Z597⟩,⟨(R (R u30 Z1541 30) u62 62),(R (R (R Z5314 u20 20) u84 84) u90 90),(R (R u30 Z1541 30) u62 62),(R (R u30 Z1541 30) u62 62)⟩,⟨(R u45 Z2311 45),(R Z6927 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3328,(R Z7732 u64 64),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3642,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z979 87),Z4838,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1873,(R Z5607 u90 90),Z1873,Z1873⟩,⟨(R u49 Z2528 49),(R Z7201 u64 64),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z304,Z3884,Z304,Z304⟩,⟨(R u87 Z1193 87),Z5013,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2028,Z6005,Z2028,Z2028⟩,⟨(R u56 Z2795 56),(R (R Z7354 u16 16) u95 95),(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z459,(R (R Z4256 u20 20) u84 84),Z459,Z459⟩,⟨(R Z1408 u95 95),(R Z5164 u78 78),(R Z1408 u95 95),(R Z1408 u95 95)⟩,⟨Z2206,(R Z6688 u64 64),Z2206,Z2206⟩,⟨(R u126 (R u109 Z3134 109) 126),Z7508,(R u126 (R u109 Z3134 109) 126),(R u126 (R u109 Z3134 109) 126)⟩⟩,⟨⟨(R u45 Z622 45),Z4552,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1630,(R (R (R Z5346 u20 20) u84 84) u90 90),Z1630,Z1630⟩,⟨Z2329,Z6959,Z2329,Z2329⟩,⟨Z3403,Z7833,Z3403,Z3403⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3489,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z773 u95 95),Z4740,(R Z773 u95 95),(R Z773 u95 95)⟩,⟨Z1754,(R (R Z5375 u20 20) u84 84),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7000 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨(R Z188 u84 84),Z3719,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1096,(R Z4912 u78 78),Z1096,Z1096⟩,⟨(R u109 Z1925 109),Z5653,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2602 113),(R Z7282 u64 64),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z359,(R Z4070 u90 90),Z359,Z359⟩,⟨Z1275,(R (R (R Z5077 u20 20) u78 78) u84 84),Z1275,Z1275⟩,⟨Z2060,(R Z6266 u16 16),Z2060,Z2060⟩,⟨(R (R u56 Z2861 56) u64 64),(R Z7389 u16 16),(R (R u56 Z2861 56) u64 64),(R (R u56 Z2861 56) u64 64)⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R Z4320 u90 90),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R (R (R Z1463 u84 84) u90 90) u124 124),(R Z5209 u90 90),(R (R (R Z1463 u84 84) u90 90) u124 124),(R (R (R Z1463 u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2238 107),Z6806,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u126 (R Z3209 u94 94) 126),Z7646,(R u126 (R Z3209 u94 94) 126),(R u126 (R Z3209 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3546,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z826 u78 78),(R Z4767 u78 78),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1784,(R (R Z5407 u20 20) u84 84),Z1784,Z1784⟩,⟨(R u49 Z2490 49),(R (R Z7060 u16 16) u95 95),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3810,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u30 Z1113 30),(R (R Z4947 u20 20) u84 84),(R u30 Z1113 30),(R u30 Z1113 30)⟩,⟨Z1972,Z5709,Z1972,Z1972⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7314 u16 16),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z387,(R (R Z4137 u78 78) u90 90),Z387,Z387⟩,⟨Z1311,(R (R Z5119 u78 78) u90 90),Z1311,Z1311⟩,⟨Z2088,Z6336,Z2088,Z2088⟩,⟨(R u60 Z2962 60),Z7424,(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u107 Z558 107),(R Z4428 u90 90),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1518 u95 95),Z5259,(R Z1518 u95 95),(R Z1518 u95 95)⟩,⟨(R u107 Z2270 107),(R Z6901 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3300,Z7682,Z3300,Z3300⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3613,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z907 u20 20),(R (R Z4793 u20 20) u84 84),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1849,(R Z5589 u90 90),Z1849,Z1849⟩,⟨(R u113 Z2515 113),(R Z7182 u16 16),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z285,Z3861,Z285,Z285⟩,⟨(R Z1145 u94 94),Z4995,(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨Z1992,Z5768,Z1992,Z1992⟩,⟨Z2734,(R Z7337 u16 16),Z2734,Z2734⟩⟩,⟨⟨Z405,(R (R Z4192 u20 20) u84 84),Z405,Z405⟩,⟨Z1365,(R Z5142 u78 78),Z1365,Z1365⟩,⟨Z2173,(R Z6446 u64 64),Z2173,Z2173⟩,⟨(R u60 Z3056 60),Z7451,(R u60 Z3056 60),(R u60 Z3056 60)⟩⟩,⟨⟨Z605,Z4476,Z605,Z605⟩,⟨Z1576,(R (R Z5318 u20 20) u84 84),Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R (R Z6931 u16 16) u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3351,Z7755,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3656,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z986 u84 84),Z4851,(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R Z5611 u90 90),Z1879,Z1879⟩,⟨(R u49 Z2532 49),Z7216,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u87 Z329 87),(R Z3980 u78 78),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u95 95),Z5023,(R (R u87 Z1198 87) u95 95),(R (R u87 Z1198 87) u95 95)⟩,⟨Z2043,(R Z6028 u64 64),Z2043,Z2043⟩,⟨(R u87 Z2829 87),(R Z7359 u16 16),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z470,(R (R Z4270 u20 20) u84 84),Z470,Z470⟩,⟨Z1413,(R Z5172 u78 78),Z1413,Z1413⟩,⟨(R u43 Z2216 43),(R Z6730 u64 64),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u109 Z3143 109),Z7568,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u109 Z659 109),Z4572,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1669,(R (R Z5353 u20 20) u84 84),Z1669,Z1669⟩,⟨(R u45 Z2334 45),Z6966,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3433,Z7837,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3496,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z808,Z4744,Z808,Z808⟩,⟨Z1769,(R (R Z5382 u20 20) u84 84),Z1769,Z1769⟩,⟨(R (R Z2458 u16 16) u64 64),Z7023,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨(R Z192 u84 84),Z3756,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1101,(R Z4916 u78 78),Z1101,Z1101⟩,⟨Z1943,Z5658,Z1943,Z1943⟩,⟨(R u113 Z2613 113),(R Z7293 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z366,Z4080,Z366,Z366⟩,⟨Z1292,(R (R (R Z5081 u20 20) u78 78) u84 84),Z1292,Z1292⟩,⟨Z2064,(R Z6281 u16 16),Z2064,Z2064⟩,⟨Z2893,(R (R Z7394 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R u43 Z522 43),Z4336,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u30 Z1467 30),(R Z5237 u90 90),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨Z2242,Z6833,Z2242,Z2242⟩,⟨(R Z3234 u64 64),(R Z7661 u95 95),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3559,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4773,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1801 43),(R Z5433 u90 90),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2498 49),(R Z7065 u16 16),(R u49 Z2498 49),(R u49 Z2498 49)⟩⟩,⟨⟨Z247,Z3823,Z247,Z247⟩,⟨Z1124,Z4959,Z1124,Z1124⟩,⟨Z1979,Z5716,Z1979,Z1979⟩,⟨(R u49 Z2688 49),(R Z7320 u16 16),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z392,(R Z4142 u78 78),Z392,Z392⟩,⟨Z1315,(R (R Z5126 u78 78) u90 90),Z1315,Z1315⟩,⟨Z2097,(R Z6400 u64 64),Z2097,Z2097⟩,⟨(R (R Z2996 u90 90) u124 124),Z7429,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨(R Z586 u16 16),(R Z4436 u90 90),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u30 Z1524 30),Z5267,(R u30 Z1524 30),(R u30 Z1524 30)⟩,⟨(R u107 Z2277 107),Z6913,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨Z3318,(R Z7687 u64 64),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z87,Z3618,Z87,Z87⟩,⟨(R Z932 u84 84),(R Z4826 u90 90),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1858,(R Z5593 u90 90),Z1858,Z1858⟩,⟨(R u113 Z2519 113),Z7189,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3866,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1177 87),Z5002,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1996,Z5789,Z1996,Z1996⟩,⟨(R u126 Z2769 126),(R Z7341 u16 16),(R u126 Z2769 126),(R u126 Z2769 126)⟩⟩,⟨⟨(R u1 Z414 1),Z4216,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,(R Z5150 u78 78),Z1385,Z1385⟩,⟨Z2178,Z6480,Z2178,Z2178⟩,⟨(R (R u60 Z3075 60) u64 64),Z7474,(R (R u60 Z3075 60) u64 64),(R (R u60 Z3075 60) u64 64)⟩⟩,⟨⟨Z611,Z4496,Z611,Z611⟩,⟨Z1584,(R (R Z5322 u20 20) u84 84),Z1584,Z1584⟩,⟨(R u109 Z2321 109),Z6936,(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3372,(R Z7768 u64 64),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3679,Z139,Z139⟩,⟨(R Z1065 u23 23),Z4867,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1885,(R Z5618 u90 90),Z1885,Z1885⟩,⟨(R u113 Z2552 113),Z7234,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z335,Z4002,Z335,Z335⟩,⟨Z1215,Z5036,Z1215,Z1215⟩,⟨Z2048,Z6054,Z2048,Z2048⟩,⟨(R u87 Z2833 87),(R (R Z7372 u16 16) u95 95),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z477,(R (R Z4278 u20 20) u84 84),Z477,Z477⟩,⟨Z1419,(R Z5182 u78 78),Z1419,Z1419⟩,⟨(R u43 Z2225 43),(R Z6764 u16 16),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u109 Z3151 109),(R Z7577 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R Z665 u78 78),Z4604,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1673 u94 94) u95 95),(R (R Z5357 u20 20) u84 84),(R (R Z1673 u94 94) u95 95),(R (R Z1673 u94 94) u95 95)⟩,⟨(R u109 Z2357 109),(R Z6974 u95 95),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3439,(R Z7848 u64 64),Z3439,Z3439⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3460,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z746 u16 16),Z4692,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5365 u20 20) u84 84),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6980,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R Z165 u20 20),Z3688,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨(R u87 Z1072 87),Z4878,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1890,(R Z5631 u90 90),Z1890,Z1890⟩,⟨(R u113 Z2557 113),(R Z7247 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u87 Z345 87),Z4020,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1229 87),(R (R Z5060 u78 78) u90 90),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2053,(R Z6170 u16 16),Z2053,Z2053⟩,⟨(R u56 Z2846 56),(R Z7379 u16 16),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨Z485,(R (R Z4292 u20 20) u84 84),Z485,Z485⟩,⟨(R u60 Z1429 60),(R (R Z5198 u20 20) u84 84),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u107 Z2230 107),(R (R Z6778 u16 16) u64 64),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u126 Z3196 126),Z7595,(R u126 Z3196 126),(R u126 Z3196 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z813,(R (R Z4755 u78 78) u90 90),Z813,Z813⟩,⟨Z1775,(R (R Z5391 u20 20) u84 84),Z1775,Z1775⟩,⟨Z2480,Z7032,Z2480,Z2480⟩⟩,⟨⟨(R u1 Z206 1),Z3762,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u30 Z1106 30),(R (R Z4937 u20 20) u84 84),(R u30 Z1106 30),(R u30 Z1106 30)⟩,⟨Z1962,Z5671,Z1962,Z1962⟩,⟨Z2628,(R Z7300 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z379 u16 16),Z4104,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R Z1302 u90 90),(R Z5093 u78 78),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2076,(R (R Z6292 u16 16) u64 64),Z2076,Z2076⟩,⟨(R u113 Z2928 113),Z7411,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4421 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1509,(R Z5242 u90 90),Z1509,Z1509⟩,⟨(R u43 Z2247 43),Z6869,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3258,Z7673,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3579,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R (R Z4786 u20 20) u84 84) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1827 107),(R Z5438 u90 90),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),Z7116,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z267,Z3831,Z267,Z267⟩,⟨Z1133,(R Z4983 u90 90),Z1133,Z1133⟩,⟨Z1985,Z5746,Z1985,Z1985⟩,⟨(R u113 Z2714 113),(R Z7326 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z397,(R Z4156 u78 78),Z397,Z397⟩,⟨(R u30 Z1320 30),(R Z5131 u78 78),(R u30 Z1320 30),(R u30 Z1320 30)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6418 u95 95),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u107 Z3037 107),Z7440,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4452 u90 90),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R u30 Z1533 30),Z5284,(R u30 Z1533 30),(R u30 Z1533 30)⟩,⟨(R u45 Z2307 45),(R Z6922 u16 16),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3323,Z7718,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3635,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R Z959 u20 20) u23 23),(R Z4831 u90 90),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,⟨Z1866,(R Z5601 u90 90),Z1866,Z1866⟩,⟨(R u49 Z2525 49),Z7197,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R Z299 u78 78),Z3881,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1186 87),Z5007,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2020,Z5818,Z2020,Z2020⟩,⟨(R u126 Z2780 126),(R Z7350 u16 16),(R u126 Z2780 126),(R u126 Z2780 126)⟩⟩,⟨⟨(R u65 Z446 65),Z4250,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1394,(R Z5158 u78 78),Z1394,Z1394⟩,⟨Z2203,(R Z6652 u64 64),Z2203,Z2203⟩,⟨(R u45 Z3119 45),(R Z7482 u64 64),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z616,Z4524,Z616,Z616⟩,⟨Z1625,(R (R (R Z5343 u20 20) u84 84) u90 90),Z1625,Z1625⟩,⟨(R u109 Z2326 109),Z6944,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3395,Z7818,Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3465,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z750,(R (R Z4735 u20 20) u84 84),Z750,Z750⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5372 u20 20) u84 84),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6995,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z178,Z3712,Z178,Z178⟩,⟨(R u87 Z1083 87),(R (R Z4908 u78 78) u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 Z1905 45),(R Z5638 u90 90),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u49 Z2576 49),(R Z7256 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z354,Z4056,Z354,Z354⟩,⟨(R (R Z1253 u84 84) u120 120),(R (R (R Z5073 u20 20) u78 78) u84 84),(R (R Z1253 u84 84) u120 120),(R (R Z1253 u84 84) u120 120)⟩,⟨(R u56 Z2057 56),(R Z6242 u16 16),(R u56 Z2057 56),(R u56 Z2057 56)⟩,⟨(R u56 Z2853 56),(R Z7385 u16 16),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4317 u90 90),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1460 u84 84) u90 90),(R (R Z5202 u20 20) u84 84),(R (R Z1460 u84 84) u90 90),(R (R Z1460 u84 84) u90 90)⟩,⟨(R u107 Z2235 107),Z6789,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u126 (R Z3206 u94 94) 126),Z7623,(R u126 (R Z3206 u94 94) 126),(R u126 (R Z3206 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3521,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z823,(R Z4760 u78 78),Z823,Z823⟩,⟨Z1780,(R (R Z5398 u20 20) u84 84),Z1780,Z1780⟩,⟨Z2484,Z7041,Z2484,Z2484⟩⟩,⟨⟨(R u65 Z227 65),Z3769,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u30 Z1110 30),(R (R Z4942 u20 20) u84 84),(R u30 Z1110 30),(R u30 Z1110 30)⟩,⟨Z1967,Z5697,Z1967,Z1967⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),(R Z7304 u16 16),(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z383,(R (R (R Z4128 u20 20) u78 78) u84 84),Z383,Z383⟩,⟨(R u30 Z1308 30),(R (R Z5116 u78 78) u90 90),(R u30 Z1308 30),(R u30 Z1308 30)⟩,⟨Z2082,Z6304,Z2082,Z2082⟩,⟨Z2946,Z7418,Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),(R Z4425 u90 90),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R (R Z1515 u94 94) u95 95),Z5251,(R (R Z1515 u94 94) u95 95),(R (R Z1515 u94 94) u95 95)⟩,⟨(R u43 Z2251 43),(R Z6873 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R Z3263 u95 95),Z7678,(R Z3263 u95 95),(R Z3263 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3598,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z904 u20 20),(R (R Z4790 u20 20) u84 84),(R Z904 u20 20),(R Z904 u20 20)⟩,⟨Z1837,Z5498,Z1837,Z1837⟩,⟨(R u113 Z2512 113),(R Z7176 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z276,Z3858,Z276,Z276⟩,⟨(R Z1142 u94 94),(R Z4990 u90 90),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨Z1989,Z5762,Z1989,Z1989⟩,⟨(R u113 Z2725 113),(R Z7333 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z401,(R Z4168 u78 78),Z401,Z401⟩,⟨(R u30 Z1326 30),(R Z5139 u78 78),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6434,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u107 Z3045 107),Z7447,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨Z599,(R Z4468 u90 90),Z599,Z599⟩,⟨(R (R u30 Z1544 30) u62 62),(R (R Z5315 u20 20) u84 84),(R (R u30 Z1544 30) u62 62),(R (R u30 Z1544 30) u62 62)⟩,⟨(R u45 Z2312 45),(R Z6928 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3335,(R Z7742 u95 95),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3651,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z980 87),Z4839,(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1875,(R Z5608 u90 90),Z1875,Z1875⟩,⟨(R u49 Z2529 49),Z7205,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z305,Z3885,Z305,Z305⟩,⟨(R (R u87 Z1195 87) u95 95),Z5014,(R (R u87 Z1195 87) u95 95),(R (R u87 Z1195 87) u95 95)⟩,⟨Z2032,Z6006,Z2032,Z2032⟩,⟨(R Z2813 u23 23),(R Z7356 u16 16),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z460,(R (R (R Z4262 u20 20) u84 84) u90 90),Z460,Z460⟩,⟨(R Z1409 u95 95),(R Z5165 u78 78),(R Z1409 u95 95),(R Z1409 u95 95)⟩,⟨(R u43 Z2212 43),(R Z6708 u64 64),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u126 (R u109 Z3137 109) 126),Z7552,(R u126 (R u109 Z3137 109) 126),(R u126 (R u109 Z3137 109) 126)⟩⟩,⟨⟨(R u45 Z628 45),Z4556,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u30 Z1636 30),(R (R (R Z5347 u20 20) u84 84) u90 90),(R u30 Z1636 30),(R u30 Z1636 30)⟩,⟨(R u45 Z2330 45),Z6960,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3415,Z7834,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3491,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z774 u95 95),Z4741,(R Z774 u95 95),(R Z774 u95 95)⟩,⟨Z1755,(R (R Z5376 u20 20) u84 84),Z1755,Z1755⟩,⟨Z2435,(R Z7012 u95 95),Z2435,Z2435⟩⟩,⟨⟨Z189,Z3733,Z189,Z189⟩,⟨(R u30 Z1097 30),(R Z4913 u78 78),(R u30 Z1097 30),(R u30 Z1097 30)⟩,⟨(R u109 Z1930 109),Z5654,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2603 113),(R Z7286 u64 64),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z360,(R Z4072 u90 90),Z360,Z360⟩,⟨Z1276,(R (R (R Z5078 u20 20) u78 78) u84 84),Z1276,Z1276⟩,⟨(R u56 Z2061 56),(R Z6274 u16 16),(R u56 Z2061 56),(R u56 Z2061 56)⟩,⟨(R (R u56 Z2864 56) u64 64),(R Z7390 u16 16),(R (R u56 Z2864 56) u64 64),(R (R u56 Z2864 56) u64 64)⟩⟩,⟨⟨Z512,Z4322,Z512,Z512⟩,⟨(R (R Z1464 u84 84) u124 124),Z5216,(R (R Z1464 u84 84) u124 124),(R (R Z1464 u84 84) u124 124)⟩,⟨(R u107 Z2239 107),Z6812,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7647,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3553,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z827 u78 78),(R (R Z4768 u20 20) u84 84),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u43 Z1789 43),(R (R Z5411 u20 20) u84 84),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),(R Z7062 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3813,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1114,(R (R Z4951 u20 20) u84 84),Z1114,Z1114⟩,⟨Z1973,Z5710,Z1973,Z1973⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7315 u16 16),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z388,(R (R Z4138 u78 78) u90 90),Z388,Z388⟩,⟨(R u30 Z1312 30),(R (R Z5120 u78 78) u90 90),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨Z2090,(R Z6346 u64 64),Z2090,Z2090⟩,⟨(R Z2971 u62 62),(R Z7426 u95 95),(R Z2971 u62 62),(R Z2971 u62 62)⟩⟩,⟨⟨Z565,(R Z4432 u90 90),Z565,Z565⟩,⟨(R u30 Z1520 30),Z5260,(R u30 Z1520 30),(R u30 Z1520 30)⟩,⟨(R u107 Z2272 107),Z6902,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u126 Z3306 126),Z7683,(R u126 Z3306 126),(R u126 Z3306 126)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3614,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z908,(R (R Z4794 u20 20) u84 84),Z908,Z908⟩,⟨Z1850,(R Z5590 u90 90),Z1850,Z1850⟩,⟨(R u113 Z2516 113),(R Z7185 u16 16),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z286,Z3862,Z286,Z286⟩,⟨(R Z1146 u94 94),Z4996,(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1993,Z5773,Z1993,Z1993⟩,⟨(R u56 Z2750 56),(R Z7338 u16 16),(R u56 Z2750 56),(R u56 Z2750 56)⟩⟩,⟨⟨Z406,(R Z4202 u90 90),Z406,Z406⟩,⟨Z1371,(R Z5147 u78 78),Z1371,Z1371⟩,⟨Z2175,(R Z6448 u64 64),Z2175,Z2175⟩,⟨(R u60 Z3067 60),(R Z7452 u64 64),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z607,Z4480,Z607,Z607⟩,⟨Z1578,(R (R Z5319 u20 20) u84 84),Z1578,Z1578⟩,⟨(R u109 Z2316 109),Z6933,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3352,Z7759,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3671,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1042,Z4854,Z1042,Z1042⟩,⟨Z1880,(R Z5612 u90 90),Z1880,Z1880⟩,⟨(R u113 Z2549 113),Z7217,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R Z3988 u20 20) u84 84),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u95 95),Z5024,(R (R u87 Z1199 87) u95 95),(R (R u87 Z1199 87) u95 95)⟩,⟨Z2044,Z6042,Z2044,Z2044⟩,⟨Z2830,(R Z7360 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z471,(R (R Z4272 u20 20) u84 84),Z471,Z471⟩,⟨Z1414,(R Z5173 u78 78),Z1414,Z1414⟩,⟨(R u43 Z2222 43),Z6742,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u109 Z3145 109),Z7572,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u109 Z660 109),Z4588,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1670,(R (R Z5354 u20 20) u84 84),Z1670,Z1670⟩,⟨(R u45 Z2336 45),Z6967,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3434,(R Z7841 u64 64),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3498,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z809,Z4746,Z809,Z809⟩,⟨Z1770,(R (R Z5383 u20 20) u84 84),Z1770,Z1770⟩,⟨(R (R Z2459 u16 16) u64 64),Z7025,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨(R Z193 u84 84),Z3758,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1102,(R Z4920 u78 78),Z1102,Z1102⟩,⟨Z1950,Z5662,Z1950,Z1950⟩,⟨(R u113 Z2614 113),(R Z7294 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z369,Z4084,Z369,Z369⟩,⟨Z1293,(R (R (R Z5082 u20 20) u78 78) u84 84),Z1293,Z1293⟩,⟨(R u56 Z2065 56),(R Z6282 u16 16),(R u56 Z2065 56),(R u56 Z2065 56)⟩,⟨(R u49 Z2898 49),(R Z7395 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R u43 Z525 43),Z4340,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u30 Z1468 30),(R Z5238 u90 90),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u43 Z2243 43),Z6842,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R Z3235 u64 64),(R Z7663 u95 95),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3561,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4774,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1807,(R Z5434 u90 90),Z1807,Z1807⟩,⟨(R u49 Z2499 49),(R (R Z7067 u16 16) u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z258,Z3826,Z258,Z258⟩,⟨Z1125,Z4965,Z1125,Z1125⟩,⟨Z1981,Z5719,Z1981,Z1981⟩,⟨(R u49 Z2692 49),(R Z7321 u16 16),(R u49 Z2692 49),(R u49 Z2692 49)⟩⟩,⟨⟨Z393,(R Z4144 u78 78),Z393,Z393⟩,⟨Z1316,(R Z5127 u78 78),Z1316,Z1316⟩,⟨(R Z2098 u120 120),Z6402,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2999,Z7430,Z2999,Z2999⟩⟩,⟨⟨(R Z587 u16 16),(R Z4440 u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u30 Z1525 30),Z5270,(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u45 Z2299 45),Z6915,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨Z3319,Z7693,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z88,Z3619,Z88,Z88⟩,⟨(R (R Z933 u84 84) u90 90),(R Z4827 u90 90),(R (R Z933 u84 84) u90 90),(R (R Z933 u84 84) u90 90)⟩,⟨Z1859,(R Z5597 u90 90),Z1859,Z1859⟩,⟨(R u113 Z2520 113),Z7190,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3868,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1178 87),Z5003,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2006,Z5790,Z2006,Z2006⟩,⟨Z2770,(R (R Z7342 u16 16) u64 64),Z2770,Z2770⟩⟩,⟨⟨Z429,Z4220,Z429,Z429⟩,⟨Z1386,(R Z5151 u78 78),Z1386,Z1386⟩,⟨Z2197,(R Z6490 u64 64),Z2197,Z2197⟩,⟨(R (R u60 Z3077 60) u64 64),Z7475,(R (R u60 Z3077 60) u64 64),(R (R u60 Z3077 60) u64 64)⟩⟩,⟨⟨Z612,Z4510,Z612,Z612⟩,⟨Z1585,(R (R Z5326 u20 20) u84 84),Z1585,Z1585⟩,⟨(R u109 Z2322 109),(R Z6938 u95 95),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3375,(R Z7803 u95 95),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨Z1067,Z4868,Z1067,Z1067⟩,⟨Z1886,(R Z5619 u90 90),Z1886,Z1886⟩,⟨(R u113 Z2553 113),(R Z7237 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u87 Z336 87),Z4004,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u56 Z1216 56),Z5042,(R u56 Z1216 56),(R u56 Z1216 56)⟩,⟨Z2049,Z6056,Z2049,Z2049⟩,⟨(R Z2834 u120 120),(R (R Z7374 u16 16) u95 95),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z478,(R (R Z4282 u20 20) u84 84),Z478,Z478⟩,⟨(R u60 Z1420 60),(R (R Z5193 u20 20) u84 84),(R u60 Z1420 60),(R u60 Z1420 60)⟩,⟨(R u107 Z2226 107),(R Z6769 u16 16),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u126 Z3185 126),Z7578,(R u126 Z3185 126),(R u126 Z3185 126)⟩⟩,⟨⟨(R u30 Z688 30),Z4620,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R (R Z1674 u94 94) u95 95),(R (R Z5358 u20 20) u84 84),(R (R Z1674 u94 94) u95 95),(R (R Z1674 u94 94) u95 95)⟩,⟨(R u126 (R u109 Z2358 109) 126),Z6975,(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3462,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z747 u16 16),Z4708,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z5366 u20 20) u84 84),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6981 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z172,Z3707,Z172,Z172⟩,⟨Z1076,Z4884,Z1076,Z1076⟩,⟨(R u45 Z1892 45),(R Z5632 u90 90),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2558 113),Z7252,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u87 Z346 87),Z4032,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1230 87),(R Z5064 u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2054,Z6182,Z2054,Z2054⟩,⟨(R u56 Z2847 56),(R (R Z7382 u16 16) u64 64),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z489,(R (R Z4294 u20 20) u84 84),Z489,Z489⟩,⟨(R u60 Z1432 60),(R (R Z5199 u20 20) u84 84),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u107 Z2232 107),Z6780,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u126 Z3198 126),(R Z7596 u64 64),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3506,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z820,(R Z4756 u78 78),Z820,Z820⟩,⟨Z1777,(R (R Z5392 u20 20) u84 84),Z1777,Z1777⟩,⟨Z2481,(R Z7033 u64 64),Z2481,Z2481⟩⟩,⟨⟨(R u65 Z221 65),Z3763,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1107,(R (R (R Z4939 u20 20) u84 84) u90 90),Z1107,Z1107⟩,⟨Z1964,Z5674,Z1964,Z1964⟩,⟨(R u60 (R u56 Z2633 56) 60),(R Z7301 u16 16),(R u60 (R u56 Z2633 56) 60),(R u60 (R u56 Z2633 56) 60)⟩⟩,⟨⟨Z380,Z4120,Z380,Z380⟩,⟨(R Z1304 u90 90),(R Z5096 u78 78),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2077,Z6298,Z2077,Z2077⟩,⟨(R u113 Z2934 113),Z7412,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4422 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,(R Z5246 u90 90),Z1510,Z1510⟩,⟨(R u60 (R u43 Z2248 43) 60),Z6870,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨(R Z3260 u95 95),Z7674,(R Z3260 u95 95),(R Z3260 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3581,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R (R Z4787 u20 20) u84 84),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1828 107),(R Z5442 u90 90),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),Z7158,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z268,Z3845,Z268,Z268⟩,⟨Z1134,(R Z4984 u90 90),Z1134,Z1134⟩,⟨Z1986,Z5755,Z1986,Z1986⟩,⟨(R u113 Z2718 113),(R Z7327 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z398,(R Z4160 u78 78),Z398,Z398⟩,⟨Z1323,(R Z5132 u78 78),Z1323,Z1323⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6422,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3041 107),Z7442,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z592,(R Z4465 u90 90),Z592,Z592⟩,⟨(R u30 Z1536 30),Z5292,(R u30 Z1536 30),(R u30 Z1536 30)⟩,⟨(R u45 Z2309 45),(R Z6925 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3324,(R Z7722 u64 64),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3639,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R Z960 u20 20),(R Z4833 u90 90),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1867,(R Z5602 u90 90),Z1867,Z1867⟩,⟨(R u49 Z2526 49),Z7198,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z300,Z3882,Z300,Z300⟩,⟨(R u87 Z1187 87),Z5011,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2021,Z5856,Z2021,Z2021⟩,⟨(R Z2783 u120 120),(R Z7351 u16 16),(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4252,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1395,(R Z5159 u78 78),Z1395,Z1395⟩,⟨Z2204,(R Z6672 u64 64),Z2204,Z2204⟩,⟨(R u45 Z3121 45),(R Z7485 u64 64),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z617,Z4532,Z617,Z617⟩,⟨(R u30 Z1626 30),(R (R (R Z5344 u20 20) u84 84) u90 90),(R u30 Z1626 30),(R u30 Z1626 30)⟩,⟨(R u109 Z2327 109),(R Z6945 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3399,(R Z7826 u64 64),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3467,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z752,Z4736,Z752,Z752⟩,⟨Z1731,(R (R Z5373 u20 20) u84 84),Z1731,Z1731⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6996,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z182,Z3715,Z182,Z182⟩,⟨Z1093,(R Z4910 u78 78),Z1093,Z1093⟩,⟨(R u109 Z1918 109),(R Z5642 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2579 49),(R Z7267 u95 95),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z356,(R (R Z4060 u20 20) u84 84),Z356,Z356⟩,⟨Z1254,(R (R (R (R Z5075 u20 20) u78 78) u84 84) u90 90),Z1254,Z1254⟩,⟨Z2058,(R Z6248 u16 16),Z2058,Z2058⟩,⟨(R u56 Z2856 56),(R (R Z7387 u16 16) u64 64),(R u56 Z2856 56),(R u56 Z2856 56)⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R Z4318 u90 90),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R (R (R Z1461 u84 84) u90 90) u124 124),(R (R Z5203 u20 20) u84 84),(R (R (R Z1461 u84 84) u90 90) u124 124),(R (R (R Z1461 u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2236 107),(R Z6792 u64 64),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u126 (R Z3207 u94 94) 126),(R Z7626 u64 64),(R u126 (R Z3207 u94 94) 126),(R u126 (R Z3207 u94 94) 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3522,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z824 u78 78),(R Z4761 u78 78),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1781,(R (R Z5402 u20 20) u84 84),Z1781,Z1781⟩,⟨Z2485,Z7047,Z2485,Z2485⟩⟩,⟨⟨(R u65 Z231 65),Z3773,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1111,(R (R Z4943 u20 20) u84 84),Z1111,Z1111⟩,⟨Z1969,Z5701,Z1969,Z1969⟩,⟨(R (R Z2677 u84 84) u120 120),(R Z7305 u16 16),(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z384,(R Z4130 u78 78),Z384,Z384⟩,⟨Z1309,(R (R Z5117 u78 78) u90 90),Z1309,Z1309⟩,⟨Z2084,Z6328,Z2084,Z2084⟩,⟨(R u60 Z2949 60),Z7419,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R u107 Z556 107),(R Z4426 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1516 u94 94) u95 95),Z5252,(R (R Z1516 u94 94) u95 95),(R (R Z1516 u94 94) u95 95)⟩,⟨(R u60 (R u43 Z2252 43) 60),(R Z6877 u64 64),(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R u126 Z3293 126),Z7679,(R u126 Z3293 126),(R u126 Z3293 126)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3601,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z905 u20 20),(R (R Z4791 u20 20) u84 84),(R Z905 u20 20),(R Z905 u20 20)⟩,⟨Z1840,(R Z5587 u90 90),Z1840,Z1840⟩,⟨(R u113 Z2513 113),(R Z7177 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z277,Z3859,Z277,Z277⟩,⟨(R Z1143 u94 94),Z4991,(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨Z1990,Z5763,Z1990,Z1990⟩,⟨(R u113 Z2726 113),(R (R Z7335 u16 16) u95 95),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z402,(R Z4172 u78 78),Z402,Z402⟩,⟨Z1327,(R Z5140 u78 78),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6438,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R Z3047 u124 124),Z7448,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨Z602,Z4470,Z602,Z602⟩,⟨(R (R u30 Z1545 30) u62 62),(R (R Z5316 u20 20) u84 84),(R (R u30 Z1545 30) u62 62),(R (R u30 Z1545 30) u62 62)⟩,⟨(R u109 Z2313 109),(R Z6929 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3337,(R Z7753 u64 64),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3653,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z981 87),Z4848,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1876,(R Z5609 u90 90),Z1876,Z1876⟩,⟨(R u49 Z2530 49),Z7209,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z309,Z3886,Z309,Z309⟩,⟨(R (R u87 Z1196 87) u95 95),Z5015,(R (R u87 Z1196 87) u95 95),(R (R u87 Z1196 87) u95 95)⟩,⟨Z2038,Z6007,Z2038,Z2038⟩,⟨Z2827,(R Z7357 u16 16),Z2827,Z2827⟩⟩,⟨⟨Z463,(R (R (R Z4264 u20 20) u84 84) u90 90),Z463,Z463⟩,⟨(R Z1411 u95 95),(R Z5166 u78 78),(R Z1411 u95 95),(R Z1411 u95 95)⟩,⟨(R u43 Z2213 43),Z6725,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u126 (R u109 Z3139 109) 126),(R Z7556 u64 64),(R u126 (R u109 Z3139 109) 126),(R u126 (R u109 Z3139 109) 126)⟩⟩,⟨⟨(R u45 Z634 45),Z4560,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5351 u20 20) u84 84) u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2331 45),Z6961,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3417,Z7835,Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3493,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z775 u95 95),Z4742,(R Z775 u95 95),(R Z775 u95 95)⟩,⟨Z1756,(R (R Z5377 u20 20) u84 84),Z1756,Z1756⟩,⟨(R Z2456 u64 64),(R (R Z7015 u64 64) u95 95),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨(R Z190 u84 84),Z3735,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1098,(R Z4914 u78 78),Z1098,Z1098⟩,⟨(R u109 Z1931 109),Z5655,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2604 113),Z7288,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z363,Z4076,Z363,Z363⟩,⟨Z1279,(R (R (R Z5079 u20 20) u78 78) u84 84),Z1279,Z1279⟩,⟨Z2062,(R Z6276 u16 16),Z2062,Z2062⟩,⟨(R (R u56 Z2865 56) u64 64),(R (R Z7391 u16 16) u64 64),(R (R u56 Z2865 56) u64 64),(R (R u56 Z2865 56) u64 64)⟩⟩,⟨⟨(R u43 Z519 43),Z4324,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R (R Z1465 u84 84) u90 90) u124 124),(R Z5235 u90 90),(R (R (R Z1465 u84 84) u90 90) u124 124),(R (R (R Z1465 u84 84) u90 90) u124 124)⟩,⟨(R u107 Z2240 107),Z6823,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3211,Z7648,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3555,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z828,(R Z4771 u90 90),Z828,Z828⟩,⟨(R u43 Z1792 43),(R Z5431 u90 90),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2495 49),(R Z7063 u16 16),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3816,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u30 Z1115 30),(R Z4953 u90 90),(R u30 Z1115 30),(R u30 Z1115 30)⟩,⟨Z1975,Z5711,Z1975,Z1975⟩,⟨Z2681,(R Z7316 u16 16),Z2681,Z2681⟩⟩,⟨⟨Z390,(R (R Z4139 u78 78) u90 90),Z390,Z390⟩,⟨(R u30 Z1313 30),(R (R Z5121 u78 78) u90 90),(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨Z2093,(R Z6348 u64 64),Z2093,Z2093⟩,⟨(R u126 Z2978 126),Z7427,(R u126 Z2978 126),(R u126 Z2978 126)⟩⟩,⟨⟨Z573,(R Z4433 u90 90),Z573,Z573⟩,⟨(R u30 Z1521 30),Z5262,(R u30 Z1521 30),(R u30 Z1521 30)⟩,⟨(R u107 Z2273 107),Z6905,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R (R Z3315 u120 120) u124 124),(R Z7684 u64 64),(R (R Z3315 u120 120) u124 124),(R (R Z3315 u120 120) u124 124)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3616,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z930 u84 84) u90 90),(R (R Z4798 u20 20) u84 84),(R (R Z930 u84 84) u90 90),(R (R Z930 u84 84) u90 90)⟩,⟨Z1853,(R Z5591 u90 90),Z1853,Z1853⟩,⟨(R u113 Z2517 113),(R Z7186 u16 16),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z289,Z3863,Z289,Z289⟩,⟨(R Z1147 u94 94),Z4997,(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨Z1994,Z5774,Z1994,Z1994⟩,⟨(R Z2759 u62 62),(R Z7339 u16 16),(R Z2759 u62 62),(R Z2759 u62 62)⟩⟩,⟨⟨(R u1 Z408 1),(R Z4204 u90 90),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1383,(R Z5148 u78 78),Z1383,Z1383⟩,⟨Z2176,Z6472,Z2176,Z2176⟩,⟨(R (R u60 Z3073 60) u64 64),(R Z7463 u95 95),(R (R u60 Z3073 60) u64 64),(R (R u60 Z3073 60) u64 64)⟩⟩,⟨⟨Z608,Z4484,Z608,Z608⟩,⟨Z1579,(R (R Z5320 u20 20) u84 84),Z1579,Z1579⟩,⟨(R u109 Z2317 109),Z6934,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3357,(R Z7762 u64 64),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3672,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1063 u23 23),Z4858,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1882,(R Z5616 u90 90),Z1882,Z1882⟩,⟨(R u113 Z2550 113),Z7221,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z333,(R Z3998 u90 90),Z333,Z333⟩,⟨(R (R u87 Z1200 87) u95 95),Z5028,(R (R u87 Z1200 87) u95 95),(R (R u87 Z1200 87) u95 95)⟩,⟨Z2046,Z6044,Z2046,Z2046⟩,⟨(R u87 Z2831 87),(R (R Z7361 u16 16) u64 64),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z472,(R (R Z4274 u20 20) u84 84),Z472,Z472⟩,⟨Z1416,(R Z5177 u78 78),Z1416,Z1416⟩,⟨(R u43 Z2223 43),Z6758,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3147 109),Z7573,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u109 Z663 109),Z4592,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1671,(R (R Z5355 u20 20) u84 84),Z1671,Z1671⟩,⟨(R u45 Z2338 45),(R Z6970 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3436,Z7843,Z3436,Z3436⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3500,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z810,Z4750,Z810,Z810⟩,⟨Z1771,(R (R Z5384 u20 20) u84 84),Z1771,Z1771⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z7026 u64 64),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z194,Z3759,Z194,Z194⟩,⟨(R u30 Z1103 30),(R (R Z4921 u20 20) u84 84),(R u30 Z1103 30),(R u30 Z1103 30)⟩,⟨Z1955,Z5664,Z1955,Z1955⟩,⟨(R u113 Z2616 113),(R Z7295 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z372,Z4088,Z372,Z372⟩,⟨Z1296,(R (R (R Z5083 u20 20) u78 78) u84 84),Z1296,Z1296⟩,⟨(R u56 Z2066 56),(R Z6284 u16 16),(R u56 Z2066 56),(R u56 Z2066 56)⟩,⟨(R u49 Z2902 49),(R (R Z7396 u16 16) u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z530 43),Z4348,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u30 Z1471 30),(R Z5239 u90 90),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u43 Z2244 43),(R Z6857 u95 95),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R Z3236 u64 64),(R (R Z7666 u64 64) u95 95),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4775,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u107 Z1815 107),(R Z5435 u90 90),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),Z7070,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z261,Z3828,Z261,Z261⟩,⟨Z1127,(R Z4980 u90 90),Z1127,Z1127⟩,⟨Z1982,Z5732,Z1982,Z1982⟩,⟨(R u49 Z2694 49),(R Z7322 u16 16),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z394,(R Z4146 u78 78),Z394,Z394⟩,⟨Z1317,(R Z5128 u78 78),Z1317,Z1317⟩,⟨(R Z2099 u120 120),Z6404,(R Z2099 u120 120),(R Z2099 u120 120)⟩,⟨(R u60 (R u43 Z3005 43) 60),Z7432,(R u60 (R u43 Z3005 43) 60),(R u60 (R u43 Z3005 43) 60)⟩⟩,⟨⟨(R Z588 u16 16),(R Z4445 u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R u30 Z1527 30),Z5271,(R u30 Z1527 30),(R u30 Z1527 30)⟩,⟨(R u45 Z2300 45),(R Z6917 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3320,Z7695,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3620,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z936,(R Z4828 u90 90),Z936,Z936⟩,⟨Z1862,(R Z5598 u90 90),Z1862,Z1862⟩,⟨(R u113 Z2521 113),Z7191,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z296,Z3870,Z296,Z296⟩,⟨(R u87 Z1180 87),Z5004,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2015,Z5791,Z2015,Z2015⟩,⟨(R u126 Z2777 126),(R Z7343 u16 16),(R u126 Z2777 126),(R u126 Z2777 126)⟩⟩,⟨⟨(R u65 Z434 65),Z4224,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1388,(R Z5152 u78 78),Z1388,Z1388⟩,⟨Z2199,(R Z6492 u64 64),Z2199,Z2199⟩,⟨(R (R u60 Z3078 60) u64 64),Z7477,(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z613,Z4512,Z613,Z613⟩,⟨Z1588,(R (R (R Z5340 u20 20) u84 84) u90 90),Z1588,Z1588⟩,⟨(R u109 Z2323 109),Z6940,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3378,(R Z7805 u95 95),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z159,Z3683,Z159,Z159⟩,⟨(R Z1068 u23 23),Z4869,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1887,(R Z5620 u90 90),Z1887,Z1887⟩,⟨(R u113 Z2554 113),Z7238,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u87 Z340 87),Z4008,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u56 Z1217 56),Z5046,(R u56 Z1217 56),(R u56 Z1217 56)⟩,⟨Z2050,(R Z6100 u64 64),Z2050,Z2050⟩,⟨(R u56 Z2841 56),(R (R (R Z7376 u16 16) u64 64) u95 95),(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨Z480,(R (R Z4284 u20 20) u84 84),Z480,Z480⟩,⟨(R u60 Z1423 60),(R (R (R Z5195 u20 20) u84 84) u90 90),(R u60 Z1423 60),(R u60 Z1423 60)⟩,⟨(R u107 Z2227 107),(R Z6773 u16 16),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u126 Z3186 126),Z7584,(R u126 Z3186 126),(R u126 Z3186 126)⟩⟩,⟨⟨(R Z693 u16 16),Z4632,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R (R Z1675 u94 94) u95 95),(R (R Z5362 u20 20) u84 84),(R (R Z1675 u94 94) u95 95),(R (R Z1675 u94 94) u95 95)⟩,⟨(R u109 Z2360 109),Z6976,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3463,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z748 u16 16),(R Z4733 u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5367 u20 20) u84 84),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6988,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨Z174,Z3708,Z174,Z174⟩,⟨Z1077,Z4897,Z1077,Z1077⟩,⟨(R u45 Z1898 45),(R Z5633 u90 90),(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2574,Z7253,Z2574,Z2574⟩⟩,⟨⟨Z348,Z4048,Z348,Z348⟩,⟨(R u87 Z1235 87),(R Z5066 u78 78),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u56 Z2055 56),(R Z6232 u64 64),(R u56 Z2055 56),(R u56 Z2055 56)⟩,⟨(R u56 Z2850 56),(R Z7383 u16 16),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨Z500,(R (R Z4296 u20 20) u84 84),Z500,Z500⟩,⟨(R Z1434 u20 20),(R (R Z5200 u20 20) u84 84),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨(R u107 Z2233 107),Z6781,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u126 Z3201 126),Z7618,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3517,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z821,(R Z4757 u78 78),Z821,Z821⟩,⟨Z1778,(R (R Z5396 u20 20) u84 84),Z1778,Z1778⟩,⟨Z2482,(R Z7035 u64 64),Z2482,Z2482⟩⟩,⟨⟨(R u65 Z225 65),Z3764,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1108,(R (R Z4940 u20 20) u84 84),Z1108,Z1108⟩,⟨Z1965,Z5687,Z1965,Z1965⟩,⟨(R u60 (R u56 Z2645 56) 60),(R Z7302 u16 16),(R u60 (R u56 Z2645 56) 60),(R u60 (R u56 Z2645 56) 60)⟩⟩,⟨⟨Z381,(R Z4124 u78 78),Z381,Z381⟩,⟨(R Z1305 u90 90),(R Z5097 u78 78),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2079,Z6300,Z2079,Z2079⟩,⟨(R u113 Z2937 113),Z7413,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4423 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R (R Z1513 u94 94) u95 95),Z5247,(R (R Z1513 u94 94) u95 95),(R (R Z1513 u94 94) u95 95)⟩,⟨(R u43 Z2249 43),Z6871,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3261 u95 95),Z7675,(R Z3261 u95 95),(R Z3261 u95 95)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3583,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R (R Z4788 u20 20) u84 84),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1830 107),Z5448,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2510 113),(R Z7171 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z270,Z3847,Z270,Z270⟩,⟨Z1137,(R Z4985 u90 90),Z1137,Z1137⟩,⟨Z1987,Z5756,Z1987,Z1987⟩,⟨(R u113 Z2719 113),(R Z7328 u16 16),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z399,(R Z4162 u78 78),Z399,Z399⟩,⟨(R u30 Z1324 30),(R Z5137 u78 78),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6426,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7443 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z594,(R Z4466 u90 90),Z594,Z594⟩,⟨(R u30 Z1540 30),Z5302,(R u30 Z1540 30),(R u30 Z1540 30)⟩,⟨(R u45 Z2310 45),(R Z6926 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3325,Z7728,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z962 u23 23),(R Z4837 u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1869,(R Z5603 u90 90),Z1869,Z1869⟩,⟨(R u49 Z2527 49),Z7200,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z302,Z3883,Z302,Z302⟩,⟨(R u87 Z1190 87),Z5012,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2022,Z5978,Z2022,Z2022⟩,⟨Z2787,(R (R Z7352 u16 16) u64 64),Z2787,Z2787⟩⟩,⟨⟨Z455,(R (R Z4254 u20 20) u84 84),Z455,Z455⟩,⟨(R Z1407 u95 95),(R Z5160 u78 78),(R Z1407 u95 95),(R Z1407 u95 95)⟩,⟨Z2205,Z6677,Z2205,Z2205⟩,⟨(R Z3127 u62 62),(R Z7488 u64 64),(R Z3127 u62 62),(R Z3127 u62 62)⟩⟩,⟨⟨Z618,Z4536,Z618,Z618⟩,⟨(R u30 Z1627 30),(R (R (R Z5345 u20 20) u84 84) u90 90),(R u30 Z1627 30),(R u30 Z1627 30)⟩,⟨(R u109 Z2328 109),(R Z6958 u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3401,(R Z7831 u64 64),Z3401,Z3401⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3488,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z772,(R Z4738 u90 90),Z772,Z772⟩,⟨Z1742,(R (R Z5374 u20 20) u84 84),Z1742,Z1742⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6997,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z185,Z3716,Z185,Z185⟩,⟨Z1095,(R Z4911 u78 78),Z1095,Z1095⟩,⟨(R u109 Z1924 109),(R Z5646 u90 90),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2588 49),Z7280,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z357,Z4064,Z357,Z357⟩,⟨Z1255,(R (R (R Z5076 u20 20) u78 78) u84 84),Z1255,Z1255⟩,⟨(R u56 Z2059 56),(R Z6255 u16 16),(R u56 Z2059 56),(R u56 Z2059 56)⟩,⟨(R u56 Z2859 56),(R Z7388 u16 16),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),(R Z4319 u90 90),(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R (R Z1462 u90 90) u124 124),(R (R Z5207 u20 20) u84 84),(R (R Z1462 u90 90) u124 124),(R (R Z1462 u90 90) u124 124)⟩,⟨(R u107 Z2237 107),Z6800,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u126 (R Z3208 u94 94) 126),(R Z7629 u64 64),(R u126 (R Z3208 u94 94) 126),(R u126 (R Z3208 u94 94) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3525,Z35,Z35⟩,⟨(R Z825 u78 78),(R Z4763 u78 78),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1782,(R (R Z5403 u20 20) u84 84),Z1782,Z1782⟩,⟨Z2486,(R Z7058 u16 16),Z2486,Z2486⟩⟩,⟨⟨(R u65 Z232 65),Z3774,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u30 Z1112 30),(R (R Z4946 u20 20) u84 84),(R u30 Z1112 30),(R u30 Z1112 30)⟩,⟨Z1970,Z5708,Z1970,Z1970⟩,⟨(R (R Z2678 u84 84) u124 124),(R (R Z7306 u16 16) u64 64),(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z385,(R Z4132 u78 78),Z385,Z385⟩,⟨Z1310,(R (R Z5118 u78 78) u90 90),Z1310,Z1310⟩,⟨Z2086,Z6334,Z2086,Z2086⟩,⟨(R u60 Z2960 60),(R Z7422 u64 64),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R u107 Z557 107),(R Z4427 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R Z1517 u94 94),Z5257,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2269 107),(R Z6885 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u126 Z3294 126),(R Z7681 u64 64),(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3609,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z906 u20 20),(R (R Z4792 u20 20) u84 84),(R Z906 u20 20),(R Z906 u20 20)⟩,⟨Z1841,(R Z5588 u90 90),Z1841,Z1841⟩,⟨(R u113 Z2514 113),(R Z7178 u16 16),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z283,Z3860,Z283,Z283⟩,⟨Z1144,Z4992,Z1144,Z1144⟩,⟨Z1991,Z5767,Z1991,Z1991⟩,⟨Z2731,(R Z7336 u16 16),Z2731,Z2731⟩⟩,⟨⟨Z404,(R Z4188 u78 78),Z404,Z404⟩,⟨Z1360,(R Z5141 u78 78),Z1360,Z1360⟩,⟨Z2155,Z6442,Z2155,Z2155⟩,⟨(R u60 Z3054 60),Z7449,(R u60 Z3054 60),(R u60 Z3054 60)⟩⟩,⟨⟨Z603,Z4472,Z603,Z603⟩,⟨Z1575,(R (R Z5317 u20 20) u84 84),Z1575,Z1575⟩,⟨(R u109 Z2314 109),(R Z6930 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3339,Z7754,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3654,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z982,Z4849,Z982,Z982⟩,⟨Z1877,(R Z5610 u90 90),Z1877,Z1877⟩,⟨(R u49 Z2531 49),Z7215,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z315,Z3976,Z315,Z315⟩,⟨(R u87 Z1197 87),Z5020,(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2041,Z6008,Z2041,Z2041⟩,⟨(R u87 Z2828 87),(R Z7358 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z466,(R (R Z4266 u20 20) u84 84),Z466,Z466⟩,⟨(R Z1412 u95 95),(R Z5171 u78 78),(R Z1412 u95 95),(R Z1412 u95 95)⟩,⟨(R u43 Z2214 43),Z6726,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u126 (R u109 Z3141 109) 126),Z7567,(R u126 (R u109 Z3141 109) 126),(R u126 (R u109 Z3141 109) 126)⟩⟩,⟨⟨(R u109 Z657 109),Z4568,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1668,(R (R Z5352 u20 20) u84 84),Z1668,Z1668⟩,⟨(R u45 Z2333 45),Z6965,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3432,(R Z7836 u64 64),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3495,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z776 u95 95),Z4743,(R Z776 u95 95),(R Z776 u95 95)⟩,⟨Z1768,(R (R Z5381 u20 20) u84 84),Z1768,Z1768⟩,⟨(R Z2457 u16 16),Z7018,(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨(R Z191 u84 84),Z3741,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u30 Z1100 30),(R Z4915 u78 78),(R u30 Z1100 30),(R u30 Z1100 30)⟩,⟨Z1939,Z5657,Z1939,Z1939⟩,⟨(R u113 Z2605 113),(R Z7291 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z365,Z4078,Z365,Z365⟩,⟨Z1280,(R (R (R Z5080 u20 20) u78 78) u84 84),Z1280,Z1280⟩,⟨(R u56 Z2063 56),(R Z6280 u16 16),(R u56 Z2063 56),(R u56 Z2063 56)⟩,⟨(R (R u56 Z2866 56) u64 64),(R Z7392 u16 16),(R (R u56 Z2866 56) u64 64),(R (R u56 Z2866 56) u64 64)⟩⟩,⟨⟨(R u43 Z521 43),Z4326,(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1466,(R Z5236 u90 90),Z1466,Z1466⟩,⟨(R u107 Z2241 107),Z6825,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3232 u64 64),Z7650,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3557,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z829 u78 78),Z4772,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u43 Z1793 43),(R Z5432 u90 90),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u49 Z2496 49),(R Z7064 u16 16),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z244,Z3822,Z244,Z244⟩,⟨Z1122,Z4955,Z1122,Z1122⟩,⟨Z1976,Z5712,Z1976,Z1976⟩,⟨(R u49 Z2682 49),(R (R Z7319 u16 16) u64 64),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z391,(R (R Z4140 u78 78) u90 90),Z391,Z391⟩,⟨(R u30 Z1314 30),(R (R Z5122 u78 78) u90 90),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R Z2096 u120 120),Z6350,(R Z2096 u120 120),(R Z2096 u120 120)⟩,⟨(R u126 Z2989 126),Z7428,(R u126 Z2989 126),(R u126 Z2989 126)⟩⟩,⟨⟨Z579,(R Z4435 u90 90),Z579,Z579⟩,⟨(R u30 Z1522 30),Z5263,(R u30 Z1522 30),(R u30 Z1522 30)⟩,⟨(R u107 Z2275 107),Z6911,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3317,(R Z7686 u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3617,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z931 u84 84) u90 90),Z4805,(R (R Z931 u84 84) u90 90),(R (R Z931 u84 84) u90 90)⟩,⟨Z1856,(R Z5592 u90 90),Z1856,Z1856⟩,⟨(R u113 Z2518 113),(R (R Z7187 u16 16) u64 64),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z292,Z3864,Z292,Z292⟩,⟨(R u87 Z1175 87),Z5001,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1995,Z5778,Z1995,Z1995⟩,⟨(R u126 Z2768 126),(R Z7340 u16 16),(R u126 Z2768 126),(R u126 Z2768 126)⟩⟩,⟨⟨(R u1 Z411 1),Z4208,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1384,(R Z5149 u78 78),Z1384,Z1384⟩,⟨Z2177,Z6478,Z2177,Z2177⟩,⟨(R (R u60 Z3074 60) u64 64),(R Z7464 u95 95),(R (R u60 Z3074 60) u64 64),(R (R u60 Z3074 60) u64 64)⟩⟩,⟨⟨Z610,Z4492,Z610,Z610⟩,⟨Z1582,(R (R Z5321 u20 20) u84 84),Z1582,Z1582⟩,⟨(R u109 Z2320 109),Z6935,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3359,Z7764,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3675,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1064 u23 23),Z4860,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1884,(R Z5617 u90 90),Z1884,Z1884⟩,⟨(R u113 Z2551 113),Z7225,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u87 Z334 87),(R Z4000 u90 90),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1201,Z5031,Z1201,Z1201⟩,⟨Z2047,Z6050,Z2047,Z2047⟩,⟨(R u87 Z2832 87),(R (R Z7371 u16 16) u95 95),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z475,(R (R Z4276 u20 20) u84 84),Z475,Z475⟩,⟨(R u60 Z1417 60),(R Z5178 u78 78),(R u60 Z1417 60),(R u60 Z1417 60)⟩,⟨(R u43 Z2224 43),(R Z6763 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u109 Z3150 109),Z7574,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u109 Z664 109),Z4600,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1672 u94 94) u95 95),(R (R Z5356 u20 20) u84 84),(R (R Z1672 u94 94) u95 95),(R (R Z1672 u94 94) u95 95)⟩,⟨(R u109 Z2356 109),Z6972,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3437,(R Z7847 u64 64),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3501,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z811,(R Z4751 u78 78),Z811,Z811⟩,⟨Z1772,(R (R Z5385 u20 20) u84 84),Z1772,Z1772⟩,⟨Z2477,Z7027,Z2477,Z2477⟩⟩,⟨⟨(R u1 Z195 1),Z3760,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u30 Z1104 30),(R Z4924 u90 90),(R u30 Z1104 30),(R u30 Z1104 30)⟩,⟨Z1956,Z5666,Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z7296 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z377 u16 16),Z4092,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1299,(R (R (R Z5087 u20 20) u78 78) u84 84),Z1299,Z1299⟩,⟨(R u56 Z2068 56),(R Z6286 u16 16),(R u56 Z2068 56),(R u56 Z2068 56)⟩,⟨(R u49 Z2911 49),Z7399,(R u49 Z2911 49),(R u49 Z2911 49)⟩⟩,⟨⟨(R u43 Z531 43),Z4352,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u30 Z1472 30),(R Z5240 u90 90),(R u30 Z1472 30),(R u30 Z1472 30)⟩,⟨(R u60 (R u43 Z2245 43) 60),(R (R Z6862 u64 64) u95 95),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨Z3237,Z7669,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4783,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1818 107),(R Z5436 u90 90),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),Z7111,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z262,Z3829,Z262,Z262⟩,⟨Z1128,(R Z4981 u90 90),Z1128,Z1128⟩,⟨Z1983,Z5737,Z1983,Z1983⟩,⟨(R u113 Z2708 113),(R (R Z7324 u16 16) u95 95),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z395,(R Z4148 u78 78),Z395,Z395⟩,⟨(R u30 Z1318 30),(R Z5129 u78 78),(R u30 Z1318 30),(R u30 Z1318 30)⟩,⟨(R Z2100 u120 120),Z6406,(R Z2100 u120 120),(R Z2100 u120 120)⟩,⟨(R u60 (R u43 Z3009 43) 60),(R Z7433 u64 64),(R u60 (R u43 Z3009 43) 60),(R u60 (R u43 Z3009 43) 60)⟩⟩,⟨⟨Z589,(R Z4447 u90 90),Z589,Z589⟩,⟨(R u30 Z1530 30),Z5276,(R u30 Z1530 30),(R u30 Z1530 30)⟩,⟨(R u45 Z2301 45),(R Z6919 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3321,(R (R Z7711 u64 64) u95 95),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3632,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R Z957 u20 20) u23 23),(R Z4829 u90 90),(R (R Z957 u20 20) u23 23),(R (R Z957 u20 20) u23 23)⟩,⟨Z1863,(R Z5599 u90 90),Z1863,Z1863⟩,⟨Z2522,Z7192,Z2522,Z2522⟩⟩,⟨⟨(R Z297 u78 78),Z3875,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1181 87),Z5005,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2017,Z5796,Z2017,Z2017⟩,⟨(R u126 Z2778 126),(R (R Z7345 u16 16) u95 95),(R u126 Z2778 126),(R u126 Z2778 126)⟩⟩,⟨⟨(R u65 Z437 65),Z4232,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1389,(R Z5156 u78 78),Z1389,Z1389⟩,⟨Z2201,(R Z6532 u64 64),Z2201,Z2201⟩,⟨Z3105,(R Z7478 u64 64),Z3105,Z3105⟩⟩,⟨⟨Z614,Z4516,Z614,Z614⟩,⟨Z1591,(R (R (R Z5341 u20 20) u84 84) u90 90),Z1591,Z1591⟩,⟨(R u109 Z2324 109),Z6941,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3392,(R (R Z7811 u64 64) u95 95),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z163,Z3684,Z163,Z163⟩,⟨(R u87 Z1070 87),Z4871,(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1888,(R Z5624 u90 90),Z1888,Z1888⟩,⟨(R u113 Z2555 113),Z7244,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u87 Z342 87),Z4012,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u56 Z1221 56),Z5050,(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2051,Z6118,Z2051,Z2051⟩,⟨(R u56 Z2843 56),(R Z7377 u16 16),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z483,(R (R Z4286 u20 20) u84 84),Z483,Z483⟩,⟨Z1425,(R (R Z5196 u20 20) u84 84),Z1425,Z1425⟩,⟨(R u107 Z2228 107),(R Z6774 u16 16),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u126 Z3189 126),Z7586,(R u126 Z3189 126),(R u126 Z3189 126)⟩⟩,⟨⟨Z724,Z4648,Z724,Z724⟩,⟨(R Z1677 u94 94),(R (R Z5363 u20 20) u84 84),(R Z1677 u94 94),(R Z1677 u94 94)⟩,⟨(R u126 (R u109 Z2361 109) 126),Z6977,(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3454⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33094 ok33094)
