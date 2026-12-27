import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s35755 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3211625) (lf 57349) (lf 57349)) (node (lf 57728185999399) (lf 7527172381168909221904) (lf 57728185999399) (lf 57728185999399)) (node (lf 61028197556295) (lf 9371954898024021098554) (lf 61028197556295) (lf 61028197556295)) (lf 140203907735759)) (node (node (lf 756683911430455428) (lf 1335324) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 130854635782286) (lf 1080973869248479260) (lf 130854635782286) (lf 130854635782286)) (node (lf 2023575) (lf 720652915320127496) (lf 2023575) (lf 2023575)) (lf 13872496543863466164312)) (node (node (lf 10671480967) (lf 12482723875) (lf 10671480967) (lf 10671480967)) (node (lf 105015911211163) (lf 9298086841542593069086) (lf 105015911211163) (lf 105015911211163)) (node (lf 106994141370981130044981282) (lf 104463000387596) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3514795)) (node (node (lf 1279072873654468620) (lf 1135043456478969976) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 13758963909) (lf 1117015864433901664) (lf 13758963909) (lf 13758963909)) (node (lf 132506789388457) (lf 12617809956) (lf 132506789388457) (lf 132506789388457)) (lf 3277107))) (node (node (node (lf 7158066364012550996100) (lf 3506545) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 128105521160359) (lf 918821190502694940) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893181585) (lf 9371873836529263165504) (lf 13893181585) (lf 13893181585)) (lf 1657386792527921200)) (node (node (lf 13624254603) (lf 756694358199435294) (lf 13624254603) (lf 13624254603)) (node (lf 12550824083) (lf 1117024657037197340) (lf 12550824083) (lf 12550824083)) (node (lf 761883) (lf 10738532360) (lf 761883) (lf 761883)) (lf 8389615675)) (node (node (lf 88520417992841) (lf 16107462768) (lf 88520417992841) (lf 88520417992841)) (node (lf 139101174472877) (lf 136350717116456) (lf 139101174472877) (lf 139101174472877)) (node (lf 7315726437) (lf 101164599672846) (lf 7315726437) (lf 7315726437)) (lf 3408145)) (node (node (lf 8191210140627843104910) (lf 1143993478645252112) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 57729259986953) (lf 112163071557696) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960523) (lf 12348489776) (lf 7449960523) (lf 7449960523)) (lf 3506497))) (node (node (node (lf 11074117765) (lf 3441021) (lf 11074117765) (lf 11074117765)) (node (lf 12550774955) (lf 112161729380380) (lf 12550774955) (lf 12550774955)) (node (lf 1080977173958426768) (lf 9372062994310682837068) (lf 1080977173958426768) (lf 1080977173958426768)) (lf 1675407238955417700)) (node (node (lf 9887797112474236461060) (lf 1116982328389730334) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 16443220153) (lf 918828892587393054) (lf 16443220153) (lf 16443220153)) (node (lf 8389402717) (lf 101164197019656) (lf 8389402717) (lf 8389402717)) (lf 1711436586065756252)) (node (node (lf 1243008891726479364) (lf 900827140743299136) (lf 1243008891726479364) (lf 1243008891726479364)) (node (lf 140200686117023) (lf 9372062974519473537064) (lf 140200686117023) (lf 140200686117023)) (node (lf 16443547845) (lf 12617777200) (lf 16443547845) (lf 16443547845)) (lf 3473693)) (node (node (lf 1351843) (lf 837764098355052560) (lf 1351843) (lf 1351843)) (node (lf 15638012041) (lf 136353133035596) (lf 15638012041) (lf 15638012041)) (node (lf 139104396091627) (lf 13154877508) (lf 139104396091627) (lf 139104396091627)) (lf 3342667))) (node (node (node (lf 13356032135) (lf 94568939913232) (lf 13356032135) (lf 13356032135)) (node (lf 1062952877763674252) (lf 864793387331960860) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 680007) (lf 9395920908) (lf 680007) (lf 680007)) (lf 2007269)) (node (node (lf 17043571204103) (lf 1597612) (lf 17043571204103) (lf 17043571204103)) (node (lf 66524816023593) (lf 8855274911780210950174) (lf 66524816023593) (lf 66524816023593)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (lf 140204578889919)) (node (node (lf 1261056277933621256) (lf 1008918479804039244) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 869299194305118368) (lf 1080966176693944378) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66527500755017) (lf 15570567272) (lf 66527500755017) (lf 66527500755017)) (lf 3227943)) (node (node (lf 1324114368224616482) (lf 136349106503696) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 12249052438445024641036) (lf 139654620758136) (lf 12249052438445024641036) (lf 12249052438445024641036)) (lf 8855504637150434525356) (lf 3391835)))) (node (node (node (node (lf 1106053) (lf 3178861) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 9371873810140984098832) (lf 57727649128485) (lf 57727649128485)) (node (lf 12322920488879339945998) (lf 7600959383852160712768) (lf 12322920488879339945998) (lf 12322920488879339945998)) (lf 17114718439)) (node (node (lf 900812294115631238) (lf 107214866432028) (lf 900812294115631238) (lf 900812294115631238)) (node (lf 62125695639569) (lf 1117004865827602460) (lf 62125695639569) (lf 62125695639569)) (node (lf 794713) (lf 846753704886501384) (lf 794713) (lf 794713)) (lf 13872496542763149099064)) (node (node (lf 1187857) (lf 12885426211) (lf 1187857) (lf 1187857)) (node (lf 9224227824150620029082) (lf 9150666011339979096094) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1876163) (lf 134149814779916) (lf 1876163) (lf 1876163)) (lf 3227913)) (node (node (lf 10551960965571011592206) (lf 711647907975233552) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13758931077) (lf 1144046258291196016) (lf 13758931077) (lf 13758931077)) (node (lf 136905372803273) (lf 127554355527716) (lf 136905372803273) (lf 136905372803273)) (lf 3391803))) (node (node (node (lf 4630585349) (lf 3375481) (lf 4630585349) (lf 4630585349)) (node (lf 128104447385737) (lf 1116979577059786780) (lf 128104447385737) (lf 128104447385737)) (node (lf 15101173961) (lf 9150666030031676768320) (lf 15101173961) (lf 15101173961)) (lf 16175177961)) (node (node (lf 13624500363) (lf 107213927727134) (lf 13624500363) (lf 13624500363)) (node (lf 12685090995) (lf 1144050653250650140) (lf 12685090995) (lf 12685090995)) (node (lf 1007691) (lf 8560027915313891016712) (lf 1007691) (lf 1007691)) (lf 16980599019)) (node (node (lf 9731940489) (lf 16644333688) (lf 9731940489) (lf 9731940489)) (node (lf 35738356244511) (lf 9150422822457658785832) (lf 35738356244511) (lf 35738356244511)) (node (lf 7852630117) (lf 8781695092272004923406) (lf 7852630117) (lf 7852630117)) (lf 3227925)) (node (node (lf 123705863954577) (lf 7084261372214724771856) (lf 123705863954577) (lf 123705863954577)) (node (lf 99135754527523827993837576) (lf 136352327729216) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15906726091) (lf 1062977062656868400) (lf 15906726091) (lf 15906726091)) (lf 3195205))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 129205167038635) (lf 136350985551900) (lf 129205167038635) (lf 129205167038635)) (node (lf 680003) (lf 9372081009808703979598) (lf 680003) (lf 680003)) (lf 16980549875)) (node (node (lf 95117487743109) (lf 1144021518340046878) (lf 95117487743109) (lf 95117487743109)) (node (lf 12684927125) (lf 1116987276192055326) (lf 12684927125) (lf 12684927125)) (node (lf 8389369885) (lf 104462731952136) (lf 8389369885) (lf 8389369885)) (lf 1139548161054703836)) (node (node (lf 188435) (lf 1080969474624847936) (lf 188435) (lf 188435)) (node (lf 17114325151) (lf 13423181896) (lf 17114325151) (lf 17114325151)) (node (lf 7449944167) (lf 1310768) (lf 7449944167) (lf 7449944167)) (lf 3408159)) (node (node (lf 1315073083908046852) (lf 1008900884195442704) (lf 1315073083908046852) (lf 1315073083908046852)) (node (lf 5302231115) (lf 131955220676686) (lf 5302231115) (lf 5302231115)) (node (lf 130307900154029) (lf 16376103028) (lf 130307900154029) (lf 130307900154029)) (lf 3490125))) (node (node (node (lf 4899020807) (lf 9664225296) (lf 4899020807) (lf 4899020807)) (node (lf 11476983951) (lf 1008908577555300380) (lf 11476983951) (lf 11476983951)) (node (lf 778263) (lf 1826976) (lf 778263) (lf 778263)) (lf 8121147495)) (node (node (lf 9961376916589078724614) (lf 112163273670732) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 12953526441) (lf 7379562407478526738462) (lf 12953526441) (lf 12953526441)) (node (lf 1585320401457348696) (lf 6125057699778824273932) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148555359906676926)) (node (node (lf 1946378251) (lf 1144026468625399884) (lf 1946378251) (lf 1946378251)) (node (lf 106115624272032) (lf 1008916279237279816) (lf 106115624272032) (lf 106115624272032)) (node (lf 62129453998121) (lf 16375873652) (lf 62129453998121) (lf 62129453998121)) (lf 3195179)) (node (node (lf 15503532199) (lf 7379535378184181071888) (lf 15503532199) (lf 15503532199)) (node (lf 13758980293) (lf 8265006138411358617658) (lf 13758980293) (lf 13758980293)) (lf 69826572574827) (lf 3408225)))) (node (node (node (node (lf 1597573) (lf 3342701) (lf 1597573) (lf 1597573)) (node (lf 31339370061833) (lf 9372062961325334003728) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405532717199) (lf 9371846814931498893376) (lf 131405532717199) (lf 131405532717199)) (lf 1974385)) (node (node (lf 2885787659) (lf 112161125400604) (lf 2885787659) (lf 2885787659)) (node (lf 1369155862660448272) (lf 1080977167783411740) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 1843417) (lf 6051171642093026263048) (lf 1843417) (lf 1843417)) (lf 1121531563521933496)) (node (node (lf 26939175837705) (lf 13423370312) (lf 26939175837705) (lf 26939175837705)) (node (lf 12953559227) (lf 11544100904) (lf 12953559227) (lf 12953559227)) (node (lf 1892547) (lf 10738581518) (lf 1892547) (lf 1892547)) (lf 3195149)) (node (node (lf 88521357615255) (lf 837748699420655632) (lf 88521357615255) (lf 88521357615255)) (node (lf 5302198343) (lf 112162668904506) (lf 5302198343) (lf 5302198343)) (node (lf 9150666052579048063144) (lf 11140464678) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3277119))) (node (node (node (lf 2483200005) (lf 3473785) (lf 2483200005) (lf 2483200005)) (node (lf 1044928033423917192) (lf 864783491727163420) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15101173905) (lf 9372062987713613070400) (lf 15101173905) (lf 15101173905)) (lf 16577896691)) (node (node (lf 42333143932939) (lf 13087522846) (lf 42333143932939) (lf 42333143932939)) (node (lf 12685041829) (lf 7379454321087469649950) (lf 12685041829) (lf 12685041829)) (node (lf 1810635) (lf 6789149491433807593480) (lf 1810635) (lf 1810635)) (lf 17114816699)) (node (node (lf 3422724115) (lf 16913031292) (lf 3422724115) (lf 3422724115)) (node (lf 1432179870104240158) (lf 8855301938875533361192) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 6778560549) (lf 882795697656070180) (lf 6778560549) (lf 6778560549)) (lf 3408153)) (node (node (lf 123156108132496) (lf 9297870661063897497616) (lf 123156108132496) (lf 123156108132496)) (node (lf 128106595147913) (lf 123158724870216) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040943787) (lf 129754318340146) (lf 16040943787) (lf 16040943787)) (lf 3342661))) (node (node (node (lf 1543626759) (lf 3473791) (lf 1543626759) (lf 1543626759)) (node (lf 103915460059301) (lf 13422362652) (lf 103915460059301) (lf 103915460059301)) (node (lf 134155184308420) (lf 9372081019704308629600) (lf 134155184308420) (lf 134155184308420)) (lf 16980582645)) (node (node (lf 918813498284261508) (lf 900827139132686376) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 846777896962130068) (lf 109961766567966) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 1810637) (lf 134149546344456) (lf 1810637) (lf 1810637)) (lf 9335178535360133824700)) (node (node (lf 10671546503) (lf 918844288233209928) (lf 10671546503) (lf 10671546503)) (node (lf 1441187619047669808) (lf 16107536496) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16577798375) (lf 104466222415934) (lf 16577798375) (lf 16577798375)) (lf 3522847)) (node (node (lf 95119098552453) (lf 1144008873016803344) (lf 95119098552453) (lf 95119098552453)) (node (lf 13758980235) (lf 131956428636256) (lf 13758980235) (lf 13758980235)) (node (lf 139104396091565) (lf 130855037943876) (lf 139104396091565) (lf 139104396091565)) (lf 3440975))) (node (node (node (lf 40134926016521) (lf 878307490117713936) (lf 40134926016521) (lf 40134926016521)) (node (lf 16040419471) (lf 1144016568389681180) (lf 16040419471) (lf 16040419471)) (node (lf 103367511432038938879508502) (lf 12348710968) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 17114800375)) (node (node (lf 87420906365067) (lf 131954482970736) (lf 87420906365067) (lf 87420906365067)) (node (lf 136352328261800) (lf 9150449838557864919070) (lf 136352328261800) (lf 136352328261800)) (node (lf 193520556818520) (lf 846767998806310924) (lf 193520556818520) (lf 193520556818520)) (lf 3187075)) (node (node (lf 10671579275) (lf 1117015860944044099) (lf 10671579275) (lf 10671579275)) (node (lf 614467) (lf 927853684967718988) (lf 614467) (lf 614467)) (node (lf 108807751456828358694338600) (lf 91270471270436) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (lf 3178801)) (node (node (lf 26940786663461) (lf 9371783738148436525072) (lf 26940786663461) (lf 26940786663461)) (node (lf 13758931085) (lf 8855337977568157040698) (lf 13758931085) (lf 13758931085)) (lf 69826438324303) (lf 3514795)))) (node (node (node (node (lf 1335435) (lf 3375473) (lf 1335435) (lf 1335435)) (node (lf 101716168335525) (lf 10603446300) (lf 101716168335525) (lf 101716168335525)) (node (lf 16174932173) (lf 9371864829330008408128) (lf 16174932173) (lf 16174932173)) (lf 62129722695729)) (node (node (lf 5033517067) (lf 131954482479132) (lf 5033517067) (lf 5033517067)) (node (lf 1466419) (lf 1080987063388209180) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 78074452492296) (lf 16711950553) (lf 16711950553)) (lf 1121530463204868280)) (node (node (lf 1225005488064790536) (lf 15033720928) (lf 1225005488064790536) (lf 1225005488064790536)) (node (lf 16980091067) (lf 112161460944936) (lf 16980091067) (lf 16980091067)) (node (lf 1925283) (lf 846767998940528654) (lf 1925283) (lf 1925283)) (lf 3162383)) (node (node (lf 105014166282391) (lf 927820693310242832) (lf 105014166282391) (lf 105014166282391)) (node (lf 13490512007) (lf 136351925076026) (lf 13490512007) (lf 13490512007)) (node (lf 9150666052578913616040) (lf 12617826342) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3375425))) (node (node (node (lf 10000343173) (lf 3219847) (lf 10000343173) (lf 10000343173)) (node (lf 1342104577679573002) (lf 1144006672784883740) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 16174882961) (lf 9372026963314640552008) (lf 16174882961) (lf 16174882961)) (lf 2007157)) (node (node (lf 9887580933094851559428) (lf 918841536971112478) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 16443138213) (lf 9297915704756752678942) (lf 16443138213) (lf 16443138213)) (node (lf 1663131) (lf 103363220209672) (lf 1663131) (lf 1663131)) (lf 2072701)) (node (node (lf 801725406134829203) (lf 17047249022) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 106115691405471) (lf 9371846801737359360040) (lf 106115691405471) (lf 106115691405471)) (node (lf 15638241445) (lf 11141382182) (lf 15638241445) (lf 15638241445)) (lf 3522841)) (node (node (lf 303139) (lf 8264898028930557345808) (lf 303139) (lf 303139)) (node (lf 128107668906181) (lf 139651399532616) (lf 128107668906181) (lf 128107668906181)) (node (lf 68727060930667) (lf 12617973816) (lf 68727060930667) (lf 68727060930667)) (lf 3457353))) (node (node (node (lf 11208302727) (lf 112163272884259) (lf 11208302727) (lf 11208302727)) (node (lf 130303739076749) (lf 16107044892) (lf 130303739076749) (lf 130303739076749)) (node (lf 134155184144532) (lf 630578720192692232) (lf 134155184144532) (lf 134155184144532)) (lf 2040053)) (node (node (lf 918828891648401540) (lf 1135014319756378152) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1098981675118133396) (lf 131951999451166) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 778319) (lf 639588116121894924) (lf 778319) (lf 778319)) (lf 14093884496544902398014)) (node (node (lf 1261038683465875464) (lf 1117002666804314179) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 175926222979120) (lf 900822191598796858) (lf 175926222979120) (lf 175926222979120)) (node (lf 16577781927) (lf 12751994942) (lf 16577781927) (lf 16577781927)) (lf 3309861)) (node (node (lf 11611185285) (lf 112159850332176) (lf 11611185285) (lf 11611185285)) (node (lf 42336231399437) (lf 136355548954736) (lf 42336231399437) (lf 42336231399437)) (lf 130307497500845) (lf 3359063))) (node (node (node (lf 110512261111943) (lf 1144021517400522768) (lf 110512261111943) (lf 110512261111943)) (node (lf 16040583311) (lf 1080969471201902620) (lf 16040583311) (lf 16040583311)) (node (lf 1777815) (lf 14966833214) (lf 1777815) (lf 1777815)) (lf 1144050661371822310)) (node (node (lf 10671497359) (lf 138551552737404) (lf 10671497359) (lf 10671497359)) (node (lf 67624193450035) (lf 9150485867354883948574) (lf 67624193450035) (lf 67624193450035)) (node (lf 843877) (lf 882808890453426188) (lf 843877) (lf 843877)) (lf 3293443)) (node (node (lf 837756402512576650) (lf 1117024662070427760) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1613893) (lf 1080977171810222158) (lf 1613893) (lf 1613893)) (node (lf 136904835915977) (lf 11006246948) (lf 136904835915977) (lf 136904835915977)) (lf 3309873)) (node (node (lf 31339370061863) (lf 8855301925681393827856) (lf 31339370061863) (lf 31339370061863)) (node (lf 130306960629957) (lf 9298086856935755857978) (lf 130306960629957) (lf 130306960629957)) (lf 140203907735787) (lf 3260771))))) (node (node (node (node (node (lf 90117) (lf 3228009) (lf 90117) (lf 90117)) (node (lf 57727112241161) (lf 9298059812248247402512) (lf 57727112241161) (lf 57727112241161)) (node (lf 61028197556239) (lf 9150666026733141884986) (lf 61028197556239) (lf 61028197556239)) (lf 17114734831)) (node (node (lf 900799099506311300) (lf 548892) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130854635749518) (lf 1135017065582231580) (lf 130854635749518) (lf 130854635749518)) (node (lf 1108007568620961942) (lf 6051162634893771505672) (lf 1108007568620961942) (lf 1108007568620961942)) (lf 13872496543863466164280)) (node (node (lf 113810124955783) (lf 12483584058) (lf 113810124955783) (lf 113810124955783)) (node (lf 138001528610987) (lf 9150593953745941037086) (lf 138001528610987) (lf 138001528610987)) (node (lf 1892581) (lf 127552744914956) (lf 1892581) (lf 1892581)) (lf 3547567)) (node (node (lf 1279072873654419468) (lf 1135043458626453624) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 15369576645) (lf 1144037462198173792) (lf 15369576645) (lf 15369576645)) (node (lf 136904835899593) (lf 104464611000356) (lf 136904835899593) (lf 136904835899593)) (lf 3309875))) (node (node (node (lf 872488965) (lf 3178869) (lf 872488965) (lf 872488965)) (node (lf 128104447402121) (lf 927828389891653660) (lf 128104447402121) (lf 128104447402121)) (node (lf 16175079631) (lf 8855446067257749012544) (lf 16175079631) (lf 16175079631)) (lf 132507192107241)) (node (node (lf 11476787339) (lf 94568603475998) (lf 11476787339) (lf 11476787339)) (node (lf 16308986035) (lf 1135039055815114780) (lf 16308986035) (lf 16308986035)) (node (lf 680011) (lf 6125057697579801018376) (lf 680011) (lf 680011)) (lf 8523833403)) (node (node (lf 9731956873) (lf 16107044931) (lf 9731956873) (lf 9731956873)) (node (lf 16980091053) (lf 138549740404776) (lf 16980091053) (lf 16980091053)) (node (lf 7852597349) (lf 12617629710) (lf 7852597349) (lf 7852597349)) (lf 3457297)) (node (node (lf 8191210140627843072142) (lf 774706006990241808) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259970569) (lf 113262583201856) (lf 57729259970569) (lf 57729259970569)) (node (lf 7449960491) (lf 107764756545584) (lf 7449960491) (lf 7449960491)) (lf 3522881))) (node (node (node (lf 13221601413) (lf 3473789) (lf 13221601413) (lf 13221601413)) (node (lf 11611234443) (lf 113261241024540) (lf 11611234443) (lf 11611234443)) (node (lf 1080987069697327248) (lf 9298167932724164952142) (lf 1080987069697327248) (lf 1080987069697327248)) (lf 139104933028083)) (node (node (lf 95117487743115) (lf 1116979577060089886) (lf 95117487743115) (lf 95117487743115)) (node (lf 12416491669) (lf 927836091842150430) (lf 12416491669) (lf 12416491669)) (node (lf 6510321693) (lf 1044938476770623496) (lf 6510321693) (lf 6510321693)) (lf 1711436586065690716)) (node (node (lf 1220755) (lf 918839888039215168) (lf 1220755) (lf 1220755)) (node (lf 12819325087) (lf 9372080988917983051816) (lf 12819325087) (lf 12819325087)) (node (lf 16443547813) (lf 127554087092272) (lf 16443547813) (lf 16443547813)) (lf 3490077)) (node (node (lf 1368227) (lf 900814493138354192) (lf 1368227) (lf 1368227)) (node (lf 128107668906121) (lf 138552156323916) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507057873069) (lf 15570796648) (lf 132507057873069) (lf 132507057873069)) (lf 3375437))) (node (node (node (lf 7305658333200028598407) (lf 107213927612432) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 8707709974640019669132) (lf 900822184887795740) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 974931) (lf 12617777235) (lf 974931) (lf 974931)) (lf 2023543)) (node (node (lf 43432789811215) (lf 102266125443130) (lf 43432789811215) (lf 43432789811215)) (node (lf 8120705081) (lf 9150422816960100646942) (lf 8120705081) (lf 8120705081)) (node (lf 2089183) (lf 738678309214519308) (lf 2089183) (lf 2089183)) (lf 140204310388927)) (node (node (lf 1269787) (lf 1117004870861127756) (lf 1269787) (lf 1269787)) (node (lf 106115624304824) (lf 1116994973712973882) (lf 106115624304824) (lf 106115624304824)) (node (lf 66528037642341) (lf 1071986464424575084) (lf 66528037642341) (lf 66528037642341)) (lf 3309863)) (node (node (lf 10847144904496058220550) (lf 138548129792016) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124496039062568972) (lf 139654889193596) (lf 12249124496039062568972) (lf 12249124496039062568972)) (lf 9298240007368015970476) (lf 3490139)))) (node (node (node (node (lf 1138821) (lf 3195245) (lf 1138821) (lf 1138821)) (node (lf 31338833158153) (lf 9371954874934276915216) (lf 31338833158153) (lf 31338833158153)) (node (lf 12322920488879339913230) (lf 8855337980866691924032) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 16040911055)) (node (node (lf 900812294115631236) (lf 105564055535644) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 62126769446929) (lf 1135019264605519900) (lf 62126769446929) (lf 62126769446929)) (node (lf 8120901705) (lf 7231754255613330292744) (lf 8120901705) (lf 8120901705)) (lf 136905775456441)) (node (node (lf 9346855575561) (lf 12886237248) (lf 9346855575561) (lf 9346855575561)) (node (lf 9224227824150619963546) (lf 9298275992726942973982) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1876131) (lf 738678309348737038) (lf 1876131) (lf 1876131)) (lf 3293449)) (node (node (lf 10551960982613777399830) (lf 756683904920027152) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15369543813) (lf 1144050656337707128) (lf 15369543813) (lf 15369543813)) (node (lf 136905372803241) (lf 129753378816036) (lf 136905372803241) (lf 136905372803241)) (lf 3506491))) (node (node (node (lf 1409392645) (lf 3408249) (lf 1409392645) (lf 1409392645)) (node (lf 128105521160329) (lf 1134993975837704220) (lf 128105521160329) (lf 128105521160329)) (node (lf 16174915785) (lf 9298239982621621616704) (lf 16174915785) (lf 16174915785)) (lf 132507124990184)) (node (node (lf 7453250302387237781643) (lf 10603487262) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 12416606373) (lf 1144052852273938460) (lf 12416606373) (lf 12416606373)) (node (lf 614427) (lf 8781388844198808289288) (lf 614427) (lf 614427)) (lf 16980598971)) (node (node (lf 10805715085) (lf 16643981379) (lf 10805715085) (lf 10805715085)) (node (lf 69823350956091) (lf 7379562412976084877352) (lf 69823350956091) (lf 69823350956091)) (node (lf 7315693637) (lf 12617678868) (lf 7315693637) (lf 7315693637)) (lf 3293461)) (node (node (lf 123708011454623) (lf 7379409277394614468624) (lf 123708011454623) (lf 123708011454623)) (node (lf 12101532535098123534344) (lf 138551351017536) (lf 12101532535098123534344) (lf 12101532535098123534344)) (node (lf 15906726059) (lf 15570108464) (lf 15906726059) (lf 15906726059)) (lf 3227973))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 12550758539) (lf 139649520484380) (lf 12550758539) (lf 12550758539)) (node (lf 942163) (lf 9298240000213807661152) (lf 942163) (lf 942163)) (lf 16980549875)) (node (node (lf 112711552868493) (lf 11275624488) (lf 112711552868493) (lf 112711552868493)) (node (lf 16443220133) (lf 1144008873956327454) (lf 16443220133) (lf 16443220133)) (node (lf 1843421) (lf 8707908112678497615880) (lf 1843421) (lf 1843421)) (lf 1139548161054703804)) (node (node (lf 253975) (lf 1080971125838446656) (lf 253975) (lf 253975)) (node (lf 1144019871287689374) (lf 13691617356) (lf 1144019871287689374) (lf 1144019871287689374)) (node (lf 7047274535) (lf 11946688562) (lf 7047274535) (lf 7047274535)) (lf 3440927)) (node (node (lf 10773348921001831055364) (lf 1080958478233501712) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 99740291179273090748661770) (lf 136353267253326) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 139104396091621) (lf 127556100358206) (lf 139104396091621) (lf 139104396091621)) (lf 3539277))) (node (node (node (lf 1140924421) (lf 13087408144) (lf 1140924421) (lf 1140924421)) (node (lf 16040419495) (lf 1080966172666970140) (lf 16040419495) (lf 16040419495)) (node (lf 974919) (lf 12617146416) (lf 974919) (lf 974919)) (lf 8523800691)) (node (node (lf 9961593089371192508422) (lf 113261241720910) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16711688377) (lf 7527136360068471586846) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457348696) (lf 7231862344203410636812) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 1148553160883421374)) (node (node (lf 3959660571) (lf 1117005968225271886) (lf 3959660571) (lf 3959660571)) (node (lf 106115490054304) (lf 1080973873275338824) (lf 106115490054304) (lf 106115490054304)) (node (lf 66527500509225) (lf 747687701318516772) (lf 66527500509225) (lf 66527500509225)) (lf 3244331)) (node (node (lf 15503515783) (lf 7600896307069098344464) (lf 15503515783) (lf 15503515783)) (node (lf 15906480331) (lf 8855301948771138011194) (lf 15906480331) (lf 15906480331)) (lf 69826572574823) (lf 3440993)))) (node (node (node (node (lf 1138823) (lf 3162479) (lf 1138823) (lf 1138823)) (node (lf 57728186064937) (lf 9372080975723843518480) (lf 57728186064937) (lf 57728186064937)) (node (lf 8781650092016033906830) (lf 8265060184905422045248) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 62129856946281)) (node (node (lf 5033271307) (lf 112163272884252) (lf 5033271307) (lf 5033271307)) (node (lf 1369155863667154960) (lf 1117005965339246620) (lf 1369155863667154960) (lf 1369155863667154960)) (node (lf 1777865) (lf 6124958618387998687240) (lf 1777865) (lf 1777865)) (lf 1121531563521802424)) (node (node (lf 1224988445433233416) (lf 13691805772) (lf 1224988445433233416) (lf 1224988445433233416)) (node (lf 106115557187757) (lf 102265856147496) (lf 106115557187757) (lf 106115557187757)) (node (lf 1892515) (lf 6125057700878335901710) (lf 1892515) (lf 1892515)) (lf 3244301)) (node (node (lf 88521357615247) (lf 864770297587531792) (lf 88521357615247) (lf 88521357615247)) (node (lf 4899528711) (lf 113262180548666) (lf 4899528711) (lf 4899528711)) (node (lf 8855486620552901755048) (lf 8560118003799113007142) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 3506553) (lf 4630683653) (lf 4630683653)) (node (lf 1044936279962468488) (lf 900812289282998300) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 16174915729) (lf 9372081002112122585152) (lf 16174915729) (lf 16174915729)) (lf 16443662515)) (node (node (lf 15944059559941) (lf 878304192522305566) (lf 15944059559941) (lf 15944059559941)) (node (lf 12685041813) (lf 7527028273677414498334) (lf 12685041813) (lf 12685041813)) (node (lf 2056413) (lf 8560036922513145774088) (lf 2056413) (lf 2056413)) (lf 16846315707)) (node (node (lf 82814444134824463330082835) (lf 17046683683) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 1432213955031851066) (lf 9150449844055423057960) (lf 1432213955031851066) (lf 1432213955031851066)) (node (lf 15906709733) (lf 1071946882005975076) (lf 15906709733) (lf 15906709733)) (lf 3424537)) (node (node (lf 123158188531870) (lf 92368640737296) (lf 123158188531870) (lf 123158188531870)) (node (lf 14564270277) (lf 131954818023496) (lf 14564270277) (lf 14564270277)) (node (lf 15772246187) (lf 882808893406216248) (lf 15772246187) (lf 15772246187)) (lf 3375433))) (node (node (node (lf 2617368583) (lf 3506559) (lf 2617368583) (lf 2617368583)) (node (lf 95119232770189) (lf 13690830876) (lf 95119232770189) (lf 95119232770189)) (node (lf 120960776175764) (lf 9298276037806919712880) (lf 120960776175764) (lf 120960776175764)) (lf 16980582645)) (node (node (lf 7527046280383705464964) (lf 918841537642201128) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1098981675520901284) (lf 112160789856286) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 2072797) (lf 720654015100207116) (lf 2072797) (lf 2072797)) (lf 1139544861982818492)) (node (node (lf 86871553228934) (lf 1008916280780783688) (lf 86871553228934) (lf 86871553228934)) (node (lf 175926223028280) (lf 16644407416) (lf 175926223028280) (lf 175926223028280)) (node (lf 15638257863) (lf 127555966599272) (lf 15638257863) (lf 15638257863)) (lf 3178789)) (node (node (lf 125905692598437) (lf 102264245534736) (lf 125905692598437) (lf 125905692598437)) (node (lf 15772278987) (lf 136354475212896) (lf 15772278987) (lf 15772278987)) (node (lf 132507057627309) (lf 129757942218856) (lf 132507057627309) (lf 132507057627309)) (lf 3457359))) (node (node (node (lf 4899282953) (lf 1008913528579162128) (lf 4899282953) (lf 4899282953)) (node (lf 12819161231) (lf 900825483422728220) (lf 12819161231) (lf 12819161231)) (node (lf 1827033) (lf 1540179) (lf 1827033) (lf 1827033)) (lf 16712130791)) (node (node (lf 9731956875) (lf 136350985551907) (lf 9731956875) (lf 9731956875)) (node (lf 1531963) (lf 9298023791147809767454) (lf 1531963) (lf 1531963)) (node (lf 15101304993) (lf 882782497342357516) (lf 15101304993) (lf 15101304993)) (lf 3227907)) (node (node (lf 12550660251) (lf 1117015865977405536) (lf 12550660251) (lf 12550660251)) (node (lf 1614019) (lf 1008918478260535372) (lf 1614019) (lf 1614019)) (node (lf 136905372803303) (lf 828752495148138532) (lf 136905372803303) (lf 136905372803303)) (lf 3211569)) (node (node (lf 31338833174565) (lf 7379562399781945344016) (lf 31338833174565) (lf 31338833174565)) (node (lf 15906611405) (lf 9298059835337991585850) (lf 15906611405) (lf 15906611405)) (lf 69826438291535) (lf 3539297)))) (node (node (node (node (lf 1597579) (lf 3441009) (lf 1597579) (lf 1597579)) (node (lf 92919941079177) (lf 837756396002066460) (lf 92919941079177) (lf 92919941079177)) (node (lf 13893214353) (lf 8855365002464456196160) (lf 13893214353) (lf 13893214353)) (lf 1657386792662171752)) (node (node (lf 9597722763) (lf 136352529055772) (lf 9597722763) (lf 9597722763)) (node (lf 1378133375235407890) (lf 1117015860944044060) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 16711885001) (lf 87970057420808) (lf 16711885001) (lf 16711885001)) (lf 2056315)) (node (node (lf 79724190736521) (lf 15033172035) (lf 79724190736521) (lf 79724190736521)) (node (lf 139100906021037) (lf 113260972589096) (lf 139100906021037) (lf 139100906021037)) (node (lf 1990851) (lf 7231871352502177021966) (lf 1990851) (lf 1990851)) (lf 3244303)) (node (node (lf 105014166282383) (lf 1080943082922541072) (lf 105014166282383) (lf 105014166282383)) (node (lf 15503843527) (lf 138550948364346) (lf 15503843527) (lf 15503843527)) (node (lf 7449976939) (lf 127554489745446) (lf 7449976939) (lf 7449976939)) (lf 3408193))) (node (node (node (lf 11074084997) (lf 3375485) (lf 11074084997) (lf 11074084997)) (node (lf 1342130966965346338) (lf 1409052) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 16175079569) (lf 9298276015816687157320) (lf 16175079569) (lf 16175079569)) (lf 68727597867123)) (node (node (lf 9887797105876965343236) (lf 1008913529518686238) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 16443138197) (lf 11544018974) (lf 16443138197) (lf 16443138197)) (node (lf 2056347) (lf 1044909887320358920) (lf 2056347) (lf 2056347)) (lf 68727732084845)) (node (node (lf 1220629) (lf 900827140340645946) (lf 1220629) (lf 1220629)) (node (lf 140200686117051) (lf 8855446054063609479208) (lf 140200686117051) (lf 140200686117051)) (node (lf 16443613413) (lf 103365502828586) (lf 16443613413) (lf 16443613413)) (lf 3375389)) (node (node (lf 319523) (lf 8855193839290336739344) (lf 319523) (lf 319523)) (node (lf 128106595131529) (lf 113263388508236) (lf 128106595131529) (lf 128106595131529)) (node (lf 68726792478797) (lf 127555697705016) (lf 68726792478797) (lf 68726792478797)) (lf 3490121))) (node (node (node (lf 13355786375) (lf 136352529055779) (lf 13355786375) (lf 13355786375)) (node (lf 846771849111306380) (lf 16643981340) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 729159) (lf 9127485448) (lf 729159) (lf 729159)) (lf 16980549861)) (node (node (lf 1171471) (lf 1409059) (lf 1171471) (lf 1171471)) (node (lf 1098981675520786580) (lf 136350046027806) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 1040479) (lf 846754804666581004) (lf 1040479) (lf 1040479)) (lf 14093884496544365527102)) (node (node (lf 1261056275651919880) (lf 1117002671837872200) (lf 1261056275651919880) (lf 1261056275651919880)) (node (lf 106115691421857) (lf 918836590108311610) (lf 106115691421857) (lf 106115691421857)) (node (lf 15503777959) (lf 13154648132) (lf 15503777959) (lf 15503777959)) (lf 3326245)) (node (node (lf 15369347237) (lf 113259361976336) (lf 15369347237) (lf 15369347237)) (node (lf 59928551710733) (lf 138554572243056) (lf 59928551710733) (lf 59928551710733)) (lf 139104127393965) (lf 3424599))) (node (node (node (lf 92918464454789) (lf 89620801110044) (lf 92918464454789) (lf 92918464454789)) (node (lf 104465014505614) (lf 1116998268757737500) (lf 104465014505614) (lf 104465014505614)) (node (lf 2023647) (lf 13154017348) (lf 2023647) (lf 2023647)) (lf 2039929)) (node (node (lf 13892722831) (lf 139649520484387) (lf 13892722831) (lf 13892722831)) (node (lf 11585104751532957909018) (lf 9298059819944828796958) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 876645) (lf 1071960074803331084) (lf 876645) (lf 876645)) (lf 3318163)) (node (node (lf 1279038238836817932) (lf 1135039060579942512) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 97926681079912863791333380) (lf 1117005968829251662) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 136904835915945) (lf 846777896021721124) (lf 136904835915945) (lf 136904835915945)) (lf 3326257)) (node (node (lf 26940786663433) (lf 9150449830861283524624) (lf 26940786663433) (lf 26940786663433)) (node (lf 130305886822541) (lf 8855446063959214129210) (lf 130305886822541) (lf 130305886822541)) (lf 16175194347) (lf 3309923))))) (node (node (node (node (node (lf 90119) (lf 3309929) (lf 90119) (lf 90119)) (node (lf 31339370061861) (lf 9371846788543219826704) (lf 31339370061861) (lf 31339370061861)) (node (lf 12322920488879339946054) (lf 9372080998813587701818) (lf 12322920488879339946054) (lf 12322920488879339946054)) (lf 16175194319)) (node (node (lf 7379454313395251101828) (lf 1597468) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 35737416572945) (lf 1144024264971190300) (lf 35737416572945) (lf 35737416572945)) (node (lf 6510288969) (lf 630578717843881992) (lf 6510288969) (lf 6510288969)) (lf 13872496543863466033208)) (node (node (lf 13892837519) (lf 12482797626) (lf 13892837519) (lf 13892837519)) (node (lf 7010609527555859234970) (lf 9298167906335885885470) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1925349) (lf 129751768203276) (lf 1925349) (lf 1925349)) (lf 3178761)) (node (node (lf 1302559) (lf 1144050657881211000) (lf 1302559) (lf 1302559)) (node (lf 13490495621) (lf 1117024660526923888) (lf 13490495621) (lf 13490495621)) (node (lf 136904835899561) (lf 8781532974780047196196) (lf 136904835899561) (lf 136904835899561)) (lf 3178809))) (node (node (node (lf 1409359877) (lf 3277173) (lf 1409359877) (lf 1409359877)) (node (lf 101716168319113) (lf 1008893184392282140) (lf 101716168319113) (lf 101716168319113)) (node (lf 15101190289) (lf 9298167925027583557696) (lf 15101190289) (lf 15101190289)) (lf 16175194349)) (node (node (lf 13624270987) (lf 94568940027934) (lf 13624270987) (lf 13624270987)) (node (lf 16308920467) (lf 1144046255204073500) (lf 16308920467) (lf 16308920467)) (node (lf 1007699) (lf 738665108900970504) (lf 1007699) (lf 1007699)) (lf 17114833147)) (node (node (lf 10805715087) (lf 16107724912) (lf 10805715087) (lf 10805715087)) (node (lf 1135012671898730668) (lf 139649252048936) (lf 1135012671898730668) (lf 1135012671898730668)) (node (lf 7047258181) (lf 104463134605326) (lf 7047258181) (lf 7047258181)) (lf 3522833)) (node (node (lf 8191210140077751713934) (lf 86871082516496) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12101532535098123534404) (lf 123158187999296) (lf 12101532535098123534404) (lf 12101532535098123534404)) (node (lf 16040960235) (lf 127555966140464) (lf 16040960235) (lf 16040960235)) (lf 3547567))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 15772000427) (lf 123156845821980) (lf 15772000427) (lf 15772000427)) (node (lf 1080987069697294480) (lf 9298276019115222040654) (lf 1080987069697294480) (lf 1080987069697294480)) (lf 16712114419)) (node (node (lf 112709673787531) (lf 1116999920575774750) (lf 112709673787531) (lf 112709673787531)) (node (lf 16443187365) (lf 1008900885134966814) (lf 16443187365) (lf 16443187365)) (node (lf 8389369933) (lf 1098981672299167752) (lf 8389369933) (lf 8389369933)) (lf 14020088513050675347548)) (node (node (lf 1220741) (lf 918841539252813888) (lf 1220741) (lf 1220741)) (node (lf 17114325179) (lf 12483657786) (lf 17114325179) (lf 17114325179)) (node (lf 15369543845) (lf 129753110380592) (lf 15369543845) (lf 15369543845)) (lf 3522845)) (node (node (lf 1400995) (lf 918828891647868944) (lf 1400995) (lf 1400995)) (node (lf 8560262138234951729288) (lf 139651667968076) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 139104127639757) (lf 15839232108) (lf 139104127639757) (lf 139104127639757)) (lf 3391821))) (node (node (node (lf 1122313) (lf 9663963152) (lf 1122313) (lf 1122313)) (node (lf 1062952877763625100) (lf 918836583665713180) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 679959) (lf 104464342736958) (lf 679959) (lf 679959)) (lf 8121147507)) (node (node (lf 43432789794827) (lf 107214867365946) (lf 43432789794827) (lf 43432789794827)) (node (lf 8120639529) (lf 9297996769550045495326) (lf 8120639529) (lf 8120639529)) (node (lf 1826975) (lf 87970325856268) (lf 1826975) (lf 1826975)) (lf 1148555360443678942)) (node (node (lf 2080612379) (lf 1135019269370642508) (lf 2080612379) (lf 2080612379)) (node (lf 869299194305118368) (lf 1144016571477246010) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 66528037642313) (lf 15839002732) (lf 66528037642313) (lf 66528037642313)) (lf 3326247)) (node (node (lf 10847144904496058220550) (lf 139647641436176) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 12249124504285601153036) (lf 7379562422871689527354) (lf 12249124504285601153036) (lf 12249124504285601153036)) (lf 9298240007367613317292) (lf 3318163)))) (node (node (node (node (lf 1204357) (lf 3244397) (lf 1204357) (lf 1204357)) (node (lf 57728185999397) (lf 9372026932528314974224) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644899552838074382) (lf 9150485886046581620800) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 17114718415)) (node (node (lf 1138699) (lf 107215269134364) (lf 1138699) (lf 1138699)) (node (lf 1369129474381381648) (lf 1144026463994478620) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 729161) (lf 76974940848136) (lf 729161) (lf 729161)) (lf 136904835801273)) (node (node (lf 26939175854093) (lf 12885450816) (lf 26939175854093) (lf 26939175854093)) (node (lf 9224218816401005428890) (lf 9372062969021915398174) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1925351) (lf 87970460073998) (lf 1925351) (lf 1925351)) (lf 3326217)) (node (node (lf 10551960982613777399822) (lf 94567663894544) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8412634141899923931268) (lf 105565599039546) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 136904835670185) (lf 828753594659766310) (lf 136904835670185) (lf 136904835670185)) (lf 3162431))) (node (node (node (lf 2483134469) (lf 3424633) (lf 2483134469) (lf 2483134469)) (node (lf 828755251310133384) (lf 1144001175226662940) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13758963857) (lf 9372026958916594040896) (lf 13758963857) (lf 13758963857)) (lf 7852679219)) (node (node (lf 1155085) (lf 10940039198) (lf 1155085) (lf 1155085)) (node (lf 12416606357) (lf 92369580261406) (lf 12416606357) (lf 12416606357)) (node (lf 1007643) (lf 90169080578056) (lf 1007643) (lf 1007643)) (lf 17114816755)) (node (node (lf 10805715081) (lf 16644595832) (lf 10805715081) (lf 10805715081)) (node (lf 69823350956063) (lf 7527136365566029725736) (lf 69823350956063) (lf 69823350956063)) (node (lf 7315693605) (lf 747687708834709540) (lf 7315693605) (lf 7315693605)) (lf 3326229)) (node (node (lf 123708011454609) (lf 8855148803294062952464) (lf 123708011454609) (lf 123708011454609)) (node (lf 12101532535098123517960) (lf 139650862661696) (lf 12101532535098123517960) (lf 12101532535098123517960)) (node (lf 16846282987) (lf 15972810800) (lf 16846282987) (lf 16846282987)) (lf 3260741))) (node (node (node (lf 1006706695) (lf 3408255) (lf 1006706695) (lf 1006706695)) (node (lf 15772115115) (lf 12482723868) (lf 15772115115) (lf 15772115115)) (node (lf 679955) (lf 9298276029010826690656) (lf 679955) (lf 679955)) (lf 2007283)) (node (node (lf 112711552835717) (lf 13087604776) (lf 112711552835717) (lf 112711552835717)) (node (lf 16443220117) (lf 102265185058846) (lf 16443220117) (lf 16443220117)) (node (lf 15101305037) (lf 127552476479496) (lf 15101305037) (lf 15101305037)) (lf 1139548161054572732)) (node (node (lf 188423) (lf 1135012670153392192) (lf 188423) (lf 188423)) (node (lf 1581121) (lf 13825835086) (lf 1581121) (lf 1581121)) (node (lf 7449927719) (lf 103366442352696) (lf 7449927719) (lf 7449927719)) (lf 3473695)) (node (node (lf 1315106069256880132) (lf 1116987275252531216) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 13893214411) (lf 138552290541646) (lf 13893214411) (lf 13893214411)) (node (lf 132507057823917) (lf 129755123646526) (lf 132507057823917) (lf 132507057823917)) (lf 3359055))) (node (node (node (lf 2751602697) (lf 878304191582781456) (lf 2751602697) (lf 2751602697)) (node (lf 12819193999) (lf 1116994970222805020) (lf 12819193999) (lf 12819193999)) (node (lf 581655) (lf 107757710114864) (lf 581655) (lf 581655)) (lf 8523800679)) (node (node (lf 9961593097067841052682) (lf 123156846370912) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 16711622825) (lf 7600923336363444011038) (lf 16711622825) (lf 16711622825)) (node (lf 1585320401457348696) (lf 8560027917512914272268) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 9408965512754617893054)) (node (node (lf 3959676955) (lf 1080987068958376032) (lf 3959676955) (lf 3959676955)) (node (lf 1597507) (lf 1117002670294368328) (lf 1597507) (lf 1597507)) (node (lf 108807751488355205487820840) (lf 6789149506826970382372) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309867)) (node (node (lf 1035920284480454790) (lf 9150422809263519252496) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 130305886871749) (lf 9150449853951027707962) (lf 130305886871749) (lf 130305886871749)) (lf 62129856897103) (lf 3473761)))) (node (node (node (node (lf 1335431) (lf 3285391) (lf 1335431) (lf 1335431)) (node (lf 57727649128457) (lf 756691601501437980) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214409) (lf 9150503900445091135552) (lf 13893214409) (lf 13893214409)) (lf 62129856946225)) (node (node (lf 2885804043) (lf 123158389325852) (lf 2885804043) (lf 2885804043)) (node (lf 11216124835161333628944) (lf 1135020364117164060) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 2040025) (lf 846754804398145544) (lf 2040025) (lf 2040025)) (lf 9187586568371679461560)) (node (node (lf 1225005488064806924) (lf 13826023502) (lf 1225005488064806924) (lf 1225005488064806924)) (node (lf 139101174472891) (lf 105564391079976) (lf 139101174472891) (lf 139101174472891)) (node (lf 1990891) (lf 7231862345302922264590) (lf 1990891) (lf 1990891)) (lf 3293453)) (node (node (lf 105014166282395) (lf 900799095143366672) (lf 105014166282395) (lf 105014166282395)) (node (lf 6912860231) (lf 123157785346106) (lf 6912860231) (lf 6912860231)) (node (lf 9150634525732254580904) (lf 101166210285606) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3326271))) (node (node (node (lf 4630814725) (lf 3539321) (lf 4630814725) (lf 4630814725)) (node (lf 1044936279962452104) (lf 927833887449874460) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 16175079625) (lf 9150512912042392404040) (lf 16175079625) (lf 16175079625)) (lf 16577880243)) (node (node (lf 42333143965709) (lf 864780749256523806) (lf 42333143965709) (lf 42333143965709)) (node (lf 16443220147) (lf 8855193846986918133790) (lf 16443220147) (lf 16443220147)) (node (lf 1810587) (lf 91268592222216) (lf 1810587) (lf 1810587)) (lf 16846250171)) (node (node (lf 10134659219) (lf 17046986878) (lf 10134659219) (lf 10134659219)) (node (lf 1432213955031851038) (lf 9298023796645367906344) (lf 1432213955031851038) (lf 1432213955031851038)) (node (lf 16443580645) (lf 11007164452) (lf 16443580645) (lf 16443580645)) (lf 3473689)) (node (node (lf 1008911880453079184) (lf 7084306408210998558736) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 15638012101) (lf 136352864600136) (lf 15638012101) (lf 15638012101)) (node (lf 9224444023324234301610) (lf 1044938479991849016) (lf 9224444023324234301610) (lf 9224444023324234301610)) (lf 3408201))) (node (node (node (lf 9597689991) (lf 3539327) (lf 9597689991) (lf 9597689991)) (node (lf 130303739125925) (lf 13825064988) (lf 130303739125925) (lf 130303739125925)) (node (lf 134155184308372) (lf 9372063014101892137072) (lf 134155184308372) (lf 134155184308372)) (lf 16712114405)) (node (node (lf 918828891648401546) (lf 1008913530189774888) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 1098981675520901268) (lf 113260301500446) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 16980353229) (lf 6051171644292049518604) (lf 16980353229) (lf 16980353229)) (lf 2089087)) (node (node (lf 3825393673) (lf 1080973874818842696) (lf 3825393673) (lf 3825393673)) (node (lf 175926223028272) (lf 16912842876) (lf 175926223028272) (lf 175926223028272)) (node (lf 15638257831) (lf 1540256) (lf 15638257831) (lf 15638257831)) (lf 3195173)) (node (node (lf 11342749829) (lf 105562780467216) (lf 11342749829) (lf 11342749829)) (node (lf 8634004080183119200394) (lf 138553498501216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 139104127590605) (lf 130857453863016) (lf 139104127590605) (lf 139104127590605)) (lf 3490127))) (node (node (node (lf 79791760605864921497911300) (lf 1116999919636250640) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 16040583335) (lf 918839882200645660) (lf 16040583335) (lf 16040583335)) (node (lf 1777863) (lf 1540191) (lf 1777863) (lf 1777863)) (lf 17114783987)) (node (node (lf 87420906365063) (lf 136350985551939) (lf 87420906365063) (lf 87420906365063)) (node (lf 34638576115755) (lf 9371810767442782191646) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272225) (lf 9395634188) (lf 15101272225) (lf 15101272225)) (lf 3252619)) (node (node (lf 12550627475) (lf 1135030264486920288) (lf 12550627475) (lf 12550627475)) (node (lf 1630403) (lf 1117004869317623884) (lf 1630403) (lf 1630403)) (node (lf 132506789404873) (lf 103365099257892) (lf 132506789404873) (lf 132506789404873)) (lf 3244337)) (node (node (lf 22542605918217) (lf 7527136352371890192400) (lf 22542605918217) (lf 22542605918217)) (node (lf 14832738445) (lf 9150503897146556252218) (lf 14832738445) (lf 14832738445)) (lf 13503584177088541573222) (lf 3162467)))) (node (node (node (node (lf 1335443) (lf 3457393) (lf 1335443) (lf 1335443)) (node (lf 128104447402149) (lf 864777994168942620) (lf 128104447402149) (lf 128104447402149)) (node (lf 15101190345) (lf 9150512907644345892928) (lf 15101190345) (lf 15101190345)) (lf 1657386792662171696)) (node (node (lf 10403029131) (lf 138551552344092) (lf 10403029131) (lf 10403029131)) (node (lf 1378164162030886946) (lf 1135030259721961500) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 761931) (lf 103364831543304) (lf 761931) (lf 761931)) (lf 8523849851)) (node (node (lf 88520417992845) (lf 15033983072) (lf 88520417992845) (lf 88520417992845)) (node (lf 12953559213) (lf 123156577386536) (lf 12953559213) (lf 12953559213)) (node (lf 1597603) (lf 103363622862862) (lf 1597603) (lf 1597603)) (lf 3293455)) (node (node (lf 8191075032088930599054) (lf 1116971880478375952) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8486430125394151096454) (lf 139650460008506) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7315742795) (lf 12617859114) (lf 7315742795) (lf 7315742795)) (lf 3440961))) (node (node (node (lf 13221568645) (lf 3391869) (lf 13221568645) (lf 13221568645)) (node (lf 1342130965958639626) (lf 102266124582940) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1080987069697327304) (lf 9372081006510169096264) (lf 1080987069697327304) (lf 1080987069697327304)) (lf 68727597867109)) (node (node (lf 9887797112474236461066) (lf 1080971123556745246) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 12685090981) (lf 837764099294576670) (lf 12685090981) (lf 12685090981)) (node (lf 1126021967398912154) (lf 9127198728) (lf 1126021967398912154) (lf 1126021967398912154)) (lf 14020088513050675347548)) (node (node (lf 1946329107) (lf 918841538850160698) (lf 1946329107) (lf 1946329107)) (node (lf 12953575583) (lf 9298167911833444024360) (lf 12953575583) (lf 12953575583)) (node (lf 15906676933) (lf 11409817642) (lf 15906676933) (lf 15906676933)) (lf 3391773)) (node (node (lf 352291) (lf 9371702673355143708688) (lf 352291) (lf 352291)) (node (lf 15638143177) (lf 123158993305676) (lf 15638143177) (lf 15638143177)) (node (lf 68727060930637) (lf 129754720993336) (lf 68727060930637) (lf 68727060930637)) (lf 3539273))) (node (node (node (lf 11208351879) (lf 89619861569552) (lf 11208351879) (lf 11208351879)) (node (lf 1062952877763674276) (lf 16912449564) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 974937) (lf 882782498349154316) (lf 974937) (lf 974937)) (lf 16980549861)) (node (node (lf 17043571204107) (lf 1409187) (lf 17043571204107) (lf 17043571204107)) (node (lf 1515577) (lf 138549069316126) (lf 1515577) (lf 1515577)) (node (lf 778271) (lf 8781289767206029213708) (lf 778271) (lf 778271)) (lf 14093884494345342271550)) (node (node (lf 1261056277933637652) (lf 1135017070347386952) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 106115691389089) (lf 927843789363068986) (lf 106115691389089) (lf 106115691389089)) (node (lf 1908841) (lf 1062977066146562152) (lf 1908841) (lf 1908841)) (lf 3162407)) (node (node (lf 8412490009117514285188) (lf 123154966773776) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928551661581) (lf 139654083887216) (lf 59928551661581) (lf 59928551661581)) (lf 9298240007368016167116) (lf 3490135))) (node (node (node (lf 110512261111941) (lf 107212987154460) (lf 110512261111941) (lf 110512261111941)) (node (lf 130854635782310) (lf 1135012667535654940) (lf 130854635782310) (lf 130854635782310)) (node (lf 2023623) (lf 15570108499) (lf 2023623) (lf 2023623)) (lf 66528440295481)) (node (node (lf 10671480971) (lf 139649520484419) (lf 10671480971) (lf 10671480971)) (node (lf 11585104751532957843482) (lf 9150503881753393463326) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 942181) (lf 1098981672567603212) (lf 942181) (lf 942181)) (lf 3326211)) (node (node (lf 10478164980977407000588) (lf 1144046257687216240) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 11953940559313576148996) (lf 1144027566593523790) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 136905372803301) (lf 8560118002699601379364) (lf 136905372803301) (lf 136905372803301)) (lf 3162419)) (node (node (lf 57727649128487) (lf 9298023783451228373008) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 9150593969139103825978) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 140203907735783) (lf 3342691))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3342697) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 9298086833846011674640) (lf 26940786647049) (lf 26940786647049)) (node (lf 12322848423038629232654) (lf 7527172407557188288576) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 17114718443)) (node (node (lf 900812293645844612) (lf 102265520603164) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 62126769446953) (lf 1008918473160097820) (lf 62126769446953) (lf 62126769446953)) (node (lf 8120967257) (lf 6789032397843495747592) (lf 8120967257) (lf 8120967257)) (lf 13872496543862660726840)) (node (node (lf 7600770206283894702214) (lf 13087752250) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 9224227824150620029098) (lf 9371954882630858309662) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 1990885) (lf 130851279847436) (lf 1990885) (lf 1990885)) (lf 3211529)) (node (node (lf 34636696870927) (lf 1144052856904466556) (lf 34636696870927) (lf 34636696870927)) (node (lf 15369609413) (lf 1135039059036438640) (lf 15369609413) (lf 15369609413)) (node (lf 128108474212521) (lf 8707908128071660404772) (lf 128108474212521) (lf 128108474212521)) (lf 3359035))) (node (node (node (lf 2483101701) (lf 3252619) (lf 2483101701) (lf 2483101701)) (node (lf 128105521160357) (lf 1080950779503951900) (lf 128105521160357) (lf 128105521160357)) (node (lf 16174932113) (lf 9371954901322555981888) (lf 16174932113) (lf 16174932113)) (lf 16175194345)) (node (node (lf 11476885643) (lf 94568603738142) (lf 11476885643) (lf 11476885643)) (node (lf 1089973376418857106) (lf 1135043453861691420) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 679963) (lf 7231862342004387381256) (lf 679963) (lf 679963)) (lf 16980599027)) (node (node (lf 88520417976457) (lf 16643981347) (lf 88520417976457) (lf 88520417976457)) (node (lf 1564735) (lf 7084387486198430908456) (lf 1564735) (lf 1564735)) (node (lf 7047258149) (lf 8781532962685419290638) (lf 7047258149) (lf 7047258149)) (lf 3424531)) (node (node (lf 106113677910161) (lf 6862900443329807499280) (lf 106113677910161) (lf 106113677910161)) (node (lf 12101460469257547055112) (lf 131954281152576) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 16846266603) (lf 1540144) (lf 16846266603) (lf 16846266603)) (lf 3178821))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 102815948431499) (lf 131952938975260) (lf 102815948431499) (lf 102815948431499)) (node (lf 1080987069563076752) (lf 9372062995410194464846) (lf 1080987069563076752) (lf 1080987069563076752)) (lf 16712114419)) (node (node (lf 112711552835723) (lf 1135014319085289502) (lf 112711552835723) (lf 112711552835723)) (node (lf 16443187349) (lf 1080958479173025822) (lf 16443187349) (lf 16443187349)) (node (lf 6241755165) (lf 12617580552) (lf 6241755165) (lf 6241755165)) (lf 1711436585663037532)) (node (node (lf 1237015) (lf 1008913531800387648) (lf 1237015) (lf 1237015)) (node (lf 140200551866527) (lf 12886310976) (lf 140200551866527) (lf 140200551866527)) (node (lf 9003074085041038983332) (lf 130852622024752) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3359007)) (node (node (lf 1466531) (lf 927836090902626320) (lf 1466531) (lf 1466531)) (node (lf 1663051) (lf 123159127523406) (lf 1663051) (lf 1663051)) (node (lf 139104127639725) (lf 15973449838) (lf 139104127639725) (lf 139104127639725)) (lf 3457357))) (node (node (node (lf 1140924423) (lf 10939924496) (lf 1140924423) (lf 1140924423)) (node (lf 12819194023) (lf 927843783054671900) (lf 12819194023) (lf 12819194023)) (node (lf 778311) (lf 1310803) (lf 778311) (lf 778311)) (lf 8523817079)) (node (node (lf 43432789794823) (lf 112161730093132) (lf 43432789794823) (lf 43432789794823)) (node (lf 1405189058732695592) (lf 9371783745845017919518) (lf 1405189058732695592) (lf 1405189058732695592)) (node (lf 1843297) (lf 10738565132) (lf 1843297) (lf 1843297)) (lf 1148555360443547838)) (node (node (lf 1946378259) (lf 1144026466477916236) (lf 1946378259) (lf 1946378259)) (node (lf 106115624304800) (lf 918844286689706056) (lf 106115624304800) (lf 106115624304800)) (node (lf 66528037642281) (lf 15973220462) (lf 66528037642281) (lf 66528037642281)) (lf 3162411)) (node (node (lf 11342766215) (lf 7084387473004291375120) (lf 11342766215) (lf 11342766215)) (node (lf 12249124504285601103884) (lf 7527136375461634375738) (lf 12249124504285601103884) (lf 12249124504285601103884)) (lf 1957999) (lf 3375457)))) (node (node (node (node (lf 1335429) (lf 3309933) (lf 1335429) (lf 1335429)) (node (lf 57727112224777) (lf 9298275985030361579536) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714383) (lf 9298059838636526469184) (lf 16040714383) (lf 16040714383)) (lf 9372026984762366017742)) (node (node (lf 1006739467) (lf 109964249595932) (lf 1006739467) (lf 1006739467)) (node (lf 1369155863667154984) (lf 1008919572671741980) (lf 1369155863667154984) (lf 1369155863667154984)) (node (lf 991321) (lf 720654014831771656) (lf 991321) (lf 991321)) (lf 1121531563521933528)) (node (node (lf 26939175854089) (lf 13087801408) (lf 26939175854089) (lf 26939175854089)) (node (lf 9224227823600260169882) (lf 9372080983420424912926) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1990887) (lf 1071944681774759950) (lf 1990887) (lf 1990887)) (lf 3178765)) (node (node (lf 10551960982613777367054) (lf 9663905808) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1630279) (lf 109963645616186) (lf 1630279) (lf 1630279)) (node (lf 9150666052579048063176) (lf 1044926379994775590) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3244351))) (node (node (node (lf 4630618117) (lf 3449251) (lf 4630618117) (lf 4630618117)) (node (lf 1044936279962468516) (lf 11274616860) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 16175079629) (lf 9298276011418640646208) (lf 16175079629) (lf 16175079629)) (lf 7986896947)) (node (node (lf 15944059559947) (lf 10603749406) (lf 15944059559947) (lf 15944059559947)) (node (lf 16443187379) (lf 7084306415907579953182) (lf 16443187379) (lf 16443187379)) (node (lf 104576584825608356753915930) (lf 747672308155727880) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 17114816747)) (node (node (lf 720655664502898824) (lf 16912769148) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 69823216705567) (lf 7600923341861002149928) (lf 69823216705567) (lf 69823216705567)) (node (lf 7852564549) (lf 103365100175396) (lf 7852564549) (lf 7852564549)) (lf 3375385)) (node (node (lf 105563922088080) (lf 9150296708473952649232) (lf 105563922088080) (lf 105563922088080)) (node (lf 128106595147973) (lf 113263120072776) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040943819) (lf 12617924658) (lf 16040943819) (lf 16040943819)) (lf 3293509))) (node (node (node (lf 2617319431) (lf 3441023) (lf 2617319431) (lf 2617319431)) (node (lf 8633913990596238000266) (lf 12885426204) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 16443449541) (lf 9372063005305799114848) (lf 16443449541) (lf 16443449541)) (lf 139104933028069)) (node (node (lf 774698310208405636) (lf 878307491728326696) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 16443023509) (lf 105563719991326) (lf 16443023509) (lf 16443023509)) (node (lf 16980386013) (lf 130851011411976) (lf 16980386013) (lf 16980386013)) (lf 1139548160517701820)) (node (node (lf 10671546515) (lf 1135014321366990912) (lf 10671546515) (lf 10671546515)) (node (lf 35738356228145) (lf 15033794656) (lf 35738356228145) (lf 35738356228145)) (node (lf 16040927463) (lf 12349341752) (lf 16040927463) (lf 16040927463)) (lf 3490079)) (node (node (lf 11611218085) (lf 1135001673762045968) (lf 11611218085) (lf 11611218085)) (node (lf 15772262603) (lf 139651802185806) (lf 15772262603) (lf 15772262603)) (node (lf 139104396091597) (lf 129755526299716) (lf 139104396091597) (lf 139104396091597)) (lf 3408207))) (node (node (node (lf 4899086345) (lf 864780748316999696) (lf 4899086345) (lf 4899086345)) (node (lf 16040583339) (lf 1135009369000722460) (lf 16040583339) (lf 16040583339)) (node (lf 974871) (lf 679984) (lf 974871) (lf 974871)) (lf 16712130803)) (node (node (lf 9961593097067841052678) (lf 123158389948512) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 136902151184553) (lf 8855301933377975222302) (lf 136902151184553) (lf 136902151184553)) (node (lf 193520556818524) (lf 8781388846397831544844) (lf 193520556818524) (lf 193520556818524)) (lf 3162371)) (node (node (lf 10671579283) (lf 1117015860944044067) (lf 10671579283) (lf 10671579283)) (node (lf 565315) (lf 1144024268058640456) (lf 565315) (lf 565315)) (node (lf 108807456308923179341512744) (lf 8560036937906308562980) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3326251)) (node (node (lf 1384489) (lf 9297996761853464100880) (lf 1384489) (lf 1384489)) (node (lf 15906480325) (lf 9371810782835944980538) (lf 15906480325) (lf 15906480325)) (lf 69826572574799) (lf 3490145)))) (node (node (node (node (lf 1597575) (lf 3342703) (lf 1597575) (lf 1597575)) (node (lf 57728185999369) (lf 94568603435036) (lf 57728185999369) (lf 57728185999369)) (node (lf 15101190349) (lf 9298077853035035983936) (lf 15101190349) (lf 15101190349)) (lf 62129856913457)) (node (node (lf 2885902347) (lf 131952334995484) (lf 2885902347) (lf 2885902347)) (node (lf 11216124835161333628944) (lf 1144027563506122780) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 15101272265) (lf 8781289765007005958152) (lf 15101272265) (lf 15101272265)) (lf 1121531562716496056)) (node (node (lf 1225005488064806920) (lf 15033172003) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 12685107373) (lf 109962437656616) (lf 12685107373) (lf 12685107373)) (node (lf 1925315) (lf 8781388847497343172622) (lf 1925315) (lf 1925315)) (lf 3326221)) (node (node (lf 88521357582479) (lf 918813493921284112) (lf 88521357582479) (lf 88521357582479)) (node (lf 13893181639) (lf 131953878499386) (lf 13893181639) (lf 13893181639)) (node (lf 9150666052579047833768) (lf 882808892198256678) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3350935))) (node (node (node (lf 9463472261) (lf 3187075) (lf 9463472261) (lf 9463472261)) (node (lf 1400875) (lf 1080956277062172700) (lf 1400875) (lf 1400875)) (node (lf 15101141137) (lf 9298239987019668127816) (lf 15101141137) (lf 15101141137)) (lf 1126035163149394098)) (node (node (lf 42333143932933) (lf 900827138461597726) (lf 42333143932933) (lf 42333143932933)) (node (lf 12013838485) (lf 9150341752166807830558) (lf 12013838485) (lf 12013838485)) (node (lf 2056395) (lf 828737101985349640) (lf 2056395) (lf 2056395)) (lf 9372081034555501134010)) (node (node (lf 12013707411) (lf 17046683715) (lf 12013707411) (lf 12013707411)) (node (lf 12953575611) (lf 9371810772940340330536) (lf 12953575611) (lf 12953575611)) (node (lf 15638241477) (lf 91270202916902) (lf 15638241477) (lf 15638241477)) (lf 3490073)) (node (node (lf 123158188531856) (lf 7527028265980833103888) (lf 123158188531856) (lf 123158188531856)) (node (lf 13490495625) (lf 138551887888456) (lf 13490495625) (lf 13490495625)) (node (lf 1941613) (lf 1062952878501363768) (lf 1941613) (lf 1941613)) (lf 3424585))) (node (node (node (lf 10134560903) (lf 1597475) (lf 10134560903) (lf 10134560903)) (node (lf 130303739125901) (lf 15033171996) (lf 130303739125901) (lf 130303739125901)) (node (lf 134154915709076) (lf 9372081032898448162936) (lf 134154915709076) (lf 134154915709076)) (lf 16712114405)) (node (node (lf 918828891447050372) (lf 1080956277062393896) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 1098979476094877844) (lf 123155906297886) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 794719) (lf 6124958620587021942796) (lf 794719) (lf 794719)) (lf 14093884496544902529118)) (node (node (lf 3825377289) (lf 1117002666804314147) (lf 3825377289) (lf 3825377289)) (node (lf 1441187619047669808) (lf 17047060606) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 16040911015) (lf 1071961175657136190) (lf 16040911015) (lf 16040911015)) (lf 3227941)) (node (node (lf 15369314469) (lf 109960827043856) (lf 15369314469) (lf 15369314469)) (node (lf 1679437) (lf 139653010145376) (lf 1679437) (lf 1679437)) (lf 139104127590573) (lf 3539279))) (node (node (node (lf 92918464454791) (lf 1135014318145765392) (lf 92918464454791) (lf 92918464454791)) (node (lf 16040386703) (lf 927847081589604380) (lf 16040386703) (lf 16040386703)) (node (lf 2023641) (lf 1827004) (lf 2023641) (lf 2023641)) (lf 17114783975)) (node (node (lf 9731956871) (lf 136352529481848) (lf 9731956871) (lf 9731956871)) (node (lf 34638576115739) (lf 8855337962174994251806) (lf 34638576115739) (lf 34638576115739)) (node (lf 1013431976714764448) (lf 101164465455116) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3285391)) (node (node (lf 12550627467) (lf 1144037463741677664) (lf 12550627467) (lf 12550627467)) (node (lf 1663171) (lf 1144026467081896012) (lf 1663171) (lf 1663171)) (node (lf 132506789404841) (lf 1044925280483147812) (lf 132506789404841) (lf 132506789404841)) (lf 3260721)) (node (node (lf 57727112241189) (lf 7600923328666862616592) (lf 57727112241189) (lf 57727112241189)) (node (lf 15906480269) (lf 9298077849736501100602) (lf 15906480269) (lf 15906480269)) (lf 13503521126143666995278) (lf 3228003)))) (node (node (node (node (lf 1597587) (lf 3482023) (lf 1597587) (lf 1597587)) (node (lf 101716168335497) (lf 900806791724777500) (lf 101716168335497) (lf 101716168335497)) (node (lf 16174932169) (lf 9298086860234290741312) (lf 16174932169) (lf 16174932169)) (lf 1657386792662138928)) (node (node (lf 11476770955) (lf 139651063988252) (lf 11476770955) (lf 11476770955)) (node (lf 1378164161560985618) (lf 1144037459110920220) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 1007709) (lf 1044923083607834632) (lf 1007709) (lf 1007709)) (lf 8389615723)) (node (node (lf 9731956877) (lf 16107044899) (lf 9731956877) (lf 9731956877)) (node (lf 16980123837) (lf 131952670539816) (lf 16980123837) (lf 16980123837)) (node (lf 8929278100447367282850) (lf 9529851918) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3375377)) (node (node (lf 8191210140627843104918) (lf 1134986279256293392) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 7315742763) (lf 1044936275599491120) (lf 7315742763) (lf 7315742763)) (lf 3473729))) (node (node (node (lf 10000375941) (lf 3416479) (lf 10000375941) (lf 10000375941)) (node (lf 10994736881380117200906) (lf 109962706092060) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 1008919579920498832) (lf 9298167931624653324364) (lf 1008919579920498832) (lf 1008919579920498832)) (lf 1675405039932162148)) (node (node (lf 9887797112474035109892) (lf 1116979577059827742) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 12685090965) (lf 900814494077878302) (lf 12685090965) (lf 12685090965)) (node (lf 6510321741) (lf 8560117987306438590472) (lf 6510321741) (lf 6510321741)) (lf 1711436586065756268)) (node (node (lf 1946329093) (lf 1135014320964337722) (lf 1946329093) (lf 1946329093)) (node (lf 17114341567) (lf 9298239969427482083368) (lf 17114341567) (lf 17114341567)) (node (lf 15906676901) (lf 101165807632432) (lf 15906676901) (lf 15906676901)) (lf 3440925)) (node (node (lf 417827) (lf 11543904272) (lf 417827) (lf 417827)) (node (lf 14564270217) (lf 131955086458956) (lf 14564270217) (lf 14564270217)) (node (lf 13429734148749317144652) (lf 12752224318) (lf 13429734148749317144652) (lf 13429734148749317144652)) (lf 3293515))) (node (node (node (lf 11208417415) (lf 107212047613968) (lf 11208417415) (lf 11208417415)) (node (lf 1062944631225090188) (lf 17046683676) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 729111) (lf 1062926485121818636) (lf 729111) (lf 729111)) (lf 2072821)) (node (node (lf 43431850270731) (lf 1409091) (lf 43431850270731) (lf 43431850270731)) (node (lf 4362543145) (lf 139648580960286) (lf 4362543145) (lf 4362543145)) (node (lf 1843423) (lf 78074720927756) (lf 1843423) (lf 1843423)) (lf 115457101795695841518534718)) (node (node (lf 1261056277933637640) (lf 1144024269602144328) (lf 1261056277933637640) (lf 1261056277933637640)) (node (lf 106115557171361) (lf 1008908582655885370) (lf 106115557171361) (lf 106115557171361)) (node (lf 66528037642343) (lf 1071984265401319528) (lf 66528037642343) (lf 66528037642343)) (lf 3211559)) (node (node (lf 1324080283297005574) (lf 131951059927056) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 12249124504285601153092) (lf 138555109113976) (lf 12249124504285601153092) (lf 12249124504285601153092)) (lf 9298240007368016167084) (lf 3359067))) (node (node (node (lf 110512261177481) (lf 286748) (lf 110512261177481) (lf 110512261177481)) (node (lf 130853293572238) (lf 1144019866924613660) (lf 130853293572238) (lf 130853293572238)) (node (lf 1630359) (lf 5239505895649074839560) (lf 1630359) (lf 1630359)) (lf 66528306077753)) (node (node (lf 113810124955787) (lf 139651064365182) (lf 113810124955787) (lf 113810124955787)) (node (lf 11585104749883086422042) (lf 9150512888952648220702) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 876647) (lf 12617613324) (lf 876647) (lf 876647)) (lf 3350935)) (node (node (lf 1279072873654468628) (lf 1144046259834699888) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 11953940561512599404548) (lf 1080987067414872160) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 132506789388489) (lf 101166076067876) (lf 132506789388489) (lf 132506789388489)) (lf 3227955)) (node (node (lf 31338833174537) (lf 9371810759746200797200) (lf 31338833174537) (lf 31338833174537)) (node (lf 1695823) (lf 9298167921729048674362) (lf 1695823) (lf 1695823)) (lf 16175194343) (lf 3178857))))))
set_option maxRecDepth 524288 in
private def p35755 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x5f27a6c0ad02253c9626b84c10d3a3c923a3c7471092062c25686d89e9720fc4154f498e861fc44224f479e321a026f8cdf103153cc62718f309e8b12cc25a83089e87197c22a4f418cce0cac7584e859d0a0d5279fc13b02fd3cf626b848709823a623c4c83f0f113cee3038f388fb3212c3ec84709e7319d433b851e9d773aec1ab47a38f4a1e8a79bc8510fa7207c3e94f359bbe3cce25581809e631a943734f2f80de057a796c65f09a61b32795c28b06b13ca632f8f109e4f121c26184ec9e4b1b6475c84ec9e47122c790c5650d0d3c7e2aa85929e3b01bc1d54f1b8d4e1b3278cc46b07553c562be8f150a3d3c5e037815a9e2b170435486c89e27139478944eb890a13aa789c3391bc13c4626984549e1f130c2744f0d81f206da766c7990f42212c3f887470fde3b340c54f0b89d2052c3f9818b0ea31e943a84f0989761b32783c4c3091213a40ae8f058fd63c0e41787329e0319cc337851e9dff20fc41e86c29d133a240c54e859d0a212277ec32b1dc7136c2618ee29df7138c1a0819f09761b9a75fcebf0e8d3be624484d702da3b6c0c54ef78d5e1ab428f4ef58d5a18da779c4d709d53bc627186b1068e1bb2777c4d108a93bb61c0845089df130426b87e709dd3bae05681809dd30604056812e9dcf1fc43f74ee589aa39b62d286231cd93b8e2448ebd09d93b860b5817e9dbf05fc76ece8f0e613a060b2814b1d02062a76dcdf302b93b660a58eaa9daf138c1a486030dd5022e0a8839909050226044800901153b5627183490dcd3b4e26786cc9d2f15f474b4ed18e8e212c3cc83549c9f153c2998e4e9d9f02d467f4ecd88be13b2765c6450caa3b2630386090a3d3b1e32386570a3d3b1630186e49d871a843604ec18bf217f428f4ea589b63a9275fc84b0fcd3a9627687e710961d1c4248ea49d53136c7544ea789923a9a759c4df1d653af61a98ebb8fde1fc43d04eb98fce3ade42588489d6b13542e786ce9d4f0cb47534eb3892a132c27b4eb18db221244258eaf8f320d4a754c4c11d063aa441e845d107e1fa42764e9d89be3a72756c83f10793aae26e832902da062a754c4db0d3a3a0c36c883d107e2132753c4db0d3a3a0c41e883f0e922134752c18b08de1b62751c3450dcd3a8635886711d3f138c19d86e69d3b12647464e9b8a9e1b9274cc6c109da380e701883c9d2f19c427185730a3e1abc2fc86e49d2b038c08b4e93895a1b02748c6390d81193e321864f0a3d1d3e3f8874e9d1f20fc39e4e8d899e13da745c7ef0fe220ca744c3531d0f1d1c742c84b0f313a0e34e86c09d0305fc3a3884b0e7539fe3388e7d8cb239ee24a86929cf30e441d341cb806a072a73bc4d10702114a3aec2e3091e057a2adc0750eba20dc38245598ab6156424146998386156c34c4e75848a147a739c8331ce31fc439b4e6f8a661642736c5330bc139ae2d5809f04ae093a3b3c28d01b31d9c3aa40d581aa002c06c4e698b46399e04a823c9ccb132c22a4e638936163434a4e619c4e1d4a3d7c7e50f5d397e71b87529cbb0e64010437d86de0df272dc7550ece0a3a72cc08f021a02e272bc1b90471395630885dc9ca718442c84e518926120a727c6230b251a6603081ec8d231a4423b86989007209c4014e4d82ee05d40104e4b866e0c12388c8390e21392626a86cc8ddf1bbc00341e1837615340f04e47821a0a32722c1750611390e3ae88371c831dc41464e3f8a7e177a71ec82710190fe6249845487db0fe41f684bc8efb20dc3be4e3b82be1c0e38187388da71dfc413876a8d971b2c25986d29c73153c2c948258a9e1642320c36f06fe19043d6c7ad102a209237ac091047a1dac37a877f053d1bc62cf81bd0de12046388876790721dca378c09107ba16fc40486f10ece08f237fc6ff102138de41b875c9c6b20242df47618dea1d823fec5010dfe1ff2719c5dd1c63169c2d484bc9c5f0a3c3c0c75d106e1dc23b4c8390ed10a6e098829a8def1bdc3c04e2d9c4e1c3a715c373009215141c64e29892a115a395c1bb03c11bee37d872a9c4f20dc3b347158fca1c52712c7131c47209c3d54e21838201242a281dc9c3f20343abc8270ead00c6296803103991fde37a87f70a0117963b388371011178e2f185050bc9078e0de805303c5387638f8e1b90961d1a70cc5370b1d385e29e86c88b5f013c2d74af9846608b429c858e956302a425e45998b322ac457c856715ed385640f87b88b33166455b8565156916662b4856b1611165e2cc85030b2d32a60fe81f119510ee626f849909ed0ebe1dc83af0905384e2d6860e9c231ad4359851e9c1f37ac0d28e0d82e200822d7c54b03c916b62d785ad0979382e0b880aa9c1320bc39f4e07898605f42758e058e7a380e41f87e89c030f241f047d58ce619bc354851e8dc3138c24186e109791c0638087d49bff09041404dfd8d56090418d830a9bf71ac43744df98d561b426fbccaf196e080465d4df582be37ce3a3884b0e5d37c636c8def8e9e1fc4429430782d60bea182c30709760c126f6c5490b4617da6f5c14f02de06926f4c1d30b0e08ba6f3c5350b1d37962e285d50a3d378e2e385d70a3d37860b9819e9bbf12fc1f04ddd89ae12242784ddb897e376626b84e9891213a2050c09d014212f2675c1b90395322e675802d004e322a675cceb0046329a6ebc03f01a1) (ReplayFast.packedGroup 6 0x1bd424a8130991320bc3db4b699e0a0562098c6f51f9a2d1c6978b1116d210d40988b4e990f147c327866f0d1d04c616f81309707172c7ee4b698dea2d1c6978b1105be3b147e78b6916de2e0c039843b1e2210bc04480d51f4a321c15f8c8896d32d1c37a8b1106562da45a38b1105be10ec21789bf050a01b41a8879f103e1c8c7d181188e7b20fc09d873d1dc12da619582df16d201cc788813b02b21ccc417879d06a53f3e5a386f5162234bc16f8fcf1d8b3b142618efd16de01cc788813b1fbd3b1626b8b5905be01cc78787eb0f4b20bc3998f6902b104c65a287a502622d5a3d2c32b16ad04c6351813108ba3ac237acb471a5e2c4437a847308ee3f5c3528ec48e731ce41d387a50f793f5e2498fd69fcb3f945c14fe18fe63b843a2c7a50e893f5e7e98f8309223f5a7efc1591dba3b827c1cfd309222d7a37acb471a5e2c4437a8fe11fbe10d47ca8f8317062d7c7f2cf4117013e0e5a28f299e522e2c24481309e53130c26b87479e4e1fa441f873d1dc204ec79446f596222d1c7ca8d2f1fca1d1c37a8fe716d22d7c5628eab891a01cc0a5815f1be63aaa37ac6a51f061bd45b647479fa61d1c7eb8fe7899e3efa3a3cb6316ca1d1c55e4fe59fb22c446978b471fa63e547f28fd7087610bc04480d51fce27345ba806d016a0bc46434fe781aa3d045b789d11f4a01cc1428c849faf3f5c5b44fe596223f4c7e7cb5916be01cc21d842f0112270406a8fcf16b53f4e7ca8fd31fca3bf45c54fe589ae121c79381310fde1fac5b787f1105e01cc2b588330e663f8e7dc815e9fa73f4c5ac4fe1886a2d3a7efcf8316a53f762e0851e9f07135c35284e31f053e7e3528f9e9fb71a942764fd98d4a18ba7a0c4db0d463d027ebcb81170615ac24582e10cce1a8c1958fd58d0e20a4424c84b09b6212436c4fc189be3a327c1c2e11e4e1fbc3f887a11f060d4a37ac4d7090a13b43318b5305c23c9c2b58fd08c5f138c3018fc089db138c762413182d6130c26b86a3065613b43f387e9109620fc3c388490e7a0bec17e86d90db63b840c081bf026218bc2d186f48eff209c3bf4fd3890a135c5b18b6505c23c9c2b586671fa33a2c3434fcf816a32327e6c6a509c619c47624fcb8b9e1b2a7e4c4c30d463f1e0b5832f1d4b3a9422f845d1be13f1624386a3065e3a927e1c0ad07c93f061a486e89dcb139419380f9034534be77284cf1f2e34ba7dacf8d06b134be7e08ee51a5e06142678b471f86124426f8b1109ee06bc09684370b2e3ed45b68b8500e615a465d4fb58b2e2c447ca8fb516d615ac1788d9e9f872c441438b509f8334bc77284cf030a12447dfc4df09ee3ef621d81ae9f7701c465e4fb988de1a1a7dbce8f0f353ed62b38daa9e9f131c7a74fb3905a206e417881a9dcb3b945a74f6b82ba04ec7b1c4951e213b962448d2f168e3ec40b28f6b1622194c3558b571eda0c9c772849b09ba2d2403982df02963d8c0af4ee58d5619c427186e50d1e0c647cb8ee50d953ec61968fae9f5319c43494f6b9f522d3a3a3c32d0cce0b8426e814b091e3dac3a346f9800e1f9437c4fab8d563eaa7d4cfa916a53ebe26181651e1713747854fad829605727d4cb471a5e137479387ef0fe220cc3558b111f523eb427182e1090e2d4414385671ece1a1c19386630dcd3eb61708b5116ae0a1c1968f669f5334bc5a38b11030a3e6c0da84dd1e4e1fbc3f88833090e1aac7d48b571f570d147c84f83864e3e0a7d4c2e10cce1a1c2b5843916913e9e036815e9f4b274405a8b769f4726fc05a8b4a9f431fa441f873d03013e7e1938f909f3b04ec056817c9f370c646aa47219d1e1c827ccce150e693786416882f1ee534be6978de115753e0634385ef1f0220c2392c7a50e491f3642587cc9bc3133c6f08f978d560c6432986cc9bc32d1c5888de11f2b0b845a94de1968e0d0c6f081a9137e3e4e1788b11050a36826f0c4cf09be378423c84f682c30a1c14289ca82b3058422f81589f23138c7c14f8f895a127c0bf4f8d82ba3e2e781879c9f1315ac24580711f0f0e441d54f858f460d62697c3191a5d3e0e30186e89f03187c7bfc81f10393df623c84810d253dee26a85cf0d913de633985730d1d3dc6241868f0b120e72697cd2f1ee22aea7bbc5670d0d3dd679382871edd3d9e26b8f669ee71e741ac4f71868e138c3558f7109021b9a7b6c4e30ce21b9a1fcc4d30cbe0fe2697cb571a5e2d1c55d8343169e2c445a982df09b63db47b8c17309ca378478681a49edb11e40a38f071ed304ec7884df79d763c3a10bcd8f042e37da788c6531e2134be5ab8b1109b6199c5a382e11ed23db456284871e4e1fbc3f887a110661a14343863903660d6458882091a9a34bc71082c305563d1422c4f6f8fde1fc43d083589edb05cc58882e10cce136c33d8b4f090e3c9c3f787eb0fe220bc41987330d0e159c2b58b5116920bc47b68d3f087206da7b6c4e5050a08544df875d01f2051c0d24f6b90961e64414872f06ae1a1c10a815e9ed30d0c55d4f679d763c9a7b2c6a10cce3d627b1cdf303153d860a58e8989ba3a227afc10b03013d763428f4b9e9620f2743c32902960d4c7438eaa9eb71a8c7acc32f1be3136c6f84e0982b6131c05a87331c1205f2758c4db1d613d5e32686610a3d3d560a2814300413d4e2b283aa9ea3134c3684f4f816a)) (q (ReplayFast.packedGroup 6 0x102a800c6630aba1a527ffc65f08b13ff62a0838c81b333ac06c82969ff712ac2034139829e04e27fcc32703493fde22c8e2b05b53fd635286e89fe71be43ed4ff18a6e0e327f7c4c91d853fb617983249fd7048403d880a9f073e0c340440388061e5a7f4c5bd0c353b363e28ecd1e4e0de431c84589fcf1de41464fd78b62093a783c15f1e063c1a7e2ce8b06f53e0e23583a49e4f15943444f078fd60dea766cc890f8a15941d2846b0d0d3a0635286e49ce73e0c3724e6787921012707c4950d22114422a8585107d381e228883f08a932a634a83790aba0e92425c3df09521b0a41fc047071920de41b80ba8f0b1bbc3c248398bde101241bc6f30e2520be01c803d08a5016e02d8482905b0e1c22848278276115a40fc4d91fad205e26b8f06902b1374740481389ae3b32320c52f0c81202e2728e0e900f135c70347fb82da39ca3fcc16d1f89072e29881ca8feb135c793408b89ca022a3f8c1bb1ccd16be0fd8ca8853706fc14d44f1840616ba018c1b90061063626e818c83bf06ec0ef437b89ae13c214fc1bf053d0a760df829c847b06f411e4239837a08e211dc1bd047508fe0de823e86df0dbc1bd437f86de0dfa0e6c1b90399101e26c84068db3136c36c418989ba06220c7c4dd031d1b6e26d86da8daf136c36b46df89b61b7a206c4d90819102e26c840a880b1364202440989b210220e4c1b9039112be3f884ae8e4f1fc439347438fe21d0a3ddc7f10f751bce41386f28e53209c3944709904e1c223d4c8390f511d5641c87548fcb20e440547c7903e1f1a391c81f0e4511c64178470826720bc09947c5905e20b23dfc83f0f7d1f0641f87c48f2f212c3e0478790961e1a37ec7970df91f8e3cb88168fc31e5c40347b18f2e1ec21e5c7e507951c763f2871c8e171f943854791902a1e423eec8370fb91bbe41b86ee8fbf20dc409478d906e1e3238cc8370e3114063fc85008fbb1fd428047db8ff61402257c7e3095d1f063ef84ae8f7f1f8425744718fb611c2393c7dd08e10f2e3df83ca8dfb1f041e541338e4e04ca003c6fd000d1bce37980069fcb199c7acc6a302da3d627f1c54b03cb06ec0f244eb89ae13aa0c5c4dd03153bb624984d11dd91b7626d86dc9d37138c74d4fdf8d4a3e42746c4e31d1939a60de8e689bf7138c6fd41dd838207720f6c1c303d913de26f84f687ab0ddc1ea438d86e60e321cec3750739093e0e2824e8827138420946ed89c61bb2372c4e30dc91ba627186e8854f071c15341a389ca068a0cec4e50339067e272819e834313940d046e789c61b9a375c4e30dd53f763528f6c9deb19d477a4e6b838a39aa6f5c4e51bd53c5634986911ef219bc78a41a589ca06927ebc1890956101a7e9c48909d3135c0af8f0509d13f3e2c4868e9f2b00dc0404f93825a022274dc6771d353e0e32d86491d811cde2b587369eeb170479c4e3d89923d923d5c5bf1c7a1eaa40dc4c91dc11ede30f881b0f6d3da642287c98fe21f227b2c16502fd3d0e29c85929e1f19c43f74ea38d3a13243604e9989ae3a626fbc6930d2e191c74b47ef89c61ac4751473389ae13a43f787eb0fe220bc41987331df11ee626b8f0e8e6f01cc24782e51bee11bc235815f0e6a1cdc40f87f10f7220cc1d486891e230de431c84509dfb03c407a80209df3123c17280730ad63f8a762c6a11e793aae76f81589ce7052c7b24df7891e0b942b58d2f0d0e11b44188833103e1fc43dc8737075205646f0c3790276114a697c48f05ca01cc2b58b7982be39cc343483d85e2353a3d2c83f107a1b0237ac82b0d0104c6098849502621bd435287478ce219442698f110d260afc36641318e8e04c45a387a516f212445bf47a5968e1e945bccb11050e3e541788da0903b13740a5818a8f4b2c446978b4702621bd43a387a51f2a138c5bf8e8d1d563e4c4e547a59f2a1a945b18b610ace0a1c247835909c61e743cf882f103e20b440e86870c3e198c2f386e48e8f1bd40988b471a5e2c443a384950d4a1d1c7b6832709ae0b7c3d28df705be1a947b68327050e0d24563814b1ed23be23d2c4d716c20a1c6fb474789ae1a942718f950f4a37845c28747090e3c9c23b87ef0fd61fc441787a10f6e0d4c19386ed092618345b58b7900e615ac7c34de19f2a135c6f047478986135c3a38b848f4b2d8c17084d716c63dd45b046f582622d1c6978b110dea12545888b4705be2d1c5888d2f02621bd477e8ec516ae1a8c1958f430f4a0a1c1a88eb10f3a11bc22e882f0e663da40ae47a59f823aac0b089cb06a201b43d2879c9ed704ec0ac4eab835210dc5638eab16d53d0e5bf828706a23ac43ce846f08ba20bc3998f6a9dfb3b1437a8b6116be0a1c16f83590f3a20bc3998f6902b201b403989c1086e2d62762cec505be135c77e8b891bc30a1c6f04ec589ae2d8414382df1bc33dbc78746f59f2a1bd46f08ec509223f92762cb5f092e3e0a6f0c4931fa51bd67ca8ec50dea3f942678de117162e241438567091e0d643ce882f105a1ccc343868908de18e40ae8f29827611526f0c4cf1f2a1a8c1958f41170a0a1c1a88eb10f3a11bc22e882f0e66057409d8f428deb3e545b18b61050e123c6f086f49d8b3e547628f2916c53e9635486a70a3d3b1626b84871e4e1fbc3f887a110661bd477e8359050e2e2237acb6116ca159c33386868263) (q (ReplayFast.packedGroup 6 0x10c8d9c09b01a13cd605a87b90fd21f0474784c31e6946c604f80d0a35f10fc8d6c40f0c5546ae0878cdea353070c0e082309f8b011402484529ce71b3c73986cc9e43121c7e28f20a26744cc3f440258ac200928d3c4c11de546963a687d30e9613748d24f999f320eb28d2c0e3072211c42518406a34718346fd50818e9202d42639080a343123c0ae519f8922132c27b5195898a46528cec4a90809466e0d184b908fe104a8ccc7c51e45465634e85bd0922132c1e4905d109a1f04756919507bd465e42887d31071465678886bca17f0f242f783e5217e1b5a8c9c35f09ed46466f186cea31f12cc25a830aa31b090412e518b8c061bac37484770cee12cc22984550a823bda8c4c445088639de2498e769eeb00fc02184529dfb45fc77e4e738d4a3dd473951878a6608c277ecefd1c1b45fc0d181a102a2383279dc0f301ee0082686c07b00ee00823edcef70df71b9c79d86e8804b130424484d71fa6057401283a100d20e8c3ec84a3089a0f841ef85bb0fb61bec6864e9f8d623a7a8a8c1a722a146160b981a0a3071fac3dc4e5f8a4e33ac72f81e4a3030d746aa517f82de053c0cf517da18e0dba09cc16f027145ee19c81a0a2f3053c78951778d0a3d2c3635175848209828b9c14b102d45c616e8816a2df13542ed86cea2db15bc03a916b8e1620128b4c7e90f71459e2078442a2cb00dc068516387921022799cf3307c945862e886cea2bf0904182515d896e1ba2806c151201920e61e483911071456e07c81a0a2b30cdc1b35157829628628aac66714bd454619e80f903453bee8a884f708ee11e477d515385ba05728a8c4b509660d04838914f86821b9a504c4db09b22822888c5b722214536301862aa24b0c4c892514b82ca20728a4c7c50d0d45162de9144a28f02d42638180a28b1a843615143820a06828a0c5150bc112be2578844a0eb0e4483a513f8d5e1bb289ec7570e2544ee3338be2a27317441324135826a054a89bc5d104b93b6e0a58edb103941d603790748aa7154c2a88482a26b183c13f51338f820f920dec1bd0395443e8878ef2a2631574118512f8cce2792896c6851d163bca895c66717ad44a624787c51e061a1c237815ca24f025411c5125866e448e120830aa243090412d511f892e13da88ec3a31ab51da63b487729a1b050405886f899a705ac2648180991f334c64781111a19446e24388069ecb130c7b250fd898643f43fa51198cba1b2a88bc6ff0b7d17962cf85290b7e179411e511582d60602889c2eb21f144462f3862a9eb7199c0a581651eb5443e42487e6a21b1d0c3c5510b816a201a884cead0e91441e1448da6819f010406751058ca61a42033c1050825001e3fe8067000d440e2078444a2031f743d34e3f8b5638fa87fce050f7143f63f48e8f1ec943ee82a840aa1f30c448754fa785ca3e9a87bc377097943d61748232a1e7180c37550f1867643be3018dfaa1db1fcc3928116a1d70cdc1b150e98b0a1a42873c33f0c1a1baa872c54f1ded438e37386eb1f521a5c35786ad0a9e14d428f50e18c123bda86fc16d065e1a8c75250dd8cce1a1286dc1e70459436603682e51fa5435e3588308a1ab1a7433386bd0d02184c36b50d385ca159c344508b81c6422c20450d1849a0c2a867c0e3022543360718188a0f705b483d50cb8b7a2902864c2071b41431e3d8875aa18b162c34850c38a7a0e32860c165031542fe3e48852a17b1a843cb50bb88e2213a85cc73b1c361f34847d08f031142de7738ef2a16b026c06750b38d621bb2858cf3307c142be7d286c89f07134477784530c720de47c150ad89520f92855c8451dce37627bac5cb1ee942a61e48796a14f1bbc40450a58722399a851c1a5214303f40808020a13f1aac18c86d09c6b1f7471a509d8b3a1e5a7a3c0710ad63d1a84dc6710d2d37de3388df680c7079c03150998b6e0ff284bc6a5212b19c437246fd8dfa001a849c5850a3d42463e987eca11f11b4203508d8bde102c204846d211712ac0c45089872e110a843c5e70dd942162d285e0a107016411750819d1e05f283fc47d08251e1605a904885cf1e14173507d8bce1b5a83dc32f103941e6021838ca0ef101479b86d6a0eb052c071815b20e73c0c81850718902067a837c39101c640c4836cc89075541ae64483a6a0d30f9425486bca05f123431c845906f20eb481783a6a0cf02b41fe506587ca418e3e387409dab1a9476a50618b1a16141c6505f80aa020a82ec69d2097199c825505b8cb20bb434950598692415e35886e6a0ab1f4c3a650539f4a12f2828c69d0dad413e2378684a09b1a74825c5ef0dad41262638e8f0f8205f4823c4ab07c1411601f80cea08712a436b5041895a1b6281fc24b061540f62cd85210ade16fc3f28800a0771f4c20450398d3a40de33386d6a06b05cc0d2503388e240c63a587d1103d40be236867f02bd40b624a8f630ca204ec228815b06f240ae23683a6a053199c36c4f298c723ca2208c5ad08220f52813cf79204b3e9436650238cce3c92810c391080d407e4178082a03b15947a3501b8c2e0eaa80cc3490349405e1e784bca02b052c0b28188a027130c77981650fce386c0c450119d723bca807c7e91de51c06202861b0e0220827a9c3911ea540360a78020a017199c804c69d0db1401e2de861ca00b0d247ee50038bce) (ReplayFast.packedGroup 6 0xb741b153098d4a1b3a983c66725c94c16120827ca607028c141530188ee43ca97fc33b1bf5420e8418234a37346e493a52fd976e01bc4f152fb971e01bc4e952f99c063b0a760cec121e54bde2e1851ea5eb4a540e79083a106020a8f5d1eb0c554bce19f90f2a5e30ba41b052ef8cce2f72844d08907894bb630686ed096e0e5e2098397088d44fe29d9205227e1772558c4e30d622ac41854ff780de40ba0eac45509263fda03ec07d03aa08b2975c1d705b54ba67d68f051bb14b9e7a58682a5cb052c7ac52bf86522e72929d253257e2b9a971c69b0dd905860b08b10a5c30f24071818925bf415420352dd850e2c42757c32d1d5e4b5e70d8eb725ad4b6e1968e89095a3ac2856c6c3093f127c8564eaf85c63aba96cc5bd0d7d4b5e19692d5a05212b440e52d3891e0b8c3434b79891e2de2968c667175944d628981c50a3244d2967c37509054b3606180c90041018e1cc8062a57f0ca495f52cb80aa00dc0424f81910a220401046f78cce3e02280c6f70a011a0e341845d0d1142f60b690bc8c670b6c1688633054d4b2645688b100414b1e19489d2a58b0d0c8c24ed588ee3b52380c5bd0aca0f241c88700a58716f456352c18656297a95fc32b15bd48360fe920ca28b13148a24fa7891e3e9a869c48f21a53c9e2428f26a52b0ba494a41eb838607aa95ec31d23ad4aee103921ca0b7125482d4133889a04ca1e5c37107953a9e0b28ea6a5730c7c47c51e18a9e478209ac057026947c604f91f0839712647d441b98372072a946c49125193bee0d58efaa56f1a8c1959028a56b1aac18c8f2ca5670a8c77a52b185320bfc11b82610562097a957c69d065a3a92956c4eb0fda18867bf86209d8319dc33a8ef71d821ba2208c3910809029625e80a508214aae1e4902091f3194c36548f191f223a42de88f0a55312442658450a54f0c741b546b78d6e12f294bc4bb0d9d254e4a9896c8b5f329494b85af1ade081c65952a5865e1b64951c46f03154a86190836aa53f01b47e950338722038c333903286030c0425e529d8d5612f294dc37306ee13542e783fca533174419186caa52f329465d8d7703ea363a94ac1cf04694a4e17191a0a523073c16946e5a40a17742d386e4a51f0c5c120825d05720c12946c4cb08a54a2e05a8ac0a1c70c5c12081db04b5424e2bd90928d8f126433890e28d7f1afc24f86c6a513127c2568f0aa50f3ae436d5285865e2d12941c3371cd54a0603b90da8bf717fc2fd851ea4ff019408c527d84ea08ca93dc1c7038a0c32905c053241513c60dd84f0a4f312fc86f51db8082476a92ac5390082077211dc5a3047531a692a8c68a4ef1c243b5527582da2072939c539045200ec0ee52618446498292ac34d24a949c63858758a4df1c64075526d8aae07b28fcc3c90d3a47e2935c3c1010949a6016808f227a07320f5c51103d60082933c55503d9494602c805504fd31e663b831d062e31e492884e309ca49965679263975a0cbc5c64c79862e0c7463c4e698ea6389c73446f18a561bc2930c55524bf01640f6525d8b3e08f25bcc14b16f1496e2cd85bea4b30f5c21e5257873e10f28f3c1c703ce479c28d8020a4ab137c27281b2a4a313949289253865a0cac566525189c613945ce832915bd44f689e80b8a49f1c5405c4c7998f2138c272834a8e570a3c3ba87610e5549363bf829e9f8f13243508fc6a497013c9185249812a08f2923c3f722cd4916087828ca487168c11e52418c2e15242b7523f8212034291ec053246148ee02981dea4730cbc556523780a6079291ac753246738dc0ef44e18a9e138427185a50c46183a918c54d03c948be2d19220a45b1844902522b8b92147a914c0531fc5489e0b284c302f9489634b86930ae63b1a911c7e10ec9488604a920fa41e0a3290fce61047948760138ceaa43714b490b92199c3e16fa908c0912421485e0168ceaa42b38ac1c6803d0469484e1db8e2aa423168c148920f8ed208f2906c053241920461488811017548362a5920b85221e040f247b189f213fc2df470d8f621c32904c0910479456e19e81a722b5481e01b811b236548162d285dca407048c2235201892a134c3288450a0a7135482951ff8a6614ec34751fd890a469a8fdc48506f547e62f791f70dae11742358ef3212210128fbc85110a61f4c773840508b63bca8fac4c31d7a3bca8f9c5850d29358e01e853707760e326afc5ab0a7e09542f04d479ac6351c30c8d5ea3e3094c02080d6a3df22642b2888ea3db0e7c2c74caf88fa11dc65751c98a7a15043654caf878a04b42214ca5994a08240fe821519453296652820f03ee32ba652d1c9194947ae300843e807300e404351e985b6479e09b82a6a3cb1a9437486071e623ce43528f3108ee385a8eec67703da181c8ee51e383ee07f46ba51e18c4639ba8efc9c1147a02d45ad495392e615944a951dd802a005c79c51db8a7e07728ecc31f0d4a3cb28ebc2e906c547564668925238e24b27d1cfa314750bd617a8d9ca3a71c943f951d1816a04628e7c4c3238d47362b28dc29c2f134c32d8e1708a1472e3988e8f02f5403e747900e9a7b0bd469e51c9840635aa8e3c4870ace47167e88ef2a387003c0088f38830744f4675417b82f612840c151c1890e3bca8dfc409237b127477951bb827639da8dcc327231546de25f8ef2a36b)))) (q (q (ReplayFast.packedGroup 6 0x3d4632f8f509ef7134c9984eb59ef60b0475a53e58eee4ad49f1c2e31d0e2e3a41ec67b10794f8670a87eca7bf12cc37353dd8276206a9edc3451bf54f66140805d80ba07b29ebc53d0a7611429eac13b1ec94f4e3eb875103114f462de8ba0a79b055c1d54777a33e1dda9cac2431ea93b7640d8edd1f591dde3bb874f17493d260e78241062e0972775ce77058e3bb26b2cf490d851dde6b293d302ca052c3dc87e71c36062406d87eb19121fa474784c3091e1d3c3bb8eeb272a2e9c097841b085a01945d18f53173d4e5621987778e9e1ddc5d04d658e9e2eaa3bbd39505e64f4c7d78327279a1d3c3bb8d4f05ca2c54485890f1aca0c5c0e793a904824a041508791a59a096a3bbc165090e469c3f38e1b1f5e1fac78187e91d1e13043a784dd27a20b943088487234e1f9c260810918ce35243bb84270d3a42a45d14777852a0ccc3c88776a72b4f4c3a78ba1090e469c3a78c67171a1fa4747816509ba1a849ca8cd2a7a305949e853d38e9e293a9e8c14b02be0624774c06501b63ba29e7c5650ad62cc29e6c4870e9e293c9e791a70fd63c0c3f38e1b05ba4f329e7c487234e1fa4747816509823baa9e6c1650296057c0c4806501b604ba9e5d0ff19a537d60a58df503114f2603d812e9e17130478552e989824ba260cc14b17ce3f9460c45018a020a7a69fc3551f6e06023a7c29b0e9e1b541a68185065a35641a593ad16a92e1e2a487fc8e9f4d2414d874f17c62e6c5c38b55062e35025c3c34f068a4f323a7c74f05362f8c9e58b8705362d549d593bf1a7e0ab4157849108a92e1e9e5829b0cf643bc9e48b86a79b2d5418b8d50a79343bc5ed828b13c62d5418b93ab0482073c6a682ad086e096c06480cb1ff92e1e1a682f127922e1a9e5c29b17354f2618b8d4ca78f1f744114b87a5ba2e1a3a7c74f278b0a6c5ea474f85362f8c243829b05c64f143a78a5ca78b0a6c1718487278a1fd43f587c51736052c7d788170d620c9c09d86e708ee198c342863908aa4efc5aa53c5853629729b8c29905f51d3e19491f48537467c14d937110a63b9c9d08a5726e2214c3a7832d22954efe1a2937e8ac315847f9429ba77e0b8c14d53c39dde2ef29dfd19f14ae4efc52f8487234e1fac78182e31f5a04ec24391a70fd61f143f7834508ee198c342863908aa28ec9bfc31726fd4f06330838708b14efe1718e8714994ef609d9128a7770d1452f4d658bc635949d78b4aa72b1f9c3f48ead27294ee616e8eb0a76f10745e453b586524ece1458354a76303547d18ce6a75f16f45a853ad862e35529d5c34527530c5c8af53a79eea0342856c3df26c21af2768c385105e3dd47e2804a9c7b3b440c542bd8b7a132405a81810e821d143e3884721590a6e1a6867b091e3a1c71e813f1aaa353c15482c1057a352c6b48d35053618f43be875319d607bc17850638792418c1f04e3d9f5a3b7471e53a5890e0cb4333814b25ae4a249d1c7e7273237c29d0c487234d4e7e1718edaa73b0b8c342539b870e4aa2835d06b0fd54e662508ef2a72f1f8c3ad512d890e44b2827c45f209d3dce9c2828b1ee51b4e14f86d304794e56262879707b61b0a8a4c46f22914e4e1948b9a90971314425539189520f7a9c7cf4903014e36302862aa717352465082071a6942e607183c9217206029c4c24104bd4e1e26380b5051606047db8358a70b159424587c50d1211ac7915383850e0d62832c0b520ca451a76fcedf25254e062de8a98a6ff09048c7537d84d2097a9bdc5670aca2caa2d9c5b309794de667a8cbd0216347a558c0e307922ac29bbc2532621197632e864b0a3d4dd63b08712a6e716bc58853698aba18e43404fc384ba096c2db8fc2a5bf38ac9b4838c95634b7c0c745b38d622ac418583d58b660f529b8c32d20154dbe07183c9098a13740b683290d4206349b1874908ca1efa9b6ce2b04c9273e2de89cea1df0d148774e658922399272ec3751cb94dae1d08470a6d314f412e50698f823ab4834536789223dd47fe52db8cce4b6a9b2c42318413c4638887068d131f1464486891e220e92820c2e3091e199c1969040a6c713741e480e325c2062423087bf0e914d861bc935f8c724aa29aec69d0d422fba9adc5330b1d4d661968bd6a6af4d245ca455b89e2013c2ad535586522e529a9c63921a539ce3528e72a6a3196c2eb86d0a5ab386c75b92d4a69f3f946134fb38d063ecc30d534d87921f343cb84611ccd4d2e0a5807302bd4d261718e868ab315640f653478a1214442c853218a064c8233cc5110a3619e49675135838644d235bc51b0a2e0ddc35b53458a1214442c753438aa6163a9a0ceb70db93f5633386a3065e3f5299fc5050a1a1642820c6851052386c75b904110392de60368b78a67b0f042cb533b839e0b6a8f4d1e905a53ff62488e651ffa4a3299cc3b7105e0e321ccc3991ca145062839140a66f16ac12743e78382071412d43e387c612741f35335972a0cbc5eb5333839e096a998c65f03a94cbe11a822d0aaa379a310c62110854cb614c82fea657073c1324ff1876a3fc2994c48b20394c9e12d93258b561772991c5330b1e4c8628685dca63f079c118531d81c6101a98dc9e5065e274a98cc2590bc54c5e0a590cca62b14ec29e8458a62711dc37650bd89ba42f2988c09f01a54c3e2db8260a61b052c7f28c50a617) (ReplayFast.packedGroup 6 0x3e4619f8f90a597046c9654f719ef23dc27c1c48b1f0540b6269902c9d9b122c7664f4789163d1a957c4c1255d479e09b91e6a63b19c4979507fa0fe1baa1e7c3cf0b694be626092f9234d41f63288eec871f0e3c235907d08254a9626092d6a0ab05b475b8e1b0d464a927eec32d0bde1b727dcc3451fb912860718fb906f6128424e845b031a415498e53d388be4f4aa07c4a11bb14f4e07193d30811422e0718fb91bb20c9c3f386ed1c361f342f3908a9f7337647fd87e68c17182c209481f81c6121427583910fce3ee43e6881ea1670d1485947a58f4a1e6aa06c58b0d2d1b7670d8eb70db61b7425692a2967301bc59c540b8d661ad48498e110ce61a52a04c37706e60ff2a03c69d0d854fce1e893f1849602aa9ded09304694bae17492eaa777125477753a389124ba27fdc7cd1c36038c0c7818d08da3fea9adc2eb06c54d5e3068b92a5134a240a584870cce4b549d1457f8a7e073c2f045758afe15d428f46bd8d361af293fc0ad24fd4d069a087e6a6ab1d5c90b534f87fa0f34222533b89823a0a998c5db0da14ca60a59292a5af380c36152ad85162d428e1c285162146fe1c484529e0f01bc783508d81c642328dec4870aca0dec3f593bd1d994526071908aa1770b948e3508f80ca4a5280ec06f2039422e845846d081541ae31d87fca07f0d1437d4fdba3923e927dcc74d1c361f4c3f391bd080d3e7e1e480e3211d3e6e3a68e1b0fa61f9c8df4c279646159c5ed4c21a0d613aa5f4c565255920f62ae861a8eef393481f802089fb17bc53b43a1874210c45f443a19f36052c1d08777256a13f47cd883d0742498c7d74c198bb6032c191932a97d3467c5f44c1186464cea5f4c83d1f36052c1d0877717d21ddc95a87770cbe05940a587b90fce386c0c480db0fd63c0c3f48e8f1822134c24783a118323d947cf813b08b20de46138c2100ca057c16e93311dd30c8c5a34c27985a3f245f54c218f721fa43e084c3074204bc05684271c022e347e48c209823052c1d0877718222fa66138fe5256a2fa2608c777256a052c3dc87e91d1e0e843bb8ee918213e6e41e83a11f362e927cfcf0319121f14269813b0dc6055c81793289f371ee43f48e8f0eee3d947d783270cbe134c3528f6182763c9e22a84770dcd3ba626181651e7e0fe227ed34f17d10a7627e829c9d6b20e42f783c907221f4483b84a508e13a6e22a8459092638aa608cc111fca2f925b2c38908b120f61d08a4e8c8334d40f88d3889bb4fcc1a943a185c61ddc1d0864109ba20f49ab8b6502ca122c76d8d5382764fd25b2c43b1d3619ec1cf8565065a0ca4193843b257e0c645b28d5304422d5c7a4824126b6153c13e4b659a9a0c641918b649d370cb45ee43a185c6190426e93570eee3a6c7d783a117ad3a6e95a92be9ab705947b04641a6ae0e7c3bb867b0d4a190430885651ab6133c6b08de79d364d6c6f386c89ab70b8c9ab86410aca13740b2848b22924d5c26e87770c82356c2b2883d073e4d54193867b06323ba485986771d693ba618c867b0c123ad63088b4f1aa64d6c7a44d5b8aca059424584c30fea3c843f387e90fd611bc2358e1b1d1e32240c48ee90755190617187770c8210ec74393f1172d190632082e30eee3a1c7cd8b948c831ddc35284dd02ca4d5c245839f0fea1f9c3f58e1b1e0619040a582e31d0e3eb43ae8189172e04ec03280db0632134c32f86d108b204bc98a804307de0e32320c4dd0eee0b8c3fa87f30f463e7c1a944dd85c64d5c3208a5f0743052c24584dd0cce0cb496b8ebf10521cbc25384ad07421a1a69dd1290f3934461208d3a8dc7122c2698ecc8c831ddc371935705c619048cf8a568c83344436a848b0d72190452c856523f628ec9dd8fb902c637f2320c32714b21594790866323f642cc3f585e70c1a1f1452a8f2728061902688d36b149a122c93a8e1b0fce0dea371c2e308764d5c24584dd0dc6344454f93592256052c96b8ebf10521cbc25384ad25a60e863ae9029074242ea688c6e3274a297a3c0c78103bd20d63f187648dc71ddc7cd87771a9e1a9475a883d1a9210ec3089357073e04247ed88350aba501c9aa8d590dc618ac2e085cb23860e346ad83a31942087c0918d39241a3442a03d40726d63af241acfdb0cc6122c3438833106a3b9c3d1940726aa0d4aa03c48b06f5501609d8ee0a8070e448fd94018fce1f347334fb98fce1fac70d87c51f72062a8a4d14906a54ffe85b87a0a2933a248a4879ca6d70ca45264ebf85c6052c24584dd0cce4b5c1968df110521cbc40e84a50d0e1d749b5874a907b0b8c41e466586523afc93a4641891647ec3f587c519121a1c2358665074a0eac0148640a7fb328469a81f51a714fee09d8806a7f3090413d53f79e7e11529f9c79b1d1e3e3a95fc32d257d204e4098352a6af0b8c0a59357086e4fcc52881651d114fd632f8e64a7e30d149f853f38eee10dc193832d17724fc674684771e614f9e31c8e64a7cb076412d5357a7ca4f9c3bb848f05c64d5c9ac8a5702ca3b6c9f7c13b07f1492e0fd924aa6af0b8c9f293e726ae1ddc18c8d4d169e4eac15683f8a6af4f9c9ab4d41869e35029f6c567050e187a9f5d0871ccd4fa60e381c506094f9e9f293e71f361dda9f3c2e31d0e1ddc9f38ddb0fea299432f8eeca7cf0b8c24387eb1e063eb409d83f90eed)) (q (ReplayFast.packedGroup 6 0x2f6c5df8b5107de12721c7ce6502764aa41bc84cb14b2277c1c7817b016a2efc776841717662f24246806f07220e9c3da87bd0e0652bca4f438f82e64aa41bc84cb09ca277c39d873f0e823adc64487c71cf22f2420b8bbf14b202d426383e109520f1c25e841d0d622ecc5ee848d00de0e3c1d34e798e821f1c39f8c8914b252dc5df8eed176612340378e78a96f131c05a8e00a96b19c482c54b1828e527a86ccbd113be296426184891de61fac7818c890fd23a3c31c90d9172e4a7ca588bbf1dda2ecc03794b317b24eec816813b10362f6aa59d02f027605640ad867f02a952c652c84c309123bcc3f48e8f294f05ac8a3529f8912296426984d117b6403c5df50d993be2f4452c84c3294e2e9c19c9035028e4a7c5ec90d928b62c7aa57c14708f22964228845506f204ec0ad878500de2efc7768bb2a95b3d5422a54ab89a612f294fcbd1028e277c52c84c30c724a7c7be54a9874a2ecaa53cbd113be296426184891de61fac7818c890fd23a3c1a681b7294e4b145cb54a78c7229640b58ee1228e04ec5df8eed277613445d98ff717b14abe0b292aea94b1cec7478eb70fd21b64a51c45d1de552668058eb7293152866f1849ca93f0d0c81a549da92a2e5aa4dc165065a060439d8e1b1d6e4304237900890931cec33188489dcb3b948fa51d3a3a63762a4cd39914b142e60b280b52171525e0ed918c9e8f4e843f58c890f8a1fa47568e8f14b2130c0c080ad016a2efc5a88eef1cee0c7431c8bb30d7e3d1c2db932b163d525607c92c4a92716dc2da549182da0ca4785548d82da3c2a94fc2dd253e5232a47c5370d1d3f8652c84c31de605cc5cb8fe114b14c2e193930aa91b2e9c1778b1ea9170fc48da54898ce24f7c1dc54178a4a505aa43c1730d620d1c18547f19c6e389c0f184ff0fe152160f292230ad937d60b280e31be934a66948d270746325a645c0291915520e2e89446a90314cc2ee547f8692041437684b70976104c23f81a4a8fb096c5a34b6996d23bcaa3dc31f0cbe134c9fa92a90d961b340a2853d07de1aa41c684350bc1431617690c49d7b3af43dc547988863bb4222547782763992749c7cb0f8e1d144218e93030151d604e80d0a8e70ca45cc521f8b3e485c048921ea8e3071c0e2830ea8df05845a34c9b99ca042c64d546d86522e5aa35ce25017d51a60e181c504fd519e2378e8896f3159c1728b788aa315442a983af092a165aa32c49509a61a4aa31c00d054d44662e59118a8c3088493352178a5a485a8bdc1ab22f53cce26480b5280e21143a187c91e65401e2f7869d200e2064a2fc7cd1d6e399c23586d6a8bb1224792545b86220cdc8eb544389320bac267831f2572194ca2186929c07380c8db43078d420c1aa28c17328a151662e8849ca047121c81153ffa7fe0d5285bc45d216d4f1e9e3863ea8af18e475154559fde04ec14c863905ad514e80b851ea8a30d0c6fe544f839e08dc12f544d890e404495b46938d9a1a4434985511f49512e33382e31d6151261718f40a88f1aac18d86ce984312141c88c20a88b132c4178ffca887195c29986909e1b031c06680209aa346dc7fd87e69a9b067c78681a49a8335446a08d4ca8830a3c3ba8761247950fe33886eaa62b4c5422c845507f6124c83c52498b3e49223d6c37d0f5a18faa1ec47928771a640f6805f0905387e19b93a8839b387c0e654398026002c042543784aa49caa1ac01300160202a19c61524b518c6318863505b150c61e18088877b1a341de8596a85f18b414f5271805249c403a542d81d61c743b647658eca1dbc0f28005047950ae25d81a4a8530cb440a51438a6e1652797c48d1e5d3bfe19e91428f9f16f4264869d10723bfc3e74f9f8f9a386c0b28f9ea0c7131c73292a902760de4831817a9a7b356469e8d4a83eb07d41038d90a84f331c1d18dc087a70f4c2095425a64239ba410c3371041508e21b891c96833f245a05271a4e206e261fc4c7099230fa8e2c487238950862619227283f3a3c3f48dd8a83b1314899541b890e404a899c3c90b7a44cc6ec5153834e0ce47898361028e454a8e9d1d302293a467488e64a833381440d4e8b890e15942758e8b0d010da619e8368a01f131405a900f19a5503e0268023021601d23afc52509e20dbc3d4875ea7cf3d5473245b3868e05cc35884e30b65117e22f846d07554c0e981824e82ab1234236815507553f2e32f831f1f953b462498ed0a73b123c9ce53d389923a3c756881b030e3b0a9ccc73b1076452640d8fef030f04ec9f340519d6e1e5c3ec86d9030e014407450438412485a6bec08f017535ce6b98d7d03fa35b2769c6a51da523e62fd862a90430c4c1b0449d864623e2202c81910421f347738dd906f6127422d84049ff7136425f90a88dbf134c35286c88803118420087be8813102c204846b208510363dc87f30f461fa474787e71d6e1e1c26184890d460cac0b586db05fa47d41aa818105be48420c7d1490fce503c9e9418d831e0634236846f095612b42068f370dbd3e6e7fd8f9b0fce4e62a0bc3a306dd3dbe1458f6f1bb150562618ef2a82704ec0ab902ea823160c2bc8ef6a733063c0c6845f273145263e68e1b22913e6e3a68f9b0fa6116c20553d39bb20dec24e93d2905b13046ec44a19ff61f9c25040798caa1254416406380f2018a929d2bf24a5) (q (ReplayFast.packedGroup 6 0x37407f8bd90932277c52c8735177e02d440e872f0996196422a8451071e05148da8ff119fa0afc3484d11893204ec265865908a903fe4ef8a590e6a2efc05a84c701ba1cbc688806f176603fc09d83f9251a10745ed837917923a4ca5b40ff93be03fc5d382e314b21cd45df80b50e5e05ec39f87c51e06413c8d04d1181fe2e9c17189df14b21cd45df80b501ba34448e581589a230b8c09d8491099639949468661267233041608cc68e6b03fc5d380dd0e5e277c2148bb3091a01bc20b8bc9072234445ec82e30e6a3cbc0ac813b251a0de41d38e151062413a39acbb30722277c037848d01ba1cd470a83a707563e241bc855d163e4a3495482c7028a0b3c8414d1181ba207449089250cb239741c78cc5828a45ea40ec0ff01ba040e0d7919e81ff037452c89df01fe2e5c0b581031f3e105c5e48429176601bc8cf81ab09ea2b640a590cd234a41bc6fa86630aba19f416e869717b1040e52c80ff172e05ac06e872f13be2efc05a81030922382439d87410e8a386c39188470226344406d8ad9198a207483d8bc9064e2f747a3c60d1da3457483f4e0994b202d40b58f4f19a604ec9fa8bda820729644ef80ff172e2efc05a84c701ba040c09d93f517b61a846698745108e3a42081c0dd13be01bc5d9849714b21cbc07f8b9702d62efc7a78745108e34440818ad89a2329647e08fef17b503fe68880dd01fe2b640a58f9f1e8e3b443a58c891e06056c09d928d1cee0de45d983a7072238227a3c9df00de3d1a7cfc48d1e8f10a45d94ed181ba29644ef816502964334704c4171791344652c89df01fe2b640b2814b01ba2efc05a8d11176612340378e090996124409d944526ce3232688c9df14b22efc26380ff15b2037485c93b6998b02d47cf871f219d040e4ef8bbf14b203740b28f4f0e763e7c9db40ff81ba06ac789847902a20ce40b981a122f2248449284cb0622040c07f90a10613051476840ff93be29645df80b5099624844928bb3088201bc07f8f55288a4d9c64041039d662f64265842917661cdc9788b1e81bb344406e8a5917a212243dc87e906122efc26887eb1e063a3c4ef8921124a43645cb8339020604ec7c78cc5295e40d4a3c80ff2961331639786590cbe2f6479e8bda820734445e88a590f721fa4747872f09860c245df90d9172e0c442688ead13be39dc72e8bd90206197c5ed8f3d0d7e12b42db81811e8e02b4227934e8207277c1848bbf0e5e29645e884890f721fa473b8bb300de0374688833909a21fac78194af08b2331481a83890106040ca3c50d994b2130c39789df02d605fc0c0813b015a39dc5a88bb3063a01bc72e8bd91d8a2f6c2ed865f265602246624e5d8cb24eea688c72f14b22f4426187b90fd23ab40708d11172e2d441918ec317b5344618b8b5081c306dc6aa40dd86122efc52c8bd10f721fac78187e71c3612244ef8923123e2b640d8814b02ca20748668189064e2f2407080dd082a2ecc0378f2f02b60b7409e813f0de61dac5a88ddf174e3b64a368239062e34426efc31d06c10c2652c8bd10f721fa474789df061205948a3430994b22f443dc87e91d1e277c18494a7172d0c2652c8bd10f721fa44ef80b51d1e05ec56c8173230643642728ddf1242249409d83f90cc22d4418b929f068e1ac4a438309048e09248068f391ca20a8472e529f97b62f4452c87b90fd23ab43978ea317b9460e86c8ad913be296405a8bd10f721fa4747929f172e05cc97680db293e3b44259918316a1527e7af8a58a53f29643dc87e91d1e05ac94f8f4f02763b42976cbd115b2277c52c87b90fe61c9405a811300ca01b458f872f09124364249838507ae42242c68bd90aba1fac3e281730686110c08281a509024bb49778680a3074b1489281b6a1b30f5c2234ddf87ae2f446ef84469f4300dc0418e79802603426efca590f721fa424989df016a1f047478e790956377c1bc84571ebf04ec0bd4e79a28e2962397ca5913be436456c814b02ca1cbc73c8bd109861ee43f387e91c363a3c7af81889cf3277c397806f1766436456c86391cf210a45df4e7994b205949548e6506f204ec7a78e79276d1cbe52c90d915b205940a5863913be1cbc5df8fa1255239941bc813b0f0a3d3c3988e7902b62f24246949e9f43277c52c872f177e02d426390d915b205945e88fa10f711cbe4ef90d915b2052c31c8a591dda2ecc246872f02b604ec73294b917a232248c1472f93be436456c8a5902ca052c3978f031c361fac86687b91792105c5e854998ce2398a86cd0d929320414a5dc63928f152e631c8eed09a24eec5d98bd900de52caa58c1031ea93f060d58fc0a93318e49548e65008e4364490892522f7050c85050d98c7229644ef90d9255239941bc813b071e2f642479499172e05cc8bd8ba705c652c40bd80b5177e3bb420b8bb3179201bc39cc3910e720562a58d499172e05cc8bd8ba71cca04ec39f8f0329624a4aa4cd2a91cca011c52c9499174e0b8c7a08bdd29722f6c36f83ef21862efc20e80b520c62f22a5cc2e314b205ac732813b25520de4264881b1d5639e40378bc9293f10745d954998922248449281ab1df63f047068bdd17b60c9ca4c438f93be0e3c5cb92a91cca011c09d8379293e1cfc73c8f031792105c20e8ff117661a4403782dd02b1527e52c816b2552399409d881b1e9e) (ReplayFast.packedGroup 6 0x2f4406e892115b23e260d4919e924301447c48bdd124224947cb832723c93e5e52c81651e7e2f4402880dd1f122f7421b8bb3091a3b6c9cf82dd17b2194c0e54f8994b23cfc5e880dd1f122b642188bbf1f17131ca144f8980a23cfc5e880dd03523a745ec82e31e8252727b4c3271a993cfe0288f3f256a2e5a79fca5909863a4e87f8ee09c13130c7704cfda6821ee25edd15115b11586379871b01d11506026814d02b503c6338905680a301445ed80dd01e215040d681a9174e2b642b08bdd0ce210dc2188b1f8996124432c92a9291e381a2b0ca5909923444a14454180a2132c1dc80f087d3052c0b2832d1be103d607c8efd1eea20bc09740f196a22f640288bdb233e296426480dd124224940d681a9174e2b641718e870296059474492db172e0c9c5ee83172756090415180f1030205fc056813b22420ae473240f182961cec39f8e1b1e06062499480db02760a049468e650a823b22058cf690d8501465ed8bd100a213445df80f501622f745a88bd1177e0fa456c80f1174e158452c8bdb063a12248d387e91d5a3a3c3f38bbf09921a8466986c307b631cc85e43e997b22f4452c83e9064e0d045d382e31d790fa652c8bdb17a212248d387e91d5a3a3c3f384b50966135c06e83e90ac34efc5cb43e9899205ac3508cd30d860f6c1f48796889f069c1b043e98dce319c2408125034903d652c8489234e1fac64487e91d5a3a3c3f384d1177e12cc26b84c9092a19640588bdd0ce233f45d380f115b22d4407a82dd1d7a0c9c37685e726fe18345cb8bc902d61a849a640f5892a19645a886710d2a0d2407a43cd82760a640e782d681eb15742688bbf0966296426480dd1242249437685e70a9e03d45cb816b0d42334c36183dd07b64d343cb8bc908c21084a5440f5a56612d418b918f0492091c28f80f50a6e115a078ca591f5e0c9c1e6946c8163296424491a70fd23ab425a80b1174e03c456c8faf1f920c9c5cb83cda6fe2d42078d15b01b902c652c84c901ba0424a03840d255e4ebc5cb8ad906864dfa028c051177e2f442448a5917b6469c3f487eb1d1e1f0475687c51e060f345ec80b1172e113c09d80f10ac211442498bb31df22c7c5a881cf099205ec7c783e907ba1b0a2b0cbdb027612248d387eb1e061f143f48ead177e18e433082cd0e6a2e9c7498a5917b612248d387eb1e0603748a98ad925d250840568e0881e32f6c52c8145027612248d387e91d5a1f045df837920921584056831701e238ac861826481e329645ed8bbf0912469c3f487c11d5a0de42b083170276412405687eb1e06037449089250706382440b8fad028e2b647f08343034a03c407a4e0985ca2c7c0e7932704c9113e5ed8bd1079a2f640288bbf01622e5c227845508a60de452c8bdb17a22f6424491a70fd23ab43e08e8f177e13242b083e90c720ae40e78b1f05ca44b49d592ee8ac34ebc425444f97b62f441e68bd90912469c3f58f030f8a124c5d98ef9163e113c0e78b50889f2f445ed8489234e0f345ec849300a22efc23b80b1172e1fa475687c11d1e158431c844f1c120c5c749d3af0d7d382631c8bd117662f645ed8489234e1fac3e280dd1c122e9c1718d550d0604b4a134e0997a22f6c24491a70fd63c0c5ec87c517663be458f80dd05d20dac0d38f9715b1158622c8379177e29641f4c4c9109616dc9d7831704ca02b485840b194b212248d387eb19121fa47568e8f0fce135c2648923123e05ac350881b19a63fbc361813b027a04fc05886390c7618f41ed83dd0b7611543cb849308c22ecc1d283a700d215821e6ca5917a22f6c24491a70fd23ab47478495079a2e5c40d8f291fdd0f3624a8a5917a22f6c24491a70fd23a3c1e68ad91f5e0c9c5a88659062e115409d9227015a4ea415b9120879b29645e880dd124224940b98343092a196422a813b01ea03c40d2814722e23df2028ce9317a229645ed8489234e1f9c3e683cd17920f4425c83c701ba2484492805115b238245d383e917b20b8c75e832701ea39dc5d9902101b6069423c91bf201903d60a28f55201a03d40d243e9892a19641f4845080a329645ed8489234e1fa474783cd179212dc1e384c902ca01445ec86ef9e7e3972028ca591f5e0c9c0a584892026039407391a70fd63c0c3e287e91d1e1f9c3e684d7099203740848923123e3e2458f8f8b027604f409f8e770dde1bcc5d987710e360e4420885e70dd22f7497793a50d3a014414a8c6e9f17296440d92931f162e5a7c4ca591df20b945d991bb102d3a4e5ed8a5917a212248d387eb1e061f143f48e8f099224844928e9315b23d947d7813b064e397473b8bd917663be458f8f8908aa116423b83871f2e2e5c3fc8bdd0dd643843734f9794b23ebc193905717ba4e947c5d45b174d3e2652c8489234e1fa475684c91242249431c86610d824cec7f7869b17ba40fc5cb4e9394b22f4424491a70fd23ab426484e51d2618e43608fef0d362e5c0b984bc9d27037449089251d262e5c0b980f9068640d423c815108aa3d5406293f09d2729645e88489234e1fa47478e09174e0374084881b081a04ec5ee8e5d08aa2f6423b847905c63af419386e709763532704c0dd034e355418e8b509beb125432c8cfd85d63ea24efc13b1cb920760e791208e6b0b8c82792928e5f0d641c7cf8b02b103fe2678f9681bb))))) (q (q (q (ReplayFast.packedGroup 6 0x3a3c75682a71f02206c7f788e1027618e49cf53dd8bde371a4a7c16d262d0bee17d94a9128e22341b987b9240212543f4894f1d1e19649ee8456a98f0cfc1b14ccf86e648044ae4c5ba9522472201c4d918b632642018ccea98b05b40b5887ca6c7052c9b154c38d421324669881b0d8600ac04880bb1c5a4972a60c6a30d42261aa5fc011003e006c00b92c891773fec27742fb91760bea88ed11d1ac13a4e35185ef0db50beea578e9302d61b4c35194a9259e1ee426187e91d1e3b840c0813d05f51b4e1b99201130d0bee3f38eb70f0e05ac19582fb05fa1b6c36c80910b4619ac36952cf86e6531a749d4a90022007c00d80171f020dcc2648e93123a24e409d832b297a3aa245dd2cf298221f495688c7297e1fa43dc94a9117552fe1b98e8f1d5a52faa60c37306525304a6194c51f5e531e9008974a98b0dcc900889ca98719c4271849921fd5306a54816d06523c2c76c87491d5a3a3c1b98895297f206c7f7813b297b18e471454b980e632faa58c6711dad4e0e16f93829d27004400f801b002e24747498f80a95f004400f801b002e3e02967c671092a138c9678373092a19c432c8e7f08a2115c15f84b31aaa066437354a986e6529e32c92a8a93f18e439a549d8c2a501aa47c1b30e9d43de272817321ed521618e932aa15f069c857508182ca4204860547b890a3e1a94bc4b5252d41be0a5906ea8db04ac06a52f78b9a4bdaa34c7e30edd518e24c868ea843130c8e3846f102d505e6e083dd19fd50361368362a75f167c904539f863a0b52640c10d19013ae635190291d724702813d027255b0dcc90050fba34e117480450af863e42ba813c495204d42be175836a9faf0cf40b8c1a709ca03e4a4a915b22a23f5c0b88479090250ec2868557049e0a027ebc1a701f252548ad827b050605c47eb4f319dce1ee2707c1c5038603e419e827a979308146c84b518bde517a0acc1a9292904c636f8b55099e43ec8cf81a9147626fc0988b5116a612645e48b4900de237447092010ca23d8c79883791c1e04ec5a5878505ba1cc40ac4f31a402194403c8f3107de15ec8574f31a402194403c83ef0d1e1f543644bc9968e467c0d48bc9137d2d465a3919f035226fc5a88b49179310d495684291f46035467a4b51968e467c0d489bf16a23f645ab9449256a2d125a8cb51255a4e7c5e486630cce0c9c7988b56a73f0b8c5df50fb8dbe061485e919e8dbf2d548cf86df035a4e7a36fcb55233e2aec0d78b47099e28ec098940d16a610dc2188b49091a48043288f6321f604ec02382dd2162430c36f93aea81b237447082e3091e3a1c5a2940d16ae4ebc8208187216150361a291e4a76f1e8c79553af865a2d5a8cec34b24a635626f3c6a51bcd38561c885ef233a40da5dfc06f0aca3c8c41888331c2a39c45df539fa8f606ba9a0c1f31b3d4cee0b28ebea6531a8c74253278e6e2c42977c23705fd419e2db9066a2e345c46ed52ed816a376c702817aa5d31264a06529f8cb239928d2c5bd0d3a501c2f7945f107512be2579144831b17bc3a680e303193cce2de8f329d0b3a1436d50bf86560d5281dd1a51691401e82e83c90bde42fc8038851021a40ea8d2d1a5086e26fa8d2c42902124ec287dc65124021a441da8e0e894f0e442f780e321f64332238d1a508e2129c8664f17891a3c5a839c0e30722052c8398f2ea0df1234037906ea44f2b1c5648565157d488e0e181c1045d472e00a8019020e51a28c1c69122f705147f851799cca4aa429b80471fe20ed42178592a2e338148a351418782111a2b9c6730ae61a5a724c6a71c9245026ebc09b1bad3c5626984950ca23c528aec5811621454e0149416a25b197c36f50ff802e007c0a992cea1cb364c1048d8ca1c319c4a1f90e50dcd409e900865109a6472481350d986823e4476b84bb20e1433e00d801f02f243da863c65f09a60fe422c8e9b2186518c16c50bd83562aea85cc4c7217142c60b28eda9f7b3ef48cf4e7389a639ca83fcf2d057e4fd2824c5330c46177a81fc3f11fe1078e2a5856f2446078a7f0c7df0bed3ea602b80809f3f152c02994849c7b152ca424d69807a430a5eccd691ac219fc6a74bd1873e020a5e4c06f05c615941ab879d19123c0c5dfc45f1e5d2ece850880a972f388422b4a59892a1152491d4b3209d1b7619686dc8e9b1d4442a874d0fa6038c204c5ef0811248619591f4923f14c41be806ba18e06e2003c06b000d1586806848288170e44205447382ca38f41aa846f0f321e6c75b8e8f1f1e1b62208c4d50bb6511a06eca5900a2248409d84d31ec6197c9fa845917b211545e8837908e6130c3fa87e90f822b640348b970d5605cc84f84bd07da16dc1e383df177d01a656c818514b2248409d805127ea2f447b18bd917b62e9c3fa87e91d1e1f9c3e682e30986134c32f845508ee123c22c837907f22ecc09f813d01ba0424491891f02d610348fa8bdd03020c9c35286ed0bce18345e4839118421044205806901261582772cad9124204ec0288a591ec62f649fa8bd117b62e9c17184d30cbe115423c848f1dca037256cc921027601447b18bd927ea2f6c06e8ad91e7f06cc1d04bdb94b22484028831f02764fd45e884c309a6197c22a84791ec62f6406e92b51e5a2e5c3528bdd0ff22f6a490c0dd1e7e2f444908ba71f2f06b48cf49219e7e) (ReplayFast.packedGroup 6 0x1adc44f91451129227e28485170d6e177426184871de61fac3e287e91d1e05ac1b9817f030204ec0568b55113e521424988d926a6115a449c2e528411ade26184871de61fa4747816b0d6e224c0bf489f890e3bcc3f58c89268a25742b2873328f6423c46c489389a2130c2438ef30fd632248dd895d0aca51ec0ab91bc8d6f13440b586a10d6d217e351904a8dc305e45ed80248d6f1ee435b87e881bf24740bc80df11320094179885f12f61b844bf8f5b117a06ac772485f91a6226206fc179004a0bec48a848f12aa21e444e86a1113e3bec8cf94c510fa037c0d6889310be13149b1489f913a0dcc9548639113e199c82e884f0f8a46543408893085247ba4aac8d310f224c2469c37310ef4a34954885b827618e444d46e1899e137c77d885a81bf004400b8429268a223c8f7843101be217a35bc4c906e60ddc7478ead0302419c36141798d6e009448a94af02f221dc8ec89390866244c351816b090e354463381a70dc121de3dc843310ee225626187e91d1e3ab41b989650d423b14669881b0c721b0c056813b08ae16dc24989510e66234ca4288e890ef1f9c0b588771ff61a6c7c894c090ef1fa41b9848710ee2d5418e8c7290ef3ab474784c302d61a846698d510d860f7463d417990d652bc012891502f2130c2438ef30fd23a3c3f38e1b06e6253c43b89311d8a403c40d86390276115c22c8477096613444b4914f117121de8ec88ff10b3197c94c440389a242620bcc9150cce52bc26184871de61f9c75b86a30dae17cc2f8861102f224c426184871de61fa47568e8f06e60db4762900f103618f431d86390d8604ec2df84591012134442c87dc82f352bc2618667090e3bcc3f38eb70d461b5c2f381790fe61c940b589550022005c04194c9122a100c21f80db1e9a4a6a370c011003e006c00b8fc925911ade48e8179804a0bcc8cf81ab0036007c0bc84df06e60ddc1ba801709224a3495484cb10f20b1c16686b706c6054c370487389661bb21abc28b06ad009647b802510e6124c43b94af02d61fd426187e91d1e05fc09d837308a6115c26986391d8a24c243bc435123921ce47b80250022007c00d801710e63e04261816b0fea1fa4747817f02763ab41b980dd092639dc229891309a645144984873804a508c43b88f7004a243c43988950852224c1eb837325524a3444c85170a1221e444e85dd0b7a0b1c16682e31b6d21ce43b88f7004a243c4ad896310e625d4a5d816b1fde226c422813b0e8639dc8a3896092c70dcc4c2495b804a2556249806986e6134c034487791ee00941b994af0fea130c3f48e8f1dc204ec43b8493299d21de26187f50fd23a3c770813b1d5a05ac1b984931cee115c31c8fef10ee451c4b2489b8992206c3a288471d8501a632f8450804b0bec1b9898700d2134c012897312b612141bd87e91d1e260c44d49538aca2442012c2fb121e00944c3806912aa134c9a282f306e625e44a9896309c61a94867843d088a316476a845298b30b8c09d91290f3a0d644778287183223524bcc48706f60bec4aa87e91d1e25e409d84d305c646f4704888e92f3134c1b98ffe92ab134c1b9895512f225b4245837b0fd23a3c44c898389863b8409d8ffe92c7145c288896d122a25dc30785ef1ba923de17d892c80d3261c012890f00d20bec62c897312b6260c8fe86a109821fa475691450d86258c2db88f709a25024065844498b30bec9a2837318b210f42688c5d18c2254c6e182e31b760b0415f845898c313243fa8ec50fd218e462fce8f280a116262ec2e312ea46f44ae4c5985c6225444791bd09a210f24c3c2fb121e0dcc4968985a51a4aa416382cd05c636e243cc37310eb197c95444af8d4213641e484ae81bf020c0378ccc804b243c17d8915004a2444a57843b01bd216e35290ce81bf05ac26c80110036005c21780d101be216c4b188750792131c4c280b5228e260c39d86a10f2e020c0378c5890b70dcc43c928d027621ac263816b10b5261626f82f3299521e6217891281bf004400d842f01a205ac43c80df130a25a4351832b256e3d0442682e10f12234c474944f05f9261643584c702d60dcc946813b10b70b8c0378eaa81bf004400d80d102d60e4426c837306da005c42d896310ea26141e484c7016a451c351873b0f9a1e5c9a684070896113462f8c5d0be617c404180df0a56001c62c4879885e05ac2db887912c621d41e484c720c921e62178913079216dc008801b085e034426c88790d7217440984879898e05aca6091b710f2261c05a914718c21cea8dbc4c702d64adc4268e8f1d5a451c361887698db1ae40984c618d4231843cb40259222243c17d8915123a1214a6994af02d6535449c8485236e12fc3f387e91d1e05ac49681810fd63c0c6448ead0f820e441b9836d10ae535c1938fdf12621a84762863b0c7a22ec361846508c60f7463683a5069e0092a6bc48505c647d2a6ad1b70fce3adc351832b0db2118c6a854d39226247424294af02d6130c1bd87e91d1e3ab40c080ad29a5429e85385bea9a74a6c49884c30d421b0c2db84d1281153461a480f90501533e2698452a99b139c0d946f58d823ab437a52e182da052c97054cb8d4a133c7ec90cea99301bc48842fb85f60dcc9cfd2011261316e2ed92b885f7316c26082fb05d60bcc008851b003e006c00b8dd90fd2)) (q (ReplayFast.packedGroup 6 0x386c0c294cd07421d3c98b88708333059c4988051121e063c01294af0992059c028819902ca0dcc94692a9027618e40bf873f0f8a3c0c39a4199830a523c4a34051831e00944698167295e0664028891d0296059417d832712721fd43f38eb72836036c498845b207101464698167062a1ac47c88050862b18440cc88d3004a06140c7867b062a06c428b83110afe15c49a3457f91a6124c1888199004a06140d8837300220dd400b83c5010215c6174836a8a2f184422243158332063c30888d30cf600442888509002e0c5419d83111d3e4bfc8eb866323ba16441b3836305ba145c4a980871b56366c66681fb11aa3c84468451786e610b465744a5827a1bca18ac5710a2e1844288860f031e234c18884a5062915c619b88d2894b0c4433d80110a22142400b91d70b2207b4982828303ba04849b94315a2b2234a0ccc19906e64a3416390f911a506661b992a882cf234c0b38199121e238418a86ab0ba24a5c892419982ce234c35c8025030a066436f8395899e520a0ccc199123a063c01293a512710ae621c85948333234c7d5816782ce21e448e4167804a061456c819902ce063c46989151272243c1a28dfb0bce121c1bd87ed1efe1fa43e093ed119a221426188e1068a145c6fe82410636104494b89130afe0f247e1419982ce00940c78487122a24941bd87e71fba243a0b3c8d3004a063c48a85170a224764307816703320c5415c93dd11310ae62618667062a19ec944832706c60b7417491d48333476449c41678a2e14448ec860f0332059c43c8976833321e44b6416791a624542f783151b8d0096012890702ce063ca5f82b90332467a1b6d28d058e4aa20ccc48102e615c40cc836d20ae24c449c82e3091e0dcc008801f0036005c7c0935f0db90ae6a5f81730ae2063c28482b91df60d1c358903521ee13346fd90ef0d6e09c484288f1290e0c3c154890f05c636f21b6c1ab121d0ae60c7867b297e1394248867882cf059c48e41798fa2213c70a4167a97e059c4698179034e0ce40b982b911c10c1622882cf08a50ae61b980110a2e006c28880170626090435b918f060a0ae412e825b01a2174c30791d703da4c1215cc2b7057211620bcc33906e63c4c23c831102f2115c2288f45055a0d820bcc31106e605e422982c706c105e67a282af06c1059ea5f88d3121e05e40b3893882d311e46a64167911205e40c78915094a124c0b387e727421fd444e41679d6e059c498905d087203720b3ceb70cce139c33d848709ca13640db8c670cf2051c3ec8931072a121c26c836d0022007c00d801709821a748d390390fd21fac2f88f8110d6215c75684011e063a8c3ae816702d218ec31e8006894b139c0088017094a21ac0db808329923282252c911122a063c8fd87e70722121c2738eb70cce05cc26c834301f235340a387d9094a116c36b417982f22382370c34702e61fbc2408d4c8dbb199c7ae8ea28ae3137c1bb84cf2539063e0c7891d295224b2250c3492911101626681a90771063e4968405031e234ca5a8938831f0094483892d0dc2063c2028913122a12841a180f9110a116c2038cfc89430c9c1b980f908b6257434e939e88b7179c44f4407897e117423594011de510163708913004a241c49686e1031e101c56c84a10ce224547508fb92166179c49885bd097e0dcc1ba8dd9280610143f387eb0c3a186c3e68f030aba399c236845b0ae2250424d83c500ca01fc0af8213119d15c62de84050c360f2425f8dd90fd21f041ef8525226600bc3f387cd1cce0e5430e9403050e15c440087a906f9128606e85170a22183c49c89150bde139c48a837306ea10146b38dd1025a04ac21e8d0709360f7441e83c4880f004400f801b002e4b24012892d0dc2063c2038955120e25944878939125a063c21c8911065a0dcc8fd87e71d6e12842379009273d12868fd87e71c36004400f801b002e43047c044078872009448a85e7080e128445c9403116d128621c84a112a2179c01289630dba444c4a246dda3f61b743f344a1922a444c2f39403087212846678941255e180c4af44a1a806223a203c93d280624ea0c7c6e1125a009448a801b002e21ac2038107255a258425085e7118e063c45948c78bce2454464867120ae0c9c7cd88b9118e458c848882c9193179c48a818f1172231c464869d12b9259633890b292c724f47878968894352fc250832711c20a04120890692c3038ca5f495d897e0f248fb945f0dae1f9ca51495b89ce06c246cc1b72589101e4698407111351444704407925a1b84498840709ce110a203c95b121e2454012886b111252d44898939098237641e487f30e4a1f9c3e6837306ea144400b869d28be23842f3824106860a0413e80db03da4aac203858b122211b4235849b28ba0f140328117069e3f4a444c4c1127a23643f48e8f1d5a22241b980b5228e05ec256813b297a1b024adc02512ab444c48348f7897e47e2370c6e1125923661b9882d240224fa469c025120d22f62b48f86913f0a0412088e0912b032c40ec31710391b861b9849509a2196422846b7868a1ac4271837726fe12f217dcfaf1e1622720bcc6b121ee0d1c9bf4025804a23da06fc33d25790096a5780df090e05ac2618ef30fd23a3c01284c306e605fc09d84d31ffd009648a80df004a05e437084c3090e3bcc3f48ead05f6) (q (ReplayFast.packedGroup 6 0x17045889119007216bc320835d024209ea01ccb110386362402c8439007136269c5835d1fce049414045cb86d6172c58884391f2608161028d89195a08546bc45c19ff610cc2e045cb825a08d22e0c649256a431a022c65f08661b2c02280490872430a022c0451cd63f74161836b0b961702186c6ab0619172e36580450b96070445981e91f4a3cb2022d11903ba011471084331ef60b147ee42038746080a6cac21d1aff155402e4bc99fce09f20f9cd7f040a49840f98da103e236520f9c1f3179135fe6bf8d79042207e465692611ae1082e1028d7f1af208446564205841633041028cbc8417082c8644fff81d61c743bc4fad844e4952735c6291ff539161508e448b9f4cd456b45c1825a08ca051cf9701463ffc5a740a785d64412051cfff14760c7c81e8fff205a4ad499b800b002610e405182e9010d028e8168625207a3ffc95a9337014e456c0518e6b0b82173c097835d26060d748eb848909863bcc3f58f0305ba4cdc00981ed0a1e431c09d8fad157540f68168fff06c60dac1338629025a07fc1198b10a05b0c7c7fd501d834e0da2808cfe70c553ffe19085d11ff7197c365464989a61a9c32486cc9fcf181401285fa8c8319046a44e0da14238320b8c17101f24f227eec4d308b13f4e3fa8b949f9f10bc06e4fb980ba09f27d5c60f0afd3e6e304867721653e1e8768ddc9ee313549984f5d85d202227a6c6ab06321dda7a2c2a30c6d38d6268849508a130fe2948e348b3b0cb4804866b0cda118c34e84db099205947538c3f29361d2475687bf123e167479bc52907b638d261fc165187d3c3e7878aac9e53130485591449e1f3c3c5178b1d16422c4c9d08ec50fce1fa470d8e8f103604ec79480dd1f8e2c9446588cd23713ca69d087eb1e06322431c84871aca2c6477684d11aee2c5a787cf0f145e2c745898fc71bea2c92789c31d298d3c3e5178b1d16262c541948fae816316f40584f0783523a7234fc69f213a1b0a76fc4c91dbd1f2605a87430f92411c8a34ee586aa1e643d08ed59d6e3b9c87d4eb5899202d42de80b1228d3a8ea398ada9d430b7c6fe481382da0ca44094e67893619c47e74e3f85de424c348483fa55220fc7324941868e2502704c61324b53816295802f06dd380e309903c9bfb2c541718b209bab103c2204dd18a4e083c67542038406156a6dbc6430c6d156e011855a9b3f14dc1d78483092a163a3edc0250fb6183a6cdc10f24921da63b4829087cb130ca0f817a816312ac25680b107c9364e0b582bc9b1f198422a4d8da5524e6c1c1844099171ab43578f39191535dea0991bc9ae735241ad8da69adf05ac264938f1fdd0bd66df82f51b5d35b60e181c504f935ae01a80d89acf4b9c7f74d659c0645126aec5bd184534e624a8d389a8f32848b44d4586b60d7c3634d398b4219543474d07a5ae3bca2a8c5510b2517b69eb862b0b4314dc29a845087fb0e1c1fe44eb9c0a130c27543cb837e05ac26084d71d1e1e2475687bf228e0bf436086c306e2168404c823d0c5a14a43b5876d0ede1fdc1e586ff0bda16fa667c349287d32fe0d98d54996f0d240d74cb38ce212640e585350d2d32c640d910d060d1e963d28f2a995f09dc6cc4ca189921a6c2598e8f1d5a05fc79486c099173b243754c61886e06ba62ec25b16a9316629f91868c4316f43109144987f0cb4951900897b7185448f4b978686428a56cc6a306560d4c75890b70f41073629681cd0b7d261e29692190061261617691f293070434905497f8c2a166c1ee85be92f707f4914497983fa4dd49144977845e08345884975862e2d1a28bc5170ed525ce01d8225010125b63d7880f100a1ec42b749698c224c624b2c07512c71c2c7f349618a4e07dc2a5856e92bf0f5c8b2495d873e02224aac62722cd254e29986290b251d7e1d1875e92a301340878074906b153491e88350bed251e3b1871d01d50c0e3e28f031df10c061818300928b4a941bd494182e6435a49ec4c1090e404481c493b8262272c2de89c488cf1204a1e440188ce10023afc0290ebd24962468f068dbf00d436f491f8992501a48ac1852999244e2469074922300d448f48f1892251123e8c5310fa1235612a8e3e91a719c4a3148d18b4a4122467c0651915232608f948a918f08aca1848b9898630fa45bc25923b50f5605483d480f3134403c48b3884e0092344c48b0d11227e0128f70913b122c80e4899891a40b2447c4db1d69215e26c934c907b133c8b0483789964d9a3ecc31f1e591f4601a837e8f5b1b5c79b840a8f53353c6a482110f52498465047a99a92353c0fc8d388953131c3d484ab095235948a347a9898e02d41f290650f8e12b442186c28e9f00dc85a473585962e5a36fc53122fa06e235bc52d19d5085e26891be840314bc3d641ff83fe080410b8213042232ca100c1ff1962363410a8d9283ff07fc10081fb03fa32fa100c1ff196e080c6cf41ff83f208040ff8cba841b083435b8d7303f208046bb420d8dbe4394102820d1b1d1b7e6b68d6b042635ba35bc1f103ee4d0233cc52d243915fe6a3857f0c2a185c6ae457f9a8a184c6a1457180a61e0472345178ec2077a22dc1cf0b250c56306947e85f71e1c7478ead03330bf40c7d1452985059e1a4860d020a3b42028c08f01ce20da012c18f295e0664012891502ce01440b287f50fce) (ReplayFast.packedGroup 6 0x3a3c2448659092a4f949c193f116450d5645c8bc301ba1ee43f987a30fd23ab474787e70f0e1964084938317222c64770835505da0f345a54827977a03745ea8659092a22e433888270f364e0c58e93f185da398c21e48279d1e1f047568826a7db4b6431c88278b7a209c36153e58b7a2514413c84b1f1e0de4413479fa7ba1e7c5aa53dd85be2c723cfcb7f0b7a4b741ac879f1efe18729ecc38308ad074620281d0893b176c24e41d18866074242dce7710b63bb29e4cbb9179e2c940398c20a78f070c0e2827aa73f130c3dc87e91d1e4e7a709c13b0c724eea0e8c1d11c262f5c26187b90fd23a3c4ef939f9dc22e72709c0f91c2544d672e813b1eaa3b844814e1380f212541a486712432182432c905b0d1e3bb42c945df9c62177a1a3cf55042d07461a384e502e603e41a1834d254605440a7841b16ae0094062824101960a0413d913524da155c0108e1303a20fcc12f4ecb85ba39f21a3c34d2546106c012814f02a20d0c06280f902e61ac41a3947100420e261c48ecb1c694e3e1958b98a7172f7c06e8f3317814e1e18b80f69e77009479d50a989b242a2784c4b51e114dd67d88ac8a6e70cb456d537186560cb4571536782ca05ac571535f9bca2d4a07bc0f71e764b340ec9120a6a73c04912534d8ce619bc97b527da4fa353a987c32b1729019e7f3837700ce00928dccb93083e2e3a79bcf370f7d17ee3c48ead0bf546561a1831722464fa434d90a10d8616dc85647fd96324c3c4ec45fb8baa46540e783248be317c42f987fc88cf120423c90651ef21a3c233857d04f60a0c0e285fb1c223d12856c241062e076412e4de586864ea418b81c7237117560b586a3065642b477045c59b6e194c26a909f0baa37942e28f010af61a5259cc06d16714d1e05a8bbca15b04ec856534585020a0c12191e6a6830cac4e94db78d5619bc1518db6a5230c8c948530f850a4c3a99bc1470902056c73192faa56f1a7439d8745256d46fe2ae91bea6630c5c6d3438f85be01b41c78f2a818f031c0669319a01a428a987c2df00da1cba85fc28b217d448e0b9834322454b9e3cd93b2a59310945c98431234a2e420ccc69d02d60cac0cc52b79d6e211c5ed86daa55b070c0e0822ca37309040b980f906864a8c6f5827b06160a040a891b90aae3842952c31715754a8e0b983431a994756747878923a948ae2ec922aa1c71ac41a28f9b062e4eac12093e905460c2c0b18181015a438c12d91ef039e4a769ec9304a5370a2c06e434f9b7e0d3c6dc527d9a920d3c6ac525b869248f48bf80251c1948f61a48315020a12040d151f388ee11e48f94ef1869206840d184bb09021b9a1a3c3471de13a0674085c71e7148a61a48282a4331bac3748481285547fe1a48280a0b341641a3c347090240d28fec34702e60c3a8fdc037287203428fccd89162147de0db8d4ea3e71b9c25d819ea3df18340128ec8a3bb3bdc84a50cf8b6e433a8edc317137d4756756919486ab05ac0c786a105fd0bee350816b06aa1e6417d879a967b3c3c59e4ab99e1e2ae28dfc1551e2d46eea4c8444894306a425051b9a59a438a8dbc1e91ded46c614c9199a9860bfa82bc31720ad465618394551035463e1eb9206a22340e4888891e98c3318488f518782d64e1a7dbd45102613ad67958fb71d6945f60bc8c891ea545b60c281af053545a62b38fa708de4b4a7a9c48f00de3d4a71dc7d100e638ec3de506d88d641b28b1d1b104b9401e33385bd0d3a13148035161801239e28acc7750525453e1758f12a26719c4372d1ff0dc90e5e1cb8442a24b07a497b503d8b7a12a22ffc24109ca40d4140827b08f212042ff903d2875444e09d88168f23073c9408790a21b12c425b86cca20b06c46aa50fb9aca03727cec33d06c51046208813099670b547ce826086d30bac1b446c789321b1c3388cb3002a144c0e1800f03821a5c2c9808304591c860bd872102311eb62f787ac86c30cf41b050ed846e4c3a872c5b72909341e26086a11a0d435e195902ca19f4ac416b50c980de308285bc667217542462cd9090a15b4dc416a417785ca36e2079c32106cd031606283d102ee03cc9f850ab836a35523c9c793066142762098024a13303349f250918a9230fa847cfa708de42ea83ac31d26b5419e2e4824504c1129609f84a4a0cb120423c82ed0b161a5282bc0cb21c648ac8ba504b87e20992824c3170482521a7f9c1a725e11e963bf878e8abf18e42db831d0abd158e2db855fa5620b52003c2e31e561e7478187c50f363ab474784c90d421e9431d8ee119a61b0c09f813d015e16e42af863d25a611bc33480070eb9157e2b1855f1fe6001c0a6875ca08f46640bc503da5ee3d22816c69d289613042448ea9234e3c943f387e90cd619b475b8ead0db6501c294859b278d3e1681c82e31f0a2152735c26504b64f5c9924da987aa0c02447c48b111d361e71583049997159c6d48ccb040e361a3e1c5ef0d3a13142de83c928be1f0c41d90ac917b0cbc74947d1891a01cc45e406b80d61f42725c1c5038e392a3b4c769224d36266638d81041e370a320c12704bd172e2448b6883e749b413d40a383e62c4201cc0390642028c2e88261025600e419080a3226e174436582c5254100e618f80388b8349f48eb4045809e152c8b640399cd601142e582e91cd6011405185cb0c92)))) (q (q (ReplayFast.packedGroup 6 0x52a432c8e650286051409d92a903320e26732813b13c62f0c06e80b505161c8483192fd083a2f320ccc38102e6278c49780dd25fa42845cb828b0e42403405693f28157066405543558996126441f85a11a721a4433193b8833352a42658435085e05cc24c8659163e39947038481028a050c1c440ab86aa02ac32c8e650276037479984cb02e612642728199061a1ff47a48b4a833319647328143028a52a409d8343094242847768417068640d40a3819905163cac3978fb50f3201bc22e8eb7209a2eba055c4c9295205cc32c8e65028a050c06e8867172e4284240900d015627648d289db083a2c7a055c24b0686219c0b983d10156031c4df4355a95205cc32c8e65028a050c1aa8467885e10d458f883f09020e262858b9686ab3a4ca548173296a139432c8e650276132c24c8be3126a0374264838f01622c945e282ed00f20af434a940b0af63d14650408b8152022c1c483551092277432986b9259e3d8c09d8145261e2e541f689191ec604ec900849505ba4f7478a80dd276617ec3ce907d19123c0c5d8806f11310d561c4808b0152119c1a681b710d20d545cd816b1b6e45c409d8e5d17850d5624a84c31bf23b2c1958db715b20d5409d82df1cba2c62765c901120a240c4838b91205a3974193814502863832434c9e326822194434902c88cf0e24233808a9bf3376c79a92ed0fd20de409d8ead28ae115a1c4c343071212860e393a911b90e260548389069a06dc9518df9258a041401280db020203f426184950cb205742508f55238639747d191d29bf34b140828025092a219c32c815d137d0f860b9834307c113ae24a868e87130d340db86591232247424a8b4f02bb0d0c96280fd02024dfca56408b8152022c0ae83cd071248041bc8651092a279479a8b9d09d62f121c4c3cd17ad057604580a902ba0e2424a89e51bf205ac8b88be3178a13ac31c889b25f204ec2428e77177113ae2618eef1dda04ec5dc84eb1dc137e6045815d17390e260458bd702bb02a40ae834d036e130c33894b1062a0e246ec87e91d1e37e4758cee1027646226fcd4b101ba130c6ec87e91d1e19c418a802512062e6c92d80b10012002c89a8b90871319c418a8025296203741a4849513a6278c433816b1e52496c6a389d907121bb20aec0a902b91b0677a91ee82bb52c41a681b7092a196448c925b080a05149e1408b811605721f0d4712145057605494b51bf2057474980b5098612546ed92ed0fd204ec74787c11d5a451c25584ad07c20de422b86390d822f8a749d4b513c9057626194b5092a05cc272834d036e24e45f189e5126a2f143dc807909a21f9c3f482bd0f9a05747498419258a2f3c06d902108562ee2749c0dd1d963dba6fcd4b517ad328603c84d11c22514a202c4c701ba27740588bd4857b19cc7808e11202d057625583c7194212f20acc38508ad02c605a80b1057902a6054815d02b210142128f07087610dc06e8df917362f345e18bb70656465c7494df98212132434e92c906564f4c17d879b0f6a213495b83530db21b6c7498ee108ba11ac30b93cd175d36de19584c30d465294770419985ba3df20aec0a902ba0662320c14305da073c3c8928127290666320819910931ee43f48e8f09863d8c09d8ee11f1e48041bc84950ca21d1c1a688491ed21ee43f58c890fce3adc2448ee30db20b7416f866308d61a54589855d0b1a0e945c7484992063d8c900804702761254034865109ca051c240900d102e0b7416f8695162615ec2c2906107a2414a0ccc4950c82130c3dc87e91d1e19643a387eb1e061f9c75b848902120d3407c88490332103406e890117362c4c48282df205a0c9c0d2814702be01cc48fc439171d06663dc87f30f461fa47568e8f0fce1e1c9c18b2303322c4a424c4a120b6353433183270db23c943518b9a8e8f12d40b193f68c83119c26ecf632402011c09d84950ca24c3c1f682dd27ba2e5426e85fb8d462ef483084c70d2a212477044dd98322d3a233cbd5261e136c264869d172a05ac1aa93dd06a6074475887990f3604ec23187971d1e3ab472e9115123e0f6c5de4355899219641a682ed20b6198c804884d1d1e17ea0aec15d06a9022e4448319011505763dc87f30f461fac7818489069a4a8c24084a11d960d3495181470686196424a815d06b204ec22a845726fe0dcc96e846701b91286240905a87db13740e8408b8cb205cc27286ab0116134c90083ed1bf10d5648e834d1bca2d3a0e8ceb106a611bc22e8f8c8153074405484a10876132c21b84250932196470385030a0a16849eb860f035215fc06e430da7ae38ca054c1d106aa190435c86d317ae022c7b1813b273d022e3558173063249ec27284d302e61aac25e8f632402011c3288495063236dc84f8143218638c49eb8f010a3e022c2bc80210d2a02a4156830c88cf139407c834308ce4a8a320c35503a240149f68747117219643208495273e04ec22b8379084e10e49e446418cb212541a6858b05da419421c939f027603e422a8457096a48547158d4d033a14f416d822f046a0c941338640a7db1964272834d01f20d0c95188b308cd40160e8835517ae22e45e28495104f2f8c06e87b90fd23a3c3e08ead27d91d1e5eb8355a00a0d521e6c6a5092a1d1a1aad4b1296a07443388315104e03741aa87b90fe61e8c3f48ead0f82) (ReplayFast.packedGroup 6 0x22b4556877727ae122416f8b69102e01cc0a38ad107322aec2e38f0082a70d340d981611f5e0bb41938153257d05860b08adf1ec604ec6db82ed24020de40a2849500d2134c2618653115a2b342e284890f72427c8308ad30fd216dc34a87c10cc64e44887416185da0c9c929815386323502055c32325223dc40e38fa4803b1ae496783cd15ae4d647b1813b01ba2f5c239828b13ba0a1c58e89191ec613745a783190c81005604581d10156005400e8fb10daa0fa200ec0150cb22b7424a8ad7098626946fc8ad31dda38d420c8ad106f2432456a401582c20bec26180150ffa2f8a00ac659092a31a433890ff09623de43908015003a054c44f8601212a50fc259832708aa04ec40a42fb97ae196424a8c690ce243fc2588f7912321c820b0c34d036a2b7c32c849518d219c473390ff0962416c7bc808928761cbc39040ab81160744055816105f61aa42fd867109861ac4859860d13c6422c5e642fb82c20e741a8832905ba0bea194c1610cb2125433883510d2a0bec194858d05be3c3a194c671092a3ebc2618165064e0ca49638b8f0296351c40f93570dd90bee261881301ba3dbc4e9416197aa196448c83e905f619c40b08079080a2ef2055c08b071e02aa258c4950caa15f434743cf8b6a0f3c2588e0689c7090494e41d181160744271879f0faa17ec3fec1650986196424a92af0f721fa4747817f02763ebc22a8327257e4dfc5ab47d5869a06cc2718d550c22042456f840d254a2b323cfc08b03a2138c56b83e98f3e4f749ac816528ce0fa23cfd05b0cc60fa65ea8bd70d3a0fa2271c8b30ce2138c24a86590d1e3de42be8721002a00740a98427113d1cbe0e093fd11411c8677b84ec86ab0d2c9298dbe83a307440458355071e0e742fdcfb117c50e7695784c3092a1ee43f488271d1e2f144ef8f64871f0e7456e80dd0986196424a87b90fd23a3c3a387f30f463ab43e0848918d24f949c18aad20b619cc33788b1115a32845694355811607441c783550ce2196424a85fb0d534e4c7d745fb82120594261848902961ee47d78d4720261fa4193832901ba24044828e8f0f823ab4376860d27ca3d940c08467972604fc09e805086ab0d4463487b90fe61e8c06e835527062c8a1aac2ed06a90d463388659092a12243dc80dd0fd21fcc74787c11d5a1e8c7b293e5270604ec7778455163226141a8438f871e0e7656e8659092a12243dc87e91d1e1f04756839d27ca03721cec7b90fd23a3c2618acd15a6277c770438f95ba19c41a28f9b092a31a487f865925661ac41ce82ed071d0e7633883451f36125463490ff0cb24acc3588355071f0374261849509121ee43f487f31d1e1f0475687a30e8e4f949c1947119422aca1aac4950ce2196434a90b30c1a181c7cd90ff25662614a4c909306a2005400e845102a60e746cf41d1811607440554351896a12cc1a2947102c107461a681b303a24d646ac834b1aaa0c5c5a741d183a22f5417dc659092a13245ca83291db23a1c40a874927ba04ec777845705ba4754a4c8e2a83a319c432c8c69092a246406e8f9b216605840e885e700f22614a1d8bbd163a1e7c143831703b634dc8f18d4283a324643388659092a42cc0b085e700f216842c293bf0f3e2ef20b0d2b301ff47bc85940ab81162b5a054c60d0049022e054808b0156194407f842f086a20fc28582fa81ff03fc0e8816085f73d8c90080470ca221e4267849906aa3fc434786910ce641fc15f8fda83a33d8c90080470276194443c849907123fc434786910ce619bc16e907f057e1a6c35491c90a3e0744195890282c3119c07f82fb10f2133c24c816106a10d569008f630ca201e41f786cb0d920afc3548f011cf90d467b19201008e0de409d84670ca221e424c835507123fc4347869105ba41fc15f83510d5247243cd8f010f0a259a1aacf630286480402384670ca221e424c8327126a0d541c4c6b9093a04c21aacff10d1e1a44240907f0976428a0b0c28b12fa058217dc879099e12644f2886702c24d047b19201008e04ec32889d301ba0fb499482dd0bde1a444ed84171fe105867b19201008e19441a682fb1fe21a3c34886730cde0bb4a50816085f748043288079093a0fbca3786c90faa416a055c0a9011602ac17d846707122f8c5cd832b0d4610d421783548713119c4f18be317361964195838901ba0a2c99485ef082e2f3217dc08b015202ac23382fb071e108c2fd47038c72418a2fdc435085e17ec34e870306560d52381c42f17262e4405a865920c517ee2648b9d02d610d421786591cca4aa4862813b028a3fc434882dd16723aaa1c7c467015617ec06e8f33075a2e44a5484990cb23974954813b028a050c1bc838e875b0cac9e992e6871f0e3c32c84c91626240c5c88b4505da428477681cf21064bec5c7855d091a0eb43da87bd1d1e1e8c381874727664cdc7fc45fb8cb2399409d8145173a206c3a288471d1e1e6c39f8f0319121a8426486c301ba16f4145838f06b22d5c5e28b2505ba073c7769083237e2ee217dc08b08ce02a417d84230bf50d5632c83548bf710bc26489e50d3a274c9a093d3273227644ed816b109a42a4231900885f7022c23380a91a2227944e9934101ba206c95b82fa88cf19c41a4943f0cb2416c304917911a5066605880dc815702aca5481730cb239940a2814308ce)) (q (ReplayFast.packedGroup 6 0x12449c2430f85c6159c69d938283a3197c8cf84cb0922137c352912d1da6385c19185e1210a38c40ca86e883330d2420241698692180c8c58cc5243101a626584df097a0f5418782b306150056034816903320e54211835103a200545e08bcb016a197c831439586a20e540e8801517822f845cc80dd098e02d49c7816b051634fa034c19903a205a42488e8d021200541a68069075a06ba1f0c65f225a0fbc954435183a206641ca835102d210bc00a8be1173203749c786a305163a142f7841717950d460b480150922105c012834d06a20eb64948408872b16d41d681990d7207440b4801517822f8426380b51f6e1ae40b4801515b64dcc0b281311a7e0e5494d43cda01a0f821d6c1990d5605a42488e171f360d148778dfb0c1a181c1f487da833300545ef801502d207441d683cd178206645cc80b5084635bc3818bca833313240cc8bc0879b00545ef801502d20f341d682b5068607445e08be1016a4e2c2118bcb0952418c5a985b7251d0ad60b984cb09be1ac40b384bd0b660f548fe82b385660ad473245d58cc24e6a2e3c31722450fb61a1817309961ac487b947107d90eb600a8bdf0b6a00545cc81691f9e005442d81d102d24f4c3cd892d12520424265849105164ecc9c18359075a2d4c1938b2105ba2f8410b81cf2106168420245b5879a00540b483430b6a03745a985c58ba60c5c12093a9251e097415b8e648b6b00540e8828b26622d4a1f6c34302e6132c24884df0d6212f410b83d1201a428c0a183ae879b05a40e88109069a040a194ceb7273107460e88015065227821d7c2a102710ca67c4816881eb03e49e380f483a30ca40e8816886530ca42e28169069a4fd41a3813b075e00545e08f8b17c10ca62e2801513c205a400a80dd0bf613241948425079a10345f043cd87da2c32194c5fb01ba0f340b484250b6a0ebc1a284c902d2132c248801512522f042de83c906522d4c3a48317275640546e282a301b64f5c8f78dfe8b8b00542e289e0879b17ec0b48015075e0f345cc459d857e16722e2c43102d116d600a8bca842f051410b459d858239922a8cdef117914263818d6e896302d42638f2b0f361e8474787c91bc205ea206c4c92852061c75343ed95fa469457f43cda7a61d2476c43cb9c364e621cec3171cd5092635a8248873313241cc4249849216d21ccce8f1d5a3d7c74843519d1a10c40d743478cbe4aa49fa8145099e44b463090c282d30e741a38015073218440b4937106a2130c2448fb1118622fc571840d1b6e435c49093ff050a04ec58582dd26ea0ea455b439d802a05a41ce83471f622b6a1cec169068e00541cc861112e225bc581814b065a43043a888550b3a3134269865f213e17445c0416982d20fb21a3c169068e0f2c1a887b90fd23a3c2618015069a0e747708be102764e3c77182dd1d420ea45a943cb868e2224355817309a60d34951834308f205440a794710cbe3d340a28454868f05a400a8351079a00541cc834d254611fc1f48067068e2f7a033c5090a36019a1a3c351069a4a8c0a7815108f20f2c0db88d907d21ee43f48ead098646549d880fd068e42821e5c34d002a4d7a049c09307b6429a0b4c351096205a42a8839906a205a4301834d06923f642fd85c50baa0c1c11b85c7036e355c63286a1002a1ee43f483cb13c117ee00a8bde8bab05ac35085c505f9171e30194d08b8b3cc43c5416982d60bcc1a884c3002a0e641a683271d46180c7ec8bdf0f721fa47478ead1d8618e41c786ed097605a46a34551802a3ebc56d44b1802a12c45cc44dd9dee1bb2258c351098600543dc87e91d1e438c5a9447395b6437c5cc437786ea0ddc84e440986924792202cc8b0df50fa600a89288753197c608439986a200541d4839928e63eba1ccc399075f005456d43a9869a0e640d993ad002a2d4a1ccc39907520ebc1a887b90fe61e8c00a839d17c2278485f80dc875f0d341d48399036e0d0c8c280db020a0d4406e87b90fce3adc3e6801517c210245e543a9869a0e640db83510dc248f43dc87e91d1e130c00a8eb117310e661a88399002a0ebc95a810907d21ee43f58c890fd23a3c3f38eb70f0e122432f84c3002a0fb4202832b1dc22b6435193ff02760b740ab86db0db20fe47ee85d50c2e11ac1bc832307522db2202d2b517310fb600a8be087d331542068c02875f00541a6835107320ebc1e6c39d17c224ac49390d717bd0ebe496935e87330d4407c8399069a0054370839d0cbe0d2426180dd0f721fa43f98e8f0f463b841c7938302760c543758b2107f22f2c2f38bb528062f0460c8b52873b00545cc43998692130c00a834d0dc248645cc80dd12522f7c30686090c0e3ca43dc87db17821fa433084d1070e317a1c7c47709021d1c6a64351802a2f4a194c5bd0f823ab41ef936125b10bee07c8349034212d407a41d1869a3ef20b0c32707d9022e0a3815a802b005404586591cca051495484cb09320d348cf8c61035e10c4095812d1fe2361c861869105da0afc13291f8803b4aa42128437086220fc8618ff10a0614147d540158116005400e834d03660d3495a8fcd2339054e1d78550803b022c00a801d079a054c0b08f6302763ec459282df22e505860b080dd155a1ee414382df1d7505867b1813b0286051424a806909a6130c3298c69064e494c3558319213e) (q (ReplayFast.packedGroup 6 0x45a419381471626018c5d94161803a0054171806927ea051409d865f10f2074441f850b02c20f8400a86d9003a17ec33382e3030d07461f080150db200742fd866705c610c40c3cb8f177e274a00ec01505c601a41a6801d068e061c7438ade830f01a41f0801d069a0d1c00a848f05c64fd409d8ae7257e42c200ec6d900d24fd40a2865f0d5207440c381a90039061e03486a903a2061c5e283e10db2279400a82e3230e2e720c3c0690d52074432f8eed08621b6400a82e313ca061c5dc43e1a56a01a20b0c1a902c23bf21a3c3e1068d07461f081d08db30374354c0690d72197c94c81308bef15342fb420180660802347c657130919562908e088c830d34750461385921cd21bacf670029019e1ba80668c13009c6e8460787ba3812300c6b31e8917fe08d874e8bf7512400a45df8a4e410a2e2c043207d16d63fa80148b67122ca5945098ca2519225ed2ad277912c617492f489531b7400a44679c921b2a206c5491c050fb687e801487d3323c64d810f19010936265849104ca097404f93a680d301a48cf40ff81424e9a034c015049a03fc034944917350f5673b82cd1dd903fe034801505c609341a88add035201a407f834307aa04c2126c069049a2f8a1eac5c507a901a612680ff002a01a41f483ed081a512456643ed802a2e749a48ade87d306a41f4801508460b8c24786dd0c7251244e98b93085e2e4405a906287d3108c1f48bc5173a27941ca8bce87d30054171848f09962e749e9885b10561ed439889e5177201bc4918f2e872b02d4284406981fe0d340348fbc81ef4ea418b8241054203dc1404069802a03fc24782e302e60e5434e86dd289618e419392a91cca0dcc09d8143028a10bc2118069096e12840b980152142428c0a3900d2526092c7058731015a0e621cac1a901fe09341ca8b5707ab0d0c0b9842300d21acc01284cb09224ea418b8241038e0a842ff80fd21424e9c7e2825a872b03fc12683430b8a2d5a1a8c015091e0594820832d0c7251dc76d430f821a3262126c0ff069a3ef4211802502d2180c1a48d6c830f005426584911ee503fe07f80dc82eb16849a140ff82ea03fc0c3824d061e005417194491d0e2f1458791870352284a187c24d002a0b8c265849117ee301418784b113dd0c3e00a81a9086e2b9499d8bf2849b005417184cb092210c42148417049a512461e8f73142509364f78bf9180a45f45f94187802a061c1ea824d28924d2456f81a913c909361ea83ed002a0b8c9298d5b1599061e00a84310852105c0c3944927a62f3c3da89e51ea62ee20c3c01505c6061c14583951739061e4f889e9049a27aa0bac0dd002a05d41718187061e461c795879d0f8a3c0c1a8856517862edc73b8eed0276527a187c18701fe2e6a0c3c01505c605d414580ff1d6a0d643cd93d317220054171817505160d643ce83510aca1e6c9e980ff061e2e3a0bac0dd02ea061c0d489e3002a03fc0ba818703520b8c26489d302d61a849cc93d30f360d644ec914510820d442b2861713ae215c20e89da830f005407f83e9069a06bc00a82e301fe13240c3816b0d424d249cc93d30f360d64569914510820d442b2861715a2215c2108ad4830f005417184cb09222b340b2814b1d123b7c4818907064e04ec6c7840482eb03740ba81a913c603fc0ba81a9061e275c00a82e30aca0d4439f83ed1ace061c40d43ed8352274a0bac17501fe00541f4cb9b26922b720bac0ff069a06bc00a830f02ea4f8c5684175802a0b8c26483d70aca0d443a5873f02ea106c5668165202a05fc0c089051202119a187c01505c60f5c73b83811dda04ec167836d059a0c3c6d9806b1af50d463e29129030e1a0a0bac8410e7e452207fc17501fe03741f48351002a124426582e309622f0a1f4c35101ba0f56264828b01622f141cac0150cce132417183591f0a1e6c3ce8ead0f8a501c30992d286a303741a8801508520b8c89d8bbf176d0d4606e828b002a124420b842909960b8c1ac87990f3a3adc9c28bb920ba2eba0bac0ff02ea278c1a680ff02ea06bc1ea80dd083a137c24884cb02e60d4418684cb09220054171848f072a1b7431c8e651c0e16841f48dc51b8616f42b28a0087d30c5c15f893b1b790f5606e834d002a03fc0ba81af06a2110426f8491099605cc18682e3091e0e5436e863925520ed48ed83ad9b4e37141cec6191b850e565e285bd1b8a0c5c4e843518baa00540b984cb09be0b8c1a883ef0bbe0db418b8db886a3005417189bf062e0d446dc83f106d90d4618b8db904ca0b0c1628e64849b0d440bc4175899612440d48431086e1094092812b1b0e093409884cb0922361c1268175158e10345c44175899612446c3824d0bc605d2126c4cb09220e720bac24d099612446c384df002a19ec9c481750b42163c2aa854f04fe36a4141424d802a0b8c0b2840d02963b7c5e2813b0b7a39946de82c11b8905d656980150cf616f49138dd281ff0d3407f81af07da0ad207fc4cb092210c407f892f12622d5418b93ab04820d1415082a301ee0a048f793d7292d03fe1a286b1084a01a40ba84b902c60094264801509961244171848f072a052c76f813b1cca363c31c864d09423e6c3588ec901fe147c331824d292645da1cac02501ba06a42658491115a2b4c2de8abb062e090407b8dc505024f5c90243518996) (ReplayFast.packedGroup 6 0x4e62234c74d0bde4334846846f0fa62144828409381263662201c569193d0ff61fe89b500e627ca1fec06f00da2caa1f6c46523410f8609d93ba875702b487643a1867a113a1c7c28901b90dd68158f1680c7159424586670f5a05e41c880631912043c1d5416f800e2e320aec1ab1aa904fe0d5919e803b0cf477f8105233500565d58007827e0054171800702ba3af41f683270276134c00e86a50cbe3c9a00ec015027e052c0ae85b50fd63c0c3ae82e30fe61e8c1ac816509861fa4747818102220d3400e818503660e847d889e4800f005409f801d069a06140d9829b000e2d5209fc13f000e2aea09fc007002a0b8c0b7813f02ba130c2da87e90fd63a3c1ba8fd901ba2d14770813b0dc60fe45a4437582de001c1ba85fb16ad0dd60038b44827f05bc09f815d002a001c5aa8b451d8a18e43ea416f803a0d34951816f02ba197c269873482df0d3400e92a309021fbc09fc15d000e005417185b50fe61e8c1ac87e91d5a1f9c75b8b55027e2d5c06e8bdb207104fe003813f16ad057600386d8827f00542da87eb0f8a1fa475687e71d6e199c36e855d25a5024e0f88d80800f057400a848f05c600749a48007098616d48fa87e90fd60c9c7478ee10276024c269813f0d4a3f7c06e86e30646197c1fc8f7108aa2b4423b8315087904fe0ae80070126134c00a848f05c647d419393490bf600741a68adf0646197c784878a8127001c261815d02d616d43f48e8f030202b47568015091e0b8c8fa832709ae4d2400e834d0126037409f816f0faa06cc56e88ad1162319c3509145080a1efc3618ad3070e0f1c201416f802a4d2431c86611d8a2b74498892f033104fe2da87e91d5a17ec00a82e317c645145e2885b09a246f45dc409382ba001c26185b50fd23a3c770813f027a005417187f30f460d640b581810fd63c0c3e28ead091e47d419387e709ae4d24179801d069a18440b783750faa06cc56e88ab115e1a8476286c307c218f42db92d3012615740568065022208544d28ab9025e073c9be877686eb180c6b6848f05c618e433087c90d061a1482789310aba198c3ae86ed00ca085477b8b2303d21dda0b7c61102ba001c00a82e30b6a130c0b587e91d1e060405687eb0f8a3ab43f38787091e47d419384d7269217ec179801d069a1aa456f8be3127224d449989370c721a843cc838f0d860f842db92d32562157431b88f90c56076c2f386050a8e2f3c1c388571789001e00e815d002a4d240038ad70bf62f5c48c891d0811053e0a7816f1a99001e0ae816b003a00541a6861b17aa1bec48e8919122e246c264834906ea03740cc80070a06141c33089dd01f248643068bc708d2051c2328d4d095e12d425c8bbd019648ac1fe44698692007400a834d1dbe1e1409d84539a9a11e424093df08a90dd600a815d003a2f5426486fb0c360b8c1a6860308a6359c31c837502763b84894873e88a7057430d8603002a00745ea86fb06921a842648919123a05ac1a68453028e11a42328d4d097212ec0b786ed08fa1e7c31c8375071e051439d925b21421e5c0db841308662f1c1e48bbc8f3f00541718fef1e96413a229c55d02ba186c3018015003a2f5437d83491232247424782e308a618e43308fef108a21044238e710f8a1e8c3ae868506b2019410a8663163a1bb48db87768127057c232814d0d3e024c3df43e18c763ab41f086c28eef073c118461b8bf6186a0aec15d0eee057400a848f05c600741a6879f0b6a1fac3e287a11736240c75e83270f921f540d9829b15991f5600a82e31d7a0c9c2da87e91d1e130c00e834d0f320e3c37347c98c72193433086851e7a47bc33192e28f4316d43f587c5002a09043f783450d6211dc331939d0c720c5c18585b50fd23a3c26187468f3f0d345ca86e10df51e6600e834d096612ec3c5c7351a991e1600a84b502c612ec7b08ede88a70d2400e8015069a180c1ba813b028a050c76f90a102c60a040d2824320190dd61a483751a9a11e4240887308a90dd625a84bb262611520aec015091e0b8c0ae84530b6a1fac3e292b5173a4e9486e8acd0c720c8c7848323002a0b8c2da87eb0f8a123c86e86390cce4b4c3f38eb7003a0d3426987351a9a0c9c1ba8cfd2052185c34d80dd0ba23d4239ac01505c611e40a384a9a2261152229c015003a2f5c5ca94511d5e2b5a0aec01505c6057426185b50fce1fa43f587f31d6e3ab43e287a308a62e6c5ce83590e6a199c969445382ba00741a68317197e0054171801d069a4a8c1a18479028e4ea49bf88170276114c22a8373055e37948fb415d802a123c171801d069a2f545eb891d12322e5437d84a9254618e423c8de5036e05723bbc6a506463cb23a7c06500f601dc0af8efd028e3faa37dc34d03661bea39ac55d280e40e42db86190bce18ac06e472f9e520372390c34d21551c0e8f782808df74f1456b46dda222005236cc01d169d1aa600a8b9d1d8a2f8a30dc01d17ad142e898861a87c3118c334869f1e6d0d5e0a2835189a22d921a3cde72399074613a822e830f199c5df40638aca018a0b0d2f70b9a01a60f48bc880c717bc30f88190f9a3adc70a401d802a0b8c00e85fb06a20f8456683e10996124403493f502761b6400e85fb0cbe11441bc8143028a21e40b08eed086e005417189031722274c3c290a10f3620ac39883572342)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x304389870f0e2e388c38c86ff22a625fc6e18dc70c4e10f41ff840f1a46013404780ea875b085408892111b3a008c1d18525248201144028d990e16503c1a3c2691a4508e60f88dc3031349846cc41618a7a41e2052c34719fe05840528239148902960b08cff014a06245228cc7004604244444161814a10ec3d68161014a0eb467f86b3824e35521d6c16104730294084823882c3058467f8347814a091e0958d5482c322643d640a594ae02944c680a501aa33fc0b08da7021a355469184f509e601543d68435203d02961a38435068e184405281611b4e062417983ad19fe481c01b91fb1a4603440f782470ed236721a3c0a5132e05846d3818905e6266c41b8347104e36741d68cff240e09646918d81224e1dac3ab83b7078237044288dc2875b05840528239847206221a3c18905e609046ce823919fe481c01b91fb04b2348c86181ef1b02449c6e08e61037108e612080ad1112096c01792131b8102960b080a5086a0d1c6d380a5086a05840c480ad021a348c02a82411b3a098412d80910c4a00ec6e38085248607bc10d876b1b321d840f040a59b4e05840c482f30d660edc1e08dc11b86029467f9207006e348c0688013011a091c6ce82390ed61d5c3b0897b1b320eb412c8d8110a308240dc43ad9b86369c12e83ad12e6086c6dc8213146d02960b08da70d660edc6e083c11b86149420e8025073e06241798c77015a04341f38d551a4613cc02a82411b3a098412d8091047214fc01d89730ed639346dc88031c66084c92086ab014a371a359c161068e11041ff8da702c20624056810d1a4601546ea8dc70482367412d8091248600ec3b780850fc608a46e186171bd905866d38cc702c2035467f811113190586663889919fe058421a8cc7113233fc0b0839f1b4e062417986b3132e266c1208d9d106e09646c08207004e214469191b51b8206e49388753000a389c72b485192a249dc89348379b8a16f44cf84cf288d1ace0b0839f1b4e043c691809b236a03446e080411b0208ee103891082c3369c0c482f3047618440b08d23021e09046ce91271c4e1dc4148820703f6084410a8d811b3236e46e180411cf251820b0c23b1b4e108c012818901360344004800f0082041c6c0824122460d0c103825d0d660584428423b83120bcc22083ff047609046ce889f1a46026c068803f106d227e0269127012a50b211dcda703120bcc0878d23013646d46ea80d11b82371c0208d81040e06e43a98e27048208ec6ce4899998e369c0c481110046222617982411b3a024411c8e2d0171221e0568dc504ca0f742c0487987ba21ce1db8dc090d31dac42bce2306f91eb663687ac90a3262c0378a32906b1a2ca1d4827848206223ccc2711a451d76047810b017116067158dc087fb348c3f88d9886ab13c466342f59b8e36642cd8834831306243ae8a57104e35540d58da7086a1e640cd8dbf103e35540d58da7086a1e64082802503360bd4a58860306aa160431585cd14750d561aa83fc8f33348c3cc898e90930d2430192188f33043c08687988ebb062452b875d104f06a46aa475d9b4e35540d580dd0eba293a27ec4fd14fd207e52792c1149920662f78a5e8dcf12d425983490dcd1f56a138dc28dcf41c43734799998e0d1e7d08cfe831306241a38fbd14ad1ba65308a7b260e29fa31bc4b31f7d0ff604483fd198d0d5632082f11b710d1e0c4834706aa295c21d8a190dd218dc4c88a65029610d42118a6314ce0e44839930b156118de21d832f0c6e10d44c78a5125ca01bc3318cc725d20222374c9a1086a108c3744355868e06246398c751aaa295c0d68a1906aa10d421186e90f3229b45318a670296123c819479982961e62374ca8d14e22a5c542839125c10d564ce89a1260e26421a3c189263a062452b8423004a0d1c19f8da705ea0d9c1b181ad05ba0ba421a8f93198e0d5410382151b0214e46e14355931628d48398a32868f28a419f92f322ae0d8c331843505d2287c6978a14831306243748cbf068e1f541aa481394e229b4531944b095a3afa3eac347099e31843528ed30d9e14ec4098e9d212e190c0d7812b0faa4212409c4cf1bce370c409881914d64d245504819903229b42b28a6290334d2452d4813944e28a42b28a1e868f133c6308a1d1026133c769865114e629e41a38a7a90270d2c9318dbe8ffb06e46c047d587ce47ba374c18914ae1ba4440888528851ba637487c88fa72a842f78a928f9328640a58a5f149a1e667f28a5a85eb10140e381c505ea221a3aec28b131d1ba68ec81888dcb1d74612418994321e6452b8a5d01ba294c526814b0b7a371437284c518e631dc0b69145095e20ec70d927503120c9c06d87c90dd212cc25d86af1c66520429f853d1b8636046e085670aca2442374c6e90c1a29523e4cf4715251eb62f1878b1b891e86536914522123b62372c67109321b923cfc4c5280d1e663cc8a5d14a6131452f94071076286482a8a4c8f33037452e85bd14a51e2e52390cb02611d363a68b548f0b2a749c08a868eef38b4921475d9aba304a3a6cb7f0b7a2dca165c2cb05923a6a39ac007098e132460b46fba0162ea21bac06f091a322478183748dc707ec6b846dd800e2c5236cd307172907ce12181f305011aa66dc8637a30236fa30dc007175117ee2b28f828b6b02c45f34547a0aa) (ReplayFast.packedGroup 6 0x1c543f185311bda04241ff843e87fb096409480d4875b078c0de80b924e6096467f8d631b8200bc05284e712560f0408483fc84771c4c3ab8238837b36046d380b903c6029427381bd19fe00b411d839f0782370c29389028477360405280b903c606f467f802d1b4e139c6b48dc1047220dc3ac87550c2218a438a87731b8639641048d2302463554147834d036d0726013913d0c1102e66638da7047633fc088802303920eb41cf80b91b8608543ae8cc71b4e072411d8cff004604441d680b91b8608541cf898d0222008c0f180a509ce0954298891b1b3a1c3c69180911c4e236442840b9873e33fc0f18629076a357c6e08d9d012202e4389870f1c46389c90484fb06f90eb66638da7047633fc088802303c6072429f8e2b1b820ff46e194270a4a22c43898531104e371c30b83ac8a63095405c80911b390ff667f81e3014a139c3148d5f087a367404880b90e1e389c9218dc71c9e103c0f7821d07f908ee0e481e304b2091c06a41c9998e08ec0e4839f0212369c6c08207004e14c467f88ab1b820ed46e185270bbe22c43ac8713123114c66d38d81040e009c08f8d2312a21c1c3aa85310c12370a298cda71b02081c2e281b91b81072605284e703c608ec2988cff198e369c6c08207004e1acc0e445318212331c0b0811f1a4614c43b58dc28a6301340b08dc11b4e360410386290a6210f412b83ff037236743a9809524dd08ee6638da71b02078c05284e7047633fc088898d0ab20e7c4558dc1073e0ed42fb4559814a265c25f81e30b6e139c4ca84851de6111c3f486290ba21f047568dc3133e0e8c425423b998e078c0528559073e36046d384e7047617de6e185f70c1115660f180a5198e139c11d85591b850d1e1da8e2a83c70d1c0f18805198d160631387ac83c70d1c08481e319fe37146d387210b020e7c4568dc1076a370c10a875d8c0a246c691458183c633fc6e287690b011c8667f80231b8a369c6c08207242e1ace3ac87150eba348c302c1251aa90d1e1a38cc71b4e078c67f8dc5014a139c3598265242637043d78605088d1ace1a38cc703c633fc6e28da7014a139c4c68a41021a0f7443c8d231b82111c21f8d6323590d1e0f18cff1b8a369c0118111132e26341ee888704c237041cf83b51b8618642908215008a266c6cc826b0c55078e1a386b3068e00dc6d38dc5014a139c06a80d1013e097417a81e2868f37146d38cc7068e47c46ce8041048e029427380d1011a026c691810f009a49243b68e270e3a1dc407580e907fe061422186110e420a4a1a3c247198e37146d38d81040e19e43ad87e10eb21c2c01380a509ce035412e809f01a2010c1a38dc71266370c30c942712c22544457493584ee348a499c62712aa111c691839f12a10d1e66382070cf21d543b987531c6e18541a348018a4e152c4b087ff100238dc3aa81e5000233aa496d243000633aa0decd811b4e00dc27381291256370c104892d262236740de8dc70c4a421422385e3239224461cf8910925b139c094892b1b86082412b8d9d037a371c3128447073e0edc488c9111b8106f64958dc30a4e0824496839f076e49046e088010eaa06f2496c92b1b86185c104843f1ad20ffc6e08ded272e06f2495c6292281200e6638dc1284e200a413c6252109200e014852512a245ac920476b9b02331c0268da7040e3704a1392708a6336046d385330c5217142f090851b8216ac6e385311b3a39a495d45f78a4e081c01387590eb61c2c3f089512482348c46c8dc68ab336042938cc71b4e081c22386251b8e05846e09427248220043aa81b8847736046d385c51b82139c3148447073e08ea17ac1ef006e31dc09493771b3a0bd46e181fd1b3201641dfcfa9010a0efc2ac42f58b3e04a41e08929088e10fc96580590c22189c1ff8d231b32371c92494690bed078e27380d39b4e00dc6e281292426370429593771b3a0bd41cf83c101a6370c69186192492078c3b58e271b32200c3b8805924820a3c4b98dc704ea0d3a17ac1291b8a111c21f83ff104e348c9c68611045224a4313805905e924a601b812924d5034e6e28dc30a42369c30c80410136047c06982531b3a167c4948d9904ee371c31592410a92110c3ff83ff1fc124a62a5856f0fc21d92491c11f235e111a490c041088e18446cd93771b390d1e9258d99068e043c148491b80461d74788895092331c2c05c88bf800a01d242bcd9d0122215c691812311b2371c434924290af14940178e5910ae1c4a3d7c39f10f214ac30388ad0f5e230c086880f0122348c45f8d9c922f371c3cc8d9c9207177c10487590eb61c543f08e592482348c6e3812311b318948b348c3805e51ac1b748bf878209c46e186551b8d22c610a88030e12490403a89511b8e013c457ccaf1a4522b601783dd0c0e389406048ab99fe369c088802f1b02081c0dc92710eb2001492748a184e2371a44fc08f12f6014c4a348998246021211ccd810372177c11c4889900a111a428d2431b8d20de67f802f1b4e02942738d81106e1d6438a8e592406348a41bc1b90bbe07bc0f88dc31b3214cc78f46059b8a14ac6d3802f014a139c21f88271a46396438b86ff12fe18146e34827807601548d68229010920160968d548f5b153c1148f42830733fc0118da7022236041038531030603023b4c02302220294273852b07ba)) (q (ReplayFast.packedGroup 6 0x2c443088035000e371c1e094411a460154965803b04c9191630883010c4e371a2e0cda703e207ec0fc8d81198e36e401d85390b8117de1e184568b8331dc1e08595100a231c7d48552808b00a402245ad9c5e13c22c0c04f0719158629c8e388a2f167c3b243fd8922361a1f9c21b043217021f8c33f26b50fae3068025038a09bc87043bf8c8a39ea060c4e50ac102f680681a4800702f400180c0871b008c03a434f821e044466d43019c5e492a136c5550d1a20d211dc059006e04a41df4239873e1102000c2391012203471b875703721adc6cb8001246108e62969432817f0e7c1c640b987ae0fc43af8dc0814b0e7c7118607076a3702046c3c11f2502169308cc6806b00d411c853f017200ec05283f719fe0fbc6e0802f1b4e0f5c0468dc70c4a16942978dc30a4a08ec6ce8091017e230c389839f0ec202146cc897b1a46048c82f40858076070402c821b0aae021413a841b0fb508ee05c8239011a371c2978dc3006a14fc01d80a507ee33fc1f78dc1005e369c12a827103ba348c10d8e5912f23662046c035047214fc05c803b014a0fdc67f83ef1b8200bc1f983eb1b4e0f5c63b823b1b3a16aca1b82551b86077430b81ef044a0d3c180824f04da0234691810d102108ee0488777017d08e601a80a507ee33fc1f78dc10172369c11d82391b8e00d405283f719fe0fbc6e0802f1b4e0f5c72c80bf1a4602441fe4239806a02941fb8d8119fe0fbc6e0802f0172369c1eb82390ea61d6471b87151cb202fc6918005012236741348d9903e248c21fec2711b3907862ff8d22806b371428b8dc30a42369c30c8035017202941eb808119fe07846e383fd1b3207f42a583f51b3a09c46918559821a48320f0cdc5014a02e401a8517010233fc2ac8da71b860f5c32a8809101e38dc38a85811b3207f40f04581807602941eb8059043601540428d230212023c05e45598172369c3d78872810337146e183d7010214846d3861907ae0ff46cc81fd0a960fd46ce82530a620894588453184a609bc1a743fd80b2086c93640819b8a370c6d38dc7010236640fe865507fa2022040c1290076016410d80808a2f00d405c852f1b8e37146d386150a2e33fc05c8035045214e401d80a507ae0f042988d990a9a0154691808f021a482c05e81f90e2e36e437f82c5286614a46e4405580aa2262298c3c100b2155404284330b25145e05c80350a2e14be1e085808a2f00d405c927304a608a405c9251125113fe6ce83f58b3e445c3b240359b8a369c6c080a507ae00d467f83f51b3213fc6e186190412486c2cd859f1b8e09ac6ce43f5805a369c29680a507ae07c435b87530eb21d6c71387150dfe4ebc1fa44ffa4c202e21face592866245a01acdc51b4e360429680b9014a0f5c01b83f10252370401a81df1b86186410486b70dbe1d4c3ad839f1c6e1bfc32a85bf1b8e167c6ce82711a4625ec6cc80590105077e6c080351b8a369c29681bd1b3207c435b87530eb638dc71386ff2866371c0ef8d9d24ba001491a41df84e248ec69141bd80b2088c49440b9837a02e466381df1b4d0eb613a87da83bf02941eb83ef07ee370467f802902220304389870f0ec2388c71391531b860eb46cc804f03f6492c6e381df1b3a482427f81e4875b18a41fb8cff07de37040e083d70aaa08744a98e6f073e10541b7802509f614bc9048dc91b3a16ac76341bd8172331c6d380a507ae37140de8cff0046044406087130e1e1c5c3b08e270dfe4ebc1d68d9c859f0b141678db902ae34aa1d6c3d703c6371c0efc2711a4601341358d9903f6077a0f1d4332496195429585291b32370c6e08dc90aaa08741da8659228506f66e280b9198e369c05283d707e2370429581bd03c6370c30c8215284e25b48a941e39b4e37140c18dc724aa3eb40f7821d1b32013c0f18d9d069e09e4691851724910d3e6d3834f06c62d1a0f1c09f0b62093c137945b069e2d1a0dec0a507e2370429580b9198e369c1eb82531b3a167c0de8dc30c321eac8a941bd817202940658da7198e060c6e383f50a72189c0de899b03c607bc1088287104a36e4175899283c702e40e7898a837b153c31380b90a72331c0e08da7014a31dc0878d551a46103c0de84290362066c0c985ad0fb506f66d380b9198e043c691854f0c4e14e42c9822700de2a04145827906c629ca0c1c3f11b8214ac1eb94331012203471b8e271c46492c8a98d991b86087492a82531b3a49246ca8d228173331c05283d701720fdc0c183ef1b8102e605283d71b4e37146c0852d198e009c10386b70eb61bfca198dc70ea6389c71b81bd1a46013492480b91b3906f66c08da7198e081c01386b70ea638dc13b8d99009e077a05cc26b03be3662052c3ad1b8602e40de803b03c614fc6d392131b821494298839f014a209c0ee8dc703de086c30b85490ade36643ff83fd9c6e0782052c531073e02e40de92131b82078c1fe8cff005e0eb46e185251b4e0294273825510ad14c605c880503c606f429f8531104e371c6d380b90076077410d8d99075a370c30b822503de0ff467f80a509ce10fc1ff85592422227c6ce8d23281a09b41a789928ab302e40de803b03c60ff467f8da7021a417c691453181720294273888903c602e40de83fd19fe09546ce80912426370401783ad1b86029427386110c4a371c921876d0ede) (q (ReplayFast.packedGroup 6 0x1c5a382611b4e36746e28c7318ea00046e380411b720b143658dc90136308c61584c30d76038408482930ee2389c9218099012e1e5c3f387b88137371c1308da71b8a31dc31585550a7208ec663926704da060c15c9160808300d40038da7000201045988213042201160428dc28083371c0208da71b8a000431581bd198e08440c18d9b048e46cc6914023806a001c12e8b46800301140f780351b8a366400380011b4e008c04d8cff019e370c30c80b91a46035c10080a4819f369c67f81ef019e348c06b82272819035e6e28da719fe00d40038d81242e09c43aa8dc70ee6185414740cf806a001c0f785708137369c01a80071b3237140f7809b1b86186406b8d2303be033c08d827106aa331a0efcdc31b3207bc6c08231023600dc400839f20bd035e01a80070171026e04f8da71b8a07bc04d86151b8e09c469180d7044e14c206bcda70b8a370401a80071b0206e43aa87731aaa0a34095810f198e257c0ef409b9b4e07bc1128d2304a6331c115940c8047369c01a80071b8a01140f78d9d0b3e008c67f80912412487c9078e271b0204443b88cc7051e08a41ce40239b3a369c01a80071b32371402281ef0136370c2a585210c32008c05c83f5198e463c691409b813609746cc8da7000200d40038dc5008a07bc1148227198e0d8c1b782971a4609e46e3409b9b4e00d40038d991b8a01140f7809b1b86186401180b903c2331a04dcd9d1b4e36646e2804501ae184430a8dc70b8a370411e8d230136047c2079045231108f66ce81ef06de1fc4663875304521ff206bc59f006a001c0f7828f044a1dd43b887731a461d5c3b08e270fca17fc04d823d198e001433c81e51b021ec402083d701ad00066cc8dc5008a07bc0008dc30a96369c30c8035000e1caa052c5591a4600d40038cc706022282011cdc51b4e186401a80070b59000601a80071b8a01140f780a50b1a369c00086151b8e0b3c67f8b4704ca09841148271198e348c1a78023051a1dcc3888d7d07ae221a167cdc51b4e000430a8dc7008a02942c685850af6162c0f782cf0452331c1dd836f1a46047c88143bb819e47c42d8841b07d6183a1b7cda7006a001c6e28d9d0b3e13fa000cda7008a02942c2858b006a001c6cc81ef129625240008b4704ca09841148227198e0c046e385b121263c041df40a5806a001c02281ef1b4e0dbc67f8b4704ca08a46638111014a1dd414640a5806a001c6d38d991b8a0dbc67f804503de2d1c1328229198e0a5c6e3854f044e02943138af886df369c01a80071b32371402281ef0002184430a8dc70a9e17146e0852b059e08a41138cc715f2013c014839f06de00a4087896312a10b3e2e28dc11b4e00d4003804503de36040dc87550ee60a346aa8109036d00066cc80010452331c0278da7006a001c0f78781051d00066e28d991b4e08946918035000e07bc6c08b4704ba094c663920707ae09c46e385c50001094e01a8007052e2282112c035000e07bc02982251b0208a4663810f0f020a52112c035000e14b414787750ee61d5c3b087e5243a06e491b8cc71b821ec41eb8d6284030894a0641fd824e45920ddc7f11c81033e04f8253019d0366352916e81a70e7c22340559336001c4fc40459b8a36646d380450402370c30c81fd01b206ec01d8b1101a633fc13085591a4609c402a8dc7073e21e420640d39b4e370c0fe804501b2034c0ddcda703fa371430c8035000e3604588826510020a3c1cf877525961d844bd8d2281b3369c0fe8dc50c3200d4003854b198e036458882971b8e06ec67f8261022248343cc41bb83fa2c440278dc50c32235c290854b0376094c1678d9d0d9637242cf8765167e41ac71e40d99b8a369c30c80d8840336640228da71b8a0eec663820101ba18542978dc684030eec6638da7008a08045888265078204a42e291fb1b820f5c0ef43bb808a00d46d382011b8a001c1dd82971b8e15841cf83b51b82145c67f81110b021c343034517800e080414b8dc70ac20ed46e080290a560e7c0278b1104a636742cf84ff06df348c207811f08860f5c1b792330f4d13fe0879220877737146d3803504022c440038d8104ba19e43a987551c6e1dcc9258dc704e2491469143559b8e0a5e30a8300840307c40fd81f91b02331c6dc82c505860aac6e48d2b1b5e18b414b867b09fe0e7c1dd82011b810a5e2cb83bb0bed01166d38dc50c22011433d85171b8618ac2a5852103fa3e7c2b68d230ffe38dc7138355052e09c40698d9d275e33fa28bcda7006a001c2c484ff0caa162432284ff98ee07c40fd81f91b02331c6dc803b0d1a1a2c043805b80ae016a022c6111b4e17046e1862b0a9607f4022829701a633fc588826104e2260c69140d38102034a14bcda703fa00d40038b1104ba09c469180b99c5e25ea022cda70b82370c0fe8dc50a42152c3088cc701b202e40848439086638ac6e09427008902e630885c11b86152c6d381fd01b2331c0278035000e02e467f8111052e1dd43b08fe28173369c6e181fd1b8a14842a5861101720e7c215856f23e21f8428b8d9c817301046d38dc303fa3714290854b0172348c85a892304a60f5c27f40b983fa02e449040d9998e37142908da7006a001c6c080270c122c4406c875b04ca043c3f08d230ade2324a1345c19b4e00d400385c10c8a195666386271b4e) (ReplayFast.packedGroup 6 0x149c04d8d9c814b060c13b8dc70c22049413480351372130c6ec87e90f823a3c6d380011b3a484467f818107ee22dc06a84ab1f8626da04cc085008218446d38cc7006a001c000810f0402371c04c82950eea1d5c0528dc3100608ec12a8e20810b01043088da7198e00d4003800103de081c10c8dc7010a04240888cff07ee232406a86291b82095c12c8dc30a4a367404d8d80810b011410380410c22331c04282471b85086610382770089081e0f780410c22369c0228cc7006a001c0008d23021e081c6e1821f1b8e200c1f782950eea1d5c38482191b02009c2ef895119fe0e7c0b0421987de0864715836b06c610e419e81b0843f348c6d3810f0442081e0f780010c46081c6e340419b4e01146638035000201046e182150466087c06d82770306371c30b8b3b047a26ec0888cff116e038446489111b0108f60d38ab502961224809421f8466369c66380411b8608540228035000e0004691810f043e371c30b8803052a1dd43ab809907de088e11e8000843f369c087804d042a00d4003855704d609d46ce8095043e369c01a8007000222dc04b8cff07fe088a119c001008a08cc6d38cc70082370c1278109022233fc1fb88c901c2124c844424f9b4e09dc6e38617048f369c10a8035000e09cc14a83630eea08643ab823a8467369c66380411b86085469182331b8e200c6d3810f042a00d40038617052a1dd43ab800107de026411ecd5f047718246c042339b4e331c691810f008208840224225811e088e7ff8e4681d7369c01a80071b3a025407587191c8108866d38dc3042a00d400383f3043f36043b386088083369c0228cc718ee00042aa8533008207bc1088591043709b46dc4041808a01046634085810a0112020c5550082348c02e8085844209cc1b140418082371c00085330aaa369c01a8007021e081c0428592840f08841b182670133369c01a8007245e3672020c00101320102022c0450c2236646638035000e369c0fd82070602371a103c0450403189400040a58c520002022c0451b32331c10080a51b8e15346d381fb009e00d4003800103ca04240888cff03bf0fdc0ef40a59b3201141008cc71b4e02946e1854b03f6013c01a8007000207940848111248e33fa0f2ce4303c9029605280008403331c6d381fb006a001c691810f040e370c1008dc71c86492a103cda7198e043c0fd8035000e390c4bd42018002348c6d38cc703c3393c0e1c10f03f600d4003808592c600a2022c001008a07bc6cc8cc70386370c118808503c1078e19386a883c3369c67f8111006a001c72184f08387369c00080a51b8e492c71b8771006a001c6d381c303de00040ef83f719fe044414641df8886041488241c383de042414640a58b4a103c2a780a50c1d00a61cf83b512a200a46e040459a46070c6cc8da7198e043c0008c5903de013c01a8007008a077c2a7858f073e0ed46e0802912c9077e6918d991b4e043c0278035000e00046e3827f0506492c9418327067e1d8c71b8cff0e3a1dc404780e901d60a547d785ef17ad070e6cc8da7198e043c0f780011b8608c40428cff0376156c6af83ef284d01166918cc71b4e043c0f78d9900020bbc11692ad04660d8c2bd8337037616ac12a824f0036011446a41bb806a001c0dd8d9c837b041421f418384e60d9a08dc4770bd9010693380170aaa39bc29985930936070c2d284e1008103861fb844681af155c0e1860d07590116022864f1c7d033e30682790fb502e661480071541029619f83f123ae478204bc5a5038214fc3ed4085a1ea22da022c64308cd00c62eb8e808047193c81240018002008c1358dc50002008c0188da71b8e185406e8dc51b4e371c30a8035000e18ac13492611a46331c08782930eea1dcc3b087e503c60f5c8f88347282d0106780943a8063008c000826b1b8a369c6e3861501ba37146d38dc70c2a00c40f78d81006a001c000862b0446331c72d8678806336046e28da7004600041358dc70c2a01045888265015a011459d80351b4e09ac6e38615000e0a3c3ba875700620f92022cdc51b4e14b41358dc70c2a00d40038044808301046c040458c5609a42e281bd1a463704663810f1ad501060208da6804737140008d9d004618440228da70c3218546e18dc70a5e08742b08277198e0e7c1da8d231b824924295802910d101160118035000e37140008d811b4e097430c8615168e370c6e380991622081c04240238002008c02281ef012e086c10c8cc706c60dbc1398d22812f01140f780231b8a367401a8007000236042968da70136025c6e340998442026204dc28f0eea1dc43ab8e271259025e04b821f013309d41b1409783de331c1b7893481031dd43ab92ba808b03746d380450046367401a80071b8a000404b8261013209dc69192491c4e1dc41478293021e331c3138080813309846d3862b013606f46dc8363198e09cc108836f1a45025e6d38dc50b3e00d40038e211b8214ac04b82771a464924378876f1c4e33fc37f87710b7e0a4c1eb810901a9025e7108dc11b8a18ac92a86f119fd01160008d811b4e09745888041840e08240224023800201040f78023043a086c663836f1a4609dc01a80070c562e9a020cd9d006a001c6e280010046369c5a38261008209dc69192491c4e1dc41478293021e331c297808181020bd2020c023006a)))) (q (q (ReplayFast.packedGroup 6 0x2c020c3c0eb030e467c21781ab0622279412c823b04e7151c4e9423b934e0ca44d6418781d610bc0c38183233e06ac06e917d063a2b2a0c3c42f0852467c0d58187233e06ac188831d04762dbc82e8eb727322d6211dc2731879061e61b8c3915ee1fec1888bf08207296c075810302ab1ae41908130820703ac0818155131e295477d8a1903070e4426c848f0296038c839906f206219f4238415581d610bc081848f08520d3c0c1899b133228244d085650722199c2f781790d3a417483b87c51912214c2518f2302aa1c9a0c1c13f0306288c54b87fb0622299a0c1c183062208ea0c1c56522fa41bc516410388520c7451f40eb882e03ac0c180071dd103ae5278103092200942178183099a10a4075899b133a217404189990aca0b8c1c8868902f210244d040eb885e060c01a842914a2124426682e301d61a9470b8f73004a225c0cc40eb8852294435c841105c603ac0c3917d06a5061e1718a91030e2a5a0c1c4170206060c13a85d5004a242c0cc4275882e00d42178025000e060c014916d04f209d442e85d5033109e6171848f04f201bc06e8f2b177e1594836879c84f3001c2148a508307105c0c18bad075a10bc0c1842905ea2ea4214836f077609e402a832913ed0eee06e83bb22fa2e8a1ddcbe518120ca6194885e875b060c4ba436f94e6264c53b917d14f10d5627e8a7885eb27f46178c2b183e45f46074183882e10bc0038429069e0d4c34e821b05ea0b8c00380eb1e82060a17ac007017229b44ce87d306560bd21a9c007150a2aa44d08a97154a3d4c17193b70f790d3e5518aa715562a0c4cf917d15290c064a78e1d1d290bd61458e8485df28b49a48a7083c3179c193828283771a7400381e103750b3e0e18a64857300d45d441f3a78e07cc0104297812e293a14ac007099216d2147c007149909fe4a18007112109e64f38007132109d64d48007131105d65748007143d020e4f980071329015e41780890106420c02b817484e72bec9838bf284db4d9c56489cd08d22dea12cc9ef260e26c2129cb75207a2732127c2e51751091e5cd8add260e2f8a11fc3d525520de45d5881b173e0dd439f423d8ad21edc3e8423b954a289c9838a6a84672aac515930714dd08961978a4c84474aa4110c235045a0ed42aa8e18843f45fc706401d8bce007210ec55120f507960f2821b862e025a0f2c2e3000e02940f2936b06a508660038a50840f001c0f28a4d000e263c9da8a1884032a248a28a6c83f70794003803505c63cac4c741e5800e29343cd8ead000e451452941e1903e001c4c7828b1d0a17bc20b8a548377001c1a6881f131e001c9d9879b0376294a0efc3790f823ab442541c38b7a1e7a0ddc5bd1d5a1e7a0dac00714a5060e5388a6314ce199c823411f800e297c17180071e822932075c007154a3d0453540d7800e26847a08990819f1cdc59640bb853602960038a188137001c4c74099800e297a04bc0071475008e003809514be001c34e8023289502561718007155628ac0a592da810326d439b89f2808b2abc3fd8b26806b001c52d4029800e2972011c32d143100060208cc70002369c01181090222043c67f80951a45008e0118da70082331c01a8007005201146cc82771b8e02046e182150c2e2cc2040c029004601146bf8d98808b01040118cc71b4e07ec0148035000e18144da40298046369c0208cc7006a001c0008d23009a02040148dc3042a2cc430b8dc70b4a09ac2ab80450a7e22dc06b8cff0c1e0ffc11240298046000429980810aaa164c7378c771a46369c66380290422086a014c0231b4e331c01a8007000200a404d870b116e1de47238cfe8103331c691804d1b4e00d40038d9903f602040528dc28103331c6d38d9903f6008c691800103c20262011cda70082331c0008023010204240888cff012b35541fb81b5020a110a040c0231b4e010401a8007010209dc6e380951b86185c30289f8812b008c0408269010208740118001008200d4003947d023e077a040c1ef1b4e331c6cc804f0102370c2a58035000e0792040ccc71b32013c0008c59004607bc6d38041006a001c04a80811b8d02562d2854f081e09c43078279019e025c437811f28f9008e0118dc31b4e331c691810f009a07bc0208035000e000405d8dc70c2e200c2a48c23052a0fbc3ba87710eae389c38c87df044636742d18095047e17d47e480e8817702ec6638d2304d6155c00085a51b4e043c02681ef008a14fc07583ff01ae183a05dc0231b86369c6638d23021e01340f78035000e3664052c54b03c9008e69181ef198e008c04c821d0137000402285ab0a66026c1fb82570bc1026e6c080271b4e043c0268035000e33fc0478e47044a1dd43b983ff0e121c440149259017502666d38d231b8e331c087804d006a001c6cc80818a9a0792011ccc71a4607bc0118d99043a09ac022cd811b4e043c01a80071b3a488414684fb0101008e6918da70a9e00042d28533198e043c02681ef008200d400381c30b1e01140e2809911a239b426a8023004a106c4384099806a001c000825704aa07941468cff1b0213e49aa8774808b369c0f781ba8083331c0008da70082011410a86291b8502161cf8594808b021402086111b4e01146638035000e000404c8d2304ee371c0528109022233fc1fb88b701aa18a46c082571b86) (ReplayFast.packedGroup 6 0x385c84285e11fea065471841fb8922197c1a941c3804607ec11081c3143a21f443d8d448387008c0c3849901d63bec446888b040219c40e183150881070e445888d0385088601181fb030e157424c8221043608ec5158a1b10fa21ec4c48201047a289a11dc023030e086c52e823b131e157452680dd047b0a2c310423ba962008a0fdc1fb0476287418e8a168477008c77d8a4e83f7297411081fb14b5088e31780dc83f7263c171848f03f6037421184350b3a03ac5288a5500de0e2466082cd11e107ee07581fa8443286407582b5004508066fb8e9705820aa477a41c38b06066208fc0eb020f0c745a540d78d4205ac3cb4095800e0dba040c6590102196406b40238046196404a80d7893203ac265859d1c0e16843484095804602062ce92a9076a1a4202ac2851f7501161878c8c8047008c7cb8045020e08ec011c0450046001c08380eb13f630546188055086e30348cf843b084a06a405c8c1d15e220e43eb875120f62d1c18d8bec80ab01140118007186203ac60a810713f630bc21b843b084a02e460e87cf1819011619480551f2e011402a8023000e03ac8cf84cb0596167421b843b025a082c0418b36808b01547cb80550046020400380eb233e132c165859d086e10ec0d4812d04162d1c18b804501074cbc11140818cce0154011800701d6305c8cf8437087610940d48c0f185609e404a823c80ab041c02a831d13a203ac0118055063a03541888107233e16740d58259072a477c2a389a280ab008c003810701d6137c39a89ff13ea27f4333849109960b2c2ce80d700aa1f0c0e189f7108210743e280830916159434086392552020402b822081af132c248869d0cce03ac4fa8423086a27dc04183c90722122c83b85e7010210d42ce84cb092203ac2f68e070c720b3437a928d0aba485204ac14b111d008e52d810700460c747cb898c8047025406b80eb233e06bc21284370876008c53a835514f229dc3808a7280471ae4011409581ae025418c811f0dd2287208fc2ef099e31841718f4114360cb44094095812a29f206bc107233e06a40d5899305c6035c18b898c820f0804083811f233e06ac0758311063a04c417a826d159242e426480b1170a108c5bd426d98822bf483d8bf48403041c08f919f06be06ac08480eb06220c7406a826d04020e6605a8395899603ac2488cf7075a34241668661251a338499c81571919080608480d5040233dc1d68d6f16b50806084928b23be4c1c5bb4107823e467c18f81ab01d6041c5538aa9151228a434e84c514920c4c536839502da1d249b18ead1526108c1008aa0820f047c8cf831f06be06ac08480eb06220c7406a823307320a5421a8423021203ac67b8cf5075a34241668ffd11e200240058c8d020e46aa1d6c6390cfe4aa4732917b1a050e6608491df14961fec50b4395835641ec514426d84da047a14ac5e30f16341210dc0eb14a5047e08f8ba904360c8c08f8b468437086c08f83ad052a29fc6198bef098e02c4616839526c90a5633383ad0436047c075829517564d742658b8d07760f2c03783e5073229e21f2c4c5091e15948a286f5108a39c43dd85b28797131453980b118150eee265935d08460eec0378a4f073302d46b783990f6a1cc42d943bb94e60e54604429597560a5421a841d0776364c8038a76877729e41ca8c1a852b298414a843517d50eb61b7811f823e00d21c4d2a91cca0de409d8738823f086c08f436f81d62e8210dc21b12e90d4e70b883e869f0c5c51d4329864631b2075c43101d50a5e53e934914dd09e654a8007183d09d66158007154508f657980071455061e338849911a60b0434b4103a4a64992075c4cd01d6126427b810306b6464c2178429082e009436381870852133424c84f703560c7c4c7823d091a464c20b8311134a4c6c8a5874b0cb232241f08691255220542ae837909920e941c88a06847b280c50289ab0a8e0c444f4418781d6040c0c3806f091a133424c84f70356464c18e8abb0296196495483e10d220de478b855d1f31061e214831d1691040e26680eb093213dc0d78103030e08f211fc59d1cfd08f633884cd082e00944858d39033106eea5a8b8c830f001c4c780eb0206133424c84f7035e105c2178429000e009424c80dd043229540c385e7199d061e14580070ce222040cc823d0d1e28ba081c103071203aa081c0eb0206001c4ea8007030e2e340038e5d0cb204ec11f4187800e25d2081ca5d1f9e297c5278297062e06ea075c41704ea278413a80eb030e040c77d919f063e0d6c13c802506220c742ea936715920bd498b896b08090bd670d939916c509e6012842904f2260409d928d070e101213ccc3b188a244c585427581d6061c13a8025233e0d6c18e85d510c2101213ac0eb030e09d48cf835b004a0c742ea88eb080909d613a80eb030e040c012919f06b63bec2148311063a175413c81650296060c86683cb16b109e6452840484eb03ac136c31d0261061e0758155030e040c075826d188e31148cf81ab15fe151c188831d16c509b60c3810301d610a48cf842f035609b45088a0f135e151c18889ec84db467c0d5827506220c745c5826d1612151c601427598762c2c6298c5702ca052c253423b863a27320c3c0eb063e040c0c380eb233e06ac188831d04762df45ae87fb158508ee6248bf9260e)) (q (ReplayFast.packedGroup 6 0x56631c835682af0c7451d411f8926056206ac02314ad02c605880d5023722cc08340d581620c745aa8157063a0c4401181690f721fa474780d516c62b2466981a7015a046a06ac31d0622047c47288e301aa2af208fc31d0f721fac7818c890fd23a3c26486a11d8a206c6698155027602b408f811b158e4b0c56083d509a235dc55f411f867e0c740d388a9114a4b0c202811f158105a647688ef158a03560d380d482af02c40a58023067e020424487b920261fa406d8e8f278e3d9409d80eb004a1014330811f02ea10f20aad2d72741046e19f8e0f02e2496a06ac0d522a1041e301833f1ada033a075c0fb1e8d035623c82fa819f180c7c8833f21e61014259811a81630c7418880cf07ae03545aa84c70162015c26b84890f721f9c3f48e8f1d5a03ac4e0886310c227340b58ec50d42334c36183dd07b61e5c6338c7b06be0d6c6388ec10cfe14dc63e40eb816a4bb48078ce702762394471835b231502c601180eb09121ee43f48ead0162272c8a289c08163131c058900f16c103ae4e48b5f1b262dfa067c31d16aa13240678311004603ac4e489c51382218c43089cd0f723b143f486391d1e3bb4268881b138604ec399845908322c441bc8387138e0ba46108ec102ae0d6c6a740eb863a2d5426480cf0622008c0c380eb17022d8c3dc87e91d1e3ab440d8fef027618e41ea84d108b210645b6837921922dea075c31d01d6041c0aa832706823ebc55d4155863a0c4420c802502aa071c0e28d3d11c5041e18e80eb0f721fa4747831106b62d14762881b0c7204ec08340eb863a008c47688ef02d20c7401188ef11da03aa0c3c31d16aa132406786110622008c5ba8b7316b64e8426b816b1d8a1a843f387e90c7218f47478ead19a6206c36180b3027604f42db818718ce1a7c2df81cd0387202469a877d056250bc6a5418780462dcc47388e906b63b040ba8b6723d61ccc8ae417589264f620b4c33f02ab13447608661070e114422c8477057e1bac3138bd8823f13449e04107a6023bba075c1690361033e18e83110046041c5aa80cf170a272c5b08b7f27423b143f487eb1d1e322478183d509a2206c5b5813b1fed033e18e83110046033c4e489c1139a1fd476287e90fd63a3c6448f0307aa134440d8d771385033e264831d0622008c04084d7091237743f387e90fd63a3c64480cf11ea23cc5b1816b0d42341c669881b0b6e16e405680af016604f41ea84d116da4d3c037837918420e9c23083930dfa1e5a067c31d0102377405cc7eb07aa13445a4808380de1f146448f03010502566bb81571e323a2a041c5b31139020618e8057969e008e04080231f2e008c0aa80230172015c075831d010603741298130810702e406e8023063a03ac7d18023063a020c04a89cf01d6035405c85e31a090256075805700460c7406a919f06be0e62041c11f0047020c04a832300461a9426780eb030d0256067861b00ad020e011809502ea08fc02b80cf0172001c0758c290296467c26582cb0b3a10dc212812d181a3074041848d1666093c71d4175812a033c02b8023047e001c7c48af0812b015c00389d502ea02540e180eb00ae1cd405841c3802a015a0bac0b901b9033e01180eb02ea061426580cf0d4a31840fd40cf8172015c33d919f0b3a132c07582cb092205d40b280070e6a070c21b8425025a020c2cb80cf040207949bd8b47041631f418b8b27095e2cba0f2c67b0b2e302c59893cf03c9080613a8c0f04f22cd4247814b05ca38ea067c0cf180d070e8cf822102eb02e402b800701d6132c165859d03862bbc265919f0cf606bc630812d02ea020c2b28aaf0b2e079617294b88387467c05c802301d6070c1918200838703ac8cf81a90172015c39a8095002a037400380b113a902e6011823f01720c740118efb0846015c075843503862dec5ba8ac9217210ec4e641c381720c74098831100463bec211802500ae03ac8cf849109963e5c2ce946d06b60e548ef816b2732386c3e681c3016a270c4e38861214a3b042f385ec83872b045b89317138902e605c81851f7902e605c8fbd00ae001c2118ba30046015c2118007168e0c8c0e180eb0e6a0c5c0f29063059a4a341bc8e010f961d146698b8c83cb008c02b8423000e10ec01280b510de05a20e1c025000e25340b440b980ae001c0758aeb01d6008c211827f004a05a204ac09500af015c8cf40a9862225d202bc329004608fc11e8057035a02a452781c3040e061410d80eb0172079406e40b98f4202e2103c297154d02a602b81ad047a03ac18b85e30f16132c165859d025a10dc0418597015229e453d8ccb146102a63208dbc80af08f4011820704760d7c1ad80570d8e02a4a1f4057847a03ac11d835b06be081c26f82590922132c16580570106165c18e802321ce183433b8ed100ba25da136c3452345081e103841d04b3086c075823d063a04c4262878b0bc603541ad831103860acc6d882951b9a477c17c82f7131a4d8c5214207883a08f41a78a4f038609640c2821b01d6081c5358a9126de266a12cc02914f908f60e18185047a06b47de423d8046180c21180250386061427984f504760d6c8e585ed1d8108ee0e18221830a06ba0e1c1c31432008c1a486e723e613da0e1c1c3035228620c3c187212e194c73686c883870ca40e142018d4a133c26f8491225a) (q (ReplayFast.packedGroup 6 0x31ba0acc6a10982184486f823b142e228c45384872382055479e93cb02d61f9c3f487eb0b6e18ec75b8c89084e40e456185e70b3610042f9862b187e10e42ae83dd074a05620d1c10b034e015c1af831d01461a842608b53090e470479e87e90fd628ec4df8e8f19123c0c0b5823f030204ec7d183d5023f134408f40a3863a028a0acca3f1f8e2afa085c31d0042042c5ab84c121be2aea085c31d0042042c525816b09121ee40d1823f0fd604ec6448f03037e27448b88b7707aa39742688b6f1fee2e2a085c31d0d4213041b481bf16a6408c8e08f3d064e1fa431c8a3b11ba23848bf8e8f2796042c85081591f45028e32c8495218a1a4430980a284a712248d387e71c363b645d6421ba8f64f846ec40d590763b5442240b1a2962b5a02bc0b101aa02c40e6831d0162015a0dfc31d02d102c605881bf002a29720dfc0b102eb0c745aa40b98f0e122426084d7005205ac11f818f05fe04f40df8500816302c405c8007069e293205cc0dd0162008404c86a10656130424491a727fe13bc3f48eb71d5a527436d40b1817202c40ba80b98172086c06e831d14760c742448659047e35941f08b4a847f50648d3416982d23f5a11ecacf1f92293a10dc0b901ba293c0b584c109121ee46b287e917423a3c37740b9817202c410d4221863a2d1210dc175017302e4010821b04420c7451d8fc9157508ee5648fc91491088618e8b5684370bcc01080b924ca2eb48118ba8817302e405881750173008405c84c101ba080418e820716ad082e1728f76840f2c4485b8b5284032c545d690b7175102e624486a10042080406e8d65040e2d4c4df8b4b0172469a103c4c100460c740db8bad175224f40aa86151a91080624482f3004205a419281cf175a2ea406e8a4f0cce35940528ba105ba0f547908b9e82d30ba480e403385da195c8744021804205a401941e5800e295a0ddc007291a2862010c033012e00cc003802114ba0c5c147800729222862010c02100660d340dd94b5064906ee0198317051e00cc0dd8021000e2974a588671062a1304003802309124be44c780dd0c723dbc16e82df237628ba0ddc3170066001c5268033000e008452e80f906924f1c33883151bd652c435080250ce2001c06e84891e52469c4a28a530fe616dc06587a3270628bc17681cf04be090c1228d0d045a4ef413586ad0dd9008601980070042296a0d1d2f916a902c618e8311168900ce0198df5016105c62608e988067008c0198ba481e312d423c80f480672eac01981710346293c24491a70fce386c0dd8b8d01e20c9c8a58ace837712248d387e91d5a3a3c260867110363b0c276813b0c7212cc52c41a3949e05c40ba81878912469c3f48e8f103604ec0c341a19cba2e82019c03302e219c432c84ea830f397424490fb174100ce01981bb02e105d64ba8b8c806705c40198bab2962293c3388349092a19640b587b91a8e1fa43768e8f0a9e206c09d84570a6e0ed42c9417180422ea2019c17502e200cc0bac2e91cfe02c2019cb47063a00cc5274167892a32a471a4033863a2eac01981cf063a00845d482ed014b1a840b584c30f721f9c3f487871d1e3ab440d8cd31fde1b0c09d80ad0c72433a019c317063a2e32014c3710892035a010c67b00420294014867b004202940f24021804205a40c34021830e00a40c380070cf602c4011802100661b8451e4033830e001c8248a4c80434e843f987a30fd61fa475684c1030e001c1a4867b0162008c1798ec30c72059c44082e300420d640b1803308a5059e33d80b10649047e7fb8b48804313040c393a10fd23ab4761863b0c721a840aa87f30f461fac64487e70f9a001c33d80b1004621fc44182e306b200cc01081091ede06dc91e8ef124b6295406d811f14a22494037840b2556424422f4021830e001c26093a10fd61fcc3d182e306b200cc010816714a900ce09d82c9057e44a42e5855d00ca085411a8a2e80434e843f987a3030e001c33d80b10046263c07c82e306b2220c43f88850692053c26087e91d5a3b0c31e863b0c721a840aa87eb1e061f143e087e7090e135c0ba8a511df20e44517874f0042068452988bb00660fb20d0c43309a23b3406e40338d421304003914511763804148844d00661dd43948140804316dc3508c890f8a1e1c33d80ad25623bd4010855d0d0e0e9489484630cd200cc1ee837f0d3e44020c3c67b030e19ec0588bab0cf602c45a384c1090e0d240c286d5234e06843f387e901f21e1c7478ead03461a8476181550c7216dc527816b1036334c09e80ad25623bd4103825f046e0bfc17e942f0f4a0cd2010c2010041081e9e381db04a21c0a010c1cf0462097c0f3826b04860ddc010420180220764025825f05ae0e2c12282f10a3e07ee0f48230834741245c641a1862e008c0db8b8d149e13049d087e91d5a3b0c31c8e8f090e05ac0bf813b13aa242c807925b06a22e820bac1750331042e0d081a308f21d1a052c0b1021605a40528915053505a600380d4821702c4085802302d22b3a085c0b1168e061c18b8b8d27421fa475684c11d862b3c9d087eb1e0632243f48e8f0fce386c2438a4f13aa3d94669900f129e405409d810b17422e8c20a84d1205e2e7a0f2c0b1175507360038170830f02c40b8c023174905a60c28f3e82af353c6a487a904263582058c0b102ad) (ReplayFast.packedGroup 6 0x5ac42f90371e9e05f42f38bbb015a041416a8283048605148f3425989861ee43f58f03211e514458984c30f721fac781908f0fce3adc351885f206e232c4668b1b0bce0414140828304861a642698413010612e458b83090179081e3dc87e91d1e197c10382e9039e3044173813b0a0e143c28d80ab04b24bb45fa425982d63d3c5e042078f721fac78184c3040e0964594420782d62c8408487b90fd23a3c01084c300da0a240bf8cb902760fe4044414781c2051c11e87b90fd63c0c11d84c317c2423c5924147847a08ec261820681c3022c32f8021028e279404580e10042197c0a3823b067a130c95e825e8117139c04540d78992035a0aac4c102a90bbe0118dc285cf00848f442db804218ca0eac02103a90b660118db8849f0b7c12742d789960ff216ac02126650b4e010909885a300847f942cd8042475a165c02306d50b260108f7a858319bc1df42bf80423d4215ac02122310ace01086308563008c41e42a980423cb214dc02105b10a5e01082d4852b008416d429180420b4a147c02105a105861fd816080cf1474033425380463b4a071c02118ed01460718050838714141e741a18042431a0bacd8d28f1059e0118da6828f0cf48ad9151089e12d423c814705ba12a2070c23b067a008407081671fe627920b3cfd703862842070c23b067a00840708ff3137d03862618fd704bd022e3dc87eb1e060cf401080e102ce094c0d0808b23ae130c5c5908f1621022e070816704a6068432c833d11fe022c0ba8b1084a70cf4010824127524dfc1b181bb855e0ab4155825b262a09720d0c33d0042130c0d091d7040d06860b380e10cb20cf40458b1111c205d624a82eb00420cf40b9825127d205d42408f01206a331497541758c02424c34a408b8f721fcc39287eb1e061224144806d1f0e474406d808b1695059e07087b90fd63c0c19e84c30042059c0ba91d7173a06ec0d08c568377122468380011b4e4cf41ce417597c619640ba416781c203543dc87eb1e060cf4261802104a6059c8eb81bb04ff2f7c8478b2283771ee43f58f03098606ec13acb1304b3423c5cc41bb8f721f9c75b84891a0e369c144861520722c820b3c2591736196417587b90fd63c0c64487e91d1e1224010816b04ea2c8c0e781bb23d23d3c3378bc31cc62edc78b846d02cd09d60b587b90fe61c943f48e8f09860a2403691d102fe0f845e142598cb20bac33d87b90fd63c0c3f48e8f09120cf40c284c300421a7412c82751626073c0dd91e90cde398c13f828f02fa058c0d2814725f6056a147c0af01661ee43f58f030986001c4828901171e4bec78b85cb029a0524173427f820a111213ac7b90fe61c943f58f030912001c144806d120a24047c391d10232023c5c880b307c2056c2a0846f02921be43c9945c84b31ee43f48e8f0fce1e1c244802102d64f2c40d8d07015a04ec2b1425381c21ee43f58f03067a130c010825323ae2c448478b5284a72d5432c80d5168a1ee43f48e8f2796206c1f08fa281c303544f280d5067a130c010825304b209d419e93a90542090401093e905d6196401f8279206a0a0413d848102a249b440e8f491cc6038213cc105004a428201fc02103b20b6c01f825a84b30cf406a84c304f209644f14279804209d68eb825f93c242dc4d942598cb2274c3dc87e91d5a3a3c8a2881b07c22762129c0d5137d094635a90d0847b008419e91d684770cf4110c02126b5035619e81a701a9070e0e189bc839b3d3c0558bc48387130c449873302760fe450241bf82760fe45dc41a38d3a00840b581a3060d06ee17580210276196416d41a39d06501c17e82990c7216dc11b8cb28343423c5a1408ba06a0f8404541758f721fa47568489173a08fc8a283e11789056630f861d0aba16dc11a927f04c903561b3802181aa00841918096821711e422a40d580420c7c77440a99f922e6a010c0a9000e008452e40a980422eac010817481474c1c5e9408183ca2e92010c0230042295c01080810399015e175901c806b025c5a3402180420c5c04b8034804300841478035815200841108b8c80431304010803500ae028c0038a2d0cca3762051c02100ae028c01a825315e9015e01a8057065606ea02bc0a3047a00d601a8021013200d40518021175900d626080d5006a008c051810b036e130402b86110912469c3f48ead280e293c24492f90a52469c3f48ead0fce319c26084d702d64f2c11f80d70d3e04f41ed85bf130e070a085c0d50982042c01ad44d0069042e02b810b0146035435084c109124be48d386390fce1fa43c38eb71d5a501c2db8ba9149e1bec333903902d64f2c11f832701f2179c056813b0c560a04958855d04a20b5c16e91c481ab0354003832b110621fc81640d581aa028c2448a4f13aa05ac11f91710276068206ac6a10982015c308810902b2001c1958ad91d523b9406a94070a52122416f91a71e4a1f9c335866d1d6e1b6c2cd82910eea220c43f87f682b319ec05186a10982135c02b848925f2469c3f387e91d6e3ab4a038529149e242448693cb047e04ec72e8ba10b760f6c06b846308961b5c31f8823084e1f742f98ba282173fb4051c10b06be0c741a686a100ae184401080230146068c0d8810902b2292c47e88fb159605ac24493cb029608fc809802b027a023c2138b7d00a2039c6a884a522b2))))) (q (q (q (ReplayFast.packedGroup 6 0x125472e8457174216dc05684e709ae0f6c06b8c63036e10e49b640af805205bc0148007015e2eaa070c2ed052902be0148007030d02360038b1511262ea203ec6a5055100fe0038b47005308f403e802109ce02bc19e806701aa00a47ce82b50ba24a6494b864b058e0b141579139226e04e40e28245018e3f9c47c865d0aaa15d40de8282805301f40578029007e019c0838be2807f122406a833d20ea008426180e11c96171c120937f1c3e2f7c34d82a10cce470404687e70fd63adc3e286d70d0a179c31c828104f242b40ec803f18ba0ab498a40e18912130c4f18bdf0cce470404687eb0f8a1a1431c8b23098647043f58f030fce135c3998fa7176e2e6c232841f02d61a8c3cb8bcd1dda0f245e140af80fa0cf41108169005200842618b550cbe3f2c32492b50d962d4c0d091c102761fa45a28e8f02d63e8c0be408d85ca2c8a014c02928b60232055c63d0c7617c2046c029011a387c19c937f048202ac01081ba815743e4014408d805201f48788339011a2d5c17987b90fce3adc333869d0dae121c79287eb0f8a06140038b1105ca0c0c34386850a4618ec19888df11b62d243ca841f0be22d32046c22116a500a603e802109ce0cf4033802921b23e448eb86031dae212435686af1ada19dc02e827d26064bdc8a6808d008100a603e833d0442019c308802901562e749d087e71d6e0cf4003869d207202bc1748f3d0bce35b431c80e1168902be9d087eb0f8a122405790dd05ca2c4a057d3a10fce3adc81c90230fd618f431d8185120224141988b130f2a0c0c2f891b8815701f43088067067a08845cc8029891200840c284c309ae05ac35081710f724f2c11f87e70fd21fac09e87871d1e3ab478180b30d8614a4078863b01220b746d386a90052451c057811102be119434f85bf1012389c3be925d053e0bfa014c7b90fd61f142448007225e0a4c34387710ef61e3419a84890d4205c431d84c30f721fa475686c30a52135c3f380291d6e40e4432859b170d024601084c30d421ee43f48ead0d863a3c3f38787091208fc09d81710c724f2c0b584d7000e02ac14b829905fe0244a61925d07b6389c06b8771052631aa078c02109121a840b884c30f721fa475686c30a521fac7818e8f09ae1f9c014823f027a4f2c015816b01e20b746d389e1228e02bc088815f08ca053434f8927214d03c626186a10f721fa475686c30b6e1f9c3c38489047e04ec9e580ad02e218e40b580ab052e4ac44e640e1839e0a4414a8137028a09e49a240b3834e0cf48a880f122b502ae24484c302d61a8480792f90f7208fc9e586390fce1fa409d80af052e1e1c75682990d86179417f40a58d4240a4426808b9d1e1e2475681a280fb037404591d9014a02cc07080ab01ea412403e40f589860ba43dc87eb1e0609fa03ec0ab01c202cc052808b0682476401087b90fce1fac3f987ed0f9a3c0c3928f7f01ea073c244807d1bd64f1c16d813b02b22e6c498816b022a446c88580ad022204345e1948505aa056c83385d908da3ce418a8117179a400c914407d8116029405980e101560d048ec80f5039e1ee43f987250fd632243e280db020a03f4012817b173624bc5e6816b1ea62edc089824504d208b4117807d1bd20ec41e18f390181044e24481cf0042476416a825d015a201c089813b0cc60a5473b913e82f7022c07080ab02b347645ef411783d209ac26e4113890e073c089880700ca04ec94a9369052904560e78021068205642f381151bd647fc14182db0486079c7aa4115839e036c08a8117015a019416a8269045903d63dc87eb1e06130c13f40ab8166022c82480b3105a1fa47478ead01ea02ac05980e101ea130c41687e91d1e3ab40a38b9881eb029407080b30116008407a82dd2092441c6d38b211626122441687eb1e061fa474784c319a6341c088861902be11bc8e240f5814a20b43f58f0301c202cc04584c301ea412413a40ab839e0ba4261817b015a52142db86c30d7e02ac7c7417b898606040bd84ad0276081c79e414799a61a8436180ad21c9047e0b58cd30d421b0c1d582fe81eb20b43f48ead1d1e1f9c3c380b3098605ac669881b1fde1a8436180ad0276157a070c0b3229e022a059c08b014a02cc07a84c30f721fac781908f0682008458882e9168a4fa40b98941290e0a8415188e101c103d60458df516a503867cd82510496147c0eb8661052a051498c40b3814a1ee43f58f0319121fa47568e8f0fce022c6fa91d909862d546c986a119a6206c7f786c3015a02cc057813b0b6e16e409e80e11696216c08f40e18912135c26180290212139c4798b7510b613445b6934f00de0de461083a708c20e4c37e80d6814b022c8ec80e1209203d40a382e9039e278c05289d2828f022c07080f52092274c045814701ea47640e689e081eb0d048a8915b1c1e069c23c84b524b6004407a42078c720a520e6c7b90fd612244d989e3060635944eb885b13b10386045834101c226fa0a3c341044103861688fd6815718e409d829481170374045823b09861ee432f87e90fd63a3c78180e1028e51440558be1211e2e740b58b2505d2073c60882e70276141c287851b039902ae0a3808b28a2038432f823b067a081c12c82e9039e304494882e70276141c287851b0156097c9768b9084bf04ec3dc87e91d1e1f9c75b84c30d46) (ReplayFast.packedGroup 6 0x90c07a81e91ead02de31c84930215025638485bd0fce386c80a814b09121fac78184c3000e507407280e7012a1294146815b17d20e3204ace230efe16f43f38e1b202a052c3f58c890fd21f040b284c3079250743e880e501ce0f7c05b84a50de60df414e813280bf008404880510986001c02f8fc71b4e2f8424393a11d8a18ec5e2823f1aca403c3f387e9027a0a4c3c38e8f1d5a2d5c3ba924d023d017e04887b90fce1fac7818b99012a3ebc98d8091168a052c5cc84870042139c02f82dd02be04e6032804080bf386c80a80db01223ebc19393c7027222cc00a8b991d6e00842618365029a0a04141824302b231e4273850f0c9a03d4787869903da1ccc172805f171e4e8c728813b0c6a0a5a07ac1cf03ce03d20acce1b202a036c7d783271d6e05341418e1b202a036c7d78327278e22cc00a84c309ce04ac0ac8f0f224a52120acc733123d05362f39039173904e60488faf064e00545cc84c309ce4af47878b9d216e037207acf55052902466fa809117360bac32c80af092a014400a84e701ea43141608e7d0d220b9c2be85891b0e38ac2598457028a077495381b11fce22cc9a9934d048a070a07ac091002a2b3404881650912052c78587b92026036c07a8b9c821704ec0ef845681eb1f9c193801505d61964057849500a2139c34e8b91120e03740b48b51168a038c2f38b931bbe0a040c382830362091434a94810aaa50ec09c81cf2126079c96682a50521024604881a102f60246048801509ce008432c82eb218a01046dc86911e1e49846d381f91b31024602880911f921cbc5e2409180a202440b591710153005456940918cb20bac350816b09121ee411f87e70fd204ec3c38e8f1d5a0a5c14c82ff031e024204ac7f50fd63c0c2738015021206c47d7814b064e3e9c0c08f0e80a3139c00a80510212056203ccc79092a01e432c82eb1dda1a441608f7d0aa6116c1734051802a025407a805115ca24fc05481071809014602880f5012a042c7d7814d10da041c98d414d802a130c273891f0e663c3c5a280cb0ba604e207ac09501ea05340b8cfc917c624c449780ce829b05ec07ac7b90fd23ab474787e70f0e386c0b58051090e0f5c3508ec5279608fc31d802b027a03d40b8901481eb0144243823f02763b1431c84c310b60f5c00a84e701ea0a6456887331e1e0ba414b409583ae01440a689d30fea1fac7818c890fd23a3c26884c3085a2e3c04a80dc83af0054566814d80a2121c0a694150fd21fac7478c891e06075c06e8207176e4f5473b420789a2130c04ac0951ec9075e0a68051090e50543f38e1b0fd23ab4747878702d60f5c3508cd31d8a08fc015863b202a04f40b8d4c305fe0a7c3c187151af9053600a814d15b902562b291bd090e02520a6c02100a2121c33d83d7002a216c762823f0c7204ec07a8299052e0ba42cb85991b8503d60b587f50fd23a3c75687e70f0e1a848cc405183ae37d45cc81d71bea05345ef89e1002a4d9c273885b01ea014416e82e9090a3c3ca0a87eb1e064d2a07ac6a100a205c435083d700a21214a0a823f0fce1fa409d87871d1e3ab407a405187ae25644ab841b0912052c9e58c35047e404c015813d00a107867e48ada83af075c5f0820103af07840eb82071f5d07860f080a902ca130c34e8ea5040f0c9c11041718c7212140b84201829a3f245cc41d7802a2b9c0eb8b0e83c3042c00a8add03af122411f8e1325f1073677987e715b641545cc41c784ca09840ed8e7480530cec01441bd866e00a20d0cfc917c5061e23e86730cde0b9c0ed81cf1e0209147dc83d283030084978417d804239120bdc01515b905a63f68f7f0fce3adc82890011fd105660d8803e82a7309c5ef414d802a2b6a08acfc91349042e00a8acc81eb46c414b400180420002057c1c703820a42046d16304c900a61898362802b139c0148015010706dc01fc0211aa9005600a803f0052139c1a192a3292a03e4120815127f20a04936812b103900560148007171a02bc01f802902d603d400a808d0d4a1ee43f584890042001c487890b1752275432f84d31ce63dc406e8ba10106442c9f78b9e811b00fc07a8015015e00a40b5865f253200843528f71057e134c3dc87ed1efe12242738007121e242c06e811502160bc4046813b0591042e0e7810a82730084995410b84b60d24121814f1a1a042a08ac0ad27f64c52085c2450d4a16dc2eb8f390dda045c2f3850a81eb02bc01f80290042001c00a861b25a203d42e880670cbe134c15f8f090d362eb401484c309ce001c75c811512160c9c08080fd1a9a3d5408541158f721f9c75b803f0052130c27380071d721b5c48583270bce3534140847902a2090ca5640f58052122400a816b007e0084003865f0d96176c5d080f50c92068409d910b13a903d601487b90fce3adc0038015007e0084057865f0d964434784861b09ca130c07c94ab0c921a6c48780dd12162eb41008de3206e3ae40f481e0802b00a401084c309ce135c00387b9002a1f9c3f486a127963ab46398d550d86035c0db83db174210cc07a4113a07243542f585e90c7a18ec3fb40f589ce00046aa812d036d02be0148007015e2e347b184c30f721cf43f440f18a6e054a057c029000e02bc5c687b90fd23ab43f38489007e00a401084c3000e005435093cb1fde08fc31c86c30276)) (q (ReplayFast.packedGroup 6 0x2ada075c0670126005417580b300ca2c4c55684c30ff22c92059c09300ce005403280b30056010404980670072005403284c305ba03ac06e80f3216e2b7a079c4c31f921ccc0df889281d7130c5ce8667238e0372059cb9903c22f82049c02b008200e403382eb00ca0b745178a4d110a297c06e8a5b0236159c7ea80b31431019e8ec804180820194033802b01aa014416e802115ae4cd4354404180ca019c0288b1d0056008419f8367008203ac6d38121004a4f1c202850303b6497c049409580a22f52033c02b01aa297452b802105ba130450c8139012900ae174806701e600ac03280f505d62c4c590802323b22c947ad815d155903d6079802b00ca2c4c07a82eb16462c9459087fb027e2ab207ac06700ca00ac0798b1305ba3bec5568b2305d62c8424781011db903ce01580f305d22c72079c06700ca0b740288015064206c40f180f280cf00ac1748a2e805700ac1908067022e00ac03384cf05d607bc03282dd01ea041c036810b1732037408a8adb03563f0488f83bd1eba100c5da4115a0f61d2c7818f6b27e9042e083802b00ce03d417581ef05ba199c24780dd0512159c5bc8dab0dee165c24b841d1f822b52083c2eb13c200ac03380f50642041c983815d1349041e03289d281eb00ac8ec82eb17c20194015806701ea01b48ec84cf03de2e7406e8567020e2b7c0d58fc1223e0ef47ae8c9e820f03742b3828900da0bac0f78301179e10742cb8f5d197503d68ec89e480cf00ac42c806705d6019416e810701ea04540858bd3091e199c03680dd0512159c5df86f70d0e2ec45e38831082a1c8c8e88bbc82170bac03282dd002a130c24481cd0cce042a08ac9dd002a045207acb990cce274c5ca806d002a130c04a80f4820f00ac03391d905d60b74083806d17ae0054261809515bd041e50581071421019e015885905d60b748ec8a5b14ae019c06e411b8912123c54d4067a2aa019a08bc4350ba210bc16b824c8217019c06e4107941a44bc8e740f580ce2b82055c8331dce3f4a033c4870ace3f441bd402b85d6019c07a802b00ca2e6c5ef8be3260e04fc56e406781561324015802305ba041c033816b00da3aac09d849109960db47328d8f058a02e499c824d1b120ed4314932280cf041c032802b01ea04fc5cc80670922132c39b8435171d019e5ce8acd1732019c06e4107805603d409f919f06ba26940118065263636fa080c13b01ca0cfc011849109960db47328d8f06e60b1420280b9003202da07ac02b0046039407a910701b903d60158023067e039406e89e110ce21ac2b384051b8614dc1b640e78032003c0e081c507ce03442e9825c81570bac05540e58846009408340ab80560194055813f0f9102ae01580ab0046108c012833f086a3e4430192f31eba1abc3568d6d0cee3ce497b842f03b618ac13280cf22c25182055c02b00ba059a033c66716f101761c7898e805700ac02e802103de27740208f5d286a3bac8b2934719fd017652b802b80ca014452e806500a20bac02e82dd09820394441887f14b6297c247806d0e66172c85b91a714a204ec06e87e70fd21fac20f8eb70f821f147818a55207243740af80ab0c720524215872d0926115c529814106f200ac700405d80ca014402e8a5d05d6014452d84c101ca03746ee8f05211d017619f802103de3e44301836721e612ec3568d6d0362120433b81a500ce0664080805d25ee076c0678f9504c90396028898e81af0b0c74d40cf81ae033c0fa86e281b70904271930526420b4c0f540d7819e32b40f88cb4819f32f40fa8d7881730fbc82540b7a74e39aa054d475061902460de805080cb008419b82411c3e4dfc0dd405f80be0b74261809100ca0256244814b09d1024627380210081017e01090eb00a3017c00a8add00a2025402f817080a3017c00a8add0122017c5ef84e7002a01440d884c31f5e1fd419387eb01ba278c781818104fd014602f814b012a024402884c317be3ebca0d84870fea0c9c06d87eb178606843e28f0301520b74174881702be054c591813b00e647143418bb70cc618e4249842108aa2f342599087080d02a602f805117861fd43f48b5501ba1f04498892f0122130c0548b23016e2edc2b280b901ca2f3205cc1cf00420f24a01821b1f86179c032824305064cbc07a40b7839e24c44978021084201fc5e6822d252a0f242c38fc3048a3ce408b40a98fea1fac3e287e70f9a2f0c26187332176434c4498bb70cc611ac31c813b084207545e684b327d502565cd805f812a017c02880b700424e843f48e8f19a6135c3f386a102aa02a41ed8c7301ad02de04a805f0122014400a8afd1e522c2402f8015012223144608201019e2c3204ac015159a017e010809100a20054273805f012a02dc6aa811b036102de27386a1002a130c244814b0f724be406e87e70fd21fac7948e8f1d5a3c0c5e08b4b028e1b0c31e863b1e1e16e47d390bb0cd202e204ac05f012202540a58021002a139c3dc8b991f5e1fac1938f0323ae3c3c7d38107116621b204ac7b900a22e4402f80e71f5e0c9c0a587eb1e0600542738095036206047878fa713a5025606e81091f5e1fa43f587c50daa130c00385bd016e241448083330f1e1e343b8828d17d202545c78421172502de2de84c30e66434c44980b7171d039e0488b9881cb18341408283048a) (q (ReplayFast.packedGroup 6 0x2c00e83a114be00a450c4045a3b20092014c22525110096010800b003a0e84012800b008a06b45ea8029004a01940058045035a024405288b9003a2f5c2e7808a80530cdc8af82a126fe392c0148241008a002c0d6802500ca007448e80f7270e1e4413d926d0012125432c81d508a20adc96f8383240a4632012c025012302440058045035a295a048c065011202940488a6f14562aac93c8a8a812312240488489234e1fa475687e7012641541678a6a812712248d387e91d5a2a34552914514e1024650d8091144d01960058045035a029c04980a500ca2c145ff8c5120f61d4442a8bff18a22c1462588bd0836310a032c029001601140d68065014e024c05284c9003a173c4ef8094814f0194049805080cb002c02281ad00ca2a64512809314d2029454f821d08362a3a032c0a500ca024e00580cb07ce225419b80c522ea44848af81d905460a8406d809327f249b42ab801720ad02560458815160d024e07d8f3a81233594510408b972a022c3a480b080df0c9c0374029801600a4048809301123e5c028801d17fa31345818c4f20aa41ec19784c90e7620ec3a487890345024e0058095003a00a41b18327012243ac028809317fe4c34582409380a2007407a409194b6002c00e809314ae00a400e836301120c9c0378232805300a40518091014e02a60518bd2814f017c56d40298146024400e80a7005202a45ea8b9509921a8408a85b70d8621143a18107103502a601480a7014600740bb8b3c814f028c048802900a1028e0058095803a024e0d692a68123295c00e8363064e00a452e806f943252345264025803a0242005c00b00de022404a92b90bae007432980af014e516419084cf2886028c2888025039e10742c940799f4a4642037c07900160c8400e806f012a133c0d58adb23b2022456f8363159a199c35183272052213c3e2865f2532028c06e81cf01262ab204ac00b064200747ce809481473c6c1734095836201e2037c00b0642007404a808923b2028c1b18327021602a45f08b9914b64154351907b25ca1ecc38f875108ba11ac42a86db0bce01bc06e85d1086a18ac5da855d1e3901be0c68bcb083a105c5da8bc100de02d480d81188153052c267832101be05948a587490f82044498386671be21a6c367916f0b6e02a45c841118296037c8a5874b19121f141908117178a10a40888bb901ba060c20c8bce822f052c6a990808223176c21486cb177218e444e410b93ca278498389d281472e540518bd681bf297c8aa8f59149902a605a849e812b06144ad80788127123c1054079803a4a84005406784263332022c01d06d500ae9bc8045021e044466f400b80ce00ac00e8095257a002c974811708460092005c067012a022401581cf00f2002a033c095004200740548021012602940338bdf00ce091a04ac0df00ce022404a40df80ce297205bc05114b9019e033802b0112073c06f81450216002c03c80b68217073c011842f086a093431484b0816f051400e802b254e06ac24881cf0046137c00584290baa02e405b92a881bf132c24881cf0046007416d928d1b1e003405c8ff126724a5205bc1cf003a12c49a18135265d02a60d583608017132c24880230152002c05b40a98996008c26f824d015239aa033c02b01be0084052806701120144015801d0b9e073c0858b94822f19bc2c59223269a23e431581d303a10456350816b039e008400e948504ba02b411b8d6f19a618e439d82910f0e4cb2085c10b020f04ec083410b9962226c14c86390521041e350816b039e0a3c14a82990c723fbc6b7883b015a1e1c97782d481eb2e540208bd68053007401440ab908a210409d87bb0f8a17ea049c337257a00aa033c06701be00aa036c295026e0a42033c0670112295c032c0651431019e0d88092805700ac591806d0056019c00e80f5004606ac05980e7064e28bc26480ab119a2c9455684db0d3a05948a5814b1be21d243a8866308c6199c74787891d5a1efc42a8b2103460f1c36d8499244a2c4c2f385c3049101b60158b23020e01b403380f5035600ac4d98aad01ba2c940b284691636022420b8b131b262c62083c0ab01eb00ac03381b100da005458e40ab80460292036c02b145d017600e8f128057008403380ab00ba007404480a5020e01b401583631ae636e432c8cc703f20624348402b835603d40a5802b17362f8c7f28bde805705941b1832700562e642a38be0820f02ac052808900ce06ac02e89e513c609cc4d241018cb239f4348867322f103d60bb8ada81d70cf4059c01d06c5022600e81bc80bb0294033801d015606ac52f8a5d131e286434e805d21d629340b6842f14a613149b1842314a901764c7806d01ba01741b18cbd064e02240c6841d14a902ae00e80671f3a06c2032ca5f00ca130452e40a5803a531a033c01d0596029458e801d00ce28bc052c01d02ad024e00e833f1bbd019e410805080cb437c526404189920292015c14b1f4e37cc0c5401d85d200ac7cb82eb01662c740598bd30166019c01580410072024c032912b05ba02ac06e86a3034e159c247868710523adc42f86d7003a2f1a055c0b300ce2f5a032c0b300ca2e52049c0b300ce024c0208ad7005600e403280ab260e2f5a055c2dd18022fec3338567091e02ac34340b380ce024c032801505d602cc0758b291682) (ReplayFast.packedGroup 6 0x8c25984bb0772063417580bc831b072c25983b906ba32da066c03900463db484a8e4f0ac209bc02040bda87e393c2b08139008209c404f860d0882033405e81ae821700e446985830af2014406a810b04de072c24c8253085244cc0118041014f0aac3604039814e007c0c6843b007106360c68efb08762174003886e814f126405382eb087652c401c418da962042433892f30073126401c8637212900e62fe85f9031a189c21784990046234c01c909a831b17f4011862311a6039c32380de80730b140528019001e071401c409b8136007c4ea418b8c5204e206dc6cd01b61b2a034c069012d00a602880288023071400840698a2601a208ec11d1bad03ce23d80f281b71a9c06d418981521b3a08dc0df0235061e1278dfc80d3143c2818068830b007c0d74181974a00545274087873e021a0bdcd85074632aa0b2d13d19d504c600f81b68103007c04040e9800e2952029c05f01b9000e001801500a5000e21980dd0006106c40c8a548007007c527800300a7007c0c04003803e10c421980530006130434e8001025a1224a4a8ef3103e4a1a001c43301ba03e4084818507ae032c074800300420592074c287028228e2029c4310262007c0bd8a5c800733d46d68d1f0006023c387871901da03a41ff80530c1e155c6c84131804204c47fd4183819e06720c0c431010105fe00a808082f7001c00a8c24804b19bc33980a901261b4200ec01d004905de8af802481cf039c012411982320092046c08d004902e605c8024822b045401240d981b200920bac81d004905c616a802481eb03d401240c7818e00920b6d123004905a624e8024806300c40124165a0ce009206fc0df0049057e8c6802482bb4efc012415b9e9200920acc2b10049055e94c802482ab44e40124093812600920a9c5c90049053612b8024819b0334012414b84aa00920a4c2450049051e12180248283073c012413f8b86009209ec5d3004904e61328024826f1734012413583b60092099c25b0049030e06180248193032401241318bb6009203cc0790049048601191c90cb64aa208fce6b0049032e06580248237046c01240eba8a20092014c0eb0d290046008802880f3004403c411b8022071a08cc0111e19045e008821e822b00440f941118022321a060c011018102f600880bc821700448ee410780224d4a07bc011033103d6008922a818f004406340f380220af2018c011006103ae0088f0081cb004485140df80224bda06dc0111705035600890e081a3004432e40cf80224032062c01127cd02de00894108167004425e40b18022424a057c011231502a60088fa4814f00446fb40a580223b1a051c0111ea9025e0088e10812b004440540938022378a048c0110a3d022ea3080ce811303749e88baa80171d343c2800b000e1b9203ec39f0b2501be00884830182065c705406d8dba28ba032c269025d017e2e8802480bb44dc0124057800e21ea028c051003e242a01cc0d1007101460038880808b0f9c012404184ba0092008c011003f002c012401b8482009200bc26100490046008801f0036005c48780071f0100e6131802580720094a538a3b000e2d1c01280410852105c75981ab1f2e04c41bc82eb253e196409d86910aba2aec2648165169205fc39f8c89008a0dd44e34045872212341d24041804a28ec0038b4700820bac94f865923050106a538025804a00e65a78a3b002a001c5a38abb1f5e00e403e8b57250a1aac3ec4039800e017c5a34025804a2d4a01acd23033636fa014c24b079900960128097168e3e5c4df4025806a00a481d8025217900a60128029006a3bec55d4029804a00a401c8ac7004a008c8cf842f28da2b047678a16807304fc01a4029804a467c0148667177e0b8c85e8b4680532b2c0d58b47000e292a012c025012e2d1c0988a3b02ca00a45ab814b0d3a199c6f88327007203745bc82cd162100e65a38491099610d4a2d9327169100a60988b450a8e2d5a012c097168e00940728a3b168a025c5a3833f026221dc1b988dd01ba101481e8387169500965a3833b1d3e4bfc87880230cea4fa4084826d23de19840ba401d89a64d42005c00b004a00e4051804517aa00a4022800b0082088402b83270112017426480a3003a022c5eb4041808a02a400580a301120114014805d01aa173c00e805100822e52028c04500ba028c5eb40298052011600580d5008a002c0128039011202da022c00b004a00e404480510042007403783628053028c52b4025804a01b4012804500522f4c0448025008a00a419091d901d62f5c36c8ad6808b002c00e81ad254100a60148089004a011400a84c300ca11cc036c01d0cbe02bc26983212572480424a85d706e61a4a032c07d17c201f400e865f015e0c8435c92b90da6175c2844045804a002c0228065215e2862032c04500520094190800b003a0e845144045808a00a4044802514b6316c52690df097e294a022c029004a002c0328045145a42bc554406580520224012804500ca0c9c53892751c361f9c6ed8aa918b62a32032c321016500a606e801d001600941908089008a00a4032806d0986005475c8faf159901b633384c3002a0c84005801d00da42ec91c8b1280cb2f7400a8adf00ca01b632f80af039e0ea494082e700da146c9ca879080cb2e740798b248053011404480250642)))) (q (q (ReplayFast.packedGroup 6 0x7cc0348e652552051400a842f0996124404580bf00cd022e9eb85450082021c09c40698cc218e400a8007085e076c05a800f011603d4265849100ce35bc39b816f00d201b2045c65f02ad006628185070235003e00c800f247e0112019c0dd0066078c045806c8123006c0b7408b802a077c0334033802a037401982ed048a019a019c0dd002a12642b981b50cde04042c5803300a2022c04841b589324ba434b8245036906de11781b68113001c0444015840200540104201800e080208bc34302e6039408b847f00dd097e1f780be813f06541054087813e48fa02dc05b010d07d60da80dc80b3091408482ed028201640fa41e781ce050499f404b9eea05144178fc503ce012a12ec2551fe104be0d480f9025d096e0d480f9019204ba12cc09b01b904260848bd08473042411c40d38212034a122c10912b904c60848130830b04240c2409b848a026a03fc07f0135032e065809a84af10cc04d42558862026a128c42501350496092809a825704ac04d424f8876026a091c123013504b6096809a825304a404d407b80f6026a07dc0fb013503e607c809a835306a404d407780ee026a061c0c301350326064809a824f049c04d4235898a41a2045c519011508be1cf859683cf0e140f34221876a079a0e7c3b703cd07361c081e6836b16240f3407f80fe079a0d3c38303cd06562bc81e683270f040f341918766079a0b0c49303cd057e24d81e682a706d40ed40998132087a0a4c21b000e21fa02bc057044104fe10e8007110504f61cd860a806300c40e7411f83ce10dc04d4067886a079a012c4d301ae0d1c71584930a8a134c0e0808d004a197c0af805f028203740f9806d0ace36ec0338daa804b19440128694811b047c909803d045e023208fc3b71ad1041e17281f281ff404406e402b84d200aa06dc50f0c96036a04ac1910326065404a40f594ba001c0e640e9883a079a073c1490125037e074821281a333b466a897b19d1033602f81410aee08d4068408b8a2a04fc8084083808218a40668133085e020c02080e70116081421a8fa0811704dc10580690465020e09980cd0126010409e813722c2039c0418499020e0bb40368f950116074a066c13302520104066843902c218a40f3812b034d03360208133019a0fdc08f40cd826604a400040938266010428685190a2a033406f80f5012604a408f8000819b01042d38133019a054c24884df099603fa0a9c153008103360208153008204fc2d480cd072e04cc020813f0002054c903423582920102102c235040a01b2106ca19000e0832117c129027107d611781f4849b0f140f342498852079a0d3d11d034d06c60d282490361035e16280d6842304e429d824080cf0844033412f825e0932032c06504d209361f4809a83ef152c0fb8e5e84930e8c0df42478c52075a122c43903cd090e0a0820a848304e499281328433125c0f340ef8432001c511401f803e03ba001c01f0005061e00f81868113007c044423f803e1cd211ec01f103d053e00f814e8477007c9514233803e3ef2116c01f26b9089600f92d08443007c45a41b3803e06ca10fc01f1759087600f890c8437007c4844219803e2bb2109c01f1745083600f8ace8417007c1784207803e0d2a100c01f174907e62d7823100d906de03881b6838f133c06881c6802f051c00b41f5841a01b20f9c01f0571060600f82e3030107c600f818082df007c0b741ed802e04cc0f5c53f0bb907a62de817e83cf086400f8b9e83c7162c17681410469073600f8baa82fb01440e6411f8922132c0be811e807700dc01d813883c3007c52741df80e206320eec1471c1501a61a1801b00d205b2041c01f0105008600f802081c30504070406d803e01b20edc01f1741076600f8915007d00860108cbe81ab008406a40cd804203320c5c0210315046e010811a81b7008406d41d780421f520b6c02102d905560108154804b0084012405d80420172073c02101cd01160108044806b008401a401d8042007203cc02100f105de0108176811b008404640b9804202e20eac02104a1036601080d883a700846c441d18042192208fc021023d073e0109308802f008400b41cd8042409a09cc021027104ce01081328397008467841c780421b320e2c02119f1070e0108dc0837f00846d141bd804233ea020c021008106ee0108c72836f008466141b1804236920d7c0211b6906b60108d748357008468c41a7804232720d2c0211971068e0108c748343008466d419d804232520cdc0211a3906660108cfe832f00846dc416f82de29320c7c0211b7d06360108cc6831300846d3417f804237120bec12b09ed05960108dc282bf00843654103805a0592001c1b3000606da011c023099e0622077c10302fe207a076c0ed000a03ba008c02102e60d0c0be80110615057606780e48217001493840d58382071402040bd85360acc15340b7868a00849f4815d02ee0a8c9ed91ef026a057c3f7847727ad029e01180a68073196401c40a7899e4c2201cc05111a602f421886710072425405b8b1e8073008c02888d3039602f424c803904a610c489980d5008214e405340d591a60144085853901a9042e24c803904a602f42189133004604e4137812b2911035613780d4817b072c17680bc819b16c42d28040817b042c46980cd0216072c46980510072) (q (ReplayFast.packedGroup 6 0x2d630881e680fb184403e40b38c22034a058c61124ad02be30882388033006406e40ab8c2208ba054c611042102963088240814718440f6408381ba020c0b740a1848e037204ec17d01b9026e30881ea812f055c06e4095a29a0372045c15501b902260ac80dc80bb017406e400b8c22002a043c1d502dd0006308800080770bcc01d40859092037203dc6111c6501e611980dc80ef1844a4040738c225092038c611264101a606e90ef02dd019e76b80dc80c7162c06e405f82e605ba02dc57701b9011e09b80dc808b0d0c0b7404385e6081a012c025031100f601f8131003d00ae0c48199021a00d200fc25704aa018c000401ba0b205ba00bc01f002e006c02f811e803f14f400b801b023e019c1248221039e0644001803d003e07ec8d480e7022200aa01ec0170442073c001803d0a7a005c00d811f00ce092411081cf0322000c0fd91a901ce00ac05481c6807b082c102402b8a7a137c1208043247e0274265830c803f01b400b8221039e000c0e9401b802a005c0e7805a802f000c00b803f00e204ac0968125017204cc0228139007a011c00d8069031607e413380af003e00aa034c12b027214f4022812500d2495c26981d100f204f425b82a880e300fc00b813080bf000c05c8072807b14f412f402b9b0634046928dcb1992023c0254017800600ac06e80b9011a005c03981390082032412e812b00e1005e00b8003017214f405f804727e900ae00b8003085e017c039824e802f000c00b80dd085e093c03981370c5202fc021803d026600ac0fc407382720104021808680e307e4135857e80df09ac0fc4069825604e429e8240802f03d40348611002e000c29e80bf00860902034c0030171016e04d8000809304240964025851600a2001c069000607c4010400380d20054001802500c20124034814100b6037403682870311016e01094b10132008407a8081029204fc86b805b02dd01a6001814100c2132c06b810080c30504121806d020e065a02dc343047603e40a781510229000e001849100d2000c014814100da0b7c16c4003802a00fc0d980f9039a05040368003092a07cc083856b00b6082c0d7405b88f211dc00a814101c601c2001c545039a00fc001814100da01a402d86710cee07cc08380850ad606ba02dc03f03660054065805b07a2077202dc0490282038c0e6805b00d200fc0d9806d002a070406780c100de025403081ff00e3095c078406f809200fc0d981c1019e40640014069858a0b0c7774063825a00fa02cc06701b9001e003926880a3001c081404b800e072201dc007047900ce0038e588053001c0f04015826200fa004c4cf00be055c06d82b5019a4042003c009000e06140344009802a047c004803f003b01cc096818c801301b40a0801d002a00fc004812700ee01ec02281390266051c24884cb27ae028c05f928c801301b40a0801d002a00cc24884cb27ae002406180c9005202fc1b692ac801300540a0801d000e01140998147005200240a280c527ea08cc108403380da050400e80150272035406180c9005300a405f928d06da436c05140298996124433085a1263e031200ec2550029005e0f48152802302dc0b740078022001c00e80c3002d007600a8007002206a412a80d5003a03e40c181530976001c00a8011049e03740f482bf01e90076064803b025d004600a8007049e095424884cb27ae004495483050cbe039c2ee4011823e095405f933904b5001e00881530066005400e82190022184426f800701ea16f46c9816f02e6132c025830d00a205b435a80590686039425082ad057636f49548187034e00a40ca809680a3005426580f5016a131c26f928d1cca0de431c83e31a0a1f1c91f88430d7a0282003c0151aa6007400a800706f221d2003c015000e03ac0b7816b1e9e1d043e394b701d2084a00ec01d0c72004400a8491099611549548145002a1244265808b017d00760088033003a05bc00a80510cbe4fd49548145024202fa028c16b01ea08fc35080510d8a21143a1914702a501463088088803b00440198611002a137c0b9849109960074186816d02b612dc036824500a215a40db401d8d56197c9fa801d2552051405f405982e603ac186815a80a30d0c250817303aa00cc008861100da09140388239020a04f40528cd08023036405580d900de0bb4008805102820384323806305b6039c059800d01620162031c173075e0d0c06381748023018c07a80df0276226c008816e81cb0d0c0bb40df802a01bc01c80d900c603d426480070c72037c09d801102de08b40b5881b01561cec3a282ed02821e1c42382910d860a642db82ff046e010206fc63901c202ae036824503bd004600a806f0932133426f82170baa39740a181730686004400d84a1018e12dc079811680df036403180f500d20054266803309be124410b85d5015618e4732814301be05cc1a180110942057407284b70026092c23f8481023201ba06fc0151cca04ec24881f30aca18440b7881b05de1cfc11791ed270a050428782dd05cd02ae00a84910066018c07a81f301b2122c2b280df02de3fbc055889a81bf0054248821703e603d4264800700221a6c35882250de90366124801480c7005403181cd10e9018e06c80eb013200540b481f3006605bc3518063082e037a034d19f002900ce00a80dd0066) (ReplayFast.packedGroup 5 0x1c01782090a4e05340d0802d00a2001413581f70355009e00b8007005e082401b814d0066012c013804d074618243a98e3704d613c468d404d80660672013c14d000e00dc0178209002e00cc025852704d6009c63f8c93005a014400281f6804f149c30480270eb21c2c04d8075009e335a025c55d192e349c6948cdd0216012a019c007005e08240a6814b0aba0192017c033000e00dc0a5812d1a6600cc0968085029634c41358033025a001c0a6814b009a34b40178ce2809b052c019812d0246342a019c007006e052c019801700de05ea019c007006e05340a5855d002e013404e826b194a02846488ca71906328c017c02f12f200ca050c55d119e028466a8d1304063452050c9510e0a1c1c71b87110066034204ec0371b0a32ac68b8cef005e08544a88f11006501360a5812503f209dc6994007829606b40a68007009a32140968ce4809b001c0a6801719e60e8c1079271009a33640928ce4800f001c293814b0aba005c04e4065824a01b40328230813b074c0d281b1037e042c02840078a4e001c091819a80df1574037409b917e014204bc017240100ae0108060802b00540158166801302d4004407d80fa002200fc01f017d025600f80b300110236004801f0161022e004801f015d02260558008810b007c04640838012007c054407b8012007c0524079803e028c00440778012007c04d400b803e002c004407382260022000c001001101c696c800880d323dc00440678012007c03d406382f2002202ec01f00ee002202dc009003e01ca02cc009003e01c202acfb30011014e004801f12d101262bf8008808f002400f922c8077451400440378c2e002201ac567001100ae145800880470a1c00440218b7a002200ec01f1caa002200cce530011004e2b48008801f1594004400d803e076a004c029001a03d400c8081003e00740078059007e004c02e808b028e07f4010800900d9008602a801c8027007c04486a7012e02740f98053003a003c2a1802301fe016c036828505c20b146d0400d80260084006803b031d004e009801903c9004e01f802103120c9c0068043003e007401a802b021e063401b81fd00b2004c02440218042007403682850311008604881410d7200640418080803300742738014801b007c00e800f00d20084033822301ee02141a48481097603f40cf8047003204d404a811d247e14d400680b680c3007c0a9401d807e018400b801c80c304b400b81d704b10076030806300da00740fa406184b204ac03c8061027101e609680a0807b0b8c014402180f20082012c69924be093200fc03d1f9e009400f40b785e602f2004c00901b9))) (q (ReplayFast.packedGroup 4 0x14ec29980070d21004e006803f0352002e0968000801302040ec820d0016017c35c8009002a01140488087007e04ac03c400983e6002c10680070012087410d84c523821fac3e287e91d5a1f9c75b848701f2006c10f803d00d201cc690871b01d9002e26281f323821fa4756803a801304c40c08d4e800f1ae4001c00301ea0016015817e8007001403b85a9000614fc00382c32552011c22b847502c2025404680fb08250016002800902c9001600281f3006a003c006806d00fe00b2002c00905da005c036801302be0164012800d000a04cc09481f880130174004805301cd002602e85ab0012016c299800700f60b0c0018e288013089c099400785ba18e432c80270aba03d40f98683105600641138083015a001c005800900b9001e00380210469002e0138019044e020c05681ef0c720b742ae80f50cb207cc34188331dce20ac29a80c9005e007c1b6800b1b16373c11a806a805f009c00c822b005b047c00040198cb2009c29a8089013e0062013c2c5004e14ec073801c804f009c00682c5008204a409581f904d60122013c2c50105002e07a93a10015003600a8028800f00540064005805e149c0038209000a009c01b814d037a005c0e281b90ea638dc4bd826b0395009e0478050800b001c01b8027024604b468780270246) (q (ReplayFast.packedGroup 3 0x34005803e8003000407a40079db200a2002d2d30051000e1968028800300140048061000e022c00a803b0d4220ec0018061002e000426f84c50d7204b4279812b0376068c0e1819903ae0f64299879702c6019a001c0290002004c0018039017607ca001c0290d72000c93e80150026010a00ac08b002a01b401480230d72000c16f8da0802b1ae4001809102e20504094809300ba0812003c029000e0002004c0290002005408f4007802a0942000c029002a0184004802102fe1ae4003801d0b5601640008129032604cc114807c8013018400486b900061a4431c8071108a3b9c6ed8080800f0184004802102fe) (ReplayFast.packedGroup 2 0x4004800d023d000600a8013000e00040078667000a20a43e2806301de000c96a400180160002003c001000e002e04b81f2800f003c0088099001200040058013007a094c05386390b6e1a0c02a88290bce386c018800700ad005600682510011004600880988017002426780008013)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35755 : (runProg 6 (evenMask 217) (s35755,get4 s35755 0) p35755).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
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
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1597 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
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
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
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
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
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
  have Z2219 := (m.upC 42 0 [46, 34] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z3942 := (m.poolC true [37] [16, 32] 0 1 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4141 := (m.poolC true [13, 26] [16] 0 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4143 := (m.poolC true [13, 26] [32] 0 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4321 := (m.poolC true [21, 26] [16] 0 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4323 := (m.poolC true [21, 26] [32] 0 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4342 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4473 := (m.poolC true [26, 31] [16] 0 0 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4475 := (m.poolC true [26, 31] [32] 0 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 35, 38] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6261 := (m.poolC false [15, 30] [40] 0 0 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6465 := (m.poolC false [23, 33] [40] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6565 := (m.poolC false [27, 63] [40] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6685 := (m.poolC false [51, 63] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h12 h16 h22 h27 h30 h64 h76 h78 h87 h88 h90 h91 h104 h106 h128
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u40 := (R u104 Z2049 104)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s35755 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3794,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z998,Z4868,Z998,Z998⟩,⟨Z2008,Z5746,Z2008,Z2008⟩,Z2821⟩,⟨⟨(R Z188 u76 76),(R (R (R Z4142 u27 27) u78 78) u91 91),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z5161 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u107 Z2240 107),(R Z6715 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3073 u64 64)⟩,⟨⟨(R u87 Z343 87),(R (R Z4469 u27 27) u91 91),(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1506,Z5296,Z1506,Z1506⟩,⟨(R u49 Z2505 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3337⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4722,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R u106 Z1768 106),(R Z5500 u22 22),(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨Z2667,(R (R (R Z7460 u30 30) u64 64) u128 128),Z2667,Z2667⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3831,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1024,(R Z5065 u78 78),Z1024,Z1024⟩,⟨(R u104 Z2082 104),Z5773,(R u104 Z2082 104),(R u104 Z2082 104)⟩,(R (R Z2866 u40 40) u64 64)⟩,⟨⟨(R u65 Z227 65),Z4190,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u90 Z1286 90),(R Z5187 u78 78),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨(R u45 Z2301 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u45 Z3115 45)⟩,⟨⟨Z384,(R (R Z4498 u27 27) u91 91),Z384,Z384⟩,⟨Z1560,(R (R Z5360 u27 27) u91 91),Z1560,Z1560⟩,⟨(R u49 Z2523 49),(R (R Z7136 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3393⟩,⟨⟨Z774,(R Z4767 u78 78),Z774,Z774⟩,⟨Z1847,(R (R Z5664 u27 27) u91 91),Z1847,Z1847⟩,⟨(R u49 Z2693 49),(R (R (R Z7651 u64 64) u88 88) u128 128),(R u49 Z2693 49),(R u49 Z2693 49)⟩,Z3618⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3876,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u87 Z1070 87),(R (R Z5094 u22 22) u78 78),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨(R u104 Z2098 104),Z5836,(R u104 Z2098 104),(R u104 Z2098 104)⟩,(R (R Z2971 u26 26) u42 42)⟩,⟨⟨(R Z273 u22 22),Z4242,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨(R u90 Z1346 90),(R Z5214 u22 22),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u45 Z2332 45),(R (R Z6847 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R (R Z3181 u30 30) u64 64)⟩,⟨⟨(R (R Z484 u26 26) u42 42),Z4556,(R (R Z484 u26 26) u42 42),(R (R Z484 u26 26) u42 42)⟩,⟨Z1608,Z5416,Z1608,Z1608⟩,⟨(R u113 Z2556 113),(R (R (R Z7334 u16 16) u30 30) u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3455⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4802 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u104 Z1882 104),(R (R Z5684 u27 27) u91 91),(R u104 Z1882 104),(R u104 Z1882 104)⟩,⟨Z2762,(R (R (R Z7781 u30 30) u64 64) u128 128),Z2762,Z2762⟩,Z3670⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3990 u22 22),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1145 u88 88),(R Z5138 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨(R u43 Z2216 43),(R (R Z6097 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R u106 (R u90 Z2992 90) 106)⟩,⟨⟨Z305,(R (R (R Z4324 u22 22) u27 27) u91 91),Z305,Z305⟩,⟨Z1431,Z5264,Z1431,Z1431⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3250⟩,⟨⟨(R (R u12 Z591 12) u16 16),Z4632,(R (R u12 Z591 12) u16 16),(R (R u12 Z591 12) u16 16)⟩,⟨(R Z1672 u88 88),(R Z5460 u22 22),(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨Z2636,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2636,Z2636⟩,Z3501⟩,⟨⟨(R (R Z958 u23 23) u27 27),(R (R Z4846 u27 27) u91 91),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R Z1965 u40 40),(R (R Z5706 u27 27) u91 91),(R Z1965 u40 40),(R Z1965 u40 40)⟩,Z2783,Z3735⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3810,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z4888,Z1002,Z1002⟩,⟨(R Z2020 u40 40),Z5754,(R Z2020 u40 40),(R Z2020 u40 40)⟩,(R u87 Z2831 87)⟩,⟨⟨(R Z192 u76 76),(R Z4148 u78 78),(R Z192 u76 76),(R Z192 u76 76)⟩,⟨Z1220,(R Z5169 u78 78),Z1220,Z1220⟩,⟨(R u43 (R u12 Z2249 12) 43),(R Z6722 u30 30),(R u43 (R u12 Z2249 12) 43),(R u43 (R u12 Z2249 12) 43)⟩,(R Z3078 u64 64)⟩,⟨⟨Z353,(R (R Z4473 u27 27) u91 91),Z353,Z353⟩,⟨Z1515,Z5307,Z1515,Z1515⟩,⟨(R u113 Z2509 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3353⟩,⟨⟨(R Z746 u16 16),(R Z4751 u78 78),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u106 Z1775 106),(R Z5505 u22 22),(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨Z2671,(R (R Z7482 u64 64) u128 128),Z2671,Z2671⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3858,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1031,(R Z5070 u78 78),Z1031,Z1031⟩,⟨(R u104 Z2086 104),Z5783,(R u104 Z2086 104),(R u104 Z2086 104)⟩,(R u104 Z2878 104)⟩,⟨⟨(R u65 Z239 65),(R Z4196 u22 22),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u90 Z1334 90),(R Z5191 u78 78),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R u45 Z2309 45),Z6788,(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u104 Z392 104),(R (R Z4502 u27 27) u91 91),(R u104 Z392 104),(R u104 Z392 104)⟩,⟨Z1575,Z5370,Z1575,Z1575⟩,⟨(R u49 Z2527 49),Z7164,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3415⟩,⟨⟨Z812,Z4774,Z812,Z812⟩,⟨Z1861,(R (R Z5669 u27 27) u91 91),Z1861,Z1861⟩,⟨(R u113 Z2713 113),(R Z7678 u88 88),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3633⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1077,(R (R Z5099 u22 22) u78 78),Z1077,Z1077⟩,⟨(R u45 (R u43 Z2113 43) 45),Z5852,(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,(R u106 Z2978 106)⟩,⟨⟨Z285,Z4252,Z285,Z285⟩,⟨(R u90 Z1350 90),(R Z5219 u22 22),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u45 Z2339 45),(R (R Z6862 u64 64) u128 128),(R u45 Z2339 45),(R u45 Z2339 45)⟩,(R Z3205 u128 128)⟩,⟨⟨(R u43 (R u12 Z516 12) 43),Z4574,(R u43 (R u12 Z516 12) 43),(R u43 (R u12 Z516 12) 43)⟩,⟨(R u87 Z1618 87),(R (R (R Z5445 u22 22) u27 27) u91 91),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2576 49),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3462⟩,⟨⟨(R (R Z904 u22 22) u26 26),(R Z4808 u22 22),(R (R Z904 u22 22) u26 26),(R (R Z904 u22 22) u26 26)⟩,⟨(R u45 Z1892 45),(R (R Z5689 u27 27) u91 91),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2770,(R (R (R Z7796 u30 30) u64 64) u128 128),Z2770,Z2770⟩,Z3677⟩⟩,⟨⟨⟨(R u12 Z150 12),(R (R Z4003 u27 27) u91 91),(R u12 Z150 12),(R u12 Z150 12)⟩,⟨(R u87 Z1186 87),(R Z5143 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u43 Z2221 43),(R (R (R Z6292 u16 16) u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,(R u43 Z3007 43)⟩,⟨⟨(R Z321 u23 23),(R Z4340 u22 22),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u90 Z1450 90),Z5268,(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨(R (R Z2456 u40 40) u64 64),Z6932,(R (R Z2456 u40 40) u64 64),(R (R Z2456 u40 40) u64 64)⟩,(R Z3261 u128 128)⟩,⟨⟨(R u45 Z627 45),Z4648,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1676 u88 88) u128 128),(R Z5476 u22 22),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨Z2647,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2647,Z2647⟩,Z3519⟩,⟨⟨(R u87 Z969 87),Z4850,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨(R u104 Z1970 104),Z5712,(R u104 Z1970 104),(R u104 Z1970 104)⟩,Z2789,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3817,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1006,Z4902,Z1006,Z1006⟩,⟨Z2038,Z5760,Z2038,Z2038⟩,Z2840⟩,⟨⟨(R u1 Z200 1),(R Z4158 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5174 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6733,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,(R Z3100 u128 128)⟩,⟨⟨Z365,(R (R Z4480 u27 27) u91 91),Z365,Z365⟩,⟨(R u90 Z1546 90),(R (R (R Z5315 u22 22) u27 27) u91 91),(R u90 Z1546 90),(R u90 Z1546 90)⟩,⟨(R u113 Z2513 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3373⟩,⟨⟨Z751,(R Z4757 u78 78),Z751,Z751⟩,⟨(R u43 Z1789 43),(R (R Z5655 u27 27) u91 91),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨Z2676,(R (R (R Z7511 u64 64) u88 88) u128 128),Z2676,Z2676⟩,Z3610⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3862,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1038 u88 88),(R Z5078 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u104 Z2090 104),Z5787,(R u104 Z2090 104),(R u104 Z2090 104)⟩,(R u113 Z2921 113)⟩,⟨⟨Z256,(R (R Z4208 u27 27) u91 91),Z256,Z256⟩,⟨(R u90 Z1338 90),Z5199,(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u109 Z2315 109),Z6796,(R u109 Z2315 109),(R u109 Z2315 109)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u1 Z414 1),(R (R Z4508 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R (R Z1593 u23 23) u27 27),Z5378,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u49 Z2532 49),(R Z7300 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3433⟩,⟨⟨(R (R Z825 u76 76) u78 78),Z4782,(R (R Z825 u76 76) u78 78),(R (R Z825 u76 76) u78 78)⟩,⟨Z1873,(R (R Z5675 u27 27) u91 91),Z1873,Z1873⟩,⟨(R u113 Z2720 113),(R (R Z7729 u64 64) u128 128),(R u113 Z2720 113),(R u113 Z2720 113)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3884,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1126,(R (R (R Z5129 u27 27) u78 78) u91 91),Z1126,Z1126⟩,⟨(R u106 (R Z2202 u105 105) 106),Z5868,(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,(R u106 Z2984 106)⟩,⟨⟨(R Z295 u78 78),Z4280,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u90 Z1354 90),(R (R Z5249 u27 27) u91 91),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6883 u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,Z3209⟩,⟨⟨(R u107 Z556 107),Z4592,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1646 u16 16) u30 30),(R (R (R Z5450 u22 22) u27 27) u91 91),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u113 Z2603 113),(R (R Z7362 u16 16) u30 30),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩,⟨⟨Z921,(R Z4812 u22 22),Z921,Z921⟩,⟨(R u109 Z1925 109),(R (R Z5698 u27 27) u91 91),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2775,(R (R Z7831 u64 64) u128 128),Z2775,Z2775⟩,Z3683⟩⟩,⟨⟨⟨Z160,Z4012,Z160,Z160⟩,⟨(R u87 Z1190 87),(R Z5147 u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨(R u43 Z2225 43),(R (R Z6565 u64 64) u128 128),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u107 Z3031 107)⟩,⟨⟨Z328,(R Z4356 u22 22),Z328,Z328⟩,⟨(R (R Z1464 u76 76) u91 91),Z5274,(R (R Z1464 u76 76) u91 91),(R (R Z1464 u76 76) u91 91)⟩,⟨(R (R (R Z2460 u16 16) u40 40) u64 64),(R Z6950 u30 30),(R (R (R Z2460 u16 16) u40 40) u64 64),(R (R (R Z2460 u16 16) u40 40) u64 64)⟩,Z3318⟩,⟨⟨(R u109 Z659 109),Z4699,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5481 u22 22),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2652,(R (R Z7410 u64 64) u128 128),Z2652,Z2652⟩,Z3545⟩,⟨⟨Z990,Z4858,Z990,Z990⟩,⟨(R u104 Z1982 104),Z5721,(R u104 Z1982 104),(R u104 Z1982 104)⟩,Z2801,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3826,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1017,(R (R (R Z5061 u27 27) u78 78) u91 91),Z1017,Z1017⟩,⟨(R u104 Z2078 104),Z5767,(R u104 Z2078 104),(R u104 Z2078 104)⟩,Z2853⟩,⟨⟨(R u1 Z213 1),(R Z4176 u78 78),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1254,(R Z5183 u78 78),Z1254,Z1254⟩,⟨(R u107 Z2274 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R Z3104 u128 128)⟩,⟨⟨(R (R Z379 u16 16) u40 40),(R (R Z4494 u27 27) u91 91),(R (R Z379 u16 16) u40 40),(R (R Z379 u16 16) u40 40)⟩,⟨(R u90 Z1552 90),(R (R Z5355 u27 27) u91 91),(R u90 Z1552 90),(R u90 Z1552 90)⟩,⟨(R u113 Z2517 113),(R Z7086 u30 30),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3382⟩,⟨⟨Z756,(R Z4761 u78 78),Z756,Z756⟩,⟨(R u107 Z1819 107),(R (R Z5660 u27 27) u91 91),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2680,(R (R (R Z7538 u30 30) u64 64) u128 128),Z2680,Z2680⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3868,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1063 u22 22) u23 23),(R Z5087 u78 78),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u104 Z2094 104),Z5813,(R u104 Z2094 104),(R u104 Z2094 104)⟩,Z2946⟩,⟨⟨(R Z268 u22 22),Z4224,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨(R u90 Z1342 90),Z5206,(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u109 Z2326 109),(R (R Z6820 u30 30) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3158⟩,⟨⟨(R Z455 u105 105),(R (R Z4512 u27 27) u91 91),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨Z1601,Z5389,Z1601,Z1601⟩,⟨(R u113 Z2552 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3439⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4794,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1877,(R (R Z5679 u27 27) u91 91),Z1877,Z1877⟩,⟨Z2736,(R (R (R Z7740 u30 30) u64 64) u128 128),Z2736,Z2736⟩,Z3656⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3942,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1140,(R (R (R Z5134 u27 27) u78 78) u91 91),Z1140,Z1140⟩,⟨(R u106 (R Z2206 u105 105) 106),Z5953,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,(R u106 (R u90 Z2988 90) 106)⟩,⟨⟨(R Z299 u78 78),Z4308,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u90 Z1358 90),(R (R Z5254 u27 27) u91 91),(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6889 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R Z3234 u64 64)⟩,⟨⟨(R (R u12 Z586 12) u16 16),Z4611,(R (R u12 Z586 12) u16 16),(R (R u12 Z586 12) u16 16)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5455 u22 22),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2616 113),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3495⟩,⟨⟨(R u90 Z926 90),(R (R Z4841 u27 27) u91 91),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1950,(R (R Z5702 u27 27) u91 91),Z1950,Z1950⟩,Z2779,Z3716⟩⟩,⟨⟨⟨Z177,Z4048,Z177,Z177⟩,⟨(R u87 Z1194 87),(R Z5153 u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u107 Z2230 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R Z3047 u91 91)⟩,⟨⟨(R u87 Z334 87),(R Z4364 u22 22),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1479,Z5282,Z1479,Z1479⟩,⟨(R u49 Z2490 49),(R Z7002 u30 30),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3325⟩,⟨⟨(R Z665 u78 78),Z4712,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1731,(R Z5490 u22 22),Z1731,Z1731⟩,⟨Z2662,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2662,Z2662⟩,Z3550⟩,⟨⟨Z994,Z4864,Z994,Z994⟩,⟨Z1986,Z5736,Z1986,Z1986⟩,Z2815,Z3771⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3795,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z999,Z4874,Z999,Z999⟩,⟨Z2012,Z5747,Z2012,Z2012⟩,(R u87 Z2822 87)⟩,⟨⟨(R Z189 u76 76),(R (R (R Z4143 u27 27) u78 78) u91 91),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R (R u87 Z1199 87) u88 88),(R Z5163 u78 78),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6716,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,(R Z3074 u64 64)⟩,⟨⟨Z344,(R (R Z4470 u27 27) u91 91),Z344,Z344⟩,⟨Z1507,Z5304,Z1507,Z1507⟩,⟨(R u113 Z2506 113),(R (R Z7030 u64 64) u128 128),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3339⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4724,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u106 Z1771 106),(R Z5502 u22 22),(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨Z2668,(R (R Z7467 u64 64) u128 128),Z2668,Z2668⟩,Z3560⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3842,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1025,(R Z5066 u78 78),Z1025,Z1025⟩,⟨(R u104 Z2083 104),Z5779,(R u104 Z2083 104),(R u104 Z2083 104)⟩,Z2867⟩,⟨⟨(R u65 Z232 65),(R Z4193 u22 22),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u90 Z1287 90),(R Z5188 u78 78),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨(R u45 Z2306 45),Z6779,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u45 Z3121 45)⟩,⟨⟨(R u104 Z386 104),(R (R Z4499 u27 27) u91 91),(R u104 Z386 104),(R u104 Z386 104)⟩,⟨(R u90 Z1563 90),(R (R Z5361 u27 27) u91 91),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R u49 Z2524 49),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩,Z3395⟩,⟨⟨Z775,(R Z4769 u22 22),Z775,Z775⟩,⟨Z1853,(R (R Z5665 u27 27) u91 91),Z1853,Z1853⟩,⟨(R u49 Z2694 49),(R (R Z7653 u30 30) u88 88),(R u49 Z2694 49),(R u49 Z2694 49)⟩,Z3619⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3877,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u87 Z1071 87),(R (R Z5095 u22 22) u78 78),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R u104 Z2099 104),Z5845,(R u104 Z2099 104),(R u104 Z2099 104)⟩,Z2973⟩,⟨⟨Z276,Z4243,Z276,Z276⟩,⟨(R u90 Z1347 90),(R Z5215 u22 22),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u45 Z2333 45),(R Z6851 u30 30),(R u45 Z2333 45),(R u45 Z2333 45)⟩,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨(R u106 (R u90 Z495 90) 106),Z4558,(R u106 (R u90 Z495 90) 106),(R u106 (R u90 Z495 90) 106)⟩,⟨(R u87 Z1612 87),Z5417,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2557 113),(R (R Z7338 u16 16) u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3456⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4804 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1883,(R (R Z5685 u27 27) u91 91),Z1883,Z1883⟩,⟨Z2764,(R (R (R Z7790 u30 30) u64 64) u128 128),Z2764,Z2764⟩,Z3671⟩⟩,⟨⟨⟨Z139,(R Z3992 u22 22),Z139,Z139⟩,⟨Z1146,(R Z5139 u78 78),Z1146,Z1146⟩,⟨(R u43 Z2217 43),(R (R Z6257 u16 16) u30 30),(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z2999⟩,⟨⟨Z309,(R Z4326 u22 22),Z309,Z309⟩,⟨(R u12 Z1432 12),Z5265,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3255⟩,⟨⟨Z618,Z4640,Z618,Z618⟩,⟨(R (R Z1673 u88 88) u128 128),(R Z5461 u22 22),(R (R Z1673 u88 88) u128 128),(R (R Z1673 u88 88) u128 128)⟩,⟨Z2639,(R Z7392 u16 16),Z2639,Z2639⟩,Z3505⟩,⟨⟨(R Z959 u23 23),(R (R Z4847 u27 27) u91 91),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R Z1966 u40 40),(R (R Z5707 u27 27) u91 91),(R Z1966 u40 40),(R Z1966 u40 40)⟩,Z2784,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3811,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1003,Z4897,Z1003,Z1003⟩,⟨(R Z2021 u40 40),Z5757,(R Z2021 u40 40),(R Z2021 u40 40)⟩,(R u87 Z2832 87)⟩,⟨⟨(R Z193 u76 76),(R Z4150 u78 78),(R Z193 u76 76),(R Z193 u76 76)⟩,⟨Z1221,(R Z5170 u78 78),Z1221,Z1221⟩,⟨(R u43 Z2250 43),Z6724,(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3087⟩,⟨⟨Z354,(R (R Z4474 u27 27) u91 91),Z354,Z354⟩,⟨Z1516,Z5310,Z1516,Z1516⟩,⟨(R u113 Z2510 113),(R Z7053 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3357⟩,⟨⟨(R Z747 u16 16),(R Z4752 u78 78),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u106 Z1777 106),(R Z5507 u22 22),(R u106 Z1777 106),(R u106 Z1777 106)⟩,⟨Z2672,(R (R Z7485 u64 64) u128 128),Z2672,Z2672⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3859,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1035,(R Z5071 u78 78),Z1035,Z1035⟩,⟨(R u104 Z2087 104),Z5784,(R u104 Z2087 104),(R u104 Z2087 104)⟩,(R (R Z2888 u88 88) u128 128)⟩,⟨⟨Z244,(R (R Z4205 u27 27) u91 91),Z244,Z244⟩,⟨(R u90 Z1335 90),(R Z5192 u78 78),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R u45 Z2310 45),Z6790,(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u104 Z394 104),(R (R Z4503 u27 27) u91 91),(R u104 Z394 104),(R u104 Z394 104)⟩,⟨Z1576,Z5373,Z1576,Z1576⟩,⟨(R u49 Z2528 49),(R (R (R Z7264 u30 30) u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3418⟩,⟨⟨Z813,Z4775,Z813,Z813⟩,⟨(R Z1862 u40 40),(R (R Z5670 u27 27) u91 91),(R Z1862 u40 40),(R Z1862 u40 40)⟩,⟨(R u113 Z2714 113),(R (R (R Z7681 u64 64) u88 88) u128 128),(R u113 Z2714 113),(R u113 Z2714 113)⟩,Z3635⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R u87 Z1082 87),(R (R Z5101 u22 22) u78 78),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5864,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,(R u90 Z2979 90)⟩,⟨⟨Z289,(R (R Z4266 u27 27) u91 91),Z289,Z289⟩,⟨(R u90 Z1351 90),(R Z5221 u22 22),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6874,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,(R Z3206 u128 128)⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4576,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨(R Z1621 u91 91),(R (R (R Z5446 u22 22) u27 27) u91 91),(R Z1621 u91 91),(R Z1621 u91 91)⟩,⟨(R u49 Z2579 49),(R (R (R Z7352 u16 16) u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3463⟩,⟨⟨(R Z906 u22 22),(R Z4809 u22 22),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨Z1913,(R (R Z5690 u27 27) u91 91),Z1913,Z1913⟩,⟨Z2771,(R (R Z7811 u64 64) u128 128),Z2771,Z2771⟩,Z3679⟩⟩,⟨⟨⟨(R u12 Z152 12),(R (R Z4004 u27 27) u91 91),(R u12 Z152 12),(R u12 Z152 12)⟩,⟨(R u87 Z1187 87),(R Z5144 u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u43 Z2222 43),(R (R Z6457 u30 30) u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u43 Z3011 43)⟩,⟨⟨(R Z323 u23 23),(R Z4342 u22 22),(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u90 Z1452 90),Z5269,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R (R Z2457 u16 16) u40 40),Z6939,(R (R Z2457 u16 16) u40 40),(R (R Z2457 u16 16) u40 40)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u45 Z628 45),Z4662,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1677 u88 88) u128 128),(R Z5477 u22 22),(R (R Z1677 u88 88) u128 128),(R (R Z1677 u88 88) u128 128)⟩,⟨Z2648,(R Z7399 u88 88),Z2648,Z2648⟩,Z3521⟩,⟨⟨(R u87 Z981 87),Z4852,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u104 Z1972 104),Z5713,(R u104 Z1972 104),(R u104 Z1972 104)⟩,Z2792,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3818,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1007,Z4903,Z1007,Z1007⟩,⟨Z2048,Z5763,Z2048,Z2048⟩,Z2841⟩,⟨⟨(R u1 Z201 1),(R Z4160 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1225 u22 22) u23 23),(R Z5175 u78 78),(R (R Z1225 u22 22) u23 23),(R (R Z1225 u22 22) u23 23)⟩,⟨(R u107 (R u106 Z2270 106) 107),Z6734,(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R Z375 u16 16) u40 40),(R (R Z4484 u27 27) u91 91),(R (R Z375 u16 16) u40 40),(R (R Z375 u16 16) u40 40)⟩,⟨Z1547,(R (R Z5352 u27 27) u91 91),Z1547,Z1547⟩,⟨(R u113 Z2514 113),Z7068,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3375⟩,⟨⟨Z752,(R Z4758 u78 78),Z752,Z752⟩,⟨(R u43 Z1793 43),(R (R Z5656 u27 27) u91 91),(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨Z2677,Z7526,Z2677,Z2677⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3863,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1040 u88 88),(R Z5079 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨(R u104 Z2091 104),Z5788,(R u104 Z2091 104),(R u104 Z2091 104)⟩,(R u113 Z2928 113)⟩,⟨⟨Z258,Z4212,Z258,Z258⟩,⟨(R u90 Z1339 90),Z5200,(R u90 Z1339 90),(R u90 Z1339 90)⟩,⟨(R u109 Z2316 109),Z6801,(R u109 Z2316 109),(R u109 Z2316 109)⟩,(R u109 Z3150 109)⟩,⟨⟨Z429,(R (R Z4509 u27 27) u91 91),Z429,Z429⟩,⟨(R (R Z1594 u23 23) u27 27),Z5379,(R (R Z1594 u23 23) u27 27),(R (R Z1594 u23 23) u27 27)⟩,⟨(R u113 Z2549 113),(R Z7304 u16 16),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3434⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R Z4787 u27 27) u91 91),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R u104 Z1874 104),(R (R Z5676 u27 27) u91 91),(R u104 Z1874 104),(R u104 Z1874 104)⟩,⟨(R u113 Z2726 113),(R Z7734 u30 30),(R u113 Z2726 113),(R u113 Z2726 113)⟩,Z3652⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3885,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1127,(R (R (R Z5130 u27 27) u78 78) u91 91),Z1127,Z1127⟩,⟨(R u106 (R Z2203 u105 105) 106),Z5869,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,(R u90 Z2985 90)⟩,⟨⟨Z296,Z4284,Z296,Z296⟩,⟨(R u90 Z1355 90),(R (R Z5250 u27 27) u91 91),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u109 (R u106 Z2361 106) 109),(R Z6885 u16 16),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,(R Z3210 u128 128)⟩,⟨⟨(R (R Z559 u76 76) u91 91),Z4604,(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5451 u22 22) u27 27) u91 91),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2604 113),(R (R Z7365 u16 16) u30 30),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩,⟨⟨Z922,(R (R Z4838 u27 27) u91 91),Z922,Z922⟩,⟨(R u109 Z1930 109),(R (R Z5699 u27 27) u91 91),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2776,(R (R Z7845 u64 64) u128 128),Z2776,Z2776⟩,Z3684⟩⟩,⟨⟨⟨(R u12 Z161 12),Z4032,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u87 Z1191 87),(R Z5148 u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u107 Z2227 107),(R (R (R Z6597 u30 30) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u107 Z3033 107)⟩,⟨⟨(R u87 Z329 87),(R Z4357 u22 22),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1466,Z5275,Z1466,Z1466⟩,⟨(R u104 Z2476 104),(R Z6975 u88 88),(R u104 Z2476 104),(R u104 Z2476 104)⟩,Z3321⟩,⟨⟨(R u109 Z660 109),Z4700,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5483 u22 22),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2659,(R Z7424 u88 88),Z2659,Z2659⟩,Z3546⟩,⟨⟨Z991,Z4859,Z991,Z991⟩,⟨(R u104 Z1983 104),Z5723,(R u104 Z1983 104),(R u104 Z1983 104)⟩,Z2804,Z3764⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3828,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1018,(R Z5062 u78 78),Z1018,Z1018⟩,⟨(R u104 Z2079 104),Z5770,(R u104 Z2079 104),(R u104 Z2079 104)⟩,(R (R Z2861 u40 40) u64 64)⟩,⟨⟨(R u65 Z221 65),(R Z4180 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z5184 u78 78),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨(R u107 Z2276 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3105⟩,⟨⟨Z380,(R (R Z4495 u27 27) u91 91),Z380,Z380⟩,⟨Z1554,(R (R Z5356 u27 27) u91 91),Z1554,Z1554⟩,⟨(R u113 Z2518 113),Z7088,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3385⟩,⟨⟨Z758,(R Z4764 u78 78),Z758,Z758⟩,⟨(R u107 Z1827 107),(R (R Z5661 u27 27) u91 91),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2682 49),(R (R Z7560 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3615⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3873,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1064 u22 22) u23 23),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u104 Z2095 104),Z5814,(R u104 Z2095 104),(R u104 Z2095 104)⟩,Z2947⟩,⟨⟨(R Z270 u22 22),Z4236,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨(R u90 Z1343 90),(R (R (R Z5210 u22 22) u27 27) u91 91),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨(R u109 Z2327 109),(R Z6824 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3163⟩,⟨⟨Z459,Z4520,Z459,Z459⟩,⟨Z1602,Z5408,Z1602,Z1602⟩,⟨(R u113 Z2553 113),(R (R Z7323 u16 16) u30 30),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3451⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4795,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1879,(R (R Z5680 u27 27) u91 91),Z1879,Z1879⟩,⟨Z2742,(R (R Z7762 u64 64) u128 128),Z2742,Z2742⟩,Z3658⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3962,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z1142 u88 88),(R (R (R Z5135 u27 27) u78 78) u91 91),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨(R u43 Z2212 43),(R (R Z6025 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u106 Z2989 106)⟩,⟨⟨Z300,(R (R (R Z4321 u22 22) u27 27) u91 91),Z300,Z300⟩,⟨(R u90 Z1359 90),(R (R Z5255 u27 27) u91 91),(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6892 u30 30),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R Z3235 u64 64)⟩,⟨⟨(R (R u12 Z587 12) u16 16),Z4612,(R (R u12 Z587 12) u16 16),(R (R u12 Z587 12) u16 16)⟩,⟨Z1654,(R Z5456 u22 22),Z1654,Z1654⟩,⟨(R u113 Z2617 113),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3496⟩,⟨⟨(R u90 Z927 90),(R (R Z4842 u27 27) u91 91),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨Z1953,(R (R Z5703 u27 27) u91 91),Z1953,Z1953⟩,Z2780,Z3719⟩⟩,⟨⟨⟨Z179,(R Z4122 u78 78),Z179,Z179⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z5154 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u107 Z2236 107),(R (R Z6649 u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3052⟩,⟨⟨(R u87 Z336 87),(R Z4365 u22 22),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R Z1489 u30 30),Z5283,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u49 Z2491 49),(R Z7006 u30 30),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3326⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4716,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1754,(R Z5491 u22 22),Z1754,Z1754⟩,⟨Z2663,(R Z7444 u30 30),Z2663,Z2663⟩,Z3551⟩,⟨⟨Z995,Z4865,Z995,Z995⟩,⟨Z1988,Z5743,Z1988,Z1988⟩,(R u87 Z2817 87),Z3773⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3799,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1000,Z4875,Z1000,Z1000⟩,⟨(R Z2017 u40 40),Z5752,(R Z2017 u40 40),(R Z2017 u40 40)⟩,(R u87 Z2823 87)⟩,⟨⟨Z190,(R (R (R Z4144 u27 27) u78 78) u91 91),Z190,Z190⟩,⟨Z1218,(R Z5164 u78 78),Z1218,Z1218⟩,⟨(R u43 Z2247 43),(R Z6719 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R Z3075 u64 64)⟩,⟨⟨(R u87 Z346 87),(R (R Z4471 u27 27) u91 91),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1513,Z5305,Z1513,Z1513⟩,⟨(R u113 Z2507 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3351⟩,⟨⟨Z724,Z4728,Z724,Z724⟩,⟨(R u106 Z1772 106),(R Z5503 u22 22),(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨Z2669,Z7471,Z2669,Z2669⟩,Z3581⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3847,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1029,(R Z5068 u78 78),Z1029,Z1029⟩,⟨(R u104 Z2084 104),Z5781,(R u104 Z2084 104),(R u104 Z2084 104)⟩,(R u104 Z2869 104)⟩,⟨⟨(R u65 Z233 65),(R Z4194 u22 22),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u90 Z1290 90),(R Z5189 u78 78),(R u90 Z1290 90),(R u90 Z1290 90)⟩,⟨(R u45 Z2307 45),(R Z6781 u88 88),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u104 Z388 104),(R (R Z4500 u27 27) u91 91),(R u104 Z388 104),(R u104 Z388 104)⟩,⟨(R Z1569 u78 78),(R (R Z5362 u27 27) u91 91),(R Z1569 u78 78),(R Z1569 u78 78)⟩,⟨(R u49 Z2525 49),(R (R Z7151 u64 64) u128 128),(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3399⟩,⟨⟨Z776,(R (R Z4772 u27 27) u91 91),Z776,Z776⟩,⟨(R Z1858 u40 40),(R (R Z5667 u27 27) u91 91),(R Z1858 u40 40),(R Z1858 u40 40)⟩,⟨(R u113 Z2708 113),(R (R Z7655 u30 30) u88 88),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u87 Z1072 87),(R (R Z5097 u22 22) u78 78),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R u104 Z2100 104),Z5850,(R u104 Z2100 104),(R u104 Z2100 104)⟩,(R u106 Z2975 106)⟩,⟨⟨Z277,Z4244,Z277,Z277⟩,⟨(R u90 Z1348 90),(R Z5217 u22 22),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u45 Z2337 45),(R Z6854 u30 30),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3183 u30 30)⟩,⟨⟨(R u106 (R u90 Z505 90) 106),Z4560,(R u106 (R u90 Z505 90) 106),(R u106 (R u90 Z505 90) 106)⟩,⟨(R u87 Z1613 87),(R (R (R Z5443 u22 22) u27 27) u91 91),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2558 113),(R (R Z7339 u16 16) u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3458⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z4805 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1887,(R (R Z5686 u27 27) u91 91),Z1887,Z1887⟩,⟨Z2768,(R (R (R Z7793 u30 30) u64 64) u128 128),Z2768,Z2768⟩,Z3672⟩⟩,⟨⟨⟨Z141,(R (R Z4001 u27 27) u91 91),Z141,Z141⟩,⟨(R Z1147 u88 88),(R Z5140 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨(R u43 Z2218 43),(R Z6261 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,(R u43 Z3002 43)⟩,⟨⟨Z315,(R Z4328 u22 22),Z315,Z315⟩,⟨(R u12 Z1433 12),Z5266,(R u12 Z1433 12),(R u12 Z1433 12)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z6920 u16 16) u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u45 Z622 45),Z4644,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R Z1674 u128 128),(R Z5463 u22 22),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨Z2645,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2645,Z2645⟩,Z3506⟩,⟨⟨(R Z960 u27 27),(R (R Z4848 u27 27) u91 91),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R Z1967 u40 40),Z5708,(R Z1967 u40 40),(R Z1967 u40 40)⟩,Z2786,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3813,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1004,Z4900,Z1004,Z1004⟩,⟨Z2022,Z5758,Z2022,Z2022⟩,(R u87 Z2833 87)⟩,⟨⟨Z194,(R Z4152 u78 78),Z194,Z194⟩,⟨(R (R Z1222 u22 22) u23 23),(R Z5171 u78 78),(R (R Z1222 u22 22) u23 23),(R (R Z1222 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2251 12) 43),(R (R Z6730 u64 64) u128 128),(R u43 (R u12 Z2251 12) 43),(R u43 (R u12 Z2251 12) 43)⟩,Z3098⟩,⟨⟨Z356,(R (R Z4475 u27 27) u91 91),Z356,Z356⟩,⟨Z1517,Z5311,Z1517,Z1517⟩,⟨(R u113 Z2511 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3359⟩,⟨⟨(R Z748 u16 16),(R (R Z4753 u22 22) u78 78),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1780,(R (R Z5653 u27 27) u91 91),Z1780,Z1780⟩,⟨Z2674,(R Z7502 u88 88),Z2674,Z2674⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3860,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1036 u88 88),(R Z5072 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u104 Z2088 104),Z5785,(R u104 Z2088 104),(R u104 Z2088 104)⟩,(R u49 Z2902 49)⟩,⟨⟨Z247,(R (R Z4206 u27 27) u91 91),Z247,Z247⟩,⟨(R u90 Z1336 90),(R (R Z5196 u27 27) u91 91),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u45 Z2311 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u104 Z397 104),(R (R Z4504 u27 27) u91 91),(R u104 Z397 104),(R u104 Z397 104)⟩,⟨Z1582,Z5374,Z1582,Z1582⟩,⟨(R u49 Z2529 49),(R Z7293 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3420⟩,⟨⟨Z823,Z4780,Z823,Z823⟩,⟨(R Z1863 u40 40),(R (R Z5671 u27 27) u91 91),(R Z1863 u40 40),(R Z1863 u40 40)⟩,⟨(R u113 Z2718 113),(R (R (R Z7686 u64 64) u88 88) u128 128),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3882,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u87 Z1083 87),(R (R (R Z5127 u27 27) u78 78) u91 91),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5866,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u106 (R u90 Z2982 90) 106)⟩,⟨⟨Z292,(R (R Z4268 u27 27) u91 91),Z292,Z292⟩,⟨(R u90 Z1352 90),(R (R Z5247 u27 27) u91 91),(R u90 Z1352 90),(R u90 Z1352 90)⟩,⟨(R u109 Z2357 109),(R (R Z6877 u64 64) u128 128),(R u109 Z2357 109),(R u109 Z2357 109)⟩,(R Z3207 u128 128)⟩,⟨⟨(R u43 (R u12 Z521 12) 43),Z4582,(R u43 (R u12 Z521 12) 43),(R u43 (R u12 Z521 12) 43)⟩,⟨Z1625,(R (R (R Z5447 u22 22) u27 27) u91 91),Z1625,Z1625⟩,⟨(R u49 Z2588 49),(R (R Z7353 u16 16) u30 30),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3464⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z4810 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨(R u109 Z1918 109),(R (R Z5691 u27 27) u91 91),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2773,(R (R Z7814 u64 64) u128 128),Z2773,Z2773⟩,Z3680⟩⟩,⟨⟨⟨(R u12 Z158 12),Z4008,(R u12 Z158 12),(R u12 Z158 12)⟩,⟨(R u87 Z1188 87),(R Z5145 u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u43 Z2223 43),(R Z6465 u88 88),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u43 Z3016 43)⟩,⟨⟨(R Z324 u23 23),(R Z4350 u22 22),(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R u90 Z1454 90),Z5270,(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨(R (R Z2458 u16 16) u64 64),Z6941,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3263⟩,⟨⟨(R u45 Z634 45),Z4696,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1678,(R Z5478 u22 22),Z1678,Z1678⟩,⟨Z2650,Z7401,Z2650,Z2650⟩,Z3524⟩,⟨⟨(R Z986 u91 91),Z4856,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1975,Z5714,Z1975,Z1975⟩,Z2793,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3823,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1008,(R Z5057 u78 78),Z1008,Z1008⟩,⟨(R u104 Z2076 104),Z5765,(R u104 Z2076 104),(R u104 Z2076 104)⟩,Z2844⟩,⟨⟨(R u1 Z206 1),(R Z4172 u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1226 u23 23),(R Z5176 u78 78),(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨(R u107 (R u106 Z2271 106) 107),(R Z6739 u30 30),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,Z3102⟩,⟨⟨(R (R Z377 u16 16) u40 40),(R (R Z4488 u27 27) u91 91),(R (R Z377 u16 16) u40 40),(R (R Z377 u16 16) u40 40)⟩,⟨Z1549,(R (R Z5353 u27 27) u91 91),Z1549,Z1549⟩,⟨(R u113 Z2515 113),Z7075,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3378⟩,⟨⟨Z753,(R Z4759 u78 78),Z753,Z753⟩,⟨(R u43 Z1801 43),(R (R Z5658 u27 27) u91 91),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨Z2678,(R (R Z7530 u64 64) u128 128),Z2678,Z2678⟩,Z3612⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3864,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1041 u88 88),(R Z5081 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u104 Z2092 104),Z5799,(R u104 Z2092 104),(R u104 Z2092 104)⟩,(R u113 Z2934 113)⟩,⟨⟨Z262,Z4214,Z262,Z262⟩,⟨(R u90 Z1340 90),Z5204,(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u109 Z2317 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2317 109),(R u109 Z2317 109)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u65 Z434 65),(R (R Z4510 u27 27) u91 91),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R (R Z1597 u23 23) u27 27),Z5380,(R (R Z1597 u23 23) u27 27),(R (R Z1597 u23 23) u27 27)⟩,⟨(R u113 Z2550 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3436⟩,⟨⟨(R Z827 u78 78),Z4789,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u104 Z1875 104),(R (R Z5677 u27 27) u91 91),(R u104 Z1875 104),(R u104 Z1875 104)⟩,⟨Z2731,(R Z7736 u30 30),Z2731,Z2731⟩,Z3653⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3886,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1128,(R (R (R Z5131 u27 27) u78 78) u91 91),Z1128,Z1128⟩,⟨(R u106 (R Z2204 u105 105) 106),Z5870,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,(R u106 Z2986 106)⟩,⟨⟨(R Z297 u78 78),Z4296,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u90 Z1356 90),(R (R Z5251 u27 27) u91 91),(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u109 Z2363 109),Z6886,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3211⟩,⟨⟨(R u12 Z573 12),Z4608,(R u12 Z573 12),(R u12 Z573 12)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z5452 u22 22) u27 27) u91 91),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u113 Z2605 113),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩,⟨⟨(R u90 Z923 90),(R (R Z4839 u27 27) u91 91),(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1939,(R (R Z5700 u27 27) u91 91),Z1939,Z1939⟩,⟨Z2777,(R (R Z7847 u64 64) u128 128),Z2777,Z2777⟩,Z3686⟩⟩,⟨⟨⟨Z164,Z4040,Z164,Z164⟩,⟨(R u87 Z1192 87),(R Z5149 u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨(R u107 Z2228 107),(R (R (R Z6599 u30 30) u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u107 Z3037 107)⟩,⟨⟨Z331,(R Z4359 u22 22),Z331,Z331⟩,⟨Z1477,Z5276,Z1477,Z1477⟩,⟨(R u104 Z2479 104),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u104 Z2479 104),(R u104 Z2479 104)⟩,Z3322⟩,⟨⟨(R u109 Z663 109),Z4704,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5485 u22 22),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2660,(R (R Z7425 u30 30) u88 88),Z2660,Z2660⟩,Z3547⟩,⟨⟨Z992,Z4860,Z992,Z992⟩,⟨(R u104 Z1984 104),Z5729,(R u104 Z1984 104),(R u104 Z1984 104)⟩,(R Z2809 u23 23),Z3765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3829,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1019,(R Z5063 u78 78),Z1019,Z1019⟩,⟨(R u104 Z2080 104),Z5771,(R u104 Z2080 104),(R u104 Z2080 104)⟩,(R (R Z2864 u40 40) u64 64)⟩,⟨⟨(R u65 Z225 65),(R Z4184 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1276 u26 26) u27 27),(R Z5185 u78 78),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨(R u45 Z2299 45),(R (R Z6770 u16 16) u30 30),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u45 Z3108 45)⟩,⟨⟨Z381,(R (R Z4496 u27 27) u91 91),Z381,Z381⟩,⟨(R u90 Z1556 90),(R (R Z5358 u27 27) u91 91),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨(R u113 Z2520 113),(R (R Z7109 u30 30) u88 88),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3388⟩,⟨⟨Z772,(R Z4765 u78 78),Z772,Z772⟩,⟨Z1833,(R (R Z5662 u27 27) u91 91),Z1833,Z1833⟩,⟨(R u49 Z2687 49),(R (R (R Z7604 u30 30) u64 64) u128 128),(R u49 Z2687 49),(R u49 Z2687 49)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3874,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1065 u22 22) u23 23),(R (R Z5091 u22 22) u78 78),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u104 Z2096 104),Z5816,(R u104 Z2096 104),(R u104 Z2096 104)⟩,Z2957⟩,⟨⟨(R Z271 u22 22),Z4240,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨(R u90 Z1344 90),(R Z5211 u22 22),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u12 Z460 12),Z4524,(R u12 Z460 12),(R u12 Z460 12)⟩,⟨(R u87 Z1606 87),Z5410,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2554 113),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4798,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u104 Z1880 104),(R (R Z5682 u27 27) u91 91),(R u104 Z1880 104),(R u104 Z1880 104)⟩,⟨Z2748,(R (R Z7765 u64 64) u128 128),Z2748,Z2748⟩,Z3660⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z3978 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z1143 u88 88),(R (R (R Z5136 u27 27) u78 78) u91 91),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨(R u43 Z2213 43),Z6073,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u90 Z2990 90)⟩,⟨⟨Z302,(R (R (R Z4322 u22 22) u27 27) u91 91),Z302,Z302⟩,⟨Z1413,(R (R Z5256 u27 27) u91 91),Z1413,Z1413⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6898,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R Z3236 u64 64)⟩,⟨⟨(R (R u12 Z588 12) u16 16),Z4616,(R (R u12 Z588 12) u16 16),(R (R u12 Z588 12) u16 16)⟩,⟨Z1657,(R Z5457 u22 22),Z1657,Z1657⟩,⟨Z2628,(R Z7388 u16 16),Z2628,Z2628⟩,Z3498⟩,⟨⟨Z932,(R (R Z4844 u27 27) u91 91),Z932,Z932⟩,⟨Z1962,(R (R Z5704 u27 27) u91 91),Z1962,Z1962⟩,Z2781,Z3722⟩⟩,⟨⟨⟨Z183,(R Z4124 u78 78),Z183,Z183⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z5155 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u107 Z2238 107),(R (R Z6685 u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3061⟩,⟨⟨(R u87 Z340 87),(R Z4367 u22 22),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1490 u30 30),Z5289,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u49 Z2492 49),(R Z7007 u30 30),(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3327⟩,⟨⟨(R Z693 u16 16),Z4718,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1755 u42 42),(R Z5493 u22 22),(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨Z2665,Z7448,Z2665,Z2665⟩,Z3553⟩,⟨⟨Z996,Z4866,Z996,Z996⟩,⟨Z1994,Z5744,Z1994,Z1994⟩,Z2818,Z3774⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3800,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,Z4887,Z1001,Z1001⟩,⟨(R Z2018 u40 40),Z5753,(R Z2018 u40 40),(R Z2018 u40 40)⟩,(R u87 Z2828 87)⟩,⟨⟨(R Z191 u76 76),(R Z4146 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨Z1219,(R Z5167 u78 78),Z1219,Z1219⟩,⟨(R u43 Z2248 43),Z6721,(R u43 Z2248 43),(R u43 Z2248 43)⟩,(R Z3077 u64 64)⟩,⟨⟨Z348,(R (R Z4472 u27 27) u91 91),Z348,Z348⟩,⟨Z1514,Z5306,Z1514,Z1514⟩,⟨(R u113 Z2508 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3352⟩,⟨⟨Z738,Z4732,Z738,Z738⟩,⟨(R u106 Z1774 106),(R Z5504 u22 22),(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨Z2670,Z7479,Z2670,Z2670⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3854,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1030,(R Z5069 u78 78),Z1030,Z1030⟩,⟨(R u104 Z2085 104),Z5782,(R u104 Z2085 104),(R u104 Z2085 104)⟩,(R u104 Z2872 104)⟩,⟨⟨(R u65 Z237 65),(R Z4195 u22 22),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u91 91),(R Z5190 u78 78),(R Z1306 u91 91),(R Z1306 u91 91)⟩,⟨(R u45 Z2308 45),Z6786,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u109 Z3137 109)⟩,⟨⟨Z390,(R (R Z4501 u27 27) u91 91),Z390,Z390⟩,⟨Z1572,Z5363,Z1572,Z1572⟩,⟨(R u49 Z2526 49),Z7155,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3405⟩,⟨⟨Z811,Z4773,Z811,Z811⟩,⟨(R Z1859 u40 40),(R (R Z5668 u27 27) u91 91),(R Z1859 u40 40),(R Z1859 u40 40)⟩,⟨(R u113 Z2712 113),(R (R (R (R Z7659 u30 30) u64 64) u88 88) u128 128),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3632⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1076,(R (R Z5098 u22 22) u78 78),Z1076,Z1076⟩,⟨(R u104 Z2101 104),Z5851,(R u104 Z2101 104),(R u104 Z2101 104)⟩,(R u90 Z2976 90)⟩,⟨⟨Z283,Z4248,Z283,Z283⟩,⟨(R u90 Z1349 90),(R Z5218 u22 22),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u45 Z2338 45),(R (R (R Z6855 u30 30) u64 64) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z512,Z4572,Z512,Z512⟩,⟨Z1614,(R (R (R Z5444 u22 22) u27 27) u91 91),Z1614,Z1614⟩,⟨Z2574,(R (R Z7340 u16 16) u88 88),Z2574,Z2574⟩,Z3460⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4806 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1890,(R (R Z5688 u27 27) u91 91),Z1890,Z1890⟩,⟨Z2769,(R (R (R Z7795 u30 30) u64 64) u128 128),Z2769,Z2769⟩,Z3675⟩⟩,⟨⟨⟨(R u12 Z146 12),(R (R Z4002 u27 27) u91 91),(R u12 Z146 12),(R u12 Z146 12)⟩,⟨(R u87 Z1185 87),(R Z5141 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u43 Z2219 43),(R (R (R Z6289 u16 16) u64 64) u128 128),(R u43 Z2219 43),(R u43 Z2219 43)⟩,(R u43 Z3005 43)⟩,⟨⟨Z318,(R Z4338 u22 22),Z318,Z318⟩,⟨(R (R Z1435 u26 26) u27 27),Z5267,(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,⟨Z2435,(R (R (R Z6931 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R Z3260 u128 128)⟩,⟨⟨(R u45 Z625 45),Z4646,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R (R Z1675 u88 88) u128 128),(R Z5473 u22 22),(R (R Z1675 u88 88) u128 128),(R (R Z1675 u88 88) u128 128)⟩,⟨Z2646,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2646,Z2646⟩,Z3517⟩,⟨⟨(R u87 Z968 87),Z4849,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨(R Z1969 u40 40),Z5709,(R Z1969 u40 40),(R Z1969 u40 40)⟩,Z2787,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3816,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1005,Z4901,Z1005,Z1005⟩,⟨(R u104 Z2032 104),Z5759,(R u104 Z2032 104),(R u104 Z2032 104)⟩,Z2834⟩,⟨⟨(R u1 Z195 1),(R Z4156 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R (R Z1223 u22 22) u23 23),(R Z5173 u78 78),(R (R Z1223 u22 22) u23 23),(R (R Z1223 u22 22) u23 23)⟩,⟨(R u43 (R u12 Z2252 12) 43),(R Z6732 u16 16),(R u43 (R u12 Z2252 12) 43),(R u43 (R u12 Z2252 12) 43)⟩,(R Z3099 u128 128)⟩,⟨⟨Z359,(R (R Z4476 u27 27) u91 91),Z359,Z359⟩,⟨Z1518,Z5312,Z1518,Z1518⟩,⟨(R u113 Z2512 113),(R Z7065 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3372⟩,⟨⟨(R Z749 u16 16),(R (R (R Z4756 u27 27) u78 78) u91 91),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1784,(R (R Z5654 u27 27) u91 91),Z1784,Z1784⟩,⟨Z2675,(R Z7507 u88 88),Z2675,Z2675⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3861,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1037 u88 88),(R (R (R Z5076 u27 27) u78 78) u91 91),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u104 Z2089 104),Z5786,(R u104 Z2089 104),(R u104 Z2089 104)⟩,(R u49 Z2908 49)⟩,⟨⟨Z249,(R (R Z4207 u27 27) u91 91),Z249,Z249⟩,⟨(R u90 Z1337 90),Z5198,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u45 Z2312 45),(R Z6794 u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(R u109 Z3145 109)⟩,⟨⟨(R Z400 u88 88),(R (R Z4506 u27 27) u91 91),(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1588,Z5375,Z1588,Z1588⟩,⟨(R u49 Z2530 49),(R (R Z7298 u16 16) u30 30),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3432⟩,⟨⟨(R (R Z824 u76 76) u78 78),Z4781,(R (R Z824 u76 76) u78 78),(R (R Z824 u76 76) u78 78)⟩,⟨Z1866,(R (R Z5673 u27 27) u91 91),Z1866,Z1866⟩,⟨(R u113 Z2719 113),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3883,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1093,(R (R (R Z5128 u27 27) u78 78) u91 91),Z1093,Z1093⟩,⟨(R u106 Z2195 106),Z5867,(R u106 Z2195 106),(R u106 Z2195 106)⟩,Z2983⟩,⟨⟨(R Z294 u78 78),Z4276,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u90 Z1353 90),(R (R Z5248 u27 27) u91 91),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u109 Z2358 109),(R (R Z6882 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,(R Z3208 u128 128)⟩,⟨⟨(R u107 Z551 107),Z4584,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1630,(R (R (R Z5449 u22 22) u27 27) u91 91),Z1630,Z1630⟩,⟨(R u113 Z2602 113),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩,⟨⟨(R u90 Z920 90),(R Z4811 u22 22),(R u90 Z920 90),(R u90 Z920 90)⟩,⟨(R u109 Z1924 109),(R (R Z5692 u27 27) u91 91),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2774,(R (R Z7829 u64 64) u128 128),Z2774,Z2774⟩,Z3682⟩⟩,⟨⟨⟨(R u12 Z159 12),Z4010,(R u12 Z159 12),(R u12 Z159 12)⟩,⟨(R u87 Z1189 87),(R Z5146 u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨(R u43 Z2224 43),(R (R (R Z6489 u64 64) u88 88) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u107 Z3028 107)⟩,⟨⟨(R Z325 u23 23),(R Z4352 u22 22),(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1457,Z5273,Z1457,Z1457⟩,⟨(R (R (R Z2459 u16 16) u40 40) u64 64),Z6943,(R (R (R Z2459 u16 16) u40 40) u64 64),(R (R (R Z2459 u16 16) u40 40) u64 64)⟩,Z3317⟩,⟨⟨(R u109 Z657 109),Z4697,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5480 u22 22),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2651,Z7406,Z2651,Z2651⟩,Z3525⟩,⟨⟨Z989,Z4857,Z989,Z989⟩,⟨(R u104 Z1981 104),Z5716,(R u104 Z1981 104),(R u104 Z1981 104)⟩,Z2795,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3825,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1009,(R (R Z5058 u22 22) u78 78),Z1009,Z1009⟩,⟨(R u104 Z2077 104),Z5766,(R u104 Z2077 104),(R u104 Z2077 104)⟩,Z2847⟩,⟨⟨(R u1 Z211 1),(R Z4174 u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R Z1227 u22 22),(R Z5177 u78 78),(R Z1227 u22 22),(R Z1227 u22 22)⟩,⟨(R u107 Z2273 107),Z6745,(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R Z378 u16 16) u40 40),(R (R Z4493 u27 27) u91 91),(R (R Z378 u16 16) u40 40),(R (R Z378 u16 16) u40 40)⟩,⟨(R u90 Z1550 90),(R (R Z5354 u27 27) u91 91),(R u90 Z1550 90),(R u90 Z1550 90)⟩,⟨(R u113 Z2516 113),Z7079,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3380⟩,⟨⟨Z755,(R Z4760 u78 78),Z755,Z755⟩,⟨(R u107 Z1815 107),(R (R Z5659 u27 27) u91 91),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2679,(R Z7532 u30 30),Z2679,Z2679⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3866,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1042,(R Z5084 u78 78),Z1042,Z1042⟩,⟨(R u104 Z2093 104),Z5812,(R u104 Z2093 104),(R u104 Z2093 104)⟩,(R Z2942 u105 105)⟩,⟨⟨Z265,Z4220,Z265,Z265⟩,⟨(R u90 Z1341 90),Z5205,(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R u109 Z2325 109),(R Z6819 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3153⟩,⟨⟨(R u65 Z440 65),(R (R Z4511 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u87 Z1600 87),Z5381,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2551 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3437⟩,⟨⟨(R (R Z829 u76 76) u78 78),Z4791,(R (R Z829 u76 76) u78 78),(R (R Z829 u76 76) u78 78)⟩,⟨(R u104 Z1876 104),(R (R Z5678 u27 27) u91 91),(R u104 Z1876 104),(R u104 Z1876 104)⟩,⟨Z2734,(R Z7737 u30 30),Z2734,Z2734⟩,Z3654⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z3926 u27 27) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1131,(R (R (R Z5133 u27 27) u78 78) u91 91),Z1131,Z1131⟩,⟨(R u106 (R Z2205 u105 105) 106),Z5872,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,(R u90 Z2987 90)⟩,⟨⟨(R Z298 u78 78),Z4299,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u90 Z1357 90),(R (R Z5253 u27 27) u91 91),(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6887,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u12 Z579 12),Z4609,(R u12 Z579 12),(R u12 Z579 12)⟩,⟨(R (R Z1650 u16 16) u64 64),(R (R (R Z5453 u22 22) u27 27) u91 91),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u113 Z2614 113),(R Z7374 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3491⟩,⟨⟨(R u90 Z924 90),(R (R Z4840 u27 27) u91 91),(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1943,(R (R Z5701 u27 27) u91 91),Z1943,Z1943⟩,Z2778,Z3688⟩⟩,⟨⟨⟨Z173,Z4044,Z173,Z173⟩,⟨(R u87 Z1193 87),(R Z5150 u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u107 Z2229 107),(R (R (R Z6600 u30 30) u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u87 Z332 87),(R Z4360 u22 22),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1478,Z5281,Z1478,Z1478⟩,⟨(R Z2484 u128 128),(R (R Z7000 u64 64) u128 128),(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3324⟩,⟨⟨(R u109 Z664 109),Z4708,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5487 u22 22),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2661,(R Z7429 u88 88),Z2661,Z2661⟩,Z3548⟩,⟨⟨Z993,Z4861,Z993,Z993⟩,⟨(R u104 Z1985 104),Z5730,(R u104 Z1985 104),(R u104 Z1985 104)⟩,(R Z2810 u23 23),Z3769⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3830,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1023,(R Z5064 u78 78),Z1023,Z1023⟩,⟨(R u104 Z2081 104),Z5772,(R u104 Z2081 104),(R u104 Z2081 104)⟩,(R (R Z2865 u40 40) u64 64)⟩,⟨⟨(R u65 Z226 65),(R Z4188 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R (R Z1278 u26 26) u27 27),(R Z5186 u78 78),(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨(R u45 Z2300 45),(R Z6774 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u45 Z3113 45)⟩,⟨⟨(R u104 Z383 104),(R (R Z4497 u27 27) u91 91),(R u104 Z383 104),(R u104 Z383 104)⟩,⟨(R u90 Z1558 90),(R (R Z5359 u27 27) u91 91),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R u113 Z2521 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3392⟩,⟨⟨Z773,(R Z4766 u78 78),Z773,Z773⟩,⟨Z1837,(R (R Z5663 u27 27) u91 91),Z1837,Z1837⟩,⟨(R u49 Z2688 49),(R Z7647 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3617⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3875,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R Z1068 u23 23),(R (R Z5093 u22 22) u78 78),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨(R u104 Z2097 104),Z5830,(R u104 Z2097 104),(R u104 Z2097 104)⟩,(R (R Z2970 u26 26) u42 42)⟩,⟨⟨(R Z272 u22 22),Z4241,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨(R u90 Z1345 90),(R Z5213 u22 22),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u45 Z2331 45),Z6843,(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨(R u12 Z470 12),Z4548,(R u12 Z470 12),(R u12 Z470 12)⟩,⟨(R u87 Z1607 87),Z5413,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2555 113),(R (R Z7333 u16 16) u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3454⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R (R Z4801 u22 22) u27 27) u91 91),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u104 Z1881 104),(R (R Z5683 u27 27) u91 91),(R u104 Z1881 104),(R u104 Z1881 104)⟩,⟨(R Z2757 u22 22),(R (R (R Z7775 u30 30) u64 64) u128 128),(R Z2757 u22 22),(R Z2757 u22 22)⟩,Z3668⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3980 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1144 u88 88),(R (R (R Z5137 u27 27) u78 78) u91 91),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨(R u43 Z2214 43),Z6085,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u106 (R u90 Z2991 90) 106)⟩,⟨⟨Z304,(R (R (R Z4323 u22 22) u27 27) u91 91),Z304,Z304⟩,⟨(R u12 Z1430 12),(R (R Z5257 u27 27) u91 91),(R u12 Z1430 12),(R u12 Z1430 12)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3237⟩,⟨⟨(R (R u12 Z590 12) u16 16),Z4620,(R (R u12 Z590 12) u16 16),(R (R u12 Z590 12) u16 16)⟩,⟨Z1663,(R Z5459 u22 22),Z1663,Z1663⟩,⟨Z2633,(R Z7389 u16 16),Z2633,Z2633⟩,Z3500⟩,⟨⟨(R (R Z957 u23 23) u27 27),(R (R Z4845 u27 27) u91 91),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨(R Z1964 u40 40),(R (R Z5705 u27 27) u91 91),(R Z1964 u40 40),(R Z1964 u40 40)⟩,Z2782,Z3733⟩⟩,⟨⟨⟨Z186,(R (R (R Z4141 u27 27) u78 78) u91 91),Z186,Z186⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z5156 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u107 Z2239 107),Z6713,(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3067⟩,⟨⟨Z341,(R Z4368 u22 22),Z341,Z341⟩,⟨(R Z1491 u30 30),Z5295,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u49 Z2495 49),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3328⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4720,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R Z1756 u42 42),(R Z5499 u22 22),(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨Z2666,(R (R Z7452 u64 64) u128 128),Z2666,Z2666⟩,Z3557⟩,⟨⟨Z997,Z4867,Z997,Z997⟩,⟨Z1996,Z5745,Z1996,Z1996⟩,(R u87 Z2820 87),Z3793⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35755 ok35755)
