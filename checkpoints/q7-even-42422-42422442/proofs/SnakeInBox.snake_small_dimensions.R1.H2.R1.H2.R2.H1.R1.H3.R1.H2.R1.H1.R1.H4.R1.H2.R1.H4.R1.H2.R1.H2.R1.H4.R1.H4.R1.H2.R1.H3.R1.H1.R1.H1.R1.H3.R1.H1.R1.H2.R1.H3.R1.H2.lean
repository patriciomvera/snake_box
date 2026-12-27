import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1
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
private def s33285 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3318163) (lf 57349) (lf 57349)) (node (lf 1417261) (lf 900814488306286620) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 8855365002464456196160) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906726091) (lf 846766900637040676) (lf 15906726091) (lf 15906726091))) (node (node (lf 110512261111941) (lf 94568939094044) (lf 110512261111941) (lf 110512261111941)) (node (lf 62126769446957) (lf 9150395795362336374814) (lf 62126769446957) (lf 62126769446957)) (node (lf 132506252353743) (lf 130856850292846) (lf 132506252353743) (lf 132506252353743)) (node (lf 62129722695729) (lf 8707709969688055742500) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1220629) (lf 16913031292) (lf 1220629) (lf 1220629)) (node (lf 3691421721) (lf 98967589650476) (lf 3691421721) (lf 3691421721)) (node (lf 2056413) (lf 765686706665242632) (lf 2056413) (lf 2056413)) (node (lf 13872496543863466164312) (lf 882808885621522480) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 55528894341157) (lf 918833285130780696) (lf 55528894341157) (lf 55528894341157)) (node (lf 106115691421857) (lf 105565330604086) (lf 106115691421857) (lf 106115691421857)) (node (lf 7852630117) (lf 103363488743436) (lf 7852630117) (lf 7852630117)) (lf 3293453))) (node (node (node (lf 1335435) (lf 3244397) (lf 1335435) (lf 1335435)) (node (lf 59926672416781) (lf 1144014369366392860) (lf 59926672416781) (lf 59926672416781)) (node (lf 130306155323533) (lf 9298167931624653324364) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091627) (lf 103364830920752) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 139651063988252) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 131951999451166) (lf 3557187621) (lf 3557187621)) (node (lf 120960776175764) (lf 1004406082405629994) (lf 120960776175764) (lf 120960776175764)) (node (lf 132507124957392) (lf 1044926379994775590) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12282224791) (lf 1008918479804039244) (lf 12282224791) (lf 12282224791)) (node (lf 8120705049) (lf 139649520484396) (lf 8120705049) (lf 8120705049)) (node (lf 16980386013) (lf 103363220307976) (lf 16980386013) (lf 16980386013)) (node (lf 14020088513050675347548) (lf 1044949469739221040) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 8412526040113556504708) (lf 13422362648) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 9150593966940080570422) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892455) (lf 6936723447322287325198) (lf 1892455) (lf 1892455)) (lf 3408159))) (node (node (node (lf 10000343173) (lf 3506553) (lf 10000343173) (lf 10000343173)) (node (lf 1062952877763674276) (lf 1135012667535654940) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 100949364644900102929465358) (lf 1071979315988381704) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298240007368016167116) (lf 6272640672762163413028) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 2080497675) (lf 810742501865848876) (lf 2080497675) (lf 2080497675)) (node (lf 64325524299813) (lf 9298239963929923944478) (lf 64325524299813) (lf 64325524299813)) (node (lf 1777863) (lf 14966816828) (lf 1777863) (lf 1777863)) (node (lf 16980549875) (lf 7010564482205951082538) (lf 16980549875) (lf 16980549875))) (node (node (lf 10478164998020038606860) (lf 139646432673816) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 139101174472877) (lf 9297978767246163886132) (lf 139101174472877) (lf 139101174472877)) (node (lf 1585320401457348688) (lf 6272631652368769122316) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 9335178535360133824700) (lf 104466221613116) (lf 9335178535360133824700) (lf 9335178535360133824700))) (node (node (lf 3288670247) (lf 1135017065582231576) (lf 3288670247) (lf 3288670247)) (node (lf 44535120437257) (lf 136352864600136) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 738671705970737172) (lf 62129453998121) (lf 62129453998121)) (lf 3260721))) (node (node (node (lf 10134610055) (lf 107212987154456) (lf 10134610055) (lf 10134610055)) (node (lf 2886000655) (lf 1080987063388209180) (lf 2886000655) (lf 2886000655)) (node (lf 62127843434573) (lf 1004406080526581774) (lf 62127843434573) (lf 62127843434573)) (node (lf 140203907735759) (lf 801730896981262372) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 14026907785) (lf 12214362166) (lf 14026907785) (lf 14026907785)) (node (lf 1499191) (lf 112161460944936) (lf 1499191) (lf 1499191)) (node (lf 1843417) (lf 1099008066416705644) (lf 1843417) (lf 1843417)) (node (lf 8121147447) (lf 104465013653546) (lf 8121147447) (lf 8121147447))) (node (node (lf 8191210140627843104910) (lf 900812289282998296) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 8523341855) (lf 9298023803242437673012) (lf 8523341855) (lf 8523341855)) (node (lf 1876163) (lf 9002776796880513089548) (lf 1876163) (lf 1876163)) (node (lf 9408965512754617893054) (lf 127557308317776) (lf 9408965512754617893054) (lf 9408965512754617893054))) (node (node (lf 92919941079177) (lf 774706000279355420) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107132035209) (lf 136355548954736) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 9932505108) (lf 128108474212521) (lf 128108474212521)) (lf 3293509)))) (node (node (node (node (lf 155659) (lf 3473761) (lf 155659) (lf 155659)) (node (lf 59926672416811) (lf 1144008871808172060) (lf 59926672416811) (lf 59926672416811)) (node (lf 100344827939109294114947140) (lf 8855446067257749012544) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943787) (lf 765703206855852070) (lf 16040943787) (lf 16040943787))) (node (node (lf 1006739467) (lf 1335324) (lf 1006739467) (lf 1006739467)) (node (lf 92487031301390908245950482) (lf 7379517371482252951582) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 132505178579145) (lf 1004406082002976804) (lf 132505178579145) (lf 132505178579145)) (node (lf 111225344864161882050265136) (lf 8707718976887310499876) (lf 111225344864161882050265136) (lf 111225344864161882050265136))) (node (node (lf 12147925139) (lf 918841539252813888) (lf 12147925139) (lf 12147925139)) (node (lf 8120705079) (lf 100067101294636) (lf 8120705079) (lf 8120705079)) (node (lf 2056395) (lf 7674611221371986198536) (lf 2056395) (lf 2056395)) (node (lf 1121531563521933528) (lf 1071960072789655600) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 1116991671687872536) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 12953567392) (lf 123157516910646) (lf 12953567392) (lf 12953567392)) (node (lf 7852564517) (lf 107761535320076) (lf 7852564517) (lf 7852564517)) (lf 3227925))) (node (node (node (lf 7158066364012550996100) (lf 3375473) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59927477723149) (lf 13825064988) (lf 59927477723149) (lf 59927477723149)) (node (lf 130306960629901) (lf 9298276029010826690656) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104127639725) (lf 1310768) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 9887797121270128132100) (lf 819741998096760862) (lf 9887797121270128132100) (lf 9887797121270128132100)) (node (lf 33538661834773) (lf 7527136360068471586846) (lf 33538661834773) (lf 33538661834773)) (node (lf 729159) (lf 1099000916034355242) (lf 729159) (lf 729159)) (node (lf 16846332147) (lf 114360350015526) (lf 16846332147) (lf 16846332147))) (node (node (lf 1677893641) (lf 94560953008152) (lf 1677893641) (lf 1677893641)) (node (lf 35738221977629) (lf 7600977387255553949740) (lf 35738221977629) (lf 35738221977629)) (node (lf 794719) (lf 6272559594774731063308) (lf 794719) (lf 794719)) (node (lf 14020088509751603462204) (lf 1099008059235991600) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 127005875314855) (lf 16107044888) (lf 127005875314855) (lf 127005875314855)) (node (lf 13758931077) (lf 9372080996614564446262) (lf 13758931077) (lf 13758931077)) (node (lf 16577798375) (lf 93468018163726) (lf 16577798375) (lf 16577798375)) (lf 3522847))) (node (node (node (lf 11074117765) (lf 3391869) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 1117002666804314140) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 131405666967751) (lf 1004392886252634124) (lf 131405666967751) (lf 131405666967751)) (node (lf 9298226494919463764140) (lf 91270471270436) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671480967) (lf 1008913530458210348) (lf 10671480967) (lf 10671480967)) (node (lf 103915996995733) (lf 94569274638376) (lf 103915996995733) (lf 103915996995733)) (node (lf 2023647) (lf 1071979319612260414) (lf 2023647) (lf 2023647)) (node (lf 16980582645) (lf 9002812842170206535722) (lf 16980582645) (lf 16980582645))) (node (node (lf 10551960982613777399830) (lf 10603446296) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 138551351550124) (lf 112162266251316) (lf 138551351550124) (lf 138551351550124)) (node (lf 8302034753247350751392) (lf 7010501415318493364236) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 14093884496544902398014) (lf 8560226102284798001212) (lf 14093884496544902398014) (lf 14093884496544902398014))) (node (node (lf 7046766631) (lf 1144026463994478616) (lf 7046766631) (lf 7046766631)) (node (lf 99135164195684672269221896) (lf 136353133035596) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205353373736) (lf 9002749779680795328532) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (lf 3309875))) (node (node (node (lf 7305658333200028598407) (lf 107214463729688) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 7449436175) (lf 1144046255204073500) (lf 7449436175) (lf 7449436175)) (node (lf 53331750395977) (lf 1071979316391034894) (lf 53331750395977) (lf 53331750395977)) (node (lf 1080995317913796814) (lf 1044925280483147812) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 936836692953890952) (lf 12886237248) (lf 936836692953890952) (lf 936836692953890952)) (node (lf 100617327796375) (lf 138549740404776) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711950553) (lf 76974940848136) (lf 16711950553) (lf 16711950553)) (node (lf 16712130803) (lf 8560226092389193351210) (lf 16712130803) (lf 16712130803))) (node (node (lf 15100813471) (lf 1144006672784883736) (lf 15100813471) (lf 15100813471)) (node (lf 140200551833759) (lf 9150503893848021368884) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 855760899175481356) (lf 1892547) (lf 1892547)) (node (lf 3260675) (lf 130857453863016) (lf 3260675) (lf 3260675))) (node (node (lf 92919873962120) (lf 864777994168942620) (lf 92919873962120) (lf 92919873962120)) (node (lf 8560262138234951729288) (lf 139654620758136) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 97866467393556) (lf 136904835670185) (lf 136904835670185)) (lf 3375437)))) (node (node (node (node (lf 1204357) (lf 3162467) (lf 1204357) (lf 1204357)) (node (lf 33538124898317) (lf 918833285130780700) (lf 33538124898317) (lf 33538124898317)) (node (lf 100344827939109294114897932) (lf 9150666030031676768320) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1941613) (lf 801734202898137130) (lf 1941613) (lf 1941613))) (node (node (lf 11476770955) (lf 109964249595932) (lf 11476770955) (lf 11476770955)) (node (lf 133602945163411) (lf 9150404802561591132190) (lf 133602945163411) (lf 133602945163411)) (node (lf 16174948557) (lf 14966620196) (lf 16174948557) (lf 16174948557)) (node (lf 132507192107241) (lf 129753378816036) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 2080579607) (lf 1135012670153392192) (lf 2080579607) (lf 2080579607)) (node (lf 4362510377) (lf 105564659515436) (lf 4362510377) (lf 4362510377)) (node (lf 6510321741) (lf 882780298319101960) (lf 6510321741) (lf 6510321741)) (node (lf 8523849851) (lf 1062953972912341040) (lf 8523849851) (lf 8523849851))) (node (node (lf 99517145063557) (lf 864791188308672536) (lf 99517145063557) (lf 99517145063557)) (node (lf 1630403) (lf 139650191573046) (lf 1630403) (lf 1630403)) (node (lf 15638241477) (lf 134149814779916) (lf 15638241477) (lf 15638241477)) (lf 3375385))) (node (node (node (lf 4630585349) (lf 3178869) (lf 4630585349) (lf 4630585349)) (node (lf 130303739125925) (lf 16912449564) (lf 130303739125925) (lf 130303739125925)) (node (lf 8707854109071898132620) (lf 9372081028500401651824) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 132507057823917) (lf 12617777212) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 11610988683) (lf 864780749256523806) (lf 11610988683) (lf 11610988683)) (node (lf 64324987412501) (lf 9298023791147809767454) (lf 64324987412501) (lf 64324987412501)) (node (lf 974931) (lf 122608297689136) (lf 974931) (lf 974931)) (node (lf 1126035163149394098) (lf 846770192460939306) (lf 1126035163149394098) (lf 1126035163149394098))) (node (node (lf 10671579283) (lf 105557411463192) (lf 10671579283) (lf 10671579283)) (node (lf 68723839311901) (lf 9371954890327439704108) (lf 68723839311901) (lf 68723839311901)) (node (lf 1843423) (lf 9002677717688710758412) (lf 1843423) (lf 1843423)) (node (lf 139104664527069) (lf 9002857882564526833714) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 1035920284480454790) (lf 900825483422728216) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 13893181639) (lf 123158187999296) (lf 13893181639) (lf 13893181639)) (node (lf 16040911047) (lf 103363622961166) (lf 16040911047) (lf 16040911047)) (lf 3260709))) (node (node (node (lf 13221798021) (lf 3359103) (lf 13221798021) (lf 13221798021)) (node (lf 7449485355) (lf 1008918473160097820) (lf 7449485355) (lf 7449485355)) (node (lf 8781650092566125297862) (lf 1004407179904008204) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 8523751535) (lf 7010528450110397169700) (lf 8523751535) (lf 8523751535))) (node (node (lf 927828394254614662) (lf 13087703092) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 134702322573461) (lf 8264952085320225423400) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023575) (lf 1062972120760156228) (lf 2023575) (lf 2023575)) (node (lf 16712114357) (lf 7674692304856976687146) (lf 16712114357) (lf 16712114357))) (node (node (lf 88521357615255) (lf 1080950779503951896) (lf 88521357615255) (lf 88521357615255)) (node (lf 35738356211743) (lf 136351522422836) (lf 35738356211743) (lf 35738356211743)) (node (lf 843877) (lf 6272640659568023879692) (lf 843877) (lf 843877)) (node (lf 140204578889967) (lf 129754989428796) (lf 140204578889967) (lf 140204578889967))) (node (node (lf 57727649128485) (lf 1135030259721961496) (lf 57727649128485) (lf 57727649128485)) (node (lf 110514274869385) (lf 131955220676686) (lf 110514274869385) (lf 110514274869385)) (node (lf 136904835915977) (lf 7010528441314304147476) (lf 136904835915977) (lf 136904835915977)) (lf 3408193))) (node (node (node (lf 9740205152082650513412) (lf 286744) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 7449600015) (lf 7600815249972386922526) (lf 7449600015) (lf 7449600015)) (node (lf 12396716465226540220488) (lf 1062972117538930708) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 1974385) (lf 11006246948) (lf 1974385) (lf 1974385))) (node (node (lf 114359947853960) (lf 13826023502) (lf 114359947853960) (lf 114359947853960)) (node (lf 855784546461073558) (lf 8265006128515753967656) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 761883) (lf 6125057697579801018376) (lf 761883) (lf 761883)) (node (lf 17114783987) (lf 129753781469226) (lf 17114783987) (lf 17114783987))) (node (node (lf 303139) (lf 918828887084204056) (lf 303139) (lf 303139)) (node (lf 139650863194270) (lf 9150593965840568942644) (lf 139650863194270) (lf 139650863194270)) (node (lf 1925283) (lf 1098955282677366796) (lf 1925283) (lf 1925283)) (lf 3514795)) (node (node (lf 127554691563656) (lf 1144001175226662940) (lf 127554691563656) (lf 127554691563656)) (node (lf 5302231115) (lf 9298059838636526469184) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 104463537258516) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3440975)))) (node (node (node (node (lf 1204359) (lf 3309929) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 1144013269854748700) (lf 26941055082509) (lf 26941055082509)) (node (lf 130305886871693) (lf 9372081002112122585152) (lf 130305886871693) (lf 130305886871693)) (node (lf 68726792233005) (lf 1044928582776586282) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13624270987) (lf 131954482479132) (lf 13624270987) (lf 13624270987)) (node (lf 1089970077883973778) (lf 109961766567966) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 8855446076609906966728) (lf 1004407181648838694) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1085498367919587536) (lf 93469628776486) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 3691241495) (lf 1008916280780783688) (lf 3691241495) (lf 3691241495)) (node (lf 8120606761) (lf 123156845821996) (lf 8120606761) (lf 8120606761)) (node (lf 6241755165) (lf 9127198728) (lf 6241755165) (lf 6241755165)) (node (lf 16980599019) (lf 936856480001851440) (lf 16980599019) (lf 16980599019))) (node (node (lf 6641602578041397330052) (lf 1116992771199516696) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 11953940559313576148996) (lf 8265006136212335362102) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 15906676901) (lf 10738581518) (lf 15906676901) (lf 15906676901)) (lf 3473693))) (node (node (node (lf 2483200005) (lf 3252619) (lf 2483200005) (lf 2483200005)) (node (lf 103915460010125) (lf 927847081589604380) (lf 103915460010125) (lf 103915460010125)) (node (lf 61028331806735) (lf 1004396184519131144) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127590605) (lf 15570567272) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 13758472325) (lf 11275624488) (lf 13758472325) (lf 13758472325)) (node (lf 3557072917) (lf 9150593953745941037086) (lf 3557072917) (lf 3557072917)) (node (lf 581655) (lf 1826864) (lf 581655) (lf 581655)) (node (lf 13724936101522781798452) (lf 1062942977795948586) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 33537050976269) (lf 123151744991256) (lf 33537050976269) (lf 33537050976269)) (node (lf 68723570745373) (lf 7084369478396991160372) (lf 68723570745373) (lf 68723570745373)) (node (lf 1843297) (lf 87970325856268) (lf 1843297) (lf 1843297)) (node (lf 1139548161054703836) (lf 129754318340146) (lf 1139548161054703836) (lf 1139548161054703836))) (node (node (lf 26940786663461) (lf 1080969471201902616) (lf 26940786663461) (lf 26940786663461)) (node (lf 13893165191) (lf 139650862661696) (lf 13893165191) (lf 13893165191)) (node (lf 9076870068535266164902) (lf 1062937482922655764) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3227943))) (node (node (node (lf 2617319431) (lf 3473791) (lf 2617319431) (lf 2617319431)) (node (lf 4228259855) (lf 1144026463994478620) (lf 4228259855) (lf 4228259855)) (node (lf 8781650092016033906830) (lf 1004392886386851854) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203907735787) (lf 8707628904894762926116) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10805698697) (lf 1116991674574110772) (lf 10805698697) (lf 10805698697)) (node (lf 134702322458773) (lf 9150404808059149271080) (lf 134702322458773) (lf 134702322458773)) (node (lf 6510288921) (lf 1071971067906121808) (lf 6510288921) (lf 6510288921)) (node (lf 16443547829) (lf 9002857878166480322602) (lf 16443547829) (lf 16443547829))) (node (node (lf 105014166282383) (lf 810740295393411096) (lf 105014166282383) (lf 105014166282383)) (node (lf 69823350956063) (lf 7600923348458071916596) (lf 69823350956063) (lf 69823350956063)) (node (lf 106994141370981130044981282) (lf 6936741460621285212172) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1148555360443678942) (lf 129755123646526) (lf 1148555360443678942) (lf 1148555360443678942))) (node (node (lf 3288670217) (lf 1144046255204073496) (lf 3288670217) (lf 3288670217)) (node (lf 128107668906181) (lf 131956428636256) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388489) (lf 846758097833033748) (lf 132506789388489) (lf 132506789388489)) (lf 3178821))) (node (node (node (lf 11342520455) (lf 107215269134360) (lf 11342520455) (lf 11342520455)) (node (lf 4362477609) (lf 98966650126366) (lf 4362477609) (lf 4362477609)) (node (lf 132505178595533) (lf 14966587440) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856913489) (lf 97867541135396) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013707411) (lf 16107724912) (lf 12013707411) (lf 12013707411)) (node (lf 1107989974220062870) (lf 7600959370658021179432) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1007643) (lf 8560027915313891016712) (lf 1007643) (lf 1007643)) (node (lf 16577781943) (lf 1062947375842476080) (lf 16577781943) (lf 16577781943))) (node (node (lf 1368227) (lf 819754091852234776) (lf 1368227) (lf 1368227)) (node (lf 4362592317) (lf 9298239976024551850036) (lf 4362592317) (lf 4362592317)) (node (lf 1876069) (lf 97865930522636) (lf 1876069) (lf 1876069)) (lf 3293449)) (node (node (lf 128654404575394) (lf 918826688060915740) (lf 128654404575394) (lf 128654404575394)) (node (lf 15772278987) (lf 9150503900445091135552) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 130851816718356) (lf 7449976939) (lf 7449976939)) (lf 3211601))))) (node (node (node (node (node (lf 90117) (lf 3375457) (lf 90117) (lf 90117)) (node (lf 26941055131685) (lf 918828887084204060) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535388872717) (lf 9150512907644345892928) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906726059) (lf 1062939682751217700) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490266249) (lf 107213926793244) (lf 13490266249) (lf 13490266249)) (node (lf 62126769446953) (lf 9297969747952281223198) (lf 62126769446953) (lf 62126769446953)) (node (lf 15101206735) (lf 1004393987374891044) (lf 15101206735) (lf 15101206735)) (node (lf 62129722499121) (lf 8781496945983028166692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 29139004497941) (lf 17046986878) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120623157) (lf 8264952087519248678956) (lf 8120623157) (lf 8120623157)) (node (lf 1810587) (lf 6567806576947399835656) (lf 1810587) (lf 1810587)) (node (lf 1121531563521933528) (lf 936852081955274800) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88253503491431971867082756) (lf 927840484519739416) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 106115624304800) (lf 109963377180726) (lf 106115624304800) (lf 106115624304800)) (node (lf 7315693637) (lf 8707718963693170966540) (lf 7315693637) (lf 7315693637)) (lf 3326221))) (node (node (node (lf 1597579) (lf 3309933) (lf 1597579) (lf 1597579)) (node (lf 33538124849165) (lf 12885426204) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306960629957) (lf 9150666036628746534988) (lf 130306960629957) (lf 130306960629957)) (node (lf 132507057873101) (lf 104464342564912) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 42334217805837) (lf 774708756708950046) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187605) (lf 136350046027806) (lf 3557187605) (lf 3557187605)) (node (lf 134155184308372) (lf 1004407181917274154) (lf 134155184308372) (lf 134155184308372)) (node (lf 132506990739664) (lf 11140464678) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 12282159239) (lf 1135030264486920288) (lf 12282159239) (lf 12282159239)) (node (lf 8120508441) (lf 7527172396562072010796) (lf 8120508441) (lf 8120508441)) (node (lf 1810637) (lf 127552476479496) (lf 1810637) (lf 1810637)) (node (lf 14020088513050675347516) (lf 1071971067906097200) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3691323431) (lf 13690830872) (lf 3691323431) (lf 3691323431)) (node (lf 15369576645) (lf 9298167919530025418806) (lf 15369576645) (lf 15369576645)) (node (lf 7449944167) (lf 91268994875406) (lf 7449944167) (lf 7449944167)) (lf 3440927))) (node (node (node (lf 11074084997) (lf 3187075) (lf 11074084997) (lf 11074084997)) (node (lf 1062944631225090188) (lf 1144019866924613660) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 100949364644900102929432590) (lf 14966390792) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9298240007368016167084) (lf 747687701318516772) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 5301854223) (lf 11544059948) (lf 5301854223) (lf 5301854223)) (node (lf 64325524299797) (lf 9298275992726942973982) (lf 64325524299797) (lf 64325524299797)) (node (lf 2023641) (lf 1004410481794383934) (lf 2023641) (lf 2023641)) (node (lf 139104664576181) (lf 7231925411090868355114) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10478164998020038557708) (lf 756691601501437976) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 139100905971885) (lf 9371765743541136310324) (lf 139100905971885) (lf 139100905971885)) (node (lf 1585320401457315920) (lf 738667307924226060) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1139544861982818492) (lf 7674728343549600366652) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 26940786663433) (lf 1144024264971190296) (lf 26940786663433) (lf 26940786663433)) (node (lf 57729259970569) (lf 138551887888456) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 6567779561946705330196) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (lf 3309873))) (node (node (node (lf 11208351879) (lf 94568939094040) (lf 11208351879) (lf 11208351879)) (node (lf 7449436199) (lf 1135030259721961500) (lf 7449436199) (lf 7449436199)) (node (lf 53331750412361) (lf 1004407180038225934) (lf 53331750412361) (lf 53331750412361)) (node (lf 140203773485263) (lf 846766893926055972) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 14027071629) (lf 13087719478) (lf 14027071629) (lf 14027071629)) (node (lf 3691405351) (lf 113260972589096) (lf 3691405351) (lf 3691405351)) (node (lf 1777865) (lf 15839518828) (lf 1777865) (lf 1777865)) (node (lf 8523800691) (lf 7674728333653995716650) (lf 8523800691) (lf 8523800691))) (node (node (lf 8191210140627843072142) (lf 1008898681950502936) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691372703) (lf 9371810779537410097204) (lf 106115691372703) (lf 106115691372703)) (node (lf 1876131) (lf 93467883945996) (lf 1876131) (lf 1876131)) (node (lf 3162371) (lf 129756331606096) (lf 3162371) (lf 3162371))) (node (node (lf 128104447402149) (lf 810734797835190300) (lf 128104447402149) (lf 128104447402149)) (node (lf 8560262142083443769540) (lf 138554572243056) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 6936777493816350752788) (lf 136905372803273) (lf 136905372803273)) (lf 3342661)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3490145) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 33538124898341) (lf 819754091852234780) (lf 33538124898341) (lf 33538124898341)) (node (lf 100344237589254090412032012) (lf 9150593972437638709312) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846250155) (lf 91270202916902) (lf 16846250155) (lf 16846250155))) (node (node (lf 2885787659) (lf 548892) (lf 2885787659) (lf 2885787659)) (node (lf 100617462112403) (lf 7527091324072197799966) (lf 100617462112403) (lf 100617462112403)) (node (lf 14027432137) (lf 1004407181514620964) (lf 14027432137) (lf 14027432137)) (node (lf 13577312605488510795824) (lf 104464611000356) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 12147925125) (lf 1008911880586788928) (lf 12147925125) (lf 12147925125)) (node (lf 3691323417) (lf 8264961094718503436332) (lf 3691323417) (lf 3691323417)) (node (lf 1663131) (lf 8560054936911655288840) (lf 1663131) (lf 1663131)) (node (lf 136905708339416) (lf 1098981670956531760) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 99517413531813) (lf 1135006070465789976) (lf 99517413531813) (lf 99517413531813)) (node (lf 12953551008) (lf 131953610063926) (lf 12953551008) (lf 12953551008)) (node (lf 6778560549) (lf 114358605185036) (lf 6778560549) (lf 6778560549)) (lf 3277077))) (node (node (node (lf 872488965) (lf 3457393) (lf 872488965) (lf 872488965)) (node (lf 90673421238059478307651596) (lf 15033171996) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 8707854109071898132676) (lf 9372063005305799114848) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 130307900154029) (lf 11946688562) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 9887797121271134789642) (lf 878301993499017246) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 64325524299827) (lf 7600923336363444011038) (lf 64325524299827) (lf 64325524299827)) (node (lf 974937) (lf 14966669354) (lf 974937) (lf 974937)) (node (lf 16443662515) (lf 127554489745446) (lf 16443662515) (lf 16443662515))) (node (node (lf 10330573011789929414664) (lf 98959536390168) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 68723839311925) (lf 8265060173910305767468) (lf 68723839311925) (lf 68723839311925)) (node (lf 778319) (lf 666609713886167052) (lf 778319) (lf 778319)) (node (lf 139105067245805) (lf 15838576688) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 127005875298439) (lf 16643981336) (lf 127005875298439) (lf 127005875298439)) (node (lf 8412634141899923931268) (lf 109964048269376) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 846754799298150414) (lf 15638257863) (lf 15638257863)) (lf 3178789))) (node (node (node (lf 13221601413) (lf 3416479) (lf 13221601413) (lf 13221601413)) (node (lf 3288686631) (lf 1135017065582231580) (lf 3288686631) (lf 3288686631)) (node (lf 131405666967695) (lf 1004393985764278284) (lf 131405666967695) (lf 131405666967695)) (node (lf 9298240007367613317292) (lf 765702099828031524) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 13892706439) (lf 819754099167117364) (lf 13892706439) (lf 13892706439)) (node (lf 134702859460787) (lf 6715425583125804515368) (lf 134702859460787) (lf 134702859460787)) (node (lf 1826967) (lf 14966833214) (lf 1826967) (lf 1826967)) (node (lf 139104933028021) (lf 97867943788586) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 10551960982613777399822) (lf 864777994168942616) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 138551150149804) (lf 113261777895476) (lf 138551150149804) (lf 138551150149804)) (node (lf 1013431976714764448) (lf 8707601870102859120652) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 14093884496544365527102) (lf 8781587031169715273788) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 57727112241161) (lf 1117005965339246616) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485877768) (lf 138552156323916) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 136905372803303) (lf 90169885884436) (lf 136905372803303) (lf 136905372803303)) (lf 3277117))) (node (node (node (lf 1122313) (lf 100059182293016) (lf 1122313) (lf 1122313)) (node (lf 4228177935) (lf 1135043453861691420) (lf 4228177935) (lf 4228177935)) (node (lf 62127843418185) (lf 14966439950) (lf 62127843418185) (lf 62127843418185)) (node (lf 1144046262788374734) (lf 1062939679261065252) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 114358739894408) (lf 13087801408) (lf 114358739894408) (lf 114358739894408)) (node (lf 135801968418983) (lf 139649252048936) (lf 135801968418983) (lf 135801968418983)) (node (lf 16711885001) (lf 765699906710355976) (lf 16711885001) (lf 16711885001)) (node (lf 17114800375) (lf 114360618450986) (lf 17114800375) (lf 17114800375))) (node (node (lf 123708011454623) (lf 810742494416699416) (lf 123708011454623) (lf 123708011454623)) (node (lf 105565935550622) (lf 9150512901047276126260) (lf 105565935550622) (lf 105565935550622)) (node (lf 1892515) (lf 882782497342357516) (lf 1892515) (lf 1892515)) (node (lf 3285391) (lf 134155988795496) (lf 3285391) (lf 3285391))) (node (node (lf 127554691580068) (lf 918821190502694940) (lf 127554691580068) (lf 127554691580068)) (node (lf 8560262142083443769480) (lf 139654889193596) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 9002857866071852417044) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3391821)))) (node (node (node (node (lf 1335429) (lf 3178857) (lf 1335429) (lf 1335429)) (node (lf 59927477723179) (lf 1008905279020367900) (lf 59927477723179) (lf 59927477723179)) (node (lf 130306155323595) (lf 9298239982621621616704) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930637) (lf 846770199171924010) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 13624254603) (lf 112161125400604) (lf 13624254603) (lf 13624254603)) (node (lf 819754100241744018) (lf 9297978755151535980574) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 15101206729) (lf 1004396186532397094) (lf 15101206729) (lf 15101206729)) (node (lf 132507192107217) (lf 134151425392676) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3691192343) (lf 1135014321366990912) (lf 3691192343) (lf 3691192343)) (node (lf 4362510361) (lf 109962706092076) (lf 4362510361) (lf 4362510361)) (node (lf 8389402717) (lf 936823494652854280) (lf 8389402717) (lf 8389402717)) (node (lf 8523833451) (lf 1071961172301299760) (lf 8523833451) (lf 8523833451))) (node (node (lf 125906229469349) (lf 918834384642424856) (lf 125906229469349) (lf 125906229469349)) (node (lf 1663171) (lf 7379562420672666271798) (lf 1663171) (lf 1663171)) (node (lf 15638241445) (lf 765699907113009166) (lf 15638241445) (lf 15638241445)) (lf 3424537))) (node (node (node (lf 1409392645) (lf 3277173) (lf 1409392645) (lf 1409392645)) (node (lf 103915460059277) (lf 17046683676) (lf 103915460059277) (lf 103915460059277)) (node (lf 8707854107422429315212) (lf 1004379691844468744) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 139104396091597) (lf 12751994942) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 13758472331) (lf 878307491057238046) (lf 13758472331) (lf 13758472331)) (node (lf 4094074917) (lf 9371810767442782191646) (lf 4094074917) (lf 4094074917)) (node (lf 778311) (lf 122609505796144) (lf 778311) (lf 778311)) (node (lf 2007157) (lf 855777391849898026) (lf 2007157) (lf 2007157))) (node (node (lf 10671579275) (lf 109955994845208) (lf 10671579275) (lf 10671579275)) (node (lf 33538661785629) (lf 9150666019036560490540) (lf 33538661785629) (lf 33538661785629)) (node (lf 1827023) (lf 81373255860236) (lf 1827023) (lf 1827023)) (node (lf 139104664527037) (lf 103366038880306) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 8486322021408760414342) (lf 918839882200645656) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 131954281152576) (lf 15503794375) (lf 15503794375)) (node (lf 16040911015) (lf 8560145012202737745934) (lf 16040911015) (lf 16040911015)) (lf 3309861))) (node (node (node (lf 7231862348606289805445) (lf 3383707) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 4228259879) (lf 1080976068271767580) (lf 4228259879) (lf 4228259879)) (node (lf 8191291231262545068174) (lf 1071979316256817164) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 7584211023) (lf 7231889378995314442276) (lf 7584211023) (lf 7584211023))) (node (node (lf 9597722761) (lf 878307492533633076) (lf 9597722761) (lf 9597722761)) (node (lf 103915996881045) (lf 9150395800859894513704) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108007568620961942) (lf 1071979320014913604) (lf 1108007568620961942) (lf 1108007568620961942)) (node (lf 16980549861) (lf 8560136020396645777450) (lf 16980549861) (lf 16980549861))) (node (node (lf 88521357615247) (lf 1116979577059786776) (lf 88521357615247) (lf 88521357615247)) (node (lf 69823350956087) (lf 138550545711156) (lf 69823350956087) (lf 69823350956087)) (node (lf 942181) (lf 91268860657676) (lf 942181) (lf 942181)) (node (lf 140204578889919) (lf 130854501072956) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 2751766537) (lf 1144037459110920216) (lf 2751766537) (lf 2751766537)) (node (lf 128107132035271) (lf 136353267253326) (lf 128107132035271) (lf 128107132035271)) (node (lf 136904835915945) (lf 8707628896098669903892) (lf 136904835915945) (lf 136904835915945)) (lf 3506497))) (node (node (node (lf 79791760605869319544422404) (lf 1335320) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 3288703017) (lf 9371702681051725103134) (lf 3288703017) (lf 3288703017)) (node (lf 12396716473473078755400) (lf 122606553661476) (lf 12396716473473078755400) (lf 12396716473473078755400)) (node (lf 62129856946281) (lf 6936777502612443775012) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 3422724115) (lf 15033720928) (lf 3422724115) (lf 3422724115)) (node (lf 1107989974220161190) (lf 8855301938875533361192) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 680011) (lf 6272631650169745866760) (lf 680011) (lf 680011)) (node (lf 16577880247) (lf 130853293113386) (lf 16577880247) (lf 16577880247))) (node (node (lf 319523) (lf 1008900880973791256) (lf 319523) (lf 319523)) (node (lf 1144019871287656606) (lf 9298167918430513791028) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990851) (lf 9395634188) (lf 1990851) (lf 1990851)) (lf 3178761)) (node (node (lf 1400875) (lf 11274616860) (lf 1400875) (lf 1400875)) (node (lf 13893214411) (lf 7600977398250670227520) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052579047833768) (lf 114359142055956) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457359)))) (node (node (node (node (lf 1335431) (lf 3342697) (lf 1335431) (lf 1335431)) (node (lf 59926672416805) (lf 12214255644) (lf 59926672416805) (lf 59926672416805)) (node (lf 130306155323589) (lf 8855355999663247949896) (lf 130306155323589) (lf 130306155323589)) (node (lf 110016824881924623630630956) (lf 1062942981286101034) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 11476885643) (lf 136352529055772) (lf 11476885643) (lf 11476885643)) (node (lf 1089971177395601554) (lf 112160789856286) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 14832672917) (lf 1062972118746890278) (lf 14832672917) (lf 14832672917)) (node (lf 132507124990184) (lf 846767993437683750) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 10671546515) (lf 1135017070347386952) (lf 10671546515) (lf 10671546515)) (node (lf 8120606745) (lf 131952938975276) (lf 8120606745) (lf 8120606745)) (node (lf 8389369885) (lf 7231970428395444469768) (lf 8389369885) (lf 8389369885)) (node (lf 17114816755) (lf 1044942872669356080) (lf 17114816755) (lf 17114816755))) (node (node (lf 8412526040113757855906) (lf 1135007169977434136) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 11953940561512599404548) (lf 9150449851752004452406) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 16443547845) (lf 6272631653468280750094) (lf 16443547845) (lf 16443547845)) (lf 3490077))) (node (node (node (lf 4630683653) (lf 3375481) (lf 4630683653) (lf 4630683653)) (node (lf 130304812884133) (lf 1008911876090232860) (lf 130304812884133) (lf 130304812884133)) (node (lf 61028197556295) (lf 122604673695752) (lf 61028197556295) (lf 61028197556295)) (node (lf 139104127590573) (lf 15839002732) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 13758734477) (lf 13087604776) (lf 13758734477) (lf 13758734477)) (node (lf 7852171301) (lf 9298167906335885885470) (lf 7852171301) (lf 7852171301)) (node (lf 974871) (lf 1062972119552196658) (lf 974871) (lf 974871)) (node (lf 139104933028083) (lf 1071950177184907306) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10478020865789331144716) (lf 131948911755288) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 11658630518499183001628) (lf 7600878312461798129716) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 12986944728738600517712) (lf 846764700271607820) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054703804) (lf 130853829984306) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 2751782949) (lf 1116998268757737496) (lf 2751782949) (lf 2751782949)) (node (lf 8486430125394151096454) (lf 113263120072776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1908841) (lf 1098966279941685268) (lf 1908841) (lf 1908841)) (lf 3457325))) (node (node (node (lf 9597689991) (lf 3506559) (lf 9597689991) (lf 9597689991)) (node (lf 7449600049) (lf 1080977167783411740) (lf 7449600049) (lf 7449600049)) (node (lf 1712209) (lf 1004393985898496014) (lf 1712209) (lf 1712209)) (node (lf 132507192090831) (lf 8781415881189735350308) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 14026924169) (lf 1116991671687995444) (lf 14026924169) (lf 14026924169)) (node (lf 1098981675319574692) (lf 9371765736944066543656) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 8120901705) (lf 1071979320820219984) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040563618513076) (lf 103365502009386) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 105014031999119) (lf 819747494782369816) (lf 105014031999119) (lf 105014031999119)) (node (lf 4228309023) (lf 8265006135112823734324) (lf 4228309023) (lf 4228309023)) (node (lf 1892581) (lf 7010528436916257636364) (lf 1892581) (lf 1892581)) (node (lf 1148555360443547838) (lf 114362363281476) (lf 1148555360443547838) (lf 1148555360443547838))) (node (node (lf 7046832169) (lf 1135043453861691416) (lf 7046832169) (lf 7046832169)) (node (lf 119310502109321) (lf 136354475212896) (lf 119310502109321) (lf 119310502109321)) (node (lf 132506789388457) (lf 855765297221992468) (lf 132506789388457) (lf 132506789388457)) (lf 3195205))) (node (node (node (lf 13490004103) (lf 123158389325848) (lf 13490004103) (lf 13490004103)) (node (lf 7583703081) (lf 7084360459103108497438) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 122608164274236) (lf 14027448525) (lf 14027448525)) (node (lf 62129856913457) (lf 7231970443788607258660) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013723795) (lf 16644333688) (lf 12013723795) (lf 12013723795)) (node (lf 9076653868811560468630) (lf 9371873823335123632168) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 104576584825608356753915930) (lf 90169080578056) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 9372063017957968363702) (lf 1098976173398310960) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1400995) (lf 12080021528) (lf 1400995) (lf 1400995)) (node (lf 4362592305) (lf 9372026952319524274228) (lf 4362592305) (lf 4362592305)) (node (lf 7315726437) (lf 7010609501709550452748) (lf 7315726437) (lf 7315726437)) (lf 3326217)) (node (node (lf 1053936882281627786) (lf 927833887449874460) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893197963) (lf 9298077853035035983936) (lf 13893197963) (lf 13893197963)) (node (lf 7315742763) (lf 134150351650836) (lf 7315742763) (lf 7315742763)) (lf 3293521))))) (node (node (node (node (node (lf 90119) (lf 3408225) (lf 90119) (lf 90119)) (node (lf 33538393350187) (lf 927836086473162780) (lf 33538393350187) (lf 33538393350187)) (node (lf 59928820162573) (lf 9298086860234290741312) (lf 59928820162573) (lf 59928820162573)) (node (lf 16846282987) (lf 1098968479770247204) (lf 16846282987) (lf 16846282987))) (node (node (lf 900812293645844612) (lf 107214597963804) (lf 900812293645844612) (lf 900812293645844612)) (node (lf 11216124835161333661736) (lf 9371756724247253647390) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 16174948559) (lf 1004396186398179364) (lf 16174948559) (lf 16174948559)) (node (lf 62129454063665) (lf 9002857874867945439268) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182836929063844724740) (lf 17047249022) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 4362526761) (lf 8855247897879028072492) (lf 4362526761) (lf 4362526761)) (node (lf 1827019) (lf 6936741458422261956616) (lf 1827019) (lf 1827019)) (node (lf 136905708437736) (lf 1044938474622779440) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414894044227608610) (lf 1008905279020367896) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 12953567420) (lf 112162400469046) (lf 12953567420) (lf 12953567420)) (node (lf 7315693605) (lf 9002866868873060663308) (lf 7315693605) (lf 7315693605)) (lf 3178773))) (node (node (node (lf 1335443) (lf 3342701) (lf 1335443) (lf 1335443)) (node (lf 59927477723173) (lf 13422362652) (lf 59927477723173) (lf 59927477723173)) (node (lf 121509793800333) (lf 9372062994310682837068) (lf 121509793800333) (lf 121509793800333)) (node (lf 132507057873069) (lf 129753110380592) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 9887652997285959254020) (lf 878296495940796446) (lf 9887652997285959254020) (lf 9887652997285959254020)) (node (lf 7852171315) (lf 138549069316126) (lf 7852171315) (lf 7852171315)) (node (lf 134154915709076) (lf 1004410480452206634) (lf 134154915709076) (lf 134154915709076)) (node (lf 7852679219) (lf 103365233573926) (lf 7852679219) (lf 7852679219))) (node (node (lf 819742003734659206) (lf 1144037461594194016) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1548349) (lf 7600959372857044434988) (lf 1548349) (lf 1548349)) (node (lf 2072797) (lf 78074720927756) (lf 2072797) (lf 2072797)) (node (lf 14020088513050675216444) (lf 13959299120) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 88859811120682653817520134) (lf 13825064984) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 13490495621) (lf 9371954895824997842998) (lf 13490495621) (lf 13490495621)) (node (lf 7047274535) (lf 765690005200125966) (lf 7047274535) (lf 7047274535)) (lf 3473695))) (node (node (node (lf 13221568645) (lf 3219847) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877763674252) (lf 918844280247222300) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 100949364644899552838074382) (lf 1004380791624548364) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 8855504637150434525356) (lf 6936723459416915230756) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 10671480971) (lf 918841537910636588) (lf 10671480971) (lf 10671480971)) (node (lf 64324987297813) (lf 9372062969021915398174) (lf 64324987297813) (lf 64324987297813)) (node (lf 1777815) (lf 1004417078864248894) (lf 1777815) (lf 1777815)) (node (lf 16443662517) (lf 8560090984400371990570) (lf 16443662517) (lf 16443662517))) (node (node (lf 1302559) (lf 810734797835190296) (lf 1302559) (lf 1302559)) (node (lf 105565801316524) (lf 105565196386356) (lf 105565801316524) (lf 105565801316524)) (node (lf 123709622460577) (lf 6567779557548658819084) (lf 123709622460577) (lf 123709622460577)) (node (lf 2089087) (lf 8560172059089269456956) (lf 2089087) (lf 2089087))) (node (node (lf 57727649128487) (lf 1117004865827602456) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874249) (lf 139651399532616) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 6936714443421567451156) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (lf 3162419))) (node (node (node (lf 11208417415) (lf 107213926793240) (lf 11208417415) (lf 11208417415)) (node (lf 4228210703) (lf 1144037459110920220) (lf 4228210703) (lf 4228210703)) (node (lf 62127843434569) (lf 1004410478573158414) (lf 62127843434569) (lf 62127843434569)) (node (lf 140203773452495) (lf 855774093315014692) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14027071625) (lf 918841538581725238) (lf 14027071625) (lf 14027071625)) (node (lf 105015642841255) (lf 123156577386536) (lf 105015642841255) (lf 105015642841255)) (node (lf 2040025) (lf 15973736558) (lf 2040025) (lf 2040025)) (node (lf 8523800679) (lf 8560172049193664806954) (lf 8523800679) (lf 8523800679))) (node (node (lf 8191210140077751713934) (lf 1116985074618007576) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117047) (lf 9150485879449511854132) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925351) (lf 801717702841729036) (lf 1925351) (lf 1925351)) (node (lf 3187075) (lf 130855843250256) (lf 3187075) (lf 3187075))) (node (node (lf 128104447402121) (lf 819741997224149020) (lf 128104447402121) (lf 128104447402121)) (node (lf 7969930299079227113608) (lf 139654083887216) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 8707664924895688933396) (lf 136905372803241) (lf 136905372803241)) (lf 3375433)))) (node (node (node (node (lf 1106053) (lf 3514795) (lf 1106053) (lf 1106053)) (node (lf 24741897609229) (lf 12080021532) (lf 24741897609229) (lf 24741897609229)) (node (lf 100344827885064449117683724) (lf 9298167925027583557696) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15772246187) (lf 11141382182) (lf 15772246187) (lf 15772246187))) (node (node (lf 9597722763) (lf 1597468) (lf 9597722763) (lf 9597722763)) (node (lf 133602945179827) (lf 7600878300367170224158) (lf 133602945179827) (lf 133602945179827)) (node (lf 132506252353741) (lf 1062972118612672548) (lf 132506252353741) (lf 132506252353741)) (node (lf 13577312605488242360368) (lf 127554355527716) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 98966046916740) (lf 1008913531800387648) (lf 98966046916740) (lf 98966046916740)) (node (lf 8120623145) (lf 9150404810258172526636) (lf 8120623145) (lf 8120623145)) (node (lf 2056347) (lf 93467615510536) (lf 2056347) (lf 2056347)) (node (lf 136905574121688) (lf 12616958000) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 95119098552453) (lf 1144013269854748696) (lf 95119098552453) (lf 95119098552453)) (node (lf 565315) (lf 136351656640566) (lf 565315) (lf 565315)) (node (lf 15906709733) (lf 129751768203276) (lf 15906709733) (lf 15906709733)) (lf 3293461))) (node (node (node (lf 1409359877) (lf 3482023) (lf 1409359877) (lf 1409359877)) (node (lf 103915460059301) (lf 16107044892) (lf 103915460059301) (lf 103915460059301)) (node (lf 8117504253868195217548) (lf 9372081019704308629600) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139104396091621) (lf 1062952876890751036) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 81000834017453136196747268) (lf 10940039198) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 29140480991253) (lf 8855301933377975222302) (lf 29140480991253) (lf 29140480991253)) (node (lf 729111) (lf 122607492284464) (lf 729111) (lf 729111)) (node (lf 16577880243) (lf 129753513033766) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 100059182235672) (lf 1269787) (lf 1269787)) (node (lf 35738221912093) (lf 8265069181109560524844) (lf 35738221912093) (lf 35738221912093)) (node (lf 1040479) (lf 7010429357724455305228) (lf 1040479) (lf 1040479)) (node (lf 139105067245757) (lf 15972810800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 819747502366670982) (lf 16912449560) (lf 819747502366670982) (lf 819747502366670982)) (node (lf 1630279) (lf 112163071557696) (lf 1630279) (lf 1630279)) (node (lf 15638257831) (lf 936826793187737614) (lf 15638257831) (lf 15638257831)) (lf 3195173))) (node (node (node (lf 11074183301) (lf 3506557) (lf 11074183301) (lf 11074183301)) (node (lf 4228259883) (lf 1144024264971190300) (lf 4228259883) (lf 4228259883)) (node (lf 131405532717199) (lf 1004396184787566604) (lf 131405532717199) (lf 131405532717199)) (node (lf 1957999) (lf 6567806592340562624548) (lf 1957999) (lf 1957999))) (node (node (lf 13892837519) (lf 878301994975412276) (lf 13892837519) (lf 13892837519)) (node (lf 99517816152213) (lf 98967321215016) (lf 99517816152213) (lf 99517816152213)) (node (lf 2023623) (lf 1004417079266902084) (lf 2023623) (lf 2023623)) (node (lf 16712114405) (lf 7010609518202224869418) (lf 16712114405) (lf 16712114405))) (node (node (lf 10551960982613777367054) (lf 900806791724777496) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1564735) (lf 123157382692916) (lf 1564735) (lf 1564735)) (node (lf 1013431976714698912) (lf 9002749775282748817420) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 14093884494345342271550) (lf 114361826410556) (lf 14093884494345342271550) (lf 14093884494345342271550))) (node (node (lf 3288670245) (lf 1144027563506122776) (lf 3288670245) (lf 3288670245)) (node (lf 99135754527527676485861384) (lf 139651667968076) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404873) (lf 765693303735009300) (lf 132506789404873) (lf 132506789404873)) (lf 3350935))) (node (node (node (lf 40134926082057) (lf 100060054863896) (lf 40134926082057) (lf 40134926082057)) (node (lf 7449600039) (lf 1144052852273938460) (lf 7449600039) (lf 7449600039)) (node (lf 62128917192781) (lf 1004392886789505044) (lf 62128917192781) (lf 62128917192781)) (node (lf 1144046262788341966) (lf 1071946878650023972) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 114359947870348) (lf 13423370312) (lf 114359947870348) (lf 114359947870348)) (node (lf 105015642742935) (lf 7527136365566029725736) (lf 105015642742935) (lf 105015642742935)) (node (lf 761931) (lf 1062937482117349384) (lf 761931) (lf 761931)) (node (lf 16712130791) (lf 127554758180906) (lf 16712130791) (lf 16712130791))) (node (node (lf 15101075617) (lf 819749693805658136) (lf 15101075617) (lf 15101075617)) (node (lf 139650863194294) (lf 9298086853637220974644) (lf 139650863194294) (lf 139650863194294)) (node (lf 1990891) (lf 936825693676109836) (lf 1990891) (lf 1990891)) (node (lf 3318163) (lf 130857722298476) (lf 3318163) (lf 3318163))) (node (node (lf 1044928033423917192) (lf 927828389891653660) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 8560262142083443753096) (lf 7600959383852160712768) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 103364025614356) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3359055)))) (node (node (node (node (lf 1597573) (lf 3211625) (lf 1597573) (lf 1597573)) (node (lf 59926403964941) (lf 1080962874132037660) (lf 59926403964941) (lf 59926403964941)) (node (lf 114912724082829) (lf 9372026958916594040896) (lf 114912724082829) (lf 114912724082829)) (node (lf 68727060930605) (lf 882798996190953514) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 10403045515) (lf 112163272884252) (lf 10403045515) (lf 10403045515)) (node (lf 1089971177462849698) (lf 9371765731446508404766) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 16174948553) (lf 122606686961702) (lf 16174948553) (lf 16174948553)) (node (lf 132507192074449) (lf 765703199339659302) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 2080563219) (lf 1144019869408149568) (lf 2080563219) (lf 2080563219)) (node (lf 8120705077) (lf 112161729380396) (lf 8120705077) (lf 8120705077)) (node (lf 6510321693) (lf 1044909887320358920) (lf 6510321693) (lf 6510321693)) (node (lf 17114833147) (lf 1098982770468175920) (lf 17114833147) (lf 17114833147))) (node (node (lf 99517413499013) (lf 1008906378532012056) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 7527136373262611120182) (lf 1613893) (lf 1613893)) (node (lf 16443613413) (lf 87970460073998) (lf 16443613413) (lf 16443613413)) (lf 3375389))) (node (node (node (lf 2483134469) (lf 3309941) (lf 2483134469) (lf 2483134469)) (node (lf 130304812884139) (lf 900825483422728220) (lf 130304812884139) (lf 130304812884139)) (node (lf 8707854109071898083468) (lf 1004380791356112904) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104396091565) (lf 13154648132) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 112711552835723) (lf 900827138461597726) (lf 112711552835723) (lf 112711552835723)) (node (lf 4094074901) (lf 9150503881753393463326) (lf 4094074901) (lf 4094074901)) (node (lf 778263) (lf 127558314950704) (lf 778263) (lf 778263)) (node (lf 68727597867061) (lf 936842186350526506) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 86871821664394) (lf 112155286536216) (lf 86871821664394) (lf 86871821664394)) (node (lf 68723570810925) (lf 9372062976718496792620) (lf 68723570810925) (lf 68723570810925)) (node (lf 2089183) (lf 738678309214519308) (lf 2089183) (lf 2089183)) (node (lf 139104664395965) (lf 8707718984583891894322) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 1035927981061849222) (lf 927847081589604376) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13490512007) (lf 136352327729216) (lf 13490512007) (lf 13490512007)) (node (lf 16577781927) (lf 738678309751390228) (lf 16577781927) (lf 16577781927)) (lf 3326245))) (node (node (node (lf 1105927) (lf 3408255) (lf 1105927) (lf 1105927)) (node (lf 3288653839) (lf 1117004865827602460) (lf 3288653839) (lf 3288653839)) (node (lf 8781650092566125297806) (lf 14966423564) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 8523735147) (lf 7674611236765148987428) (lf 8523735147) (lf 8523735147))) (node (node (lf 10805698701) (lf 1008913530995081268) (lf 10805698701) (lf 10805698701)) (node (lf 134702859460773) (lf 100066832859176) (lf 134702859460773) (lf 134702859460773)) (node (lf 6510288969) (lf 1044957723055947856) (lf 6510288969) (lf 6510288969)) (node (lf 139104664461493) (lf 8707709972986590625834) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 105014166282395) (lf 1134993975837704216) (lf 105014166282395) (lf 105014166282395)) (node (lf 4362592287) (lf 139650057355316) (lf 4362592287) (lf 4362592287)) (node (lf 876647) (lf 765688905688498188) (lf 876647) (lf 876647)) (node (lf 140204578824383) (lf 134153036005436) (lf 140204578824383) (lf 140204578824383))) (node (node (lf 7046766629) (lf 1117024657037197336) (lf 7046766629) (lf 7046766629)) (node (lf 128107132035269) (lf 138552290541646) (lf 128107132035269) (lf 128107132035269)) (node (lf 128108608430249) (lf 9002776801278559600660) (lf 128108608430249) (lf 128108608430249)) (lf 3522881))) (node (node (node (lf 9740205152083657170950) (lf 548888) (lf 9740205152083657170950) (lf 9740205152083657170950)) (node (lf 4362477613) (lf 94568603549726) (lf 4362477613) (lf 4362477613)) (node (lf 114912858317001) (lf 122606687879206) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129856946257) (lf 8707664933691781955620) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 10134659219) (lf 15033983072) (lf 10134659219) (lf 10134659219)) (node (lf 1107989974220161174) (lf 9150449844055423057960) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1007691) (lf 738665108900970504) (lf 1007691) (lf 1007691)) (node (lf 17114783975) (lf 846774590507466800) (lf 17114783975) (lf 17114783975))) (node (node (lf 417827) (lf 1116987273641295896) (lf 417827) (lf 417827)) (node (lf 139650796011678) (lf 9371954894725486215220) (lf 139650796011678) (lf 139650796011678)) (node (lf 1990819) (lf 7010564465713276665868) (lf 1990819) (lf 1990819)) (lf 3211529)) (node (node (lf 129204227498123) (lf 864783491727163420) (lf 129204227498123) (lf 129204227498123)) (node (lf 15772262603) (lf 8265060184905422045248) (lf 15772262603) (lf 15772262603)) (node (lf 9150666052578913616040) (lf 9003074038853966594068) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490127)))) (node (node (node (node (lf 1597575) (lf 3178861) (lf 1597575) (lf 1597575)) (node (lf 33538393350157) (lf 864791188308672540) (lf 33538393350157) (lf 33538393350157)) (node (lf 114912724033677) (lf 8855365006862502707272) (lf 114912724033677) (lf 114912724033677)) (node (lf 110016382146554406048989228) (lf 1098971778305130538) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 13624500363) (lf 138549404860444) (lf 13624500363) (lf 13624500363)) (node (lf 1482805) (lf 113260301500446) (lf 1482805) (lf 1482805)) (node (lf 16443285653) (lf 14966636582) (lf 16443285653) (lf 16443285653)) (node (lf 1085498367919587536) (lf 855775192826642470) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12282159251) (lf 1144024267454660680) (lf 12282159251) (lf 12282159251)) (node (lf 4362412057) (lf 136350985551916) (lf 4362412057) (lf 4362412057)) (node (lf 1843421) (lf 7674692286165279014920) (lf 1843421) (lf 1843421)) (node (lf 17114816747) (lf 1062957271447273520) (lf 17114816747) (lf 17114816747))) (node (node (lf 8412490009117514285188) (lf 1144014369366392856) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 13758963909) (lf 9298023804341949300790) (lf 13758963909) (lf 13758963909)) (node (lf 16443547813) (lf 738668407435853838) (lf 16443547813) (lf 16443547813)) (lf 3522845))) (node (node (node (lf 4630814725) (lf 3424633) (lf 4630814725) (lf 4630814725)) (node (lf 130303739076749) (lf 1080969471201902620) (lf 130303739076749) (lf 130303739076749)) (node (lf 100949364644900102929465414) (lf 1004406080123928584) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 130307497500845) (lf 15973220462) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 918828891447050372) (lf 864783498371137576) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 7852171285) (lf 9371954882630858309662) (lf 7852171285) (lf 7852171285)) (node (lf 103367511432038938879508502) (lf 1062972120223285308) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 16712114419) (lf 1098971775351783466) (lf 16712114419) (lf 16712114419))) (node (node (lf 10478164980977407000588) (lf 136347495137304) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 106115557138605) (lf 8264961099116549947444) (lf 106115557138605) (lf 106115557138605)) (node (lf 12986944728738600517712) (lf 1062937482385784844) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 1139548161054572732) (lf 134152364916786) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 22542605918217) (lf 1135012667535654936) (lf 22542605918217) (lf 22542605918217)) (node (lf 1646665) (lf 123158724870216) (lf 1646665) (lf 1646665)) (node (lf 66528037642313) (lf 10738630676) (lf 66528037642313) (lf 66528037642313)) (lf 3211569))) (node (node (node (lf 10134560903) (lf 3539327) (lf 10134560903) (lf 10134560903)) (node (lf 7449485327) (lf 1135020364117164060) (lf 7449485327) (lf 7449485327)) (node (lf 44535523156041) (lf 1004396184921784334) (lf 44535523156041) (lf 44535523156041)) (node (lf 140203907735783) (lf 9002776810074652622884) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 14027071631) (lf 12214255651) (lf 14027071631) (lf 14027071631)) (node (lf 1098981675319574676) (lf 105564391079976) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 5973286937) (lf 15571083368) (lf 5973286937) (lf 5973286937)) (node (lf 2023543) (lf 8707718980185845383210) (lf 2023543) (lf 2023543))) (node (node (lf 8191075032088930599054) (lf 11274616856) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 8523341879) (lf 8855301945472603127860) (lf 8523341879) (lf 8523341879)) (node (lf 1925349) (lf 8707628891700623392780) (lf 1925349) (lf 1925349)) (node (lf 1148555359906676926) (lf 127556503011396) (lf 1148555359906676926) (lf 1148555359906676926))) (node (node (lf 57727649128457) (lf 1144050653250650136) (lf 57727649128457) (lf 57727649128457)) (node (lf 128106595131529) (lf 138553498501216) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 1062930883168043028) (lf 136904835899593) (lf 136904835899593)) (lf 3227973))) (node (node (node (lf 11342520453) (lf 139651063988248) (lf 11342520453) (lf 11342520453)) (node (lf 7583834161) (lf 8264952079822667284510) (lf 7583834161) (lf 7583834161)) (node (lf 132505178595529) (lf 122608298491966) (lf 132505178595529) (lf 132505178595529)) (node (lf 62129856716849) (lf 7674692301558441803812) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013756563) (lf 16644595832) (lf 12013756563) (lf 12013756563)) (node (lf 4362526773) (lf 8855446054063609479208) (lf 4362526773) (lf 4362526773)) (node (lf 1827037) (lf 747672308155727880) (lf 1827037) (lf 1827037)) (node (lf 2039929) (lf 11945787440) (lf 2039929) (lf 2039929))) (node (node (lf 1466531) (lf 864790088797028376) (lf 1466531) (lf 1466531)) (node (lf 4362575921) (lf 9372062981116543303732) (lf 4362575921) (lf 4362575921)) (node (lf 7047258181) (lf 8707709956493916209164) (lf 7047258181) (lf 7047258181)) (lf 3195149)) (node (node (lf 1053936882281627786) (lf 819749693805658140) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 8634004080183119200394) (lf 9371864829330008408128) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 765702107344224292) (lf 16040960235) (lf 16040960235)) (lf 3490135))))) (node (node (node (node (node (lf 155655) (lf 3440993) (lf 155655) (lf 155655)) (node (lf 26941055131661) (lf 1080958476085461020) (lf 26941055131661) (lf 26941055131661)) (node (lf 59928551661581) (lf 9371873836529263165504) (lf 59928551661581) (lf 59928551661581)) (node (lf 16040943819) (lf 11007164452) (lf 16040943819) (lf 16040943819))) (node (node (lf 1138699) (lf 286748) (lf 1138699) (lf 1138699)) (node (lf 11289650596080848748562) (lf 100066161770526) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 123709085556937) (lf 122606552743972) (lf 123709085556937) (lf 123709085556937)) (node (lf 13577312605488510992464) (lf 103365099356196) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 10182836931262867980292) (lf 900827140743299136) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 4362526745) (lf 9150395803058917769260) (lf 4362526745) (lf 4362526745)) (node (lf 2056415) (lf 7231889363602151653384) (lf 2056415) (lf 2056415)) (node (lf 136905708437720) (lf 1062952873400696880) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 88255274378863047984037892) (lf 1080962874132037656) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 106115624304800) (lf 113261912113206) (lf 106115624304800) (lf 106115624304800)) (node (lf 7852564549) (lf 104463000387596) (lf 7852564549) (lf 7852564549)) (lf 3195157))) (node (node (node (lf 1597587) (lf 3285391) (lf 1597587) (lf 1597587)) (node (lf 59926403915789) (lf 13690830876) (lf 59926403915789) (lf 59926403915789)) (node (lf 130305886822541) (lf 8855446074954330406990) (lf 130305886822541) (lf 130305886822541)) (node (lf 139104127639757) (lf 130852622024752) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 9887797112474035109892) (lf 819741997224189982) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 33538661834789) (lf 139648580960286) (lf 33538661834789) (lf 33538661834789)) (node (lf 134155184144532) (lf 1071979318270083114) (lf 134155184144532) (lf 134155184144532)) (node (lf 16577896691) (lf 104464745218086) (lf 16577896691) (lf 16577896691))) (node (node (lf 1677910025) (lf 86863432089624) (lf 1677910025) (lf 1677910025)) (node (lf 35738221977645) (lf 8265042159511796252716) (lf 35738221977645) (lf 35738221977645)) (node (lf 16980353229) (lf 6051198665889813790732) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050138345532) (lf 15570108464) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 15033171992) (lf 100616656707719) (lf 100616656707719)) (node (lf 15369609413) (lf 9298276005921082507318) (lf 15369609413) (lf 15369609413)) (node (lf 16040927463) (lf 6936741461720796839950) (lf 16040927463) (lf 16040927463)) (lf 3490079))) (node (node (node (lf 10000375941) (lf 3375485) (lf 10000375941) (lf 10000375941)) (node (lf 8707709974640019669132) (lf 1080973869248479260) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 131405666967755) (lf 122606285062156) (lf 131405666967755) (lf 131405666967755)) (node (lf 9298240007368015970476) (lf 8560036937906308562980) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 13892706443) (lf 1008900885470511148) (lf 13892706443) (lf 13892706443)) (node (lf 103915996995749) (lf 9372080983420424912926) (lf 103915996995749) (lf 103915996995749)) (node (lf 1827015) (lf 1062972120357503038) (lf 1827015) (lf 1827015)) (node (lf 139104933028069) (lf 8707664936990316838954) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 10551960965571011592206) (lf 819741997224149016) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 138551351550132) (lf 109963242962996) (lf 138551351550132) (lf 138551351550132)) (node (lf 1013431976714764496) (lf 6936714439023520940044) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 14093884496544902529118) (lf 107764756545596) (lf 14093884496544902529118) (lf 14093884496544902529118))) (node (node (lf 2751782921) (lf 1135019264605519896) (lf 2751782921) (lf 2751782921)) (node (lf 99135754527527676485877828) (lf 123158993305676) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487591464) (lf 8707601874500905631764) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (lf 3227955))) (node (node (node (lf 13356032135) (lf 98966985670680) (lf 13356032135) (lf 13356032135)) (node (lf 7449600043) (lf 1135039055815114780) (lf 7449600043) (lf 7449600043)) (node (lf 62128917192783) (lf 1004417075643023374) (lf 62128917192783) (lf 62128917192783)) (node (lf 1144046262788374758) (lf 936838887815643172) (lf 1144046262788374758) (lf 1144046262788374758))) (node (node (lf 87970460827784) (lf 1144021519950659638) (lf 87970460827784) (lf 87970460827784)) (node (lf 135802505322675) (lf 136350717116456) (lf 135802505322675) (lf 135802505322675)) (node (lf 15101272265) (lf 630578717843881992) (lf 15101272265) (lf 15101272265)) (node (lf 8523800631) (lf 107763548586026) (lf 8523800631) (lf 8523800631))) (node (node (lf 12953329823) (lf 1134999473395925016) (lf 12953329823) (lf 12953329823)) (node (lf 140200686117023) (lf 9371846808334429126708) (lf 140200686117023) (lf 140200686117023)) (node (lf 1990887) (lf 846753699786522636) (lf 1990887) (lf 1990887)) (node (lf 3252619) (lf 129757942218856) (lf 3252619) (lf 3252619))) (node (node (lf 128104447385737) (lf 10603446300) (lf 128104447385737) (lf 128104447385737)) (node (lf 8560226109437932765320) (lf 138555109113976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 9002812830075578630164) (lf 132506789159081) (lf 132506789159081)) (lf 3424585)))) (node (node (node (node (lf 1138821) (lf 3539297) (lf 1138821) (lf 1138821)) (node (lf 59926403964965) (lf 864790088797028380) (lf 59926403964965) (lf 59926403964965)) (node (lf 100344827939109294114947084) (lf 9371954901322555981888) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9224444023324234301610) (lf 93469226172458) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10403029131) (lf 107215269134364) (lf 10403029131) (lf 10403029131)) (node (lf 133602810945683) (lf 8264961087021922041886) (lf 133602810945683) (lf 133602810945683)) (node (lf 15101206733) (lf 1071979317867429924) (lf 15101206733) (lf 15101206733)) (node (lf 13577312604388730732592) (lf 9003074047650059616292) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 1237015) (lf 1080971125838446656) (lf 1237015) (lf 1237015)) (node (lf 8120623129) (lf 9371765739143089799212) (lf 8120623129) (lf 8120623129)) (node (lf 1126021967398912154) (lf 846751500763267080) (lf 1126021967398912154) (lf 1126021967398912154)) (node (lf 2056315) (lf 1044939574134423600) (lf 2056315) (lf 2056315))) (node (node (lf 125905692598437) (lf 12214255640) (lf 125905692598437) (lf 125905692598437)) (node (lf 1614019) (lf 138550679928886) (lf 1614019) (lf 1614019)) (node (lf 16443580645) (lf 130851279847436) (lf 16443580645) (lf 16443580645)) (lf 3326229))) (node (node (node (lf 2483101701) (lf 3506545) (lf 2483101701) (lf 2483101701)) (node (lf 95119232770189) (lf 16643981340) (lf 95119232770189) (lf 95119232770189)) (node (lf 8707800064226900869260) (lf 9298276037806919712880) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 132507057823949) (lf 1071960076145508412) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 9887797121271134789636) (lf 13087522846) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 64324987412517) (lf 9150449838557864919070) (lf 64324987412517) (lf 64324987412517)) (node (lf 680007) (lf 122608163455024) (lf 680007) (lf 680007)) (node (lf 16846315699) (lf 801734195516145706) (lf 16846315699) (lf 16846315699))) (node (node (lf 2080612379) (lf 229400) (lf 2080612379) (lf 2080612379)) (node (lf 68723839311917) (lf 8855364991469339918380) (lf 68723839311917) (lf 68723839311917)) (node (lf 778271) (lf 8707529812508821061644) (lf 778271) (lf 778271)) (node (lf 139105067180221) (lf 16375513136) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 1035927981128999074) (lf 17046683672) (lf 1035927981128999074) (lf 1035927981128999074)) (node (lf 5302198343) (lf 113262583201856) (lf 5302198343) (lf 5302198343)) (node (lf 16577847527) (lf 9529851918) (lf 16577847527) (lf 16577847527)) (lf 3227941))) (node (node (node (lf 13221666949) (lf 3539325) (lf 13221666949) (lf 13221666949)) (node (lf 3288686607) (lf 927853678659469340) (lf 3288686607) (lf 3288686607)) (node (lf 131405532684431) (lf 122604942131212) (lf 131405532684431) (lf 131405532684431)) (node (lf 69826572574799) (lf 6936741473815424745508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 113810124955787) (lf 12080930868) (lf 113810124955787) (lf 113810124955787)) (node (lf 134702322573477) (lf 7084360464600666636328) (lf 134702322573477) (lf 134702322573477)) (node (lf 1630359) (lf 1044957722250641476) (lf 1630359) (lf 1630359)) (node (lf 136905641205941) (lf 7231970447087142141994) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 86441664369572064459407374) (lf 1008893184392282136) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 4362592311) (lf 131953475846196) (lf 4362592311) (lf 4362592311)) (node (lf 1013431976446263456) (lf 90169349013516) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 115457101795695841518534718) (lf 127555966140476) (lf 115457101795695841518534718) (lf 115457101795695841518534718))) (node (node (lf 26940786647049) (lf 1080987063388209176) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595147973) (lf 123159127523406) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404841) (lf 6567806583544469602324) (lf 132506789404841) (lf 132506789404841)) (lf 3375425))) (node (node (node (lf 9740061028098481635332) (lf 107214597963800) (lf 9740061028098481635332) (lf 9740061028098481635332)) (node (lf 7449403407) (lf 92369580261406) (lf 7449403407) (lf 7449403407)) (node (lf 62128917192777) (lf 1004396185324437524) (lf 62128917192777) (lf 62128917192777)) (node (lf 1144045712696983758) (lf 1098968476816900132) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 114359947870344) (lf 13691805772) (lf 114359947870344) (lf 114359947870344)) (node (lf 135802505322663) (lf 7600923341861002149928) (lf 135802505322663) (lf 135802505322663)) (node (lf 1007709) (lf 10738532360) (lf 1007709) (lf 1007709)) (node (lf 16712130743) (lf 9003074050948594499626) (lf 16712130743) (lf 16712130743))) (node (node (lf 123158188531870) (lf 11543085080) (lf 123158188531870) (lf 123158188531870)) (node (lf 1144019871287656606) (lf 8855446060660679245876) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1925315) (lf 1062926485121531916) (lf 1925315) (lf 1925315)) (node (lf 3350935) (lf 134156257230956) (lf 3350935) (lf 3350935))) (node (node (lf 127554691580040) (lf 1134993975837704220) (lf 127554691580040) (lf 127554691580040)) (node (lf 1663051) (lf 8855337980866691924032) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 8707718968091217477652) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3408207)))) (node (node (node (node (lf 1138823) (lf 3228009) (lf 1138823) (lf 1138823)) (node (lf 33538393350181) (lf 1116991671687872540) (lf 33538393350181) (lf 33538393350181)) (node (lf 130305886871749) (lf 9372062987713613070400) (lf 130305886871749) (lf 130305886871749)) (node (lf 62129722466349) (lf 936842191719497770) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 11476787339) (lf 123158389325852) (lf 11476787339) (lf 11476787339)) (node (lf 8929043885775664726162) (lf 105563719991326) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 16175079633) (lf 1004406082137194534) (lf 16175079633) (lf 16175079633)) (node (lf 132507057856721) (lf 6936741474914936373286) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 2080563207) (lf 1144021520621748288) (lf 2080563207) (lf 2080563207)) (node (lf 3557105689) (lf 113261241024556) (lf 3557105689) (lf 3557105689)) (node (lf 8389369933) (lf 1062924286098276360) (lf 8389369933) (lf 8389369933)) (node (lf 16980599027) (lf 12751192112) (lf 16980599027) (lf 16980599027))) (node (node (lf 125906229502117) (lf 1080963973643681816) (lf 125906229502117) (lf 125906229502117)) (node (lf 97926681079912863791333380) (lf 7600923349557583544374) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906676933) (lf 1062937482520002574) (lf 15906676933) (lf 15906676933)) (lf 3391773))) (node (node (node (lf 4630618117) (lf 3342709) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 918839882200645660) (lf 130303739125901) (lf 130303739125901)) (node (lf 1695823) (lf 1004393985495842824) (lf 1695823) (lf 1695823)) (node (lf 132507057627309) (lf 13959954512) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 11610988677) (lf 1008895937332641822) (lf 11610988677) (lf 11610988677)) (node (lf 7852236853) (lf 8855446048566051340318) (lf 7852236853) (lf 7852236853)) (node (lf 974919) (lf 130856849883184) (lf 974919) (lf 974919)) (node (lf 13724918087124272316468) (lf 1044928579018031146) (lf 13724918087124272316468) (lf 13724918087124272316468))) (node (node (lf 33537051025421) (lf 113254932381720) (lf 33537051025421) (lf 33537051025421)) (node (lf 68723570810909) (lf 100067638165556) (lf 68723570810909) (lf 68723570810909)) (node (lf 1826975) (lf 765699906978791436) (lf 1826975) (lf 1826975)) (node (lf 139104127525053) (lf 9003074055346641010738) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 1384489) (lf 1008911876090232856) (lf 1384489) (lf 1384489)) (node (lf 15503843527) (lf 138551351017536) (lf 15503843527) (lf 15503843527)) (node (lf 15503777959) (lf 765699907515662356) (lf 15503777959) (lf 15503777959)) (lf 3162407))) (node (node (node (lf 1006706695) (lf 3441023) (lf 1006706695) (lf 1006706695)) (node (lf 7449485351) (lf 1135019264605519900) (lf 7449485351) (lf 7449485351)) (node (lf 8781650092566125265038) (lf 122606285078542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 8523735119) (lf 8560054952304818077732) (lf 8523735119) (lf 8523735119))) (node (node (lf 14026924173) (lf 1116991671687872547) (lf 14026924173) (lf 14026924173)) (node (lf 134702859460757) (lf 7084369471799921393704) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120967257) (lf 1062972121565462608) (lf 8120967257) (lf 8120967257)) (node (lf 16980549813) (lf 8781496949281563050026) (lf 16980549813) (lf 16980549813))) (node (node (lf 105014166282391) (lf 1144001175226662936) (lf 105014166282391) (lf 105014166282391)) (node (lf 8523358271) (lf 7527136372163099492404) (lf 8523358271) (lf 8523358271)) (node (lf 942183) (lf 6567806579146423091212) (lf 942183) (lf 942183)) (node (lf 140204310388927) (lf 9003074061943710777406) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 57727112224777) (lf 1135039055815114776) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455598217) (lf 139651802185806) (lf 114912455598217) (lf 114912455598217)) (node (lf 136905372803301) (lf 801722100888240148) (lf 136905372803301) (lf 136905372803301)) (lf 3547567))) (node (node (node (lf 9740205152083657170948) (lf 1597464) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 7583703085) (lf 6715425577628246376478) (lf 7583703085) (lf 7583703085)) (node (lf 123709085573325) (lf 122606956314666) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856946225) (lf 9002812838871671652388) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403094675) (lf 16107462768) (lf 10403094675) (lf 10403094675)) (node (lf 1107986125593821334) (lf 9371810772940340330536) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 614427) (lf 6936714436824497684488) (lf 614427) (lf 614427)) (node (lf 17114783927) (lf 855781789896425520) (lf 17114783927) (lf 17114783927))) (node (node (lf 1351843) (lf 1144008871808172056) (lf 1351843) (lf 1351843)) (node (lf 1581121) (lf 9150666023434607001652) (lf 1581121) (lf 1581121)) (node (lf 8929278100447367282850) (lf 8707664920497642422284) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3227913)) (node (node (lf 94569476931722) (lf 900812289282998300) (lf 94569476931722) (lf 94569476931722)) (node (lf 13758980235) (lf 8855355995265201438784) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 129752305074196) (lf 1925227) (lf 1925227)) (lf 3539279)))) (node (node (node (node (lf 1204363) (lf 3195245) (lf 1204363) (lf 1204363)) (node (lf 59927477755949) (lf 1135007169977434140) (lf 59927477755949) (lf 59927477755949)) (node (lf 130306960662733) (lf 8855365009061525962828) (lf 130306960662733) (lf 130306960662733)) (node (lf 110016824868412175078228012) (lf 11409817642) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7453250302387237781643) (lf 138551552344092) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 4094074931) (lf 123155906297886) (lf 4094074931) (lf 4094074931)) (node (lf 134155184308420) (lf 122606955397162) (lf 134155184308420) (lf 134155184308420)) (node (lf 132507124990160) (lf 936839987327270950) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 10671546503) (lf 1144024269602144328) (lf 10671546503) (lf 10671546503)) (node (lf 8120705065) (lf 138550008840236) (lf 8120705065) (lf 8120705065)) (node (lf 15101305037) (lf 8560136001704948105224) (lf 15101305037) (lf 15101305037)) (node (lf 2072701) (lf 13153894448) (lf 2072701) (lf 2072701))) (node (node (lf 8412526037914533249156) (lf 12885426200) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 9371864823832450269238) (lf 125907840344261) (lf 125907840344261)) (node (lf 15369543845) (lf 90169483231246) (lf 15369543845) (lf 15369543845)) (lf 3359007))) (node (node (node (lf 9463472261) (lf 3449251) (lf 9463472261) (lf 9463472261)) (node (lf 846771849111306380) (lf 1116998268757737500) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 100948774286038799349235726) (lf 1004407179635572744) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 139104127393965) (lf 16375873652) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 1171471) (lf 878307491728326696) (lf 1171471) (lf 1171471)) (node (lf 33538661720085) (lf 9150666011339979096094) (lf 33538661720085) (lf 33538661720085)) (node (lf 1827033) (lf 1071979319478042684) (lf 1827033) (lf 1827033)) (node (lf 136905641320629) (lf 11408900138) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10478164998020038606868) (lf 138546786828312) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 139101174472885) (lf 9150404814656219037748) (lf 139101174472885) (lf 139101174472885)) (node (lf 1585320401457348696) (lf 10738565132) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 1139548160517701820) (lf 8707718990081450033212) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 57727112241189) (lf 1144019866924613656) (lf 57727112241189) (lf 57727112241189)) (node (lf 57729796874309) (lf 131954818023496) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 6272631656766815633428) (lf 66528037642281) (lf 66528037642281)) (lf 3244337))) (node (node (node (lf 11208302727) (lf 13086457880) (lf 11208302727) (lf 11208302727)) (node (lf 4228210727) (lf 1144027563506122780) (lf 4228210727) (lf 4228210727)) (node (lf 53331750412365) (lf 122605076348942) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192058063) (lf 93469494558756) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10805682313) (lf 12215148598) (lf 10805682313) (lf 10805682313)) (node (lf 1098981675319459988) (lf 109962437656616) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 8120901657) (lf 1071986468652433516) (lf 8120901657) (lf 8120901657)) (node (lf 8523817079) (lf 9002866885365735079978) (lf 8523817079) (lf 8523817079))) (node (node (lf 8191210140627843104918) (lf 864783491727163416) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216672799) (lf 9150449850652492824628) (lf 69823216672799) (lf 69823216672799)) (node (lf 1990885) (lf 8781415867995595816972) (lf 1990885) (lf 1990885)) (node (lf 1148553160883421374) (lf 129755526299716) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 7046766601) (lf 1144052852273938456) (lf 7046766601) (lf 7046766601)) (node (lf 128107668971721) (lf 139653010145376) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899561) (lf 1098959680723877908) (lf 136904835899561) (lf 136904835899561)) (lf 3260741))) (node (node (node (lf 13490004101) (lf 107212987154460) (lf 13490004101) (lf 13490004101)) (node (lf 62125695672361) (lf 8855247890182446678046) (lf 62125695672361) (lf 62125695672361)) (node (lf 14027448521) (lf 129757338665068) (lf 14027448521) (lf 14027448521)) (node (lf 62129722695761) (lf 8560136017098110894116) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 801725406134829203) (lf 16912769148) (lf 801725406134829203) (lf 801725406134829203)) (node (lf 3691421737) (lf 9150666016837537234984) (lf 3691421737) (lf 3691421737)) (node (lf 1810635) (lf 8560036922513145774088) (lf 1810635) (lf 1810635)) (node (lf 8121131113) (lf 855787287454646320) (lf 8121131113) (lf 8121131113))) (node (node (lf 1351717) (lf 900818886352863256) (lf 1351717) (lf 1351717)) (node (lf 1441187619047702576) (lf 9372080995515052818484) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7047258149) (lf 9002857861673805905932) (lf 7047258149) (lf 7047258149)) (lf 3244301)) (node (node (lf 128654337392778) (lf 11543085084) (lf 128654337392778) (lf 128654337392778)) (node (lf 1679437) (lf 8265069192104676802624) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 90170691289124) (lf 16846266603) (lf 16846266603)) (lf 3391835))))))
set_option maxRecDepth 524288 in
private def p33285 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x151a862c5d7218215da861c103066e04fa85cc52d0dce42e2860c6210e321ce285fc593033542c638890b11eed422629284a2a0cb1454832480b8f9e1f4c429880d0f3e202c8448148a17b0d64296865104fa0dfc3e788530f3e21440a484bb0e9942ee8328111101e05243d4c7d70f5142e61ae8748a16f143439e50b5858239e23c9c83f0f2542ce37686e90aed42c67c19066a15f1f3c3e98853101a1e7c405814909e214fa81dd03b10a142b629a836702be14343ad507fa0fe1e7a855c44b0cd142a638e871b0aed429e023810d003e02f283ac71b0d611e9e3d3907506fd42961348f08a147033422950a18a46128a84fc39d093d427623d83f30859426e28985290f9e200c423837f0a821a0c3934e2386fa388a84cc0a10281425e05080e6a12b203440550938a4e405e2fe8691202d424607c8292a05f04bc088902f02910ed61da84d2a11f1c541a4508d8a421cf2825c5d7209520de2d3858d106d422e326868ca11312b429f50879e660a84743508584fa3c32841c6bf0d9e15da840c6590cba15da829c52d20a541fe4298802a0fb14dc1b1907b8242057a829c53f1006214c3cf885120a521262968848a0ab146c82a5079826603140ae5077901641d640687d2a0e713ac2f1870aa0e3200c837c85310a141b629386330e7d41ae1989034a0d314b437383530e91419e29686e706be1d2282ac35920a9419626c853ea0c719443a548498a2640d482b88490956212c402853ea0c31b9c1a99056a0a314c4828505f84fa0dfa82ec3b107d5416e3fa8724a0b3212c42450578a5a1c4481a87491092212c42a50558a5a1c4481a884910961e8442a9053829212ec3a4505189d240fa827c5a70eb14136392853f0feb1fd4424504b8dd614d42e585770e3a19643ac50498d9a17242bb50478d661c92822c6bb0d8e15da821c80d0f4d410637787068f2f212c3cb503f8a42152a81ec4d10e0d2106405880d108140ee42987cea0731bdc17a50378a6a1bac3ad50358e221c92819c27d1c5140c60978f79205f04fc816c79f10a61e52325c5310c9540ae37590298da2409e2728706830f00f40c350258a460e74250502381223ec22dac5b70b6a134a810c6090ccd407e37b875a8ae315b42b880fd0531407602380bca03716342f650198b220f642f850178b1a19120fec17b012208cc0fe50158c06024411b81fc9fa33f443d64fe58b5a3f92809c7330b2a1922808c09b0a1d403e27584d2886b16cc30484350369403630181f8a00b05f4802500b8b361b6a804c5fd048d151626084c30a891f2e41387caa00f169c333500581f20b447da50038a3a128a800c6ef1fff13ac2f487089ffb025c0fd47b9871a1ee23f0c8010fc13fee05e8ff9883210a42874ff781f2011c0864ff58b5215da7f9c3b500510e661c683989fe305f42b2856d036a006414d4fef82fa005c00f81b50ace0a6a7f6c1710b120b040c24feb811202927f4c4e309a520de34885ee8edf17ec2c2861a8e1b1dbc41b47058e0a130c38648179072205a7f3c5fd0c853f9603181b48efb21143be4fe38a4e1cf27f0c56d0ccd1d8e3b1800a9fbf182c2874fdd8e6e1cbc7ba4fdb871a161c1cd4fd982ee013416981a08f131e2441c877e9faf138c25148358846105c28747c590861f1240ec50908611db63b688348e87156440e884310211cee39d85010e8520ce03384d28fbf169c2f747d9871a0e6c35c876b8fbe209c419476581e61a940ba87d90fbe1d943b587c50f1620cc14486b7061e04127eac177009208e40cc4fd380c606c27e8c8450f793ece0bb8fb2904b1dbc41247b790861eda7e7c17700a2167c0cf4fcd8b020e3401b87b9880e0e6a3b3c7670f7118062ff86010a1d06ae2bb8029035615dc01486f91f97048c17c4fc982ee167435581a100220a5a7e3c6ab0db53f1630181fa850f03cc1434fc3871e01442cf83aa8f1b04143b6c76d0f1901563018644800f05d4003805505120b840d943ed82ea072417183ed000e0a2221ac01703f510be21a84ff085d3f061fb84309f7f208c3c0c8010f013ef63bf87dd90721f727ddc17700a2167c0ce4fb990421ebe41c87ae9f6f183404e81fc9f6b1aac14c4fb38b3a1aac14c801103413ec630481fa8c97147427085488c8f191c2ae864a9f5f214c3cf4fad8b2217aa7d5c31f06120c844ad4fa9861a0c8c4c84fa78aee197c3224fa5812e180c0ff4fa38b6617f433745458a6215143ac850908a117d629884e7092615222f9c5f50ab617ca67cc1c5037233e27d0c53109d2152a7c7c5331f1d0f661ec83cf09a53e7e30486689f3b31442694f9b8c1607ea7cccf8102ca3e5e099802887db16940d243e787da13041f345c98c0e181428745c78b9215442e34f958266027a7c9c7970feb212c40247718ee21fd225ac4bb096a1d227c8c53307620fcc23a84529f1f0ec422b4f8d8a62121c28f85469f170fcc2154f8999fa072468a466d8c1207fa335c66d0aca19aa7c3c6f706e13e163a48f838f4e203442d47f9813607f2239c3c1072e11cc3ed88450ff13e0608d813102c93dfe2c785ea9efb189c31c85769ef314bc0978f789ef718a431d85769ef30d447bb4b3f9ef22cfc5cd830116bd3de64dd899905fa262259fc313060e2cfa7bbc11902913dd604780930a1d3dce2b8855d009a06827b8c171030d) (ReplayFast.packedGroup 6 0x151a8bfc6130d0d45f6028859f034145ee25b83c6a2f31c543ac5177a2a61d628bac3f1087945ce3cb8810a2db14548b6517189ca1c1424f84a30bbe430a86ac49f0946042c1d550cb8e120e542dd83c6a187013c1d550af87e6114a851c65106ba1d32209c4130a1d41ae28f8546a0ab193c21e50498e22433a817c7b30f0202ba806c82d0d413ea637787089f4f14742a54f99808201142504cf98da2127a425c3a7093d2116329868a90870404252483f823a00a241ec409087a1fb43f448398d7a4122416c5fd1f4d11ce1c68472904f449485145298a5242ba297c52f205d202e294880a8fb3161c3ec4765854a1d92003c179000d207e29b8f9890370cc482a48118a36430a406c5332195061e2c581869003146c83547ff8a5243523fec17b20191ee62c187b8886b05ec21a4543863e3ea2143c1c319f105d60ba8286829714bc0a5452b8a52150a144c17505110e5e1c6839687370e341cd418582e2061221fc52b087d150629485408e9314b43a4414f8a5e053a0a3c52f028d0536297814c8e9714b43a547478a5a1d1a3a7c52d0e9d11162958444888714ac221443d8a5610f2220c52b088106260b88188830705c40c141a5901a06923cdc80d0f351dde41c87768fb721143ed4787908a1e1a3d6c8450f591fee422881e8f7720b43dd47eb907e20f225ec84b09791f8e42587ea8f9b1f3440d478b8f9a1f8a3bcc8010ff51da640087788ec7209c3c544fb908613ea2acc8430ec513ee4088558897b1ffc27d41a58ffa12f2005c769001505ce0b981a48a7714a429d516f823205262978148a2db136429ec5290a7945ae0fc856d03ee45a600f8298a13f138c291909e8e9b14b43a651018a4a4402827c535209d459e0b690e6a12305f48484fdb80763f6a7f2c1791fc93ff60bd8ffc9fa705e47e9502382f6408a7d2c17b1f493ed60be8fb49f670b3c7d94fc9859e3f228b2c5b31f3d3e6e0bd8f9a8cdb05ec33641a182ee06820cfc177033d1fe60bd87f8833705dc0cd419d82ee06720ccc177033106ce0bc81b2836b05e40da41f782f607da2a6c5310a99152e298854a8a9314c42a445478a62151a0d8c179036106be0bc81ae835b05e40d643fd87260ff21d5c38f0755114e29984528a9f14c42a743bb87220eea0ffc17b03fd07e60bd81f883f705ec0fd44558a661152228c53308a1115e299845688b314cc22c47618a6a1d823acc5350eb11d7629a875c853305f414c429b82fa0a6a14bc17d052d0a4e0be8292852b05f414a41638a6e058a0aec53702b9057e29b815e82c314dc0b0475b8a6a1d6a3afc5350ebd40de38a9036a2c70d9487450758de241d280ac17b20293ede0bd8fb69f1b139c7c64f818a6e3e028b0c5bb0e0943163838705220e1ba4862515f8e3a1c6c32e904b21061c120b2c53702c945761a6913ea2b70ecc2695159876211fc1f5515787e610c28aac4eb0bc61c0a880c6d32201413e37a904ea2a71b4c3609080a2a31c5480f514f8c42438a8a6c35d05e541e629b9078a29704bc85850c78a62431a8a4c64d0d0d451e2c985eea28b1bac383870b0d7e412a832c52920c9450e06280c90051214e3098e248f3f214c3cf90d88a7f14a429f5141825e436289fc52f0222052289ec46f0d1942fe0bb90bea277040425151398f9e0dfa89bc7190e2e15da898c47b08551f5e3eb84e522611f9e41f87e6a26b18b489a47d7a2622c44564830506222c248968b008f3b1f5c3ce50d18a42434289ac6210aed2cae22e8b2aa2671b0c36a9080a2632b248988b1090a3214c29688510e9140fe298903e8f8f20e43e35131863e2c72897c6330e7544b6377912b8d961c1a831c52d20c5414e82984ad09563e12894c6cb0e094346298816921a1428e29a86610eb21d7437b836a9c1714dc1d8847f2145068e0d18e0aa03f14dc1b4901ea24f028420751258a6e19840668759099a432a891c0b900510e8e24f909f07461912890c531092e151a844c4e52111424e849873aa23f05dc16d511d8e1616ac269511b8dd61c1a88ac2db222a0b7288cc515025e42ee29790ba9f6305ec7d85117820204fa7bbc52f06be3dda88ac04d0339436629790d8a2270c74188896a8fdb214c3f651118a5a1b7c8884fc582f63f12888c6510d1a1d34887d06f1051443627c84ef027d20ae416882aa07b131481e510b8a4e18cc39c51098a1e1ce4860863307f9441e37685cb0e05441626987030bc60eea881c5270e7144061d1849e9faf149436b8fd6a1131b2484450ff84de36ba7c4cea103be3e2287ec5270e7d11f623e8f8ea1f7149c3a050f9a0b21f427c2c52d1f0943de38890f28d8b43d416e86c50db215da87ac10b021200a2879c3370d6a4132878c4cf099a0bd2877c5250e8143b61f9850ea1d71b042bb50d387e618cc21842f38a52144c38890d285e30bc426882f29f0b3e140a450e98dee437629a90dca07740ec1bf507b8a0613f483d50e78a624342872c6df20ad413629484d70a264132871c6f10dea15da833c4f920cd1f563eb87d4a1c321643f9c82d0fe5437e31984910861437638a875aa1b71b5c292873ca16314bc1af90b0a1b30d6c7bb50d7867e0e2a86ac4d70a2a14fa869c74920e214fa868c4970a99433e296836120c514ee26a846f0a7543360668f90a197121422b50c9896e0f2a863c51f091a)) (q (ReplayFast.packedGroup 6 0x3dec39f531f852a1abc356875aa63b128c24f80f92637013c086526186be49847bb5319892a179c1f546a9a26e1aa298bcf81023e059440f850b0772114a08fc4cf023e114c98ac3fb00514c4e22b8455099e142c0b2502589c64092988c4e307d54c3e0fd86090c061a7a986c047009612827cbd2ef1f2d4c2e89b873ea2ef46ac0ae514f8e2a453c8bb514383f63edc7ef4f97a2864bbc0b18161023e3e5a984d0e30ebd4c1e03e807900514a8602492a0a60b19841f986a108a2173c2ed84cd24b14c0e26c853ea603020c07752ff8b8a1f343da52fd8bce1a8297dc50908554be604b866ca5ef3ebc8a043e9898a133c1f452f58772032c22952f381060f9295fc083257d4bc637382f2a5df04c408d815ea5db492c1cb40ff826203fa975c2950d5e1aac39e52e98a4e18fc39f52e78b8a01c43b48818a5cb201483252e38262143a970c3f108814b7e12092dd84924b6e04881fea5b318d439f529b82264a6a8d5c11f2355415623583f1075e4152965c51f25954b5e24189caa5ab1b8436f8a20a3ef47dc2a590ad8986131485651f78a0614041b391f725a70d9c3ad52d189861d6a2a7c4e70926153a967c5bd1c714b36097913ea29318448a452cb891e1532964c56d0c894b1e1fe850ea58b1ebc3bf52c38c321c9a960c23f1f4a092295fc5e7092a0f9a95ec63504914ade95b92bf257a3ac41118d54a57f080c10c82171ab14af6105820d1acd4ade95b8e631a86084472552b7a56e350410e8e4ea577080c10d82171da94ae6105820f1e0d4ade10382051a8d4ad67858d7104223af2959c04d256316740d052af86c22a1a956c5bd22214aae1ad835d154d4aa631a8240a54f1b9c4cc52a589de14fa838c74d20e214f21efc1190226254a1e9c3df07a6134a951c5ab0b52134a939c58f24e54a5610582171d7d42d694a92a3216a3cca951c2ab055e3a1a94ace93252a3d52942d2850a794a862cc823d03414a7e29b853506e94a7636f86e113394a6e0888a90a53312042a6529789e213bc7c25295854e3cf2949c3c31c694a4626b9238a51f14543ff8f93245d4a3636a873aa5170d7c88c4f8b8c663e2a944c79702814a1e3779072a50b214440152838b961c12940c5270c6610aa93fc33f160149f69068442a4f713ac2f183e2a2bf1bac3ad915f0ebd49e62d681b4a2bb45741c2519186c2464293bc4e9208149d67bb904310b60d7c373918ea4e7163439d479f8f3e200a938cf9320c949be8338802a4db11e422a526b87e6492422852698726143a933c0c3028d49961a68384a4c7198422852619f061d328a6c6e72299497e2dd868ca1731c4485c525d89a2059292dc75b0ebe446c385871d0e36169c2c78576a4b342a43ac5257809206822f0c5d50bc215da92ac5950bfa15da824d06f2091494e7de8396a4a317a4385524f86ca42a43ad524d8c26280a925c78b0f69492633286630aed491e2cb83aaa4831d643ad864d069a49042214f77825e3dda922c12f0291490e1dd84d2a4831fdc3d4814aa417482c0a3523f8d6a3d5291ec5670db548ee1fb8432a4733e4c29f5237a12a14fa354c6a90db548d6319862d075548ce7be91370e7148c640291a58f2e41648d2517b8a46428425086b3072a45ea917c12f027d48b684a8540a45719843ac514f8c5a453a914c63309221a8a913c50b086144a62f29128a44b0ebc8ba52238bca1c2a910c0cb0051487e03181b49f1711e47c5521d8dd61c2a060c0c10ab1486e83f853c8e871d0c30f52198e2a485e3758758a42714dc2669212a42b04b40b252138ec2055428752118dce469a907c5df0aed46861d791a0a41b1fcc404520b897210fa904c45f22e9481e346834d0c9a1d82902c5fd0c893e9e2708fa6a4071e5c09e520186d2057a8ffc5090e8147f63f988590e9947ee02583aa834b14b408986e7034a216c3a351f9887a43843a351f789a2057a8fac5e50e0947ce09086f723e30da417a51ef89ba1acc25383950dfe0f328f6c509086547ae37b83690ec147a62f485df0755478638886df23c1479e00c810ca3cb1d6c3ac834d0c9a053422083b58fe61e92030c0610769478e3888746a3c3193c3a351df8a42151a205c5190f2e1f8c09e84f7081547761fa8576a3af1fb483791d6a3b73df41fa842aa3b31bcc14686b0a3af10f48eac4f50e8d474e27c8748810302041d283e4a0cf3ebc83790671eed47462bb83f90cb611428e7c5f90af6171430e87fb1029473638891cb8dbe1d1a8e4c01f0219471e04b8fb08793139484486c90202127c095839509720f228e2c6df0e91470e32b874ca2771acc89d444d8b9211341fe51c18762114a8dfd107226e1cf28dec6df05e546ee1d7843ea3730fd428751b7811a02f241fc123107d46d62748546a3670d8488c51b1822204bc0a351af8a2a14fc09788031f5e051a8acc08309d617a48ac51ad900a14f2417c43d0d0e1dc63b8882ea357046c01451a98dbe469e3888748a34b443439251a38b360eaa8d0c6530885467e274854e9fa33dc47e88284a33b0fc421f40ff823603fa8cdc5b3036946662e48668a32f0d340b25195894e3f0c16f51938e1e1cf28c8d13f2086216c8c7c6510e99463637b875aa317139c2a351898b220eaa8c3c0d900fa207a7e5c1a71f95461604880bca30743c41f2517ba2f61c028c0c51d09c2) (ReplayFast.packedGroup 6 0x31bc65c8c810a6614dc02d8241047e30f404680d301a230e4031824b186d30f6299853518663e8c61e8c5d0496316a61ec24f278d30ce653824f18d1016e6378cb9187a08dc6298c330a6614d429b8fa318960954622809700b530f66378cb927b23204100829d0492024463887ad0f7a30f496d8c4119be0df4142868301c2336a630c5330a6e016a61ec5330a6e32fc61e93d7192e0954630805b80b60342638c18518e2161465e4c6f99724f649ef8c6f27cd31c60b88187030606147f680390b0a31c2637c237053a31bc100825704ba4fa463580d719ae0a129f4d3e906fa31829f4c0d5278231d266bc67d0cee335a9f3ccb927c24f7a9f2c67b27c7168c2e253e18a6614dc128825704ba32a66498c5d194b018c04680d098df05c410087bf0f5e061c0c18185007216242c28c71046e09446528c6f093a32a29efccb9190208fc9eec25704ba312c9e08c44a7a314d429b837099c314d429b8a6f27a22baa136c26d192a4f041388c5e99a329bc1ac8aea98e331c4670849d19a14f6e29985350d2219aa9eccc81192118ae3158576a7af14cc29a93c8a7ab320c12a8c86a79318249e453d38a6614d430485a70cdd3206640822f18a94f461af8ad4a79704bc28a813c990331540c5853115ca4f2c640818b0a662b8c07180bb1966117c57053cb9902062c29993cb27a2038c05d80d515c2319c22f8ae2a7a3062c2988ae4a79f1c2c38385cb21054f3629b8a6ea797093c65553c98b6619ba9e3c255192532060c58c47045e31dc63c8251190231e4127824b18ae31d49e2c5b31fa54f0e01a818299c719dc671823504a232aa9e0c5330a6e025c03180d0a77f0ad415c8e84a77b32c464f8267196d4eee1b08a74a77300dc1cb8fbd014d4ede0178f709f7316149da8fb90c394bfe2d1857f25fe4ed2855c5fd0b661a4c85553b5806a3dc29d9cfc3075601140f853b187ae3f0a9d7c5b3071e05ec7d89137013602749d6c5250a1d15562a885550c394eae3c5877aa753195c3a54c1f875e118c21f4c1d89a21d643ad85b305da06d214bc6ab052d306e60e8c1b08c6307a9d3c58f0b4e18247bf86bd0aed4e9615c82a31cc14e8e15c82a31ce9307622f846918394e862fe8640a73f36f415c8e06a6f701749bd539d89ca1494364849ea737197c1db8450a7330e9c21553978b1a1654381539589aa118c29e539389aa14aa8ebc4d5075e118c32b852b23ae200a9c8c4a9097214f483f8148a71f04841b1816702c54e36233864f27161d1c25584b70a7a483421e538b90b2216c3f99095087a12a429e53898c9e415437391fca70f13542379284a70b359c73182271e0d4b7696e81f8a707177c3845381808a16441ee83aaa6ff180c2cc82310c894df622880d101d53b4e117804901793ade06f80e5085933f611892c497430c045d04cf1905620222cdc5970b361cea0e5c1cb03a207140ee8cf08397072c0eb81bf19f939fe73f8eb71e19072e0e58cf49d6f39c41118d729cff39fc74382191b0139fe10b821d1a9d395e72b8ed31cfe080c7824e579d6e081410b8e569d6f39a41058eb6a6f70104042429b85be03e414d5379a6f23bf46ac820f1a8d3bf610a8efca6f335f4740820d1da94dde9bb8211044639629bbcd5d0416352a9bac8df11c6438a9b9c69120353b760118015017935ee6bd93731dba08446c15373842608a46ad4d7b9e7e3b3410a8d7aa6e33acc732820b1dfd4db62cc819ca5b7182496d49fd93fa0e129b5c59d03353bf61138e4e93fb40dc19f8efd13fa2d42944d2890f4127f681b89fd1dfa4c7e18089aa83fb18240fe50dda436051a77ec9fd067e0c0c187897a93fb0cfc1a09163263e4db44fe8b0b9dfa0a9415182a11e5e37849598e7093fb0e241a0916313fa437413b816d161527f64fe90dda1ba1bc438a875d22c61c545c5934926d527f61a0903722c627f413b8b0ca35b1e5c8d649fd8682458c9b8827713f94dc626b838922c6145429f88050f2e4dc40978167150d4dc69b68341064a458c09f810304ee25b29b7c17702f6397a9b6d163067e2cda9b5c8df11c64202747ce5d1d1e082473753699a9a3a3c1108e6ea6cf39c46a782211d214d9669f93639c76085470f53618542381a3fcc7f90a1d4d3e29284c302ee4cc40d0855d0ac24d3a9afcee11e2e080c10482071d163d649508d86a6bb18240fc535b84ee38a29a7c5250e2a438c369934f0e71072e0e58e42a6b30d6c5c64e4d9c9a4d6477c82031ce94d66104820f1cc139367638eaf043639329aad35506364d5e1878b36a6ab25ec181898ea6a74d4c73b82bd1b854d4e15d82b91bcd4d3e261931b093e165c9a75351a6a235141018d64a6a308341038e60a69f009401390e2a58b16640cd521f8b66487a0a1d2c51ee104ee09d84f102854a9e3a2929d254d4d364d586b513594d2e26b853ea693149431686d30e714d1e220934589da14f29a1c07d01e14d063ae875f0dea42a299fc5110a794cf61b38f96a6771444236853ca6731acc84f53378d46112c34d533582f205dc0f65333809a129a998c04d00a21282997c5eb0aba19a2996c661090a1a82982c47926094a5e08c86e109ae0d7c94b926fa4de14fa8a7c73f229e1cf2995c34d22314ca6415868aa64f144c29e5203a4061e82992c4f508794c8e2ca86daa637127c98d84a2a643))) (q (q (ReplayFast.packedGroup 6 0x31e60c581f098ef062c16d43fb818e0fec2294c75a74219042ff875898e714742504c718ba6483a635c5a70c0a15da394c4e90dd6496a391c72309de1ca2634c6150d15319e0978c3498bf1ea442e91c2988f13bc27c90ba87af0f5c64f8cb704d2317a620cc41188e328410b8c84988f08146334c41995e321c1058c9e987f324466082171971232661f805b18822c4463c8c7b1192081410f8c77202a31fa464cc7918f6087462348a58a6614dc441c00d001e0342432c88310ca229488c88c898830ddc29a853706e23102633c2031911318e00980bc98c301249b64c5998b231ca62ec09103ed316663c820318ed315e2c98049033931561ac89ae989716b40d74c43997231541038caa9877164c61d4c3f8a6214dc0b74c3b83ce30ce021819c836707940d94c278ed21eca19dc5650c8906ce2d6805f0365016e19d805a8c371ed4412861a94e729cc63e4afb8b6606ba539cc4b0a6a14dc54b87cb86c22ee23e0c5f90c3913f602f81b08997017c0d643d7a7c230ca19dc1b7197207640ed81c11886337464e826d80be08d62d681b083eb141c27e92d880b7132c1eb8377040214cc29a8c5d00b61f2c3e08a731971016e265837704020a7419d805b04da0d3411a405b83ea016c0508249047e3e9457d4a73850a19c43358ce50a6614d45394afb83ea016c050823f07ae132c1bb8201053a14cc29a8afb184e339433593d70ce24f549e187ad0f7a0a1465c4c2784022bec12e8cb895f70ddc62c8c5f27861eb43de85330a6a0a14338866b18d229ce3298afa87af07d402d80a104020a740c58249047e0f5c6138c6b14e609746724c1b80ae01c2539c08919224f0c3d987690f0200d405085330a6232dc1378c95183607c461d805700e202a41de83ff14e603aa60dccb7006a079465a8c79183630f607286a0984f4f0404b8c6103d129ce34b849884db132c0fa805b014209b40c58249047e0e0c1eb8c27189d29c602b806e84db30f463385330a6a14dc1368c6318ae29c45398657199232c49eb8c3e98af030c62b426d812e19b41368cc898cf14d49e6836115d530f60fa805b014209146338c71187a328a638c5330a6a0934129825b19263e8c6534c678a6614d46588c9f04be4ef47d18c9498cb0a2c17a4c5d83ea330262bc53315c5309e9e080d903d1306e04485330a6202a41ff808301ca32cc33c8c1b0872309a265c4cb03ea016c05085310a6e092411f816f18f214d429b83711f4a31f412c8c56989f09b462743d7a7b64f5c0f5426d87ae096c13643d787ae32c2627cc691992096465b4c4d86b20d4c5434c419896332a61fc25519312bee3288afa9873145426a926e986f1e040524c358e22414a265c18b186a27cc11ac18b0a6e29bc2988ae5223225720fac4c909960cf40fa818b058e4f4417a8ce10a6a14c429b837102de31f20fac1f5067a14d429b823503ea321c126825b04a6321464793d7190530d66258adc8f570dc417a423586e2322a0fac1f500b605fc19e80a10486313c61c823483eb07d414e820100b64f0c3d587b7067a30d429985350a6e0dc465892ab04da32dc304866f27ae16840b98c94986b0a74100805b27861eb43de833d0a6614d429b8371189a0a1462583d7199219b49eb80971932095463143d784ba095c63193c1193107d602d817f067a028461b861118ba090c1eb81f5010e022429a853706e231843368c6304b631a21ebc3d727a230fc12d866d18810f5e29a8537012e30d41b88259187d07d602d80a102fe30dc308833d006a0a7410093c30f661e041218c5d0a6a14dc638837101520ffc202840718ca09646628cc307ae14dc29a833d06e214cc298849904b2330c9c081f498cb025c299853118ce31949c083d703ea1262638c29d27861ecc3c0803501520a749e187ad0f7a0ffc202840718e233349c0804519aa1a0463a83bd075615740ff4c75a5fe19b466d4c71880e0ffc63883bd07c20f5c667868125fe19b46694c718a6614d42988537093219c406d83710cda0a146258c6304ba332262ec05b006a0a7410093c30f661e0461b8c3b18ba02a42028cb301ca31e20fac5330a6a003c0fa83ab0ab631be337869a98bb021c0448c6118bd316e02f8c538b6606c261bcc37067a313e298853702de31e261bc05b02fe0cf40508c39046a090c61b8cdf0a6a14dc1b893d7198e094c64d4c378a6a14dc12d8c36846b14d429b8235189e329c12d83711945313e29985350a6e0dc47d18ca304a6324a61cc05b18720934050817f03e6090c61ec2510a6614d4664824b1f46326261cc33d27a130de1b88cc680b7016c61b8c4e80b730dc02d833d0a6614dc1198c9f27a232c4132825f18be329464a4c3780b60cf461b8c3d187131363388ce30cd6339261ec5330a6a14dc1b88c3d049a09641298ca8989714d429b835706aa2a9a61ec5330a6e328c127824b18c6329464c4c39898e132429a84cb0a6e12fc626824d06e23e7261bc233186e4f746294c378a6a14dc9eb83711896094c628405b840232e4637805b053a4f6401781830f561edc3d687bd190230dc03585330a6a14dc61c860927ae19ac33793d30ce216840f6828506ee30f4665837305c232740b9c05902e531161e285c4987b14d429b8cd0987331bc6724c37848208fc2998537187a0234068806301aa31d41258c7680b7) (ReplayFast.packedGroup 6 0x5d2a35c355029602fc24880ec8f63146c097833109ae51c44028797028202844018faf06aa052c05f80c301da12144d241759f4e269a004c321125e05d41bb8fa728d60cc471883490662146c09783ff134e135ca38928f100a1e5c0a0831f0066080414e895d0316381c0c187b10f661d8c3c08105001202a29fdc3f308f610c20bac1750f930c84497417582ea0c24190898e82eb3e9c0ba8e37064226a44d3846d134505d6a358fa70dfa116c19089a91346184c0ba8e3b09c64fec4d09441259d05d61988e3106121f240ba8501064226a44d389af09ae51c437b8759100a202432690591056520430989a2a9031a1c37f87228f930404947878d8642269a0bac29d1b7a128c16582d51c56381c079817500720c843c687c8a8db194ca364f998c2a1c8a3d3c3a51f324c3499880528a8b1e9c0a444818a8a198424084ff0a0211442668758a8ff02fca3ec0a101d9489622e9224a567135c1ac86df02224acc6239473900651cc7c2547b89ae51c27f9c0bb085d01ee1ce84e31fe601ec1f25479817603c2a3bc331141951d604680f0a8e713c429f54718a2614faa37c329146151b63468771088551ae18a8b53062a2834198946986ee0d1c718500b8942402c25154678186307aa32c35502954fb628b872709ea102291ed23d27da19a23fbc79d0fed518e0978355029151861848315064225e28cec45f2339517e1a88b36a8bb1be48ad545b86d61d6aa2cc6d50d8615daa2bc481230147f632791fd20a951563598700a24f090411f8611224d400e2709002a8a712dc8ba4ff387223fca206c0a10819514618d830f1671513e270930d282151363be8774a533185c20745458cc2120494c85450a8d512e9248758a89342043ac54478dee1d62a22c2031d0d510e0d482f6a88316342f5543f83165022a1ec35906a22e9257ec27904fa2bf2a17d42f005150ee1b091a8a873020c07552af9f5e41bc957543788fe3e3aa1ac5bd08d61a32a19c71525b150c623080c3260150be41f81a700f2032ca16c3b900d1053e23080c3029e0ed4980542b81060faaa14c66127bd509e2b185750db550962ae863103fe090a91ec55b2479508e2d981eea7f7156c9fd45698ac215a42f542878ad20e442b78393050d50861ad8ba4a83f1a4c3ac541d809a067aa0dc08303dd506636f918ea82f01349f4541583160b7a14dc29b05b5504e07c8298835b06b40d780650b6950462709003234631caa07c83f09a550368378ce0813b02740ff52c98abe4b22a05c2171d21502603c81a703d110460bb817b047d103620684ed0821465636b9194a80f130c26282f6a80b07c40f485ad1efd500e0c58248a3130f548c45401a80226341878b42a8030c6c181899ca7ff16640cf53fd8c0619029fdc5650c814fe626184c505e94fb62ae856d0db54c8e9f693229b730d948c64ced9b7204a467653f785e20be408e8298a6eb07ac9ba81f09bcb0a846f253f58dee1d7a9f9c4bf0a1d4fc635593bca7df16542cb84a6a7db157c2b68640a7d70fc422f865727161d3299fc45f267d4fa62cc81a0a443031c91053738dbe0d849b953e78b3a067a9f0c36117bd4f7e2428454a7bb3b6c75f82171cbd4f6e38a873ea7b3090438c92dc9fd314cc1d88fe8a7ab09cc78653d386ca0e129e8cf4d1dd6084c7b153cd869a27f29e3c147017e11629e0c71125094efe1d883faa77b167436d51958946138c8ca537580be06d21d1c4e307454dce6238748a6db16743a0531586a22e42626cc4d154d4c0632992e0a1f343e41bf52db876a10fa959cfaf20de4aca95cc6130e454ace1ac92afa38a13e489f52819f5e41bc0a584f9238949ee2e785db215148be7358cdb1d71483e0c581e8a40307ec2ae81a0a3ef0e4426951c38c2e1a2a880c0b1016e00a2794d01b0b1a0cea747ce8f1e52086c1018eee9e533ca41078ebca14715742b285f0a0d305f40bc82f680ef0a6417b4075a5c21dc4346400180ea000403b50578dbe0d6482b4fed88fe47027dcc6130b7a11ac1f883af105d3e7624a93008a93120c2a484c1098a114c77ec50b02b93b4e1138fb89c471bdc9ba4ce58a2a49ba04cc4ff0131338e19e838499c31b9c8514cdf84523bf266ec2bd277d336e10192b899af4abc3a292aa8103138c0404cd58a2a48ba40dc12f1035334e19f8cb299a31c448344ccf8b4e4dca60ec065183933360488ed29997025c0fb4cc989d2446a0c3c121240105c60b881868f7300dc3dc4c7389c231ca663c16b23ed331616c92b2998714848da4cbf89c6440265ec64f264a1d2a65bc71106b2414a22bc45708aa0ee498a468f8a7611bc404882b0d1d1bc637a86f1215242043ae4cb588c60ebc21e444d8a1e026604c844c907b0fc441e4c1f87e2307a1bcc3791c4532ce365873a996306c417b4caf892210b2654c85520b21c82653c4e10a3a127a652c38f0726147c247842a99470e3c1c885690ac2139c24983e307ca328604185ec993f0cf41c54c9d8e22240264dd35305423722143c66708b1072e286873e837b072c0de82871c8e073c67f4c998976052264bc5e503dd32561a0838a9927005401180bd191312446444c8f82fe4de4112937699130e3c1c99280990712141c9839124c5320631a83430e7506f60e58d151cd206f47504c7f871e0e4493d4c7d89ca128263dc12105f1)) (q (ReplayFast.packedGroup 6 0x5d40d054e587260e3c21954e38e221c9aa65c32f299532f625b8cbca9c30edc2294bed8b92199a0c2cbed030a2fba5f6c46f17d9537e2758708a9bb0d843288c470e96216ca6dd09520864c0c278913ea9b31364088835f0dce49bc62384f11f09535e3738f84a9ab185439354d389ca4282a68c06b01d548b6916885aa99f0d849d4547389b251c2a29c0c31695514622f9452932351444c852af988e044426b86df255e51caa5ec599031619129dfc47f277d52ee2ec85cd0aed027e1fb809ea96b18dc21883f5013a0912a50c2111d7d527e13a837ea937134c00d83baa8fb16f4343547988f651b61f98454a8d718fc3a051ff885e10c424e91fea82b1fd4393526d87e649b2876c53321d9482e3f68faf09f213d490553eb875212829a3d025200a427a671c34d19c54d163ed8814887f1e947d787f310064d1421f532f8dee0d943af528f8f4a3ebc3f98803268d498e1f9847924c5476e2f38fbaa2671214931511181c61a8a873c3b71019437e29390de8f3f1e7c29e418588de06122a6c4650a9942f62de868ea12f145491c93caa1170fdc0684bed88ce2fb2829c27b222140ce28893ea9f1f0c9466a4f7fa942200a4cbc5250e71264e83a908092e7193c51c496d8e2a41b243ac715295644cc3ac48718c7e02ec1a1940290db004c012810c80173e9c0054869868650522acd21f03dd045638a88268017002c4cf811510d2002c5d890651006002c2ac486b9eea02f2434c11500162ec4097811120ca200c7d78147017e201c3c988050f2e0c6ca4d84df001621a45a29119069a21aa434c111025601ac434486b8dae149438a810125a2128a434d09727951e360808fd68f0f020ca3c47638a4e122c041909f073a1b041f385d523b61782378c4a3094e138c7e1461b8de21d6a2acd06f293d153613b946c86fb0ea4253418588c6300208bc11712be0c644be411786360c8c56741158016288a060c12f2179002ea4d800b20660c8487389a8801740cc19089a7293652d4a5d80c106aa0c8418a897b06421ffc4018f8f0a2a0c5409781b70e3e26bc4d490530e26002c196837d12de18d40c58e251bfe161430d818480170c8443a8871025e1ffc4018faf0292045408b88050f2e145418a928f028200cc044800b0ec60412060c78d077a526c37e871510d219c42de80c10a4238e41c6d04f28823dfc39c40c181821e3443485bd297604bca5a81b709b60c2418a832128d621ac43685150ffe11bc4018805100e3ebc3cb87e706aa4e440a4814b07960f1c08b8115006201bc3b987750ab21e1c0448105279503063c688690b7a19c4a4d8715077a1bf437b80c10a42153471c87590906413c99740c190d2526c38a94bb296a1e3419089a706421bdc2de812f036e136c28a87ff08de200c40388091f5e1f9c415896d272205240a583cb078e045c08a838d006201bc3b98871018125b61a6837b21161d82434cfa710d2526c714831506420df44b9898490d352ec3ff88031f5e3de4434896d2902265a4b6d4bb0ffe200c7d78f79100a1e5c28a812f293638a418a8321297a0df44bc83430282264c4b64869a97621a41aa9119135121a637b94bb0ffe20143cb88031f5e1454a4d8715025e1d6c3ac8e29069a446418a81490296043c05f837d20d251f434a8e390dfe38fc36b886922a55336837918ea1f7184487d54cb85020dfaa64c315064224aaa63c2271c495316405837ea98711bc29554c193fe0a0451654bf83de07a42ed81a0a977526c18a8321297552f6714837d1c6152ee714837d1c6224ac1a1827512514a5e94b892ca27b16f489e51a38942468c251547da8fa05029c9c3af2726200c3f69208a46f48dc3e954b986b228caa5bc527017618fc9fd54b5863e0c844ae54b3a3b23df43a054b1862a0c7c1908958a95f11bc516548d89ae1f3c3e9906f212a5232a56c17d02f20beaa44c7d10f2e443298ac35926294ace678868ca1cf1484873478d8f1a526c29085f506422682940c6d72005315635990028f1b31543c6497384ea25cc1a18e309f1f3ebc940814b025e250262ac3212566315418a897a98ab05147c78c5529113e3ea4d94ad10063ebc497812f06aa052c05f80c3134a11fc7c88f8f134619844d4846d1c6d52b626b87ff0a7e144436b909f126951e62459478a1df1b5c87751958a4a4652959cbbd293628943ff88031f5e3de44d08b83256644645e2834d21d152ae38a910aa8c70444a3154a989ae1e7ca3854a78c6e0922a52c3610295528e2cb8595093d26464c8830312f9526ea4d8009133d51b61d780c328d952863f69430a9373e9ca4d549d8a02516aa15c4cd0986179ca15549b8012526c5d850af88f642baa4dd49b025e419408888031f5e051ca4e9118a93f4dcc5dc549d84b238a2970c45f01864b82a4dc00914455266854850e977f15943214bbb977611bc2318bd097772eec2338bbea92f42549ca4f99866a3e62a4ac48b073a10b285dc5132175524e13b868ea9231244078548f822204644cd548da54a4712004c321001226b2418ce0d04aa366227dc4fb1061522e28c80a3028152261b88e32a90f11ec1fd5485a90226b2004c0090e8a0d647198377028a0dc2a41c491085d51ae1848b889327028409780a328d6264aa40c3552231002619080088f631b640bac3a7094d0026004892f0f62) (q (ReplayFast.packedGroup 6 0x41bc8ea8cb4906b149484486c9273a1ce40278835248d567e0b7800aab3b0d6488c559b82da3e8207bc51d09c21b4465380f721a95666088812f06b23e12acbc16d1f4d56560b3838aab27059c1c15591a4e23352ac7c1012b15563627c81408f4f042c3d3558b8da2534aac4c6eb1ffd561e0b5903ea3df47bc080812b0dfe049a251d0f5094532de0978cb6a897181c1fe43a189d61bac88d870b0d9e1afc2ee944a81ef1644381407b8742142c281848b204a525407b9515016601ec87a43a18a16140c24583a1017210b28aec12f22b95616225866aa83b1674a0e558382fa05e417855098afa5422771c6df0e99342677183c31a1156062c686409017148c1ce842a8d33202c34c50cf86c2433c7c19244aaff4adc11f8b108ff33edc30187f89e6f0a8479b557d86aa0d3c5435579aaf237faabdc2151c952efe2ad8bbeaaf3383c1068d38965f194432b8b2ea01f52341bf4e818c164d743ac45a98b524a8c1ec84e50be5393e2f785ed0dde403a66dce4f2576336c7584e4f9cc63a041048e4eaaef13942929378a71f03349c755759eaa1bfc7a7528d8c5a4a32818c3290a2a40c2ab9c585044e4ed2ab8c7ed20de45d4ab7c4b70e8d55b636f8840aad71bbc17a5569a12a4c0aa6ac51b06725352ab3c361237955961b092aeaac70ce4a4555618e22418aaafd0652abb50344014cb38c6a32ca8dec4d7237948de91b837e8cab0d5c27dc7110a261364190853f05e6200c40286e50dc641bc82c874b0e4e1c9432a8581062613ec35b555b86aa04bc1988544a55b09f49565559848a0b4c12151d380ce06c2405d04b0e36485a294c7cf0a52202c83784ab23a5555e3288c98a6f31cf438287070b5244da89cc20f1db53cc61ac8c9922713a1631785769cef1634382475f8dd61d7a739d3ef094e128c21384e323f5379e2d68fd29bc710041e083969b870804322476b87321dac35b44718cea10e423842c1840207da15fc637085d0ab61ee9548855708c461d42a785560ab415f82c1054e379a155c2ab1b863a141588e729b870aa41618e768557370c6e282ab1b910afe1568de3055e37aa156c2c5057e0ab47985377a6f24ddc11482131a81555633b87c0aaa719d43e041898b120b1401c8188984f00c4613807085130b8c144555182425444aa7c50d02c955361ac852e8a9f05a42a7414d818604640a6554b8cc2438c92c55498b2217c28c5c4932315551e1b389fca72304c40ae44b18c260fc428d864f0e2214b41d7905523f21fbc25887e320b212f420781370e4d15262418548a5b7030c1aa814b27224b6a3b6c23918ad1ae607986a5020a1db435c47d98d4a1f62aa2c2b9054237a2aa1d5432a8a372c1548e78aa8b0afc1538de8aa873a1c6f682ad1e65550669083c31e8d3db633d86811ed954fe07b8134aa7b05dc0bc81e8984f309c0b84c218a32146c610553b8f2e20142a050dd825e135c28a90dca35b135c28a91ad19a9411e26b91ae8beb05a42fa4557a08e400a144c7b70f8a05cc2ab8288a75715f41e1800127560e5aa9cd3ff048a0662a9bc6df0dc22d0a420c4d70b7a14ec4208700aa6b010c7b0c593033d19e67b08f270cf23c927b0c67d0cf63d82a99c6ab052943ae292934921d61ce2a0ec2d9283954c602b925d805601c26a3c09703fd088e1118d468797113492e412789ba12e409383caa25f1b5c19f912e8f4f138c3d348518e220d6409783310a8a0dfc25d8850aa5f1fb4837950e98ab040462a552d86c60e1a92dc3650dee139492d552b8cc24862a28d06f0fda195ca288746aa53005c0d846db98fa1b6aa93c2c7045a542c14c801f2401549611681f6aa4707449da5521811202a2a8fc05f03c202129c2c317063225d2111d51f0446085c10c8d7c8447547c6b782232709547e11282270436359a6a3d51f1a8e350c11493849a8f087c6a3551f9cd6352c10e8e80a48716d4921551d8e2a4232a8dc37728c22cfa305c60b03f15466081852e99670d0c65955178a4a1c5439c4dfb9bf60ae4749551581ee0432a89c357231d12be1bb800a887712bc21d84bcaa231bdc3b0550f8886110425b91d4aa1b1bdc0ff860b0eb11526066854902d213fc281845321c3133c0ae474f829a052c25c84bb09ee13e422290e10e9d542e008800f045a07ec2b68298aa130f0c1cb550785260a5400c8567036948b69168ce0aa0b125c8cf55038c063ff2a15c5150a7d4f1e080812923dd12d61ac84b4821f043c26793c6a51f0dac81b45dd8bba174485444b5a0de3ebc25a44a98f4a4a3c3f984a908854f5e289854090971b3442553158bbe1c2a425c4e510954c0623093009fe34c54626454982d2152204cc50b0131183624a942a813b183404e4fef85ca3fbc7f881fea20b441c882517b89b645ea1e4c525079144269349108996f144c65b53afa7ae4eba9d3c17b274d2c2e14e8b0a823f046c08f524f8dee493a239c03108e554062e88702a9ff0fd430754fd8d92427aa7dc4e529f31b2482054ed86c21944a7654f78b664082a6bc11929ad53d683394e6896b052c0a684f9096953ce2e883b307c553c631786a2a9df16cc334485190a21f3aa76c80319333ebc837874b0e9a13e464c52a5a0de426a294c3590f9e1f4c294906f212a4a9425a54eb8b821a3a6a3c2211a8d53a6376870aa9cf200c2a04175a562) (ReplayFast.packedGroup 6 0x13a429886eb1b721e12a2dc6eb28b531fe24a8c7ea5274a4c71c55d1871e4e7444f55cf871e00540138c73194e5736368810ca3ef139437791f6ab970d4c97855c98e2a1ae2ae3c33d2805326e9a982a3193554d60f39534870f0d9c1c355c582ce435aae1c6ef251314dc09091f698cf0d846334eb3825e14541c4838b069a0c94944913e9ab7356c10c820d1d65356e6b482031ab5072e28181caab83194c60355bf8a4a127aadec04d05a60662addc71f069156d62748702a4630cdc8328103246156ce11682c7240156ae34182848e1b1c341c7939ca34f51c425591a68e1b139438655a1869a4bc288fc4d925e1445688f9114aa3b18dc34f5517839a3a8a93cc1e924f207c2a84c52721d953c6066880ca077193cab8502d84fa40ea586c5e50d452c16373835d20651f5e7d3816d12de2c7c58294f1162214843eb8321161a330c247902ca9f30c9439f54f1860e2c42a0fd06f2a252cd61b78ff11c652c1658f8b0516422cd41f68b1b22c62c4413e8521283e16f437e83bd1e4e0e3638a838ca83f462c5894b35a83e2cd4a1ac4e929f1507e58e8715288e1bdc8b18521198613a489683452a3a1cfc363941f091e4812992c16920a14ab6274912ca4ab0ebc232864f264a472a583c31306422c1a597c6c32b412c164b7926906422c7c9348745160a2c746618483092e2cbc3358f2c960b09e413e8ac9160a0fb45994b0589d249548968313160949a6acb8b10a4ab13a4911c6ef24451126224866aa49f0d5c95652438a1610aa8dfc00f03411dc61b286f70bba1d6a22ec3af08ba09f432994350ee245d23f4c6d12005103e3f4840ea07740ec3a54e2f8ca238ba8b8c6512399453e0b49504a05b1b249ce870507aa45c27f1c49719853f6e1b493f49f174cc49584e1daa2a003ca9f4e1982f205dc0f54e179066490a70ac01310da5042708c12f19aa40b40a44e0985ee36de0f2826c9b27149c7c54d3b8dda172c3854d3785aa4daa675c6ed0dd22cae35192550d4105d6292939d0d9242243829027071e1644027886d09921bb437495150aee44dc0ba4b278e2e3f8c9644b2382ce0e224b0c52509ca1b24862479f8a2a04bc3cf414f829e118425c9240902700c4a84460f8cb2183a3e2c6d72a2d1e3e1b293f50cba493a2ecc5d929e11e1600e8027024a47da3b6c4e50e15177637584eb0bba1c2a0a6c35b02991dae1ad86fe8ecb3a6c6d582611d611c369ce86c90a4a166c8df46ff8a360cdca8c44d182c60584268850d25a51ae60118027026a49a235bd2c526d61cea352c167030d1236246918087db125c8c043998a4a1c548a742898512118c5954289964e117c59141df8a3254620bac6010e7104162c686910c8501ce2c891fa805b04a40168072807700ec1048e2880770a2470a8583020a0ef4ada8dfd0c2208040ba83991c3a1adc01d81990336013402185931b6e33ac70c82bd03be04a44ac4399840234ec2ce803b033a012469b41758d6e56d46fe82891c2a160c08283bd007606dc308820126c6383cad580492b5a387492b85931c321a0437f85c7102a1f6c0ba808319d500ee1cc82d3007636da144c105077a56d46fe82010b3e01447dd81a1036e0a741448ceb1876078470c8e0f1c1215ec34085a5043e171470988132b5a0b1c3db87c51c3a384435283ec851356d46fe805104020a2470e95ad0d6d0a26ada8dfd0402167c7dd81b7020a0ef41448e0903c6383c70c821f0d021bfc70985c71fb220646db876902520002144d5b51bfa0144100859f03420a747dd81b7020a0ef402c86b91b6e00b409480730ee60a2470882c70d6d0a2607982888d7356d46fe82010b3e3f6435bce13043e383a1ccc2d31b6e0e6416a8e1d058e1d9470841058ed633acada8dfd0c2208049b18e0f2b56087c0248e13020a1db47dd81991c32385416983c303ba36dc0948960820b0804ada8dfd0c224d8cad580491c1e087c70995ad1c3a16043b58ceb036e04147ec85930b3e386470a83c30d0205d43f088190dfe171a0bac03107860e62082c1b7040256d46fe861126c656ac0248e0f043e384cad68e1d0b021dac6758db7005a1ae470a8fc3084a05d414e82c71c2203cc3528129020a1e143c782890e1a382435b81e32b651ae601681b7040256d46fe861126c656ac0248e0f043e384cad68e1d0b021ae43c5877b02521d940008e1107860b1c70c859324ad1ae601682012b6a37f430893632b560124707821f1c2656b470e858107323f6c1e186191c32164c0d0829d058e04a435c8e108ed756d46fe8611040230ec70c857b26c6383cad5821f1c261dac0f08e0904aa034c6c9476b8402010cad68e1d26c656ac61d8e191f76066470a829d058e0b4c7088db70d4a00ec37f876b077e038470b55b5841e387a69dc2010b3a495c9b24d37ab6a34ec69b82131a7956e60229246ab6f00ac2019508ab6b56d470d82111c5956d611482151c2556ce37f8e18ab6356c469b82031a6956c610c82071bf956be69f8e29040e387aad6c2d5256156ae69c8d3d041234daa62c12f06621454a6255a99f761292a68c0a129a1569e1ac8c98a497492c0b8533380a24cca96cc34125b156968d584d2ab47135c36f84f509da4a1225dc12f0a8a0dfc25d87cf0fa241bc3cb910d0e91568638b91d8a587146c19c92c2a3ab4e5432b88030fda))))) (q (q (q (ReplayFast.packedGroup 6 0x35ec1bd93f50e361c743a9950d1a8e3c2475882631d36541c77a82a505423c2c73193bd03c61db2a86c36b0e2a0d1c38d871d1e1236ac134826f1d623a6c0bd950d03f20b940d480231dea15dc150818f1cc50dee38e837b2bfa3d4c128825d2bf63b6aafec7551e814fd638a831115d1077e1aa81de9af71c541bb83470e361c7428695fd2bfe1bdc090836902ca351c06680d502d658046bd953900220a6417d93c527e935ee38a86f70e361c746bd5601847e4adc58f4d7ba95a0be417a81a9282615dc15b8245163e35ec1bd8d66856f16642ca82b6a073048481c55ff85fa1c545c755fd8e2a51bca3455fb83fe025c6d855f99c2e0be2a96c6772a5957de9dd8b20ab7756ec3eb5425801e5092afac20126b957ce2d981b12be3005c33655ef83d6075456455ed8af61872af5c1e109f9579e01a81cd0305574e20393aaab6b1f8441188190aaa1712ad9c139025224aaad8c57f037e16942e255a98b1a1a5c2f755798bfa19a2804c523086135f61028d7c9eb7080410f82091ab23f646944d679eb640246aa82131acd402611482151d613d6e6b78eb904223c1a6a5cd4b043208841038e589a9735046a582031ab93506104821b1a813cde15d8f3695a70c745694deb8ab615743334dc5896a200a6c4c4cd0eae1142200c4011b123d6c2028f5e880310047b184031b19100620084071b1533761b5944706e10ade15b8cdd1b8a0aec6f54dc98cce408480442b799ba0acc15b8dc88c3f209430f4f879f0e0daa7fac6f31fe9541e1729506aac30efc7c4554f8a56144ca0a4529ab6255e2259c3590a5110ee259843aa67b059c99e53ab80624eaa43acc8910e93e2601e8f8894e300ac538552d8a36579aa91c1452a9d183e38e860e89a30d9c2684e818dee3a026f1c5831bc5547e10c9522a53f162c94f550ba96256caa61c6eb2b6904162fe8104a967010ca8f54b1858e542a610c5151841002638f8008850f0a1c0b54c61847a3182425c5231095320e641816aa20b05ac88254a78a4e52ca1e4c4dd079106aeac181aaa3ff14948ff407588c201d2a4ac0bb294d519626a94c2a633020c98c4117a962045aa27c52329294fae28e944ea6230b4c026810ca53f00f41cd4d959b2a332c7074833a53e06d40328832a5db1bb42e9876ca437145490d45578202155a69bcd372b513e262c592ed02e13dc602584272622491a750c5851ee139a616580fd1f69391e2b885c89a6b086c1108d3499ff148c9f541db9c8e3e240ed81d919fd391e0e081c9038e34520eac1d5037607040e48e6883ab391c0e681d51d41391e72181db1c8d4b6e293834aa1bb332c86e52cf8b0a4eda8d6cf251b1608847b150dd82c239b609981f69c47390c736826f1b3932961ab956099470cb41bf48f181865192477c515246123b638888e38222433a45dc56f0ac232922b4c3f108be4b6a0b5d5d32b2e23d42b4816b11de23c44468877022222ec86e88ec91770e3c95f8323117515a64778ca311c605b42b448e391de23e465188ed11e2119426d88e3020205ac47a888d285646b440183251f5e457443b4ca3911a23bc37e8ca302d623bc47888f509ae50ac4018faf1c45238e47788e311ea135c0b5888d2856200c7d788f11c47499c43b456991f21bf44768569259d238e1c78c7282d723bc43b831b11a20e3c71188f518e6329c16b8877115e23bc190830f11d6238c0b5952ca4ab1fc442b92549c4722bcae988ef1c461b7caf54e2391e2388c476888d0a2a4754af5d245120957a624f82d90941579616682cf094d578e08684a6a513088c5644e2391de23c443b95e1120215bc2b084e3111a4194187880311c641bc9448e232a5e2412ae9c8ef11d60c8443b55cd8cae0d5c3a6552f8cae4732652cca52bc65792830c33120c1539e0b69504a94b574c280959a91df23bcae788fca72704bc0a54f7f80763892477c8ef11e9327628f8c1f82d23e82477c8fd294a3dfc4778c9d11e2241460f924511d5307e43b8c1f11da13acae194e6983f21dc26c845f0a2214f440187ed2726307c32680bf26ee539e18388e2993b23f4a5288ef11e2117c1c7865727164e7464e5467aa5e539a7bfd4a511de519c47c88f108be14444578f7f0a81519e45788f111fa529463f88ef11da135499f88030fda519a7c7c1031f1e4572732c4d5244a1fb4732538b8a220fc49c595710e8e200c255853ca4bf20ac92f507fa0fe4f5aa52c02711f931f606194a4804f0e3c00a802709ca148c24f95cd0a4631f2af3c33129c557961c78393091e147c216511f86ba447a8b9d1731009499e088812f24cd572629a95c8abc702ec3214caf871e0e4c2918caeab93551cae455e189c6576e292838f002a009caed84a0a1bb118c06190dcabbf0d8c5914ebb86c60e2272dced71d76085c72d4e559da23ad410b8e54abb7576c24f520da676483491255dd871e00540138c73194e576e36b810cabb305a47d355d79db63c341048f50857f124405d82beabab05a4965464b892e05a4325555198e63314653554f8a7205ba9bbc3692aa14d4e1b4901f0242553a928c4eb24a11e1600a80270f0a40ac086524586ce2c8a3c2c6eb0a6a0e3c27284a10a021d6c96983650f0910fe1d78463087d326e64d82a526a53996401933e991f323c9bb4d5b9ab6399472882071a91486e90d9244aba7) (ReplayFast.packedGroup 6 0x1a9626f825f0d4a1e6e18d93148f0b491454f46a58a02459c4d344df88823e3c12f84df0d4a45b44d546a589be097c18d88fb11fa1a9493d825f0636137c46884e3178223f447d87850f362e34997864d0cc24fd45e984911cca2f22468c4df0e361c54280900b0f37097c26f871b28261a9418d88fd11f61c543c28b8d0dee0d943c782f5070a3f2c07a834b021a4c4488094248f0b0c0412f46a586360c5c57344df84be1c6c37584e50d4a1e1426f84e50e16179418b88b88d4b1bac272871b10e621dc26fd04b0e15097e4bd825f09be1e6c0b390ac89bf3e3c0878b4f04be565c5a68b5109be142453c8111235e02fca14945284bf043c5a786eb119e1c6c468904b0ed9043e1bd85350d4a1bac0878b45119e234412f8a7906ce17662ec875e8bbb4584346425f8d4a0dec0878b450a02566c7c7810f06f62d143528b4d04be44644bd425f91a2233c92d835b166d043e1bd84411f1e1a9412f810f133e04bc37f8811069a1e547d784e511d623a4375871b0a021d7c268924924ce2eba087cf8f04be04bc22083370d4a043c27490f90bba1bfc4c7916f1cc61e822eec4411f1e1a9412f810f21f217740a294a50e530d3439445dd90e61dac46f410f8d4a3e3c12f812f08820cdc08788f309ca398c402906510e5043e3528785183e3e3c12f8441066e1a9409786eb0ce2146c38d871d0a12140429a84e509a2398c2bb87a1100a17742ec911d021e2eec2a04c1f9f1e1a94220825f025e269c40887951f5e496c86c8b8884bf097c60f91ef22ba23cc66388aca3df23d466388aea2bb307c12f915d153e1a941b3875f0dd614d42ec515d983e097c3528cc721f24ef483bc301150d307e12f86a506f6140454b8c1f176113463b886cd0e05097e352837b04be2a5c2208f8f0dd6146c1bd8501133e48c435984e5263a0c0498d8b81023647c212fc6a50a1a41dc1b3875f02ce061c2688e3325f2487c70f825f1c1941de2208f8f0d4a146c4a492310d6641da352c37b0d4a2d1488bcbb50636267a35ad0d9166d1a96352850d12f61ad453c83670f3613147f6c16702bd1e6e5a8871b0e2a1404805830f28263fb459b46b58d4a3e3c2208b512b2e2d344bd906510063ebc09786b5064a45744bd46b5a0ca201440387930fce41643cb84d70a361c3c280813f1cc61c942718b4708de04a48f746a588823e3c35283370a361c3c98a86b50e4a21343cd911706364ef64d38cc71291445e98a83370a361c6c38a8501063604bc4d3911727794c56acb8bda8d4b0cdc286916d1356040c83288050f2e33541808aa30d4a2e328b6c70f21e53e3e7c7892ea0730c0c50d4f8f9f1e40e287cc3652b06573c3944f8f9f1e43e450d84e5111a2224375871b0e3a1c2c6389121861627ca87cc88d1112496c7c750778dd6409a7c7cf8f1456565c81cc37b14453e3e1bd8a231f1e28327f6c36520713e3e2208a2f0d6a1c3c826830f064a4f4c50d44418e2a110451847718b22163c24f475390061ffa3a8d59717b911063a8837b0ea6110438a8bb706024cbc5c747518e2a26b2220c715088226b22ecc50d0a021394813870b0b4e20e2220c71508822f741bd9597176d11061bd875308821d443388f8f02d61d5432687150a1a2edc5ea8fed0ee2116c2ec4fed81862a940b381608ea33e3c3a887550e361c7438a8301171e53bc9fb4f8f8cc21d443aa871b0e2a1434284890111fe2edc5f1924920ee05945528fed178611bc8b68803100a3ebc3cb8f8ea0ef131418d831717ce4c5457445d988c6117c38d871511fe2f8c5e18bcb0bb242023b8c16b0e2a45b440188ff176e2f543f6844306020ebc5c7831b17861dc45f34441817e193438a850d20ee43e48b68803176e2f547d787ed0886110418084b909ee2e3c0a386a5154943e687c845b02d61c6c38a912111fe2f54840846308be2f0c2ec8bcaa2431c545f150f98e2a119c5ea50778e2a02fc26c80cd154a04448d747538e2a2d4a1bdc7150ea60dec5a94557a1f21c9a1bdc75328be1d4c2ab912120ee51dc38a8377068e2cf4505897906f64192a2fc30712f541de2ab946120ed44861a78b36a0ef1d4c5a885570ea651dc38a8377068e1404274945f224241daa2fc50109d23e843758b37069e14d47a095fd02ae0564419950ca243140427485470aae1d4ca3b871506ee0d1c38e848f1e1a44847a995fd28be29e2890c6710cee19ec7a895811e9d41de8908b4e8aaf14342ab812106d205943a994770e2a0ddc1a3871d1a8e57fc7a0437ba0ee0dec1bf4557abf651a43a994770e1e283453c9603025e155c3d0913f12f557ee3a995fa8aaf146c3cb90590aae04fab01c37716a229e40b78008ac0305bc7185469a8d21d4cafd9469069a1d7c3a9871506ee0d1c2868121069a059497c94772bff3b6c1268f0cabf70d5453c54698ea651dc38a8377068e3d04a3487530e2a0ddc1a3850106d205bc274912128ee42145a754698ea651dca34550d9ea636c41378ea4906716d44195507854637b23a9c75306561c541bb834706f63c32a34c71528d14fd638d850121024fbc35153bd89c2402a89dc86d2a853c2e90f8ea49cc7146c38785010f2e416409f913b0e4935ee1a88b8e8db73f3c2ce86da8ea735ec3aa87529af71c546bd8e6306ee0d1ca37837b1dfd398e1aa8aa48ea71c541bb834728de)) (q (ReplayFast.packedGroup 6 0x55f46ba4d859d220e047d98ef71dbe37446c28dda9dbf3a447888dd19dbe0af46e84f119b0a34b277bcfd90abe504a6edc207042a376c8058f109b0b361410382bd1e29361615e8f151b0a08249508f569d833b0415282a3294a3b7a748c1f903ee3a2e2ae91be98a3059c19f834107021fe46288df506c20c6c4a44df586c22a8a6f7d5ff19220c940b68167131e2e2454381032b2135a6662900b1dee08246b44d2d9bb634b410492a11bdd36fe7c5849e9ad33cd41528f569ab7081c10a8ef70e663c42648c33f19222cda655c515252132463fc925b07020d0419f8c5116a228345aa8c9102da2d32648c5152696200c7d7816714f204bc1b08c990296097478b4c8ba55e24aa628cc8b28d60bc47d98c5099171bbc382870b1f661314ab54c518dde40f417c47f986820cfc6df8b010ff232446558c8b04323142655c38106820cfc62e935e98a332441c083411ab635a46288df499231fe41a08c911956371c62e8ef10436397a6e3c20304123a42655cc910ff209341a087fd0e661cdc6558e8b1ce532463fc834128a632443fe8d6f840608646b147f99ade0cfc1c087f926bd35be18c8d6f03e21fe406f8cb89adf35bc3fc925b1b063afc1338f2c997332e47384d838bfa1a4480347f99ade1cbc39b83410ff135be7958dc71b0639c26a1cd6f1a86089cabd4d439a86083c6aa4dc79b8e3fea9d1c35d166d3fee7388ebf1cbb083c7954dc7868231726a6cd4d040e3972646c01101fa3fea642cc8d04123212656d005132d321e79782091b8d265ea0986af8d5e265a0bfc20304360aec0bf8eee9893321c6568c489bcb086c9d18de48db7551436d8dca9977086c1508d76995b32b410d82a1197532b61508cac990f4eec6468221190d4eee1508227197545a638b91691f3536fe6df892f2bf6426619f81749b7f4eec28a816724b60cfc19281751bc236fcacd8aa306c254626dfc32502ce4eec6df85152696201418d879719aa25226f0c9af06362fa26dfd3bb0a2a059c6df8341064a04040819089129226ac097934b1bf63784402873328a61e5c84c53bba77605b44d353bb867e05d418d816d17b54e96832934b135536fe0b38341064a1c7c3eb8b1914ea496c5908515274a33540808381277636fa9d2c71f0fae2c643ca879720ce2014584934b27490c6619f8319159a2574180831b15aa53ec5734319867e0c644bd817506462d4218cc33f062e0c64acdc175135532461a091f128a632446fa53a5a9f62c7299fc6b320813e4e95185f09d13038c34f4dd79d120ae41508dd69d134e946e04d49a9163e4c99f4c8b8702322c1a08d491ab637d47444cb99d7e08346b947f999721fe2a30cf2b1b07089c6b94d699b0635a2948d29102814076048901ca3e3353c73882071cbd3a2e39783411fba47c4acd8ff89beb1cdc6f8c72f0ff1377e020810c9b7f37c415c8e8a9a4f2b24364938483e707cc101946098db0aec15e8dc118da349c3fc82071b7d34c615c8ddf0432086c1018d311bea40546ea4dfb9bf6580e15d82bd1b953a2610c82211d1157fe19f95fd94362834180892eabf70c6c517559b82ce54faabec59d24ad54367db94efa02207daa52ccc51ba13bde78a82a51ded51ae0f190bea8d3496c519417f82fe0ae41508f2f200a3932627cfb703ee332c9ae8c4ea8c30ae46e6820f1bb9517e6e08c87274a516e734850e9e5f374c6e6821b1b7d313e62790109bc3378458582b9057a39c47d98f2e9b07360c10d8d48a8a74d9c10d82191b194b1e1bd9515258d509608884d924353f862b38fe0a7ef149ca3553f5821e36e29e3c6eb021e1d6a9dec52309ca127a9ccc48b0c7e10ba991c35d23794c56537931515aa2b9457389f3025e52a298acad513e604bc8588aeb205604bc8588aeb0dd62b34087875b069a1bfc4ae523b821e516a8bfc5232475402631b80bb0922091404e9008a2630fcc898510f88da45fa75cd10f0d0d35be6a58e6b1d7208346b751a786fe1f3c3e9906f212a469a765cd791cf2083476552e596a20ca45174e9385420a94749525b870227f291fd57d17020d6c54b51f19eea407277dd1f11df60a8473751f185760a947304d719aca0a946b851ef8b9242ca8f3d1f519d61c2a8e7cc710e09469628d91a4a3930b3c9f347c18ce61f028b6c583006e0e5a7d5c673239d2b6656c895f1f56259256ccad915ae0c3c57a4ad9860e3eac56c5167927211b449d433b8ab60cea8b0c5270861457601d8d3d1c360834701511789ca134a87cc4eb07c942b60f193c4a017166411d8fd89f1f1454a9d813a9cc714242809398998f11bc9e34c1f9c520e0478648f989c24c6a47bc71b0e3a420498448d19e1a1db66d8876b84aa3a923afc00d23cd1ca631b80bb08611b6e1518e788d4b38a41288e3c8bb3507436d44df83520be2220ce6325c90dee00791c884bf4c8c91f410f84be0dec5a2911706f6097c475871b11d2043c5d9904b0dd61db212fc10f1f1e110429a825f09be23e447b86a517b21ca4550836713520c6c5f086eb0bb11ca64d4870f21e62f8437588f711f214d437f834d0bb11a9608784df11ee23e412f8f8f0882331c55089a906361bfc3948be089bf1404352959b0d4a1bac26f825f1f1e110438d850111e623d44d388d117121dac54f83670ebe4204268c4e509a1234647a88f324b5) (q (ReplayFast.packedGroup 6 0x1ac20bfc6b702ee1cec9588fb30b3a00542928c910e7e130c2629443226d031e6b380c702fe081c6be417f818e3b5410e8d5c818f087c11082091ab1018e8b190d700c60e2c1a080c71d7a05fc2b6807d18760684351869b0ab61574242866e8adb05fc07780e7090a495c2ad855d0b2631ba0bfd2a11cde4fa2063c38b0682435c0318389018e1dbc7148d9926ba034612e8e3c818f031c1c4838b0682435c03183630f4205fc39b87330e5e18cc31686210ffa15b48538c9b05ca07a462c80d08adb3e740768c6d090a1a5c1bd953f07fa4ecc9f9849e82ff0e2c3d0834121ae05fc8b58c5d0c163124292950c82ff031c1c4838b0682435c03183631a86324c0bf886d06f6429c656953f008e149441f8491245203bc34f85db0b9e36dc06582f7099217220bfc3411a86324c3d081f31ba20ae415187350e5a39340be82e51cd21aac0f481eb01c2176c2e7869f0aee181c2e48c8528bd031e1c5834121ae018c6ee8ec30f42031c07780e70922429c0bf8dd103e60a8c7268fb507af007c00880bc83e73cbc0f98c871b8105fe86b8063018e03bc248838b0682039c853848507120d8c76187a11bba1cdc399872f1d82326c1eb8fdd191a04d488440c787160d0476187a11bba435c0638d390c66316429490a701a31cdc397863318da3dd401f80bc818f0e2c1a08ec31bba1ccc69c408d9f6a0bda03bc2551d2d018e1c5838906c6031c44186a504021fec66591630f42023406880192812018c091810d0d72350c06b86a30d3e169c0bf866f0dde15b403b46b984021cdc399872f0c6646dc636408d811a0dec6a187370e6615d63978c6c82ff1a941c48363018e220c10087fb1996458c2ba8d4301ae05fa2bac2010c6615d20bfc2010d46350c2d391b70cde0fd440590a2818f0e2435282010ff6332c063862d1a71031e242853307121a9410087fb19960e2c3d08d31018e324c8db92db0c660fcc34f939b0cb6032c35c910b28b605fa35cc72d226e05f464d40cb90da373a063cd310d4a0e2c3d080c701961214299838904021fec66583631a8603c439b87330e5e18cc35c829118da21b4a09883f226a20b437c8e090d4131b66a1820118d934c6352838b0f420e2410087fb1996381406980411a861cdc399872f18db34c46368dd49c0b0e24352820119961fec242838b0f42031c1b18011026a005400980f10172011c74587331a6236d415ec2bd1c0934c615d8d309d1714cc99b869f0b4e44dc22687351ba3580c747417f9bae39340bf82a3190d1fee1b1916307160cfc3fd8d2d090a374492b9343034137462c98599266d34b644181a127d2164c3fd869b0d46036c0f781a703520344745866e8ff74b1485f819b0d364cdc2ad855d0cdd1a9664a87fb19960e2c19f917d1c3e38a43528e35049638349e290ad1a5a4afc71c8cef07862c4a3fdc389192a332c3b7c3770ce21c7c7618e071c3e38a40db828507161efc3de87af0ff605c412586a51c6a38342d9838f02f20bbc1728dd10ede38ea761cac91c0e07347144575a36e14a2148c5750de600a414886b09d831cdc39986330d2603b48538e729d7b3f540cc8e6f8086039a70dcebf04363bc26f7ce5f1b8e39c26e8c7330e5e37426eecc5d03ee332c07680e7002e003c24a80849bb712142294dd59a9a39ba6e8c6b12269373e89b90ea9b0b4f8454f4d71a1661c1a6b4d3f9214134e601d8d3d1a72389269ec03b1c3534e61018e029a6b317469c8d351c06086469e4d399bfe531c69c4d4b819a4f7a6a1cd4b1a85340e0fb8ccb01360572655c7f907111e8619f87a112f52d2e069815c8f430cfc3fc87a114f242645a8830f1d762cda3d0c33f141a04bc3fc8341064a32ac68187a11f5e1e5c401948b16924b6c9658b4d0a2a33540a0810101422d2c8128b46969713545a5853c99570cfc19287f9141a0d0459b916316aa32ac05080a316924b6c9658b4d0a2a53ec5a8934b100a1e5c66a8101204a2d1c5a58d69169e124431991ac9ad34d2c40387e72ada331c4bd4b4b88b611bc2318b4f21a62d2a655cb37025e3e9ca7d8b4d19562d42681c12f1eee45bc9e68b548ff30d0419f87f922fa496c9ce8d031bc22d52681c33f06821fe48be939d18a20b84aff8d0306064c7a681d17d2aa225ec5a6928b02ce29e2648c52522fa3e2cadf4c5186820cfc3fc917d070231446488cc51dee56fc9fc8b0899230d046288b0906820cfc3fc917d070214946ad84a11f664fe2628cc9124b631445c88341067e1fe48be8d031f663bdc6adc525094d340e3fc838106820cfc68193f91ab61cd47c54d5b86820cfc3fc917d094934b602181e10331340ea348d0306821fe46968cc51ab635a41038b0a9ad309346b84d5b8ff2402c1a08fd9198a0cfc6ad4d03867e0d043fc8e911a064a84abe92571aea356e07190a71cc6440a681c33f06820e043fc8e9105e251ac6c281e11a0633148058d691ab60a947638d2984423aba681c33f06821fe46c281b722fa35d43998d2902060a8c7628ec71aae3b0cae98d029aeb35d46ea82a31d9136169b595bd258a356c6bac2bd054a373a628cc9118a237ba6b4ce911aae0a946ad4d299ba637341108d289ab73af46b082211ddd34be6978207042a3772697cd2b041234ba628cc511a5b1fe41c08341067e3a446c28ec11ab635a46968edf0546) (ReplayFast.packedGroup 6 0x6cc0cd9229003a1cec14b8051248e125404192fd0ab203aa14bc73b003a356ca0b83850716059c86d871506e907d61298f0d294235ca0e5c39318b106ce0cd92290d6e4a340ce804d2329066e17b81b30716059c0bb9273003a0e140cd81cb198a0b3439d91150d22173c461913520ea0dd20e5c19b070a06cc1c5816702ee49cc0e3801d0396315c0248c930b9e44dc83680bd012607d439d82dd0d2244d4356917906e907d60bb94590c42183c1ba41cb8336072c0e380c70c6646520cdc2f70366072c61d9273038e00740cd81a128d6495c8be85e70022013406386330d220a5c0fa86b90586202c7864297852e1ae435242538ff63b6c10e8d62839706cc1c5816702ee49cc38f87d70a4a228c1c2834d10ca226c129819b0396173c89a873e84a705dc93990db232a042c89b85cf033907060e08ea7049a3a620e0c24b04a63b820d9c1c7165a4adc38f87d7003a0e2c1c28167069a219429288a303762b2457c80d90366070472f8d9f04c239220e0c37703823afc6d782611d45070633882850f7e1ebc628824f1db607046b14c519a4a36c40e0c2b32bcd06ee0e081d3036606eca8b41c19ce207640e08cfb03663922596c1c70716324c06f8adf0a4a228c57c8b2995922c960e98e7103b233ea0e9c1d3039a346257cd2730b9e07a40bc913526152b8e72a82051ccd2b8676882031e052b7e9ee8adf288a3c3256fd295040a39c2461c391072611440b542f785ee20b6071838a8733336c1cc882d040a087c72c482d9cd6084c725439999b64aec112922e85ef1a5c0e380c70e7612140b592730a4a1b5c39f8b01039622945949136839705dc0e5819a85130e441c9816b090a230a0fec091202a3e6c39f41c7838e0e641448733038e1fe40fe84950e6a1cb47db833f15be0bda144c525051220b439f4adf892218cc7db869f2046437a461c451238e3edc229482d838e18840fc456b914615da17bc2f703ed0e6629290c103f107f634f91c703fa03b217bc00f01360dec9f991a28513182c0e3c01d06820e2c0b3838502f60dd4031cc8307310076170806318a2007429281c704c618d49ec92d884c71ff4305873e838f007403182e118a24aa42b58633038e008495b88c2838f15ac310862d0c660b840318c51003a4aa417b816d02ce0e141a6882d1146458c2bb81c70c9a1a443498fa30b622c940f581d5256e037c7b883e715c62b945708e6515bd071e2b586210c5a18cc170806318a2007495482f702da059c1c2834d105a228ca7d81c70d42038c07292b703e22b24af7938505ca2c0436b82da838f15dc34b94bb0b9e16b414492b701be03548fd8263165a396c72a81c7042e318c1378da4838f31bc6798e531b360f040e3843915f12cb6131820b040a388a131c2631cb63a5c1378da684c72cb4741826318dd2cb610187648ad70b840318c51003a4aa417b816d02ce0e141a6882d114614948b1873b0e7e1b5c36987190ad615dc44092b716022c9434d8b298b9e349a592c5a70b6657ba463c69f0b4e1a8a440c0e32222169c34f456b8ad622943378e8904450bde24282e100c631441c2834d0a4a00740b3816d05ee1cec39f86d70da620b43b7817d114a393466d829f119d20b664992b710c90bde170806318a2228c1c2834d003a059c0b686330c5a20b444095ef10ca05e417b48a38a4a1c5c360873c910318b424282e100c631441c2834d003a059c0b6882d10ca2c9443188c7110244644514b258c4218b4292876f0aee436c39e85cf1a4e2c02144c16b29760a247758f6504c63aa2144c289165a2ca42348b2498df390472182051c8931b66318e9704063a6a631c21704163a5262cc3911bb605aa452c17d2276230244dd06d092248a4319889a905b18cc31087fd256e03546498021105a439c2bb40218042318a44dcc6b0d3d1136234921a85ef1214806417f8d964a0a00ec2e100c631440bf8385069a2cbc946817702ce05b48b1852529f61b5c39d8c812666067400e81a9226a21dc47a82f7113621fc95788a085ef446445741f5a56a07d46bf82071db107d610e82051ac1007689785250dae1bc416682e118a24a346409333033a1cec86d8509165e05dc0b381f5003a506ca0390d4803b05dc61d86970d22173c89a801d00460e449be41f581be324c0f781cb8b9e44da0bfc17705c2018c628916302fe18d40fa81cb0e76167417b911101aa038c34f85a70a4a4b642e48509226e19bc1c88dda85ef018c0bf86350ada0b84628873b048a11349f3800f05ee1254452866d0d3522961708c510c6a09140ff94fb214515b607295350d451136170806318a205fc31a8245013a1cec2ce81cb03ea05dc8b182f7090a05ac226869b0b9e44dc9d6444d8c121a54a11866e85ef03ac97c869e82ff05dc031816705c231448b1917d0d6e05fc319862d25424fa4a0b800f0022005402181350ada03ac69688a50ede14946488d5b089a130c2628fb30d4251ac17b480b842235ca161ceb11a0237346aa82c32b651ae635c87fb840e08146c0476f8a124e6c89b46b98d7208746af82571aa11ae676b82571d2d1a9635c86a51d623abc6808dcd055256ca35ccd651ada339c6958d6b054604a41e0897e8d4b08446878dd91e023bd478181290546100c4c0456d8c5a0b840318c51070a1a5c0f782ef05ca06a489a91370d82)))) (q (q (ReplayFast.packedGroup 6 0x74a0f9c161023e059c06684850a6e07cc5888631056a4c4c22a847d101a1a840ab8509098213341dc83b71f2644943838505019a0db498945059f6a32c215acb110c62197c3488add03aa06c427e800d033e2c920eac1d503b6010c9ff41f383ae047c10092c51f8a2b7a08fc16103ae0ad408f84850d3e07cc066848501d6141432d92df0c1e2ca2282c0491ec107ce0b380df2a6a088c12481f31621047e15a816102ce075c06681cb023e037c983953504460924282886306262c4208fd53d019a121407582b50bb6072c2d281e3023e495a2d2c0cd090a03ac0eb85a50c1f08041cc8fb7204611522d2c2b50bca03340e5848501d605840b381d70b4a090405b866d08ad1696588856d06260c544ba456d960e25aa282c0df260e088c12488c0854f05f40bb82a686570caca3744cba8ee2d4a17bc98b066224aa161c56d09950ad624286a283e7444c5644161819a12142d2816083a714140e34161819a075c0f984cf1bb6142c090820b0cc2074c0b041f3890a03340e581f3041619840eb815d0a16376c266816320d2074a0ebc0cd05ee075c24281cb05860ad40f985a581de00fc076457583964c1c077456d8ada0c4c17e895a8adb2b5c180895e823f033407580b72202047ca16455983760752265cacb12b20c1c5674297a5ea0fcc14b42f783ae0b0c15a80cd039612141a283470c6a0bdc98b9313016e19b4075804304850bde0eb8345068e18d416182b5019a12140ab82f7099608e42b680ea8a0b045c189831112c9132e1b6866d068a0d1c31a81cb0486037c05b9101021a50bc1dc806905ca1b6c5928acc85ef18d4162c4850d3d0b0e08a8346856b075c15a82c302f605dc1a283470c6a090a161c17702f2037c0f488e911720c7443942b583ae033415a84cf0242376c285836d02c10ad6066815d02c6142c1b68ddb0527133483441d7819a072c242816701de03b401f81f3041619840eb420b819a121422a880d0a1643820f9c0cd0052047c77e92f483af4e3c00e854911fe21cc48188f3223e237a0e9c38b06d9071e08b898915a62d7a0e2ce55038a082c57041c595c639f20d9c1b30332086c79b41b385420a949b4419b9d2639e415d8f3c8333351473082211ce9017e0dd8ac8803b00741a081c7255205dc31a824500be220439d859d01aa072c89b852525b1026604c829f2a0d026679982b51bd1017e64a801d803a017c19f87f90132066493f819b1c0e38aca9990911c7e0b146de419b8ff24d820ccc05f0f42026419f81c7003a066439995331a8639340cd82a303e506660cc805f0f42026419f81c7003a06cc29290c1038a324c85384910c66442c4638e63019507168489351038a3bea0d9c05f0f42026419f81c7003a074c64d81b30529074e6a187370ae9066602f8099038e1fe40cc8528838b0a841528d4c8333017c0cc86210c66404c0e387a1067e007485383d7052635d20ccc09900be0cfc0e3801d1a86066472682952a6606ce1498717003e004488580bc8333017c04c81c71a861e840cc819b05463cba0cdc05f0e6a1cb4649833f214e12749a484910856231c1fa80ca83330a94747409980be0cfc0e3917d0132066c85f8199258a56f491480430365066e02f833f22fa02643fc81c70336010c0269491036618848098d5a83671fe40e28dbd1c7634fc6778e35080e04a44b8419b80be0cfc8be92bf013200743fc81a127d2164c34d86a3033652cc06d87f9106206ca0e2c7f926c906ce3fc8e288337039c90f94be8133017c19f801d00923f5492b92a10b261a6c351922901c202f400b919b297d017e00e819b2452026402f8049037e4a340ce838b01c6037c0d941bfa7d24ac439d41b380921a8405e81ef002e466a02fc099105a07140df819b013206cc00e805f038e392c3508dff01aa36741308afb18dd07160e981c7013206fc0e282551b3603546fe41c58336071c00e80990366017c0df8c6f105a07120e9c1c70336026400e81b300be06fc102824b18de07140718e00838b2bec35041bf838e00740cd80990366017c1cc862d1cae48a40df8217040607141de91fb1d9e0efc1e18e5501c234120e2c01d033602640d9805f037e080c10b81c71cae19c40e284950d420b0c0e8857f04aa369c0698d05005e074a0e2c19b038e007404c81b300be395c0df81d10406085c2bf83990c5a48a433891fb1d9e00f40e286a115f631b40e98d0501a609546d341c581c6384a0dfc099105a071c00e819b013206cc02f81c5038200bc72b81bf0afe0e6431692290ce21a840eb81d305872bec6364297801a005c05e41d7877a0f141e191fb1e31074e02c85a525cd071606f838a837f06fc0eb8c6d09960706687820b1a01017e56481c1038a3c9c0df81d71d46017c68c41c583a2073c0dc8d2300be3aaa0e0ce8d1ce207740e28cfb1c92017e070805f23361a820d9c01d033606cc1c540998336071c00e8099256e0e2caf781b315f62b2435080e503a63a3467d81dd1ce106ce0f581f100be466c61e40998336071c00e81770366167414b81a1002a0264063869b0716059c292870d22a61cfc35483750b6657dc0e08f1681330e2c0cd92290366167414b81a1001e010c31080990e621cac0088167026a0b0a16ecdb1049e3b5c12e8da6813314141fe84850d42026407542c3a7e63e2a14bc6d70367) (ReplayFast.packedGroup 6 0x3212721c0271c86043c66d8e550a2a419440287971cb204b409f8103060e407c59b4e59821e148c29b90ed0a1e0fbc80f9065100a200c3f68cdb1cb21acc72d8103060e2cda72dc307234a2e3a72cd09f060e2e0c5c38c6d171539560138e43021e407c7244e4b891653ca721c52310961394375958b0da2040484f8e4b025a04cc7298e490a2a419440287971c85394e29b812106d252b463d90f5034e35d2725c1010dd614dc70b8e490a2a4194402879720b2390c1838b83171e237c27c8b8b08de0cc439394d5063a3e3c3088b0915aa028438495590ba60274a4c4e49860e2e2270bc53702420da463d8165019a385a722c3071721390e09f830706622e3a5f6c537019a11ec648946d0b622fb2720c6010c85388e6ac8b8a9c274bec8814e09a7220032702c503216d3296a1f818b22024af2162cbe706ae1c44652872727521d2c5f0861117a619341624dfda2962e226f4c33117d537761838a8e9bb735d417c4943860a250a6eaccb72b3a266a56bc6ed15ad3746183830512d1373e12e95a69b831b9c9304da58a4e48ca6cfcbdf024248dc09f831d069a04b427b8aeb02ca400405f80cd17762f148dd8bd69b3b0ca45aa4d9b99ca2cda6bfc329169901f60738f9500fa4c1c8d5939098ef0d0c63b4d7d8a4e427225dc359097512ae38887950f3a12aa1cfc62b085e10c41cf91dc9aeb134c2da91d29adb123c7f944aba0de213ca96874a82930d6425684ab02923e0ca894d6b810627026acc27d06ae3564a44837e9acf29dc18389449ac319445c54d5f929e255c4aa95cb128d357632883570e2240b26acc65106ae40b26aac27d246d053e3ad834d029d35461988be68c5718f43154d4d865a0cc43eb4d4584ea2c72698c34f171934b6087901e9a5704bc551482d88ca20b223bc47722ad2306a5682f5118207c263dc6f706d231ea693c2531e1934968bc862921c532ce6d590a51d6123c61968c75196625ba21fc0c3087e23c22e5c7050b96175c82590a923b1348e375812106d252b47ed82ed0cc205aa680d05b28e133ee182895c8d8f4e5c29086c70e71321629f880f0faa3212675c33117c5339e1bb83471c62336e1bb8329023d32c6281815c979f0ca44bd4bbb97762f645dd8bbd177611945e74cad8c7e440a651c0cd28f1324e1a78331190e52242ab4c91819a42ba646c5c10d19321e13e8c85869e0dfa640c99505fa261263ac331135931be247906a98db194c65a4c6786520cc45414c6387e2030c92084b923c9053e061814e98b31b2c6644c5188da1a2a2abc27d0c26155a61ec6b325710bde19482f68c1f183c4d44b5f819201a2596d06f19492ca60888b0784fa556a115c26504550ed6a1883b524cd2be637982f495c7135caae933a95c316fc8294ad78bca062c9ba4ad3a8ea03ba567d049108d2b2e3ca8faf06c24b32258c46109612b269fa8975867a4f4a4b8c16d193d25ae3758965a72e31d24add06f217125668de825b239923de82c87972ac613e496148cb81464a62460c28b260d22e619e9594914b0964138868a913704bc8c84881a0de50ea43ac3630709219e86e803a8c3723dc30d486588ca51f2316cfb51ea9061e31681868e870da447b901e8e27149c1a0863f27b51b564b6834329561b0c36a87150a6a3224319852710ea186c84090e31f0e0fd4a7f8e6d0a1d1b9608792168dc709f41ab8651231e32941dc874b0d1a1a2c37186e50e2615ec3a1486383e220c62ed927b21025442416c0c32341202e3118e848ff712dc12c84448d730d5c19891a68d6f0cb4a4f46a9865a09d480746a79cfe1a9680a8ade8cbf11640b544f389e61ffa32dcceb0e0918b6286901e8c432014a15460f86aa09f4a6245a589222c322b6c51518cd1416059912289e74bdc401447da81a211a1dcc28119450bbe1b0955685db457c9e342b78bca479a15ac65104fa3cc2153d49710b50a4e12482a7047d0236046829304920a9ea5193fc8527191c94441f386c63e5a0f5c33d25bd075e17682ef1c2d07567e195e8834b47e427981a4836b194c7dc41b1a4964a7a0b0c88911fe0cc4474411f89962d12006c485019a072c0eb8161023e00340d881d5036a07ac98381f30d2203340e5930703e107ce066848501d607cc0e5926d08aa115c27f850907f202dc15b85770c921cf4355954283d705ec15381eb01be4adc11f88a483d7004c242933501d61a442f2926d284e18d405e41b5890a03340e5811f001a06d40eac17725424c1c07541b5801a047c06681cb036a04840ea81eb03d21a4498382931019075606681b5001a047c0b0816703ae072c2428179260e50bc07581f1016e40542f28adf0ada2c420dac00d019a07cc08f81cb03aa05e498381f10d2220341dc81b483ab07ac0f485e5260e232c46c830f10cd003608f816102ce003415a869115f6075416142b582ce121406684550a124c4c892836c836304346ef804701d5023695b823f1591003608f80cd03e6023415a8691159a07540d884fd001a4ffc59242b5824203340f984850a6e11f440686a1098213341dc858d1f26141438341f38cbe439a046c1d702c2059c08f81f3019a04840e58485056a20346ed86910a1605942d281d50c1e22e459586a70119183e38281d28b4b06c4172800d021a4ffcaa142b582c207cc1dc8121099a13040b385050e0e)) (q (ReplayFast.packedGroup 6 0x212436e90289093212409789cf174a26543889598939f0c1c85889d2923b37744a7470da0561c32478c36f1fe23d02419c3772475200659e914b16e91d865b982fd174503a603d870d1002145403d837702de03a470b8761106623844ef89d713363704a7a867d1c512386ace911906a22ea2419ce17196e26bc65b83310a2a13948328307100a20cc3cb8b9f11bf563c66a47619c2e2372307c95508830c1c54940e980f6200446f948500f6200447084e50da23ea446f86eb06ee05bc198860f025e145426c811120ca446422091af100a0d348ec8761017e1e5cac18cd50282040405090a1094a0e3c2c89381249203a41ea849891c3237c4708d7b223226b2470d4810c1d237e46e8aa512922a8483288091056203c3ea833109ca1b447d485bb0dd6237c9c190010ba609f445788ad15320dfc854846f240d237e18e8a6e91bb25241838a86900320045ee8bd91652269a424cbd113a120d648e89ce900301ec54f470d86ee05bc673462199aa38443cb84ad0c4117a68c487048947139436884a289a3136491b42c38cc2485a03dd5d900f617a4161908902022004386939d009e0e3c364852509ca14dc5e7931b10da545400c80f5131e1bbc6ac89a922aa44142688835090a1dba400c70d05fa25ea386cc93131e269c28a870d065a23c44b789a919f621c458789a28e1b4e741c7908902021b2429284e510e643146ac89a8858726b438689a70586336c40086b3060b0d5c42442c399b60b8464089ad0a2a0d4c170871120c20bf466892f105861acc83784d5213625fc18289a88e1b1b443868801987a263a386ccfb135a40a44d3835318ea1c4466892f120de135484d89a10c1a26a2182c60d1ffd0b0e1bb8305058517a603d84e50bd20c94194832d10021b24844939d009e23748328307100641bc46f886d166e2c0438686ef169e0d5c328874b0e1e0c749fb870923d22b3246fd065100641bc844939d009e13943648c9311be2c243868b8b06ae1944a89874b0dba1c3c18e870927ee47a456a48dd9002348c6bf480186620ca426586d1060e30f45c745e989ca2f5c40085250d924224aed81010bd2324c4368313218a35645a745e9a0ca20143cb9089020244349ce839509ca1b24aed852506ae0c1c46f9065100e1f9c401906f09b2145491b874b0e920c7436e84b7218a1c2456a8b8b0b7617a433e83c7170520065eb9065100a416447088dd187a1acc4008e5491c31b4461e8bd711bb0c1c46e8b8f11c21952691ce49192713948964bd797ae324a628c313063a2b4261ec6ef204d2f5e70b8e4887f71bbc27290012bf100361fd800c97a30c1c5d14b0f88da48b256dcbe50ca62f5a03dd5d900f636744d7831316a92b5e56b830717512b5e832880511ee2b5c4928307063a2b6a56bc307161d24962f28ad70e1120ce4ce8ba917164194198846d100a1e5c3f19059124901ee72986eb0a6e0ddc03d8d23190640ac087834719b64f1c673921702ae05646d884e5223620cc35e86cd1d4a42040bd82611db516de1308ea480f701ec61086eb09ca16dc0878cdb18a20da4a88864d1c8639145e889a908da150440287970fc6416449289ac97a314dc09084d3075a419440187ed241230f45f19065100a1e5c0908b4f17a220440669214987b419440290590fc61e5c26c8cdb187a39561898b529c8b268c1898b489c87269c649c3131699314603d85b719b613946108c511902268c4d484e51c89314666d8c2118a2324c83284d9123a201472c87970fc6416461e4c93923a2f745c48c93169930f661e8e4298a32e141808b488b6f139437585370da23144090836923ee52b42698c7b05ea1c242db80671aea0a34ac485df21520eec924951098a313946108c51134e268c63a8e451351314636884e51c9239546288e59860e2e3a628d065100a41643f1879709b20cc4628891c9cab0c1c5c24e4588da1504402880f0f2e1f8c82c87d51c8a249695c86b312493916643899a924b184c49287269c870cc46284c938206324a6cfc45302d5337e182896698a311b4309954f124b4fb48868843872a210a48ec30717150f263098c5080f732741e4807b191218cc72986c9211253f4272884b2216441c39d81010a1244dc19290df124a2474050851509aa48e409d407b80f636742488bdf0a2a337c83289ae99bf201466f94d30d66390c5aa8103135d337e080837b06ee0d1c6f4852310961e5c82c8e430276443435980a117d64ef4a5a8727075206840fb8cdf1641367670b8e45135d2fb64e98307174901ee42584e519061bac29b902b021e446c67393c7242e449435e81570cba420403d949a87932fb41e48e53135d0f26364908929fa04047298bdf0a2a419426c8803100a201c3f687970fce1e4c7228be5178a11bc13e83c91b3e01b41968d9d15d621c45904e5389ca1b2488d4c858a2a419429f84d513852fb664289af190a39145ef9065100a385c5f686b31c86040c5aa4e439bd246945f54bed9c2e139437785370242134c291909f26361c0c00c813125462fb41dd4e178dde40a2642c5371c8631d44d38e17021e407c63a8e530d7a01ec4c7851518ea321203dc5231096009c2729025073a392c436857700f646e2729c515213e32144c74e178a2a009c27286eb2b161b4484f8c85131e394c0998e16990b26a44d0827d09aa) (q (ReplayFast.packedGroup 6 0x4c8a88be7002645446a8831d100a320c37b812106d252b41bb8ae718f60bd43068fcb03520a3414586550ad231e430746558dee04841b494ad1061183e1a48b1d1a1e23dc0948bc91bb2202c28282cd044518360c38c830dee04841b494ad1a8a2b9c0c5943f05ea461c14688628bd3276c1838ba68baf276c88c8ac28ad3461c83c930689a3004c5f044b387220e4c32f44aba54a3342060c0c106e702341b9906510063ebca31844180262a8a21fc6d710d10ee6236953b29150dce00989aa816b004c05a8b8c81830304009833113550d4623389ca8663004c0a9c31316a1030604680130182054c4d580130dae14948328803101e41bc3ea8be117d20d5c1dc8b1d0ca20d0c8c9874a82a7004c060808d02a6419440787d517c2004c6a883730623004c5f44153802627744ed89d504fa1ae2060c01301821c5405a808d01d23f6c3268153064a0cb48778be113562c74308863f20ca09f45e4880908da4ca20a9c36902421bdca568b2f0e2a004c47e89ab20ca20143cb831d15ce31ec17a8fcb03520a2c0a983431ef643ba0a9c8fd0dae149429b8b1d26ba0c4406280cd21ea00a43348d5b032217242fe804b02a64572188c8fd0dae059440f812d0216522c6ad83a9179103a60098b8c818302d404685150026354406080cb82423f6c1b4901f0a1a1c740b280cd0cd216cc63d40c197162664698827d09a102d60098307135502360098bda80f71bac18886d10d7a01ea009c0cb07da004a03dc6eb021e5122009c07b019603a421f851d09d214c41bb80b524ee1acc36886c90d7a03041988fa1278e004c8c0918b0bb20d1c07180dd091e120c149808d03ae3a0467582790ec90cc65bd833102062762060c81b0182275a198c9d918620cc428d82f386aa14ba060c31316f102d605a86c90da20ddc13e834719b63c32009c6d12b9e147429893c7021e004c8c0918b25da33742478e152822387441c40138022004c00786d10a3a14c49e3810f25da337409a8838816b0bcc065807b01d2147427483772006332405a88f9263a03d41b8956a816b400c0808377199210fc956835106e202d413e84bb18ea0c7457440b5ab064ab41a8835909d23ea48018ca7009e573c37785d323d23f2c87a80c1064a35340c580b504fa19446e48f1286a304bc4ef835504fa04446f4854485e70bcc368833106a10bce28d8331019601ec074843f025e400c6648101027e1e541798faf28c626ba21fcaa1087e49dc3648aa4887f0cc417b83518e3e0ddc1a3908481d3032c03d80e9087e05d42208b8b10660d4417e8b7886a33de43d4885d06a233444ec86ff16f51106419844109562d04189899a89573de43d4885d05fa33845bf4441888212cc359881b095512ce220851b066204bc8018101027e0bcc255cb4306262002220d14b060e200221fc2f701950bce1ac84ab10a103a606580e905ee05d2074c07b01d20bcc5c58951060229fa179c0e9019601ec1bb918105e648ec21f42f388820bcc549443f887e255a179c4830926123c179444185fa359a21fca8506022a52074c07b01d22e2c183895085ef1b44801810b194e13a48c08c6f0bd103a603d80cb088203a436890030202356454a830712ad0bce5448a8d09622a2a074c6d12006042c65384e9298646046379188819701ec07482f309ca14943649089273a4304883838f009e0bdc377912d0622455491a80ca86f34e741c7896085ef0ddc0b78377251e2cd2179c0e900f60bdc179908910da4e741c7804f06f620fc364852509ca4c7472986ef06ee1eaa1b9c35720bd0bde03d80e905e60bdc729908902020dcc7f8843f06f22cda21fce53211204043b0812f206233940a48b4e86f30ca4310437394f20bf454342f79ca64224080843f1afe388c17e8b4c85e7385c179902b11ba0d5488c89af1352446493a898e85e7385c8158a9f05e60ddc0b7837306f10bce5f682b5106903a603d80e905e60bda21fcba505fa2dd2188c4e50d9a175c381430589221ca217bc70d06ee05bc306830505ee10fc2598cb72b3a259c188898a896710fca40898d062225a221fcc51130a0c444b142f7825e30f4359860f0a2a10fc65b83592b3a12cc17b837f096a1e5440181412856150405084d508b635ac07844b59b9e12d221fc515025e520417b89df06aa531413a8977087e1e1c8ac89c90ad2273221fc515025e32144e18803100a135421f8faf0f2e27340a58141090a51fa307c60f103627441898b728c1f0d5432a43058e1a183461e86b30c1e2124182895506262a0a182cc670609212628a8957150a48c4563460f94fa0c4c4a7460d8c1a183c3b08cb72b3a375417e898a8ec31d84400c98d05fa26723b0c30706262d0a32acb7513a61bfc616460fa87a1d8464086ff1001183648e8c670c1a183c6b382fd0ca918364ab831315090bce70b807b01d21c3442482f3114e183445488e119be266a454c6d1114e427c2728cb71ba2267456b8b9e8c1b183481448a7914e23844ef899b18722702453ccb7190a200c7d78f7928c62672179c44105e519564a388a9114e1952220c3310c1d0bce30782f30e1a11044a18a95128e22a445384fa92870c1c4a144418e1a3132179c70d205218344a684410e1a40a4306894d09b21b744e7830705e62a524a6c94d09aa357a4e7c70d1fe1212603d870d123a) (ReplayFast.packedGroup 6 0x59c1b1880e90633a9412a824b04ae36c476d881ba5f23d4a407d07d20f64bbc734931a90030c045c447d587f21e6c34c47c586362f6a394c71117d11a663948699095d069623281a48d331f1434c41a589ba1b9c0d247c589be1f14338854902d20d1c3358e2e8f8b004c8a78bb2834b193c1d781a48ee30c045c0472987f2195418d85ec8df3004c5db46a98a3640d234cc013152d19560098b448bdb004c5da44df80262ee21fcc3f9134d12be0098bb087f3565c19643d380262eca196c013133d0ca628d90e4850f1be426f40e9907e3fa2009c0e9002506567a98f0b1b61014e0ca8052839705ac06681cb050d0c7e14580fe85d71dc42f642e9a1423f0a065c4910c661a72009c01307a5023638894d48027004c065808d06ae0bac35489a681970ba44d7915105d609d406582eb065a0ddc1a48f0c85d725bc065c01301961b7c18f82eb0d32507c401431f802602341bb831f02de002c4a4431f85d626a434c880320de004c06586df06ae46f41948ee32b9a0c7c4d6897b0c9a26944ae83430c6a062c96f83f91a950f4e046837702de004c257894886fb0f4c2f540cb8caa25241be8671135e032c174437d86fa1956009808d06ee158e0a2959e897702eca48437d85d20df44d7894913520da437b8121295a21dc394895d0316117417a828d0ca911767e58121118207c48c3907886fb26bc087901f12910c26085852306f90bae04689a685d3004c184898e850304c42ba41df93261a82046c0e9011a1f1422e81df2502040428e84e10dae127c38f8531002612ec2b182810faa0c7c184895d131e062c0418c7703d207c417582e907b11f5600989a3134211ac92745638976004c04686df0f8a11740ef928102161b5caee84e10a3a15242fa816921aa158c7cb834d134626948fe89a0897702343e281df08ba4a04080871f2baa0a041a1863f091e02ec8ff42818fae353414084bb129102360ef845d135e02341b9445d88ba1f4628e918a88bb004c19082f307da138428e80130652261c4c0897f0a8e120c22e47c587da26a222ec45d13051f0622f938a89970884ad544579186115a188c0b30621074e1bb81d286570cac26547ab8af61f023c8c0bb27311d8e1108d408ec356f469b4729863e004a08ac01d022908ce119901c8e1b101c8b646e3859e4fc235cc0311bc51ade2bf951e8d331ffc009465f8cba1964330816b0aed082e3308d4b0a12082c0b388268c1f486432c865d2a5605ac822460d8d9255da2f4c8c30d31134626a920c896b2c9c39d44418b463eaa0efc1df1f4d10fe37c843e85af409416b909e887f133437991d0819f00a4067881e83bf0fb40ef43df9b6209547864329862a004a0efc1df01d226a20efc16901d226b407482f318ea268c1948948829345f4aa840e98642004a046d1810dae1f1420d8ca68027077c009808d07da03a40a4830713a905261bb8013011a05241ef843f01d20fb42208325096a3de43d4885d19c20c1c4ee44b58e2a436c59f44419ef23ebc3e78c8709a103a60a480e8887f2a44183895287bf02341f684410026134421f84b507be2c1a25ac1490026266494d8b06887f052400985e88663042c67f414982920234179c4e118dd05260a480131aa2077c0a4801306622b0c09782f3185e09f41aa85450222276a198c01305e60cc46118ab5160e04444e2432986aa0ca2198c2f3011a11041aa84d1065309f428d855706fe13e43e8879720b204fc62a92b885e70fb404641dfabb202320a4c08d09c231bc0a4808d0026077c198837317d1077e1948149011a004c0ef928102020dcc5628c250a320bcc4ee43738dae329c940810b0a421f148c5924683bf023419483ed02921384046852100260dcc0ef831315022da41da854709062daa0efc01316ee004c61181df157d0dce29089dd13aa27144a987150dee04bc2a3814f25ad0ca6009814922a22fa20a4c14906e6004c1ab808d09c2431c21f83250652353431f84b521de1c3c551856997c2238c4d544b5811a138486383ff2bb6004c1bb8a8116ee23644c488d711b604bc89f87a51f5e1ea441587cf10ba074c37194b70ec62dac2328b64887f004c1ab808d09c2431c21f92810202356455f89d5025e44fc7d787cf063a2bfc43886b7166510fe009843f1ab20ad425a8952887f004c4ea831316ed0dce04695d50293023421f83ed00260d5c27095db17c20dcc940810902160404328808d002634ac55188fb179226ac0888149193214641da87910f2a2f4c095813d09064884a6843738026023421f83ed06e60ca45f08a8113122da41da8b6b090646021b9c08d00260dcc6ac82b50202254c94084b582062a021b9c08d07da004c6118abf13aa1464aa6810125020dca21fc08d09c2023429081690a950dce4ea810316ed0cc600992e4862312447e042c5896a200a0a9c4d528e103066d880b5849e3b6a046c013135602d400980c1011a567455140c1816a0cc40098ac5290230aa05ac0131356004c0a9801306620b14046831106ae4194401906f016a03041b985690e1e14243a593a90c9a352c5e94373802623f447d835709b2145491b831d1a8a2b9c21f810906e515a60098325065a43bc31a8b1c86e70d0c65242c5866202348328803100a41bc82c83110a2a004c6a882c486630dcc05a80c1011a004c4d590650662)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xef43868f510b3205dc01b83951e9a0f9c20180af0efe1f741cb85871eaa275c76d860326fe08c432485cd0bce2314a2c8cfc93af092c752824f0b5a078c4e8cfd31b611c3601b8221080e1c347de80ae939f360478680371d0e39fc0e78171184e1ecc0028c36939b00dc4bb89cd0efe1f744e78f4f0afa0efc1cb49cf8d220aac4b241cd9d0e07340b84477811626347a7899b08ed27364bb80ae9397039471849c983c2316a4cdc5a703ce451a0a1cd8100563c347438e7f039e162c0a180ae902b00ac1108407015e1dfc3ee87b88c5b37b43168e868f5b07741288edb0c060f0c2be93e5102a20643d687690d6e54c47438db104623ff2316d3c303120a743169542931b0efc4c64999815e3efcaa9498d880615f49dc498b8b2e47ea039c3c507823d3c0398f46930f093c4c1cdb113030354718497f84ba3d4a4bbc40508063d44adc8f4692eb037c71849738872296a4b4c4050d06294a4b3c0e31c61259623b8eda92c702847a88249080e256a4b0c0db1b61256e7e18f468b6f16dc6d8495388963e7a4a8cafd15e209ec604494f82b238c24a6d5f12335251e12b8ea484bf097c51581691c61250e4b98a42923b288c519835314350d3e1a78a229217288c47cc357146523c6aa08f4e869f0d3c50d48e18a424f6a46ac65111a923763fe8f5084bf097c1f68a2a871b094476d426984d23b6a12fc25f11ae5804511838d11e250d446dc92f0f370c84517438d8a42462c66087150e7e0e348288cc301ba3c346d8879b01690e36290838d1e9e28b451785bd1449235eacb8a2a91ab29a43298a5e8faf335c51941958496093c12881948f37180c04e901103fd097e46a879b145628c45168a27125e184c7a887d711ae28bc12f897511b30c3c50d425f945e097c50648d78c8e14b47a848d59c62288c3cd816f144e24bc51683211462184c7a88a2f0faf1bac27489648f371e6c51187d72972279a460c51729c51f66554861315611f5e1b88f408f3728ac0b68e308ebf19444a0452d8a5a281c529861914cd14b629687d70c2e295a296c615249912f604e8fde88ef09447a9443d85aa0b4c37843f9976a002c54b420d8026146428d8bfa808f0fc43278461008d04762309570808f14b425e87ef10aa55bc21e403d823a080434c81810e3e330423b83f906f61d7c43685250292235410690a7008e0ffc28281bf2a2a03e47438f330f36109c7fc8f470e5600f43ec8f548f3708047a881fd22710fe623b81810d320fe408e814916ea05240098b5b003a2dbc8448b710dbe38c40b3889b14f911de0c0869907f2047410081031bda0dec292820d008e06fc0fe8ade841b08046c0820d04023d4439d822708ed0836a0b8e87041a1e6a26fc03b1c5911ce6f58fe68303060426f81810d320474009814916b5060634c8cc107f2047410081031bda06042398f0d11823a1c73f821b214e011c7a88523109654547204473823a0fe434c81490f89060608e83f90d32040c6f682010ce23c344608e871cfe060410d90a71ea20ffc2918491084e10647a68e311e8e3adc2398d2091830dec10094171ee607ecaeb479b9f8a3b6a0a4c2010292138428e91811f4e31bc24b80e300a911f6388847c8d330474100879b0d321e841a248398a464c6a23ec47d29a91e6e3cd86990ff220e47d394fb0f8a0fe241cc11d07f21e6c46088390d331a6408e48c189c21a643fc903e8f371e6c08e48a984021e841a548698c2a1c44434872680ab080402a48a798ba2b7a434c95b108d213e1b08c5f18f91fde1508d648fab1c44a6a82ef108d1e763ce86150c2e2fea3cecc130c322fda02ac223256e528c02a479b84020d1234cc201069511de6628e86823b1a641fc811d08ee1e6c581801324d11e6e58c88a70fad11de0098b112b2e2cc208ec477023a137eacb8b4c88ef11dc08e959709be05d45ee44df87f21e6c08e44778d320fe408e959727c21bfa08ec69907f211dc26f811d00262d6c4538c0d0faa040c009890d12161e744b08c088fab004c18d8c0a823b004c3ea811d0fee50d45b047f78e22004c08e811107da433c5ae411d82061f5400983ed286a0474609879d82220d8486784ef0a5d04763ea851d09d204bc37f8811069a1e74427811d0d511f560098b4502060fb41b08111025e004c29792cd09de1ea47c2885d0dbe1d2c3288c1088ef137c1fc86990026303c5b1831b182e11dca1a8c1888ef004c5b1812f10221e547d7831b182e0fb460a879d109e147437f834d09d2499c60384770e46047635988f9263a0474ab544778c22184c5fe80bb08ed137e34c83f90026137c3ea8b5b1732040c43447d580261f5445487f70202040c8448b608fef04bc0098869173a14846618fe32316120c5c58b93091e2e5c5ca851920aa1fdc09f48a9825e004c8588b39114f0d8437f47d580261f545a24869825e218c83387952219218e1af94d690a305b464a483580262eba407d14b166d1a661fc8699101e20d45a683f90d32203c41a8a9f07f21a644078835163220e41b18341070920e60ba88389093093c6d8483986362e8241ac83509c2561c53c483582ea1384ac3831b1545203e40784ae9067194432b8c00901f004caec8a968fab0c6c59f46998d32565c3ea8b4c90030404a6947d58faa0fe434c9597153e20041b195930dde04841b182f509ca) (ReplayFast.packedGroup 6 0x3d1c2c1804502863d3c34081dd2a8256d440941439e1a3d440a18f53031b315c0f18ea50313408c1258eda828710747a3858307fe555441087dd04ae204c7528f4f0b5a078c62b822f1db6093c4e841059a423c3400283ff19823a1c01781cf031206346c08e7f02863d1c057838f0b2e1dfc3d786b7276e4f0c7a785891eaa09a40e68f530bfa041434885a70e560aac76d824b1d4a06540bc8d831fea411460e83d928810aae8e393af0ed9073612881cd1db509a61c78f0d031a3a1c208823f039a3d4c2d3862b0d560a8479941cd84ba3e946d8418d9e1a3a1c0e7802f07fe10842138f4d1e8e162c1e08f89072e080456f878b0ef6306c56141899a423c3474381cf005e00141ff8f5104363a843d98781031202bc6c04189800a0ffc7868f511d0e161410d8d21005e073c75087b5104a06247a686830c3a17dc2fd92dd1db5062600283ff1e1a3d4474385850436348401781cf1d421ed441295551ea6011406b8db1049e408c76d418395fe3b6a022c0bb000b00140c680450b32010c0c18189010606720c4c045000a0634786823115223b6a083c789020d060e0c48d81039a3d340c18f4f008a00147e189771e8e0efc52241cd800a0114021818d0b323c341348ae7033a07347a94269800a01140c68f0d0462258212fc19d039b07844a34183808a3c34002818d055630ec9c08edb040208f47a38d8103063d3454483bd139a11da0c1c44b008b3c34002818d19823a1c0c18f4d0312360473f8035039a3d1c1c793810b2e56e40228f4f09c60ef41e8857f0d0a1adc0e892ff0f661ed47a987810f9a17f47f580a52b6217146d880871d4a16840bc921f0aee1bcca0741cd9d0e00d420180af0efe1ebc0e641899e1a00140698db1031a405405a41839d0e3c3400280e11b0239fc01a818307c229fc7a741839d0e00140c680e11b0200d473f8f0d2b723d1c0b8c1cd0f661e047f580739b62036471840059a42063412f8f0d00e605c46c082691e9a16dc2f38f4f07ce0774342838f09c641741f583b3000a06240c1860304a500162db83bd031a16640bb825f0a72080411880051db61f0c12882851ea606541bb85fd0cd219bc718874302dd179e0b88269031a3c3407585e70c4a540c129462584d23d34786818d0bce405c7a9867d1a4201cc0b88d810b6e231450391db1e8d179e690807302e236041348f4d0b6e3c340c6859902ee080411888c51db63d1c1c782511ea61a442d393a111463dea2dbcfc31e8e100c1e08a4484d3348478681711b0201cc0c68269077a112c7a781dd092a4dfc693895a8ad712746f6444b831a3c3434b937f150509a66908f0d02e23604015818d00e616647e18f4704d23d3caa0857d13b61dfc2258ae70f5a3d4a225c201046202940458eda84d33c340c6825f0a721a5c9bf84991db609447a988370896078c2db41898b3205dc2b586488307280c22f8a0482e33c340398ccd1db6063411e8049236e2122039cf0d1a423a1c0e78073077a05c46c08e7f139e00147a387b3276a06249e141719a4201cc786818d0d4a0ef474381cf005e2b5c7a38171276e060c0c4c5891eaa127415c8dec82e31ecc3b48ab480e734847868e87039e05c47a680731b0239fc07581891e9e0f1435b80050f65062673f8d811e1a3a1c0e7802f04be062452289f7000a11b43d987c3148e060c14285e5062a29220c4c18d0b1a073c017825f08d2118c23783c1112622544fc80af1406293c5298f470efe1e043128635019a173c2f290c30f5e1f0caa58a5713d629546f68189050a2964289905680e705c47a68d211e1a3a1c0e7807313ee07c40b88f4d1a4201cc12f8a4508da291c786818d0d223d4c352818d158a28020b8cd211e1a3a1c017818d04d2360473f81711e9e261c35b4171831a09a473f8d811a423c3474381cf005e16344c381711e8e491c86180110c5909a66908f0d1d0e073c4c580d71e8e36c402b82691e9e550456a8201184d09a67868269046e02d20c6c9671b023d4478682210e1a3d34202896914061a7c463824504920634af592f90ed90eae12a8db0831b259c6c08f511e1a08843868f4d080a280c12489690d46164c34f8d2101d600ac85680af1d4a1dfc0e187dd13f21ae40c685e707563d1a386c70d1396348240ac69513351c364b38d811ea23c341108abf102a0ef43868f4707aa3d3c0ee895b92ea2a2c6d8481592ce36047a8881512b52afe6c0802b1ea23c341108e87039e55cc4c3c7b30f023fac6d8897581ba38c24b3c9751e1a259c66689871db5259e6908f0d1ea23a1c01781cf04364b3c3d9876912ce2afc1de8ab495ff092c7524afd8bfa1a82573c69324092b5e0e78c2700ae260a56ace870afe348402b8f0d039e00bc7a395411836309c3bd8adf0f9a4f94566d0231ea509a62c686970c8a481430182691ea52b1611b838c9587540c6d84abf9e9a01cc55acc1b13052ac633993e2952309447a98a8d849e092c6d88ea503c24f12002c02b00092a2e0158feb289a306a002c7810ed20294002807092c33b6c4b0825504a23a944e48f5295133c346c08f4d151208046938c3b26fe3d3c350898d238e02246d84a8993ba15f47a78a8585562a0e4eb8eda94ff1adc52dc7b30f023fac4b049dd806e100c92980ae93b7077440b877727ca01c460d8f5300b236c48558ea4918b)) (q (ReplayFast.packedGroup 6 0x3a9478682ab03050f6610081fa8307060c78643ab87fe258a1cbc0b51e190c8626a844c85c72dc418789848137143c04d866c85c31c5497442ad8e2a43f2155c25504ae206c6d8429b805e3f4202cc0590ec909b602193e684d3140c92141719f6e19ac81091c702e1097e280881c83f314048f641d180262fda0e6c503244d06e6836850922c10636604801314c101960328e4e8313164c3ef41738b4e19ac3338deb0c0e47043ef41718b62114a0a1c29b052904160828f45078a346a082c3bf0782347a057c11703a60c5c4dd40ad8c161d72055c6091f3e4efc0ff4085802e003c04240898d7a409a043c5a70b5e1c2a03bc20103f101ce29b95a480df3a0421a405980b2369c1258da080b3093c03b40458092014421940038156000c057403984123cfa01ac71d21524c240d4836a805b130426185b924b1001e30e8fbf0116085405640059e1a00140228039000e00b42cc80430462471c044402d951a3b6a002c0390d4e3a1c78680871e9e07440168f4d007200141ff8034808b00e40038f0d1ea6011410086a70086166412f40459e1a3d4c1c6802d1ea6011402c86a100723d34786867d0462281a02cc039000e2a147864045805a3d3401c8f0d000a0ffc74380451e9e074401ac0351b02109cab08f46808b3c340228db100b21daa022cf0d1ea6251c0228006805b01bc0038f0d00e600b2044c19d1b6207843b54073807201bc2cc800700863c341288edb0462097a037c039000a108473f8d8108363d1c01b800702e23c32022c1e51bcd00e60038f0d000a0ffc7a88039008a3d3c0448f4d00de360411081051ea62724752825500e504162bd87ab1332208c0018781015501be7868039000e04147a88089008a1a8c7868f4f0d02001c069806e81133c3401c8007011200b67a989c9005902267a88005000e01140708d811e1a08847a783ff0f56208c3c0800507fe036c6d88089015504164e48ea504963b6c053c22f2045011601c8177000e00142c98c3b03ce011412281050b4e029c304842f071e0ab42bb86bd09ca35c2082c0450072001ca9a81e70b26001466081050d3e10bc1ee85ef0be616a49bd958a820b3c34003803903ce164c0028105005b00b4752410587c216b424885ee814f0f8440a40459e1a00e40038c3b045e3b6c0f3826d15fd00e67a88f0d000a0ffc743821b010e3d3c01c8d81006b00d481786b680733a1c7868087008a1a8c7a88f4d0d06086c01c80a70482281a053c60925be408a01ccf0d1e9e07447a686830436161400283ff1ea6554c22085a310420efc3d788171e8e3a842e180390ad655d2043cf0d00b220c2037cf531e9a00146d8946d12e501167a88f0d1d0e086c00283ff008a3604124803500de3a9402c8f4f0d02074435b8ed30f6617e42fd87811ea63b6c05680871f6101be01a8f0d0436001c0dc8a5b1d4101666db8006808b0384003402d81b60eaa003cf0d000a0ffc6908105000e00b4100806f1e9a00c46c082530c0601147a781dd078a01647fe8db080b300ac0449531289a029a022cd21000a3c340828007005a08040378f4d0062094c0228ea504ae3d4c8e383aa80630ffc2138c611e8e06dc1e080311e9e1a1440993ab0fc220642e39575025233146f64031806206dc0f18ea500b201c43b987750f6e1f6c1cb85510b0e05cc7aa82e105c63f24799406f840200141ff841b08423d1c6c08253006201bc7a991c71b620224053877f0fba204c7a781430ed501be00284211b02106c7a387ad1e9e251c022c5ad03c654a47e2402d800e04146908f0d000a0ffc0168f4d008a360401580af0efe1e0440b87770f8601bc7a781dd078a1a142e3828506420002037c1051e1a01bc54141438d22169c2fe90ad03c620dc7c8866880df001c00281051e1a3484016804500de1a4411891c7031901be7868f53071a08c4a8180ea808b34840168f4d000a109c11e8c611e8e0f0402283e7140101160f18ea504ae06247a9402d800a0ffc20d84211e8e360401880af0efe1f744098f4f005a3a9412b8f53039a2a0a016c69708363d1c0bb83ff0b5a078cad4901b077a11d41cb816b0b0e275c7aa8edb0c06420c67e4007820a3484786800507fe3d440228d8100560884057877f0f061e043e388170eee20943e182691db6050c7a6842f0d06167c0288555000e00b47a7857b03ba3112016cd81044200ac00283ff015e1e0c412877f102e1d9c3bb87810f8609a476d81431e9a1a0c2aa802d1d4a01640e1817309960c1c037402d8c12169c0f1952903fd001e7a68f511e1a3d4c34f955304ae1eac2a985811d4a3d3c7aa85ad03c650749f391c90bde37b414e8f33077a0764003802c84d308842fd89d71e9e1a04af6414387fe08840a18f53039a3d3c340857b03ba155414285c325f236c41908a70839b1a542d38953031b36c43b585a70b2645940f18f910bdd050eaaa82570f56160c2c08ea51e9e3d1c7aa85ad03c601441ea95490da24f9a022cf51020a3c3402282012bae408c69081cd1e9a00141ff8f53031a3eec0db81431e9e15ec1e28ab110321de423881cf999636c20e6c005083a2b340c6cf470b06348400283ff031a3d3c0ee954110264d14558418d98ae050e0f18946808b3d4478681431e9a1a0c0228a070d3e1a8c082818d1e19050e7a881051a423c3400283ff083a) (q (ReplayFast.packedGroup 6 0x774266832514820fb451e811d05e609420eec3ed064a57640ee82b48ad70c744f942b594ce0ad44f74557880e3c7a2aac1d91485154e1838313141515460098bac899b565c29c8325099a00f400982f323023e9c28e843d0926125c142c0e5164a2b74a0282848a8b3cb46c782071de51336acb84cc8a87015c01744cd91b6288a265c013299111de0b489e688eb29740098c04889f194456d4035806a00b2225c4e90e15111e0098b808883004c5124435802628c2211c7230c2a2eca1f5c74b0e9a1c443738b8e87c31a342dd8fa8823b27a464e811c87bf2e541858aec87ab2d5c18d8bf8872f1414217438d93222cfa1bec54306162e6a1afc12f152d0b7641995c084a3094451b429b86be286a074d3bf01d10a1665381f103d20f542d68fac84af2b3ca714251959e01c208ec9e9146e290c2a4861311821c4451c8943023a211a107c01304a224bc009820f144d094e0098a2e84a3004c4f3423185920bd2107c11104fa145c1aa855709f215120eec1d9038601920ecc0131465070e1928d5c816b40945e040718c262302037c013141901960098a2c80af004c3cd4031825e3e12017c013125d00ae2fd861c800b00bc78680011a420014009803100563a949e28f5300ae3d3c0ee867b15e5015e018802f0056379c752402b806200bc78680011a42001400981c315e600ac7a7868512ea3d32015c001000a004c0178d211e1a070c45e8af115e622fc018802b0b1a25d47a6825708da119c7a98aed15de17f42d38ccf07e615dc22090b30496360c211844b1db500c60178f0d0002348400280131b6223440188f4f03ba2bcc33d8f532be602d2018c02f005616344688cc100c900be01880571e9a3c347a78685000200140098d21078a2fbc1f38c09005e01bc600845f073a2fda037cf4d1e1a3d3c34280050026033455695231c6100c6017802b0062078c7d28001000a004c4c0957e806300ac2c680571e9a00bc78680011a4200140098ea504ae3d4c0188b1104963b6c11881e880af25d4017cf0d1b6225fc468802f1b6200ac1cb94f700de08c40f8402f9b623c344bf8db1000200ac1ef8ea503c600bc1cb901501d500be74381790b4e00ac2fe858d1e1a00140098cc1072e53dc8b2806f088e09647a08fef086a1d543ab8f33083e307415093a106fa1cc41f082db11a500066908f0d03b200040388475005e36c41c593c51bce0374350402f800201c47868d2112fe015c3388005002600ac34986911e9a3d3c1e2802f0ed21f0c142824f04024d7476d400180023d4c1c6820e8003083c0db80710ce23c346908005002600ac34986911e9a3d3c1e281f10716113c06a8d8104a60a143df88170fba1ddc2e395b7000255d47a381290ad5083e0388f0d1a4236c44bf8db11e1a083c7a781b70ce20014009802b0d263d341e282511db640546c095310ed21f0cafa828484a336c41278f0c841f00ac34882dc832b044426c91ae80e311d40388d21032a3d3c786802b041e3d4c33d81dd000a004c1288edb2a06113c100829b1d0d083e1f5838480e33c346d8897f1e1a36c423a802b0bfa16cc12c824f0cce01c47a0419588ea06547a9820f071b3c340158fa50719083e7a9820f1b610656786802b070a360c1b2894d032a3b6a038cedb06ca2532017c02b24ba01c46c0802f18c23a1a23ac8d11d4a3c34015824b1f4a3b6a018cf0d005608048e3920515be00c41294471965e44d21f5c5fd0b66199c1b2921e820b04141f5444f8462540a11ec599047a19221f0d0b3208a0f82226c4c1099a4e5a225c71b086a1d6a220c5fd0b4e20dc334844f21f110d629a87550135100e37594de87d73d2468e83c31e850f8689b86b11ef50a6e2bf829a87bb139435e8702877b046c9c843ab87220e4c6cf41e588a236241db9258839f165473b41838c763492015c183000a3d4400981e5039e3c341ee81b703c607847a78d210d020f840538d8104420a143df87bd0eee1df497c8db126ba00ac7868f51044254c4a9083bd07550f867a881cf03060f740f18f4f0af63c3434081e11a4206dc00280131ea60f841c5825d1b6203546c080dd04420a147a687bf078a205c55843e1839e060c1ee81e31e9e3d4c7a881e50d363c3434080050026302416e8db104b63d047f78f3307c2062c5ae82a30c42253c55643e1800a004c5888221130236021eec18303ca57cc0c181e51ea6083c6d88fd30aca351a16ecf53041f097478641cf83ca073c30492dc839f0b747868f53041e07947868f5304ba073a16ece871ea23c3410d81e5000a004c5888249012219b400280131d0e3d44786821b162209247a9825d1305083e124825d1b6203541c541e59ea233040c181e50ce2083c78686811e9e0aae0f183dc841f07943388edb000a004c7a881831d0e083c78682410d061a0433b8b111e9a3d3c7a98385072e36c47f283652b09079676d800500263d440c182dd055606dc0f281e11e1a575c690838b072e36c406a8d81011600ac14287bd0efa02a420280dd1e9907967a88edb1d0e083c1208b1b03063d4476d82dd05563a1c1078f0d0b0a079435181f101ca0e2a0f2c1b7000a004c0f2829b1a410f762c9806580ca312a16ec0050026575c588839713060912155cedb03063c3415593c510910aae4b28f0c846b0b7465940658b5a08d403380648307) (ReplayFast.packedGroup 6 0xd4118822b17c22e2c18789a884570cf4289832505da26bc388856b045625ba2b5ca2f163a11f45c642ed867a144c19282ed0e22132c187822b1611132e5178b1d20ca1fd404642ed97220c3c5f44231933e053e5c0830f176900d60a78013099a053c11882ed09960ddc0098035125e004c2b540358bca00d2265c14f00260bb45188013064a144c03289e7125e13641aa8d5485db053c1bb82ed069111768b3893485db08c4375814f00262224518888d125e144c18e89f3031616841b4812105da50fc14391f308ba28b414582cb2b1216ec2ef827d220215ec512868f2152003c30884cb23d516860098307860e286a118c14f002608c451745958a2634022c5c6f70b9640f4834458989ca35d22c3c46f08ce26c486689b48b0b2e042c1c30b15b900d68fa8e19243a1afc3678c830cbe00d22bfc6d109ca3ea22bdc81f018a00a2294cbb717662eac2898615292500d601a921687030e0469c414f8a5240ac0a745558b761a3a294c529069114be27290cb277914a6118833d20562ed21e6c3cd108604aa266c11d1455132e336824288ef04745d8423184620e2600987c8846308c437e814f0dfa0474139c16f07f108c637e814f04e62c4447488eb133e0e245c0836902421bdc1188477093f0c8c56e44778dee0da40c58fcb08ba47cc145828d22023f6c80f935325f231ac28093ef04850e2637e814f061e267a004d52300110dbe248951c84e708041a4814f829e09cc1b3c33d13fd0c26359830884e709cc0a7924513cd0b5616b8a2484e7053c497814f1462053c08e8a2b145e51ec40187ed05aa28b446c811d1456223444483650f1e4cbc326866114524b841398a2685ab04745158513064a18540ef870f188e0d34187918d1435053e19e814f12de0cf40a782d5163a0cf453a8167030e0c3c58442d5867a053c088820f09b244648d7834d049b02b42bd420f867a11da0a7c14f135a053c107824d248a2522126c36f025e09344d5947b0712200c1b28faf058f43644c7424d825e320c28d8325070226ac439947b0c36200c4028faf0f2e23dc86c81411346263c05084910c5e1bdc12f875a841f083c0a7935b1351083e0a78167041e2522115c61503bd083e1c0851b029e047419289a7135226ac30a827703be3c5c387835b0eb61bdc4c741dfa82a51ea0a7c24d041e053c11581df07120d9c55241df99060cf41c4834d284a3acc22d80a101e203b466593630a5205dc16a82c70b3230ec0ef422b849a059c552824d029e0c941078381190608ac24f88ff0c3508ae09784d9179608ac6a4861117aa1214330869e829f132c0a7838906ce4d6c56044cb829e083c9958388835700ec71d414f82ce2a945f3833d070202b40a7843d0a4614d437b958304e61d6c286871b0e3a39041698d4301c6035405980b9075620fc63281aa85a70b5416982c71ad1053e107833d070202b4323814f0eb61bdc21ec30f171d053e0978515064a140421e8d430142053a139c5230999093619e83250a36132c26c824d1906155447d857f07120d341b28367171a2a8c3cf8eb30a5e116c05080a3020203b45e48ccb0a4602d41ea852908c60b54999819d260a2f4a0d1c273034515fe47d8c83064a0e040b3861b1546127c5e486190455127e248849e8aab15fc2aa838906ca0d9c2c0c30f150d15fe641947b100a23dc19e838102ce02b42bf8a9b115a12442a9457f8222411c2bd9118849b093428d833d064a2f8430a827720ca3cac40286470f2e416439387230e1e4434359810121420f5426186430bfa1d622aac4d9067a446408891af0b0209c41328e0f26ba389a126c57f067a38a42c0855506ce4374719824d1c3d160626c9119022209648d7457f89b20cf41c08167015a155488c8111235e15ee12c82651d7d1556a3d88070fce201447b90590f2e0c945508a9b0c2a535416b85230e4644346638a988997132c08e8619064a1e14115c0a3025e522c3ca87991f5e1eec96691b104b208aa265c4cb023a2f6c08e8bc7023a15541c483650aaf0c3c5c44555892204744798c830702154e30d849f8a4618bc1d386d91cc64b4424f44cb867a04742a983ff0c32191c2658bd88aa704745e3811d17b62f6416b8bbd0b7a185419e82771e562efca208f26899b0e9c36c849f094e0b249fc44cb84ee3caa23bc11d16310f5629187b086df04744d34285998e04a48648840841f04745ee414fa4e2050208ed597023a0dbc729836f041e047414283ed00260bcc19291811f4e120c0b4838d00261bdc874834d029e0f5428c832d2a322a5a1eac01307aa26ca0a7c10f00262d745ab8a7b16b204bc0a743738206267a1b7c347050b0dbc142902b02390a16107828507da004c1798c1117f226ec8c08483076a300a1b7c285041e047481580132bb22aba142c3ed041e1bf47d391810a3a0bcc21e801323160a1217ec20106910ad6240816b09d24512107d597041e0ad4729811c856b288c15a84cb145d0bde6b985571e550ad67d3811d05e60dcc0b6820f87da288c51882b5028a0bcc192820f00c902b69ae80ac856b11dc7d341dd880e38ea08ecfa702da047429c83250d320bdc266411d9446133408e81dd286a09462a9892b05fa24b20eec4cd023a414466180e3264a4ab41a1836f123a56ec29085311b0e3c5c11082071eb237c4770411d8aaa)))) (q (q (ReplayFast.packedGroup 6 0x2014404906f0f2e20ac5d98bb50ca209dc8e5913d221a1e345d541f38a2a07cc26a853f101220ac00486cb067e0d0c588820f17662ee413b846f243219342ee420f8a2a07cc26a853f101220ac401906f00120cfc1a18b11176609dc23781d90ca21a342dd857e83e70024365833f06862c445d581f31766267c5dc81df04ee419490c84031012193492f41f389d60024365833f06862c445d9899f20ca09dc3288803101241bc41581df07c207620efc46708da2ebc8668bac83b333845c04035819a2eba018c3f308f64fec97a85048013002408e8bdd0062002401a8bea839b200c402906f0f2e56343a440318062004c0048a30806300c400489ad039a10f45f341cd801226b40048b8f00ca0c2c57486d123e900c60048bb7001200c451881af954a03468d989ac8063002419e8b1f064a04841b180d1146226b45e59065100a1e5c018948a81a300241b195830a46034448081f2806304b47f640098062002401a811d17bd00c601881ae838718dc05d849103990346085833107524fe416584a68063070c0688009006a04746c28a2b0e2204744d38bdb153e1b7c088803083870344004811d2bbe269c0ddc55717b506be00481c28347225c009890c81a3034400484cc81a30024068820f038503460688009023a385c6fe40d184020d240048065023a2a7c08e832502ce2c8c75d834d134e2e24908885520b21aa418586b323ea2b9202fc9f100262aca004c05f01a200d44d78aa703462fa40d78377001106be02f803501a22a9c0d18be928f620143cb8513064a08ac5908a33025e446447b8141069a2f34050830f17220b4c25541a380be019401a8e1717221b448fa830b15d5017e068805f0026279c1928359234e144c49782c52605017e06881a300be279cab38a2e8347017c068811d034609cc19e856d14e9068e068805f00ca0634832880511ee068c2b68a9a83471244192851320ca201482c94e30c22200c83787110d3e19348e68df50e95017e0d1805f06ce288a02fc1a301a2019402f856d152d068e10080d100ca047427286d11c2e47d438293150ec206ea0c6c56d129103460c68035135e063401a81d9031a00d44818905064a08ac5dc8b211466068c5f4947b01a2201482c88f70e462f3418481f3035b0c3c5c841a3806a2ee4032822b02ce2c8429b8ebb1722139436891f515d606b40d1418d831a004c01a8325110e222c49788f909f506360d7899f031a06bc5da87110a2601941928a2320ca077c401861120de4734326869f090a54bc5d741af831a144c0328035039606bc517892f0dbe2364444816706c64e3c0f9907b14521e9c8ea8a24835f0cf40b38513064a06bc8328803100a41bc82c94e301a22c748de91cd12b2099c1388d94835f0cf40b387110a260c944d5887312de1b7c26b81af131e0d749088329250a215422d905929c64b0c30889a306120b5c29189a10622118c18691ab134a2574066828102b906be439816706c64e3c0f9907b134a1e9c8ea89a0831b01940c6899f09b2385c2ac418d89ca0cf436891f50ec234ec81e8e17064a059c02f81af1a0627cc0c6895c8ab345345c0405f867a385c36884e523ea1c143b0805e835f06bc2ac44ab8402056c3fe83d3a8a651849b3415b997235bc8f840d184020c940b383d3007612ac0ad935d183e03446cc44ab8402219a1e9c20107a506362899065007612aa032c11d00ca2f740328035023a2f7c03281c300ca04745ec833d031a019408e8a2b16321f5454f456b951e4b344ca41c3823a12bc266418d8ad601942d4811d1476070c0c645a9823a0194257856b80ca04745ec8065023a28ac08e833d16320234423906f02ce338475d8b8888fb30640098a6c80cb11f403286f900ca28c2265cce5171d11f60328be3006a11f40328beb17ce28c43ff8809105620143cb880320de0cf458f83250ca209dc8e5913d09f22f0ca4582d7179511f6032847d067a2c7c1928a31154a26b428a9303025e20143cb948b0b422f2a23ec065006a2fac03295df14622e3caaf89ac87a7340c01d406588fa01941a9c3d31459019623e835300ca144c192833d145a26a458d9065100a4164a7184cb23662a82265c12106c6059c0b18ccb007507ce0b381f288fb11f470b806489571fd4a71447d80ca0d4c0e187110a260c9423e84cb067a12ac0ef934b209a18543098805100e27fc4b78a75162a1e5c3f38cd505ae148c6638b1289971c442898325176a077c9a5904d0c26201440387970fce288c4cf8a97175a335416b8523198e2eaa23ec7110a260c9423e833d0956077c9a58615100641bc8f0938f162d12ae26589aa88fb1c442898bb52696200c837865123950d4e1a9803517c90d4e01a81d9006a08ac1a9832505d90d4e1158513064a28cc4d78be91642419430a8805100e077c3cb905911ee1f9c8868723179a0b5c2918cc7178908ae19e8bb880cb08ac23e80650026286c1a98711064a12aa23ec03503b208ae01a822b08fa15aa2d1d065129111f619e832505da11f45c5911f135111f619e8513064a11f450d886913fd11f619e847d16120234426909520ca263a23ec33d08fa447c4b742ed8a2628cc5f28b210c2a26bc83288050f2e416447b87270e462f34176910c8ad700d42b545a1a60620143cb88de8ad72ee45c0911f133d0bb635988008457) (ReplayFast.packedGroup 6 0x24942c14073863a077c0098e171766077c06081430dd6004c5c0811311d223ac83288070f261f9c26c86d109ca053c0c595890e120b7c5d585bb021611bc1e6806b24f207a400b806700e5053e00985848287004c5c09065100641bc6708bb8827b02ec16240c181820f7c0ef813d063a053c0ef831d027a03040a1801320ca20140b88bb700262c4447b8bac82e305c4305935d23d505c6641801316220da437b81210bda127ca568009050e0bd41468fcb10160a2c28280c6827b40ac060c0c102e20c740a181df0a6e004c8328803100a41bc0c288eb11d22ee45da830f17020484597813d02fe2eaa09ec6d702421b7c0ef801311d223ac3cb81431622002428a91d5175e07645d68367014611a4080810b021204f420584f9072a4714adf834d09863f2c2bd41d98a4a18cc6c983a708f21dbc3a04185863a05c400981df093e2ed20bfccbf09c6517489b9135068d030600981df162200242118e311e1a05fc6c08c5d01aa03020bfcf0d0142088446e8d2682e30c740a1801303be00240b891290d961cec56e88eb11d20c2c5c0817f08e105c618e84d90286004c0ef81710bca15fc5c08bb9229a2eda0b8c1df0026083c18e41438026077c5d9817103be0c740a1814f8026053a0a1c185063a1b5c83288091056076438a81430026077c58881210dee3f6c63d90690c9a06a413b88eb00120c1c1be846d1759076600981df1766077c009832d20ca200c8378171030a2ed45dc865123961c3c1a2418583be004c5d980090a72077c0098b110846001471880df01ca12ac7a68f0d1a4e30ec33e868526ba3da20b8c1df00120c7470b81710d9606140099065100641bc5d981d91771061638a92190e7a424c38241718026077c58881431c2e05c437580130da21394ac484030e1105c6004853903be004c588842302860db40028e310106037c07280d91a4e3d340b893130309108e0098339176d100e2dd8528863b077c1964143863a050c00981df0a2a2ecc5c081cd245a2ee41efc71506890c760a1801303be2c44004831d069a0da41968bb315ba2ee413d8651064641945da880310121b2c837882b0e961c3c0e6837da3861a2c87d8bac863b077c09080130a6e0cb456e827f06462ed213fc6ef0b120be20a1c01303be2edc0ef840309b20df40098b1100120ce4a38880520b213ec13f836900262c4426c9471100a23dc1ef814306390df60ef86f903be0df218ec31d15b10df60098543162109fe60a8af704fe3c320a1c00909b251c4402905900262c4419c84230d66139442583310ab206741be87090d5a050a2acc4e50012212c84f83310bde06741be85670285150e29c800906723d040028f0d1c62036412c8db089f70ce4009808d27aa2bca201c01303be2c440048515137a26e44af83390c2a09fca758f071362191c24585871e050a361468af8832f00242ae81970c624b7a1f0c4fb19963ac209dc18b0a2a04ec05095c70c221c9c39183e1221904ee28a8141027613e40808403209913ee77f82711b55100e35982de87f342a4a8886090bfa09021f0c6b302020b7a1c3c167070d0f76230903a85bb19c416e40af836e02ba169c22105a50f2e1d5931686fb002488a42518026094218ec31d06f90e36a8d838c8773002445443a980121a620a4c11d02910dfe2758e4a86d700249e94367801246521a5c00907090d2637483dc81131ba40444347801243ba1a2c00921b50b7e00482de85b7002416d434380120d2a19fc00906890cf600483468653109c4c5431f80123f52188c00911910c363058c4e8613002436243078012529a032c06507150b5e29b83ca85ab13248f742d39eb61d8a165c6ed22390b2627486c6852315cc14842c58c560922140c30f17c109d695386511356263c26b835d20e2119c236846f134a268c86689a083e719441f541df82ce00d61c58009823a00d4515811d006a002419f84ae815b3a041b580ac806b00d4009800911120d0c4ff81df03e60cfc192892f09b20b141a786d504ea289c288923683e7002401a8013068627fc13a81f30069077e004833f006a004c162834f05020d0c0ef832506fe1f4c84a902b04a6135c91b8511145a289ca3282d4858b00d470b8542850300241a1803503be07ce009832503e628bc139ce170457004c183892e83e7004c47c837f291a28ca0efc013298100d6004833f006a288a08ac45f18c500d601a8009067e2a5c09788e903e60d0c5888325133e13640ef8115175e352436a8bac83bf002419f899f006a2a5c097834316220c945dc81df175a2b2ca4541f3806a1454004833f06862c441928a97176604bc0ef83b91759077e01a8009067e2a5c28a811d064a05bc4cf85a107f107360ef846f175500d6004833f03e6267c1158bb5006a2ee48a8830f170100d6004833f03e6267c004833f04562ed436f9065100a1e5c401851506862c44192830f170204841398bad0146522c0e6812d09f20d34a28803502c909ce004833f04562ed41878b810dbe23ac47485270c660b5c5d591d7175e00c4084831e8457002419f9129041f2b7470b830b170107ce004833f133e4194404882b041e2ee45d981f306862c4413b827304562eaa139cbb517660c3c89e8b810c9a3f6a115c009067e2ed47eb82c9061e47cc5c0420f83e6002419f834316220c944cf90651006)) (q (ReplayFast.packedGroup 6 0xf8c1f285ad1941083e23785bd09ae0a12012c01b00e61ffc401906f004a083c4d69119069a0c6c1a58b52841f01cc00d87ff100641bc01280b5030d063611889ae830f049418d82db16a904964d790f712f502d6004806d24ca4462036c187135d00965538aa122e22a9200dc07300da02d400d8d2b17ce23f447d89ab1546124488c82f5069a154c5a8401b8dd640ac641810f245636e4372865d0dd6212c29a8523031a006c012886d024a40941dd9116831b1b94272807b263a264a05ac06d031a01cc5f38be113562a8c88c935920ca201c3c980731a560bd45a88aa322320d3408884d90a46083c05a8bc10202138c1ce909f091609d609582d100d6460a107d065101220ac4018faf09b201cc5518111235e4464237827124ce09644528bd318d218449fd80bb1639063681593c7069a043c6dc851501a204bc88c817f12f6263c4d6833722de18847d781011006409429d89a081a301cc4a4907714f101b6036818d17d201b4068818d831a083c0978beb135e446417a834d06962d520c6c4e5004e06342b689ad11fe124426c82b709962ba470b831716a506362728073154a252426c818d14f223bc18086b320822a1a0c6ce1706965684543406d80da2fa403680d1858a15b45f3406d81a20634107812f17d626bc05d84d90222419417a91af100e2d5405f87930da2427c9de8801178a04ac035806d01d62bac20d80dc81a309d419880d086cf0cdc16d4307860e2d1a198c56d04eb06340398aa5017601cc5508523129213648328803100e41bc3f3827506ce29e4368909f153211bc198436780e62524832880520b21c4428a833705ea538c27b8611271a4fec54e433189ca1b44198805b115e22b4377852f075a0ebc88b8a9d290e20fa176c39d213e0dfc24586bd073d06360c68beb16420ce417642d596aa0bd44d7418d831a0b521a4c339063b13642ca417f935205fc5a7430793422f0c17ad17320c90b6e2b68b5285ab01cc5528aa114ea023442690950b4506368d98073031a26b2162c07315450a1e039894885034fd45aa427599ae4bc45c5871119ae418a118c51524de263a107c073154d07f686c899c83e741cc2f1865a83b33ebc35a41cd93820c844e341c3a1b22e3a0dcc2bb1b69061e039818c830b183c88d417382fa05dc16d41718a7611bc2e092b2829f4d8471541438dda456a096cf810531040e56f81fd1cfd01ce039812d0206004c3b88103065904b60b88103a48a040a039c0731a5a040e081814300e6004c32a87710659040e0a781430206004c0c28173025a004c36491f5062e2b720c2c143029e004c0b98bb7063623bc5da86b3187905ce0a1817180e619520a7c013133e050e03981030286053c83283012bbe20143cb880320de1fb40b3800d003a2e445c78b8710221c4432b8e2909ee1d2c3fd8746829f01cc08181432bbe059c006801d16aa4194401906f09b24e8c1f5865716da453459d4143830a01cc0818167001a072caef89af0286046e4c7830313550036242814f099e046c006414f819a41e470441438a2a2694439898f0dce2c148ea89a3134212442f1909f073a0d241bf8b2a820705c40a180730206053c0098b5d06022e2a0a7c10302e2050c03980130ee2053a081c14300262ecc0a18013177201cc0a1817102e6004c5a28103025b0c6c5da41038ca2004c0e6810302424194404882b100a1e5c401906f0fda01cc28a86ef030e2ebc066812d064a0ccc58894b709ca1b24844939d0a4a3fa498d80f91f8642d2096c13f221a04b48cb874a830f1944090851528ce02fc0c3834d114a05943088503025a1434a7c813e830f32f48c7417380262ecc090801317720cf4832880320de14dc0098b45039a2edc328831b066e478c7a98bb51e9a1b74224911682e3004c4cf814380e6577c0b8814317160c045a7414380e6577c0b8818700e605d40a14171935226bcaef851504ea05c406695df0396059c28a8873131e338442d90950a76268423f84eb22b2382c9df943702e64174285807f22ed05c6aef866b0ca214544d2898f08ce2c143738f651346475424589a08287059caef814303722e2c0b88280837301cc0b88187829e0c0418d8b8c829f4194401906f029e2cda0a1c9a9135e577c28a8185131e1b9c0a18ce1135a2154388833720b24e1c038872513424ce44d1418580e625ea0bfd065100a1e5c4088be282e301cc0b88301169e4194180880320de053a0b8d065100641bc0398b8b172205c4977834d03e505c6832880520b2136459b8b8f0e220cdc2ca80710d662e142728838829f33845aa414386ba26ba09cc635017606e2089c01315b9030627281c306de212c29182d50b924f3a039c1df002601cc060823081bb0024a0140c18272077c06e8013133e01cc5da81210182050c31a801300120d1c38c92df0646044a0a1c013176a2ee436f9065100641bc47488eb165e00245d986d7231e0c8c39d834d15ba0a1c7bd4139a2a2037618e81df002623ac060814f02860372089c18b15b903760ef801311d223ac004853902262ecc0c39353018a037406480d5039a43d46c581391be5053e03981df00262ed45db9065100641bc5dc91bd239a54bc4ac8271175e03346d741438dee04841b494ad032e1d0a089c005030e03649a940738182077c009831d00e6385c36884e51702) (q (ReplayFast.packedGroup 6 0x5b40f58197074d0ea60298080874f0e141a6838b02da0e9c53689ef14c64abc49f43a7870a0d341c5816d14560e968de8a3283d70e2c0b693f5070607aa1cfc05314190e0e02981c286ff458c5f4437da26e4c821b7d16314650d9e998930d04910cc65d2807314410c364e9807312810c1e2778862860756841c242ff928a0c3c53b418194c603a40c042f180a628c2174c4bd03fd0b6e50d830f145d0b5633f8f0485a3174ca7442cd97120c3c4d3426784ce28ba163ca1b145e0c3c497426793ce099c519418180a60602162ca9f06b62e22133c36104cd0ade12e838a850b09741c1428186ba508455e4275875238c2133ca33145646f4518425d864a0ea2126c05317b508c63148f7b21665402107cbdb03d70c6c4d341d9945e286c5168a2715c628ca0e1d039145d06364d389ab1292135c0c641af97d22a8c4d594d91719065e029811a830f014c5ee40f589ca1494364939d2112228caed80f482870d0438f95d109ca1494364939d2112228c07ac73d0e764c6c436804f1ef6141c31f924701ea050a0bfc92f0616286a0a0c9a70f8a2d3209dca2f125e0c6c50641259436048e1ae8a32823700f4074cbdd066e2d32060c45308aa0edc81040b7a64624b205aca6d13de24fca6c8a1e80ff29ac536807f13dd020619b818080ff559449f40658a2a1ffc2a089d508da271202dc2cd05d21292029c01b00a62d4c0388be7063626b2029c01b135a01cc00d81411549006e05a807100e62a8c00d807314f243dc1818aa727ea2a1a00dc073016a01c4551801b0b02252200dc0b500e6006c54d80711546016c004807328f6201447b8a7506d62a9c8de834d0706200c83791cd115e22b44a4819712b254bc1388267153a121421f8053153211a41918eb51b5a29bc06a8fa52b8d014e7f493bf01d2048c87a807f074a02dc029405b8a2a01cc03880b500362a6c551947b100a23dc06083650dee2524550861308da29d402d88091056002445788ad00ca046c0408a990b7a0c8ca3e90bd14de09740c5812503d6560463c8db301be4b02040c61308da51ec404882b100a1f8c40187ed09c6020454e83f10ca64824204910f06460eb41ca85bb14de134c04183e8823711b4404882b10061fb44529301153a02040bf8a98810322bc4568081064629ba05ac0b5025e01c40c3813b05ea046a0c3c071025e02d40d793f5030d06be5a882f5135502d60978071016a05044d594a9131d05fea3e825b217904962ae856507f1020623f83b1010203a205ac36b0169045628a93a480e301cc0388aa500e201b481593c7069a043c6dc86eb00362f2c5a98b8f02320c845e1925105fe2ba2038c06d20560494036902b278e0d3408786eb003604bc85d80712456268c08a89a480e301b4815810f278e0d346dc801b00e1049e236910f19e24f5a038c12f217605fc4c781d908da41fc8b7406d80da2fac03981ae80db01c40e180d1025e049c17a806c83870024038807306ea0e120d4c07319ad01c670b84e500e2488c0e189af16aa0c5c57540719c2e06a409782d5003606a40978e1703b205fc23693d7100a41641b3807083b32d2417a89a2838715b40d4ce17024904ee0978b5103b21d4a093c80f16a90496272807314f22524068933f11dd03065518aa714ea338c8de406d935e452c4c7406b86ca4f1a012c491001202ec02d8411292a18dc15f8caf0182062c35188c7073a552200dc01b00e61ffc4018faf00d60094552812f06362d4c0e1906f06d64dcc5f5402580d6006c3ff88031f5e009418d806d025e049435a806d00121ffc4018faf236244641a6812720120932093d11900e60c3c66b8b90824b006c012806b00da0c6c092828106360b6a092c06b00360094036911900121ffc4018faf23620dac092834d0a464024132825916420c3419c8eb0824b1ffc440880280db01cc2c0831b00e629e400487ff100641bc1b58aa7237a0d348e68073201225641338a7506720f82035c01b00e61ffc4018faf129226b409782c700d64fd4092406b86d601b2012c01b024e00945f189ad087a044418d8b530ffe200c7d791b1017e44641a688070f261f9c402879709ae148c28a82751786083c9e5812b014201ac075847b24ce2f52012c1270036009409d831b03524d5c097817f021e1ffc4018faf236202fc88c834d101220aca88864d04620c1c12c913c84631bf484f8f91247906a6093813b0283446409fc34d069504ee093812f00361ffc40290590f2e200c3f680250dfa148c28a813b021e25ec19b934d21e60c0c09f81410e4613d44c78101014218441b29511204a4fec3268307196a269209dc12f0ffe200c7d782c713521bf41b2813b0462268209dc36510e621dc3ff88091056201c3f387eb10061fb429185bd08de04ec0858109035220b44d241a987e611ec01892212292115209dc5bd10e621dc1ea917b09821314146882d134a11ec9354127803601cc0128949154a1604039831b14f20d9409384e3204a0e7484f848b05a20c8c87892f314dd049e039831b14f22a843ff88070f261f9c26b86fd0a46145454c83230b7a11bc093820f14de04ac035813b067229d405d80dd241e31e431e81a90bd504ee3ff880520b21e5c039910d0276535453a427589c640941ce909f0916040413a423189c640941ce909f09161b6416890f105e2) (ReplayFast.packedGroup 6 0x14c006800914360264497807f14650266006902b00f901fe26c830280fb01f4032801d05e101f6032801d00a601f4517807f035246f203fc065003a2b240298a3280fb019400e8053058d00360069597169a0034acb8065003a01f408d88d680fb003403f959700ca320c10785e523ea386403d400d80ca00740298a0d0132019403f800d09ca488a006c0f500fe019404c85e51c32007497680530706059c006838b02d64dd4116823b04722c3434d866f0c0e01f406d921f192d03d6032807f0132179470c8c8300f647d204cc065003a014c091407f8132019407a8ac90306565c03f41838132235a07ac0992b2e03d459e8ad10616261207ac09900ca565c00e80f517b905fe032801d17b903d604c959701ea059c9228a2b01320ada07ac0992b2e0b14515833703850266032801d00a62834497831713e501fe00e811a80cb01fc032818d00fe05d4032c07f10a201945ed807f01ea2144032817f01322f620bfc07f068221d44288065153d026604c80f500fe458c428806517bd026603f86df10a2019404c889b134d03d603f885100ca2f6c03f885100ca0b3204cc07f10a228ac032c17f00fe0d0404c887529f62a8c03f817f013203d403294fb06fd03d60ec807f29f602660bf809900fe060c03980f507be06bc0c6c6d702e614941a08cd3273a139431d838f26f103d60398341070a03d41a6898922322a020c1c18d00fe060cae289e683b305fc5174183830606b649794d91435063603f818d02ce32520c6c18301320a1a0c1c2ef06a228ca0bfc18d00fe0d040bf887503b21b7c0d6818303fa419440194cd154107f60c1807f068205fc43a8948830706b40ec818d09ae50ac957818283b301fc1a0817f22c621d455381ad031a01fc0bf9163223226ba0d6c07f068249920c6c07f068205fc43a89e7035a0634957892e835b063403f834102fe21d40d4c36113cd063603f836f02ff0ea40bf81ad035201cc37e8539031a0c3c88c8a86835b01cc3ff88031f5e093409781ad03f905fe516830d00fe0d0417f83a90536564c1a692d509ae1bf48c7885910b61fcc84a933b02fe119cad18ae118da076436b8871213e27da0bfc17f0646289c43894b713f505fe0bf94b7126d0c361d4829b0a720c34187833085370a6c51943a985fe0d461ef807e85ff135c04c82ff05de01cc53c8d9b28010bfe03f80992a8e27f41a68a0d0ffe200c7d782ff025e44648b7897885df0264506424d849a255a143ca0b13c653644954143a9ba24aa068cb7d16f62d9ca9b8840813301fc0a18073050e026406894fb154502660a1828701321d1403f807305de0196a7d8be129ba0192177c29d02ea06ba143c14305de0c6c14340d1853a0342177c09909ae050c18d942b030753b44d440658a2a2754177880300ca1504a5b835081330a740a1807f02ea01cc6f083411146149414e853522c61c5438993db2b924bac31d809910da0deca9f837d03064eb4332944a873f145418d929d13b221044e14143853a01fc0a1812285370bb44f3829b255d0bb694b892682ff135c36f87450a7224d422e875f0a2241c2091d5fb125d01fe1d681232bbe01fa0a0c0bb0a460bb2091c14100a607aa03fc123028201fc12e8123099a01fa091c39f00e628c42898141073e01cc0b38a33125e286c388817f0762048c4f9878707510ec62898a33145a286c51287110dce048c9c3439f873e0eb60a0807f023a0974515439f8282014c1c1c383125d05060a0807f023a2f74178814180fe00249fa807f0012043c08e832502821bac9e392d3069a0e7c5158b4d0387146c0e1439f80a657f20e1c9a72a322a7a0a0c07f001204740a08053038601fc004839e80ff565403f43a989b21b9c94283a5945a11b4513436584f63232074c12f24064b3203fc3ad071605b45ee83ad071605b41b283a5075a0e2c0b68a9f00fe0eb41d4838b02da0d94610902b070a0d3407489a72a322d321d6c05306cb0e2c0b68a2b06ca07aa1c1c7d707050d96518807f205601fc08792170c9a0e141b286eb0752286c4978a2d09ca1c2c18085bb024e28421d4c38b02da0ec45ee807f07160ea41d683b1205605b41d2c3a517bd0ec602983ad871605b451581eb075240ac03f43a9871605b403f83ad075228ac1d6838b02da01fc1d481ea874f0e9c8d98a92875b0eb405d807f0dd6043c3ac92ed24a2104427280270112409c385862b274e09121d6c07f0716009c1d6816d075228ac0f5c1eb0a2628c20f5c92f13ce136429f880303d628ca1d6c52309ca02ec20886eb021e446c044870b0bb2413c09e43a797522b1c1ad83a6875301b408d438389b20e0c51843a793be44645634383870628ca1d2c711134e2a7c4718bd887074bc450d41eb85de28b20cbc711242235843a5407f83d601fc0cb8be715461ca42b48be8832f065c03f81eb070a0d340298bdd00a6269c5ef82e3a352216c54f9043259909361878a9480ff28bc03f819782da327c0cb407f945607ac1c2834d074a01fa0f5c2e3032e25c412681ea85c74f4c0cb897105c6155c171819712e2269a171c05303d70e141b282c6832f0e141a6838b02da07ac1718197142e278c5098c8b14310b8e0f5838b02da4fd41cf82e3167907ae1c2834d071605b40f58383145e0ea42eb8c28870707ac1c5816d27ea0e0c5ed41eb8716))))) (q (q (q (ReplayFast.packedGroup 6 0x42320e7c6350035068e7038e2b055e38fa0bec6f702f205f41b4812105f5028e05180131111028e05188e882d705ec0bb8411256e006a068c2410732006a051c0d10146003400d87a102ee05f40cd873302f62c2c72682a11b8e4dba068c24d0147233c0bb817d01460acc14f8e78814705dc0be908680ff140497d4027801a1ff2011c0150e76073c29084e926f1005644681a300e6009c03281fb02d60054011838f014604046ad86d7004e068c03281fb09ae3394437831b11990056011838f014604046ad86d70d6657840d18515004e019429295c900fe07ec00a839f01a1028e0118027034601940fd85252b9208dc05188e7061e21f211bc1a300e6009c03281fb02d722ac18788608147009c0d1806503f6135c006801b004605ac1c7909719ca02840518d7d11c9072e199803c8347008caee88f480ff008c0fd816b28ae00742b1839102d60e4c89981cb0046007403f4023834623ac0118253001a006c2b785610c923b7411b8923112e248430c80a31b1908de1c7811d2aa208da011c253001a006c0b5838f0ade0e442b08523048a44c401195970c86248c44b9263067209d2129c06503f6014c442830f10bd09160b5838f072615bc2b08523048907ee00a88fc8347004c446407f9166004c43f4027911a004c475402381c603541d5401580fe003401180150ade158401386451dba07ea093c00d07a6006a03fc01502d601fc23d8127198622ea093c16b00fe11ec1d580bf072232440d1816b00fe00541c88c910026226413e816f1c5101fe1c7939d002a01fc0b5812704ae0eac05f80cd04a6068e13381a284af049c03f81a3002a05ac22d847f04ae02fc066825304cf22cc43c8195111d095e0d185610ade1904129890f121221e4483888f1226184c26e80731c4a365c45982590222486a129c5610ade19040098899112a227c13e8852824f158400a856f0c8201fc0d1816b071e0e4c1c8816f1c16033403984590756223c44c8891112a227c32680e504fa184c0938d1707863c7203fc01502d615bc2b0811d0906330c1d588c30c82467c06a92f9018d00561f68c830396094c12b807f04fe005448688b3111e0d84088856d04cd09fe1298c83122e0056006801d0512009c00a407f990621f443d82531906072c63f886110be21e403283610ada0074013807e802b00342b785611dba192400a426792260c84644890884af094c64181cb18fe241c48c88b5123e007448d856d1121094e129801310bd094e1bb82570346004c64181cb04a621fa12bc01319062282129c4d906b2536c623885b0e96193446184b308b602fc6e2852a844b089473841fb83f60056006801b002a15840638d43001206820bfc17f09bd09360068342848f043c1614245a9ca10b423c8642846f15bc01181fb02e5031e0638213848a006a0fbc1f72bae3afc1098f2a83fb08dc8c24173848e323c00d407180e20d543e54071954e0d5c54b406d871e166c306401b83fa27fc0098b11049a01c4272801b071e01b4364852504a600248958cd30b3638140b984c90c0242ca129c9ff00262c44126807102ea01b2038ce5300e107f60fe8b18803727fc0fe824d273a006c58f424d83fa2c644ff807314ea27fc0098b1100ca2c244ff84f31639006e38f80131622006c58c42298a264f02107d4cf1f061d3a0fed269002627fa0fbd5d7040a087c77841eb87a20f6c2694113822627ca0eccbf5002629420e6c013149d070e1298bb48377004c0398bb0835f0ccc1938a22835302cc1fb9160831b19e47968f690d0a3d920c1d0ff1d45050e039803c822b003469a838080cb01948b195df028653ec00e81830ff20e141a68115035206ba0c1c06503060e2c1dc80090a4a0034714818d1d22387c0d582070e66402c7398d3e835f2a9c88c81148353419488c880315422a8c8379418831b00349cf813b06f607da0a1c065003a577c8b18142830700344ff95df00ca00348b195f714ea44644b74115929204544d494ed135d05fe7bf82051a79050e5168a3313ce5374497413b9c0e38a41018e1e80cb0194178412381ca03641d593068237046c10b82251c49046e6ff821f1c05019e1148f2a80cb0194004887500ca0dac033406580ca1c7c029813a82170cd45064097812e450a067d17d0922520c35185db24ad026610a8ebe80b70b3c02d407da666578a035d17d1b7d019e03e80650e3e14e41334065801a01f44ff86ef00ca409c70b800d09ca488c9b5871f0686229c2554065987a019c090853709ca0d8c37782f90b6a55acac195c300ca1b3435e857702ce15c483e40678e3e0194035805300cd01f638f805280cf01940068c3d0d6601f404c80cf127628540338a68819f144c30a80cf066a3e64085884d2ad22502085c51304ad033e0a18a18813324a450394dd141101f64f089e313e2249c033c3350e220c72032c4e50dde1b442bf817300ca14dc1b181212b8655ac17c84d30516019c13f82ab07f60b7c08580ce80cb1c7c029902b03d50036032959702fe003404c8e172b2e00340328099159201f445c8d85134e03d41718bda813300341a581df06ea0034815809881eb565c5ef409980ca565c0dd80652b2e269a03ed5971456019603281df00190196032801d00a601f203fc955291e073203ec07d00ca0074518407d801a01f470b8065003a) (ReplayFast.packedGroup 6 0xfe21cbc39708b7003419e445986ce169222ac491060a0ea4215443d818a0324303860508590d9e1b384e50879112617f8a22887b031419a83bb0c66124422492a10722010c21e44498c6603140648177032200a416c8449084e04242534449818a002419a843f877607d216cc2d90dc603fa1b3c0c5066a0eec2cc80c909220d9c2168419087e010c0d0800903e910fe0648367018a0cd431183d9092218cc21f842d083210f221fc0c5066a188c1ec84910c6610a421ec0f102ce0bf40fa442d8a6e4b8c208c17700520c342084367866a1664248842d034200241cf836703e910b6284850100921046028842c80b705dc159805b01fd0d9e21384292bd10bfe1978a30859735e469982b11b210a06a5182cc829713dc0a54237945a0d4c140807315420d4c140806517162f94a6c89a881131b24272884b046e40f404482cb05fd08061008fe6812f080404b401b86ce006a067c201019d05060a0801a80d70804035440b9ada006a182c30500350096012801a801b003400d40dd81ba006a056c2010159040e1008102827b04f400d41398272006a204c201177d100e1008c3285c30b8400d43fb840214b21fcc4bb00350c7618e801a87d732b400d43e5a5d2006a1f1c20110d50f8610091b6837f08040df40218402008214bc201052d098e10082628677080419d43df840245a21ebc2012af90f561008e9087a752dc00d43d18f22006a1e6c20118b90eee1008fc487730804a8142bf857e006a1d8c2012b590eb610092048757080425a43a9840245f21d3d12700350e8e100925687430804847439f8402182a1ccc20125610e5ea5a801a872750cc00d439184024fa21c7c2010ff90b4e169801a87070804900438184023ca21bfc20118750df61008c5686ef08049a743758402471a1b7c20116150dae10092c486c708049874359840233121aac20120450d461008fba869708047db434384023eca1a0c2011f350cfe314801a847708ec00d41a18402068211cc239003508be117801a845b08b400d418b8316006a0cec20103390cd631b801a8633080432342cd8402192205ec20101790926124801a8487090c00d418f831e006a11fc23f00350a4e1008642851708041a1428584020cfa058c0b1003508c631f801a83f7460428e84e1023a4224364939d11460a140fd873b009e1c6420d924704620e8a144c12128b9005600a801a850b04742cd86d3194d015602a8293003502ee05d801a8503565c5ec42118a421d020f9ca2f00e62f6a0cbc00d032e1b5c9b541df9a4234341088ce8832f00340cb8599033a3eec0268d5a832f0c6439d413f81720b3208dc01d024d03d608d8e2d1c02086c71040b5ab2e28acacb8bdf001a006c0e5825d2b2e02d424880f5027e077c5b9413f82ce003400d8035051103d6006801b157229f455d88b703e600d419c8f0d0002037c06c8e7f1b6252cc3b540b5801a006c12e9597016a21d45ee8ab70672185432882771e0e11cc78440b5ab2e003400d80b515762adc547808d05020a2c42340b5801a006cacb8167050a0d345ee819710aa41640468bd880a7014c07a87510e221b7cacb88d7027e02d43a4885b20864b344d3413f866a565c54f40b5827e02d219ac1df0169005600a837c828300540a04231802a08c20f9c01503e50cc600a858a827b005409e4031802a00c20f2c01503c900b600a802c864300549a0407b802a01ea18ec0150c550c5e00a84a2861b00542824309802a473a181c0150c350bfe00a8da485f7005498342f9802a4882178c01507410bbe00a945885db00548d542e3802a4cf216fc01524f50b4e00a9100859f005463842cd802a3e5a163c0150bc10b1600a9136857b00548a242b7802a420a159c01521e90abe00a830885570054871429f802a42a214dc015103d060600a8f7c816f00542bb4029802a00a205ad597001a006c05a828912720c6c50940b5ab2e0602029c05301ea01cc05a806511b102d6039893f00ca01cc05b405380a603d405a806505d902d607a80b505364c8c032805313c90a6eab280f4816b019405a830f074d03d607a829b00a6250214dc06500a60c3c510428b9f5e41bc908856a85130ce401e4287801a006c1dc838a84ff40546854275840a33ca133c015072d042e19c810a84af043402795be84a7066c8488dfa83970a740e542419552004c4f541f182de4e7a0dcc1b905720af20dcc1b91b75074e126833c80830434057804103e2045e08b81d315e908de25f84c90e0d049e093800d00123a44119800d003600ec11b4215842a090415182d31b9909066948d56842b34bc10482150546359210cc24105460862120cef91aee081c7634237846608dc71d42338ff2093210ccd2f1ba506660cc8ef9043235da093c127044f003400d87a10685049e0938227046e0024006834307ae0a647da86ae824f08dc0934227846e089c006801b1c9a0a846f742278482003411b801b06861cd4396822704663174006801b048b06641518dca8467003400d8fb704663124a774227848a08cc1298257044e1fda12bc2a11df1094e10c8cba848b37946eb4241801a08dc1a185250c161ce20d9c1b31df508de006864700361e8439992c9001208dc14c941300224fa46fd4237801a006c11b8646835b28cc0d689e6846f1e8439987370336402c37841fb823a)) (q (ReplayFast.packedGroup 6 0x14dc336809d0266143a034d5d50061016e062866d00b60354063405b82ee04fc063405388461122018c4af145500b61f9847b25ea009429387152a1204cc216402580320094016847b019a0fcc64892f5076e0304333809f0c0a148c216402d804a00643354025804a575400c8237005a004c0398c0f00a609740188f53066e0ce45ad818b12a23cb2029c64d0c9e328c5ff402d803208dc016864d19462352028c599040100b600c82372baa00940168a65148609f4028847b07e6382c526846f1e4901460298236805b00c400c82372baa009401681770a4601a451d80510cd628e4233805b1eca13542458a3480a3575451d823708f60334a3683f30182382c6f58051146a02ec23782fd04024f4202dc5130e22119c02d853c80d300c400c817700d1014e335805280d301a411b8b2d10061f3c1ab85130a7651cc499934b2996050449e4069abaa28aa02ec0bb01b9016e401906f12161d2a018c5232baa00b400c8025012e2904536823702ee194402e80bb01660bf403c80690cd637ac23d83f319224bd470580310746130402d40798b320804034c2ff1ea50176aea802d0032009404b823702ee01445368a410ca2014e13e8f2c80a319ac6f58fe119224fec1db8201063900b6aea802d07a601440098019046e09f433588d51e5900b6012828500a60ea40288013003208dc01681bf009a01240218d7d03be0014193866b11aa24ac0948df880a700cc31385990a4e002400c8051002605dc36b83ab2666067449783090f3500ce00480328073002401c405180a200945d84051804a01cc5114039846200ce36b873a805b009400c83ff005a08c405d83d3045a1cec11b866b07ca1c5c0fc871904be12740ff848f003e1b5c14c81bb11aa363c7a98f3b1bf2000c07980330552041a016c52700590096006803900a60094016c05d04c500960168019028a0144012405d80120f52028c0730cd6059c028823680a70064016866b02ce05142938237004a01cc028c8d51c7900e600c802d0cd600340a280390a4e08dc012807311aa09dc79640398072059c00680510172035c029828b0715014e006838b00120ec41d492a11c25014600c802d02ce014c1c5800d0f42014403981ca80a308dc33580510019014e00c802d001a051401280730cd608dc028c8d50a8900e60bb809f00721314176804d19fd00e60b38039009239ba01cc167077a027c0ae8039001a140c0bb805105f6039c20e8053006a0682029c59d032601f2028c00d032e0674145859903ed00e62858503001a1044077807906a2100c2cc842a805b059c00c847b019a0fcc64892f501820ef404f8411099e32c2012c05301690066248805100320cd405d80eb005a006415f80251f9d00b60f386a28033124400c8633005a520c12f8347075100b600c8177092218cc0d4805102620bb401680df007201a42cf80c900ba0b12064c01900d20ea4319834680d3124400c863300a204c401c817703520bb401680df0a4e364c215807f07ea01a43a094ab001206842ad85930cde032a034c17707ae0bbc02ec5cf02b2032a01cc52706a2067418f807f26d90066028849102ee00640b383bd01da03bc02e802d892201440988177005a05741a880c904d1006600c84230922014417e80cf2bea01cc00980590b6657ac0778169176100660288123019e57d404f849102ee11242d982fd02620064485803906da0b94034862301920e440d382ae80d3033cafa806880730f2c7668eff1f4600e2091c05105fa033c22495f500b1027e0598133013d017602e830c819f1244028813102ee048c0168167019d00b624880ed016600b2067c49100a204c409180cf02a202cc1458449058208d20a8c49100a203ac1bf86a08263012402180ea819f124402880cf07ee02cc7ca80eb06fe1a743118076824703240ce85930d39033e2118073002612440bb8051051651b4016816917fe36c47a684391ea500b61de8574803305dc028802d016602e417182fd00320b0406784230469033e17e844904690066016801902ee02e417180b30cb20f64034c2fd03ed006605c80b300a212440bb85370b3210a4064841900d21974181829f085a143c00c81550ae901a60bb80c905da1244067806905be1a82034c051092205dc216801900f201a49098574819f12440f186a0805b1244016834b0a460e3c218402d892205dc02880ed02ce0bf4075837f0086031c2cc80c9072207840418079019e055404f80290a4600b420b82b32bca03fa016c177005210b402d87550059033e03c8f810536048c0a8809e80a3148c0284097802601cc6064051812e014400880c9019e0c1415f80bb07ea3f3c0048d47018d033e04b805100220324248819d0b261a8a064c599033a0cd2028c491012e05dc064830d018a00a402882bf085e0dac00480c5087d025e06280c9092205dc1b3809700520144133409782ee0d9c24880cf0d3a173c2c9809708aa0fd405b8459018a032400881a101760e5c00685090d820a441c64097819203141b3818b032205dc01481310a6e025c0c58009018e03540bf40cf88b20d9c06680c5019212440bb843d019e00240c5819303220dd401480c701a6056433780b705560a7c4b6828f05b21ac20acc5cf2845033e2488367118e0d9c248843d019e063c06681770cde1a8c181953502b2) (q (ReplayFast.packedGroup 6 0x122c0d680ab2b2e28ac51484671466193c338866b1ec903b651995971456019450d86e7111224bc0d680ab1452069427791d48157059c1f9847b019a4bd41de830d01d9016e4988073136d0146014811d001a014407d900500b600a408e800d037602aa07ec041048503ee02881d30052066c0048041132d01f61af8a2280b705bc0a74051805237ec2c780090146016c7e386ab0e6a1cb414a807d0a6a413c028944680fb0034014811d03e2016c734858f00123f1c02087350d560a6407d8011003e1cb429b82e928b6090c03e80fd09c64d1c25092a305d6462480c869f02b20b5a07ec5f10be6169c463841501f901f6020805b0b1e00247e387350d5639a429b829901f6007c174824300fa0024355829901f60a5473481e905ca04b406a815e829301242c981a081fb14dc28785650b5653c41fe407d8a6e007c07e82e9048601f45a540ab815628fc18d8930816f05246eb4059a8a602dc110821d040e3d44778802901823dbc0b6804d296201620b6c221043a3d4400480c11ede00a41038ef10342157ca9382a51e7102dea2980b71b1a087c6c08009005203046c8816d0342157ca9382a51af105b6014804d29620b2a04dc7350e5a027404d4149848a086c1508198827f03041eb80c6802b1484274811d05a2008c35d801482530d34a88923e821f05dc0bd80d081ff108418c40f78f3a004c1fd40cb88ea119406540f386c203fa077ceb90e9902c6377844a810f14249cd829e80b33ce41588df6806b0474470401b89d200d4637805912d6332408e85350a3a4604368918b010e120c087814901de031c90b801b0c124b1a042c0850251021e2748fa101c6151a02cc4e918de332402c80350dd6047438a85210592486435d93db075a021c00a40ad8fe61112042c6090bfa034202cc03509d204740bb817b014601647c68c5912d6034202cc0a309d21bac63780f6806b539c274818301e61b9432c93c7006a120408e8535092e453ca8281932446075c09f8059015a07fc058808501d504fe06a88831a8e04fa079c11d091a0ad407986d10662064a079c17b02ee009c06840358322004c2748035014603cc0c28337066600345db40358322004c15a819d18b224440b68034833b1c7c19c800d02c1064e375819c832313a40c881a7030a539c52082b50325069e7f1889c833b125c8a7949d2369064e05181850655064638f84e929ce058415e832b01e6063e19b8a2283071bac839417f8026295a037c06f12f9009e0bf8233001a009c0c1400f801e0eea0c1c1f50306037c0bfc17f0715060e006817f031e33340248c6107c2565c0c8801d047a17f4000838b01c61a840f18193040a060c79641939d3236a41378ef2832300340c792a10b320c6419d800d00420b141a2418fa02a00340bf8ade8313037410b827519e905fe08d828b0081056617386fa807700ec676415786960e7c80882c082a3054456f4155842e3942033cf0d00ce35ca079c06f168a0a1c006802901e60f540a8c1f7254207d2079c00d00521a9c006802901a203cc071809106c5045e16185090cc2045a0a0c2c30a1219842428117a26617a4226811680db01b49ce4139892204e209fd539020d04a696e80d082470474108411783ca0c82083c1f5047d03fe0618657041d03ce111824881df147408e8c7327d650447e182230035033e23e80cf148503760e08cf4818b004c0624081853a0202067c01301022d8a065ca4b00262fc2064c00d0bd903160408a7a813f027c0e340c1851603041d8800f00120f5c01483590e660d0ca92821881830304308800907ae00a41ac859d06860852060c3b1001e542c00483d706b200a40628221018103161b78028818335e41518d32816f358c1048d8c816b34fc71d82211c5102be0d780188157004c18a83131279027e14e80af022d025e1dc80ea80fb037c1214079801a1b2419e4069877e15f44ee405b8db600a2020c041039e116a020c1d3047600a4004800d0e6637ec0cd94132122159c379902700521ccc0cd8dfb01f2002412b84e328820102029c41f0825014672380b68073004c016c92f062600a61138009003319545064017802e009400c817700a616642fe80510a4e1c540168669050a57d42d885b30e7a00e41ac834301fe00a417d8402805305dc014804903e900a61768b5f0051014e00b802500f2014c00482fd07420ddc3ad4053804a0ab403c801700d201cc012805b00a64d4c1a78f4080f3005c0128755050a57d487e80532bad00e6062809e802f005c0c58069004a043c039901f04a224c450783011439005e0348073004a006400b871500f20da457d83eb007209b47e783d10312076c12889f480f3005c00c802d0462009438a8527017614dc03c80091f9e10cc28591990dea1d6a03cc231004a1c5429380bb00f2084a00bc0bb00d201cc32680190a6e0cf403e821325f227cc00b8a41147a24c4289827b02e228d424580ab085e03ac1ed82890616287200bc06900e628c40348073067a02ec03e82130c1207fc00c89f3002e314c51680690a2601cc19e80bb04264be400c864d004a14dc1418171144a122c055842f01da03ac37a85a707b607ac1448157069e3a740e48f0e80fb01a403989f30c2201a4326801900e624bc5168a23146209e4a398513101205c44158a250d16119c8668a2880f3) (ReplayFast.packedGroup 6 0xc78140678006343a032c0031da1014e0018d04804f000c7a6400d843600e2003c21f044900060018001001a07dc1e68066800300341c78003000e00340fa8adf18c20e2c06a8065004e000476d8f0d1b620784001800d040a1daa013c0ab030d003e0018234800f000c0138527001a040c00381bf001e0542003c003004e00341c586390c4e03ec1c781f50842106400380df0001001e001800d03ea149c0818177010a065c1c580530112022c0c68007046d022e0cb85b301be07ba044c567058e16ac2d38451177502160018527058a0214361873c810b000c162818121f901b60018adf00d901e61f994e0800b000c002406d800608c405d817280d7000c353405980a601641e08d0d040a3462034c05300b20efc79382051dd9016678f82051dcd014e79282051dd501460018067014e07da026c0031a4101160018f0c8087000c042404180063a1a01cc0031ea100de2a380e30a9500b60018525275a4fcc188806b188100ae0019371040a0552014c00315bd009608f832b0161007e00181f6803b000c39d4011800603d2004c00300cd001e1559178800705040048003001a00a4003811d03e60c545114009800600340098125000f000c006804d0006003400380391445001e0098003001a2a5c0038003001a04742b140078192000e1428003003e00240e987f9003a049c003802d1886039c078815b0e5e014c1c88095002204d4aa38024800f074c01580070e6600da015c1d30ff2007c00492a10355000e001804101be00ac01f80290012043407c814e808300ac001802901be4e7a015c003008208e2001c02b0006007c0048d63008a010ca9a8d730496354c0f093e70e0a027a022c003005200246a782b9054234cc6bc80f91bbd00ae001801f001200a4006802b008a353c15d82b9054236446998ecb01f23ed2022c02b001a010c03c402b80560034020c0092542007c06f81aa805700ac003800c805700ac01bc0291bf601b40cd402b8e660932003c01f1bde014470d40038006028400f815b0006028400f80fc8007028400480432a6a01e40208059033e4f9c7e7857900d2022c0158045006e000c0038400808b022c7b38f5f131a3d8c003c0e5000d00de0228f1e800717ec02080030efe1e0c3ee88250c3a026408540079c5238ec71c8e350bf61a0401b8407000d00ae0348043001201640cf85791f9e028403c80412a6a00ac04482f70802042c07281dc8113022c0208089021600dc054877f0fba0e6a04cc6811f9a3daa044c08b00823cac78f85fb006e02a40e987830e3e187a015c0a1001254d40218079001a010402c8fcf002602240728e29005638d2044c6a3085e10045fb402b80d2010c0048059033e15e42ad8fcf014201e402080370056101c20080e51c7500ae04580a90f06209412584fd00563ab2034c043001201640cf855b1f9e028403c9535003e3afc044806901b636a412a95eb1d3101a600f8ebf1dda010477886811dce00340508eeb0d4610bc0e8806880b3007c0f080591d7e3a6412a8da901b2387a044c01f0142010c03c80411de20ffc20284071dd64ec4773405983c2016475182611b5e0364714407980120e440164059849607841278da301b23832028c01f1bde371c72e402d803e016479580991ae5007e00f81d3045a0104006811d014a00b438a8089242e01440dd869b00f228b2044c01f03a60294004802d1a5a02dc29b822d005219b41bd809b193500b60528009064a050c016801f001a0222052c01f03a60034004811d02de03b41bd953f0a4a02941b88a7305d102960e98525014903b608e801f001a05bc014803914460dcc6de40b7803e08b4004953301d9029629a82e880f301e47b48f670cee3c9a022c0370f723ef4052401f850a0e3c0e980090236149c02283cd0582007c05b8fb507be1ce205bc0290366045405b404586960ea4022843301220e0a08dc11b03a503b6014800904a501e67b68f2b0ce61a04796404d82b201e4026908903a501e608e816f005201e484480ed037101e608e816f1c0e06dc2728029001204b471a939d05fa010403c81b11c76068c2038ff71a7d013608e816f00124c4402680f91c56057c1cc807882bf00a41528e3e82b304740b781d309ca00a400486c90a4a4e7498e8fcf034502c60c78bb6802b0474058927300290536301829280cf01640334141801205d40e9412d893a126c98e81a2824b01cc23b4115893a45fa085cf5f0d023d72076c2fd00f10306060868305a903067a486811e0502ae006833900c9022619280090286288a036c0091fed0196036892f2b2e28ac03282da80db003444495971456019450d80c1145a01b40e98a310c2a144c04489e7015624bc9818803100a3ebc82c835b04ee05346238f0d14521c8408582f10d661c142aa8a24815702244f380c1145a565c5158065143628cc05583a501d90226acb8a2b00da28c40608a2d00ca286c49784d9011201b40e98386811328cc05586e7074a0494114406d81122224036408981822224044812681f718cc01340c1925e565c5158065143603042f29120818303ec51888890e0a03041c2834d125e28ac03284d914364bc4a388a3310060e1c7d789e70282053451440fb91120de2060c00d03a61fe465580c10e660452076d4f509e20c1a055c0ed144a565c51580651112)))) (q (q (ReplayFast.packedGroup 6 0x104073811b00390106950912918c100ae0388041005500ce330932d02ce121434f858d010d009e9498cee800b3c641e18f208007025c01980030096109c194859709c6008405e81fd011e024c0168005004e131c1d983cf01d64eb407e402d86320cec162802c804f025c01980030652138c00293191ee20df40354005812e00cc00184950651000e0268005009a00cc04b802700a6000c2c680650632053421480510113462c0894065804e0134019809700ca0cec033d01500d901960298cc3006601340cf800323165102029c027009a0624019809701c6108424980ff20a20cec0898123288216f480a80c8804f14c40268033012e05dc0248599004e108407f833b017a067c1628f74804f025c0198c61009a062400180530baa169c089802700cd014e001804d0066014c27384e92881014e019804d18de477c18c405180ce014c06d80650782080c04c404d8066025c0548113092a02ac00640338072025c019805101ee06240a780c10b4e026c059804d0b2210947d680890292043a044c0390182053c2d38615020e0c5c368829702de032c13b8088809b00cc07b804d022503de028803301ee00e202dc05b024905be162910281ef00147c684e723be03da028c033012e026c028804d001a044c055c003257e0df2019c0330922026e04b803b801a333400f4033812e038c01c81890c2a185c055809b02de02f401d803306f500ee0c780bd012200ea055c09700920042032c0ab0782019204bc097001105be0bf816e833f148400240fd95fa0b32075c5010bfe0b14140409781ce025c0758005091e4dfc25540eb833e03ac24a80fd022600347e180a881d703ac1ba86a0833f163430183b901d61a5c6e1809b891e0012013c0270cfa026a0cec5270682029a07ec41b0d2e122407e8112829f053c3418675013d053e04486770141050e4d4814f0c26050a054c0a901f9000e1f380030225066e1918134822b1c04308811482a3054400989ec8063062401880dc832f05140cb41998fda117c06192e1233a482c21d4197824e14e40be41938a3a462c01b41918bea005a0c7c9350026053a098ca5f0026055a056c0ad0a2e05c40984001800220d2016c001005901f6000807c80b7000402d40f7800203da094c0010251032e00080ca80df000403740c580020312067c001019d02be00080ae831b0004120418980020d4a0c3c00103750066000801880e300040384185800215420c1c001088d0606000832c80bf000402f417d8002158a0bcc001071905d600082dc82e700043ec4171800208320b7c0010f3905860008160804b0004012416d800233720b5c0010621059e000882682cb00044584163800205ba0afc00117f9056e0008bf282b300045ac41578002301a0aac001136905460008aaa829f00044d94143800226f20a0c001137d04f60008b44827300045d641358002267a099c00111d104c60008a36825b000448a412780022a5a092c001129504860008b62823f0004607410380022ee206ec001176d02560ab822e80a7037408180950406014a08ec17902ee06f40f680b082370e3c0e740ad8e2232a48f14077815a044a028c0510c46109c03b80e680a30144004410f86aa022a028c051011610741aa869e80a31074028869e81e70a9c9d440cd8002290c0398c0e818f0adc7d440b7800220d451440ad9c7238dc1df8e3480c703cc27c806280f704bc28a84a9028e12b425c927d0a79018e06180f318fa213c27a87a5096e02b2005c001001501760008a22808711941d785bd09b620b42a686530fe21fb43f38829078e21941ca8611081500c638a83450146018a00bc0170002288c03995d90061005e1c48123002e40ac03d4017802628b4091801b016e2eec08d871f0026044c13e811f09aa4c9c404882b002e010c197832b1452047432984d1021e02c4513861100b9010e13e8013013e194c51440178002048c00d80b71776046c089811f09aa4c9c404882b04fa1c7c326868b0c2240ac02180250112005c24c40b78416033405b9377045502de08d871f024a198c11580cd024205f41b4816502c6142c09981ff024e038c23d80c7016e16643204127819a3e041e592f50262036c16980b6824b048c089801b0002004ca578030823f047c091c0010385047e000801b00610476329846306ca05c441484ed0fda31b208dc0010386394c21a41158d66048a089c4410225008e3658022806f138428e83ed05e6075401b411380022eaa01bc4e10a3a00dc02a410f84fa2112058c001022502a634b804c80cf022403383c101510136058804d0782009a03dc0a309ca1bac03d870682170004085410d800228dc03981d8808b0004018404186e20006acb8000801b01ac003c045000e00340204007800e502a022c045000e3caa082c38f01cd000e00181048183000c060410b80065802083c003021d037600180dc8207000c0c440fd800623c207dc0030725008e001802281f3000c0b540f5800604f2078c003027103b600182e081cf000c0fa405580060152063c003018d036e00181c480c7000c03140d980060e9a068c003187d03260018e56816f000c08340b180063d1a055c0031d9d02a60018f00814f000c3a040a580061cfa050c0031e95027e0018f088137000c7a94099800639ea04ac00319ed022e00180d08113) (ReplayFast.packedGroup 6 0x4c11b800504f616fc03a80c306460492012c01f0162148400a8123001a10dc8688237000a118413d85bf0d1a20a43f692250bea044a00fc01f004e008e290800301f6062200fc003086e005c338801f0e2a00d48749151067e05b4334904f0b6646047d380e503dd007e00684610ca6148400a81230026007c0118113075e48942de84db0fe21f9c0a083c7072a1384adf86d706360062011c00d002617d40a083b500bd007e00a800d08c2194c290812307e2004c00f81130bea0094093401f8dbe0ebc2de84db24aa47e441787eb0e1e045200ac00d07e2146400b80290ca611840118493022648943f787ed0fc620a446583650162007c2588041002a4ab4051401f8036007a011c0130036330c02080290ca610dc338866b001a11840508cd90206184c23083f10a321c4402383dd026e103a00fc013020500360c2801f001a08dc21b801302ea19ac2478f8d1eca1194089400d803e062421b801f030a147c006865300560644011402b808209dc30a833900721024abc809e8047004c093801b0246061421b80230086044a011c0bb09ce121c00d81230a62004c0119439033602c2011c0170dee513c030908a804300940c6401f891a061200bc017003e00843258188803f005c011801f0053006c013c3ed046d009632b80628047048c009802302fa160402d4023802e0fb40c44017802e00840c18013004e044c0148123003600ac01192750281008e08c801b2556004c26e92cd004a1e943d487930fe62174180882d19c204840ab812d00461b443f484830082329c080804f0212146c074812b05f25342015c01b09c2147429c867100260594092805f03f633840208855018a0c2c38887e320b21b443f480b129aa0694653804f0212062c0a8839509060be422b802b1fc201e407a4029802e060c0098029005a45041878124805b1ea442e830f19c20502014c0270dfa0084014803702f100ae3388013031a05cc02a846b081900a638a834526a9009e3e88020804b1e8c42b914119c2017a00bc0210a9e0084aea854902d214e40c180130226005c0ba802502464144274804102e2009c2dd85c1016200a41d784650056033c0af8613107a0e5428e8cf880570d749c48711034a063a014c0210a72010404084e9002605d40c1813102b200a467086b310aa1c2482c86ed011a062c9ba40278082004c0ba802702620134373835d08d6184c07740278026009c41487ed20de4894670815e805301040098131009a184c37380ac804f0104338801308ca1a1c309815f0e2206940a14025802e044c01095d50a92060c00986e10b7a136c012883b28aa00842a495d50226005c0098183004a16f426d830f0fca009c1d78465078e0e5465340278a920552012c1750fda41bc6708bcd244a055a010c187003f060c004835b00260114008d1190269003600180ec8013004c093400788ce194c061807a800b113c11b4003803e002400283290226001c06f80e3202a016400140058012001400685d10baa173463080670701003600480050b1a00340138011010a4a82008c00d00ce0022006c009001a00440b592a101a100460158010801b0024002858d058a05dc00640118a4a0f8a002c009000e007c07180df000a0ca4213804b0b2e3dc426383b30042138c29280eb07c50016003801f01be000c0718005040a0f9c08980090022009401483c1202a3ba2014d0151dc9009606f8003040a09fa008c0df0006081407183e7022600441df83c5202a341a008c0df01c64054684400587ce044c0088025000a344a012c3bf078a3442008c3e70022044a00fc105001100467908d1507823c6a004c009003e149401d80b30065001e01281ab004a01940038ccd0021001e012802900ca06ac003816b0a4a0252014c06501720094059802d00520672016c065004a1494045813f0752029c03f80af01c2000a014c39900210096032802901660eec0148065084e02cc01280d301c200b40368c6106fe0bec04183bd02264b2c034810a8053019401280e1007e07f4014859918c2020c1bf93b300ed00960328053004900b6013802080570124006402580ca00ac1948113000600942108058804b009403280bd009204ea012c02900ca02cc012808f0a4a3184950816b0c0252f2012cad300ca00ac1948025022500ae032802b084e012c2cb8021017a07f4049808f15a61254016402b80ca014c015806500a21c6438b802902ee0b1c6304051805616340328525027605dc63092a100a21754042402b8a4a000c032811d07ce0fa406b8421092a0cec80a802b00a204ea015c50d0e2a0b140ae85990055019605a838f2b5d014e04883ba80a30124950816b07c501360e6815a80670d04052402782ee05ec03640258d2e009a007c111028a01f409c90bb028e09c41e4400b822601040a988031f5e1fb400581450a72058c71480b70186118c1d784432376096c0a5400b808201340a28539090a01740058123001e045c0b0810a801f04bc0a2814100e242ea005c04d0206002c007942901aa03e4019400f8cc20174020811302a6200c7d781450a12003c05f81292725003e1f9866100ba01040898153100a203426083ef09fe1f8c0208513022604e404e88f708d2003c06c81d500490136020851306c2051403e8c34808328c400980dc803b1b2400e81cf001a)) (q (ReplayFast.packedGroup 4 0x2fc12c813d03123ebc4158133001e0fcc23d807928da114c33184c1099e031c6ed828d059d000e001800109c2148424185468007064c020800300260024003815902aa0c6c37f812306c2006c0ab4007801214e4a2b81890016006c003812280170104009803d066e033c476806e8013001400440078026006418d81348003000c0004005800600042a481868007007c0398013000606240038126800700140228003001a002c0098073024d003633880130e3e00c2005c0170026002c94381970245000e0098003003e01cc00680230016017a006c01f0a2a000c0898005272a200c83787ed08c60ebc21b86572a1e32d48ba80c309ea003407984910041000e00f80150082007409180230dbe125400185150cae10dc22f903328ce008612c826504d63c8c75a93c91d3d000e0398021000603c2011c005003a048c0018013019a047c02f851509ae04bca158803100a0664078815e802b00140098015019a047c02f80c3032a050200ac015003f001402240158e22195c00280130ada1f04006839d213e016c15f86b306910036009810d031900160028041002a048c00687d102260fb40da8188800b0054091800d0a42007c0588005006a008c308865308c209ec2df868910521fb49128088800b0fb4012801f01620054091800d086e) (q (ReplayFast.packedGroup 2 0x402b8005003200041898002800b09cc000c00100b9000e01781348003004c0008005024d0006001800102fa048a000c003008a0004002801300e20042000c001000e40ac1234007800e000c02240078026001c0209037069a0042003c0170dde0004299812f002606048329119032a0bd44018809069a) (ReplayFast.packedGroup 0 0x6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33285 : (runProg 6 (evenMask 217) (s33285,get4 s33285 0) p33285).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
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
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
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
  have Z1519 := (m.sepC 29 (by decide))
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
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2075 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2095 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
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
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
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
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2236 := (m.upC 42 1 [46, 58] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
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
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2319 := (m.upC 44 1 [46, 36] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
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
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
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
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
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
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4457 := (m.poolC true [25, 59] [16] 0 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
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
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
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
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 30, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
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
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h23 h28 h29 h64 h72 h76 h78 h87 h88 h92 h93 h106 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u42 := (R u106 Z2155 106)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u105 := (R u109 (R u107 (R u106 Z2129 106) 107) 109)
  have good : Claims4 f s33285 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3756,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z1095,(R Z5093 u78 78),Z1095,Z1095⟩,⟨Z1955,Z5770,Z1955,Z1955⟩,⟨(R u113 Z2713 113),(R Z7298 u16 16),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z183,(R Z4130 u78 78),Z183,Z183⟩,⟨Z1216,Z5244,Z1216,Z1216⟩,⟨Z2083,(R Z6284 u16 16),Z2083,Z2083⟩,⟨Z2853,Z7457,Z2853,Z2853⟩⟩,⟨⟨Z459,(R (R Z4548 u29 29) u93 93),Z459,Z459⟩,⟨(R u28 Z1416 28),(R (R Z5432 u29 29) u93 93),(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u109 Z2316 109),(R Z6806 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3073 u64 64),(R Z7653 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z901,(R Z4983 u76 76),Z901,Z901⟩,⟨Z1654,(R (R Z5653 u29 29) u93 93),Z1654,Z1654⟩,⟨(R u49 Z2527 49),(R (R Z7008 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3378⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3813,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1111,(R Z5137 u78 78),Z1111,Z1111⟩,⟨Z1985,Z5830,Z1985,Z1985⟩,⟨Z2762,(R (R Z7334 u16 16) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z247,(R Z4188 u78 78),Z247,Z247⟩,⟨(R u28 Z1309 28),(R (R Z5264 u29 29) u93 93),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨(R u106 (R Z2203 u105 105) 106),Z6416,(R u106 (R Z2203 u105 105) 106),(R u106 (R Z2203 u105 105) 106)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7507 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z557 107),Z4632,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u28 Z1432 28),(R (R Z5463 u29 29) u93 93),(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u109 Z2358 109),(R (R Z6855 u64 64) u128 128),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨(R Z3179 u64 64),(R Z7673 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z934,(R (R (R Z5003 u29 29) u76 76) u93 93),Z934,Z934⟩,⟨Z1770,Z5699,Z1770,Z1770⟩,⟨Z2575,Z7086,Z2575,Z2575⟩,Z3462⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3863,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z1143 u88 88),(R Z5155 u78 78),(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2020,Z6020,Z2020,Z2020⟩,⟨Z2781,Z7398,Z2781,Z2781⟩⟩,⟨⟨(R u23 Z314 23),Z4318,(R u23 Z314 23),(R u23 Z314 23)⟩,⟨Z1325,Z5308,Z1325,Z1325⟩,⟨(R u107 Z2228 107),(R (R Z6600 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u106 Z2978 106),Z7580,(R u106 Z2978 106),(R u106 Z2978 106)⟩⟩,⟨⟨(R Z695 u16 16),(R (R Z4920 u76 76) u78 78),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨Z1560,Z5596,Z1560,Z1560⟩,⟨(R (R Z2459 u16 16) u64 64),Z6933,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3209,(R (R Z7775 u64 64) u128 128),Z3209,Z3209⟩⟩,⟨⟨(R u28 Z994 28),(R Z5027 u76 76),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1850,(R (R Z5722 u29 29) u93 93),Z1850,Z1850⟩,⟨Z2647,(R Z7190 u88 88),Z2647,Z2647⟩,Z3548⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z4056 u76 76),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1160 23),(R Z5183 u78 78),(R u23 Z1160 23),(R u23 Z1160 23)⟩,⟨Z2052,Z6136,Z2052,Z2052⟩,⟨Z2821,(R Z7423 u88 88),Z2821,Z2821⟩⟩,⟨⟨(R u72 Z392 72),(R (R Z4471 u29 29) u93 93),(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1360,(R (R Z5365 u29 29) u93 93),Z1360,Z1360⟩,⟨(R u107 (R u106 Z2269 106) 107),Z6696,(R u107 (R u106 Z2269 106) 107),(R u107 (R u106 Z2269 106) 107)⟩,⟨(R u43 Z3009 43),(R (R Z7611 u64 64) u128 128),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨Z774,(R Z4943 u76 76),Z774,Z774⟩,⟨(R u23 Z1592 23),Z5615,(R u23 Z1592 23),(R u23 Z1592 23)⟩,⟨(R u113 Z2509 113),Z6969,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3263,(R (R Z7836 u64 64) u128 128),Z3263,Z3263⟩⟩,⟨⟨Z1018,(R Z5058 u78 78),Z1018,Z1018⟩,⟨Z1882,(R (R Z5747 u29 29) u93 93),Z1882,Z1882⟩,⟨Z2670,(R (R (R Z7237 u64 64) u88 88) u128 128),Z2670,Z2670⟩,Z3639⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3761,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1099,(R Z5101 u78 78),Z1099,Z1099⟩,⟨Z1964,Z5779,Z1964,Z1964⟩,⟨(R u113 Z2720 113),(R Z7307 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4146 u29 29) u78 78) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1278,Z5249,Z1278,Z1278⟩,⟨Z2087,Z6316,Z2087,Z2087⟩,⟨Z2863,Z7464,Z2863,Z2863⟩⟩,⟨⟨(R u106 Z495 106),Z4560,(R u106 Z495 106),(R u106 Z495 106)⟩,⟨(R u28 Z1420 28),(R (R Z5443 u29 29) u93 93),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u109 Z2325 109),Z6812,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3102 u92 92),(R Z7657 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z907,(R Z4988 u76 76),Z907,Z907⟩,⟨(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R Z5658 u29 29) u93 93),(R (R (R Z1676 u88 88) u92 92) u128 128),(R (R (R Z1676 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2531 49),(R (R Z7021 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3826,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1115,(R (R (R Z5141 u29 29) u78 78) u93 93),Z1115,Z1115⟩,⟨Z1989,Z5866,Z1989,Z1989⟩,⟨Z2769,(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),Z2769,Z2769⟩⟩,⟨⟨(R Z270 u8 8),Z4207,(R Z270 u8 8),(R Z270 u8 8)⟩,⟨Z1313,Z5269,Z1313,Z1313⟩,⟨(R u43 Z2212 43),Z6444,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2924 113),(R (R Z7556 u64 64) u128 128),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u28 Z579 28),(R (R Z4906 u76 76) u78 78),(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1531,Z5481,Z1531,Z1531⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6904,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3184 u64 64),(R Z7683 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨Z971,(R (R (R Z5008 u29 29) u76 76) u93 93),Z971,Z971⟩,⟨(R u106 Z1775 106),Z5707,(R u106 Z1775 106),(R u106 Z1775 106)⟩,⟨(R u113 Z2603 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3874,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1147 u88 88),(R Z5162 u78 78),(R Z1147 u88 88),(R Z1147 u88 88)⟩,⟨Z2028,Z6044,Z2028,Z2028⟩,⟨Z2785,(R (R Z7410 u64 64) u128 128),Z2785,Z2785⟩⟩,⟨⟨(R u72 Z331 72),Z4352,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨Z1339,(R (R Z5316 u29 29) u93 93),Z1339,Z1339⟩,⟨(R u107 Z2236 107),Z6620,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u106 Z2984 106),Z7586,(R u106 Z2984 106),(R u106 Z2984 106)⟩⟩,⟨⟨(R Z747 u16 16),(R (R (R Z4926 u29 29) u76 76) u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R (R Z1569 u78 78) u93 93),(R (R Z5600 u29 29) u93 93),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2483,Z6938,Z2483,Z2483⟩,⟨(R Z3234 u64 64),Z7782,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩,⟨⟨(R u28 Z998 28),(R Z5035 u76 76),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1859,(R (R Z5729 u29 29) u93 93),Z1859,Z1859⟩,⟨Z2654,Z7200,Z2654,Z2654⟩,Z3560⟩⟩,⟨⟨⟨Z139,(R Z4072 u76 76),Z139,Z139⟩,⟨(R u23 Z1164 23),(R Z5189 u78 78),(R u23 Z1164 23),(R u23 Z1164 23)⟩,⟨Z2060,Z6160,Z2060,Z2060⟩,⟨(R Z2836 u87 87),(R Z7429 u88 88),(R Z2836 u87 87),(R Z2836 u87 87)⟩⟩,⟨⟨(R u72 Z401 72),(R (R Z4514 u29 29) u93 93),(R u72 Z401 72),(R u72 Z401 72)⟩,⟨Z1400,(R (R Z5371 u29 29) u93 93),Z1400,Z1400⟩,⟨(R u107 Z2274 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨(R u107 Z3028 107),Z7618,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R u72 Z812 72),(R Z4951 u76 76),(R u72 Z812 72),(R u72 Z812 72)⟩,⟨Z1617,Z5629,Z1617,Z1617⟩,⟨(R u113 Z2513 113),(R Z6974 u88 88),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3323,(R (R Z7847 u64 64) u128 128),Z3323,Z3323⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R Z5063 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1887,(R (R Z5751 u29 29) u93 93),Z1887,Z1887⟩,⟨Z2674,(R (R Z7247 u64 64) u128 128),Z2674,Z2674⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3765,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1103,(R Z5119 u78 78),Z1103,Z1103⟩,⟨Z1969,Z5783,Z1969,Z1969⟩,⟨Z2734,(R Z7321 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z226 65),(R Z4156 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1296,Z5255,Z1296,Z1296⟩,⟨(R u72 Z2091 72),(R (R Z6348 u64 64) u128 128),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2867,(R (R Z7485 u64 64) u128 128),Z2867,Z2867⟩⟩,⟨⟨(R u43 Z519 43),Z4582,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u28 Z1424 28),(R (R Z5454 u29 29) u93 93),(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u45 Z2331 45),(R Z6822 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3108 45),(R Z7663 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z923,(R Z4992 u76 76),Z923,Z923⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z5662 u29 29) u93 93),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2551 113),(R (R Z7036 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3432⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3842,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1128,(R (R (R Z5146 u29 29) u78 78) u93 93),Z1128,Z1128⟩,⟨Z1993,Z5871,Z1993,Z1993⟩,⟨Z2773,(R (R (R Z7369 u16 16) u64 64) u128 128),Z2773,Z2773⟩⟩,⟨⟨(R u72 Z276 72),Z4214,(R u72 Z276 72),(R u72 Z276 72)⟩,⟨Z1317,Z5275,Z1317,Z1317⟩,⟨(R u43 Z2217 43),(R Z6464 u88 88),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2942 u105 105),(R Z7569 u88 88),(R Z2942 u105 105),(R Z2942 u105 105)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4911 u76 76) u78 78),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1535,Z5502,Z1535,Z1535⟩,⟨(R u109 (R u107 Z2409 107) 109),Z6915,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3201,Z7703,Z3201,Z3201⟩⟩,⟨⟨(R Z985 u87 87),(R Z5012 u76 76),(R Z985 u87 87),(R Z985 u87 87)⟩,⟨(R u107 Z1815 107),(R (R Z5712 u29 29) u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2613 113),(R (R Z7144 u64 64) u128 128),(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3880,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u23 Z1152 23),(R Z5167 u78 78),(R u23 Z1152 23),(R u23 Z1152 23)⟩,⟨Z2043,Z6072,Z2043,Z2043⟩,⟨(R u23 Z2796 23),Z7415,(R u23 Z2796 23),(R u23 Z2796 23)⟩⟩,⟨⟨(R Z352 u87 87),(R (R Z4428 u29 29) u93 93),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1343,Z5347,Z1343,Z1343⟩,⟨(R u107 Z2240 107),Z6640,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u106 Z2988 106),Z7599,(R u106 Z2988 106),(R u106 Z2988 106)⟩⟩,⟨⟨Z751,(R Z4933 u76 76),Z751,Z751⟩,⟨Z1578,(R (R Z5605 u29 29) u93 93),Z1578,Z1578⟩,⟨(R u49 Z2490 49),Z6946,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3248,(R (R Z7793 u64 64) u128 128),Z3248,Z3248⟩⟩,⟨⟨Z1002,(R Z5049 u76 76),Z1002,Z1002⟩,⟨Z1867,(R (R Z5734 u29 29) u93 93),Z1867,Z1867⟩,⟨Z2662,Z7219,Z2662,Z2662⟩,Z3615⟩⟩,⟨⟨⟨(R Z164 u8 8),(R (R (R Z4077 u29 29) u76 76) u93 93),(R Z164 u8 8),(R Z164 u8 8)⟩,⟨(R u23 Z1168 23),Z5201,(R u23 Z1168 23),(R u23 Z1168 23)⟩,⟨(R Z2072 u8 8),Z6220,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2840,(R (R (R Z7433 u64 64) u88 88) u128 128),Z2840,Z2840⟩⟩,⟨⟨(R (R u72 Z405 72) u88 88),(R (R Z4528 u29 29) u93 93),(R (R u72 Z405 72) u88 88),(R (R u72 Z405 72) u88 88)⟩,⟨(R Z1407 u92 92),Z5377,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u45 Z2301 45),Z6779,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u107 Z3037 107),(R (R Z7629 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z4958 u76 76),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R (R Z1622 u87 87) u93 93),Z5644,(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨(R u113 Z2517 113),(R Z6980 u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3337⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R Z5072 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u45 Z1892 45),Z5759,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2678,(R (R Z7271 u64 64) u128 128),Z2678,Z2678⟩,Z3683⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3799,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1107,(R Z5126 u78 78),Z1107,Z1107⟩,⟨Z1979,Z5788,Z1979,Z1979⟩,⟨Z2754,(R Z7327 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u65 Z233 65),(R Z4176 u78 78),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1305 u93 93),(R (R Z5259 u29 29) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2096,Z6372,Z2096,Z2096⟩,⟨(R Z2887 u128 128),(R (R Z7500 u64 64) u128 128),(R Z2887 u128 128),(R Z2887 u128 128)⟩⟩,⟨⟨(R u43 Z531 43),Z4604,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u28 Z1428 28),(R (R Z5459 u29 29) u93 93),(R u28 Z1428 28),(R u28 Z1428 28)⟩,⟨(R u45 Z2338 45),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3139 109),(R Z7667 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z930,(R Z4999 u76 76),Z930,Z930⟩,⟨(R Z1755 u42 42),Z5667,(R Z1755 u42 42),(R Z1755 u42 42)⟩,⟨(R u113 Z2555 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3854,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1138,(R Z5150 u78 78),Z1138,Z1138⟩,⟨Z2006,Z5980,Z2006,Z2006⟩,⟨Z2777,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2777,Z2777⟩⟩,⟨⟨(R u72 Z286 72),(R (R Z4270 u29 29) u93 93),(R u72 Z286 72),(R u72 Z286 72)⟩,⟨(R u28 Z1321 28),Z5304,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u43 Z2223 43),(R (R (R Z6492 u64 64) u88 88) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R Z2971 u42 42),(R Z7574 u88 88),(R Z2971 u42 42),(R Z2971 u42 42)⟩⟩,⟨⟨Z688,(R (R Z4916 u76 76) u78 78),Z688,Z688⟩,⟨Z1539,Z5588,Z1539,Z1539⟩,⟨Z2435,(R (R Z6920 u16 16) u88 88),Z2435,Z2435⟩,⟨(R Z3205 u128 128),(R (R Z7729 u64 64) u128 128),(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩,⟨⟨Z990,(R Z5017 u76 76),Z990,Z990⟩,⟨(R u107 Z1828 107),(R (R Z5716 u29 29) u93 93),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2626,(R Z7184 u16 16),Z2626,Z2626⟩,Z3501⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3884,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u23 Z1156 23),(R Z5171 u78 78),(R u23 Z1156 23),(R u23 Z1156 23)⟩,⟨Z2048,Z6112,Z2048,Z2048⟩,⟨Z2815,Z7419,Z2815,Z2815⟩⟩,⟨⟨(R u72 Z384 72),Z4458,(R u72 Z384 72),(R u72 Z384 72)⟩,⟨Z1353,Z5360,Z1353,Z1353⟩,⟨(R u43 Z2249 43),Z6661,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u106 Z2992 106),Z7603,(R u106 Z2992 106),(R u106 Z2992 106)⟩⟩,⟨⟨Z758,(R Z4939 u76 76),Z758,Z758⟩,⟨Z1582,Z5610,Z1582,Z1582⟩,⟨(R u49 Z2505 49),Z6962,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R Z3258 u128 128),(R (R Z7814 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩,⟨⟨(R u28 Z1006 28),(R Z5053 u76 76),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1877,(R (R Z5743 u29 29) u93 93),Z1877,Z1877⟩,⟨Z2666,(R Z7229 u88 88),Z2666,Z2666⟩,Z3632⟩⟩,⟨⟨⟨(R u72 Z173 72),(R Z4084 u76 76),(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R u23 Z1206 23),(R (R Z5236 u29 29) u93 93),(R u23 Z1206 23),(R u23 Z1206 23)⟩,⟨Z2078,(R (R Z6248 u16 16) u88 88),Z2078,Z2078⟩,⟨Z2846,(R (R Z7443 u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4540 u29 29) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1411 u92 92),Z5383,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u45 Z2311 45),Z6788,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u107 Z3045 107),(R Z7639 u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z4979 u76 76),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u28 Z1626 28),Z5648,(R u28 Z1626 28),(R u28 Z1626 28)⟩,⟨Z2522,(R (R Z6991 u64 64) u128 128),Z2522,Z2522⟩,Z3357⟩,⟨⟨(R (R Z1090 u87 87) u93 93),(R Z5080 u78 78),(R (R Z1090 u87 87) u93 93),(R (R Z1090 u87 87) u93 93)⟩,⟨(R u109 Z1930 109),Z5765,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),(R (R Z7291 u64 64) u128 128),(R u49 Z2682 49),(R u49 Z2682 49)⟩,Z3690⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3758,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨Z1096,(R Z5094 u78 78),Z1096,Z1096⟩,⟨Z1956,Z5771,Z1956,Z1956⟩,⟨(R u113 Z2714 113),(R Z7303 u16 16),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u72 Z186 72),(R Z4132 u78 78),(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1219,Z5245,Z1219,Z1219⟩,⟨(R u72 Z2084 72),Z6296,(R u72 Z2084 72),(R u72 Z2084 72)⟩,⟨Z2856,Z7458,Z2856,Z2856⟩⟩,⟨⟨Z471,(R (R Z4550 u29 29) u93 93),Z471,Z471⟩,⟨(R u28 Z1417 28),Z5438,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨(R u109 Z2317 109),Z6807,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R Z3099 u128 128),(R Z7654 u88 88),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z904,(R Z4984 u76 76),Z904,Z904⟩,⟨(R (R Z1672 u88 88) u92 92),(R (R Z5654 u29 29) u93 93),(R (R Z1672 u88 88) u92 92),(R (R Z1672 u88 88) u92 92)⟩,⟨(R u49 Z2528 49),Z7012,(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3816,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1112,(R (R (R Z5138 u29 29) u78 78) u93 93),Z1112,Z1112⟩,⟨Z1986,Z5832,Z1986,Z1986⟩,⟨Z2763,(R (R Z7335 u16 16) u88 88),Z2763,Z2763⟩⟩,⟨⟨Z267,Z4194,Z267,Z267⟩,⟨(R u28 Z1310 28),(R (R Z5265 u29 29) u93 93),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u106 (R Z2204 u105 105) 106),Z6420,(R u106 (R Z2204 u105 105) 106),(R u106 (R Z2204 u105 105) 106)⟩,⟨(R (R Z2892 u88 88) u128 128),(R (R (R Z7511 u64 64) u88 88) u128 128),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z558 107),Z4704,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u28 Z1433 28),Z5473,(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u109 (R u106 Z2360 106) 109),(R (R Z6877 u64 64) u128 128),(R u109 (R u106 Z2360 106) 109),(R u109 (R u106 Z2360 106) 109)⟩,⟨(R Z3180 u64 64),(R Z7675 u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u23 Z941 23),(R (R (R Z5004 u29 29) u76 76) u93 93),(R u23 Z941 23),(R u23 Z941 23)⟩,⟨(R u106 Z1771 106),Z5700,(R u106 Z1771 106),(R u106 Z1771 106)⟩,⟨(R u49 Z2576 49),(R (R Z7094 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3463⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3866,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u88 88),(R Z5156 u78 78),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2021,(R (R Z6028 u64 64) u128 128),Z2021,Z2021⟩,⟨Z2782,(R Z7399 u88 88),Z2782,Z2782⟩⟩,⟨⟨(R u23 Z320 23),(R (R Z4326 u29 29) u93 93),(R u23 Z320 23),(R u23 Z320 23)⟩,⟨Z1326,Z5310,Z1326,Z1326⟩,⟨(R u107 Z2229 107),Z6604,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2979,Z7581,Z2979,Z2979⟩⟩,⟨⟨(R Z697 u16 16),(R Z4921 u76 76),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨Z1563,Z5597,Z1563,Z1563⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6934 u88 88),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3210 u128 128),Z7776,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨Z995,(R Z5028 u76 76),Z995,Z995⟩,⟨Z1853,(R (R Z5723 u29 29) u93 93),Z1853,Z1853⟩,⟨Z2650,Z7191,Z2650,Z2650⟩,Z3550⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4062 u76 76),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1161 23),(R Z5185 u78 78),(R u23 Z1161 23),(R u23 Z1161 23)⟩,⟨Z2054,Z6140,Z2054,Z2054⟩,⟨Z2827,(R Z7425 u88 88),Z2827,Z2827⟩⟩,⟨⟨(R u72 Z394 72),(R (R Z4472 u29 29) u93 93),(R u72 Z394 72),(R u72 Z394 72)⟩,⟨(R u28 Z1362 28),(R (R Z5366 u29 29) u93 93),(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 (R u106 Z2270 106) 107),(R (R Z6700 u64 64) u128 128),(R u107 (R u106 Z2270 106) 107),(R u107 (R u106 Z2270 106) 107)⟩,⟨(R u43 Z3011 43),Z7612,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z775,(R Z4947 u76 76),Z775,Z775⟩,⟨Z1604,Z5616,Z1604,Z1604⟩,⟨(R u113 Z2510 113),(R (R Z6970 u64 64) u128 128),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3317,(R (R Z7839 u64 64) u128 128),Z3317,Z3317⟩⟩,⟨⟨Z1019,(R Z5060 u78 78),Z1019,Z1019⟩,⟨Z1884,(R (R Z5748 u29 29) u93 93),Z1884,Z1884⟩,⟨Z2671,Z7239,Z2671,Z2671⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3762,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1100,(R Z5115 u78 78),Z1100,Z1100⟩,⟨Z1965,Z5780,Z1965,Z1965⟩,⟨(R u113 Z2725 113),(R (R Z7308 u16 16) u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4147 u29 29) u78 78) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1283,Z5250,Z1283,Z1283⟩,⟨(R u72 Z2088 72),Z6320,(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨(R Z2864 u64 64),(R (R Z7467 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u106 Z505 106),Z4570,(R u106 Z505 106),(R u106 Z505 106)⟩,⟨(R u28 Z1421 28),Z5449,(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u109 Z2326 109),Z6813,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z7658 u88 88),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z920,(R Z4989 u76 76),Z920,Z920⟩,⟨(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R Z5659 u29 29) u93 93),(R (R (R Z1677 u88 88) u92 92) u128 128),(R (R (R Z1677 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3417⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3829,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1119,(R (R (R Z5143 u29 29) u78 78) u93 93),Z1119,Z1119⟩,⟨Z1990,Z5867,Z1990,Z1990⟩,⟨Z2770,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2770,Z2770⟩⟩,⟨⟨(R Z271 u8 8),Z4208,(R Z271 u8 8),(R Z271 u8 8)⟩,⟨Z1314,Z5270,Z1314,Z1314⟩,⟨(R u43 Z2213 43),(R (R Z6448 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2928 113),(R (R Z7560 u64 64) u128 128),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4908 u76 76) u78 78),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1532,Z5483,Z1532,Z1532⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6905 u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3189,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3189,Z3189⟩⟩,⟨⟨Z982,(R (R (R Z5009 u29 29) u76 76) u93 93),Z982,Z982⟩,⟨Z1780,(R (R Z5708 u29 29) u93 93),Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z7109 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u23 Z1149 23),(R Z5163 u78 78),(R u23 Z1149 23),(R u23 Z1149 23)⟩,⟨Z2032,Z6048,Z2032,Z2032⟩,⟨Z2786,(R Z7411 u88 88),Z2786,Z2786⟩⟩,⟨⟨(R u72 Z333 72),Z4422,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨Z1340,Z5340,Z1340,Z1340⟩,⟨(R u107 Z2237 107),(R (R Z6628 u64 64) u128 128),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2985,(R (R Z7587 u64 64) u128 128),Z2985,Z2985⟩⟩,⟨⟨(R Z748 u16 16),(R Z4927 u76 76),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R (R Z1570 u78 78) u93 93),(R (R Z5601 u29 29) u93 93),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R Z2484 u128 128),Z6942,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨(R Z3235 u64 64),Z7784,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩,⟨⟨Z999,(R Z5039 u76 76),Z999,Z999⟩,⟨Z1862,(R (R Z5730 u29 29) u93 93),Z1862,Z1862⟩,⟨Z2659,(R (R Z7201 u64 64) u128 128),Z2659,Z2659⟩,Z3602⟩⟩,⟨⟨⟨Z141,(R Z4073 u76 76),Z141,Z141⟩,⟨(R u23 Z1165 23),(R Z5190 u78 78),(R u23 Z1165 23),(R u23 Z1165 23)⟩,⟨Z2061,(R (R Z6168 u64 64) u128 128),Z2061,Z2061⟩,⟨(R Z2837 u87 87),(R Z7430 u88 88),(R Z2837 u87 87),(R Z2837 u87 87)⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),(R (R Z4516 u29 29) u93 93),(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1401,(R (R Z5372 u29 29) u93 93),Z1401,Z1401⟩,⟨(R u107 Z2276 107),(R Z6766 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u107 Z3031 107),(R (R Z7622 u64 64) u128 128),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z813,(R Z4953 u76 76),Z813,Z813⟩,⟨(R (R Z1619 u87 87) u93 93),Z5635,(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨(R u113 Z2514 113),(R Z6975 u88 88),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3324,(R (R Z7848 u64 64) u128 128),Z3324,Z3324⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R Z5065 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1888,(R (R Z5752 u29 29) u93 93),Z1888,Z1888⟩,⟨Z2675,Z7263,Z2675,Z2675⟩,Z3672⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3793,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1104,(R Z5122 u78 78),Z1104,Z1104⟩,⟨Z1972,Z5784,Z1972,Z1972⟩,⟨Z2748,(R Z7323 u16 16),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z227 65),(R Z4158 u78 78),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1301 u93 93),Z5256,(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R u72 Z2093 72),Z6352,(R u72 Z2093 72),(R u72 Z2093 72)⟩,⟨Z2869,(R (R Z7488 u64 64) u128 128),Z2869,Z2869⟩⟩,⟨⟨(R u43 Z522 43),Z4584,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u28 Z1425 28),(R (R Z5455 u29 29) u93 93),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u45 Z2332 45),(R Z6823 u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u45 Z3119 45),(R Z7664 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z924,(R Z4994 u76 76),Z924,Z924⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5663,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2552 113),(R Z7055 u16 16),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3434⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3847,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1129,(R (R (R Z5147 u29 29) u78 78) u93 93),Z1129,Z1129⟩,⟨Z1994,Z5956,Z1994,Z1994⟩,⟨Z2774,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2774,Z2774⟩⟩,⟨⟨(R u72 Z277 72),Z4216,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨(R u28 Z1318 28),Z5276,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u43 Z2219 43),(R Z6472 u88 88),(R u43 Z2219 43),(R u43 Z2219 43)⟩,⟨Z2946,(R Z7570 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4912 u76 76) u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1536,Z5503,Z1536,Z1536⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z6916 u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3202,(R (R Z7704 u64 64) u128 128),Z3202,Z3202⟩⟩,⟨⟨Z986,(R Z5013 u76 76),Z986,Z986⟩,⟨(R u107 Z1818 107),(R (R Z5713 u29 29) u93 93),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2614 113),Z7147,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3495⟩⟩,⟨⟨⟨Z87,Z3881,Z87,Z87⟩,⟨(R u23 Z1153 23),(R Z5168 u78 78),(R u23 Z1153 23),(R u23 Z1153 23)⟩,⟨Z2044,Z6092,Z2044,Z2044⟩,⟨(R u23 Z2797 23),Z7416,(R u23 Z2797 23),(R u23 Z2797 23)⟩⟩,⟨⟨(R u72 Z380 72),Z4432,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨Z1350,Z5349,Z1350,Z1350⟩,⟨(R u107 (R Z2241 u105 105) 107),Z6644,(R u107 (R Z2241 u105 105) 107),(R u107 (R Z2241 u105 105) 107)⟩,⟨(R u106 Z2989 106),Z7600,(R u106 Z2989 106),(R u106 Z2989 106)⟩⟩,⟨⟨Z752,(R Z4934 u76 76),Z752,Z752⟩,⟨Z1579,(R (R Z5606 u29 29) u93 93),Z1579,Z1579⟩,⟨(R u49 Z2492 49),(R (R Z6958 u64 64) u128 128),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3250,(R (R Z7795 u64 64) u128 128),Z3250,Z3250⟩⟩,⟨⟨(R u28 Z1003 28),(R Z5050 u76 76),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1869,(R (R Z5735 u29 29) u93 93),Z1869,Z1869⟩,⟨Z2663,Z7223,Z2663,Z2663⟩,Z3618⟩⟩,⟨⟨⟨Z165,(R (R (R Z4078 u29 29) u76 76) u93 93),Z165,Z165⟩,⟨(R u23 Z1202 23),Z5207,(R u23 Z1202 23),(R u23 Z1202 23)⟩,⟨(R Z2075 u8 8),(R Z6236 u16 16),(R Z2075 u8 8),(R Z2075 u8 8)⟩,⟨Z2841,Z7435,Z2841,Z2841⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4534 u29 29) u93 93),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1408 u92 92),Z5378,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u45 Z2306 45),Z6780,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u107 Z3041 107),(R (R Z7631 u64 64) u128 128),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z4961 u76 76),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R Z1623 u87 87),Z5645,(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨(R u113 Z2518 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3351⟩,⟨⟨Z1042,(R (R (R Z5077 u29 29) u78 78) u93 93),Z1042,Z1042⟩,⟨(R u109 Z1918 109),Z5761,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2679,(R (R Z7282 u64 64) u128 128),Z2679,Z2679⟩,Z3684⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3800,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1108,(R (R (R Z5127 u29 29) u78 78) u93 93),Z1108,Z1108⟩,⟨Z1981,Z5792,Z1981,Z1981⟩,⟨Z2756,(R Z7328 u16 16),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z237 65),(R Z4180 u78 78),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R Z1306 u93 93),(R (R Z5260 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R u106 Z2199 106),Z6388,(R u106 Z2199 106),(R u106 Z2199 106)⟩,⟨(R (R Z2888 u88 88) u128 128),(R Z7503 u88 88),(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z551 107),Z4616,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u28 Z1429 28),(R (R Z5460 u29 29) u93 93),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u45 Z2339 45),Z6849,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3143 109),(R Z7668 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z931,(R Z5000 u76 76),Z931,Z931⟩,⟨(R Z1756 u42 42),Z5669,(R Z1756 u42 42),(R Z1756 u42 42)⟩,⟨(R u113 Z2556 113),Z7069,(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3858,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1139,(R Z5152 u78 78),Z1139,Z1139⟩,⟨Z2008,(R Z5984 u88 88),Z2008,Z2008⟩,⟨Z2778,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨(R u72 Z289 72),(R (R Z4272 u29 29) u93 93),(R u72 Z289 72),(R u72 Z289 72)⟩,⟨(R u28 Z1322 28),Z5305,(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u43 Z2224 43),Z6520,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2973,(R Z7575 u88 88),Z2973,Z2973⟩⟩,⟨⟨(R Z692 u16 16),(R (R Z4917 u76 76) u78 78),(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R Z1540 u29 29),Z5591,(R Z1540 u29 29),(R Z1540 u29 29)⟩,⟨(R Z2456 u64 64),(R Z6923 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨(R Z3206 u128 128),(R (R Z7731 u64 64) u128 128),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨(R u28 Z991 28),(R Z5018 u76 76),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1833,(R (R Z5718 u29 29) u93 93),Z1833,Z1833⟩,⟨Z2628,(R Z7186 u16 16),Z2628,Z2628⟩,Z3531⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3885,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u23 Z1157 23),(R Z5174 u78 78),(R u23 Z1157 23),(R u23 Z1157 23)⟩,⟨Z2049,Z6116,Z2049,Z2049⟩,⟨Z2816,Z7420,Z2816,Z2816⟩⟩,⟨⟨(R u72 Z386 72),Z4459,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R Z1355 u92 92),Z5362,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨(R u43 Z2250 43),Z6664,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2994,(R (R Z7604 u64 64) u128 128),Z2994,Z2994⟩⟩,⟨⟨Z767,(R Z4940 u76 76),Z767,Z767⟩,⟨(R u23 Z1589 23),Z5612,(R u23 Z1589 23),(R u23 Z1589 23)⟩,⟨(R u113 Z2506 113),Z6963,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3260 u128 128),(R (R Z7822 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩,⟨⟨(R u28 Z1007 28),(R Z5054 u76 76),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨Z1878,(R (R Z5744 u29 29) u93 93),Z1878,Z1878⟩,⟨Z2667,(R Z7230 u88 88),Z2667,Z2667⟩,Z3633⟩⟩,⟨⟨⟨(R u72 Z174 72),(R Z4104 u76 76),(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R u23 Z1208 23),Z5237,(R u23 Z1208 23),(R u23 Z1208 23)⟩,⟨(R u72 Z2079 72),(R Z6260 u16 16),(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2847,Z7454,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4542 u29 29) u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1412,Z5402,Z1412,Z1412⟩,⟨(R u45 Z2312 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3047,(R Z7641 u88 88),Z3047,Z3047⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z4980 u29 29) u76 76) u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u28 Z1630 28),Z5649,(R u28 Z1630 28),(R u28 Z1630 28)⟩,⟨(R u49 Z2523 49),Z7001,(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3359⟩,⟨⟨(R Z1091 u87 87),(R Z5081 u78 78),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u109 Z1931 109),Z5766,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2688 49),(R (R Z7292 u64 64) u128 128),(R u49 Z2688 49),(R u49 Z2688 49)⟩,Z3694⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3759,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1097,(R Z5095 u78 78),Z1097,Z1097⟩,⟨Z1959,Z5772,Z1959,Z1959⟩,⟨(R u113 Z2718 113),(R Z7305 u16 16),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z191 u76 76),(R Z4144 u78 78),(R Z191 u76 76),(R Z191 u76 76)⟩,⟨(R Z1227 u8 8),Z5246,(R Z1227 u8 8),(R Z1227 u8 8)⟩,⟨(R u72 Z2085 72),Z6300,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨Z2859,Z7459,Z2859,Z2859⟩⟩,⟨⟨(R Z483 u42 42),(R (R Z4552 u29 29) u93 93),(R Z483 u42 42),(R Z483 u42 42)⟩,⟨(R u28 Z1418 28),Z5439,(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u109 Z2319 109),Z6809,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z7655 u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z905,(R Z4986 u76 76),Z905,Z905⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R Z5655 u29 29) u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨(R u49 Z2529 49),Z7014,(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3817,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1113,(R (R (R Z5139 u29 29) u78 78) u93 93),Z1113,Z1113⟩,⟨Z1987,Z5836,Z1987,Z1987⟩,⟨Z2764,(R (R Z7339 u16 16) u88 88),Z2764,Z2764⟩⟩,⟨⟨(R Z268 u8 8),Z4196,(R Z268 u8 8),(R Z268 u8 8)⟩,⟨(R u28 Z1311 28),(R (R Z5266 u29 29) u93 93),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u106 (R Z2205 u105 105) 106),Z6424,(R u106 (R Z2205 u105 105) 106),(R u106 (R Z2205 u105 105) 106)⟩,⟨(R u49 Z2902 49),(R (R Z7538 u64 64) u128 128),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z559 u76 76),Z4706,(R Z559 u76 76),(R Z559 u76 76)⟩,⟨Z1519,Z5474,Z1519,Z1519⟩,⟨(R u109 (R u106 Z2361 106) 109),(R (R Z6900 u64 64) u128 128),(R u109 (R u106 Z2361 106) 109),(R u109 (R u106 Z2361 106) 109)⟩,⟨(R Z3181 u64 64),(R (R (R Z7677 u64 64) u88 88) u128 128),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z960,(R (R (R Z5005 u29 29) u76 76) u93 93),Z960,Z960⟩,⟨(R u106 Z1772 106),Z5701,(R u106 Z1772 106),(R u106 Z1772 106)⟩,⟨(R u49 Z2579 49),(R Z7095 u88 88),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3868,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u88 88),(R Z5157 u78 78),(R Z1145 u88 88),(R Z1145 u88 88)⟩,⟨Z2022,Z6032,Z2022,Z2022⟩,⟨Z2783,Z7402,Z2783,Z2783⟩⟩,⟨⟨(R u72 Z328 72),Z4340,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨Z1327,Z5311,Z1327,Z1327⟩,⟨(R u107 Z2230 107),Z6608,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u106 Z2982 106),Z7583,(R u106 Z2982 106),(R u106 Z2982 106)⟩⟩,⟨⟨Z724,(R Z4924 u76 76),Z724,Z724⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z5598 u29 29) u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨Z2479,Z6935,Z2479,Z2479⟩,⟨Z3211,Z7777,Z3211,Z3211⟩⟩,⟨⟨Z996,(R Z5033 u76 76),Z996,Z996⟩,⟨Z1856,(R (R Z5724 u29 29) u93 93),Z1856,Z1856⟩,⟨Z2651,Z7193,Z2651,Z2651⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4064 u76 76),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u23 Z1162 23),(R Z5186 u78 78),(R u23 Z1162 23),(R u23 Z1162 23)⟩,⟨Z2055,Z6144,Z2055,Z2055⟩,⟨Z2830,(R Z7426 u88 88),Z2830,Z2830⟩⟩,⟨⟨(R u72 Z397 72),Z4484,(R u72 Z397 72),(R u72 Z397 72)⟩,⟨Z1397,(R (R Z5368 u29 29) u93 93),Z1397,Z1397⟩,⟨(R u107 (R u106 Z2271 106) 107),(R (R Z6708 u64 64) u128 128),(R u107 (R u106 Z2271 106) 107),(R u107 (R u106 Z2271 106) 107)⟩,⟨(R u43 Z3016 43),Z7613,(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨Z776,(R Z4949 u76 76),Z776,Z776⟩,⟨Z1605,Z5622,Z1605,Z1605⟩,⟨(R u113 Z2511 113),(R Z6971 u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3318,(R (R Z7841 u64 64) u128 128),Z3318,Z3318⟩⟩,⟨⟨Z1025,(R Z5061 u78 78),Z1025,Z1025⟩,⟨Z1885,(R (R Z5749 u29 29) u93 93),Z1885,Z1885⟩,⟨Z2672,Z7244,Z2672,Z2672⟩,Z3652⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3763,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1101,(R (R (R Z5116 u29 29) u78 78) u93 93),Z1101,Z1101⟩,⟨Z1966,Z5781,Z1966,Z1966⟩,⟨(R u113 Z2726 113),(R (R (R Z7319 u16 16) u64 64) u128 128),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z221 65),(R (R (R Z4148 u29 29) u78 78) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1284,Z5251,Z1284,Z1284⟩,⟨Z2089,Z6336,Z2089,Z2089⟩,⟨(R Z2865 u64 64),(R (R Z7482 u64 64) u128 128),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z4572,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,⟨(R u28 Z1422 28),Z5451,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u109 Z2327 109),(R (R Z6817 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R (R Z3104 u92 92) u128 128),(R (R (R Z7659 u64 64) u88 88) u128 128),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z921,(R Z4990 u76 76),Z921,Z921⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R Z5660 u29 29) u93 93),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2549 113),(R (R Z7033 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3830,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1126,(R (R (R Z5144 u29 29) u78 78) u93 93),Z1126,Z1126⟩,⟨Z1991,Z5868,Z1991,Z1991⟩,⟨Z2771,(R Z7366 u16 16),Z2771,Z2771⟩⟩,⟨⟨Z272,(R (R Z4210 u29 29) u93 93),Z272,Z272⟩,⟨Z1315,Z5273,Z1315,Z1315⟩,⟨(R u43 Z2214 43),(R Z6452 u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2934 113),(R (R Z7563 u64 64) u128 128),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,(R (R Z4909 u76 76) u78 78),Z618,Z618⟩,⟨Z1533,Z5489,Z1533,Z1533⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6909,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3191,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3191,Z3191⟩⟩,⟨⟨(R Z983 u87 87),(R (R (R Z5010 u29 29) u76 76) u93 93),(R Z983 u87 87),(R Z983 u87 87)⟩,⟨Z1784,(R (R Z5709 u29 29) u93 93),Z1784,Z1784⟩,⟨(R u113 Z2605 113),(R Z7112 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3878,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u23 Z1150 23),(R Z5164 u78 78),(R u23 Z1150 23),(R u23 Z1150 23)⟩,⟨Z2038,Z6052,Z2038,Z2038⟩,⟨Z2787,Z7412,Z2787,Z2787⟩⟩,⟨⟨(R u72 Z335 72),Z4424,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨Z1341,(R (R Z5341 u29 29) u93 93),Z1341,Z1341⟩,⟨(R u107 Z2238 107),Z6632,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u106 Z2986 106),Z7597,(R u106 Z2986 106),(R u106 Z2986 106)⟩⟩,⟨⟨(R Z749 u16 16),(R Z4928 u76 76),(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1572,(R (R Z5603 u29 29) u93 93),Z1572,Z1572⟩,⟨(R Z2485 u128 128),Z6944,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨(R Z3236 u64 64),(R (R Z7786 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩,⟨⟨(R u28 Z1000 28),(R Z5041 u76 76),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1863,(R (R Z5731 u29 29) u93 93),Z1863,Z1863⟩,⟨Z2660,(R Z7215 u88 88),Z2660,Z2660⟩,Z3613⟩⟩,⟨⟨⟨Z161,(R Z4075 u76 76),Z161,Z161⟩,⟨(R u23 Z1166 23),(R Z5192 u78 78),(R u23 Z1166 23),(R u23 Z1166 23)⟩,⟨Z2063,Z6176,Z2063,Z2063⟩,⟨(R Z2838 u87 87),(R Z7431 u88 88),(R Z2838 u87 87),(R Z2838 u87 87)⟩⟩,⟨⟨(R (R u72 Z403 72) u88 88),(R (R Z4520 u29 29) u93 93),(R (R u72 Z403 72) u88 88),(R (R u72 Z403 72) u88 88)⟩,⟨Z1403,Z5374,Z1403,Z1403⟩,⟨(R u45 Z2299 45),(R Z6775 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3033 107),(R (R Z7626 u64 64) u128 128),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨(R u72 Z823 72),(R Z4954 u76 76),(R u72 Z823 72),(R u72 Z823 72)⟩,⟨(R (R Z1620 u87 87) u93 93),Z5636,(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨(R u113 Z2515 113),(R Z6976 u88 88),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3326,(R (R Z7850 u64 64) u128 128),Z3326,Z3326⟩⟩,⟨⟨(R Z1038 u88 88),(R Z5066 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1889,Z5754,Z1889,Z1889⟩,⟨Z2676,(R (R Z7264 u64 64) u128 128),Z2676,Z2676⟩,Z3680⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3794,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1105,(R Z5123 u78 78),Z1105,Z1105⟩,⟨Z1973,Z5785,Z1973,Z1973⟩,⟨Z2749,(R Z7325 u16 16),Z2749,Z2749⟩⟩,⟨⟨(R u65 Z231 65),(R Z4160 u78 78),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1302 u93 93),Z5257,(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R u72 Z2094 72),(R Z6356 u88 88),(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2872,(R Z7489 u88 88),Z2872,Z2872⟩⟩,⟨⟨(R u43 Z525 43),Z4586,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u28 Z1426 28),(R (R Z5456 u29 29) u93 93),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u45 Z2333 45),(R Z6824 u88 88),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨(R u109 Z3134 109),(R Z7665 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z926,(R Z4997 u76 76),Z926,Z926⟩,⟨Z1731,Z5664,Z1731,Z1731⟩,⟨(R u113 Z2553 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3451⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3848,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1130,(R Z5148 u78 78),Z1130,Z1130⟩,⟨Z1995,Z5960,Z1995,Z1995⟩,⟨Z2775,(R (R (R Z7382 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z283,Z4220,Z283,Z283⟩,⟨(R u28 Z1319 28),Z5289,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u43 Z2221 43),(R Z6476 u88 88),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2959,(R Z7572 u88 88),Z2959,Z2959⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R Z4913 u76 76) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1537,Z5507,Z1537,Z1537⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6917 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3203,Z7708,Z3203,Z3203⟩⟩,⟨⟨(R Z988 u87 87),(R Z5014 u76 76),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u107 Z1819 107),(R (R Z5714 u29 29) u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2616 113),(R Z7173 u16 16),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3496⟩⟩,⟨⟨⟨Z88,Z3882,Z88,Z88⟩,⟨(R u23 Z1154 23),(R Z5169 u78 78),(R u23 Z1154 23),(R u23 Z1154 23)⟩,⟨Z2046,(R (R Z6100 u64 64) u128 128),Z2046,Z2046⟩,⟨(R u23 Z2802 23),Z7417,(R u23 Z2802 23),(R u23 Z2802 23)⟩⟩,⟨⟨(R u72 Z381 72),Z4452,(R u72 Z381 72),(R u72 Z381 72)⟩,⟨Z1351,(R (R Z5352 u29 29) u93 93),Z1351,Z1351⟩,⟨(R u43 Z2247 43),Z6656,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2990,Z7601,Z2990,Z2990⟩⟩,⟨⟨Z753,(R Z4935 u76 76),Z753,Z753⟩,⟨(R u23 Z1580 23),(R (R Z5607 u29 29) u93 93),(R u23 Z1580 23),(R u23 Z1580 23)⟩,⟨(R u49 Z2495 49),(R Z6959 u88 88),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3252,(R (R Z7796 u64 64) u128 128),Z3252,Z3252⟩⟩,⟨⟨(R u28 Z1004 28),(R Z5051 u76 76),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1875,(R (R Z5736 u29 29) u93 93),Z1875,Z1875⟩,⟨Z2664,Z7225,Z2664,Z2664⟩,Z3619⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R (R Z4079 u29 29) u76 76) u93 93),(R Z166 u8 8),(R Z166 u8 8)⟩,⟨(R u23 Z1203 23),(R (R Z5211 u29 29) u93 93),(R u23 Z1203 23),(R u23 Z1203 23)⟩,⟨Z2076,(R Z6240 u16 16),Z2076,Z2076⟩,⟨Z2843,Z7440,Z2843,Z2843⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4536 u29 29) u93 93),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1409 u92 92),Z5379,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u45 Z2309 45),(R Z6781 u88 88),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u107 Z3042 107),(R Z7634 u88 88),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4963 u76 76),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R Z1624 u87 87) u93 93),Z5646,(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨(R u113 Z2519 113),Z6984,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3352⟩,⟨⟨Z1078,(R Z5078 u78 78),Z1078,Z1078⟩,⟨(R u109 Z1924 109),Z5763,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2680,Z7288,Z2680,Z2680⟩,Z3686⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3810,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1109,(R Z5128 u78 78),Z1109,Z1109⟩,⟨Z1982,Z5798,Z1982,Z1982⟩,⟨Z2757,(R Z7330 u16 16),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z239 65),(R Z4182 u78 78),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1307,(R (R Z5261 u29 29) u93 93),Z1307,Z1307⟩,⟨(R u106 Z2201 106),(R (R Z6400 u64 64) u128 128),(R u106 Z2201 106),(R u106 Z2201 106)⟩,⟨(R Z2889 u88 88),(R Z7504 u88 88),(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u107 Z554 107),Z4618,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u28 Z1430 28),(R (R Z5461 u29 29) u93 93),(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u109 (R u106 Z2356 106) 109),Z6850,(R u109 (R u106 Z2356 106) 109),(R u109 (R u106 Z2356 106) 109)⟩,⟨(R u109 Z3145 109),(R Z7669 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z932,(R Z5001 u76 76),Z932,Z932⟩,⟨(R u106 Z1768 106),Z5670,(R u106 Z1768 106),(R u106 Z1768 106)⟩,⟨(R u113 Z2557 113),(R Z7070 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1140,(R Z5153 u78 78),Z1140,Z1140⟩,⟨Z2017,Z5996,Z2017,Z2017⟩,⟨Z2779,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2779,Z2779⟩⟩,⟨⟨(R Z298 u78 78),Z4274,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u28 Z1323 28),Z5306,(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u43 Z2225 43),Z6588,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u106 Z2975 106),(R Z7576 u88 88),(R u106 Z2975 106),(R u106 Z2975 106)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4918 u76 76) u78 78),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1556,Z5593,Z1556,Z1556⟩,⟨(R Z2457 u16 16),(R Z6928 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨(R Z3207 u128 128),(R (R Z7732 u64 64) u128 128),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z992,(R Z5019 u76 76),Z992,Z992⟩,⟨Z1837,(R (R Z5720 u29 29) u93 93),Z1837,Z1837⟩,⟨Z2645,(R (R (R Z7187 u16 16) u64 64) u128 128),Z2645,Z2645⟩,Z3546⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3886,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1158 23),(R Z5176 u78 78),(R u23 Z1158 23),(R u23 Z1158 23)⟩,⟨Z2050,Z6120,Z2050,Z2050⟩,⟨Z2818,Z7421,Z2818,Z2818⟩⟩,⟨⟨(R u72 Z388 72),(R (R Z4469 u29 29) u93 93),(R u72 Z388 72),(R u72 Z388 72)⟩,⟨(R Z1356 u92 92),(R (R Z5363 u29 29) u93 93),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨(R u43 Z2251 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z2999,Z7608,Z2999,Z2999⟩⟩,⟨⟨Z772,(R (R (R Z4941 u29 29) u76 76) u93 93),Z772,Z772⟩,⟨(R u23 Z1590 23),Z5613,(R u23 Z1590 23),(R u23 Z1590 23)⟩,⟨(R u113 Z2507 113),Z6967,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3261 u128 128),(R (R Z7826 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩,⟨⟨Z1008,(R Z5055 u76 76),Z1008,Z1008⟩,⟨Z1879,(R (R Z5745 u29 29) u93 93),Z1879,Z1879⟩,⟨Z2668,(R Z7234 u88 88),Z2668,Z2668⟩,Z3635⟩⟩,⟨⟨⟨(R u72 Z179 72),(R Z4120 u76 76),(R u72 Z179 72),(R u72 Z179 72)⟩,⟨(R u23 Z1210 23),Z5242,(R u23 Z1210 23),(R u23 Z1210 23)⟩,⟨Z2081,(R Z6264 u16 16),Z2081,Z2081⟩,⟨Z2850,Z7455,Z2850,Z2850⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4544 u29 29) u93 93),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1414 28),Z5408,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u109 Z2313 109),(R Z6794 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3052,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3052,Z3052⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z4981 u76 76),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u28 Z1636 28),Z5651,(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R u49 Z2525 49),Z7005,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3373⟩,⟨⟨(R Z1093 u93 93),(R Z5090 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1939,Z5767,Z1939,Z1939⟩,⟨(R u113 Z2708 113),(R Z7294 u16 16),(R u113 Z2708 113),(R u113 Z2708 113)⟩,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3760,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z1098,(R Z5098 u78 78),Z1098,Z1098⟩,⟨Z1962,Z5773,Z1962,Z1962⟩,⟨(R u113 Z2719 113),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z194,(R (R (R Z4145 u29 29) u78 78) u93 93),Z194,Z194⟩,⟨(R Z1275 u29 29),(R (R Z5247 u29 29) u93 93),(R Z1275 u29 29),(R Z1275 u29 29)⟩,⟨Z2086,(R Z6304 u88 88),Z2086,Z2086⟩,⟨(R Z2861 u64 64),(R (R Z7460 u64 64) u128 128),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R Z484 u42 42),Z4556,(R Z484 u42 42),(R Z484 u42 42)⟩,⟨(R u28 Z1419 28),Z5440,(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u109 Z2320 109),Z6811,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7656 u88 88),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z906,(R Z4987 u76 76),Z906,Z906⟩,⟨(R (R Z1674 u92 92) u128 128),(R (R Z5656 u29 29) u93 93),(R (R Z1674 u92 92) u128 128),(R (R Z1674 u92 92) u128 128)⟩,⟨(R u49 Z2530 49),(R (R Z7015 u64 64) u128 128),(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3823,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1114,(R (R (R Z5140 u29 29) u78 78) u93 93),Z1114,Z1114⟩,⟨Z1988,Z5843,Z1988,Z1988⟩,⟨Z2768,(R (R Z7340 u16 16) u88 88),Z2768,Z2768⟩⟩,⟨⟨(R Z269 u8 8),Z4205,(R Z269 u8 8),(R Z269 u8 8)⟩,⟨Z1312,(R (R Z5267 u29 29) u93 93),Z1312,Z1312⟩,⟨(R u106 (R Z2206 u105 105) 106),Z6440,(R u106 (R Z2206 u105 105) 106),(R u106 (R Z2206 u105 105) 106)⟩,⟨(R u113 Z2921 113),(R (R Z7545 u64 64) u128 128),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u28 Z573 28),(R (R Z4904 u76 76) u78 78),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1530,Z5476,Z1530,Z1530⟩,⟨(R u109 Z2363 109),Z6902,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3182 u64 64),(R (R (R Z7681 u64 64) u88 88) u128 128),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,(R (R (R Z5007 u29 29) u76 76) u93 93),Z970,Z970⟩,⟨(R u106 Z1774 106),Z5705,(R u106 Z1774 106),(R u106 Z1774 106)⟩,⟨(R u113 Z2602 113),Z7098,(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3873,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1146,(R Z5161 u78 78),Z1146,Z1146⟩,⟨Z2025,(R Z6040 u16 16),Z2025,Z2025⟩,⟨Z2784,Z7406,Z2784,Z2784⟩⟩,⟨⟨(R u72 Z330 72),Z4350,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨Z1338,Z5312,Z1338,Z1338⟩,⟨(R u107 Z2235 107),Z6616,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2983,Z7584,Z2983,Z2983⟩⟩,⟨⟨(R Z746 u16 16),(R Z4925 u76 76),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (R Z5599 u29 29) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2482 u128 128),Z6937,(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨(R Z3232 u64 64),(R (R Z7781 u64 64) u128 128),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩,⟨⟨(R u28 Z997 28),(R Z5034 u76 76),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1858,(R (R Z5727 u29 29) u93 93),Z1858,Z1858⟩,⟨Z2653,Z7198,Z2653,Z2653⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4070 u76 76),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u23 Z1163 23),(R Z5188 u78 78),(R u23 Z1163 23),(R u23 Z1163 23)⟩,⟨Z2057,Z6148,Z2057,Z2057⟩,⟨(R Z2835 u87 87),(R Z7428 u88 88),(R Z2835 u87 87),(R Z2835 u87 87)⟩⟩,⟨⟨(R (R u72 Z400 72) u88 88),Z4512,(R (R u72 Z400 72) u88 88),(R (R u72 Z400 72) u88 88)⟩,⟨Z1399,(R (R Z5370 u29 29) u93 93),Z1399,Z1399⟩,⟨(R u107 Z2273 107),(R Z6719 u88 88),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3018 43),(R (R Z7617 u64 64) u128 128),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u72 Z811 72),(R Z4950 u76 76),(R u72 Z811 72),(R u72 Z811 72)⟩,⟨Z1608,Z5624,Z1608,Z1608⟩,⟨(R u113 Z2512 113),(R Z6973 u88 88),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3322,(R (R Z7845 u64 64) u128 128),Z3322,Z3322⟩⟩,⟨⟨Z1031,(R (R (R Z5062 u29 29) u78 78) u93 93),Z1031,Z1031⟩,⟨Z1886,(R (R Z5750 u29 29) u93 93),Z1886,Z1886⟩,⟨Z2673,Z7246,Z2673,Z2673⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3764,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1102,(R Z5117 u78 78),Z1102,Z1102⟩,⟨Z1967,Z5782,Z1967,Z1967⟩,⟨Z2731,(R (R Z7320 u16 16) u88 88),Z2731,Z2731⟩⟩,⟨⟨(R u65 Z225 65),(R Z4152 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1290,Z5253,Z1290,Z1290⟩,⟨(R u72 Z2090 72),Z6340,(R u72 Z2090 72),(R u72 Z2090 72)⟩,⟨(R Z2866 u64 64),Z7484,(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z512,Z4576,Z512,Z512⟩,⟨(R u28 Z1423 28),Z5453,(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u109 (R Z2328 u105 105) 109),(R Z6820 u88 88),(R u109 (R Z2328 u105 105) 109),(R u109 (R Z2328 u105 105) 109)⟩,⟨Z3105,(R Z7662 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z922,(R (R (R Z4991 u29 29) u76 76) u93 93),Z922,Z922⟩,⟨(R u113 (R u65 Z1714 65) 113),(R (R Z5661 u29 29) u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2550 113),(R (R Z7035 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3420⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3831,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1127,(R (R (R Z5145 u29 29) u78 78) u93 93),Z1127,Z1127⟩,⟨Z1992,Z5869,Z1992,Z1992⟩,⟨Z2772,(R Z7367 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R Z273 u8 8),(R (R Z4212 u29 29) u93 93),(R Z273 u8 8),(R Z273 u8 8)⟩,⟨Z1316,Z5274,Z1316,Z1316⟩,⟨(R u43 Z2216 43),(R Z6460 u88 88),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u113 Z2937 113),(R Z7567 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R (R Z4910 u29 29) u76 76) u78 78) u93 93),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1534,Z5490,Z1534,Z1534⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6913,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3193,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3193,Z3193⟩⟩,⟨⟨(R Z984 u87 87),(R (R (R Z5011 u29 29) u76 76) u93 93),(R Z984 u87 87),(R Z984 u87 87)⟩,⟨(R u43 Z1789 43),(R (R Z5710 u29 29) u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2612 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2612 113),(R u113 Z2612 113)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3879,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u23 Z1151 23),(R Z5165 u78 78),(R u23 Z1151 23),(R u23 Z1151 23)⟩,⟨Z2041,(R Z6056 u88 88),Z2041,Z2041⟩,⟨Z2795,Z7414,Z2795,Z2795⟩⟩,⟨⟨Z341,(R (R Z4426 u29 29) u93 93),Z341,Z341⟩,⟨Z1342,Z5342,Z1342,Z1342⟩,⟨(R u107 Z2239 107),Z6636,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2987,Z7598,Z2987,Z2987⟩⟩,⟨⟨Z750,(R Z4932 u76 76),Z750,Z750⟩,⟨(R u23 Z1577 23),(R (R Z5604 u29 29) u93 93),(R u23 Z1577 23),(R u23 Z1577 23)⟩,⟨(R Z2486 u128 128),(R (R Z6945 u64 64) u128 128),(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3237,(R (R Z7790 u64 64) u128 128),Z3237,Z3237⟩⟩,⟨⟨Z1001,(R Z5047 u76 76),Z1001,Z1001⟩,⟨Z1866,(R (R Z5733 u29 29) u93 93),Z1866,Z1866⟩,⟨Z2661,Z7216,Z2661,Z2661⟩,Z3614⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z4076 u76 76),(R Z162 u8 8),(R Z162 u8 8)⟩,⟨(R u23 Z1167 23),(R (R Z5197 u29 29) u93 93),(R u23 Z1167 23),(R u23 Z1167 23)⟩,⟨Z2066,Z6184,Z2066,Z2066⟩,⟨(R Z2839 u87 87),(R Z7432 u88 88),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨(R (R u72 Z404 72) u88 88),(R (R Z4524 u29 29) u93 93),(R (R u72 Z404 72) u88 88),(R (R u72 Z404 72) u88 88)⟩,⟨Z1404,Z5375,Z1404,Z1404⟩,⟨(R u45 Z2300 45),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3035 107),Z7628,(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R (R Z826 u76 76) u78 78),(R (R (R Z4955 u29 29) u76 76) u93 93),(R (R Z826 u76 76) u78 78),(R (R Z826 u76 76) u78 78)⟩,⟨(R Z1621 u93 93),Z5643,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2516 113),(R Z6978 u88 88),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3328,(R (R Z7851 u64 64) u128 128),Z3328,Z3328⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R Z5071 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1890,Z5757,Z1890,Z1890⟩,⟨Z2677,Z7268,Z2677,Z2677⟩,Z3682⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3795,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1106,(R Z5124 u78 78),Z1106,Z1106⟩,⟨Z1975,Z5787,Z1975,Z1975⟩,⟨Z2750,(R Z7326 u16 16),Z2750,Z2750⟩⟩,⟨⟨(R u65 Z232 65),(R Z4172 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1304,(R (R Z5258 u29 29) u93 93),Z1304,Z1304⟩,⟨(R u72 Z2095 72),Z6368,(R u72 Z2095 72),(R u72 Z2095 72)⟩,⟨Z2878,Z7492,Z2878,Z2878⟩⟩,⟨⟨(R u43 Z530 43),Z4588,(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u28 Z1427 28),(R (R Z5457 u29 29) u93 93),(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u45 Z2337 45),(R Z6825 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3137 109),(R (R (R Z7666 u64 64) u88 88) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z927,(R Z4998 u76 76),Z927,Z927⟩,⟨Z1754,Z5665,Z1754,Z1754⟩,⟨(R u113 Z2554 113),(R Z7064 u16 16),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3849,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,(R Z5149 u78 78),Z1131,Z1131⟩,⟨Z1996,Z5976,Z1996,Z1996⟩,⟨Z2776,(R (R (R Z7387 u16 16) u64 64) u128 128),Z2776,Z2776⟩⟩,⟨⟨(R u72 Z285 72),Z4234,(R u72 Z285 72),(R u72 Z285 72)⟩,⟨(R u28 Z1320 28),Z5303,(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u43 Z2222 43),(R Z6484 u88 88),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R Z2970 u42 42),(R Z7573 u88 88),(R Z2970 u42 42),(R Z2970 u42 42)⟩⟩,⟨⟨Z679,(R (R Z4914 u76 76) u78 78),Z679,Z679⟩,⟨Z1538,(R (R Z5587 u29 29) u93 93),Z1538,Z1538⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6919 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3204,Z7728,Z3204,Z3204⟩⟩,⟨⟨Z989,(R Z5016 u76 76),Z989,Z989⟩,⟨(R u107 Z1827 107),(R (R Z5715 u29 29) u93 93),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2617 113),(R Z7175 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3498⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3883,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u23 Z1155 23),(R Z5170 u78 78),(R u23 Z1155 23),(R u23 Z1155 23)⟩,⟨Z2047,(R Z6108 u16 16),Z2047,Z2047⟩,⟨(R u23 Z2807 23),Z7418,(R u23 Z2807 23),(R u23 Z2807 23)⟩⟩,⟨⟨(R u72 Z383 72),Z4457,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨Z1352,Z5353,Z1352,Z1352⟩,⟨(R u43 Z2248 43),Z6660,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u106 Z2991 106),Z7602,(R u106 Z2991 106),(R u106 Z2991 106)⟩⟩,⟨⟨Z756,(R Z4936 u76 76),Z756,Z756⟩,⟨(R u23 Z1581 23),Z5609,(R u23 Z1581 23),(R u23 Z1581 23)⟩,⟨(R u49 Z2496 49),Z6960,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3255,Z7813,Z3255,Z3255⟩⟩,⟨⟨Z1005,(R Z5052 u76 76),Z1005,Z1005⟩,⟨Z1876,(R (R Z5737 u29 29) u93 93),Z1876,Z1876⟩,⟨Z2665,(R Z7227 u88 88),Z2665,Z2665⟩,Z3620⟩⟩,⟨⟨⟨(R Z167 u8 8),(R (R (R Z4080 u29 29) u76 76) u93 93),(R Z167 u8 8),(R Z167 u8 8)⟩,⟨(R u23 Z1205 23),Z5235,(R u23 Z1205 23),(R u23 Z1205 23)⟩,⟨Z2077,(R Z6244 u16 16),Z2077,Z2077⟩,⟨Z2844,Z7442,Z2844,Z2844⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4538 u29 29) u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1410 u92 92),Z5381,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u45 Z2310 45),Z6784,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u107 Z3044 107),(R Z7635 u88 88),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4965 u76 76),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1625,Z5647,Z1625,Z1625⟩,⟨(R u113 Z2521 113),Z6988,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3353⟩,⟨⟨(R (R Z1089 u87 87) u93 93),(R Z5079 u78 78),(R (R Z1089 u87 87) u93 93),(R (R Z1089 u87 87) u93 93)⟩,⟨(R u109 Z1925 109),Z5764,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,(R (R Z7289 u64 64) u128 128),Z2681,Z2681⟩,Z3688⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3811,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1110,(R Z5136 u78 78),Z1110,Z1110⟩,⟨Z1983,Z5819,Z1983,Z1983⟩,⟨Z2759,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z244,(R Z4184 u78 78),Z244,Z244⟩,⟨(R u28 Z1308 28),(R (R Z5263 u29 29) u93 93),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨(R u106 (R Z2202 u105 105) 106),(R Z6404 u88 88),(R u106 (R Z2202 u105 105) 106),(R u106 (R Z2202 u105 105) 106)⟩,⟨(R (R Z2890 u88 88) u128 128),(R Z7506 u88 88),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨(R u107 Z556 107),Z4620,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u28 Z1431 28),(R (R Z5462 u29 29) u93 93),(R u28 Z1431 28),(R u28 Z1431 28)⟩,⟨(R u109 Z2357 109),Z6851,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3158,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3158,Z3158⟩⟩,⟨⟨Z933,(R (R (R Z5002 u29 29) u76 76) u93 93),Z933,Z933⟩,⟨Z1769,Z5686,Z1769,Z1769⟩,⟨(R u113 Z2558 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3460⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1142 u88 88),(R Z5154 u78 78),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z2018,Z6000,Z2018,Z2018⟩,⟨Z2780,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2780,Z2780⟩⟩,⟨⟨Z300,Z4276,Z300,Z300⟩,⟨Z1324,Z5307,Z1324,Z1324⟩,⟨(R u107 Z2227 107),Z6592,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2976,(R (R (R Z7577 u64 64) u88 88) u128 128),Z2976,Z2976⟩⟩,⟨⟨(R Z694 u16 16),(R (R Z4919 u76 76) u78 78),(R Z694 u16 16),(R Z694 u16 16)⟩,⟨Z1558,Z5595,Z1558,Z1558⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R (R Z6931 u16 16) u64 64) u128 128),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨(R Z3208 u128 128),Z7772,(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z993,(R Z5020 u76 76),Z993,Z993⟩,⟨Z1849,(R (R Z5721 u29 29) u93 93),Z1849,Z1849⟩,⟨Z2646,Z7189,Z2646,Z2646⟩,Z3547⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4052 u76 76) u78 78),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1159 23),(R Z5177 u78 78),(R u23 Z1159 23),(R u23 Z1159 23)⟩,⟨Z2051,(R Z6124 u88 88),Z2051,Z2051⟩,⟨Z2819,(R (R Z7422 u64 64) u128 128),Z2819,Z2819⟩⟩,⟨⟨(R u72 Z390 72),(R (R Z4470 u29 29) u93 93),(R u72 Z390 72),(R u72 Z390 72)⟩,⟨(R Z1359 u92 92),(R (R Z5364 u29 29) u93 93),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u43 Z2252 43),Z6692,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u43 Z3005 43),Z7610,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨Z773,(R Z4942 u76 76),Z773,Z773⟩,⟨Z1591,Z5614,Z1591,Z1591⟩,⟨(R u113 Z2508 113),Z6968,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R Z3262 u128 128),(R (R Z7829 u64 64) u128 128),(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩,⟨⟨(R u28 Z1009 28),(R Z5056 u76 76),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨Z1880,(R (R Z5746 u29 29) u93 93),Z1880,Z1880⟩,⟨Z2669,(R Z7236 u88 88),Z2669,Z2669⟩,Z3637⟩⟩,⟨⟨⟨(R u72 Z180 72),(R Z4124 u78 78),(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1214,Z5243,Z1214,Z1214⟩,⟨(R u72 Z2082 72),(R Z6280 u16 16),(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨Z2852,Z7456,Z2852,Z2852⟩⟩,⟨⟨(R Z455 u105 105),(R (R Z4546 u29 29) u93 93),(R Z455 u105 105),(R Z455 u105 105)⟩,⟨(R u28 Z1415 28),Z5412,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u109 Z2315 109),Z6801,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u28 Z3067 28),(R Z7652 u88 88),(R u28 Z3067 28),(R u28 Z3067 28)⟩⟩,⟨⟨Z883,(R Z4982 u76 76),Z883,Z883⟩,⟨(R (R Z1649 u16 16) u64 64),Z5652,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),Z7007,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3375⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (R (R Z5091 u29 29) u78 78) u93 93),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1943,Z5769,Z1943,Z1943⟩,⟨(R u113 Z2712 113),(R (R Z7295 u16 16) u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3735⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33285 ok33285)
