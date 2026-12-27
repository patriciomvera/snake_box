import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1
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
private def s32030 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3326245) (lf 8707718987882426777656) (lf 57349)) (node (lf 87421577519247) (lf 756688303771942936) (lf 87421577519247) (lf 87421577519247)) (node (lf 57729796874309) (lf 7600977398250670227520) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892547) (lf 97865930522636) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325703) (lf 3162467) (lf 92919001325703) (lf 92919001325703)) (node (lf 26940786647049) (lf 123151745237020) (lf 26940786647049) (lf 26940786647049)) (node (lf 100949364644900102929465414) (lf 9372026969911710318676) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16846282987) (lf 7674647256766074994708) (lf 16846282987) (lf 16846282987))) (node (node (lf 9731956871) (lf 1597498) (lf 9731956871) (lf 9731956871)) (node (lf 62125695672361) (lf 8265069173412979130398) (lf 62125695672361) (lf 62125695672361)) (node (lf 679955) (lf 1004403883382341674) (lf 679955) (lf 679955)) (node (lf 62129856913457) (lf 1099009161700474990) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 1677910035) (lf 756683905725431824) (lf 1677910035) (lf 1677910035)) (node (lf 16913006764) (lf 9371900847131911159852) (lf 16913006764) (lf 16913006764)) (node (lf 1007643) (lf 747672308155727880) (lf 1007643) (lf 1007643)) (node (lf 16980599021) (lf 6789203553321033809962) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 1597587) (lf 3309875) (lf 127556503011396) (lf 1597587)) (node (lf 864779649745617040) (lf 864774695634288664) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 128107132035209) (lf 9298239982621621616704) (lf 128107132035209) (lf 128107132035209)) (node (lf 7852564549) (lf 765699907113009166) (lf 7852564549) (lf 7852564549))) (node (node (lf 1006739467) (lf 3375473) (lf 1006739467) (lf 1006739467)) (node (lf 128105521160357) (lf 1008918473160097820) (lf 128105521160357) (lf 128105521160357)) (node (lf 44535523156041) (lf 14966390792) (lf 44535523156041) (lf 44535523156041)) (node (lf 110016382146554406048989228) (lf 129752305074196) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 44531361898505) (lf 14227767331) (lf 44531361898505) (lf 44531361898505)) (node (lf 133052920774802) (lf 927833887449972776) (lf 133052920774802) (lf 133052920774802)) (node (lf 9003002018649834406036) (lf 1098994319501459506) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 132506990739664) (lf 828752495148138532) (lf 132506990739664) (lf 132506990739664))) (node (node (lf 10330573011789929414664) (lf 1134986279256539152) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 17114325151) (lf 13690830900) (lf 17114325151) (lf 17114325151)) (node (lf 6510321749) (lf 114358336749576) (lf 6510321749) (lf 6510321749)) (node (lf 1148555359906676926) (lf 127554758180906) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 13221568645) (lf 3227973) (lf 13221568645) (lf 13221568645)) (node (lf 24741763391493) (lf 9372026936926361485336) (lf 24741763391493) (lf 24741763391493)) (node (lf 8634004080183119200394) (lf 131954818023496) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040927463) (lf 765699907515662356) (lf 16040927463) (lf 16040927463))) (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 24741897609229) (lf 17046683676) (lf 24741897609229) (lf 24741897609229)) (node (lf 62128917192777) (lf 14966423564) (lf 62128917192777) (lf 62128917192777)) (node (lf 8855504637150434525356) (lf 828755800662409258) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 114908697043081) (lf 17047249022) (lf 114908697043081) (lf 114908697043081)) (node (lf 12819308695) (lf 9371846801737359360040) (lf 12819308695) (lf 12819308695)) (node (lf 1827033) (lf 15973638254) (lf 1827033) (lf 1827033)) (node (lf 13724936101521842143284) (lf 8560118002699601379364) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 119309428007049) (lf 8855355968876922372112) (lf 119309428007049) (lf 119309428007049)) (node (lf 1663171) (lf 17046683700) (lf 1663171) (lf 1663171)) (node (lf 794719) (lf 738678309214519308) (lf 794719) (lf 794719)) (node (lf 3195149) (lf 882809985133166640) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1122313) (lf 3391829) (lf 1122313) (lf 1122313)) (node (lf 11342766215) (lf 1008898681950502940) (lf 11342766215) (lf 11342766215)) (node (lf 130305886871693) (lf 8855392031758801862734) (lf 130305886871693) (lf 130305886871693)) (node (lf 132506789404841) (lf 91269397528596) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 112711552835717) (lf 1335324) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062944631225090188) (lf 1134993975837884446) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 114912724066449) (lf 1826976) (lf 114912724066449) (lf 114912724066449)) (node (lf 140203907735759) (lf 11946688562) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1220629) (lf 927820693310242832) (lf 1220629) (lf 1220629)) (node (lf 12953526441) (lf 1008900880973856812) (lf 12953526441) (lf 12953526441)) (node (lf 5973385241) (lf 6567707497755597504520) (lf 5973385241) (lf 5973385241)) (node (lf 2056315) (lf 828753594659766310) (lf 2056315) (lf 2056315))) (node (node (lf 86871821664394) (lf 756688302966538264) (lf 86871821664394) (lf 86871821664394)) (node (lf 7822338331541218279556) (lf 13825065018) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 8302034753247350751392) (lf 765688905688498188) (lf 8302034753247350751392) (lf 8302034753247350751392)) (node (lf 3391773) (lf 15972810800) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 1106053) (lf 3309863) (lf 9002947957855609290808) (lf 1106053)) (node (lf 8191210140627843072142) (lf 92369177608216) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 99135164195684672269221896) (lf 9298077853035035983936) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925283) (lf 101164465455116) (lf 1925283) (lf 1925283))) (node (node (lf 110511187370117) (lf 3178857) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 918839882200645660) (lf 57727112224777) (lf 57727112224777)) (node (lf 100949364644899552838074382) (lf 131956428636256) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 15772246187) (lf 7674674278363839266836) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 12886237248) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 116558836432926) (lf 35737416572945) (lf 35737416572945)) (node (lf 1728659) (lf 14966669354) (lf 1728659) (lf 1728659)) (node (lf 62129722499121) (lf 6789149506826970382372) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10671562903) (lf 774698304637599760) (lf 10671562903) (lf 10671562903)) (node (lf 69823350956063) (lf 131952938975276) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056413) (lf 6567806576947399835656) (lf 2056413) (lf 2056413)) (node (lf 1139548161054703836) (lf 8707664936990316838954) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1409359877) (lf 3506491) (lf 129756331606096) (lf 1409359877)) (node (lf 8265006124671624741008) (lf 9371810764144247308312) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 8560226109437932765320) (lf 8265060189303468556360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638241477) (lf 90169483231246) (lf 15638241477) (lf 15638241477))) (node (node (lf 10403029131) (lf 3195253) (lf 10403029131) (lf 10403029131)) (node (lf 1044936279962468516) (lf 1080977167783411740) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 53331750412361) (lf 950349690724188172) (lf 53331750412361) (lf 53331750412361)) (node (lf 139104396091627) (lf 90170691289124) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 44533509398537) (lf 1144030862041055267) (lf 44533509398537) (lf 44533509398537)) (node (lf 29140480991253) (lf 11274715176) (lf 29140480991253) (lf 29140480991253)) (node (lf 778329) (lf 1098994319904112696) (lf 778329) (lf 778329)) (node (lf 16846332147) (lf 1044925280483147812) (lf 16846332147) (lf 16846332147))) (node (node (lf 88520954929301) (lf 8265006115321614434320) (lf 88520954929301) (lf 88520954929301)) (node (lf 175926223028280) (lf 13825065012) (lf 175926223028280) (lf 175926223028280)) (node (lf 6241820749) (lf 78074720927756) (lf 6241820749) (lf 6241820749)) (node (lf 3187075) (lf 828760191729549360) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 11074183301) (lf 11074183301)) (node (lf 95119098552453) (lf 774706000279355420) (lf 95119098552453) (lf 95119098552453)) (node (lf 42336231399437) (lf 8855365009061525962828) (lf 42336231399437) (lf 42336231399437)) (node (lf 16040911047) (lf 1098966279941685268) (lf 16040911047) (lf 16040911047))) (node (node (lf 80999653353768227677749252) (lf 3473791) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 59926672416805) (lf 7084306415907579953182) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912858317001) (lf 14966489108) (lf 114912858317001) (lf 114912858317001)) (node (lf 1957999) (lf 1098971778305130538) (lf 1957999) (lf 1957999))) (node (node (lf 936828446616682632) (lf 684626311687372816) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 855785096216887446) (lf 8265096200508301541416) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 2023635) (lf 720652915320127496) (lf 2023635) (lf 2023635)) (node (lf 138554908754132) (lf 101166076067876) (lf 138554908754132) (lf 138554908754132))) (node (node (lf 7969822186296669536392) (lf 8855364976076177129488) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 97926681079912863791333380) (lf 927847081589604410) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1843423) (lf 1098966279404814348) (lf 1843423) (lf 1843423)) (node (lf 3293455) (lf 13153894448) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666230281) (lf 3359067) (lf 22541666230281) (lf 22541666230281)) (node (lf 1892519) (lf 94561490010140) (lf 1892519) (lf 1892519)) (node (lf 121510062301325) (lf 123159127523406) (lf 121510062301325) (lf 121510062301325)) (node (lf 132506789159081) (lf 7010528441314304147476) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 918828891447050372) (lf 13087522846) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819193999) (lf 1144001175226892318) (lf 12819193999) (lf 12819193999)) (node (lf 132506252353737) (lf 950357388916310052) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 1071964474192019524) (lf 17114718443) (lf 17114718443))) (node (node (lf 46731190542357) (lf 1134986279256293392) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565532782744) (lf 900814488306401324) (lf 105565532782744) (lf 105565532782744)) (node (lf 15101272277) (lf 81372987424776) (lf 15101272277) (lf 15101272277)) (node (lf 8523833403) (lf 8560118003799113007142) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873654468620) (lf 954846689523630104) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 1630279) (lf 14227767354) (lf 1630279) (lf 1630279)) (node (lf 843877) (lf 8707628891700623392780) (lf 843877) (lf 843877)) (node (lf 3522845) (lf 8707691962986127622194) (lf 3522845) (lf 3522845))))) (node (node (node (node (lf 1597573) (lf 3244331) (lf 129754720993336) (lf 1597573)) (node (lf 123705863954585) (lf 94568200896536) (lf 123705863954585) (lf 123705863954585)) (node (lf 110514274869385) (lf 8855365002464456196160) (lf 110514274869385) (lf 110514274869385)) (node (lf 1876069) (lf 107761535320076) (lf 1876069) (lf 1876069))) (node (node (lf 110512261243017) (lf 3342697) (lf 110512261243017) (lf 110512261243017)) (node (lf 57728185999369) (lf 1080969471201902620) (lf 57728185999369) (lf 57728185999369)) (node (lf 131405532717199) (lf 138554572243056) (lf 131405532717199) (lf 131405532717199)) (node (lf 68726792478797) (lf 8707718968091217477652) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 13892706439) (lf 13422362659) (lf 13892706439) (lf 13892706439)) (node (lf 11215908654132547092496) (lf 131951999451166) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 102762089264516544363790356) (lf 122608297689136) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488242360368) (lf 765702099828031524) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 1237139) (lf 918813493921480720) (lf 1237139) (lf 1237139)) (node (lf 12953575583) (lf 475188) (lf 12953575583) (lf 12953575583)) (node (lf 1728715) (lf 882780298319101960) (lf 1728715) (lf 1728715)) (node (lf 14093884496544902398014) (lf 8707691958588081111082) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 2483134469) (lf 3408193) (lf 130857453863016) (lf 2483134469)) (node (lf 352291) (lf 113259898847256) (lf 352291) (lf 352291)) (node (lf 1663051) (lf 8855365006862502707272) (lf 1663051) (lf 1663051)) (node (lf 15906676901) (lf 97866064740366) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476787339) (lf 3187075) (lf 11476787339) (lf 11476787339)) (node (lf 1400875) (lf 14227767324) (lf 1400875) (lf 1400875)) (node (lf 53331750412305) (lf 950363984375562252) (lf 53331750412305) (lf 53331750412305)) (node (lf 132507057823949) (lf 1062939682751217700) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 10035389090457605734408) (lf 15033172035) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 64325255864357) (lf 1134999473396072488) (lf 64325255864357) (lf 64325255864357)) (node (lf 680007) (lf 12751364158) (lf 680007) (lf 680007)) (node (lf 9224480056519836713138) (lf 6789203550022498926628) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 101715631349909) (lf 7527172381168909221904) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953575609) (lf 14227767348) (lf 12953575609) (lf 12953575609)) (node (lf 6241755165) (lf 666609713886167052) (lf 6241755165) (lf 6241755165)) (node (lf 3318163) (lf 11945787440) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1006706695) (lf 3457357) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 1008893184392282140) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 59928820162573) (lf 9298113888429124780108) (lf 59928820162573) (lf 59928820162573)) (node (lf 9076870068535266164902) (lf 6567779561946705330196) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017453136196747268) (lf 10939924496) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 130303739125925) (lf 774706000816341022) (lf 130303739125925) (lf 130303739125925)) (node (lf 123709085573321) (lf 14966587440) (lf 123709085573321) (lf 123709085573321)) (node (lf 69826438324303) (lf 104464342564912) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1204243) (lf 9371630615761105649680) (lf 1204243) (lf 1204243)) (node (lf 1107989974287171734) (lf 123156577386536) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 1826967) (lf 7010393326728413020168) (lf 1826967) (lf 1826967)) (node (lf 2023543) (lf 104464611000356) (lf 2023543) (lf 2023543))) (node (node (lf 2080612379) (lf 116557896908816) (lf 2080612379) (lf 2080612379)) (node (lf 125907840344261) (lf 1135012667535654970) (lf 125907840344261) (lf 125907840344261)) (node (lf 1843297) (lf 6567779557548658819084) (lf 1843297) (lf 1843297)) (node (lf 3522833) (lf 1098992666072973360) (lf 3522833) (lf 3522833)))) (node (node (node (lf 79791760533807327459983364) (lf 3318163) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 22542605918217) (lf 1144008871808172060) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854109071898132676) (lf 138552290541646) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080992019110232232) (lf 801722100888240148) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 43432789811215) (lf 116561319460916) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040583311) (lf 8265042151815214858270) (lf 16040583311) (lf 16040583311)) (node (lf 8855446076609906966728) (lf 1004407181514620964) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040911055) (lf 1071971071261786192) (lf 16040911055) (lf 16040911055))) (node (node (lf 117108257235091) (lf 7084261372214724771856) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957909018) (lf 11543199788) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 15101272217) (lf 1071944681372106760) (lf 15101272217) (lf 15101272217)) (node (lf 17114816755) (lf 127554489745446) (lf 17114816755) (lf 17114816755))) (node (node (lf 10551960965571011592206) (lf 6198817661073102192664) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893181639) (lf 1144037459110920250) (lf 13893181639) (lf 13893181639)) (node (lf 106994141370981130044981282) (lf 828739301008605196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 3473695) (lf 9002866889763781591090) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1204363) (lf 3211569) (lf 129755123646526) (lf 1204363)) (node (lf 106113677861009) (lf 1008889885857579032) (lf 106113677861009) (lf 106113677861009)) (node (lf 128107132035269) (lf 116561118134336) (lf 128107132035269) (lf 128107132035269)) (node (lf 7047258149) (lf 129751768203276) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793297612932) (lf 3309933) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 1008916274136809500) (lf 101716168335497) (lf 101716168335497)) (node (lf 8781650092566125297806) (lf 1004392885984198664) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 62129722466349) (lf 9002947938064399990804) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9346855575561) (lf 13691805772) (lf 9346855575561) (lf 9346855575561)) (node (lf 91882494649641645356941328) (lf 9372080983420424912926) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 134705007206597) (lf 1728560) (lf 134705007206597) (lf 134705007206597)) (node (lf 132507124990184) (lf 8707628904894762926116) (lf 132507124990184) (lf 132507124990184))) (node (node (lf 1253401) (lf 1143993478645448720) (lf 1253401) (lf 1253401)) (node (lf 140200686117023) (lf 13422362676) (lf 140200686117023) (lf 140200686117023)) (node (lf 1663131) (lf 97865662087176) (lf 1663131) (lf 1663131)) (node (lf 140204578889967) (lf 9002866885365735079978) (lf 140204578889967) (lf 140204578889967)))) (node (node (node (lf 4630814725) (lf 3522881) (lf 4630814725) (lf 4630814725)) (node (lf 1400995) (lf 9298113859841822457880) (lf 1400995) (lf 1400995)) (node (lf 13893214411) (lf 116561655005256) (lf 13893214411) (lf 13893214411)) (node (lf 1892455) (lf 127552879132686) (lf 1892455) (lf 1892455))) (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 1417261) (lf 1144037459110920220) (lf 1417261) (lf 1417261)) (node (lf 44535388905489) (lf 1062926485121818636) (lf 44535388905489) (lf 44535388905489)) (node (lf 139104127590605) (lf 91270202916902) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 88520417992841) (lf 16912769148) (lf 88520417992841) (lf 88520417992841)) (node (lf 12416606375) (lf 8855301938875533361192) (lf 12416606375) (lf 12416606375)) (node (lf 974919) (lf 1062963868517163088) (lf 974919) (lf 974919)) (node (lf 68727329169461) (lf 9002812838871671652388) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 119309428007061) (lf 109960827043856) (lf 119309428007061) (lf 119309428007061)) (node (lf 1597507) (lf 1144037459110920244) (lf 1597507) (lf 1597507)) (node (lf 16980386013) (lf 7231790286609372577804) (lf 16980386013) (lf 16980386013)) (node (lf 3178761) (lf 1044936275599491120) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11208302727) (lf 3440975) (lf 11208302727) (lf 11208302727)) (node (lf 1324114368224616482) (lf 92362466721820) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 100344827939109294114947084) (lf 131955086458956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 108807456308923179341512744) (lf 8707601874500905631764) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 112711552835723) (lf 954852741401444376) (lf 112711552835723) (lf 112711552835723)) (node (lf 11611185293) (lf 9371720695450234617886) (lf 11611185293) (lf 11611185293)) (node (lf 123709085573265) (lf 129757338665068) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507192090831) (lf 129753110380592) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12013707411) (lf 79168729743376) (lf 12013707411) (lf 12013707411)) (node (lf 35737953542169) (lf 138549740404776) (lf 35737953542169) (lf 35737953542169)) (node (lf 9076798002143725928598) (lf 78074452492296) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 2023667) (lf 9003074047650059616292) (lf 2023667) (lf 2023667))) (node (node (lf 2080595979) (lf 9298239956233342550032) (lf 2080595979) (lf 2080595979)) (node (lf 125908377247941) (lf 13422362682) (lf 125908377247941) (lf 125908377247941)) (node (lf 1585320401457348688) (lf 9002749775282748817420) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3408153) (lf 15570108464) (lf 3408153) (lf 3408153)))) (node (node (node (lf 79791760605869320014209028) (lf 3473761) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128487) (lf 426012) (lf 57727649128487) (lf 57727649128487)) (node (lf 8707854107422429315212) (lf 9298167936022699835476) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7315742763) (lf 1098959680723877908) (lf 7315742763) (lf 7315742763))) (node (node (lf 87420906365067) (lf 123158389325882) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635782286) (lf 8265060166213724373022) (lf 130854635782286) (lf 130854635782286)) (node (lf 8855446076609906933904) (lf 14161313828) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 62129856946281) (lf 15570567272) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 116558434312338) (lf 8264852992934283558928) (lf 116558434312338) (lf 116558434312338)) (node (lf 1573036) (lf 112161729380396) (lf 1573036) (lf 1573036)) (node (lf 1007709) (lf 7010501413119470108680) (lf 1007709) (lf 1007709)) (node (lf 1711436586065756252) (lf 855777391849898026) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 86441664369572064459407374) (lf 7822131139562495524888) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 13893165191) (lf 17046683706) (lf 13893165191) (lf 13893165191)) (node (lf 1876163) (lf 9395634188) (lf 1876163) (lf 1876163)) (node (lf 3195173) (lf 9003074055346641010738) (lf 3195173) (lf 3195173)))))) (node (node (node (node (node (lf 90117) (lf 3162407) (lf 9002866893062316474424) (lf 90117)) (node (lf 8191075032088930599054) (lf 756688304174596120) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 44535120437257) (lf 8265060184905422045248) (lf 44535120437257) (lf 44535120437257)) (node (lf 1892515) (lf 7010591487311040937996) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370119) (lf 3195235) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128485) (lf 131948912001052) (lf 57727649128485) (lf 57727649128485)) (node (lf 100948774286038799349235726) (lf 138552693194836) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16040943819) (lf 8707664924895688933396) (lf 16040943819) (lf 16040943819))) (node (node (lf 113809185431687) (lf 954868685058244672) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605713) (lf 113260301500446) (lf 35737416605713) (lf 35737416605713)) (node (lf 1745107) (lf 1004407181917274154) (lf 1745107) (lf 1745107)) (node (lf 62129856716849) (lf 15973220462) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 2080579607) (lf 8855193839290336739344) (lf 2080579607) (lf 2080579607)) (node (lf 1564735) (lf 8855446056262632734764) (lf 1564735) (lf 1564735)) (node (lf 104576584825608356753915930) (lf 8560036922513145774088) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 16980549869) (lf 7010564482205951082538) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 7158066364012550996100) (lf 3178809) (lf 129755526299716) (lf 7158066364012550996100)) (node (lf 1008894837821472912) (lf 1008889885857628184) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 128107668906121) (lf 138551351017536) (lf 128107668906121) (lf 128107668906121)) (node (lf 6778560549) (lf 87970460073998) (lf 6778560549) (lf 6778560549))) (node (node (lf 2885787659) (lf 3408241) (lf 2885787659) (lf 2885787659)) (node (lf 128104447385737) (lf 13690830876) (lf 128104447385737) (lf 128104447385737)) (node (lf 53331750412365) (lf 666609716234977292) (lf 53331750412365) (lf 53331750412365)) (node (lf 110016824881924623630434348) (lf 130851816718356) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 26939175837705) (lf 14228414548) (lf 26939175837705) (lf 26939175837705)) (node (lf 31339638579237) (lf 954855485616848936) (lf 31339638579237) (lf 31339638579237)) (node (lf 9002984002601856041108) (lf 14161428530) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 7852679219) (lf 855774093315014692) (lf 7852679219) (lf 7852679219))) (node (node (lf 10330573028832560988180) (lf 7379562399781945344016) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 1581121) (lf 1135019264605519924) (lf 1581121) (lf 1581121)) (node (lf 6510321741) (lf 129751499767816) (lf 6510321741) (lf 6510321741)) (node (lf 1148553160883421374) (lf 9003074050948594499626) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 10000375941) (lf 3260741) (lf 10000375941) (lf 10000375941)) (node (lf 88253503491431971867082756) (lf 138548666662936) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1679437) (lf 9298239987019668127816) (lf 1679437) (lf 1679437)) (node (lf 16577798375) (lf 87970862727188) (lf 16577798375) (lf 16577798375))) (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 59926403964965) (lf 1144052852273938460) (lf 59926403964965) (lf 59926403964965)) (node (lf 53331750363153) (lf 950349691261059092) (lf 53331750363153) (lf 53331750363153)) (node (lf 9298240007368015970476) (lf 882798996190953514) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 114909770817677) (lf 1144052856904466556) (lf 114909770817677) (lf 114909770817677)) (node (lf 16577405095) (lf 112161460944936) (lf 16577405095) (lf 16577405095)) (node (lf 1777863) (lf 15973736558) (lf 1777863) (lf 1777863)) (node (lf 139104664576213) (lf 8707691955289546227748) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 6789122479188201341064) (lf 112159850332176) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1613893) (lf 1144052852273938484) (lf 1613893) (lf 1613893)) (node (lf 778319) (lf 765699906978791436) (lf 778319) (lf 778319)) (node (lf 3244301) (lf 1062953972912341040) (lf 3244301) (lf 3244301)))) (node (node (node (lf 13745036271623) (lf 3424597) (lf 13745036271623) (lf 13745036271623)) (node (lf 11342766215) (lf 1080956277062172700) (lf 11342766215) (lf 11342766215)) (node (lf 121510062301381) (lf 116562057658446) (lf 121510062301381) (lf 121510062301381)) (node (lf 128108608430249) (lf 765693303735009300) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 774698310208405636) (lf 548892) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12819194023) (lf 954849988058759198) (lf 12819194023) (lf 12819194023)) (node (lf 132506252353741) (lf 1004396186398179364) (lf 132506252353741) (lf 132506252353741)) (node (lf 17114734831) (lf 1044936279357980728) (lf 17114734831) (lf 17114734831))) (node (node (lf 15944596496403) (lf 1008885487810871312) (lf 15944596496403) (lf 15944596496403)) (node (lf 12953526425) (lf 11543150636) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 7010429355525432049672) (lf 6510288969) (lf 6510288969)) (node (lf 8523849851) (lf 1044926379994775590) (lf 8523849851) (lf 8523849851))) (node (node (lf 1279038238836817932) (lf 83566373601304) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8412634141899923931268) (lf 1135020364117164090) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1013431976714764448) (lf 6567806579146423091212) (lf 1013431976714764448) (lf 1013431976714764448)) (node (lf 3440925) (lf 16375513136) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 1138821) (lf 3326247) (lf 114361557975096) (lf 1138821)) (node (lf 8191210140077751713934) (lf 9371702677753190219800) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 99135754527523827993837576) (lf 9371864829330008408128) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 1990851) (lf 8707718963693170966540) (lf 1990851) (lf 1990851))) (node (node (lf 92919001391241) (lf 3211625) (lf 92919001391241) (lf 92919001391241)) (node (lf 31339370061833) (lf 927847081589604380) (lf 31339370061833) (lf 31339370061833)) (node (lf 131405666967751) (lf 9298240000213807661152) (lf 131405666967751) (lf 131405666967751)) (node (lf 9224444023324234301610) (lf 8707691946493453205524) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 10671480971) (lf 12885450816) (lf 10671480971) (lf 10671480971)) (node (lf 62126769446953) (lf 9298113863140357341214) (lf 62126769446953) (lf 62126769446953)) (node (lf 1744981) (lf 122607492284464) (lf 1744981) (lf 1744981)) (node (lf 62129454063665) (lf 7010510435711887654948) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10268893319) (lf 94567664025616) (lf 10268893319) (lf 10268893319)) (node (lf 69823216705567) (lf 138550008840236) (lf 69823216705567) (lf 69823216705567)) (node (lf 1810587) (lf 6789167505832317108232) (lf 1810587) (lf 1810587)) (node (lf 2089087) (lf 9002812842170206535722) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483101701) (lf 3211583) (lf 130855843250256) (lf 2483101701)) (node (lf 1008911880453030032) (lf 8265042148516679974936) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 8560262138234951729288) (lf 8855355999663247949896) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241445) (lf 91268994875406) (lf 15638241445) (lf 15638241445))) (node (node (lf 11476770955) (lf 3277173) (lf 11476770955) (lf 11476770955)) (node (lf 1044928033423917192) (lf 13825064988) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 62127843434569) (lf 1004392886252634124) (lf 62127843434569) (lf 62127843434569)) (node (lf 139104127639757) (lf 828752502127525924) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 10035389073414974177288) (lf 1144030862041055299) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 64324987412517) (lf 864783491727310888) (lf 64324987412517) (lf 64324987412517)) (node (lf 729159) (lf 14161477688) (lf 729159) (lf 729159)) (node (lf 16443662515) (lf 1062939679261065252) (lf 16443662515) (lf 16443662515))) (node (node (lf 101715631349911) (lf 8855301925681393827856) (lf 101715631349911) (lf 101715631349911)) (node (lf 175926223028272) (lf 1135020364117164084) (lf 175926223028272) (lf 175926223028272)) (node (lf 8389369941) (lf 720657313635139596) (lf 8389369941) (lf 8389369941)) (node (lf 3227907) (lf 855781789896425520) (lf 3227907) (lf 3227907)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 13221666949) (lf 13221666949)) (node (lf 125905692598437) (lf 86864908501020) (lf 125905692598437) (lf 125905692598437)) (node (lf 59928551710733) (lf 113263388508236) (lf 59928551710733) (lf 59928551710733)) (node (lf 16040911015) (lf 10738630676) (lf 16040911015) (lf 16040911015))) (node (node (lf 81000833945388945089052676) (lf 3506559) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 59926672416781) (lf 8264898036627138740254) (lf 59926672416781) (lf 59926672416781)) (node (lf 123709085573325) (lf 116009483894820) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129856929871) (lf 11409817642) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 936836693155233932) (lf 684626312090026000) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 1107989974287270054) (lf 116559507521576) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 1728663) (lf 6051162634893771505672) (lf 1728663) (lf 1728663)) (node (lf 134706416615636) (lf 8560145024297365651492) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 7969822190145161576584) (lf 113259361976336) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 97926681115941660810297348) (lf 954868679756480570) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1827023) (lf 10738565132) (lf 1827023) (lf 1827023)) (node (lf 3375377) (lf 1044949469739221040) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852274697) (lf 3391835) (lf 40133852274697) (lf 40133852274697)) (node (lf 1384489) (lf 94561892663324) (lf 1384489) (lf 1384489)) (node (lf 121509793800333) (lf 9298167932724164952142) (lf 121509793800333) (lf 121509793800333)) (node (lf 1080992019110461640) (lf 8707628896098669903892) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 918828891648401540) (lf 13087604776) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 16040583339) (lf 7527136360068471586846) (lf 16040583339) (lf 16040583339)) (node (lf 123709085524113) (lf 950360687451242532) (lf 123709085524113) (lf 123709085524113)) (node (lf 16040943823) (lf 13154648132) (lf 16040943823) (lf 16040943823))) (node (node (lf 46732801155093) (lf 1143993478645252112) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576115755) (lf 918828887084318764) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 765699906710355976) (lf 14564368585) (lf 14564368585)) (node (lf 17114833147) (lf 101166210285606) (lf 17114833147) (lf 17114833147))) (node (node (lf 10478164980977407000588) (lf 1008889885857382424) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 5302198343) (lf 1135023662652096570) (lf 5302198343) (lf 5302198343)) (node (lf 876645) (lf 9002776796880513089548) (lf 876645) (lf 876645)) (node (lf 3359007) (lf 9002839868166017318962) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1138823) (lf 3309867) (lf 130854232637496) (lf 1138823)) (node (lf 106113677910161) (lf 9371720692151699734552) (lf 106113677910161) (lf 106113677910161)) (node (lf 128107132035271) (lf 113262583201856) (lf 128107132035271) (lf 128107132035271)) (node (lf 7315726437) (lf 114358605185036) (lf 7315726437) (lf 7315726437))) (node (node (lf 6198790635083801870468) (lf 3178861) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 12885426204) (lf 101716168335525) (lf 101716168335525)) (node (lf 131405532684431) (lf 139654083887216) (lf 131405532684431) (lf 131405532684431)) (node (lf 62129722662989) (lf 9002866873271107174420) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 13892837519) (lf 13423108168) (lf 13892837519) (lf 13892837519)) (node (lf 11216124835161333661736) (lf 9298239963929923944478) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 102762974726248130400632852) (lf 114354779979824) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 6567806592340562624548) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 10671546503) (lf 927820693310439440) (lf 10671546503) (lf 10671546503)) (node (lf 17114341567) (lf 138546787074100) (lf 17114341567) (lf 17114341567)) (node (lf 2056403) (lf 1044909887320358920) (lf 2056403) (lf 2056403)) (node (lf 14093884496544365527102) (lf 9002839863767970807850) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630618117) (lf 3440961) (lf 134155988795496) (lf 4630618117)) (node (lf 417827) (lf 9298086838244058185752) (lf 417827) (lf 417827)) (node (lf 5302231115) (lf 113263120072776) (lf 5302231115) (lf 5302231115)) (node (lf 16443547845) (lf 9002839848374808018958) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624270987) (lf 3219847) (lf 13624270987) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 1080987063388209180) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 62127843434513) (lf 1004407179904008204) (lf 62127843434513) (lf 62127843434513)) (node (lf 139104396091597) (lf 1098968479770247204) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 79724190736521) (lf 15033983072) (lf 79724190736521) (lf 79724190736521)) (node (lf 64325255864341) (lf 1144006672785031208) (lf 64325255864341) (lf 64325255864341)) (node (lf 974931) (lf 14161526846) (lf 974931) (lf 974931)) (node (lf 2007157) (lf 7010564478907416199204) (lf 2007157) (lf 2007157))) (node (node (lf 119307817394325) (lf 7600959357463881646096) (lf 119307817394325) (lf 119307817394325)) (node (lf 12953575585) (lf 1135023662652096564) (lf 12953575585) (lf 12953575585)) (node (lf 8389369885) (lf 6567707499954620760076) (lf 8389369885) (lf 8389369885)) (node (lf 3326211) (lf 855785088431358000) (lf 3326211) (lf 3326211)))) (node (node (node (lf 2617319431) (lf 3490125) (lf 2617319431) (lf 2617319431)) (node (lf 1026913085091496068) (lf 1080950779503951900) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 59928551661581) (lf 8855446073854818779212) (lf 59928551661581) (lf 59928551661581)) (node (lf 1908841) (lf 6789140490831622602772) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136398098436) (lf 13087408144) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 11611234445) (lf 774706001218994206) (lf 11611234445) (lf 11611234445)) (node (lf 132505178595529) (lf 101165807853624) (lf 132505178595529) (lf 132505178595529)) (node (lf 69826438291535) (lf 107762877497392) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 3422724115) (lf 711647907975233552) (lf 3422724115) (lf 3422724115)) (node (lf 1107989973884518550) (lf 9371954888128416448552) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 2023623) (lf 8707493781512778776584) (lf 2023623) (lf 2023623)) (node (lf 8523800691) (lf 107763145932836) (lf 8523800691) (lf 8523800691))) (node (node (lf 1946378259) (lf 8855446040869469945872) (lf 1946378259) (lf 1946378259)) (node (lf 112713432342661) (lf 1144019866924613690) (lf 112713432342661) (lf 112713432342661)) (node (lf 12986944728738600517712) (lf 6789140486433576091660) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3277077) (lf 13959299120) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605864921497911300) (lf 3375457) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57727112241189) (lf 3892740124) (lf 57727112241189) (lf 57727112241189)) (node (lf 8117504253868195217548) (lf 139651802185806) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1080992018976014504) (lf 828743699055116308) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 43432789794827) (lf 1335348) (lf 43432789794827) (lf 43432789794827)) (node (lf 104465014505614) (lf 8855337962174994251806) (lf 104465014505614) (lf 104465014505614)) (node (lf 8265082710607389065360) (lf 1062965521542905892) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 17114718415) (lf 13959954512) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 7379409277394614468624) (lf 117108257235077) (lf 117108257235077)) (node (lf 11585104751532957843482) (lf 105564659515436) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 14564270233) (lf 10738532360) (lf 14564270233) (lf 14564270233)) (node (lf 17114816747) (lf 129753513033766) (lf 17114816747) (lf 17114816747))) (node (node (lf 10551960982613777399830) (lf 6346391613663047041048) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 15503794375) (lf 16107044922) (lf 15503794375) (lf 15503794375)) (node (lf 1892581) (lf 855760899175481356) (lf 1892581) (lf 1892581)) (node (lf 3490079) (lf 104465550524466) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 1335435) (lf 3244337) (lf 130854635290686) (lf 1335435)) (node (lf 123705863905425) (lf 1080947480969248792) (lf 123705863905425) (lf 123705863905425)) (node (lf 114912455598217) (lf 8855446067257749012544) (lf 114912455598217) (lf 114912455598217)) (node (lf 7852630117) (lf 130851279847436) (lf 7852630117) (lf 7852630117))) (node (node (lf 7379454317793767399558) (lf 3342701) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 13422362652) (lf 128105521160359) (lf 128105521160359)) (node (lf 8781650092566125265038) (lf 122604673695752) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68726792429645) (lf 114359142055956) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 26939175854093) (lf 13825761358) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 94569274638376) (lf 1466419) (lf 1466419)) (node (lf 134704470204565) (lf 1826864) (lf 134704470204565) (lf 134704470204565)) (node (lf 1085498367919587536) (lf 9002776810074652622884) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 31337759301641) (lf 864770297587777552) (lf 31337759301641) (lf 31337759301641)) (node (lf 1564831) (lf 1144024264971190324) (lf 1564831) (lf 1564831)) (node (lf 2056347) (lf 101164197019656) (lf 2056347) (lf 2056347)) (node (lf 140204578824383) (lf 104465013653546) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 9463472261) (lf 3547567) (lf 9463472261) (lf 9463472261)) (node (lf 1466531) (lf 9371900836136794882072) (lf 1466531) (lf 1466531)) (node (lf 15772262603) (lf 9371900862525073948744) (lf 15772262603) (lf 15772262603)) (node (lf 7449944167) (lf 129751902421006) (lf 7449944167) (lf 7449944167))) (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 26941055131685) (lf 16107044892) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1098994316951322636) (lf 62128917192781) (lf 62128917192781)) (node (lf 139104127590573) (lf 11141382182) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 114908697059465) (lf 16913031292) (lf 114908697059465) (lf 114908697059465)) (node (lf 12416606359) (lf 105564391079976) (lf 12416606359) (lf 12416606359)) (node (lf 581655) (lf 13959323728) (lf 581655) (lf 581655)) (node (lf 64328208916533) (lf 97867541135396) (lf 64328208916533) (lf 64328208916533))) (node (node (lf 101715631349897) (lf 9298059812248247402512) (lf 101715631349897) (lf 101715631349897)) (node (lf 565315) (lf 16107044916) (lf 565315) (lf 565315)) (node (lf 14832804045) (lf 8707529812508821061644) (lf 14832804045) (lf 14832804045)) (node (lf 3293449) (lf 1062950674377408560) (lf 3293449) (lf 3293449)))) (node (node (node (lf 13355786375) (lf 3457359) (lf 13355786375) (lf 13355786375)) (node (lf 10847144904496058220550) (lf 92362869375004) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082885) (lf 138552156323916) (lf 114912724082885) (lf 114912724082885)) (node (lf 13282128667113555558440) (lf 9002749779680795328532) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 95117487743109) (lf 10939990040) (lf 95117487743109) (lf 95117487743109)) (node (lf 15906218149) (lf 86865311334430) (lf 15906218149) (lf 15906218149)) (node (lf 132505178595473) (lf 134155385176180) (lf 132505178595473) (lf 132505178595473)) (node (lf 16175194347) (lf 130852622024752) (lf 16175194347) (lf 16175194347))) (node (node (lf 12013723795) (lf 864770297587531792) (lf 12013723795) (lf 12013723795)) (node (lf 31339638497305) (lf 139649252048936) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777753) (lf 720657313366704136) (lf 1777753) (lf 1777753)) (node (lf 17114783975) (lf 129753378816036) (lf 17114783975) (lf 17114783975))) (node (node (lf 3959676955) (lf 9372026932528314974224) (lf 3959676955) (lf 3959676955)) (node (lf 117111747289221) (lf 13690830906) (lf 117111747289221) (lf 117111747289221)) (node (lf 1585320401457315920) (lf 90169349013516) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3424537) (lf 1071986461069115440) (lf 3424537) (lf 3424537)))) (node (node (node (lf 84122371432583) (lf 3490145) (lf 84122371432583) (lf 84122371432583)) (node (lf 57728185999399) (lf 139646432870428) (lf 57728185999399) (lf 57728185999399)) (node (lf 8707854109071898083468) (lf 9371954912317672259668) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7449960491) (lf 9932505108) (lf 7449960491) (lf 7449960491))) (node (node (lf 9731956875) (lf 475171) (lf 9731956875) (lf 9731956875)) (node (lf 130854635749518) (lf 8855355976573503766558) (lf 130854635749518) (lf 130854635749518)) (node (lf 8855446076609772716176) (lf 14966620196) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 62129856946257) (lf 1071986464424575084) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 116558232961156) (lf 8855148803294062952464) (lf 116558232961156) (lf 116558232961156)) (node (lf 2064576) (lf 9371864818334892130348) (lf 2064576) (lf 2064576)) (node (lf 761883) (lf 8560027915313891016712) (lf 761883) (lf 761883)) (node (lf 1711436586065690716) (lf 1062942977795948586) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 88521357615247) (lf 8855148807692109463576) (lf 88521357615247) (lf 88521357615247)) (node (lf 15503777927) (lf 8265042170506912530496) (lf 15503777927) (lf 15503777927)) (node (lf 1876131) (lf 6789203536828359393292) (lf 1876131) (lf 1876131)) (node (lf 3227941) (lf 129754318340146) (lf 3227941) (lf 3227941)))))) (node (node (node (node (node (lf 90119) (lf 3211559) (lf 104465953177656) (lf 90119)) (node (lf 8191210140627843104918) (lf 8264898033328603856920) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 57729259970569) (lf 8855355995265201438784) (lf 57729259970569) (lf 57729259970569)) (node (lf 1990891) (lf 8707691942095406694412) (lf 1990891) (lf 1990891))) (node (node (lf 84122371432581) (lf 3309923) (lf 84122371432581) (lf 84122371432581)) (node (lf 31338833158153) (lf 475164) (lf 31338833158153) (lf 31338833158153)) (node (lf 100949364644900102929465358) (lf 139652204838996) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 16040943787) (lf 9002812830075578630164) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 954870336271843392) (lf 10671497359) (lf 10671497359)) (node (lf 62126769446957) (lf 8265096195010743402526) (lf 62126769446957) (lf 62126769446957)) (node (lf 1728707) (lf 1099000916034355242) (lf 1728707) (lf 1728707)) (node (lf 62129722695761) (lf 16375873652) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 2080563219) (lf 92368640737296) (lf 2080563219) (lf 2080563219)) (node (lf 35738356244511) (lf 123156845821996) (lf 35738356244511) (lf 35738356244511)) (node (lf 1827037) (lf 91268592222216) (lf 1827037) (lf 1827037)) (node (lf 16980549853) (lf 7231925411090868355114) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 1089541) (lf 3359035) (lf 134153572876356) (lf 1089541)) (node (lf 1008911880453079192) (lf 10201022488) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 8560262142083443769540) (lf 139650862661696) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15906709733) (lf 10738581518) (lf 15906709733) (lf 15906709733))) (node (node (lf 2885804043) (lf 3457393) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160329) (lf 1144026463994478620) (lf 128105521160329) (lf 128105521160329)) (node (lf 62127843434573) (lf 1004384090159480844) (lf 62127843434573) (lf 62127843434573)) (node (lf 110016824868412175078228012) (lf 134150351650836) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 44531361882121) (lf 14227767363) (lf 44531361882121) (lf 44531361882121)) (node (lf 31339638579221) (lf 1008898681950601256) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002017000365523092) (lf 14966734898) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 7986896947) (lf 882795691481890852) (lf 7986896947) (lf 7986896947))) (node (node (lf 10330573028832560988168) (lf 7527136352371890192400) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738356228145) (lf 1144026463994478644) (lf 35738356228145) (lf 35738356228145)) (node (lf 8389402717) (lf 130851011411976) (lf 8389402717) (lf 8389402717)) (node (lf 9408965512754617893054) (lf 129753781469226) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11074117765) (lf 3293509) (lf 11074117765) (lf 11074117765)) (node (lf 88255274378863047984037892) (lf 139648178307096) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 44535388921925) (lf 138551887888456) (lf 44535388921925) (lf 44535388921925)) (node (lf 15638257863) (lf 1062937482922655764) (lf 15638257863) (lf 15638257863))) (node (node (lf 42333143932933) (lf 3383707) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926403964941) (lf 756691602306826270) (lf 59926403964941) (lf 59926403964941)) (node (lf 62127843385361) (lf 1004392886789505044) (lf 62127843385361) (lf 62127843385361)) (node (lf 9298226494919463764140) (lf 1044928582776586282) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114909770817673) (lf 684626310076760080) (lf 114909770817673) (lf 114909770817673)) (node (lf 12819259559) (lf 7822347321140702724136) (lf 12819259559) (lf 12819259559)) (node (lf 2023641) (lf 16376389748) (lf 2023641) (lf 2023641)) (node (lf 139104664461525) (lf 8781478931584518651940) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7969714099905612644488) (lf 9298077826646756917264) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 46734412161093) (lf 900825483422728250) (lf 46734412161093) (lf 46734412161093)) (node (lf 1040479) (lf 87970325856268) (lf 1040479) (lf 1040479)) (node (lf 3293453) (lf 1098982770468175920) (lf 3293453) (lf 3293453)))) (node (node (node (lf 40133315338247) (lf 3490133) (lf 40133315338247) (lf 40133315338247)) (node (lf 15503532199) (lf 11274616860) (lf 15503532199) (lf 15503532199)) (node (lf 130306155323589) (lf 9298113889528636407886) (lf 130306155323589) (lf 130306155323589)) (node (lf 132506789388457) (lf 6567806583544469602324) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 918813498284261508) (lf 1597468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 11476983951) (lf 10603675678) (lf 11476983951) (lf 11476983951)) (node (lf 123709085556881) (lf 116009482977316) (lf 123709085556881) (lf 123709085556881)) (node (lf 16175194319) (lf 12349341752) (lf 16175194319) (lf 16175194319))) (node (node (lf 46731190509587) (lf 1080943082922541072) (lf 46731190509587) (lf 46731190509587)) (node (lf 12416524441) (lf 1135001672419278892) (lf 12416524441) (lf 12416524441)) (node (lf 6510288921) (lf 7674512142180183867400) (lf 6510288921) (lf 6510288921)) (node (lf 8389615675) (lf 11140464678) (lf 8389615675) (lf 8389615675))) (node (node (lf 10478164980977407000588) (lf 83566776254488) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 8412670170696942895236) (lf 1008922871206674490) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1013431976714698912) (lf 6789167508031340363788) (lf 1013431976714698912) (lf 1013431976714698912)) (node (lf 3473693) (lf 7010591508201761865778) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1204357) (lf 3162411) (lf 127555697705016) (lf 1204357)) (node (lf 88521357598865) (lf 774702702281457688) (lf 88521357598865) (lf 88521357598865)) (node (lf 99135754527527676485877768) (lf 7822347334334842257472) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1990819) (lf 9002866868873060663308) (lf 1990819) (lf 1990819))) (node (node (lf 110511187435657) (lf 3228009) (lf 110511187435657) (lf 110511187435657)) (node (lf 57728186064937) (lf 954868679756480540) (lf 57728186064937) (lf 57728186064937)) (node (lf 131405666967695) (lf 138553498501216) (lf 131405666967695) (lf 131405666967695)) (node (lf 1941613) (lf 9002839851673342902292) (lf 1941613) (lf 1941613))) (node (node (lf 13892706443) (lf 13087801408) (lf 13892706443) (lf 13892706443)) (node (lf 62125695639569) (lf 9371900839435329765406) (lf 62125695639569) (lf 62125695639569)) (node (lf 64327135043605) (lf 122607894986800) (lf 64327135043605) (lf 64327135043605)) (node (lf 13577312605488510992464) (lf 8560036937906308562980) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1253527) (lf 9371720687753653223440) (lf 1253527) (lf 1253527)) (node (lf 1432179870104240158) (lf 139649520484396) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1827019) (lf 801715503818473480) (lf 1827019) (lf 1827019)) (node (lf 69827243663423) (lf 97867943788586) (lf 69827243663423) (lf 69827243663423)))) (node (node (node (lf 4630585349) (lf 3350935) (lf 134154378182736) (lf 4630585349)) (node (lf 303139) (lf 109961363914776) (lf 303139) (lf 303139)) (node (lf 8560262142083443769480) (lf 112163608428616) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16443613413) (lf 93468018163726) (lf 16443613413) (lf 16443613413))) (node (node (lf 13624254603) (lf 3252619) (lf 13624254603) (lf 13624254603)) (node (lf 1044936279962468488) (lf 1135020364117164060) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 44535523123217) (lf 950360685840629772) (lf 44535523123217) (lf 44535523123217)) (node (lf 139104127639725) (lf 882795697656070180) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10035389090457605750796) (lf 15033172003) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64324987412501) (lf 1080956277062320168) (lf 64324987412501) (lf 64324987412501)) (node (lf 974937) (lf 14966784056) (lf 974937) (lf 974937)) (node (lf 16577880243) (lf 1098968476816900132) (lf 16577880243) (lf 16577880243))) (node (node (lf 101715094462601) (lf 105562780467216) (lf 101715094462601) (lf 101715094462601)) (node (lf 1441187619047669808) (lf 1144027563506122804) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6241820701) (lf 6051198665889813790732) (lf 6241820701) (lf 6241820701)) (node (lf 3252619) (lf 1062947375842476080) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 13221798021) (lf 13221798021)) (node (lf 774711505958748292) (lf 900806791724777500) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 59928820162629) (lf 9298086866831360507980) (lf 59928820162629) (lf 59928820162629)) (node (lf 16577781927) (lf 6272631656766815633428) (lf 16577781927) (lf 16577781927))) (node (node (lf 81000834017446539126980612) (lf 3539327) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 92369580261406) (lf 59926403915789) (lf 59926403915789)) (node (lf 132505178595533) (lf 122606553661476) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129856897103) (lf 97867272699952) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 936836693155233928) (lf 7526956208386795044880) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 1107989974287270038) (lf 9298113868637915480104) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 1827015) (lf 630578717843881992) (lf 1827015) (lf 1827015)) (node (lf 1135041812513980628) (lf 8707718976887310499876) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 7969822190145161560200) (lf 9298086833846011674640) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 97926681115943859833552900) (lf 1080969471201902650) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 2089183) (lf 6272631652368769122316) (lf 2089183) (lf 2089183)) (node (lf 3408145) (lf 1062963868517138480) (lf 3408145) (lf 3408145)))) (node (node (node (lf 40134926016521) (lf 3490139) (lf 40134926016521) (lf 40134926016521)) (node (lf 26940786663461) (lf 1008900880973791260) (lf 26940786663461) (lf 26940786663461)) (node (lf 130305886822541) (lf 131955220676686) (lf 130305886822541) (lf 130305886822541)) (node (lf 1080992019110461608) (lf 9002776801278559600660) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1171471) (lf 13087637548) (lf 1171471) (lf 1171471)) (node (lf 16040419471) (lf 8265006123018195828766) (lf 16040419471) (lf 16040419471)) (node (lf 132505178546321) (lf 1004403882979688484) (lf 132505178546321) (lf 132505178546321)) (node (lf 140203773452495) (lf 1044949473497514064) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 46732801187861) (lf 6198817656675055681552) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576050203) (lf 954857684640153644) (lf 34638576050203) (lf 34638576050203)) (node (lf 14564368537) (lf 87970057420808) (lf 14564368537) (lf 14564368537)) (node (lf 16980599027) (lf 107763280150566) (lf 16980599027) (lf 16980599027))) (node (node (lf 1279072873654419468) (lf 1080947480969052184) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 6912860231) (lf 1144030862041055290) (lf 6912860231) (lf 6912860231)) (node (lf 876647) (lf 93467883945996) (lf 876647) (lf 876647)) (node (lf 3408159) (lf 101167015591986) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1204359) (lf 3326251) (lf 134152767569976) (lf 1204359)) (node (lf 123705863954577) (lf 918817891967991832) (lf 123705863954577) (lf 123705863954577)) (node (lf 114912455614601) (lf 9298086860234290741312) (lf 114912455614601) (lf 114912455614601)) (node (lf 7852597349) (lf 127552744914956) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379382255801213173892) (lf 3195245) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 1144019866924613660) (lf 92919941079177) (lf 92919941079177)) (node (lf 8781650092566125297862) (lf 139654889193596) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727060930637) (lf 104463537258516) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 7600770206283894702214) (lf 13422362691) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11216124826914660876304) (lf 138549069316126) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 102762974726246480931749908) (lf 134154579509296) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 132507192107217) (lf 6789167521225479897124) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1302679) (lf 1080943082922737680) (lf 1302679) (lf 1302679)) (node (lf 12953575583) (lf 139646432919604) (lf 12953575583) (lf 12953575583)) (node (lf 1728667) (lf 1062924286098276360) (lf 1728667) (lf 1728667)) (node (lf 14093884494345342271550) (lf 101166478721066) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 2483200005) (lf 3473729) (lf 130857722298476) (lf 2483200005)) (node (lf 1351843) (lf 8855392002071987912728) (lf 1351843) (lf 1351843)) (node (lf 5167996939) (lf 9298086864632337252424) (lf 5167996939) (lf 5167996939)) (node (lf 16443547813) (lf 101164599672846) (lf 16443547813) (lf 16443547813))) (node (node (lf 11476885643) (lf 3375485) (lf 11476885643) (lf 11476885643)) (node (lf 15772000427) (lf 15033171996) (lf 15772000427) (lf 15772000427)) (node (lf 53331750395977) (lf 882782498349154316) (lf 53331750395977) (lf 53331750395977)) (node (lf 139104396091565) (lf 11007164452) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 88520417992845) (lf 16107462768) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987297813) (lf 7822284270745919422504) (lf 64324987297813) (lf 64324987297813)) (node (lf 679959) (lf 14966833214) (lf 679959) (lf 679959)) (node (lf 68727329415221) (lf 7674647265562168016932) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 101715094446217) (lf 8265042144118633463824) (lf 101715094446217) (lf 101715094446217)) (node (lf 12953526433) (lf 1144030862041055284) (lf 12953526433) (lf 12953526433)) (node (lf 15101305045) (lf 6789068428839538032652) (lf 15101305045) (lf 15101305045)) (node (lf 3350935) (lf 882806686598234160) (lf 3350935) (lf 3350935)))) (node (node (node (lf 2617368583) (lf 3359055) (lf 2617368583) (lf 2617368583)) (node (lf 1026915284114751620) (lf 10603446300) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 100344827939109294114947140) (lf 123158993305676) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 62129453998121) (lf 7010501419716539875348) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 95117487743115) (lf 1134996725959720976) (lf 95117487743115) (lf 95117487743115)) (node (lf 15906218155) (lf 7822194193255813709854) (lf 15906218155) (lf 15906218155)) (node (lf 114912858284177) (lf 122607895838776) (lf 114912858284177) (lf 114912858284177)) (node (lf 13503521126143666995278) (lf 114359947362352) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 10134659219) (lf 756683904920027152) (lf 10134659219) (lf 10134659219)) (node (lf 1515577) (lf 131952670539816) (lf 1515577) (lf 1515577)) (node (lf 1630359) (lf 76974940848136) (lf 1630359) (lf 1630359)) (node (lf 8523800679) (lf 114360215797796) (lf 8523800679) (lf 8523800679))) (node (node (lf 3959660571) (lf 123154966773776) (lf 3959660571) (lf 3959660571)) (node (lf 125908377215173) (lf 954873077803057210) (lf 125908377215173) (lf 125908377215173)) (node (lf 12986944728738600517712) (lf 7010501415318493364236) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3293461) (lf 1062977062656868400) (lf 3293461) (lf 3293461)))) (node (node (node (lf 79791760605869319544422404) (lf 3408225) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 31339370061863) (lf 109955995041820) (lf 31339370061863) (lf 31339370061863)) (node (lf 8707800064226900869260) (lf 8855446078252865290324) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7449976939) (lf 855765297221992468) (lf 7449976939) (lf 7449976939))) (node (node (lf 43432789794823) (lf 1597492) (lf 43432789794823) (lf 43432789794823)) (node (lf 130854635782310) (lf 109961766567966) (lf 130854635782310) (lf 130854635782310)) (node (lf 8855378520966094717072) (lf 1062972118612672548) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 9372026984762366017742) (lf 1062977066146562152) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 83572884127876) (lf 7526983229984559317008) (lf 83572884127876) (lf 83572884127876)) (node (lf 11585104749883086422042) (lf 109962706092076) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 778333) (lf 6125057697579801018376) (lf 778333) (lf 778333)) (node (lf 2072701) (lf 801734195516145706) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399822) (lf 711652307498156056) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 13490512007) (lf 1135039055815114810) (lf 13490512007) (lf 13490512007)) (node (lf 1925349) (lf 1062926485121531916) (lf 1925349) (lf 1925349)) (node (lf 3522847) (lf 114361155321906) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1597579) (lf 3162419) (lf 134153170223166) (lf 1597579)) (node (lf 123708011454617) (lf 10200973336) (lf 123708011454617) (lf 123708011454617)) (node (lf 128106595131529) (lf 123158187999296) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315693637) (lf 134149814779916) (lf 7315693637) (lf 7315693637))) (node (node (lf 7379454317793767399556) (lf 3285391) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 927853678659469340) (lf 128104447402121) (lf 128104447402121)) (node (lf 8781650092016033906830) (lf 1004403881100640264) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 68726792233005) (lf 127553281785876) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 44531361898509) (lf 13826023502) (lf 44531361898509) (lf 44531361898509)) (node (lf 11289920812058490978322) (lf 900812289283096616) (lf 11289920812058490978322) (lf 11289920812058490978322)) (node (lf 9003002018649834406084) (lf 950360688390766642) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 132507124990160) (lf 93469494558756) (lf 132507124990160) (lf 132507124990160))) (node (node (lf 31337759285257) (lf 1008885487811117072) (lf 31337759285257) (lf 31337759285257)) (node (lf 2089151) (lf 927853678659469364) (lf 2089151) (lf 2089151)) (node (lf 9224371956932425629850) (lf 8707718961494147710984) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 1148555360443678942) (lf 107763548586026) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 10000343173) (lf 3178821) (lf 10000343173) (lf 10000343173)) (node (lf 1351717) (lf 123155503644696) (lf 1351717) (lf 1351717)) (node (lf 13758980235) (lf 8855446071655795523656) (lf 13758980235) (lf 13758980235)) (node (lf 7047274535) (lf 130851414065166) (lf 7047274535) (lf 7047274535))) (node (node (lf 15944059559941) (lf 3473789) (lf 15944059559941) (lf 15944059559941)) (node (lf 26941055131661) (lf 1135039055815114780) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750395921) (lf 9395920908) (lf 53331750395921) (lf 53331750395921)) (node (lf 139104127393965) (lf 93469226172458) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 114909770817679) (lf 17046683683) (lf 114909770817679) (lf 114909770817679)) (node (lf 16577405107) (lf 9371810772940340330536) (lf 16577405107) (lf 16577405107)) (node (lf 974871) (lf 15571083368) (lf 974871) (lf 974871)) (node (lf 13724936101522781798452) (lf 7010591500505180471332) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 119307817394313) (lf 7600977371862391160848) (lf 119307817394313) (lf 119307817394313)) (node (lf 1614019) (lf 1144046255204073524) (lf 1614019) (lf 1614019)) (node (lf 16980353237) (lf 9002677717688710758412) (lf 16980353237) (lf 16980353237)) (node (lf 3326217) (lf 1098979471933243440) (lf 3326217) (lf 3326217)))) (node (node (node (lf 13355835527) (lf 3539279) (lf 13355835527) (lf 13355835527)) (node (lf 10847144904496058220550) (lf 864783491727163420) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 114912724082829) (lf 139651667968076) (lf 114912724082829) (lf 114912724082829)) (node (lf 13282160193960348811304) (lf 90169885884436) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 112709673787525) (lf 13087473688) (lf 112709673787525) (lf 112709673787525)) (node (lf 130303739076749) (lf 954849988058710046) (lf 130303739076749) (lf 130303739076749)) (node (lf 123709085556937) (lf 1310803) (lf 123709085556937) (lf 123709085556937)) (node (lf 140203907735783) (lf 134151156957232) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 12013756563) (lf 900799095143366672) (lf 12013756563) (lf 12013756563)) (node (lf 35737953443865) (lf 94561892728876) (lf 35737953443865) (lf 35737953443865)) (node (lf 6510288981) (lf 6272559592575707807752) (lf 6510288981) (lf 6510288981)) (node (lf 2089207) (lf 134151425392676) (lf 2089207) (lf 2089207))) (node (node (lf 10671579283) (lf 138548129792016) (lf 10671579283) (lf 10671579283)) (node (lf 125908377182341) (lf 954876376337989690) (lf 125908377182341) (lf 125908377182341)) (node (lf 123709622460577) (lf 8707610877302113878028) (lf 123709622460577) (lf 123709622460577)) (node (lf 3522841) (lf 1099008059235991600) (lf 3522841) (lf 3522841)))) (node (node (node (lf 92918464454791) (lf 3514795) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727112241161) (lf 105557411708956) (lf 57727112241161) (lf 57727112241161)) (node (lf 1695823) (lf 131955623329876) (lf 1695823) (lf 1695823)) (node (lf 16040960235) (lf 6789203541226405904404) (lf 16040960235) (lf 16040960235))) (node (node (lf 113809185431691) (lf 1335354) (lf 113809185431691) (lf 113809185431691)) (node (lf 1071961176328683662) (lf 112160789856286) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 696403) (lf 14161330214) (lf 696403) (lf 696403)) (node (lf 62129856946225) (lf 1099008062188847212) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 116558434312324) (lf 86871082516496) (lf 116558434312324) (lf 116558434312324)) (node (lf 16913006764) (lf 113261241024556) (lf 16913006764) (lf 16913006764)) (node (lf 1007691) (lf 8707601867903835865096) (lf 1007691) (lf 1007691)) (node (lf 1711436585663037532) (lf 1098971775351783466) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 105014166282395) (lf 86871619387416) (lf 105014166282395) (lf 105014166282395)) (node (lf 8486430125394151096454) (lf 8855337980866691924032) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1925351) (lf 7010564465713276665868) (lf 1925351) (lf 1925351)) (node (lf 3260709) (lf 134152364916786) (lf 3260709) (lf 3260709)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3227943) (lf 107764488110136) (lf 77978150488493595035746308)) (node (lf 8191210140627843104910) (lf 8855193843688383250456) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 99135754527527676485877828) (lf 112163071557696) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1925315) (lf 9002839847275296391180) (lf 1925315) (lf 1925315))) (node (node (lf 92918464454789) (lf 3342691) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728185999397) (lf 138546787074076) (lf 57728185999397) (lf 57728185999397)) (node (lf 100949364644900102929432590) (lf 9372081013107238862932) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16846250155) (lf 97866467393556) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124972175) (lf 12885426211) (lf 113810124972175) (lf 113810124972175)) (node (lf 62125695672337) (lf 8855392005370522796062) (lf 62125695672337) (lf 62125695672337)) (node (lf 1990867) (lf 14161362986) (lf 1990867) (lf 1990867)) (node (lf 62129722695729) (lf 747687701318516772) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10268893331) (lf 9371702673355143708688) (lf 10268893331) (lf 10268893331)) (node (lf 69823350956091) (lf 9371954890327439704108) (lf 69823350956091) (lf 69823350956091)) (node (lf 1810635) (lf 765686706665242632) (lf 1810635) (lf 1810635)) (node (lf 16980484317) (lf 8560090984400371990570) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 872488965) (lf 3391803) (lf 127557308317776) (lf 872488965)) (node (lf 1008911880453079184) (lf 105563317338136) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 7969930299079227113608) (lf 7600977402648716738632) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16443580645) (lf 738668407435853838) (lf 16443580645) (lf 16443580645))) (node (node (lf 9597722763) (lf 3482023) (lf 9597722763) (lf 9597722763)) (node (lf 828755251310133384) (lf 1008919572671741980) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 44535523155985) (lf 87970326142988) (lf 44535523155985) (lf 44535523155985)) (node (lf 110016824881924623227781164) (lf 765702107344224292) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 44533509398541) (lf 14228676692) (lf 44533509398541) (lf 44533509398541)) (node (lf 64325255864371) (lf 1080956277062271016) (lf 64325255864371) (lf 64325255864371)) (node (lf 729171) (lf 1062972119954849848) (lf 729171) (lf 729171)) (node (lf 16577896691) (lf 936838887815643172) (lf 16577896691) (lf 16577896691))) (node (node (lf 10330573028832560971784) (lf 7600923328666862616592) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1441187619047669808) (lf 1080977167783411764) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 6510321693) (lf 720654015100207116) (lf 6510321693) (lf 6510321693)) (node (lf 3162371) (lf 134151828045866) (lf 3162371) (lf 3162371)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 13221601413) (lf 13221601413)) (node (lf 88255274414894044026257412) (lf 756691601501437980) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 59928551710789) (lf 139651399532616) (lf 59928551710789) (lf 59928551710789)) (node (lf 15638257831) (lf 1071944682177413140) (lf 15638257831) (lf 15638257831))) (node (node (lf 42334217805837) (lf 3408255) (lf 42334217805837) (lf 42334217805837)) (node (lf 26941055082509) (lf 756691602709479454) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192721) (lf 14161182740) (lf 62128917192721) (lf 62128917192721)) (node (lf 9298240007367613317292) (lf 1062942981286101034) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 720655664502898824) (lf 6198790635077291409424) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 12013854871) (lf 8855364989270316662824) (lf 12013854871) (lf 12013854871)) (node (lf 1777815) (lf 5460866824533992112136) (lf 1777815) (lf 1777815)) (node (lf 138554908754148) (lf 9002839860469435924516) (lf 138554908754148) (lf 138554908754148))) (node (node (lf 7969822190145161576596) (lf 9371864802941729341456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 55530505183301) (lf 918839882200645690) (lf 55530505183301) (lf 55530505183301)) (node (lf 778271) (lf 1062937482385784844) (lf 778271) (lf 778271)) (node (lf 3326221) (lf 12751192112) (lf 3326221) (lf 3326221)))) (node (node (node (lf 13745036271621) (lf 3539285) (lf 13745036271621) (lf 13745036271621)) (node (lf 1368199) (lf 1144006672784883740) (lf 1368199) (lf 1368199)) (node (lf 114912724033677) (lf 9371900865823608832078) (lf 114912724033677) (lf 114912724033677)) (node (lf 128108474212521) (lf 6789167512429386874900) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 918828891648401546) (lf 10940039198) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040419495) (lf 1134993975837933598) (lf 16040419495) (lf 16040419495)) (node (lf 132505178579089) (lf 122606552743972) (lf 132505178579089) (lf 132505178579089)) (node (lf 140203773485263) (lf 12751994942) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 29139004497941) (lf 9663905808) (lf 29139004497941) (lf 29139004497941)) (node (lf 106115288604825) (lf 1144008871808237612) (lf 106115288604825) (lf 106115288604825)) (node (lf 5973286937) (lf 8559955857719852957704) (lf 5973286937) (lf 5973286937)) (node (lf 8523833459) (lf 9002812839971183280166) (lf 8523833459) (lf 8523833459))) (node (node (lf 1279072873654468628) (lf 918817891967795224) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8412670172895966150788) (lf 1080980466318344250) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1013431976446263456) (lf 7010528436916257636364) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 3490077) (lf 7674674294856513683506) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1335429) (lf 3195179) (lf 9003074058645175894072) (lf 1335429)) (node (lf 106113677910169) (lf 774702702684110872) (lf 106113677910169) (lf 106113677910169)) (node (lf 99135754527527676485861384) (lf 8265069192104676802624) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 8929278100447367282850) (lf 104463000387596) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 110512261177481) (lf 3309929) (lf 110512261177481) (lf 110512261177481)) (node (lf 57727649128457) (lf 1008911876090232860) (lf 57727649128457) (lf 57727649128457)) (node (lf 131405532717255) (lf 139653010145376) (lf 131405532717255) (lf 131405532717255)) (node (lf 62129722712141) (lf 101165002326036) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 10671480967) (lf 954873085252239432) (lf 10671480967) (lf 10671480967)) (node (lf 62126769446929) (lf 123155906297886) (lf 62126769446929) (lf 62126769446929)) (node (lf 102762974726248130400632900) (lf 116011227922480) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13577312605488510795824) (lf 91270471270436) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 10671546515) (lf 900799095143563280) (lf 10671546515) (lf 10671546515)) (node (lf 1581247) (lf 113254932627508) (lf 1581247) (lf 1581247)) (node (lf 2056415) (lf 855758700152225800) (lf 2056415) (lf 2056415)) (node (lf 14093884496544902529118) (lf 7010591503803715354666) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 1409392645) (lf 3375425) (lf 129757942218856) (lf 1409392645)) (node (lf 319523) (lf 112160387203096) (lf 319523) (lf 319523)) (node (lf 8560262142083443753096) (lf 7822347338732888768584) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906676933) (lf 9529851918) (lf 15906676933) (lf 15906676933))) (node (node (lf 10403045515) (lf 3449251) (lf 10403045515) (lf 10403045515)) (node (lf 1044936279962452104) (lf 1080980466318344220) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 62128917192783) (lf 1004403881369075724) (lf 62128917192783) (lf 62128917192783)) (node (lf 139104396091621) (lf 1044925284241702948) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10035389090457605750792) (lf 15033720928) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 31339638464533) (lf 11274764328) (lf 31339638464533) (lf 31339638464533)) (node (lf 729111) (lf 1062972120357503038) (lf 729111) (lf 729111)) (node (lf 16846315699) (lf 11006246948) (lf 16846315699) (lf 16846315699))) (node (node (lf 88520954912905) (lf 9371810759746200797200) (lf 88520954912905) (lf 88520954912905)) (node (lf 175926222979120) (lf 1080980466318344244) (lf 175926222979120) (lf 175926222979120)) (node (lf 8389369933) (lf 6272559594774731063308) (lf 8389369933) (lf 8389369933)) (node (lf 3293443) (lf 1098976173398310960) (lf 3293443) (lf 3293443)))) (node (node (node (lf 7231862348606289805445) (lf 3391821) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1026915284316102818) (lf 918821190502694940) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 44535388872717) (lf 116561923440716) (lf 44535388872717) (lf 44535388872717)) (node (lf 15503777959) (lf 738671705970737172) (lf 15503777959) (lf 15503777959))) (node (node (lf 81000834017453136398098442) (lf 1597475) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611234469) (lf 9371702681051725103134) (lf 11611234469) (lf 11611234469)) (node (lf 114912858316945) (lf 122606956314666) (lf 114912858316945) (lf 114912858316945)) (node (lf 69826572574799) (lf 101165807632432) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 936836693155217544) (lf 83572547584016) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 1107986675349635222) (lf 8855446054063609479208) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 2023647) (lf 6789032397843495747592) (lf 2023647) (lf 2023647)) (node (lf 138554908639444) (lf 9002866882067200196644) (lf 138554908639444) (lf 138554908639444))) (node (node (lf 1269787) (lf 9371873810140984098832) (lf 1269787) (lf 1269787)) (node (lf 117111747322053) (lf 12885426234) (lf 117111747322053) (lf 117111747322053)) (node (lf 1826975) (lf 738667307924226060) (lf 1826975) (lf 1826975)) (node (lf 3457297) (lf 1071971067906097200) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40134926082057) (lf 3539291) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174565) (lf 11543085084) (lf 31338833174565) (lf 31338833174565)) (node (lf 130306960629901) (lf 9298239990318203011150) (lf 130306960629901) (lf 130306960629901)) (node (lf 1049465172316979368) (lf 93468420816916) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 43431850270731) (lf 116559171977268) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040386703) (lf 105563719991326) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353681) (lf 950363985986175012) (lf 132506252353681) (lf 132506252353681)) (node (lf 17114718439) (lf 1062963872007028816) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 711647909451644944) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 67624193450027) (lf 1008900880973905964) (lf 67624193450027) (lf 67624193450027)) (node (lf 15101272265) (lf 1044923083607834632) (lf 15101272265) (lf 15101272265)) (node (lf 16980599019) (lf 114360350015526) (lf 16980599019) (lf 16980599019))) (node (node (lf 1302559) (lf 10200776728) (lf 1302559) (lf 1302559)) (node (lf 5302181895) (lf 15033172026) (lf 5302181895) (lf 5302181895)) (node (lf 942183) (lf 801717702841729036) (lf 942183) (lf 942183)) (node (lf 3440927) (lf 8707718984583891894322) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 9003074061943710777406) (lf 1597575)) (node (lf 123708011454623) (lf 927825091356950552) (lf 123708011454623) (lf 123708011454623)) (node (lf 128106595147913) (lf 8265096213702441074752) (lf 128106595147913) (lf 128106595147913)) (node (lf 7047258181) (lf 9003074034455920082956) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454313395251101828) (lf 3244397) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 918844280247222300) (lf 128104447402149) (lf 128104447402149)) (node (lf 8191291231262545068174) (lf 630578720192692232) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 68727060930605) (lf 107762072190996) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1187857) (lf 13423370312) (lf 1187857) (lf 1187857)) (node (lf 11216124835161333661712) (lf 139648580960286) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 134704738771093) (lf 134155384815664) (lf 134704738771093) (lf 134704738771093)) (node (lf 132507192074449) (lf 7010528450110397169700) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237127) (lf 9664102416) (lf 1237127) (lf 1237127)) (node (lf 17114341567) (lf 12885426228) (lf 17114341567) (lf 17114341567)) (node (lf 2056395) (lf 9127198728) (lf 2056395) (lf 2056395)) (node (lf 115457101795695841518534718) (lf 8707718980185845383210) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 4630683653) (lf 3506497) (lf 134156257230956) (lf 4630683653)) (node (lf 1368227) (lf 116558433779736) (lf 1368227) (lf 1368227)) (node (lf 7181295691) (lf 8855392028460266979400) (lf 7181295691) (lf 7181295691)) (node (lf 15369543845) (lf 104463134605326) (lf 15369543845) (lf 15369543845))) (node (node (lf 13624500363) (lf 3391869) (lf 13624500363) (lf 13624500363)) (node (lf 1053936882281627786) (lf 1135030259721961500) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 62127843418185) (lf 936825693877698572) (lf 62127843418185) (lf 62127843418185)) (node (lf 132507057627309) (lf 765703206855852070) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 114908697059469) (lf 16107724912) (lf 114908697059469) (lf 114908697059469)) (node (lf 12819308723) (lf 8265006128515753967656) (lf 12819308723) (lf 12819308723)) (node (lf 778263) (lf 13154017348) (lf 778263) (lf 778263)) (node (lf 68727329300533) (lf 8707664933691781955620) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 119307280490633) (lf 8855337954478412857360) (lf 119307280490633) (lf 119307280490633)) (node (lf 106115624272032) (lf 15033172020) (lf 106115624272032) (lf 106115624272032)) (node (lf 15101305037) (lf 7010429357724455305228) (lf 15101305037) (lf 15101305037)) (node (lf 3547567) (lf 936849882931986480) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9597689991) (lf 3408207) (lf 9597689991) (lf 9597689991)) (node (lf 1324080283297005574) (lf 1134993975837704220) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 100344237589254090412032012) (lf 9298167931624653324364) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13282160193960349040680) (lf 7674584206371291693076) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 112709673787531) (lf 1144021517400522768) (lf 112709673787531) (lf 112709673787531)) (node (lf 130303739125901) (lf 94568603549726) (lf 130303739125901) (lf 130303739125901)) (node (lf 132506252353743) (lf 114359947386960) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735787) (lf 127554087092272) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10403094675) (lf 79168327090192) (lf 10403094675) (lf 10403094675)) (node (lf 35737953542185) (lf 9372026945722454507560) (lf 35737953542185) (lf 35737953542185)) (node (lf 2023575) (lf 720654014831771656) (lf 2023575) (lf 2023575)) (node (lf 17114783987) (lf 127554355527716) (lf 17114783987) (lf 17114783987))) (node (node (lf 2080595987) (lf 131951059927056) (lf 2080595987) (lf 2080595987)) (node (lf 117111478853765) (lf 1008916274136809530) (lf 117111478853765) (lf 117111478853765)) (node (lf 1585320401457348696) (lf 8707601870102859120652) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375385) (lf 1071984262045827120) (lf 3375385) (lf 3375385)))) (node (node (node (lf 79791760605869320014209030) (lf 3440993) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786663433) (lf 112155286732828) (lf 26940786663433) (lf 26940786663433)) (node (lf 8707854109071898132620) (lf 123159530176596) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7315742795) (lf 1062930883168043028) (lf 7315742795) (lf 7315742795))) (node (node (lf 9961376916589078724614) (lf 123156241842234) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 130853293572238) (lf 9298059819944828796958) (lf 130853293572238) (lf 130853293572238)) (node (lf 8855446076609906966672) (lf 1098994318561935396) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1974385) (lf 1071984265401319528) (lf 1974385) (lf 1974385))) (node (node (lf 954846693886673028) (lf 7600770206279531741200) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 16980123821) (lf 8265060173910305767468) (lf 16980123821) (lf 16980123821)) (node (lf 761931) (lf 738665108900970504) (lf 761931) (lf 761931)) (node (lf 1711436586065756268) (lf 828755793683021866) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10551960982613777367054) (lf 7084261376612771282968) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 15503843527) (lf 16912449594) (lf 15503843527) (lf 15503843527)) (node (lf 1990885) (lf 1098955282677366796) (lf 1990885) (lf 1990885)) (node (lf 3178789) (lf 127555295051826) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 1335443) (lf 3227955) (lf 114362363281476) (lf 1335443)) (node (lf 123708011454609) (lf 1143997876691959832) (lf 123708011454609) (lf 123708011454609)) (node (lf 128107668971721) (lf 131954281152576) (lf 128107668971721) (lf 128107668971721)) (node (lf 7315693605) (lf 81373390077966) (lf 7315693605) (lf 7315693605))) (node (node (lf 1138699) (lf 3342703) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 954875276826345500) (lf 101716168319113) (lf 101716168319113)) (node (lf 1712209) (lf 14161084424) (lf 1712209) (lf 1712209)) (node (lf 110016824881924623630630956) (lf 9003074038853966594068) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 26939175854089) (lf 1135020366734786638) (lf 26939175854089) (lf 26939175854089)) (node (lf 16308920467) (lf 918826688061014056) (lf 16308920467) (lf 16308920467)) (node (lf 8117540287063797563540) (lf 1062972119552196658) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 132507124957392) (lf 801730896981262372) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 10330428896601853558792) (lf 9664151568) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 17114325151) (lf 1080976068271767604) (lf 17114325151) (lf 17114325151)) (node (lf 1810525) (lf 104462731952136) (lf 1810525) (lf 1810525)) (node (lf 1148555360443547838) (lf 114360618450986) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 11074084997) (lf 3195205) (lf 11074084997) (lf 11074084997)) (node (lf 29140078370853) (lf 131951596797976) (lf 29140078370853) (lf 29140078370853)) (node (lf 15772278987) (lf 123158724870216) (lf 15772278987) (lf 15772278987)) (node (lf 7449927719) (lf 738678309751390228) (lf 7449927719) (lf 7449927719))) (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926672416811) (lf 16912449564) (lf 59926672416811) (lf 59926672416811)) (node (lf 62127843418129) (lf 14161117196) (lf 62127843418129) (lf 62127843418129)) (node (lf 9298240007368016167116) (lf 801734202898137130) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 88520417976457) (lf 17046986878) (lf 88520417976457) (lf 88520417976457)) (node (lf 12819308711) (lf 8855337967672552390696) (lf 12819308711) (lf 12819308711)) (node (lf 1777875) (lf 15839518828) (lf 1777875) (lf 1777875)) (node (lf 112434676543674628493180980) (lf 7674674287159932289060) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 119309428072601) (lf 8265060158517142978576) (lf 119309428072601) (lf 119309428072601)) (node (lf 1630403) (lf 16912449588) (lf 1630403) (lf 1630403)) (node (lf 16980353229) (lf 81373255860236) (lf 16980353229) (lf 16980353229)) (node (lf 3178765) (lf 12348489776) (lf 3178765) (lf 3178765)))) (node (node (node (lf 7305658333200028598407) (lf 3375445) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1384615) (lf 918826688060915740) (lf 1384615) (lf 1384615)) (node (lf 112713566560397) (lf 8265096221399022469198) (lf 112713566560397) (lf 112713566560397)) (node (lf 13282160193960214593576) (lf 6567788569145960087572) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 112711552868493) (lf 286748) (lf 112711552868493) (lf 112711552868493)) (node (lf 15906218125) (lf 10603626526) (lf 15906218125) (lf 15906218125)) (node (lf 132505178579145) (lf 1728672) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194343) (lf 1310768) (lf 16175194343) (lf 16175194343))) (node (node (lf 7748434236364146507923) (lf 918813493921284112) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1405154423310975000) (lf 918828887084269612) (lf 1405154423310975000) (lf 1405154423310975000)) (node (lf 5973385289) (lf 666607514862911496) (lf 5973385289) (lf 5973385289)) (node (lf 2023655) (lf 93469628776486) (lf 2023655) (lf 2023655))) (node (node (lf 10671579275) (lf 139647641436176) (lf 10671579275) (lf 10671579275)) (node (lf 8412670172896167502018) (lf 1008919572671742010) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1013431976714764496) (lf 91268860657676) (lf 1013431976714764496) (lf 1013431976714764496)) (node (lf 3375389) (lf 15838576688) (lf 3375389) (lf 3375389)))) (node (node (node (lf 110510650499207) (lf 3539297) (lf 110510650499207) (lf 110510650499207)) (node (lf 31339370061861) (lf 112155286781980) (lf 31339370061861) (lf 31339370061861)) (node (lf 61028197556239) (lf 9298239993616737894484) (lf 61028197556239) (lf 61028197556239)) (node (lf 15906726059) (lf 7010564470111323176980) (lf 15906726059) (lf 15906726059))) (node (node (lf 87420906365063) (lf 548922) (lf 87420906365063) (lf 87420906365063)) (node (lf 26941055115281) (lf 9298077834343338311710) (lf 26941055115281) (lf 26941055115281)) (node (lf 942163) (lf 14966636582) (lf 942163) (lf 942163)) (node (lf 62129856913489) (lf 15839002732) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 1237015) (lf 9371657637358869921808) (lf 1237015) (lf 1237015)) (node (lf 2064556) (lf 116559775957036) (lf 2064556) (lf 2064556)) (node (lf 614427) (lf 90169080578056) (lf 614427) (lf 614427)) (node (lf 16980599029) (lf 11408900138) (lf 16980599029) (lf 16980599029))) (node (node (lf 105014166282383) (lf 9371657641756916432920) (lf 105014166282383) (lf 105014166282383)) (node (lf 1646665) (lf 109964048269376) (lf 1646665) (lf 1646665)) (node (lf 1990887) (lf 8707664920497642422284) (lf 1990887) (lf 1990887)) (node (lf 3309861) (lf 7231979461982978293816) (lf 3309861) (lf 3309861)))))))
set_option maxRecDepth 524288 in
private def p32030 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1fd641d87f4a2ff16dc27285e0a2fb169c2b2912f22f7068c8bcc8770fb722bc3ed5177905e20dc462887d0fd621ec0f9857b0bad443e88781f2a217442c4615163870e17142d39162a2eb17341cc82050b361e7a8a1d1430fd545ce3b987710c1d45c60218175003203a28b7c5070ee21cc28b6c5030b7614828b5c5030a4145a61e7851ca2cf140c28e516590fa21ea8b1c565226e175a8b0c1d503cd457e0f3915da2221f628adc1d1030644140f95159a0b6068a8abc183225102761c183aa8137026c004809ca2ab1fac4629153905e0eaa8a8c52f0bad453e37486ef0c1d45361ce879ea2971b8c3ce514982d2446627e9118a28f1d943bc51458dae1b74307513d8b8a44f28a1c8c510e5446e2e2911aa283173c1c8913f832a081289ec5d710e6231488dc7eb1186446a88ec5b3223944ee0ef80f9040544862b084fd224144e68249137875244d643d887d106d44ce46288c2a23b0e2488e513184d20d4a897c5650bad44b63c888c3118a20bc1d4512b87360d3245bc8b9116d44a62e3838503b607ca45dc8bb10c6144a430c86510fa22fc3bc440f881e212e43088b91095218e4578862a24f16b4892c4fd0aba144c83b9048a24717143b191070f2222dc45c88c6a243144c0d1911f90c222e43ec511d8b8a1d8c88388b711721fb4463911b83e614f43c851198a26218c45787e303cd445e3bc85d720db41b445b51158e661de23f9c87d0fe5444e83781e6a22322e43f0510f875244363f5910b918a20ba884c18d0eba0d32883c7630ef144160f391038fd6440646287dea133172484c480383be0812122c03904891ee62dd83cf0a3d193e039880311621ee2326c64f0c9a1562304c75d0f3d0c86302860902ba0c82075c23901d543fe02180e8a1fb02ac07150fb8c66146c3a750f98c4e19b216bc23901560b4c15b40eb8cfe02ac16b82b681cf039c00580ea913b08ec44e50f78c661d1a44ec159214d1ff605282b28fa71f4c44e87fca1eb16d429050f38776114c1e650f18b3a40fc22f80e8a1df11ec3fb484590e22112876d0c30fed1186230846f0b390e063c18380a1d706c41b450e982b2439e0218174a1cb19e435250e38c86183a86cc6f921b143861fa8022a1bf0eec28683ca91371fe444d8312a1bb056486dc23b0641436633a869ea1af15ac2ac50d58c4a19b283ec04b20f92236456888c8f8322cc3e050d38c56095611a8254a1a32044403825a8f4f1e9c00350cf82360c42866c25f0559432e343859ca1931e1c3c0903e915322a4459888a87cf0ef423683e6a07b0eec310850d0799207611a903c8fbb22c440e47b7834a1edc3ee481f903e22b440850c7877a0f9a39fc3bb079a1cfc42188ab913a22aa862c69f0626226c44a47ad81460acc40887ad103e0c72126c235008a0b6412647a98cf208c43d44317862e427e3e0889b916620623d4c0a308a61ea2406c235213d1ea635088930f52203415947b58f6a226a861c8b11005430611a804d0c6e094a85fc61b077600cc22983cd0e721a92443c8930d41201e3d68806892717c43da888680bb0efc02e84930c920ff285ec8031162205a85dc235217617d42fb832100320ada85dc23504aa002c00683210c0a0ada85cc72b0e8d42de402880f9166203a85ac2350c6a093a411c81d1162208a3dfc47b0f7d42ce1de804d0c6e0f8a3eac3bd009a18dc1f24259845e09623d8c16f0f621f52858c2350c56093a23dc8b1101911d623d858708e942be21e8476a15b1a94855c0d1113322643e2c8710f8942a63e18841915a2102853c72b0641429611a824ca14708d4026863704a11fee45687faa143187c01a8246816f1a2405b82b6a13f18d43958321001a095284ec7bf107a03440b683cca13720344588892a13316d42b485e08d8f0b7c361c6c30bea1b1a12dc23100aa096a84bc7cb212b23143f550918c5e1e224e4cb1113ae03c463649bd8e561d2a4d9c9b3212226f425b84a1139126ce84a89bd136e12944d95095a12a30ac2538c30a12b12fc2598c26a127265c4e8873913b9424626284b9095a3122847c997143a01ac5cc49bd937a270425589b0885f014c217508d963619545ba508b855a0a9c315866aa11302dc2ce46738b9215bc27585e08ce319cc2f98670a10f172428185690ab135ee13c826d1af542162e484cb0872125a659c5cb20c932c66588cb30ab1420e34086f4a103412c105907f83be008a217c63d04b910a62178543085141f61de851b0c660f9a340c6830d02167283dc573039141e62b981caa0ef21d432fc8b910c1197632f85e90cb941d62d6851103ca41ce43188af0fc541c62d381e50baa41be3f0906d917221d2835c43308ad14de29e85370f2141a62e583f10872132424b50678b921344832c3f10935418e1f885c909a2125a830c5c909ba16dc2ef505f887211c282ec72f0641416e3f588c50fad41662e381db0ed207d482bc79120ab1fcc43e88caa0a71d7c307505183aa0dc20e6c6890b39070e0e685470385413e05a82b6a09b19e434f504b831e077410546b98c4e19aa355c6ab0d72183a479c6ad0d76183a2bac8f511e6183a294c4fd0a5215d428950498b8215742d085d6a08f168c25e8456a08b170426385650bb5410e2d185c1097a41062b285d2a07f02a4056859ca07b012412a503b845a091281cc04301c9) (ReplayFast.packedGroup 6 0x17962e485e48bc717242f145e18b9217822efc5c90bbd149628185248a3f140c28f45238a06148a220c3c108810f861de83e087c70ef41f144978b96125a2f3c5c90bcd0ff61df83fc856f08e415b44998b96126224ac5cb0929126e2e5849a893b172c24e47a58b9a1e923cec5cd0f391e862e687a08413173c10442038b9e080a102c5cf0409081e2e782068f3f17343cf47a38b9a1e8a8d8c56f245145be1c991b08eaf1d5c8b740b7847202da830c56f20c1412e2e7904a821b04340115241832a0e6c105c5cf041548fe1f98558a47b12ec34a9028a47707c42bf8482a08315942e081a522f2410291cc43908ed1ede3db887ea46f09a43285235828a026a919c5ff0cd9147628187450a3948c63a28743228948be2e583f10ab148b641387eca457071c0e58171234d44ee2e7913a91771ce445d52298b9216dc26e85e0a44f063483d52258b6645828fbc73923ed488e45f885390fa214a45dc4fd0b6622ea910c865117d46362e4918ca43707440f3512f8ec616cc3bc51178b82445a45dc77902da22ea07fc5c1225d03e607c80ff004547de2d991e88baf17042eb51dba2be067a461c5c7030607ca3d6c5ad02d24582392d20b0f5a2dcc58d8725118547463ed81a491872dc44618b8ca2c705848b548c3a3ee1da41c38b8914220c2c896853d0a5a47f45b147258e4a230c2b88b8491872dcc58d91db1185452e0b081c691872dcc5b881d50e4a1eb458d914b171a17143b48387170a2e242e485b906160ebc896882f0a7a231488788c315ae1e4c10886cf0bc213445be514b970a2e343388769070e44b429e910f15ae08448e848af8ede1db4307472596e617443928b1a909b22bc426451189fa05a48b090730a2135468bc819e8d531abc3544b6b8d920bd23f0c52d22591eb65b98b1b0fc215042a287ad0ed6452a4c4d1f5074d1eb62ad89890ade1eb241dc87f22c21fa641d87e8931326248b18b71170a15a48fb8a1116ea2dfc03785ad02d2067c8ae91609313156c2b887ad8f5a2e123f0cb7316361f844c49215212e458c5c2498996362dcc3f08989242a458c5c285b923f52626904898896d316e48c9498996362dcc3f091630b9e26245c285b90bbe464c271809b01ce262c5bc8a11171a01a40608387073635424c4cb1b22c6173c5078b6916de01bc2dc85df2326138c04d898901ce484c5b55163a3ee2dc4508916317191f865b987e1242a486a354c6a90c1d487e0c4820d011a071290dd21b163548763729064a4371c9484bc5b923411c965c28b71171a1da41c387250a5a476c89647e196362dcc3f08b1b16e62dc40ea8b850b9216e42ef920109de135c2718ad70b8e0e1484b5219918a17144618790a42f17248c847e18fc248563b5887b8eba17348a547e196ea158c3d6cb71171a1c960ea85a70b821da41c385d710e621d443d88c5117221f441288c30fc220dc1b883730f221e4c8b081e923ce08cc0a987250cf61eb2909c0c11aa948462d38769241f07541c5913da27a483629790578a5a415a03dc20d0312173c082814d040601ec04281dd20fd464e2e482152325482e3b5914d8b9a1d748a651ff831208342e7839f23fd481e2e79206a4131dac304c5cf073e1822903c3a10409212642a8848a0cb173c832520581ba008a832c11320c9480e27e8510a403173c2dc85710422178a8ffc105041147f60b391d5075d47ee2e485e30bbe47e62778220a3ef0d7450851f5a22220c2450c8a10e21474658d8b890616423476b509793162df45bc830901e207d484b91d0a3e716b48e251f187d610328f7c8550f9546de2d891b6a3db086c33951198b5a44628f5c16d03cd47a60b691188f5f001c43887aea3cf0d5c1d451e58306068a290c5030b7a14828f1c38907512dee0608b7aa3c321d445c87e103d1477e0c68558a3bb44443e6486590fa21923e8c83b0fa121564628854a3b70d5c5b141a7a07e00ec071419f834e14bc0cf51d98b0215e40f351d7865a079a8eac1a323a71f6c41951698a0645a28e8c0c1094e04b23dcc5030f71229645388a4a39f16fc3598788a39b16fc3c4451d87aa14728e5c1cf03cd46562b09194a39321ec43e8837075d471e2698cb2a38b05a40f3510f8b8e443a886c38503060ea48869128a38722dc41851c18b66059c8c591bfa2ba068a8dec38b20af171482b512d8b8a44b28ddc1d5231546e62aa8553069946de06081e4a36b10e42ce434b8e86183a1a4c3490aae0d2a8d9c7e710fa22fa82bd05703e546c63ae919aa35f06342b681c6a33717348cd43ada21a0eb2885d10b075546b60b081e6a27f162c2c2913ea357023483c51a98b92464a8d3c08500f6008a8d2c76510c146261b19188904f22e441351a389fa0f1428746e98dd21d6e3ab875b0c1d14862b68520a3431724274856f0bbd20e641d8838a33f232442dc8a710b5411e823919d8afe07a28cdc76b0f3d466603581a4a32f0c3c1d7519582d2068a8c9c4ef0bc946462dc85e2a31f0ccc0d045d38ac613042e9518d8b6e138c2ef518b82ce079a88dc06b034144060e887630716079c880911aa313071c0e5803d230f173c1c8880300ae0822401c5cf0722450440181dd004546162b184c30ba9460e0849068a25f169c8975181820a08aa8a8c6c905f11fae4178837118a21f43f5887b22a207ca87ac50321e9)) (q (ReplayFast.packedGroup 6 0x22c625e80c111614cfe03491da8d630f443588470a67b4444912532f8b5a4cbc824533b89ce05220f2cb7f16e64cec10b821f14de4cfc9a08a1115ae15840b485b90b5a060c4c58b7103ca4b345ba933d0fdd4d068b78b8ca67f28445b98a6f2676085c56b81d10ac22e2c8fb8b62a67b1f6c88d41e583a215bc83085df16f2134406081e516f94cee5bf8a1126762e12003c0c101760f244238006a67729bc2d6904910ea44445b191bb16e14ce602280e2a66f02c401153358872044c24e44938926018c003482b8ec622ea1c6c82b07194cce9129331a0de03fa997c8752222486a889d11301fd4cb626b86e50e3d4cae3ae931ea6534aa424353278dc61e82992c5870bbd4c8e266871ca6430f042ce531f8dc61e8a98ec06d025d4c6e43f87d1025d4c662d085d4a62f1ce48a35315872e1bcc3d1531383b60e2c3b4913ca623011412a530f84be0aa2986c061054d199e33186670c1d098613082a6a61719f43075309908a0f22983d0a907914b4607892d109094c1607881f0a59b076c966530385023efa980c84710011bb67e4850d1cf51b9e37686e70c1d4bfe1e2816d11654bf60e881f2a5f70ff42ac41e581e2079297cc0f1250d4bde3ef909510aa4b5696a81f0a5eb18cc1ef52f3a0de175a978d1650bad1ca63948746a5df029c07152ed831a072a24ac3f109294bae89d90d8a44f02441b29226a4df21d488888b724dd4ba62be8458a5cf22fc972d1650bb14b8e2198868a5c31acc273872091271e9c44945578aae071a96fc0f103e94b761f5924e8207040c01152db8416042e085810f004541de076905f899a10e483b4887899a417a2f8c5f1110d4b6604581c2a18f18dc86352d790b621e296ac53b09054b4e2a4859ca5a315fc0f8529d8ad616f435984df0f720f3c94e52cf8aa61272207c3c50b52103c90152cd8716230a965c04707c54b26240919f0f1d4b1e0c180f103421f6c42c52c58aae0812960c1952581497e0b5925f257d4b0e4268408a5830e6c10252bf8b5605ac39c8512a57b06543ae839f06994aee1e181610a3d4ae60208094a56f02e423c52b58eba0e7c3d252b388b24ac642887e4a55f015c04a52ad812a4aae00a8174a553216c3f852a7915e1672952c7630f1d4a8e076812aa543010401d8474a53f15fc22b529d88e211d421e929b8086038a88fd11f033d4a661cd9258a52f1aac21d8470a52b15f43c752938b021e428a4c56922911b66307843f0db21252948c03d012943ae00c817490b31fbc42c90eaa51f14ec20451638e66458a946c68109221102945c3f1092d4a2621e8472a50f0fac24152858cae21b4445528380820f82880c19722014a060848498a4ff04240a6527d830607440f850778dca1262287d0770a1d49ee3c0859ca4f3169c2eb81d110e642540f841e583ca440c0f8527790ea175293ac18f004549ce3b18790a4e3166424e526fa3b21de2936c63307c51d3e21c84948e931d3c2fb8748a4d715fc24152698c3240ea933c5d520ee144a0afc18f02bd212e425840890df1fec81d47af8f5e21ba932c5ad02d2476a931c75d0f3d49862d99146a4bf447c0d0525d8d92496e12f82faa4b3097c1a852578d0a0ada92ac04d24a718dc12a52518ed61e72927c4330901493688888a6a497169c923523b90aa1202915c4550afa1dea8fec04b07c51eae3d580cca3d3097c1a451878d9e12028c2c62907bd1eae3d587c2a2fb05848b65177807a010428f515b832e016c2ac51498b6a177a892c68d0ef544060c88022a1e7065445c509d87764272875c5c3247543662b6922aa1430d648fe50818b5a47a2401c195100541d60ca9186a0e316cc88050598b8245f26bdc5c122ed23162e3915a8fd716b48a4473f8b821faa310c6210e7d22e62e79080916713f483a48b18b8241c2456c5a12249229e2d9918a8f530b143d4489f8716416244ac5c12309091631182449123184c86c47fd845e1ff2442c61d21e5220e1da90ea90fb09dc6bd442f84fa10ba2edc22d214107d62e381f484af08bc12b431d8b82176a119c23306390ace11882b287930eec1e443cb87760f2a1e6c3bb0799091e11682468907170c241451389fa144a287c4fd0a1d145627e85148bb317042ec47918b8a1e420fcc5c703f107c62e381f083ef171c0fb47938b8a1e4a3c7c5c50f1d1e5e2e287968913170c24444878b86121a240c5c3090112162e18484848708b4121486b90fa21aa3f3c87d0fcd1eae45687aa90db22cc436483f916620fa3fcc8b30ff12206459889490a3229c42847cf914e1f3a3d9c8b90f65213e45c884e90d323144344825918a2092416c82d113d21c64168890908f20b442347c990e21f223ddc8710f7517c645885f08f4f22c43d345f1910217c2437c8850be121b644185f08b0721bc2c1486b90da160a434c8690b051ece4358582800f1ecc00347ab8f56001a8dec76903b646f2924c63d04bb08bc12e45d38b82174a0f9c5c703e5491e2b285d58b821752922c01921b545a62b585bb22d1490e0c482048f2b17143ca451d8b7a14728bfc5c922fd487e2b9921ea43b134c90e5229843e46a28c8c5cd232140f601b903c937b18d44de50a78476429a82ec23b20b9094e11a825287bf0ef41ef43e5877a0f92398c5070e61413e11c904e82bf14240af424f846a093a128c23504a1) (ReplayFast.packedGroup 6 0x7223d4c61d0f51207e40f8232a8bf1c8c0a98232a8bb19e4159407380a201caa2dc25f054d2cf62d29312958f2b1c69a42e3869a0b8c1a74ac78b9a173c56385cd0b9e516c564838b1679516e2e685cf070a0e1c56754598c7e0c4e1899457903651564038258a41f16cc3b2920ea88b014ca225453814a0acaa28c05304b9513e3fb944da1860962a25c67b05650c5608b831496670154a224ac796562b1c1c48b32a893015412e54478c82172c2e6867d0e261bd2a22c63f04b9510e0538114a88312c42638b46a633157498c543fa3c21762a1ec5c90b9e089aa1dc25d28731964a1bc8711015203e4078310a1df43bc15954358ae2178aa19c3951e7e503c04940cb80660f2485480caa86300ac81d542f814650a2a16c031207550ae20d90b2a85319ec18a880f901e0aca85ec0552179427e18a909f019942f631e8315217a09722f6c5e90bda1a82a13c8470f79509605182b29e7f0e5479f505982ce0d6c82c517f8ae2086c8bf539787d612a42414fe78ae208740e34f3f84264e5a740c563188131267408e891e7e0ca47f34c31986230ac2548c489e6b0cbc1928f1e9d035094740832f1e69509619183251cad508ea11832f064a3cdaa11cf4306523fa2613c4bb095e13046134c31894612d461854219c963ad41978ee4a0173a6c7aa832f2015507e1ec8470a54f16fc953541d883a18a402083e4a837158c25485d4815f055c0578022a797158c9e554198ac60c728a1c52b0a7617548a181f2a82f06541c8821304114fa646488cb10b64594240852b0ba93bee2d38edba26e175a1f1c0410c5210741f142d18cfe18c416886c09b033bec76d87071ded21e645288789aeb36041418279051e35d26c0d3e9051209cc6c053e9a7d235daa0ac00d01c942368468b88a82706bc04952678aba499aa08c7d110fd503e1078204a81b0304098540b8996177aa04c21d242d501e02290a4a80b2a1405f899ea8070c944cb54018d0a0b5a9ffcf3d20020b747014dfb85760afc15e8f311fd20b746fd53fda07e4a6a9fdcfb11f7e0c9c19283231fc639ec9b58f2ea12316f43a2909122cd4fe67d48fb306d63dda840c1d521013d6688892769e373c6c7ac82bf1e5937666ec8f5905963cb29fbc32b1d494fd67978ddb05963d6a9f9c36b1d954fc61918eb4a7df3e541918f1ca7db02dc34293eba09e16727cdcf9b1f8e0aec15f82bd1ea2406416e8e0ea7d309f478353e7a66246ea9f2cfb11e760b247fd51bf8aca46fa789cf1327ca3eb415d8f36a7cb0afc1618f1ea7c700640bd4f139f123dd41648f129fd7169c0b391da9d0b40fc9d980e29cfb39f47428f3906663942742c331065e3a1273ecfeb1cfa0cd479853e18c62093a9efc04302f54f762d880c703d54f6e2da85690bc507b65b780bf1339078e0f1857b03d91abe2de86af0e8a1e229ecc48527af15dc2ea53d58b4617529e9c5a3097617529e8c0e71b95411e43a884f2222169c82353cf809214925d1c049009a147a5b2c5fb001e18340ba874722d52d7e5b286970d2a2d7a5b2cba30d322d929e6c5a703d14f2e2d285d4a79315f424053c7841216642aa849ca78b44cc3c753c38e564f063168746a773459c9dc916aa77f0ed42f153bd8e8e18cc28f53bba2d6459c0ac93b9809605d224dc49b093215549dbc59904151ee62b587b8a76b030470753b38086011c28f40f9831e03e2865c2b7016e432a07cc0f920ff063c1048207032641fa9d8c75b0f45021e07d8101004501f6043807d00450b7602282dc8f3f45cc374c79f0dd21e82820c4c320814ebe2b285d6a723084c9c8517b8ed245ea9d6c5470aaa10aa9d5c4710b2e473a9d4c2c91e2d4e9e302874aa6e7023c9b953a5a45a0dc20c7c1dd031e08129a9c7391159057e0ee815e817b060c9a94007817a001a9d1c2c7059a39da9d0c87501fd46fe0b385a7237e46ea9cfc48d09ed4e7601d80e4a33b467422c539b8de63192890c16b22414e662cb87a0a4eb064c93a5187896e10cc1f59186a71f4e3c5d85397820a081a9c3c5b7270d4e5626c85e4a72705b47245391872a4b160828208a2eb4b142f185450a8e45d2962c58b0b120e6496283990f3d273e2e285c3139d4e3e0b38e4aa71b0e54104535b8b6e4d6a9c5c56f09d6179a9c4c1d111854e1e27285e4a7071a549c15385818216c40f453838eca1dea9c0c56f09d2179a9bfc113040d4df61e28eeaa653181436041f9a65207e29bdc3970f454de643588bea24316ac89052c787d64b1a430c8610a254dde9b78df705823df29bad02d1fea0cac7aa47fb8ff61f0a8d2c5610b561ce48d292bea6e719a42768428a6e3151c2f1536f85760b1c6f5536d8bfe1d2a9b5c04926d318d412a515983064564461504180d64102963c06b258d4d9e2bc85d68827107c20985588c8b19143218558a6cb1684289440f896e103a9b1d345145715742b0855f14554d1651b856518ed45ee9a285d485bb18c416e8254a08745ec8215361878a480a9afd221220d4d7626b85e4a6b7138c2f253598ade178a407c80f10314d5e0ea85b303d1355e6d38d570246388a9aac4c70bb1486e2d3921aa6a7059c82c53518f6a1a829a7c6a12137426c159534d83aa07a29a5c6b3110d4d263ed9194a68f01a40d05345a43221ca9a1c069033d05f62df86b308e105e60be800d02f1))) (q (q (ReplayFast.packedGroup 6 0x2fc0f454bb81e20c3ca5d54b9861e03c4a5c47778d2e1ddaaafd3b301c955761eb917727662e8c0275155a2aa07caaadc6950b66030425f81e9210f1f943f488511182421a96ec4a125b955668a7879ca563097c3ae839d06a1115e21992b108ad555e1aa8161235d55563798baaaaa70c3c07894a2aaa3132c2f0554f853e09325b2c01f16c955361ec9478a5874b0c43b554b8b2e16248b483cf0e5218b423855498b4a175aaa3c48b0ab15516379879caa870e8c1bd50f78a3e43dc8b55541830607c2915c5af245554fe8d981e8aa7b3b7c6b982811d694bde078843325ee07a2a9dc5b101820c3c0f491f5075d54e618583aeaa6f03049599384aa3710cca8d55359bf2365c08c8e2ea47f1d7c91f52a981e210cc95455338b960fc428387590ab154c68bb81c8aa5f06341b281c8aa5b16bc8a3552b9fe63a541948f50aa53135c8a4552784be0aaa1d6c3ad03e954962b7952389a2177a954c1f72552546a98fc75d073a4c7a835c4a720d5548607884330b5e171c0ed83850eca07d497487ed0a6a1eca9c1c3852705547e1e18406aa3b0184a8c551b894e120a97cc4b908664be287ac56921e954662b783f109a2109a870c3bf21c1545e3e5812eaa2b15a49d994f4a5d3171c974479d8eba1e72974c43301e2129c97481f10a621ecc3f6551387861ccca3c486182d62182a88c75d073a1e8aa87c0ed05e5193e11780530c9d54363a2916a89ab1354659442d811e10b2a85c43310aa21a4298924ea85317ec3068746886b10d4a1455098bf2182c3a355078bf2180433555058c8a19aaa81c18d06a1540612f94ff86a20d243ac90daa9fb33ec66483291a49431e02690c6a9f70f841ef90b3008218a415754f98092094a93fc4d524fd53de3af875911e553d62b490f524da1faa994c5f7265153ce05b859ca9e319fc15b54ef86720bca35fc6250cd617f435f54ed8a8a151c1a654eb80ae024a931c39324c553a612f94e786920d440c890daa9cb060c98254e386463a0aa70c75d0f45404e7df90130e0240322a0c5410b39537e39594c4a9bb18b43178524a9b7128c9ea54d98c620952081c109196503f607e8102a9af18d412943f987f212725b5c25f16d5136e26d86e52501435e2e583f121ad535680a83b51e09534e05882faa9a318dc98854cfa0da451aa66c2bb1d694a8e03092a2a6570e4c99554ab89a652aaa65c4a3182153260f880ed0939531e1e2901e8a1f12d41e2850f0ba9531631a8746a9871bcc3d28597093212741f884faa9831a743bb53a78bea4e9a4dbc4b5136d43361b090cca97f47948bcd179275d52f68bb81c4a70716bc9c191c307554ba621980f103e24aa424150878ef615e4974486d8ebe0fdc84346938d2a1dda347c6930d1e21b2a5dc1db29730e14a5154b7856e17d412a54b5877e14142ac54b381aa036c01143f58202099c1fa546b9e923efc806946b1c1152c6803901108a6382278dcf1b295f52bc16482bb1f4552be7ee82c31ef952b62fa85fd0cdd155e2a285569b5b36ec6d682c91b613f062a4850721b60d3a22ac50d1f810fd61fa805e80f313f42d487b280ef01dc0008078878f12dc34983c708a952ae3728494a953063404583650395529e1ce875d031a0d9492c5371840e08242c59370a517042426a928aa94b06541cd8208a84b13642f085430a8e125c2cc8202a6c316a49b050bd84f242f2890c7392241504e2d79382a4bf158492f440f8abe103a059c587016530c615e9424984f309c618540f807a504a933c5a124cd44760e8911ca81716dca0552bf8312503a903c195240d09162b092be845b08b41224885806622123f5c5690fd550262b89408a2eb085c8ba451d8ad614727f3c363031a3f9a9e4c6cf27921e4a997c16d265d523e1b88829104e1fcc463948ea94745540fa54a1843a4f6a86bc50321ad527e1f58480a93b42542e387652252076c29a8868a51b1674059c0b32519104602d841107f9526e8fb8581117552662199396a78b4f144395497821213c2a4ac23f27e9218639c8860a8f315a42da9166884b0ef41df86010bf215bc2758425084e023c33654738b6e178a746c3bd0c1617e42b6874722cd396e2af89269b0739f474683231cb535d6276947890fb35d4a39887d1e1a0a046c15493a75a41e2a48c7850b39523e0ed948d8716522e3c894898a7a07caa43c011003a038c074948589ce05f2a41c323290351fc7c882c91eed51fe15d82c31f7551f62e68505077e477e3ae91dea5bf0e2c96f547b899a05f61de83c102f951e61de83bf011a15cc2135477877a0f042df86b308f151d66f88e05057e3792a39cd751b263ca41388f62a8e316848f093189cbf492c83791ba9ca339c4728826d1cbd1fae2da851e8efb15843f547778eee15e43be43e7808e18bc1f3546f8dbe1b6c307546184be0d3a217c6cf182508be117842e99a308e415b8607004508a61148ce0999f333466882bb199d50be2e485510b9e1504a3081c699b3333466c82c919a132c6678854d0a9e15442a0942f196151b668682cb1a4d5156a2a8810a8d70a0c1638b1aa8d30b3469f54678d921c6a128c62b054600fc128542f859a34ba64ec72514dd326e15e942e9933327464c8ce7050a326a64cc28b04fe326264ecd0d19da0a0464e546585f204e408a546383620892a30c227027e) (ReplayFast.packedGroup 6 0x14343918620accf599c19783291fd9599e74783231d0d599613882811ec9598e72583291dc1598638087072069597e0ab81e0acbb1b3cb2055e3831a578ab2dc5a10b46169c54f55e38432578ab2cc73921015046b159115a82204b2756d11521e93aae7568eaaa84f185c2028077284e0f22b2bd06f2449595645f9165263102be0e581c700ae00f405756538a12140c0bd5651872a0eda93dc78724f51c0e3818fd90dfe3f4a381c7030e02409a2abc60b0022436c0bd855706994e360c4820f271952f62b681732979593e0c493909eb316bc0608f5926ad0d2e2de86af06961e22b26c617045e0f2441f8804ac9714bc29d840ca9a7534c15b419b8ace14ec0cd840caabb15acaae564991821de2b23c687056d5916439887f104a20e41b883a9063657d2b21c763071207448aa83ab0a7a4862b20c85522664a52b1fc5b3222222dc912959f228d58f63ef88b5244a4984acfc1612b3d4ef62b685bb277a45b2b1dc2cf2c46436c00c94b6ac7300fcb1bc62b04a558d605080ccac67016414a80989d5f3c847a082791e113aae7548eab051a3abab18c35b14213b8e729832d1e8d3ab6756828304fe3b8a756ced7050e3b3a71fceb31c7e1434756562f8c9a4beab16c1671189506e42a9095283558ae2d184bd0bb158a62e185a325c5589e2de876b0f11582e7529015065e3d72ae6c15702e91d3628185070e994d9626195cca52b121c24285392529161e0839365042a161c2c584970aaa080aaf1c3632355122625893d910e6578cb0541f783ee07d429d853d0afe1604244919f0f2d58960c482110411588e006800b059e0adc30290daa13b1874229909c983710141e44bfb822e2ff45fd84c5183558860e89154ac3f0c3c8e49354a24714b4891561d87120d641d4561b841e06341b19079011241d2b0cc5a70bad57460b488c4a993076c1c281f487f305fc2aa94c8822304441fc520d83b61da4906831ca7b3215484a95d0a63b0c2498e452b8fe24f6442d852b090d582e2ec831d0aee582ab0bc5a50bb1509643a88b727af1694aee510d86b244329b2c215284902ce2cc80b2a64f0e5c99353618aba4d9297fc55f26c13a162818e84a13b00cc84e52df8abe4bfa967d2cf0f45450e1c581db01e212c496f914327ad1c7e38f84650e31585629c87968d1710ec34556138b4a533caa456118b4a577aa46c1db226642543b4948cac1f1ce45f4560d87121b3c3ca560b8a5e564aaf1c57b0bb1564e078959309094b4607884b12bc617641c188730f4a425442a86c925a1559eab3887eac1312c4935541989865062b03c357075d578e25885d924d621ca90cd219105d1e5684a91330f261e542c09488a6cf1b24af14d7b871220bc41b8d7b226645949b385368eef1ce43bb5605823a17620cbc19718c555b69b4956d04a9580e1e083bd08f158063b1877aa31f463c0d255ff8de6578a9e4c7950a724f22461c7d70fb6425443b88c287f310e41fc55fda2ca1fcc461d3af0af6230aa5fc565297d57ee0438148a4d7215484a80f103ee07d429d926aabf3060c0fb5135898e44d2afbc75d073a56acaac5135a26a0c72afac355069957ce13382f2a643141499055f18eba45b41ec85472b5645caaf7c1af055957a6263831c97fb57a44d184c717f957b60c6836528c157ae040952eabd3130c26089aaabcf169488355e58d66137c23855e38212133caf0c4390931577e836877aabbb1d94aedc6970ef5576621c84cd08ed575e03081c8a36b172c8da52d590aa42542c0857d25a9573e1ed851ea5a3573c96855d5907e222a968c4b125a1574607895d0aba70994a7355d1a5a2573e29d8486899310e42648494ab9b01ac09753d78fe2425442d887327ae120aae5c4b10b461754439909510aa57229bdc75d26f55726219941b81e24b529ecc7f1212a216c43993d887a30f4423852c389524b0ca0d43f787ee1562a65c4bb299548c63b586af24621d5c8a255c78d9e2a2a94bc33303cd198e0b48512803f003c00f8174885316fc270808f22d20f3c3a184290cc64a5c33355c581da496aae1c5f721b5570675a826d1d7556fe89695a7ab4e0ea2adec159009205eaaddc64105e956e61668ed8ab6f130418e55b58c6e0f928bcd15923ca15ec8bc471b85da1c6a416c82d10152d1e2548b46ab67147c936916aab634bc441b556b8b7e037c35e956aab5f012485242478fa6091aad6c57302e65572ad5c23b046e0d4aad4c6b506f1569e418911123b121e643c8710ab4b1cfc1d455a3a26e0c728d4c5b9235156860e8910eab3f1ccc87a43f583a2059c8ac419781da41a203fc07f032e0fd2aa2d54517b95676888921aab3703ec0a6559987d61284204462f8c5e18b48b35597a35e56560b0921aab2721743fa81f0ab2348948ae91e4ab1f16cc34e95752b1b46cc3bd558b85720df2ac4c7330a45561e076814aab0b4cc49ab5583ab0613042548c60ab0730dc2578c2eab0319fc827557f8d1a51d416282cb1eed21862d58860aafb22fc8b285d2a97f1694a5f522da45a0dcaabdc0c12af30eac8fad1f503d155d62d89574aaef161c8315575818e07a2ab9c59b229955c60ed948eaadf139c23a47b182a61ec2ab6c3d90a4955ae21c84cf08ed55a630c8246aacf20e41d55565861e0eaa410c5b709c617823d8c7b11041558e0ed92deaac3)) (q (ReplayFast.packedGroup 6 0x187412883ff04d61a3415c96ef1d7a5bb402293691d924c443158ec50e0e1974445883f1d7e39041e58d6b011e0244b78916902f13afe01b90de9c43517c753804d809a0ae49294c1b91161ef641f83ca88d70cb475f8339045e3ada128d45f1d4e1a3415c96ef2dda011485282b928be3a9c34696ef2dda011475e93691d92186c1288d6b04d611ac40e862b0c6e3b1476184050e0e57541e5c02d080a0f2c60d850b088605ec00c90fe88d70ae4a2f8ea70d1a5bbcb76804504a235ac72080751d8642ccada846b2ad901d6014826b0572517c753868d2dde5bb40228ebd26d23b2430d8e21108a211c44787bd21a63b040ce8075080a3b14a24c62b2621434e135829305423adc762863d080a1c1c32c4e2180520ae4a2f8ea70d1a5bbcb76804526d23b2430d90df080a434c7624251a8be3a9c34682b9007e094476286132dde3af4b7687072e0209ac14a8eb70c7a195c44490c328923884b81c13325dd5c0615c96ff807e4292a2fc2c905863af2a1dc2730c7a0154a1d4077a8be3afa03ac07500ee014408b92ef1c415bf615c8635262250deb7796ec93cf20fc43883c90d3219624a6c50d1dd52516a1b865a8187253406180c7128925364a680bf13cd5beeb7d80bf01862a8ab7dc9c3018e259ab7cd6f91b860aec6e056f9858e0af47534a9fade65bc475e8a9f05721e1c1bf55d5abaa197254fcdc505823aa431882b9153e5bde3c187472deb18143624a9f857218c440e8e4329b23b749e7804d1da614344e880bf01862a7ab79c2b901cd5bc615c96ef01ce5bb2b77d6ef05960b1475e56ef9d8e0af476c56ed9b8a371c15f8dc2ac5f099cb1756eb842a5b8ab74c10b117149b68b5851f2a5e489c020926ca147428c29156bb841a5b8aa1fc38503b65aea3cac3890f294c962d381d5017e50fa94ac7f5119a1fc442d80f10d9e4a5224ac56f09a24c9424a4537918e1fb43b4853722515b9e1b1821d076d59160ea9644adcb188c1e59301a60208b2249c38707363b9a033c06709255b5eb6b92fea79f01349e752b5a40e166c95a56e3820a5292b70c5ad02d20e1446256df80d612b409556dd86c61d741a85153871252348a956db87d612b42435115817244528ecc1d122aa0eac29e882f106244cc88891d90f215b660b49202adaf217c42a92dca447488c3bd46638b5a198a9ccc16706b24e640f187e322221f6c418819f02520eba9ccc127024a474e1d791d3033d4b3e9cc92ceaa4716d42b49522adab00ec04a96d380260392b68c16103c55b3e10b9216ad9b16c4060906aad9716f42ce51b3a36644ba882c5b307120744b21969b223a5b1c08d8333220a07d2b64c7df222244cc43a835f8f2214b42eb4185830a0d7ab63c1d1071207a43ef909522664bf429e9272ad8b54fc88341eba36607aab61c383076d59b601f81c2abaf0624106913b2cda469a88ad1150bb104be1d7812f06aa575a04ec0ed0236027410556c18de65a2a97bc1d10182129c97b55c9ab921f7ab5fc6f30f41565643a91112b295af604581c8ad770d64b5cc16b22b11386341844081bb16642c584e107a60374239568983125a22a7cc63529f15ade11d82370691306e30b8c1a8aab16ec1e78470893b0e8408987a50b2e166c24e855504150d7e193835ea0f3024483c56b582160ba40c74d519aa2175a9f5c0b70cfe4faab59c4f722d213e2b58c16121e95abe1918ff8a1df19e4a1680a321dd583eb078bf6ad5b062410156ab8e72313ab54cadf2d4f2c5439c8b08ad4b371408c8d6c80e3211c3de8070a3bf17348ef56a1ad423aa2b51c2c51e215a8675e82c11b890ff66118c190e722e5a02dc41500b60ff2b4fc92711ea1ce449d569d99222eec39c8c7cad370e240e88763225a14f488754a98ae2086ca54569981c6514607385bf207d07e61f584ad01e207e28f5c5ad23d543b625993d8904708442f3435f86be208c119461580521854202850d0796575432d41ab837e06ac2ac503b80565144876903aa85b187c166942ca33b16cc0609601117e1f9c429919cabb72154899924f0a721e3aaa8c5b72aa14f562d995daa0db41b49ea548f83b60e2ca47569782ce4ccab4ac5b32c595a4e93185892cd5444e0b39112ad231d9482855b1ab620eaa978c52d25e15a3e12f82f6ad1b044cb45c4cb2bc15a2610885712c4a02bc102529385620b826bdc3572a711cfe4178d7b0e7e44cc2969292a41b4834a468872ab470d642b295a2ad0f0e243ca9152a587158c1f592c2ad0b45dcad956838b6a45dca7a568181b20384011567f832a43428c0c4a327aa58a443950d1840a460410547fda1a21ff2965d4dd0a4a45ac236856b25950f9631483e4a8a719e4a29567d889a100c1e445e78ae2179a759c329065a3acab3dc6b708e959e620e966eacef3bfc76f86fd1e0559d601a80391d2d108e0e0842301351c8e0a9816e84bb107c33842338e4608ca002c80b102a097400282b2ace706543d0859b041559c61c488c4acdf18a4337519989d615bc2ef50e1843650d2213c5672331020e2b990e10046020c213537f872a4dfab36c13b03ba080ab35c21d2869447e88f92feab93215484a81d12b91115e2d890f528f205841e1845703c5161e26c8586a51302342b985bb079e1ee427095ad084e05c487080d725114fce77393f31dc159a616190e48c43) (q (ReplayFast.packedGroup 6 0x271a8dac5b90bbd43c607f816724dd414e39590a729ce00848295067859e52da618c67918613da62d29655262d3cfe26393249a931f7c9c24b89823635225becdf11ba60aec6f2484987d60f1421995991092120a459c1d50ace0f14060816911652dee17f8f2096f3508c7454b75820a3cfc17982fb03be495a538c5bf236922867b496ce907f1b24076968a90171b3c45043cb931a2dec538425b9716096c1e547bb82ce474a1e5d20b1719096e5c58b7904b62dcc878825b16e62de453783cb23f22b5a1e5cb6302ce07bcb7587bb13162e248cb8831106644443ed81e3033e03040358b7484b72de412d85b907460e3c41f906703ca087c2b4914916c629bc0b383cb04be0d841a48e8f113a4eea1e5ca6f16c6059c4c58b1b10160f2c0348e8f16fa366c2688d5aa0cf3b941b0880a907f0e3c1aa83b706aa0e3c1d18b7904b616e40f2883f0ad22d8c537816706b62c6c12f834927762dc444e838b1d293b0e089905e96f3096c508488f80d6223a392c26f1f71096e9bc8a6f03a250243928b731d860e242b885b916c6096c5c491b7061e2df4b4394a323b21b24076816102da419cb45952f2d0a2dfa12dc5b9231a177c12d8b78a72b1da4ab8537994de50243928ad706ca0e6cb5b88ed2d113b0e4c59409295232725bacec316e91eee0cc8b6306b21eea9aec769220543461cf81952ae6434295bc68d256d370e6e1962aa6970304b15906f03c54bb61849606a55b0d8c9765295a222565a929c5d70a5e44a28dbc4b3236d47e60c183892b41470689988550d9e12cc9e451b7871207da8cec4a50d2a1d8cb0086cf2bb622d28acd3792825447e187919707560d541c1968883ef1b3c94a80f103ed446e34a84bf2339440e8858792a1e30d645b150d38b164502846c0c11b95416e0bc8e4a9ed3151c9c8484b8b5a159c42596d8911f0d644474f6186b205ac8f24ed383a257248db4ec98ace446a762c39f29c13b0e8308b789d8316dcb354da78182369a75fc4d90f793af65d193689d6f1d2c3c44ea783a21df2720c00f003e53d2711c1d12436440c0f94e218aba42026e1d06f2709364e2df934a915716ac4554d6f871e0eda6b5d15d0341356e01e92ac9837029c81c4b69871658b254fc82520a1279e0458226928b3da41418f609157157c28948a983e221cc29785d480bb0174105404b80960f82447c16b223d211600e802103c24c82421c1d123ed20fe10b8ad690170d8c50883a316360d542dc83cb16fa20fc4c5806910860794a94880b061a2e22421c5b9242e4d742f2935904ba423404d8d6e907f087c9ca43cb8b7228445b1916f171a20fc91483cb0d9e2e2241fca1116c62c6c4c58069107e2b5c0c18a6f03a2059c982905b033d20fe58d8a11131601a45b196cf042e29bc2b7856902ce026c0bc8d5a907b03c49ec95168797087c8cc93db270e2dd45bf83cb16f1202e8a4952309ae026c338908d1b25202685a93cf21491f7610992068f7b086c2f347bba12e28445b18b7515ae159c5b4898b14de01ac0b3819f0fb2444432f81e3017203045bc84e30d66452423a8b7f078616b4b6c47a78b5a574212dc4d704b51d062d892f68e7b1584a1f465d83a2060c8e0465b83a2456230ad3db23f245222f7c4ab293d0f2e0b596d684b716c497b8b7c80ab015412d80f70f922022118c04721e104862ce876b210501d602293690bdd01ce0398075058a0afca2f82b91d523b4ca688dc480e701d415f945f00e63aa2038c051005a1874201967d024201c20a0c231014a01443d3407380e601d415f8ed700ea0b1434696ed05725122039c3c300ea0b1415f945f057201cc1ff8405080205041e58ea90c2a0934852803f1a91185614f8d6c82833aa4024936b1b8a35b476a814101ce038c2348013003202540bd81b722cd17be07380e308d200640bd817508d715b48b343cb80ea0afc721945f00ea0f2c15f8ea8879701cc20084050c3a01d416282bf0d1a5bf476e850d1b8a35b476a8ecf049a0504199826b052a5bc475c84430c7a40f442188451156223c3a086970cad094629285bb01cd01ce03a82c5057e517c0398ea9049a371203bc27d04a101ce03a945f00e600b4135861d058a0afc7548d6d052a0f2c75c863d128a096a039c075058a0afca2f82b900e617bc31e8ea91b8a3ae40228293052a4da47678d6d1dba01dc19983271c863b340ac834702f605d42b681ca80e709ac30e8075058a0afca2f82b900e63aa46e283cb008a35b49b48edd0c2a196c60d8e4280e709ac235861d00ea096c32e888b111e20fc3dd83c9088609ac03a82bf28be3aa475c8a9f052a045c0398d6c8cbb09ac30e865a88d7187440289e710150f2e15c8ea91b8a388c01f970284a318f4202802d0c3a59341178699287101de30e802d052201dc1e4869d0d321cf4454865c80ef210c42288ab111e1cf434b865c80eb0f2c7608e211d861874128945f1d4e1a3415c96fd00ee0a7c1508d6b2dde3af476280752dda1ef486940779d9218741ff90a5049a093c024803f1b8618ac7208d6b08a63b142868ebf107a430c3ee846b1d92494c13e8eb7067201da929cb1f22d22c8a1e5ce2104a2517c753868d05720d541e596fd1d9242941278049007e18ac7208d6b29263b14199829121bf067450047bd9116390402287bc8797517c7538e211d86) (ReplayFast.packedGroup 6 0x24ec47281d50b66249c27e86c5123201948ac89330eca08748d889171cb644928acc93b124e1d942ae9125917623d2846c5a72389406e1078399032a5b7472fd2b505de08223d6c0ff0f5a21d265cc7df212a39f2653c7eb28f2243e0b08733196d14462dc85c922ea14423d6c5b3077a0f0488888b703d24adc3bd44ab916e44442d381d50eca4d5c8c0877b08a634da1dcc399257d01e61b195a080cf01e44e892f9121d0196032890d123a019c49383b91266168447284ab126e12bc2ec887310ea44cc88895170f5a2504b1b88dc895707540338927077a12ac46984b128e202e406080bf123223b426f967a895735d446e8425a6621eb21dcc91d121a019425588dd0772109449b43b991ca0754008801d1aea425c05d88d3127624641dc87650422329a212c8e503aa1bdc21288d319720844a5c88e899731bdc21288d311ca004400e91b11232039484644ab80ca15bc48e890d00ce249c2559097126e23943d696e10fbe23a4899943f0eba545c4a044ab921a019448e8067124e24ec47285ab0eca13f42e183bd078207543d687df0fd221a44608433123216dc26e912508e1019e03384ab126532de2d98943a44a1fa446091468957224c2da8f4723da55cc84b88d3128224dc203c30f0ed20e1c367910280cf15ac03388e503aa101c49d96390eca2464a7a84a30a4e585c7ac887511a622dc6ba9413126d101e1de88e50b4e16f428f816122c21f7c888913310ea0efc4a085d70ed20e1c296879080cf2374008802102ea15ac1de851f0a4623942cf85bd0e6603fca67893a80cb247403280670956101c2de89371266245c257894311ba23942d38cb59cbe23d24a1c563077a15b4472851f0b4e058441d95b691d74f4c96b92dc880f24340328067080e12aa287c20d2589101e48e8937126612bc493931910e644cca8b89410ed6168448b8563080e143c48c85bf123a24dc49984af124e4c6443991332a2e57244a04407923a24dc49984af263221dc42688752222168448b856307d623944a1916111d6143432a84069287247449b8933095e4c6443991332a2e250443a91110f5a529c46e44ab80ce019448e84ab126e24cc49d8927095e233e7b488f4895724dc48e83bd078224cc48b893b095e4f2c3b285a510ea22dca09877b2bba246434688ed0b76580c23880df09f1019e032890d123a019c49b947d0955224e1de80110042233a255c5c9122e12ac44985b90ed656d2467c1750fd5224e47288dd122e0044010801712761d744498177124e5b840b488e9287e5bac469809500d635942ee8d72912715a4b1f943f0fda455c47446c58eca170c219915880cf019449b860700ca180437a890d123a245c472894103aa0e1ca8b86cf1192216c8c3891900ce23a41cd901a80cf545c46587f3070e4b34aa988dd22fe234a032c90d123a019448b806711c90ee648c88d31276548447440678772019a288c76b10890ee627791490f7a0ee446e89272dc224644748215270d0ee68a487bd0b62396c46e8927078a1442033d31f01761b1403340ef80d6476a033c011003a03940ea83eb0b860ef41dc8017119e24644698941086612842d880c1270a4bdc3b487df11d2329c42a88692a16084424184ff0a0232e465a86d30da2025446e80ef0c3a019c64b46c58176075434686c5093e246446984330b6254da362c68d0176075430385f911261b143ba825b123210cc25085b12aea031c95948938176075435a894300220074072891911a616c421985c3095a4e1406087df196e21a205dc3bd00220f0400e94e480cb245c486891d1266158c03284330b46536c439885529324b7407686c911ca07544498941017657444744893a9b621cc8998769070e1e44299918081774c4ca4e8941242a24ea032c919123a24ccb2a84a90ac61bdc2e183b911ca07542d3831d10ea444445b916103d200bc05c947711a602fc05d88cf127623b43b287790ef61adc30d96030b76249c27e850d02ca1ecc961843700ca224c3505655877a2464a42837d2c9b139c06f967aac7316ec74643bf8a0a0efc2b691deabab120c36495d4ac6f14141df857323bd58b605c9356ac2b13bc10a9098ac0f1fac9b59478abab03b4ae8c39f2ce557262e695b58c122112ab9c5cd0b721dac9008844a9cb16dc271847108e61adc07151e183aa169c92580bf23c13b8e0788769096655ca73ec1db29c9360e6c18e7d064e0cac7714f1790e6536a6f3cde71e463c5c15e8dd4ab43083cb2855998b361e226d3c0f11b4d235e1ca92be80f310cc0ed85c30b5201e497487ed259a235aacbc733228d4ba60c192e8aae71fd446687f110b61b3c1c59615090d54e6b1087ed060a444441388b706e6548e3b285b326ae48943bd802f014603343df945c994f045c2e18443086616c49c280c101ca1f7c653886892871da43b28942aa2f0e1ca7054f5894658a44399616a9c31da43678792a9a30d74a9c515f83a2457c8f254b58ac22182a4fc4e302f951f62b8947ca92715b428f4f478b6a3a326c1ce7d1b060c941948f46a8bf0a8cb1c544984265b8aa1fc5cf032a52d2a1cc55f23ed4f3e2c9858f0ab1379e6f382c705823de26f3cdf30576379a9e4c9df162e31743a08c72a6f301bc8ed526f8b4e397a92bc23f1e4147e65d19636a3b316f48b351d38b6e177a4e3c0c7017e))))) (q (q (q (ReplayFast.packedGroup 6 0x4768178f5b0512368a018c0310ff650b2018c03108a2047406645db82ba429a190c3210d01090e16482cb1b81081e194832d1eb908062dd95ce838f1bb47f1404f89ea51cc27c40419eca0b1c1648ddc802f090c103826b2ca20ec46d98017056e17d42fe867f0d0a0bec6d38041007621f4027866c8083090cb2883b11b660adc33f85fd0bea2dd400b8201040e071c75d802504d63ad4138826d1db2187c6fc8e7b1b2e0b34020809b0bb63f241ff87ff08a64c220e3c26b03122cb443e81c1038d200e7a187258596374a143c2870e4a3abc13a827b1e510a1e401894504fe0a1c7b148039e123c1c1468f0c8e4b09b41398724802f08e40c78db319a2005c087907e8c0f16fc1bf42018486081c1358da7016e08e42e788030a0659441d88db32c8e0adc5ba86070d0a0bec1bf96b50b7a1674aae94ad040221f4a5e809a900759441218803040e09ac6d38db51c8a3acc7214e459ca2391419a8f3a9c8b3ebc7b3826d1e71390e9fb8e5c9b6b090c1d88db3274e0ada6d9c23900160074058907e900708e440182b7072a18140c790da9007004c005801d1005369e12790a50bea106600582b6840f090c1ca82070162063c15b860521b60e5420c8361069136066da8dbd064e36ca6bac61f286132e61b083b68833090c10380b1056e19fc17684190bfa17d465c93811ae352b438c4cb98cda260c5aa4a0789624c924c1cd8113061bf43808ef493073b6437c8ed688331064121820701620adc33f85fd0bea0e540c7810f19a2044c08282ed009e2c6c4c18edf060e26124c1c983169e510450344198486081c05882b70cfe18142fa8395031e043c668964703124afc2c594bd1971013e082871d0e3219bc210841909be039c127804e965b0624596866e99733adc1bf41c786c6071a596c57301120712103c3950486173c103858b0b2a166c9f682fa940f298c5a78a0723c22cb2121c24305da529244dc19529fd090e16a82cf05a60ae475d8395031e090c65c8eb5074609b46b88dab1136391a6b8c329066a09b41ca818f07463b848538efd1e021bf4a2c4cb99c863aa419483351d9a429c76e42439dbe3c0c1d18eb504da090c6d5889b9c8a50b437e889a848718fc1368035289e090a65ac5f724651276379849c9947504ca91493787421bcc08992ce924f11e423b84f9083641ea48ec6f303120e84089849d0416154c93847ab814203d43d549198aba22ea48bc17b0046062c86c48f58fbe47aa476c5a721e1233e25692c6915316e42f291b50ae20882449c54524a104b605f812c8f5b01ac6aa460b86aa452a2fcc3bd002200840ba95090a45143e0c4850e8a730184095452b843e4e2a0fbc4b303ed149e0e881f48a2316bc8ce44aba69220ca1e0c08d20f505f62b192dd10aa3c5a0bbc5a308664fa4aed878f10e614b42ea4121a49a21d205dc4ef0bcd0196032890080cf169c0e884b101e214ac9ec88a880cb2474303860100ca02ec0338937024223a48b789410dea1da43678177126612bc0be88d30782237410788e51de2169c27c85d90ae621cca1f91330ea21e3a1e0c4af22de25043678769208a21cc42a91330f1e14e424088e50aee32d20bec91d00ce24dc0bb8933095e019405d812111d245bc4a086cf02fa23742b2831d10e65904076941682fb0194090964f11d105de48e8067126e019405d812111d245bc4a086cf0c0e180437a94092d9e085c2b79507122e4f6c49383bd0022005c7748ef7078a101448c8d71270e0252090c8e5017601940908933242245bc4a04121803a00840f781e1017601940338937123a00441e085050c021724a0488930b72144446e892702ee04844a081690d9e4b347238ee3043e234a033c0bb00ca2474255852711ba239499589410ed24b343f8909510b621cc0be8933112616e484b949f2452019c48c417d8aca492ca6d849f02fa2462293d409126645bc4a088e507161da46ba81db0b4e149c49384fd0aba4c648a1887311a658a4a4289188a4f169c1de85bd0ada147c0b0921b1c464444297927689570194474807900ca02ec8b789410ed224742e180110c0e182c01086010bf2237447281d502ea15d40b3837711da521ca3b8919086616c49ee80c70fbe328c43440bb9276019448e88e511ea24dc25589330a4e23743d692292342234c05d89171972246445989268f5b237447283bd002200842da85b7124e05dc48c8169224a3a5c47483c5042e4e0448b452780ca239448e8011003a005cb35821d0b1616dc2f39141123213bc474811511a603946d344ab927616cc0ea8765077a1eb446e8d75119e58e448c85d910e621d4b1485270955233e49d87ad11ba35d449d88cf124d1eb60ea87ad01fe249c43a91112119456610f93da997324ec8ac893327b632e410b88e8a2b316cc1de83c10aca12c48f092471eb223b443a89190d6e44442dd962d08f135d625884a911a635d448b512589fa16cc0ea87650b8605a491287df212a21a473e843311a6246472dc21f270d32e649d83bd27b63d1c3f5821f11ba05844698cb9244923d649d88e50b66075448e88f51cb63d1cb1c89331232504c36288bf0a4e45949e94e5b91ea239449d891d11ba1eb472d89328f5b07543b283bd0aca03fc43a84ab123216ec3d64e5b877a329a47ac93b0eca249c72d88dd0ac2218447a4e5b923a) (ReplayFast.packedGroup 6 0x1594033876110c22ac2314c6f309122ab2033c76b00ce2afa0d1c6290c4e459a033c1a300ce4dea083c5a7274244448dd8bf680cf1dac0838067148516463798a32892f0ed47f64125865e3cca033c79b034604949628067090b0d8c1db40678ed6323410c879b0b364afc364876b0b222774242816d1616019c9cd44858ed627742d386c9092e18bc242921b161512163b585a713ba1b2424b862f0bf21b8c840926717c61b8424246e3a4365a9a317c5f9222221d42ea84c719221b8463845f98aba320a2c8c7990f361dc43b5858924ee49c224bc0671629068e923876b184504963b5837b0b121dac083966b1485041e3b58bf70ed6041c64681990f324b1492387710ed616242e681a30ad2452494884970be618bc09285f90b22502c1ec86e28bf345248ac84d9182916460b387990ed616442d891bb0fc61f6c63884d109164f3c0bf89dd1d9231122c8c6f3189904962c481a30ad206643b587712522125c31785f327b604943cc86c9258a491c3b085cd08fa15bc87d85f90dc630248ba821f0b211b8e2b485970b2616248308479276605d400a815525f5164657f8591138917e60ea85b11d6e1f7c8dd4591830607549ec95930fbe15dc8dd456f8be6164c2c493b922ce00540aa83d525f5125e2c4876b16ca17e43cc87710e8e45cc9dc864902aa4f3a0d1c76b0346125c10f837a892f16240d1812503aa4b14364876b0ec217949c384d90ade320a0d1c5890ed61dc4962879b0f3204940d1837b22ea1dac4ee81d502ce1b243b58761092e311483084d10ade31945858ed318a115be2d691eb18e2316c75b87de892f2c540ea81670306233c76487d9222247ac9cd41a3833205e40b385e50bbe15bc1bd83b513ba1d247448e990662311472b806b29ce16446d04125820e1dac2c4849f0dc604940d184970bbe15bc1bd821f13ba12cc2568c42892f1dac64641a3893e041c3b585890bca3232092c6e3020e1dac09286f318d5049624f92c50ed616242f285df0a86156c2b7837b093e07540b3876b0b2e45d410f89dd0346125c07681251626131457b4125830607c43f687ef22221f6c0f181250341068e63784c51869041e92392c5020e1b8c0d146b18b4e4f9a0d1c6f30aca059c3cc879b0ee21dac35888d517c62fd4257924b10ee1f6c0d1835506b6539c12f8b3091ab1dac93792ef19211ac63b5859b02fe060c1058b1315ce4bbc93744859342131c5fa410781da1b243b5859b123e041c358924b24de21cc5e88be31342425442a8487090a14ec2bf81f10fba2b9a358c065123e1dc43b585970b12127c9778c2111aa27344ec91450952128c4dd86b11389308607692ef0dc6169c3b5859b17ea30848dd81d50fbe42543ee954116254bbe2b285a70ed612bc9778be2820f247c2b285a70ed6041c977d2f32375041e07685651342041c573818324f1247e37987710ed6165c2c4806525de127c26184b1097a131c6378c35123e31343589144a5df1dac9378bf6a5af1d7498a52cf8ad643da963c5a711294b163b58bbe8f630844a1a423382a600bc3d88232a56f31dc1088b08a34f469c0e252b58ed60dea959c35706b22822948c56921ed49de0c690dd03620d32938c56d21ed07ae2d981d503d649828b1c5b30ec2162488888b703ce458c3bc5249a1ba0d4a923c76b2a8548ce41883aaa41b209441751c5832a041410551a387125224939519f8dfa3bf28c3c769070e0ea489692f1106d45e60ff813d044d299e52d838714cd455620d9282a2a30aa41438b1a8f7f30c43df80cc805b114c016514b8a0e142486d51438e2e4e7a282c6410a092cce1b281788a0b141c2828625261520b62f686568e9b010cb2946d58f061d322a0c53f0a8118fe31f8b33105a1b5289ac20d0295449615c82bf103a36ba78cd57f28ea0af47c84de9aafe3eea6ebcdd7058e0b2c15e8f189baf37346eb82bb1bd1373615f82c91b9933ce16382cb19e5438e19896ae9117222444590c30f82492400080d08e9b18b43a650b786ba2ca2615c4c3098e30aa851c55f234541ee25c84b513a930a661484bf097626d2614c9b1098e30a2834c1d12945407e25c94c6889b1134708901f08a2408a226c44d2052113c70c444d889a114c7095067957e1ce45584fc19152089a7b3c6270e953d8e40388969eb31ed43524f398cf6511485b82b29e2f1d64871431dac220c725becb7d1e2e3c8415e8f149e2f0b1c1608f769e1b5be4b50412d860e04b2784c1af2da64a4239fc3890e7d00b601694268c430cb43104f07897a3d62780c38524193bf62d99600919f159c467403980725b9277bc18d2db93bd62b096d89de315a4b414e518c3e59a26e0c5091ca1188e3118dc09dd30afca294ee3ac46419a331c5610cc5108e15284228b2300fcb1940b38b2202ca76ec2d52b013b5ea3d80649d9b0ef4af840078776001a75bc5c32a153ace2dd956c9d5f15948bc4e518a963f02723c5bf2bc916ae2d593169c8b158cadb4ddd8b6a54526e0c0390799364e3c7919f2db50f4e21c90690b7e1acc6c9847707a60ddc9774db5897a50422bec5b11b6a15fc2be958d270936d62d880c108b254dc4288581117a1dea6d9c1d12ac133461879155075614bc89a4b7591e653dc1348350965b00ec9774945856245423ffca1f02d229ea3fdc2cd05823dea376d0b52145)) (q (ReplayFast.packedGroup 6 0x1dc486e858902f21dac3b9817f00ca1d740aa81a30b9a15bc319873302c21e643a388d9017207aa46cc799256a2364173937a91b31dac170837e8e8f26ec0328353220200f402193ad0b2e162423c84f11106053c4d98ef282ab05e4307874704d24ee40aa83528f3301940bf92b5072e1dc43b988d90d1a121c033839903aa16cc3cc816103ce121c03385b30ec256323d1d1db00de479457a47998d1a121c03385b30ec21624a6e958d0aea0ee41cc848700ce07548f588a7146d178e2f1937b256919ce2cb8589283d178e2f182ef0f32166c90392b5072e1dc41da94e68bc7166c95a8397032a082a2c9c593160a2d241ad865c8b27560c93744f5a56a4b5c95a817f072e2cc41dc848700ce0e640ea85b300ca24642c9816102f245648a481e70fd22304acb94792a9a0f5427a45938b264ad48ba8575072e2cc41dc848700ce0e640ea85b30ee21dac2c492910eba1e8c36485e32d3a5aa451b8c6302ce079c3ef885521da274410f8673270e30e496e8c4e8bc716249488749146e059c7524593a56a15d459883b9090e019c1cc81d50eba4c5439c9175072e16243d186c90b26178c2ad91f68b27087c8f5877d147e1f7c518894f21da27f22bac3b9143a019c2438399256a0ee42ba859302d22ec248cc7710ee623668a793b08b2728742c99333176d164e1cb81d50ed645d45d88adf0ac2060c7539591244a0d543ef83b7212a1d7410f81f1262a424c0788ba88aeb4ad41cc848700ce15d42c987710ed616245db91752522456456f8161132e48943ef90950eba39f498a8ba88b2715d495a839716620ee42438067073207543b8876b0b2616242e68a1b14324a448ac85692292252424f8ca70fba146c50a8be322d2502c0aa875d15fd15d61dc8a1d16624ad4243806707322eec2b281d50b661d844e680ff0c6e21d488888b7244a07a48a3877b02c202e4399868d174209762c485250a8a150c1cb87710b2e3b3423b82690dde539c328836104b905fe3b887730bf6180c2ba83b9003e4ad41cb848700ce0e643b8876b0ec216243ae95ab2d6e151c0bf835521ee4efc49791bf12322362621c82506e930d6a91837498430dac9f74c1583aa16cca9f92609813101401c4be38ad24ee2515ca2b23ed2f4605c929296634cac95a4b1380124aaa57fc569252258bc924499382ce0d6c99f43b9a56a4cac1dc498f81be11da493cf49064a3cea31bc4bb20da504a1dcc63700ce121c1cc92b50772121231bc39725690ee61cb821903aa1dac31b849f124e0ee4556898f098212ec26389d11372552c4e1498f87721dc43b5858917a22c4c93843b98b1259ac1dc49278c6e08642c4966b176e164c5dd84c1098e12bc4c789930ae60fc48ef46378b1259ac31b83b9991208642c4966b0b360ee40ea87710ed6164c5db8b0f13aa2cc49388c770eba06349bd91f7287247ac364855b187e1f7c876922f18d118de0ea85b30ec22bfc2ec8875222222dc0f381e9228e1deca0980b90d1a1dac10c85890ee20584938969f076a59ac0ea85970c6e2e840c6937b0de6249a31bc7710b2e16245568333066a5aac4918f4926f611e431b914e95ff07545e8856d15fd2f460ea8bbb155a31f2598c771162743740d8910895ff16cc2ec916310e92bde9eb8ca2955b15748fb4a3384ca0d424e6d163274126ee00590ea8fbb16cc9c286950182421a317c06b28190e669238bcf07324cac5f94399a48e2f3c5c88067090e16241cc862f2cd62fba317c3990b2e28945f7816722ea2b940e88183114e1f7c3f190950fb6218c0f8824501da2fa48ac899f01e23b245f0906317b10e662d9876b0b36165c3b085890c5e28940b380ff21e221d443b887f0e66583c88888b7109a1f6c3e8921b03c61dec57280b90d1a1a541cc819517b61f74105916908ee267c0768bd9093e3b249b2806b0e0e592a317c7710ed6166c2c483b90c5e26ea4e2cae5265e2fa24ddc5b30ec21de43bd87332c1e1a54572856d17b607448b1916910ea174c5ec462f917e1f9c572932f24362fa40b09270890f121c31789ee8f370d844f0462f8c5e0e4c3cd848493430e4c242491fabbe17523cdca790c5e0e4c3ae891f0c5e0d8c0c6834d20ba00843b580670b121dc493b92710e923bdc4d082190f361dcc2cb87a30c960dfc30789c50dee26ec16d82d90496430423c931509ee2ad491e8aa2938b4cac55d49bba0ce582a4d0c2371ded247e24389ee8f3718bc24385892cd627ba243ca79090e18bc3cd917515691e6e243879b156923561b0930e90c30d84a74479b80ce1e6c3b094b515611e6e31787710ed616248ac92912292058424f8a8514aa259c0ed875d26f61b243cd931515551e6e0c19593119e10cc54d906115451b8e1da90048c5f491c5494487a48e2a4c53c848706b629943ae839306aa1dc4a74448780ce18bc2b285a50ee21dac3b083930f361ccc43086e30a765524439887510aa22dc3bd868d0726166c0ca820b01da1f744b385d10b2e162449b932b15562aecb59951b09622a8c24384770dfa4452430c79b0c5e159403385a50ee21dac2c48a55030652fc9d7816110ee43dc3ed85470ad6463c54d806f14ca1fbe1b092b08f372a142b2961300cd1b8e2b281990b121b8c109896720822a6c2b5916921ee2a8c0b090428dc7166c2c48205031e151c9dc462f94f2) (ReplayFast.packedGroup 6 0x29ac53990b5200537f68f490b494b70c946fe49e586ee3f945358a7307660ed49fd8a5b06b60bfc4f2821912b13eae0928fab1e4633c47a682cb1f72382c05b80ab208616727d5c3231f560b247f74fe587660ed474987830efe1e1477b837723d242d47f290051cfe41148208fab064629e2822d0b51cfe3d3c7918cf11e9a0b2c7dc8e0b016e02ac2ce9043024a29e2821d3fd0426597a820c27f059229641918feea00b42d41c58b7a9ca70d6c7294b7b94f2299452a823f041e084c4f7896706b62dea801d3fb1fe340441648f489fcb0ddc5374f9785763e5a7dcc2bf27513dee31a93109e9f152c2a4834c9cff3ecc80082c91e79049672a81251cfd395619183251ca93a4e77b83b507660ddc5428a6f14f23a4c7a78a5507163ecc7f290031bf60cac7c7858f1e793d3e107821313de259c8f48a7914de2a1453282ff1ef6369c3b94e9387660ed453c8a851dee3a4c1c58a5523d2083c532835b13dd3cce7e283271f553a4e1d983b514f20ddc7998ff106460c947a78f911d253cce1d983b514f20ddc1938331066639fc7c88f3294b747a452d4f91a3d256ba14bc297216137ee15d82bf1bf60af41b593fe9ef70d6c17f93f89eef097cb7f458fa3d2369a2c2c5850b1e1e227a0d0e31fd20cac8074f39816e452c2ed872b1e7108f611e8f91065e0c8c726889d1e253ce62ce854f10c13bf677e832f1cc63ca61618e769dfb51fc7bb4ef7a2de2b02766c5db0b3939367358e630592393273ece731d160afc7334d33860e39f21f2c04707c929b6372932286db0db4a04820f14da05b42d691610fbe4444a46887520922c3a536c36d041e0ecc7668d3314da295469ac76907163a54ab883250dc534ce77b8a5507161b8a536c1af02c20864a0483b306ee22b472f8a6d12c60e2c69a8d33203a367c3c2877f0f064dac09193fd1c153bde3b48327291e2952766c20f1f8e3a661c58a5486db3b341b689ee9cfb3b4c7df436d9d9a0ddc1d1850b03ca05e43b483b5076605ac74a8e8f1cf60e2c74c8ab5209222b44398331064e209472e8e871cfa0db485d8e6e9da739ec9fd832f06663cbc4068fe29d9b0ddc1d1850b03ca05e43b483b5076605b42d681d51d2a3a3c73d916107161f7c3f18e99104a218c73e93610cc628f274cc50b02f21da410b8a5502da16b40ea8e8f1cf645843ef87e3104a218c73e866313f939f619883271cba0dd415e82bf1b7e0b747504e5fa812083c5284e5781ce37d2709ce13132a0c044c04e1385fe0c1c5934d7d9afa0b241658d4a9afb35f41638d529c17382c1648dd49beb4fd416482c71c3136861c98ef69127224c90b4ca7893e15ba651c4c726364112635c75d032a397c1a84c5180325052626c7391e09021610c80850385186e30d828505163ca230dcfb905023d022f8c61b0be119de1c492730ea61d5429987630b8a16cc0e8911d2c863134b6387ed116e1ecc77e86770c360b2c22585f0989b07448d14c278b4a504c25d92e684bb12fc34a825c9693375c7958f7b058237d2598cb7d27c237a257fc0c10fce214c94f9384945747d41d34a1b9c023cec1608f8c942b169c4e6c83b209126ce185830913ad250e19183271eb9236682794f280630b3401847a3a07e43fa3cfd28d04151dce3b9879f1f5e0c8c796479f86620c9c78f47999bde0c9c6fb47739f7a3c841958fa88ee316f4a86474783b60e14ad2465d832a0e6c96d464fa8f247f487a45e382da47ac2c9d07325fd12661da8ede84fb09f424c4575814609c41608f388adf16fc23b44cf9c32384c3828e148933009c32744878b7648e21fcc0650f3e1bd21ccc63105b6207212ec57f0b02488c22c417f83aa556a0aac4d92501019e0aa86f3126e13d42ba92b516620ee42438067073207542d987710ed6165c2c4817f155a5a5c51b89fd147e1d741fc81e726ae058405c856f21ee584c2c985430e661d3c292846504b90fe63ef9111212a21d41fc85d321ae28b20bfc155126e0ee427a86f30aea4ad41cb8b31090e019c1cc81d50b661dc42cb8a3d19122c3c8dd81830fbe1fa484a88c10eba07c443080ed16a2504c24c899318aa133c4ea415589ea15d495a839707720e6424380670ee21dac2c4875d10c205542b7874702fe0d542c4876b0ee20ee427a92b5072e1d7443081550ade178c2ba8b310732121c03390f70ad61dcc3cc8a3d0cba2c3a3ccd5492c265a5c43b8733145a2824518884d0a4a13041f586552a3d1dce588865d147d05fe3b892b5072e1d7443081550ed616240bf92cf0b121dac3b883b909ea15bc2ba8399090e019c3a3c1d523ee31dcb4b8a368adf156c87b8479a68a15742b08a3c82ff05fc032875d256a0e5c3b894e704d245cc43081550f32178c27a857516620ee41cc848700ce1dac43085970b1215bc87b855b0e8e0f64339847909f2037c1bf474783aa16cc2c9816723761f8c3ed874716a20d6c3d14747984e49ba2c9ca2f147a18dc51f456f83aa28ac9b18593146d05561dc81790ee243740b0875d256a0e5c2438067073216cc2c48155069a151c0c893b90e66250a0aac3b902f2058427a848700ce0e640ea85b306aa05542ad856b244a444443a9549147a2d449bc8c3e82ab0ee40bc877121ba1d74032817f256a0e5c3b9876b0b1217340aa856f298a019c1cc8487256a0ee4598839709ea))) (q (q (ReplayFast.packedGroup 6 0x478453684b1164104a61da83b306ee39fc09491cd08320d1c0738219027e45c44b782c904fe367486f8e9092df363c73a828521bd10667dc82cd1f8504a61d983770ede04a41638cbb1c1602acb2341299f860b34161834705ae3de2020c12507660ddc3c2877f1f5604a40208419165209fc1428d0f1f86363c1668347034f04fc0d347fba91a1f7a3bece850ad215b411143479c1637ca020c31b13ca1dfc3c28733076a0ecc1bb838b06d60d1c13f82850ff6010456f85cf076a0ecc7a78195207e0d34071854500764ecc6c393a711b1010639989e507160ddc1d983b50f0a1dfc1a387fb050a09bc13f877d00811fee1098ade8efb27941c5877d0ff625ba3bec20f042e1df44a487fb817e37e23becbb7132e099c05f91e1097a353424f8ba12542024a1a3c1d5158a173c1078213042e06545008981164a0d343be91e1096212f42a28b23093e2c8458f8e85090d04a61bb8fab0efe1e14092876907660d1c9f285db214e005400c800d032234bc1c587fb04fe2964562820f0426085ca198a011302038c5928d7d025247823fdd0a7001a00647d58f970ff6395c1618e771692038c10c8213027e27d40ce8d949f2f02dc68d896c9caf37840718213027e2b141428d869a5f10644b680b719763f0c1618f7899770b247cb44199a5e0b24688434782c2227472b89e4824b1da40928161068e10643c1889d13ca32ec7d583231caf3c4c1588e569f570ed48204e5783aa0dd441487e703c60b1c1668fac9977049420c889d0f061dfc3c28347076a0ecc1bb8cbb27ea33e467d8f3b207e308482194f2997739fc6778faa883310647978125068e0ddc65d85bf0f0e16f40bc82191cad3d0600593e299771064092834719623fc43c4876d0ede437465d83271e6e3c4c16582d71ba132ee78d82d71bb11066092834719620cc46a28f4108320b24163906d20ce1d3465d506d86ee16fc3c38f1b1c2e345605590fe88333d041da83770ee6345486e81590c0a419c3c385bd1e3610640bd5067a0ce1e227a0c3b50eda3d0486e82c90ee5419e1bb878127d61e8c9bb4ff1868e32c48338cfb1fe1419e67b914b20070c9c6744ff18f020d1c092837727d61e8c557cddb1e5e0af478e47a38f020ddc3d147259e423d0c55787249d9b1e047664f418eda1e0486e8f409e8b0ed47a287891d9a32bc0758d009e8b1d346564ecd876a0ddc9f58b7d0f4743243d1904308c132c61da83771a563d247df8d2d05763fc47ca89f38f0e1e049f54347824a0ed41bb8b1b068e27cca6a8f491f7e0cac1408fed1b362dee0ac89e093e7250c21f8f2f1e760a2c0ac8d7f13c306bc4a3c03d02e910fe198827f1fc50d1e1bb8b1b024a0ed41d987850efe22749fd83470dc609fc7a84347913a2c6c1c589471a563d246968497050230846cd80b7035e00f4ae6859c824b0ed41d983771e8a1e143bf89e1024a2c6c69a89471a563d247df8d2d28d609b4b3382810c4e3dac11d85db0e56429c4b68d9b068e191c99080150032003405b860f28660c8421f9464928f41b41078ad6824b27847a287830efe1e141d98377128e0494371494793c23d143c1877f0f0a0ed41bb904f20ce27cc4a393a31cb927ce5be80b7200625b68a58ecc928f0ed47a2878313c2413c1c589f319622dec0b380bf128e083c4b65067876a3d143c189e1209e0e2c2e7946d13e632c44b680bf148d413e6d68e55a7ea0cbc7f88df099631e0ca4a49f38432084c566835b13f904960928de71962452c83349e19e8a1e0c3bf87850ed20ecc1bb80b9209e27cc0928e55214e006400680e30432087c109813f20da41cc56681db06e220a43f387f3259a27849e68a04a0e708fc791828b1af141b6b188b1a93e70ddc7a287850efe1e0c82783b513e641b458d8ed304fe0a2c67c8cfb034e35fa836c9f306ee3d143c2877f0f06413c1da906d06460cbc8398e4d0156038c00690a71d0d41ce15882bb1df927ce1c583771e8a1e143bf8783209e08641098acd06b627cc11f906d86ee3d143c2877f0f06413c1da8cf91da639747ad8cfb064a0afc9f28f1d20cf176ca79504f876a3d248208b1b2cce34ac7df8d2d0502429c81f8d9b001a04fc07150419fe23efa7a2c3b51fe52abe7908f451e860afc5574c4383aa0cc41998e4f1cb2078c15f8c430fbd34ce699904110063c82822c2cb1e85410619a8e73058e36b280ec3351ce60aec7335005865e39e416382c9057636f474f80eb1cd93fceb0589e993d234ce19883331cb92abea008f148aa33bdc1da83b306ee15445378a6515762dec11f830107163c8a4f4ce8f066a3d222a8c37714de0ddc1da83b31dee154412f82a705e604e459689e90716379a4f4c3b50766154412f82a705e604e407680611576259c52a8307041e085c4f78ca3156916163b49571149115461da930f076a0ecc2a885ff0c86574a2a8c37713ca3f948a583b5076619ac913858521b65404302872f0aa20d1c0ca88d9054e16e404782228b0b0ddc00c89e929e216124f4d22706ee27947f280b7229608ec1da83a300320034010815d2c8e53c4953859d04be03a42de82a713d207940478ff3155e34cc4e84ff382d65bec6d64fe58bea17dc92282b693d33bdc1b689e89f730b1c1658f4c9e67407437183271fe53a4e7998fb293cb0ed41d983771d261e0c7f289e523d2) (ReplayFast.packedGroup 6 0x47a446a825f03460a9c1a894ff012206bcb42854f0ebe3c5c0ae843b254d11561e983cb050216f45f78ae5043e07440c19405133e078c3ef87e3212a1f6c9828ec917c254945ec43d3842e2fbc1da820f04260f2c1bb83d308aa05846588ff3065e0c946ed8f3b0522429a22ac1e3222221d407f8a2487a7084ca0283cb86ee2dc2140c37707461dd4140825b03ca2dbc5b6932f041e2b4a140c28102da2fa2140c28102f2502410789c517dd04961da83770f0e1e0c3c08d832296115416382bb024a03ac65293ea85030ed414041259cce0cc4736401b8036049459742819cf63fcc72e878305923a82092c01b1722049400d828106b62892140c377003632c45b841c784fe0a0411f8a6b141e2dbc56981d11fd5069e1bb8aaf1bea33e467d89f2824b006c1bb8219024a2dc417f899e824b0ed41bb83d3047e3cba020c3b51e42339c10c8377052201049ef843f1c9e429c1998f2c80830ddc10c80e70c0e083c1da856d0efa1dfc3b6877321ba45aa00dd16f00822f04020916f16b60494020916f003608640d382ff13bd069e020916f06ee2e3200ec6450cdd006e00d812500823bdc0ea916f06ee1dd400e825b170e284c0e385a70426264c4ef401d9dee45bc1da837705fe08fc18081a712a229041e5816d1476140c2de826f19da00743c1878125964fac5be43cb847e39720d3c1671ca500767a1872505961b246e981430e39006e09280411dee45bc1da83b306ee006c00c850902b2055c1e5801d11de05e42de81a7043e084c0e3823f1bf633b48658f14834f0ddc1da916f00823bdc092801b0796007447780150522503c0d3861b0ede2632477c219035e0a440d3876f131a08fc18082cb138e3d0c35989da803b09bc10c81af052200743b789de803704940208ef722de0ddc4f0801b0432087c10981750086071c5ad861b82f20ed48b781a7193209bc2de8503076a08fc1658ecd1e85006e4f0812500823bdc8b783b506ee006c05c861b0ede26344e3823f06020b2c4ed86b31afa0a2c7a1476f824635fc13f8d9a8c37261c05f8b1a803727840b0812500823bdc8b783b503c6444443a801b034e2d6a1e5c04122de2d6a0d3c01d1ba60a046a7401d84fe0a2c6a5401b824a010477b916f076a0ddc073874d0086181c071817b02ea006c00e856d281206bc0d481a7193251443bf916707b222bc13ac64d0c8a0a1a0d3c98716362d4c18385a7112a2d5c94e8b40824b010477b916f076a0ddc09281a7079609d45ad44559ce60cc473c443f887e115473983291f51115619783231ce110fe7908f351c9d0a4600c800d01c509d61bb83b507a6181c11f8ce71e42339413a8e4f06663cd479685db214e1dfc3c1859d0032003479580b701c63c44162812884eb0ed41bb83d3047e3c848b782750c0e06bc6bb82910c3610fc3b990dd0e5e473c65a443f876a08fc6728ce71dee45bc1bb877f27fa04a405f89de87a72c6c79793fb1f7e3b4c44e843e8797086410f82130796071e0e38ad8834f069c10c83d304262b644ff8acf06b6495a1e9c1a7043e08640e383cb96b609d611f8f2104df0d6c52241c7970e284c58d818320b1069e0738129138e0f2a094cdcf1be20c8c198832f1bde37dc44e8db0824b0104049d16f1781011e1078213042e287c4cc8bb923c2127c25884c7097a130c5d68bbd174a0f4c5cd404180823cbc092812914b2011c10f8213164a48445624047824a04a452c837707660ed402080931302384c0d38ac5041e085c0238a01164a478424f84b10e3a1b9459041a7824a04a41bb83b3076a010404989811c2629640ea87690716069c07386b314da3d3459082bf245a558a094c37707660ed4092804101260c0417f812907163cf4146827505163d2c7858d7900b2069c09f803b132a025c07380e3015a107472341a7876633c467783771baa379c4f98fb882530ddc1d983b5024a010404982ff15be084c4cb409387462c6c7a48f5104ea0a2c1c58f0f1afe2b44133820f0426079404d8093281e16f4aae4041824a0ddc5b181250ed20ecc02087870f0604a40d38a59008e2b141c581c70576343c7e28d110f464b2c73a8b2307ce11520e3ca5903aa03ac05c87830f0e0ecc1b98d071a0620a43d187e7259607a42d68b22834f010409480eb0f021e1c1da8377038e09fc15d82811a02341c0d38d8a838f01040948125196209bc1428d1b0f021e0c3c383b306ee10640e38d0f034e363a0e3c38b038d10663c3874d0f45071e96583e7038e3d946cb88f115ba23bc02c813f00762cb4879412980821e043c383b506ee04a420c8b7d04fe0b067bf82c11bf1106620c86219a32346c9f5441984fe0b1c6578cad27d504a60928b28808f083c10982171402260459291e1097a131c58f86b3164d010609283b506ee0104094838b2082011c20c8a59158a083c10982171402260459291e1093e12f42588b1f1642181c91c441984fe0d1e7ef8241859a37e2023c3b5024a0104094904107160ddc1a38419050a0904023813f1b2d011e09483770eea039c22191cd0eda1dbc16b94af008e038c00c90db1e260dac7bf4047801a010c01d804721b636346af86211b21106652c8ac5041e084c10b8a0101ce260459291e1239a131c25884c30b2e2c9c59094ab16390d1e13f8a59158a083c10982171402039c7098981164a)) (q (ReplayFast.packedGroup 6 0x4174a7f90db0f12151c2fb85ff0c0a4fac2ef82f505e61c5424683f880e347a412f801500320644771835105ea0bcc2a28115091a177a023cbb706ee006c1d983b523d2097c92a8047041e08640c6835129fe15143ac80150032003414881592a5e58eca6c82a305ea0bcc08a86e5092212342b7844d13222e7c05f84ce808f0ecc1da91e9063645bc0238bc115be068450e40478b4e0ddc00d83b3076a47a4406825f24aa45bc023819511361da41a88019001a412c0ac85450ea21d7c77194d904aa044c29182f50bea18ac23c86c90dea1c8424f93c50ba9010692a83a30eea2d7412d8b6714d22d840ea92110b4e2b4410781e5141a16f407f88752222079c0b08525006320346fe401b86ee00c45b1801b076a0ecc1bb825f008201c400d83b507660ddc6fa87870f061e040d3812903e501061538041027e00ec87e41f585760afc7ad41f385760b1c6f6415d85823cba038c3b3076a01c40ae8787003645bc1bb81f305520a9c17982f50082189438986410cfa1b0437a848d092211cc20e866a83e7097c00d415d80e21e043c383770c4104a6a7880b104720aa417d850503e901c67ef807104823cba092cb49024a0b34b5141259b9e0b0c6f0407180e23cbc7bf809585863f7a020c2a700820bca038c0712802006c1d9813524b501c61bb82d70c0a006c1da83b30522436c8f44041827e2cb2018c01b04d60ed41bb803102ba010404a80711f2a3d24a6a8783214e40448778e0928b604fc148407182520cbc0ae801b076a01c40ae914b047600c400d916f076a0ecc7f98cc9024904a604a815d229608ec018801b22de0ecc67d8f5d024b1e143bf872b214e25b4010825f11aa218417982f50c4e1d7c248832128de1bd204ac15d00360ed44f4807182b22784a2d404180620ed40208071012a04945be8d0d1e42106480e4125812a01c41988f2e812b01c402087810f061e1c0ae914b076a3ef47968d1720ce4012038c0410f0600c41da8071057602547c98d05200a10649b7409580e20b1c15d80410f021e0c3c3833506623d14092407180821e0c1da80711fe633ec20c407180622aba020c15d229608ec018801b076a0ddc0208dd700e204a404a80e306663c6c3c2877f0e56429c2ed8019001a008414880e9027e0a9c15782650c4e183c21d859d19ea0afc6714095913a0252094cf15057e3d0a071ce4d057e396204ad0dd02b21cbc9ef85bd0f1101c615d948105920cc411e8fa28083057401883b50082520477e8331113a3c6a020c15d063600c404a80e3076a0ecc7918f211e563c44162836f025201040f980710efe1db478d90dd188507ce0ae831b0062025407183770b7e1e148b88c431e3501c66738f2b02ba452c04a83770f12227485385db1c9e0a441188167027e04d40a18f251aee389c0388f2682bb07cc01880e3076a0ecc140815d1e26348c6928a1b0f0e1e8a0f9c03101c6006c13583b507660ddc1d1877527f60a040ae8d251e76125c7c683311ffa1e0c0f98d230efe19e430f90c50e123fd48778e010086050cb4c415d98423d4461083230dc5027e04f815d19550f2e164942329c62de2140d667124e39720f9d01106463fea0f6c2c91bfe0c8c702415d82ba0b2468f83231a4d057668683231a15027ea36809f19ea0b2c673409f86460b3468f403182ba0254071801b04d60ed41d9837723d2235412f914b054e07b40f9828103ea16e42df87870b7a05e41e58605063e0b5c15b889b1a66027c05882231bb205148029009201e381c0188e32879705e412f82a723d2436c00c800d056e03a423c86851a66420492d8dd9027240144e880bf1c0d0a063b692452c8d07d63c493eb0cfe511ca6941f386ee1e143bf8f3883db006c1da83b306ee0e8c0f285bd03da1a1c33f8f390f1107b67f28239056e414c4dd8ff282bb0ddc05b801b076a0ecc8f4825f031a452ca808351003205640ae854f2c8e52447f9409581c6006c1da83b306ee3bdc4f2831b012a083c10c818d03da07cc72f81f52a0200640ac829129e211520fac953031a097c15394ff05e60bd404881af0102006408a8a4d091a130c80541f381c63bdc4f2831b0ed2006c1d981db07160dc441488270fe6231c0fa81f301da14f492e879683db29241c58584812b0ddc53789e500360ed412f82a716f6006c12f80e31dee279418d89ef03420ed41d9837714aa084c04a889b12ce2aec2a88291060e1e143bf8f391da62df204ac8d504be19a4153889b002a003404a41a18ed2076c1c593a52599038e542801b076a0f4c0f680e303420864572921b222221d44cf92c717b2097c04882a68343038c0f683d300360ed45128ae50aca486c0c187e30fb6068412f930c81c7059c07182191449038e140816103da17441e983cb0b7a0ed41bb82230ada45ac3bf878301c611566588df51da5038e0b0916b05223a149d990a701c610fca1180ab057e0b2467141ed87960a042de83b506ee11540b081670c36288c10c856d133a07b48b5851f0efe1e0c827829101ce3a1485387b908ce172c5eb8c49095a2f7a30dc16702c20f4c1e582810b7a0ed41bb85c92812087c87a894b0efe1e0c05f877d1ca911561e983cb050216f400d83b507660ddc22a861b0b92502410f8569129602fc8f493bb0efe1e0c44e877d1b59186e2de850311ee23e4511856d031a) (q (ReplayFast.packedGroup 6 0x10211acfa91e620b247f441e5821641fa0d3c25f113500b62b6802c832320a441387f3118e522a0a1d4091439045666c859c818f01cc08a80c71db104a601d80e8824b1c7438c84ed295904560398ec6818f0aec75840ad802e2b7c8b78b9100362f041c587a717624f6c9088bb6808301041218eb1058e371a020cea92b72371200bc3950082006c00b85b926b24dc41db810506c2026c05689e314ea255c52c806f05fe35b2056c0170b72006c1db96cf0a8e08140e7835526e204149ac8569008228745d8908f24c9005e0208b910036005c4f18a19294a51240898949140e285a00bca79176e2e440ea801b0b4e03fc43a911103ce07a40b080ad002e0b94a5240ad80360ddc05c96ef1e1a32e49f040719bae0492020c39500361212018c1cf228100b62de92551d7a476200dc377003649541da83b300e24dac127802d29da4762016c377003601c4127936b076601040168f3300620e8c0f2820f018e2db41c58ad480e300c41bb802d0082006c92a83b5076601c405680c786da2dc2056c3a303ca083c5b68d3515a901c62de80750a3e2034a76403186ee4d04016c04100623bdc1bb801b24aa0ed4016880d049e01d40568219018e05b44e880bf00e2069c12040c786ee006c01680ad0432064412790bb1dee45bc4ef80bf1b5e01c410940ad86ee006c92a802d101a093c03a90bb076a3bdc8b78143015a16e42df87871cfa09bc5ad8bf9148a32146478c5d03aa49bc06392df097a12ec62389df26e6324a056d16f1dee0ddc00d9255005a2034127807502860c6c056803f29b21e243b08bf9190a07548f587df104a0dd4109813f032102b68b78ef706ee006c92a802d101a093c03a814321760c6c1da81151cce09bc5ad8bf9190a07548f587df104a0dd43b0878929b2003486d85ff0c0a02b208ad16f1dee0ddc00d9255005a20341278075028642ec1d983b5022a097c86682f50c56190498882130cfa02b68b783b304be01c486682f305ea1c4c08486f480eb16f4292402d9dee006c8b783b507660ddc1a4802d015a3ddc03a94ed02521e143c18f7b1d7a050c10941299dee0ddc00d925522de0ed4291814302520af47388e79064e39ca0a1c16d02ce28ea08ad3e1049a0454109826f02ce282203ac18d00ea0722056c37707660ed47c8801a80eb15141a6402d86ee0ecc1da801b0b1e00b416e8f7b2622011c03a8219028605e48b88673239900b61bb83b3076a006c2c78349052e02b414a802d02c24dac1cc8265047a08d41938f8904470b2c7ba402d86ee0ed400d80ad04d6495411180470f0608f411d8167064a3e1c7c48de31f0a00b46c44047808e399c7c9832d1f01011e0238e6d064a3e2a056d0b52b5e4f8408a8235008f0ccc1938e648063010400d83b507660ddc0188047022e01c40564223876a279405f8de51b5e0c946f140ad815a011c08b837707660ed400d824113ca02fc111858f04a109967c88d8084a3378c11e83270469090685d824f032208f411a8333047739ac73182cb1b5d08d67be8deb05963e8a056c04700360ed41bb82b1015a08d405c80bf057a0b144f2880d047608f41998fdc8477011c08b8070846b02b402383b50036069c3c182dd1c3a08c61998e08834f0ac408b801b076a0ddc0d3880d032208f41998df7057e385a0d3c3b3076a006c0d38223a3d209320d3c2b1047a0c946ff82bf1bdd02b61588047022e006c1da83770446279405f812926d60e6403a823d0f320afc6ff83271c2d01d61cc925500ea4ce407380ad0c0e11c2094c01b076a0ddc0d382bf04623a2c7418dbb064e3dec09442318f060b746c04223822e0ddc00d824f032236fc15e8e7a8427084c15e82c51ced084e6d882bf1b7501c600d83b507660ddc9f094d900e2097c006889b29fe06341114191a6220a44ae141299cf236f415f82dd1d3d011e00d83b507660ddc10980470252064440690bb1f320ccc7c74191825247a49f0824d1b4e04541928f82825304a48f495af1b4e39a2094d0bb049e39a2023c01b076a0ecc1bb8047048206441278128808f006c1da83b306ee011c406823b02c249541da83b304620ccc7ff82351c06143412889d0808f0ac400d83b507660ddc8f4804727c2093452d8114849f20742fb90dc84830af41628e7507323f0a11dc2bd1f660ccc7e242319f8a383415f82dd202d084e118837707660ed400d8213133e086410f823517de28945728a8502ce0d6c90d8b2f0fbe47a412f90952176543c93e42138426267a118c38b046208ec109821713aa253c358896684770e2c118897d043e2c3c4fe86b114a908d61da823b046a0ecc8f4825f21760bcc17a81350272042411e90cd0c6219f4389864107f108f678c8de884774f841268da7022908c6107821912f9069e7398e711b620c9c7bd8e7882534dac1cc8e93057e04a20c8ce751b6e0afc16e8e9082533fbc8008327202d011e15e82c51d261e0c7e1404186ee006c8b783b5076601040238377003645bc1da83b32b5e093c8528da70bee003486d89e5172204a42a3818d032a1bb45e08a1d17622b7c1c587a6825346e4852803f216256bc92a834d0a8a1bb40e4842b165228745d88b9902d201bc6b18d5d06d6358208acf191661011e5c88071008e29e2038c37700360ecc1da91e9101a097c6e082350b9216e410f821700e2) (ReplayFast.packedGroup 6 0x1d8600984f5190918861ad934288f31a5425f857c8897019c931401397d2143c6278c77089611e455881d50ec218840098dc313a118860ea916f0c4248443128a3513f24f4c43a944922224e144e8476194721ac45d9475583aa55d22e0c4a318c5112e5588c7708f2143c627875517d23c1c4e88a370eca07542e08c4f0b5e5a5c07f8875222222dc9ab877b08a2114c22587b31a76337469b84ed028a0ed4a7d90c7050a2c8a3aac50f189e2fa431b8a352d2e2eba38dc1671d91143e2878be88ddb1fa439996488c471da41c5948d0f261f7c45a88c71196209c3f992cd0c4511c61c5838f1dcd0f96390847107ca11da287c50f0b6e59ac558850f0dda1c6c51b8179271d1c6e1d9821702f22c246428d3517611bb628784f589ea498a318d6eb161104c67f392ad02c201840f191dd026107661b183912d6e07622a8c6cf1b25143e221819718ed0df62d28765123d065e03d8ab0829f523443995e90a5e14b48de407b97d218c40cb871b00f6053a18ed20d06e1053e60c814f294e24742a8414f9832169cb5d89d1190a0e1c3038c7c80f718c438d819717d2313c0a7837d00f606249048ec30736143c37689d0829f18c40a783b910f5053e5f4831d189e18c438d814f13a20624761839b0ddb169c6428c630d5212c42ec431d832e30620a7c4e701be0834376814f036a0c7239bc18f02160822392c5a726a901ee5b98905120601ea18ec6b709ce5934106921f06391bb635b818909ce593406f820d0dd901ee03d8ec313a2281c606471b97d219f432747138fbe444484a887524a51bb68d5831d863a1bb233ec06722990c760a7814b283a1c6a0cbc6310e26406c627871322de0c744e88197063a27445f486310e264cac15c839306c6442418d916f03aa169c63e8c83098e1d942ec887310ea209488888b706ea07a40f392610ef60ac4051945d01721a34a5382e108f62d2c5d890c1213a0c3433e431d97d218c4389932b22de578c3928b7f18fa320c61c87650d2e158c260831c8e4b18c45f487132bc6045c995839306c644248b7831b057207542d38c7d190630e43b285d310e621d44129111116e30d20cbc19716111c4e5f4863100f2193a376c7d505c11b8e03592c28d5321cc8998769070e1e443a896448d0f06543f7467d86663ed2339c1d52ac118c63188be88c9f32149088b088c6328dc312c6b11761075e4398875104a444445b81d68c47075c51c4621976a1ac451d461b84320eda303c30f2ace4d522d4c6d30be1163e1c7858580360eda03dc4e700f515462d38bb118c62d2c63e8d7b095e4b9441b419783a2169c6418b7f1b661f7c888909510ea5864b0b94190a5e12c461c819703e1153e32994670f1d141e43a96188063006c01881e68a0b035c90244e1a27e4d62267c38f2dcd125e18791c889234e24119d0550ced07661088571255a41d401e8fe683af0754b4885b324c248949ab91d7046500a60c183890ec6587439a873706b220bc4188833225a443c84a8795116e1f6c296875503ae0764afc9601231e479433a805100521eba239c5b90bc9119e1c795c488ab0e2ca70442b8bf650a4327441d8ae208440c481c488334c043114405a5660db21e9ce731f7a0cb47d4436f8aca35421b6ca1d216e2e5a1b5c0e327bd0d9e1b382ef0592438a1b3c323064e3762151c2a31fda3cec1988ffc8643004c127c219049d0bee6618ce9065a33da177cdd11e3e0b2c79b42c384320d9c96c42c18b7e19bcb37862727550ade78283351c950a8e4a18f490656405213ec40504f90a2e0e382f4850b0a147a48f2f051635fa142c2851b3609fc6cb4285850a4c0a094c0ab025106460c88a68852f16a4851426f838e1c62009c01b0025099638e86410e4109468b892ca849b1cac1a94237847e2d420e3c6e500ca51ba080c14905da1c72009c38f0025038e00c800d01d1024e0718e4e803f05e400f80928133140cb654013876e0ddc1b080130132040438c871d2162071c09b813b00e254f458d41c7876e0d841bb809900260be2080c09906ee0edc1b0801305f21e043c1809906ee0edc1b08013038e03ec084810105ea019411b8269049a1aa20e3c25104d2071a128c011001e1e043c183b70d521d643988339038f02641bb83b706c2004c17a4099adc60edc1bb83610026071c36f809901f61b94032825127c21acc2708264849b18343ac824d004509963598f0d199e03a4007800d0d520784283927a84a3071c04c8377076e0d8400982510e4204dca1b4251838e0ddc1db8361002642c4063424d863e1cc20e3c3b706c20264177837716363b7c75d80eb04f242c477c40ebab823b7a056cb6116ce29a45ae921115a10266a0b8377076e0d8400991a905e61b9436f823706720d0c0328099015a031c07541439efe0b247d241259e3a07d479740eb96364fcc76f8eb5038e2d72056c24d1eee051a04cc7830f0202b2009c01305ae50040758124802702640a5801309da002ca7882b70db635c204cc0b105da53c409282b68027052c0a384ed0132004c02c82b70db60bea056c7310d51024e457834a802f2e4400b8093032202b40a182438036093a0a1c9f52422050c50c41919722024c3b480171496076c1c58243056206441b9424f86c635ba121c0931722005c525838b071e3e6a120c015001205ea11dc0c70156)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3232312cbe10e822f6a23bcb1515fa05fc588405b8b6e15c48b0934d02c202e40e484770996016a207c655081d0c7618e83aa8c4703b429345f9860a0c3c4c545dd9ec245748f545d5861e26cc5aa45898b5a47ac0f3858782d22872287d2510d5a1d6a234c10505e5117622e84690b39005600a818725f514060b0933c8407162c10143f582c254ba1e3c1d515ee1d941ba42c1abfe58ba132c16d26a5066e76484c50335065e27291d282fb10c4379815481bb03d498f817d01ba03d437b8013032e28dc4928921161232140c1838925fa1fd44668677190616e48fd855b17620d641fa4197832e3212126c3590f75065e4918a3702fa037407a8be9070e06541cd96eb13a2093484b8c3900d6367c7e3830316fe065c62796d527690936009837a832f1ad484b85b909c646341f282650e421c742a28597058219948e6825f049a071a07acc7d01ea065c2b885d1002630642808b09256e2fa40ea850f190a1da41c396bb13a20c3c88183ab0d9e20c463191112aa20f1a287c01301ea065c2808b0917d2174495b857123fe46444e88c8302fe017462745019832143c64283890b0e274418791b70a02318a2c3c571043652a45a5830b2c86320c2dc91ed0bc230e424f84d90caa318cb06880a8a1f306490594a719062d2c185850f13a22fa40bf8385189e0744834955301da5b04631450fa94e2d2c185920b190645fc627938317d1065e07a818d18ee169c0098c19032e12ec2ec887f1072143c642858707361aa45f4458798ee193c5f4450fa94e2d2c6bd8bb08a030744b4383ab29461b2441880ed22225a2c1e3405d8b6e01742f044ff83a20e14abc44ddad0e20fca5143d18872132437586f12a66183c35583d088fb097c1b2808b055903d607a8c7c878f4e1462740f5946e03740be80f517d211f45849209190a1da41c383c706aa0d745a581952dd60e6c12f89d106a255943a89218878f0e1c3b483a9105e44cca8b879318c61b242c381132d1627441e38c4e88fb44345d8446782264edc83140dd81ba28da1e3c1d52a75037663b862517d101fe0ca91c5020a01fc06e88b8877320cc29e91d0876f1b2444941cb8226421207acc8301ea065c63e8c2717d103d600980f5183231dc5f48c830ec631f41c381cb16125bac4e8911b061e313c88186c90d9e5a3463141cb8b66590c311948d0dfa22d4b00417d8026306207acbe901ea004c60c8c8318fa28dc63b9413116a05fc84a89d122ae18c207acbe91906004c0ea8c4f0eca03d460c8c7d146e31dc6428b090b6e1d7402e96eb13a2072c18781950eba127463185c302fa465c1aa835d25622d2a0e5c9d118fa12cc24e8c6282fb16cc4178831222222dc0f4877b01721a3423b84311a2621a202ec05d240e166c304405d873e06543ae84dd0bba1824762859b00ba4f3a07ac01301ea306463e8a37070a0c3c0c1962081eb1d9400981d5183231f451b838522ae060ca9c40bb843202ea009c013156103ce0c581ca818b1a645c54013802601e45f48013099e03143c5864f18ed0316642932b018a01e400940c58a1e313c00980c501e627440be8be7160e0edca0480f4876f2f9c0608c7f0ff64d5a0bec50f189e03cc4e8876f002605f41db94091b862f921dbc4bf0fba2faa0bec50f189e03cc4e8876f002605f40bf8b0b2812370c582417d81e603143b7850f189e1e644e840f5a42231d2079c24f002503163b780130a1e313c062940922de31ec5f68c81097603cc4e8932501e903cea04916f18f6320462784bb0b62086407987a31876158c2ea887522221d5407ac377170103ce10c94092bc645bc6338c81189e31ec25d8b0d09e230ec66b8ed50ac605f438094db0d923bb4439918125aa119c33840c580260ee40629693190d03161dc876f17d2004c2878c4f018a274407a8b0719021d04b358c610b1203ca07ac0c50a1e313c0bf89d081e70e5cb5f40c58026143caf180c52d263202062cebf189e504c45e88a5117e214c45a88550d2a1d942d883b7161a24a44958c67187610cc36284a525ba4a1c22c83c709fe140436586cd01e603d406287ae876f0874b3583970b121ef41db87a1093e0d843648eb70e1a30bc32a8b4487731dbc009850f189e0ee44e880c108fa31e463f8b0b190e0e5c2fc8363031a1d7495895cb169a319418694c301da36d223ec9d1189e1dbc23e8be517ce12ec3ee447d81824d5c888887502fe58ac63a43b99906004c10c850f0d7e1e8c084847d0ede313c3638bed07725512363c5b10d8e31f23d1c08d24fd1b1e3b286c7072e1bcc17c82b1282622d4412837506361df61b191088d8f31ec61d957d28251afe62786bf18be31845ee8c2718c91afe64195e3189e1df410c876f09e21b1c5f28be717aa158c34a88eb1daa3bbc35f87011dd91b1e627877d0b621d943638c75186e158c66b91808d8f10cc34a94130d8a22d42988d3910aa1b1cac384828efb128c2528c7489c30e5410b84e08027004c558476180125b4a009c77d0ec2004c10b850f189e22844e880c11b960ddc0734799a91a35223bec7610efa004c3cc8013042e4e0451b850f1872313c4e880c100d6372cb6a8d728f33085c86991928efb320c3b08be90026143c62796eb13a203040bf969d18291d863b08a368edf07440ea8ae28ec31d842878c4f0b622c245f48b691761) (ReplayFast.packedGroup 6 0x24cc4978c8f176e2fbc58783bd1076214ca46939506ca097c0458c8d0fbe0c6c156952f0b7a57b40d181610c86458433585b1085231522d4c5a7162e277c392961f10ea0d5494a459b8bb2391425784bb15ea2c0c8c18afc8927169c58b8bc10926176472284af0976311c639918318b9124e43a887f222220e490d8d7b02c216a45ad43bd991e2fbc5878b510616454a097c67d000e03d402f856d03125aec1cd84930b4e166c2ee84c7061e1c94b0f887f06aa20e43e881c92d6e04bc076904b041653fc2c581df04ce147c8bb83bc8bbb169c4cf899713be461c35483571c8a261491389b88b37169c1cd96bb031205840b98171093a1c94b0f887506aa4444b5b94ff22c2099c48096e8893b267c2f189de8927323c4ea8bef070e0c3c7e3430592321ba2155c56315e9017e02f867d00ff01fc2d382ab13fa29149898a248557169c40e80ff10e621d484a911103ce059c56f9157172101fe51e8b0f17de44345db405f874601fc02f822b055601f42d38a45129e28fc3668a2485572fbc2498c8e80ff0e8c868405f80be18242d383a3020a01f45228a25230e06541cd8355080a412ca80407d8b4e0e8c07f8875222201f435886c7178101f62ee8b9080bf2fbc51e8bb706b2059c02f8c8f070e161a02fca3d176e059c1ac83a30d7e166c1cd8bef191224bc499800701ea1d743d0849d0d9231a402f83af105e20c442a911122c215dc2d88c5500fe17bc61f405f87461afc2cd839b0f421bbc3ae81df0b1604148258195191224bc499830b060a2d445c2825f00fa0d4c85390db277217dc2a1856b0cd6017c15582491171223e299879090c3544c34948538b66074488e969b252e1aae1c486ab2c851c4e2d3871322c121269689554903f207c4e8483f8e6645f240fcdc300f5202e2b185d68f7b430429147bb83060d6488744a189424a1a3d3c17304010ef61de80228a0f486c71191110a5e141a3d1d10b0f211de61ac85868ea71ccc22b46cb870e58fc365473b8a6649ca2c0d62b2696370c34c887502c216041e188b72b121de234cc0c1208e58aa32fc1d51325193e89b962a87af0f5c291425d81820974aad45e3870e169c3b496c922c1170e3b483870b85161ead385868bbb1afc0b391ca8b87059c1ac8587a25a0ea429e852d23a9149eae686be89570f5429141d38f72243c8b4409d89de1ef2031c55f09422122003c063013a074c00381d10712161c3d3830f09561e8c34c8bf7144a2fcc84b857117b246342f18bda8957074c0038587061e018c1c487a703a2027450e8b91177615c4a4687df270a46345d0423387125b1cb21811b061e08cc2934007813a170caa1920103a6018c04e850b02f212ac2ee87a3144a23ec003939917e6425c5ec8e9b111e138c5ed45dd8956142c0bc806317220e1c1cd8e948b87018c56f87a315c916ae56f835913f9161e031838903a2074c04e85ad22a65a1ca5195790d9203b407880c117c25a2c5ed41d380c6074c4cb87a3133d074e0e9809d043615c490b9542895705b42c341d380c6074c0e883890b121e9c3ef948d1449074e04e96eb00c620ec56f84ab13f906063b194b4810f0194043416586e205363c883a906361d44afa40638cfa018c58b81d1013a05945228571178247ac3ef9095029a277c0e98c93231a31743a085e318e6311c37290970302471a0e9c67d00c62c5c0a689df03a22f048f5911110620c3c1d5838517f1053633e8063162e07445e091eb222220c43ef909502ca291404e917f043652a462e8b5b0bc635ec6238c9309d6023484b814d03033254076949b0a5e07c20b2c67d0bba2f02031c67d013a16b40b2816d00c615c41088bf922c21fa446085ab242e3252031c16502da19f449e809d0a1629140bc8561293632540e989df2732001c64990971d36311c271888f18b9001e1ac856102da16b418791970f764284418806b00c60604888865f03c6198c77a873b000d0fbe2e192e283a75bac04e41658cfa2f0204ec81f02ca193c40f855d0b5a1d4c82488750cbe05940b69203078644440f180b9224e1cec8f581d30afe073c3d188fb04ca2fdc43f883910e621540ca880b133e50141cd934b013a2dc41058bdb02261af423a8be1093e0fba405c7531016207a0b2c81f0ea605945c8481f8ea62fbc5db87a38ed20e1c0b685ad22c21f7c4129051222220c48998791075214b419390808ea719f42d68c8f17821e8c5fc43efa72e120c1f7800682cb412443a911110e644cc412855d0b5a07543b48387269a0dcc1b891610f221e4cad880a30cf60af415981650ea6207a41dc38707122b9240ec1d103aa2b92405c195209221d488883a32d760e6c35f86a9039e423451247ff93ce54ba2d4c08b2a5d164e0608592886f12b41f592872db6546c21b85a88ff701ac1ac91da8fdf12e4036940c8b27164c0f147c9931245823d7c733275512ae1ac81692b7e0ea429e84aa8f4705b44e6431d83aa1da41c3831c8edf1b3c9ae475b8f2625141b946ab8ec61f7c3f486aa8eab55dca92474f89961d3a380c1132bc11bae0b687fe8d9b0e1c30346cb90625592363c19507361aa235fc39b2cfd1aae89988c1233e1e4a07bc7c901ed1a662d68739224620aa2eec1d10ac21772289d35f0a25182603386088ccb1bcc9688ba88c9f05b42d6850b209220ec4e246318e72)) (q (ReplayFast.packedGroup 6 0x438440e85b30922017c17e859b0b520c0c5178a45144a1d94b1e863b293a05f451843038b66017c2b4849d17b62fe434a8303073a017c3f6883110ae228c93e94d101da2cbc92d86c90de62f8425292dd249e1c345ec83e90ca613ac21645a980be2fcc24e8a3e8b3720742488afd13fa2b945889413117e1f9c4538ade85fb20742d9811700be16d42b482fd0bbe13642cd911d0d561cccb5881e68b372bf48ce8b028923017c277914884cf07a41ae8266886b0d645e042fd903a017c41d8763092258fcb1e859b1062231c29b882507560ea43c98afd13fa0bf41ae958f0869124641d8ae5144a23ec47f84908b371d8c2e285b32c7e58f4463873b10d1165e1c2963f24651276b1f87ed22ad0eb64ef83a7842a4f6a181d111116e079cacf869285fb20741b98ae4855b1fb441893890b560ea2133c76906e6326c3c942338b6608ca100c5b3222222dcb688eac83af0d640b3919710661f6c0cf806b20c2311a0e2c3a300be185462c8b11147e16c4b388a3f02ce2eea088c94f02ce265a086ca3102ce2ea203ec62515c9017e0eb8bef055a323c3b48387000e31dc03e95430b7a07542b685ef022e24cc497805f07460634086877122d61d0ca37849d0f7208041338b0f044e46bc0e2835506ca2d4404b830902220eb40788c6884cf24cc497946f031a2fbc1cd8267104e20c417e830306122e145a8836504be47a42cb828a85fb39d42cd83a684cf0e6c1b9837105620c6c0af810b2dd2099c17e459b976e24bc1d18357065e2d4412f8f2305160b3c1bc449d821a01f40c6800703ae31dcaa185bd0ada17bc24e830924da2d42086c1d7055a323c0038c7700fa550c5f78933125e17bc02f816102e605c42cd8c550a0e30fc2aa8b0f090631a4372905f02220432241d56301e212b41f587ed0fe2444442d91610aee120a2aac173031a0e6c2aa87368b3701f40c681d717de0ab46478769070e07542f793850fbe209489983710636166c1848b5106ca097c1a787510f21166e0eb8bef055a323c1c3876903aa17bc9c287df104a0dc418d8373226642542d8807d031a2edc08b805f0dee0e8c3e4835506ae2d4412f91e9069e0e6c3a88b0f044e1e5ca6495631d7219ec31f449d83ae2fbc1568c8f070e001c63b807d2a862edc2de81d50ada17bc62a80c10b6228ac1aa835703922d44048968483af001c0eb849d17d2075440f44db87864b0a24ed54309b601f42b681d70b4e017c2de849d133e166c28f83c30d322f6c3dc8bd91d862f84961806100da54bc597459b89b6017c24e81d7133e240447e807d0b4e05840b9817126962f6c2838bd9112a21d488881e7039e197224ec07d09b6017c90485bd0ada075c2d381d50b36147c1e1849d070e277c6e18c5d0f723b0c6238c7325860184036952f16b5127603e856d0b7a136c904859b0a3e0f0c0c485a7093a16a43b496c9269a0e6c35485d70bb214b409387a28b5307546e1807d09b606242b685a700be31743dc8c470ac63bec1aa81c900c23b0c9618c72893b075c2d3807d132e12744ef8769230e0c941ab9051130a20a49139165101626e22cdc07d03ae169c02f816102e612748b085e32696444449f894118ba21d42838895188d15560c4817302e206c42aa4597856a414a2aad6e904ce53fa283c6b3087b137c21e855489b7550c03e83a303ae089c2d3805f09b623f44808ae50b522fe439f883b0a0e555c1d444db80be485403e856d0746075c113818d09b6169c8c3860b0bc5136e40e83a303ae089c2d3807d00be2c5c4ef838509b605848d7835506ca2d6c18483ad145603b407880c118e6417c62e44db870a169c8b08e230fbe14bc84a960911625324639907718b901fe0af807e83af169c03e805f03ae136cb5d818d263e15b42cb93131782169c98987470e260d541ab81610bb9165e2d38adf162e178c8c3816106aa0d5c0e4808b1599136e0eb807d00be4c7c2b696bb031a169c5728b9117f220ec39f83a90b36141a0ebc07d2d76169c0cc805f000e01ec5f48b0926260e14642921510f6320c2cb81d709b61704b0b464389ce42ba2f7c5ef13a918ee84a83ef0a6a44a22f7cbef00be01f4b5d8b0f070a075498f8c8f272a523418d882f0fbe0ea45db8357064a2d440f381e32bda022c2d880b90ea2315499d80ed113d1776b5e8b5a87ef172c3af83f68b874ecc5d182e0887b10f43dc83cf09be05c404144a18866128203fc189041a44ec8d3407d855a01f403f435f8c764a1203ec2ad00fa28f452285a7144a461c1c387690bc6287419290511052209c8b288c706bd01f6156807d055a323c5f785c3176d16a63ae92510dba1b5c3b595a90695124e5fb915716290ab698f805e825f15fc453405f874619f400380f500be15b40978c891926169c1568b110e7e0e245dd8507075205841aa8357031a46bc0e489e716a90ab60978c890b4e19f4649805f000e03d40c496bb0736275c5f981d50bc61aa46e181610bae31643dc8e80825f0e8c33e805f000e03d409782ad044e124c2d385a91076181c4cf931312f9124e6478bef161e27541dec30f22a50ab600380f500be19f4097818d0ada0ab42d3849310760ef439f93130a0e0ea45c8859b82c20d541ab81c901162cba1dec83b0b4e2b9456f859b0bc6461c3b48873064a2a7a156c00701ea017c33e812f0ada) (ReplayFast.packedGroup 6 0x20bc18d830f136617e41b983a911a2234c4cb89850d7a0ac4192825f2bda078c0f385530ea21d7c3ac80b90aee227c8de879105c203b429d88c90496421417b885b0c1e272c3648683194e12020b2c38513ae324c5dd87690a6e5234ab89153222220bc18d85d5075257b4192875103c6046c44f414d80fa550c02f920b02aa04340c68569231a16d447488e712fa2c5c5888165061e20ec26583d126ba0eac18e8af50d9220d418d84c52d161d3c3e780ed0aa64c74af68acc821b017c2b4918d103a0e8c110955102ca0e140a6817d021a277a0bed153061e253c4e5915720aa11520b2c97d162e2c44581883b061e1dba0aac05f00fa15a40cb414d947e44345dd410daaa631ca03ec15500be01f4b75814d241605940be810d17b6316462e84071895043602f807d2dd605540a6920b02ca05f4032839b032a16d40868211297a1cdc47e81c5127d043602f807d2dd605540a6920b02ca05f402f920b0b6a15a40e381c517e6289408683591721071e02f85b50ad2324c52284350219071606085b1269a1f7c899882503aa017cb75839b070e1da4abc83730f2617541588b6a82fb270c4cf89d71396273c4ef85b103aa1da425284330d9e545c46388c90f66216c298848082cb017c0a6920b02aa01f41cd81950226119cb12820b039e05940be8c59185a28bc187806b049a2e820bed3850fbe1f9441291330f9e071c0be8bf3144a07145ec41c79926311c52281c5861e12fc317417d870e1da43ad4165829a017c03e839b0226589490596eb0223267c4ef894f070e265c0888778829b055403e839b032a017c0be806502ca05343ae95ab038a2f6c62c8c5b2c7e0c3c41883af223e0d5451792b106ba2d0a0e2c19500be1d741cd95ab00ca16d42b483a30b6203040e28bf719224d34086911106aa20c4958911f0809071606085b104ba2fcc6368185982a129c3a9414d82ca05f40aa807d00be071402f85b50f620534649818517f105960be815500be01f4b7589c3133e275c4e589dd02ca16c40ea963f2c7a129421986c50eca215c75b85312ba905f60aa805f00fa5bac1cd81950b6a15a4089820b039e077caaf893702ca05f40e2cbdb18b231743658c5a82fb0304707817d070e324c0c2c17f192905f65f9955b17ed059602f96eb073606544cf89dd02ca0eb20aac05f00fa05541cd817d00ca06542da85690422589484c818f297a485c274842b0215055603e81950736017cb75931f02aa05f42da8569030a2fe462e8a4518e607542d880c1094e4e1422b87e50fd21ccc42888c12a5a5b3464a83c3212e147c6238bc102c21fea0c2c07d032a0e6c02f96eb263e05542da8569030a28bc5ed838702ca316c84b8c2d00d6367cb6a91771c1e4abc7e3811b1c6d05961c3876903aa58fcb1e8831118e20940b2418580fa06541cd805f2dd64c7c0aa817d0b6a15a4060814d212e485c2ef849f030a115c3a187451c82071c0e281cf03aa082c5128bd901da12848f796de838b10cc06085b10b8a4e143ef87e510a25b341e1851f1376557c65e8e0f1c361e3443441858b6a15a45188be118660e1c0358e0f1b3e4ecc7848ddc829b03040c281d5144a2fdc0a681e302ce2e420c2c5b1270a1f7c899814d17ee31c43b48387111e0fba0a6c7e91182444441887e510a21f7c8998825018216c41cd819500be1d8c897873328f20f0c8358be1070e0534b48417d82261b9426b849a82ab017c2da89c311a2234c4cf89df02aa253c10894bd0e6d05561c385c50ed207542d886f700be54a469889cb08660fbc435882f0fbe20a446583ab04ce0ea2086c0c1097e16c48cb8831106e44440aa407d80fa04340be818524160714a5382ad0baa0bf462d8bf70b62030427f42fd80be16cc2cb8bf304ba2f6a156c05f13ba267c4eb89850616165a0e2c05f0746088484c849f038a0ab462d8a2f093a2f6a156c81d270a1f7c84a82ad0926290a156c7dd0b51071602f89dd133e12744a74185821a01f40be881d030a277c17e8c92830b207441d818517b6071462c41858b620ab45f98185133d0bf65fc8c5d061e03041c285b12af107161de89c2830b0c3cabd417d903a2bf44be8ae5162216c40608477061e482cabc883b162d01f698f807c82ab2bfc95d81e280fb04340aa817d02aa207402f8185038a425ca9493c900fa207441d948d272a0ab44178ba1189630b44e183a9064a120a03ec07d133d0ab62d8948d272a20bc3ef83a9270a500c0f341c593ba316c5fb8c95270a0e148888536830b066402f81c513be2fe462e83850b2e58fc3b2963d01820c243f68831104a305489483a9030a0dc20e2c05f223a1ccc87a816120e2267c8828b9082fb063440e8afd12fa2b9458b85b1018220ec3b4934d2af21f7c184882522662b341b8879106ca0c6c3a8946082ab017c1d18614821b043402f85b521c104360be881d055a04345178a43144a16c49058385148a52349ca882f0fbe0ea40f3832514390436156810d0b622f6c8868ba0821b12440be81c5055a04349058bf7221a2efa086c10d17f244345e0410d8306171c40e805f107659c49c487bb0fda1fd44668b91237a1da4a8b85330f2604343d986c9086205520e2cc912416071464942ad82fa2bf458a89fd15ca16c49058b1710760bf488882ac85fb46ec56f42ad855a27f20bec05f0b6a))) (q (q (ReplayFast.packedGroup 6 0x1c59d890d12122f3c06e87690ac2075488c85890e6627a419387df04960b6c412878920a222bc1c1841c871b0e9c1ad85b902ce001c59d8c25120e242c5e781d527b608544d683ed180e4e143ef87e510a2102c84b9525183e0e34609440b800e26b460380c103320dcc2408bfe87db001c9ed8215135a30942b48503032a16e42e4819920c2502c8c68bff1826307c03586cf09360e6c20e91e92106176c9dd43a782ce06641d381791d1d0e9e1d38167000e0fb44d685b903323a3c4dd85692abe382400380c1180d0fb60b38e8f0332001c8308d5b1b3626b41afc00700d62ffa0cdc007179d04be0f5837b025e066c5db425da51e3b220cdc1eb06f604bc587819b289227520cdc35f191a16cc6478c890ec60974a5a8c5500260fb43b185b302ce30fc0358bef03aa48948ed87df0fc61fa4899884d0fb62304764819b0ef614f437c92a486bf32340b385b3191e1d8ca5a801306be0fb462a80c103c61f7c3f187e922661f6c460877b0d1a102c63484d30e3a1c8436486690f1e2d4429e852d268d102e0b380c103c61f7c25395db0d921c643348b510cbe2fba1f6c1d317dd0d7e3b18931125a1bdc08b8167187e01ac1f68c55018241ec0f1857d0fbe1f8c3f486910d3644cc42687db11823b240cf912f0a7a592c1ad873506be1e3a1f6cc3f0ec652d400985c5170a24c449685b30dee059c35b83ed18d20fac2568bef03aa489465b87df0fc61fa439a88550fb62304764877b0a6a14f421b886908fe12721f6c5bb00d6159c2668487110e02e41e181e30fbe1f8c899884d0fb63b2429d853d0a9e102a1c6c855097e03042d880070d9e10cc8e095db249e11643b4876707da1a3c1c6412f88ae2b7c22b8b1502ce115c2d9812f00265aa42b08513162d04be2d984570b6a456458b897d025e4684588825d20c22bf2097d15912fa15a42d9819915ea01ac26e8b11025e0974581940b15f913768ac897d0ad2463457e837306e2484a22bc2170332115c009817902d2392a22bc4dd08ae2d8a26ec4dd171613fca2489dc89ff085c8a081cf0722063c22b80130b5a264c0d38b5889bb1374275c7630eca2fe226ed4b5002616d42d9821703320e448a0818f039e2f8c37688a68943166435f448186e21eb2097c3eb098a059c367849d0a7a3b243eb87d910aa44440978480893b1d8c964878f0afe4934463449b9d46356c6d244938ac2526a247c00715dd11de0038c2483d707ac23b848f09230ddc5c2448f83d611dc224410d89a6043486b4483891e156223bc77504b6001c23b940924022bba1d7c25f244e0ebc83c447786ee10d20f5c37f03d6112423b8b0e869b15b40c6927122d61d64395834c88ef0e540ca8a3d06c6235c9c6820f2d6e162c089842b00ca004c057855b191a11dc4158bb688ef2fc4b2c8bb8834f0e541b081a68893001c60e41eb86f611dc26789fc80fb16b427e807d116a22fc432852911561454572881d15ea1d940f588692362112457e4477842e008422b801302f21d245218a1d0e724e4a22bc217294a044c032838f031e44fc01081950ad22d945f18737277e429c1a694ff0eb20b949e085c2886b001c51344318e723252216c39526fe044c9e3442b8ada3a340574021843a0d8c0c6839103b23d1c010441d8ebe28ca203c5cf0f3d10161b2856d0ffe46ba1e8cff327860a021decfb106523cba1d7c1b12bdd068e0d1866c875b16b42d88c4e8757135c45443a189c622a2025d28300961072101c2030f610e7e0c4839b0e6d0dce6ad8ef086e315a42da93b301ca26ec6ee4177894605da138c27120750d7606b8642863b0e8c20243038be64db217ec39f18d50ab61658dcc84cf0e4c3be424d85a634520c8c377032108ce1cd91c483bf16b477a41d780262a320e3c56d0f4d02ce2c680b2838b1b7436b86e100ca183a010c0210aad06162b096b880ab029402a417d8c3250ea0b2c62d2ded05562d98db2829b355cb52811f171104460608184821b154c3ac86d881eb046c6ac407d8b66441c9308ae880bf1d5caac405da4aa581a02dc3a10609001e02e800700b6017c06e85710ba20e8c95b921706f5017602d800700ba274402f80f5263e321406e8571124a24841198c830b72463462785df09ae1d04631405d800e016c02f80f5263e321437b80dd124a24848bf96bb043613bc6278b09235216c41c48c830cee5b1c46580b90fe6188c0a5405b80b601f402f805d0219042e0d1866a80bb5bac1cd81950ad208443d39625104246c4aa8818f00ba03b4032810b11fa234449a893f2b56246c48987690ea21542086c05f00b65bac03e85692a86482c8c68111029a05540868b9117760e1c187935d0d921b3cb468ba882ab017c51f8a25061e0e1c9ae86c90d9e5a34518410d80be15a48c6835902ce161c0868387061e0934035906117b1053602f8569231a324c52281d717810436649838717e5016e03e805f0ad22074aa1920b231a055402d8bf315ca267c5fc830f236e20ec26e8be080b7055402f807d0ad2550c8c6920b103a16d4086818d029a0e140b2817d13be250449f830f2aa60eaca518c73105e20c441a80ed0872132c1e8886d104a444445290852d16311c2a986c9098a1c4438786550d1a2d6c1b295ed00b60c6c2bc905082fb017c9058165070a20743b48537291a55c48a99111104e) (ReplayFast.packedGroup 6 0xb140684433823642f2218c679085f4d44002440f837608aa121c243081712f461543ed8c7a1964438800484ef1c549cf425d8066049c227930701a5090e12184bb136d032e200844f0c2e032a121c9c1098226c2101c30b14bd00a6014910723865872100c3a90f2a20ba0f5d5c71529079e0c48202834312dc4df418b95761b3c55541658a222aaa062c5af2c0102ee05d8c8b018a315a05dc0bb17061a545bb40938126393415d8f2882ab01ac2b3884d0fb60972098c5b32d8903be0038c23179e079c57740bb8d2e1a74629402181de008405d8017033d0086010819902ce062c05d801b20b6062c05d801b01de00849ed813106c2059c15c8e4b2b5e08dc75a413180423b941ad8c8f16a22fbc0978471161d04be1c8812d831e069a095c2771e1d030e1639044817f0ae400b837e80bb17dcb7a402180ba008412180bb87fa03ba010c021147901762248021804203bc0c5805d002e5024217801302f205b400d8e4a80bb10c402e81d1017602fc5df87632b1e2e8205fc0bb0ae245fc8c68bbb177e1d8c9ea88bf0fce05544cb40bb843a074405f94a10026030c08b95e3017604ac1f6816d0eee20ac45f855f0fce4f74616412b881e3242061c2b901ce1d240f590932df6387205fc21d0ae245fc8c691b1017e030c00987492d3a05b420781a113b1030e06180bfa2fe04ac4ee821d0ae216dc2f0849f017e0c1c098412b83a216cc3b193d5117e1f9c8d68fe6818708742b885b70bc2127caa8918d22fe030c4ec8c6f017e03c47f392ad02c201840f191dd0255030e2b8918d22fe275c3b1821d0ae216dc2f0849f2aa246348bf81ef017e08043e692ad139214e202eca1d00ba004c0bc87490815017609682b922b2039c06182b900ba4f6c6ed83b51c1237e41988df502ca3872096c1d1025a04bc009412d8ad245648c68a3f2292502c24f894f025a28c2218c3fd002e0ff4a048431085e004c0bc816d003610cc90b8547272227f2218c4312812396c21b801302f205b44a783071cf510dea0485692d9e27f2218d4090b7210bc009817902da006c90b8547086210cc9c8922913f510ce15c80c301ce36fa218d40900364d6c51f442f80364f6a207c82b0abe3102205c16d1d4a1ce452143fd85720dfa1d3c3231bdd0e360038c18843705649ef41d9800e26b20c5c0ef030f0ae41bc402181de00840ec8c8e81af035c86c8187031614120fbc1c70879076623b81d9148907ae15c8117017e4f420eccbc1281252843a48013043a07440b68431034207649ee8c950fd22304a6041d993be45fc62e41a18572045c05f8e491b920a449ef412d83a203c409687cb0f9a506c88885772ac100865e08021191d02be1078189231101f60578208804311dc0d08013148a502403e8021163101f6a048431043a05b4010807c834311dc5228b1728123d1c0ec40ef81de07ac0d08b8d16c62e140b3825b20e22dc20d0c0ef03d607dc1d381a1176e086c1bb8bbe8437086c8388b90843705a400981e71721068610d80ef03d607dc1d381a106ee323210dc0ef03d607dc1d381a102ce41c45f741a187fa06840098ea7071a0ddcb0741a18ad216d40b38377277e0e3c5fb838b0342086c18d835b23d22d621fec167033207442d984932d2a229c83880130fd216d42b49159118244bc39993bb070607449df899f23d2264c59743a7978203bc0f581f7191e0e9c1bb8c94874f074424988a700261f7c3f190950fb645642da8167030607444ef93051d9231cca928c4683ef03bc0f5847703ee112210dc18303a2231432d857920ad07de0038b970332001c0fb80dd071a2f3a0fbc21b033207bc0038569074218540fb8c1f179e2da496685b10fea301c466956b08aa304a0fbc19903de001c11089ad183e2f3c5b4838b0b6207dc603955118250e860038c228437001c5cb85b3000e2da45e741eb83d62e141d081eb01de2edc1bb8c8f191a2fbc1c5821a871b07441c643a183d6112210dd071291a4e5445a832d225d07ae07781eb0eea096c1bb8477086a15c41d0821b242d0e860e880070742301c3cc8bce87430e842b88007179e0e2c0fb940b18250e8608b81ef000e0e841fe83ab074e1d0460343fd83a2001c5e6879918090e9e0e8800717921e6460043a1822e07bc00383a1183d086e003821b13590e36a4688f483d703bc0f5838d099e0e9a1f6c571043a4ab40308fe702c227748bf95e3017652a462d8c451922103c5ac43a7943a07ac52181d1025e004c0f38a24825f04bc521438d81de07ac2678a4483d7067c00384771846001c0f583fd225e22d445f87e703a2001c8f5948d179507ae0038bcf03cf5234b1e412f8e7246cc8f540ef825e03bc248877506ee096a077c0ef033f001c5cb40ef83d604bc224848f071a0d540cf819901ba5bac2d68167000e079c84b8bcf135a2ffc0ea80ee83cf16b40b3800708ee2f3c4d68c1f03aa1da40f391db0fbe1f8c030806b22661f6c4318bff232a077c29e83c30f1e5464217419f800e0d542dc856927b6452410a849f184a2f3c4d683a703aa1da460f819f180e102c2d893852a4a1f7c1afcc130d9e3ada0cfc007183e2f3c0ea816720c2502c5ff835f1826067c8ed86cf07d61f5c2bb923a871b001c1c68b72874f15a484b918d08150e360038aef074e0e3423b819902f20d6c0ca85b902ce)) (q (ReplayFast.packedGroup 6 0x2aac26b84ff1575018e2e8802100c61dd402580af043a004c53c874918990316725894d1e0902be03187750096004c56089ef14f205e43a4873902d6091442f9095150a3924035c217259a2952031c04b01ba018c009806b281215c410e893918b624ec2f38bbf018a02bc58a40c581821d040e892df18e21344622406b8096018c00980dd022e05e403583770036039c12d80172df605b46d5406b80260eb45218c5b02d2158406081e30b261f8c62288630cc6480c1e1806b09c25aa2035c1690b2631143a081812a3a31c2031c06328122afa031c0dd1546045c55f83770b72006c239819101ce29bc00989ef02f24d64b7d816b153601ac1e28d4722aa36e2025c5d1099a03bc0038ac10096480452a80c501de001c560804b00c62ac49008a5501ba2a8c84b952915362aac97c885d0fea558c5424063800e480452a83890ae246d424f80dd1546018c062c537091d018e52a8571022e425c1d58a9b155603c4935806310be018403692ff07ea2992025c0ef01ba001c5518ac1060a012c8a493db093e084452a8389018a123c18784d32465031627484d715362aac1f592f92552216c29e88c924e5012e18280dd000e2a8c0258a550712075c062848e83af001c55880dd1546075c55584d70dca4cb424a9185203e2a6a0ebc007099d012e18280dd000e2a8c0f3804b091e1444213404b8422208c55880dd154613a454d804b26f905560d7968482231f4c39140ef822230945e787690b8a289c06e8c07022e2a4c2d880c103aa4e143ef87e30fca1fa443187cf03be12745ff88b300d6075c0778b9706e60dc40b38c9702aa160c1e1844728f21e0c6a940ef81ba3094611847901de307a0efca930b62171451381df03ae452424f84e909a20d7c24741df818216c427e81df0b060fbc1e1844518261d54951951882230dec0038ac1150a1da41c389ef14f20ea4886806b14aa044484b8a9a832f001c551412f800e2a6a06ec67d0a6603747608a9301ba16dc870896701ba15c4a058aab025e065ca5d8a84832f03742b8918d1d82123a097c0dd0b6e1ec452a40dd825e4e1c10f80dd086a27ba06ec12f032e156c2a38545270e085410f84e52292037418380070b5a05a45778b9722be23141aa835b07060d4412f8b3a860f4e1c10a821f14f22a4c52a873d1509037606e8ab0860b0e8455f4221873a0c120fcc2692b75072e1c3935c825f16dc83085d1039604bc265940b0bca45242a2855b042e006c009931503f227bc50e89fd1086290a0fcc0130042295455f8a791536259c0c1806b24bd04be0e584f5025d06060e881830a7104be29989ef0396418454d89671556159c03584ad07d604bc8ba8a55030603c4467885902c2213420483c30fd6004c0b58a78825f259c8308a9b155612b403581cb1582088455d818b03020ddc0c8801b060e4f6c41e801302f229540b5812f15762a6c04d867114ca19546b3418195762b0455f87630302004c9ed821703f108868308a9b00d64d6c8c68217003615a452a8abf0026060c92f8a78839716dc1bd82210996502c2f28fc10a86072a110c3b7000e289c1db8007077208849ed81d720c2153a1dcc3b706f6482429943b7952627bc1dc83d506f641844b388a9093e088454d848f15562954035830f236e20f41db8ac087730f541bd8a850772482456043b98ed20ee21eac37b0b6e41848c686b309c615a41ea843907c90f561bd84e3231a15a42db906107aa075c5498a270d6605a42a888670fd247cc0f181d501722f145e484750786266c1f5806b095a212a2a8c6b303be198c1e187ae87ab41840038a9b12ce27bc55584ad07aa001c4b389ef20c22a6c035837b231a15a455884e30d6605e453c816b1d12359421187208a9f05a44d68bff1826233c57741eb83d62a421dcc007091e2a144b3818b070e0ee229dc18115610ee6187910287530d641d442978e720a5c88343a98fc20ea41dc912c8a7315848f981691ad514de1879153150914d64b8800712a514b64d1800712b907e64b38a8515362954298818b1556076c29681f88303060455f45338ba200820c0ca7913de0604560453195823a64542452d81e214f42a8452994420e2c4fb4515ab9a4b02289c1952a0907960c781e4860f29bc183896688f3301c54984791359143e3798aaa89ff2a8ca098a8489bb001c4f7430b800e0c2c187895489a71a5445b8861109e22dc91540c5aaca1a5441888b70189119e0828146884f044c5554111800e2b04542811107ab0d6453c4111800e0444b75896682231da41c383a3091e001c1879565225a440c419853d03161f6c0ca839b084e119c54d410d89665972077c5690a06301c5138a93184624344848bcf03aa03bcb0a89ad01824e140888c150fc6304c39990f528f205841e1819507ee04345ff849d02a904361ea810c81df03bc54944cfaa422a1214bd221052d13360108a9283af03740eb449d935a2ffc25c8c0680df2a6c03789ee8937001c532449189762692247cc1f000e2aea243c8af0e6223ca240c6bb0a1d11fe35185eb0d4d0116022829102ea3aca23bc03f29ad11c60038c0488b32ce40038a6288af1314614444f863a0d6c513444988ba0392069c63d0cad033e93a820a8007033c00180d283cf08440f344378d42226421b443d8cf20b143fe422f8f86201c11744378146) (q (ReplayFast.packedGroup 6 0x642d3819b17262b849088bc300ce0e4c3ae88490f41066e0cd81e900da169c1c781e500ce1d743d092d10de62e3a0f2c19b03ca004a0cdc5a700da07a41c7819b00ce1d7433287a0833707a40cd801283d3004c2ae85a70bae21d445b8019049e5aa4930410780322c52036c107265601b20f2c55d03c9041e00981e900da07640e8916f020e2ab45c84107820e2e4a127c01915b6099457341e980da45bc009806d03d20f54824887510e622dc88888251776099c18d83c7177d07a600983d5084a2872036c01300da07a49978b9083d301b40ecc01915c901b6009806d033748441ea8bc080db01b403cc019049e25f2036c06d2092484443a86eb2b3901b600c83d515bd006603c8019033501862d38580806312d49e5401980f2001c48483ad03b2018400c81d500f200c4003806d06e60c1a036c3ad03b201840ea8079000e370c18281d3180d018601883ad0ada00640ea80790b4e001c0ec8bff09864b1c99288751b862dcc8888c070d6e07a48b085bb01720584aec851f18260f0c961806100da54bc59d43ad875a075440f800700f20f545cb41d9875a01e40ec4297898e124200cc1d500f200c42d38007075a26b460f872510ea444445b8019172e0f548b08dc31832058460385030ada45b42dd87b90e66147c93083d9060a1d0c03c8007121a24240188ec523be1b9c32484112a5e01e40038bff135a307c1db8b3a803301e400383ad135a307c3928875116e4444486890903aa00c40c485cf0b4e0e6c5cb83d522c2370c60c8161180e140c2b681c70f7245b45ff8733076e498459d830506ca107412f95eb0e86226c45c801903ba044c14b43b7861a1c9443f87d110ee213426380790b4e001c2b1865500da0edc3f791f1081a1b246038c1307d24cd21dcc4b118210ede2e984c10caa21e21d6d6bb00610d269f88ee083cb2fdc5c884eb1175067e37c8fce82d3593c018410787aa2fda03cc079006300c40038107078a00c421a4107833e00c6225810702d207940b385a701fe21d48888030852f0d442a296b70b7a1dc4841860f05ea0ad414b416987b6041c2d381e501fe21d48888b910ce60ddc5b1410783ca05a40838bbe82d30e540f280ff10ee1f6c1eb816902ce1ac447684930c424d2c3998013165e2f6c0ca825f06c216ec1a483510a8a4eea0b4c3b707ae07942b283b903ca05a40098b9102c203fc43a88b70aca3c1c9308733075a2e841ee81d3211d0f762d38ba11d86074c2dd8ba91732136c29243db875a265a1dbc39503ca03fc43b87db10ea44441d683d7076e059c35888ed0926229c310934b0e66004c0e78b2f17b6065412f81a706c210748b4820b001a4abc84543b797820f5c0f28565076e0ee610a8b90876f07940b48013072a03fc439856502c20ee41db904b034e2ca21dbc195072a03b40898b2906c2097c0d391e906a20c7c2a290f70b760edc0868bba877307940b4801307b652945dd806904d61594263830d17220ee47e98d9703a648d21edc0ed177601a41868ca287af07941d689970d62267a158c2b10d622fe2158c0ff10ea22dc88885650b4e2e540b48f07042a19cc9ab926100262e940b08b6701721ccc2dd81d30a4a1adcaec8b9b07861b8c5d6416982d22e420f2c44b144a0f740f283d703aa370c5178ec3146212c499282b087af28fc79f82b186ee28420f2c3d707ba291450e8a430ed207546e181950722169c46e88db145e16ec0e98a2d0ac6130c44a9613042a0df4992887310ea1ccc19681610d1a284441291110a4a0dd48b681e907b60f6415885450172079417083b524b2094a1eec3ad129d0f5e0098a25143a0f560b68a14878b1ac45e743b9972218dc5d043b797562e9c5c7863717390eb6a2485d10d7e073c1d680ff10ea44442d3918b033d0eb60039449144d0eae07f887522221ac44538bf4842f158c10b41558ada05521d4c26b089d0dce76b8372855b0b2c15643a1822e115a1b8c74506e10e7648b817481e303c43d54389ad6e2dd21b9c1c70a0d00562848014855b4494156437187ba01d210fc389043d0d7e372842c80fb062403e9242868f001c54243079b86301a0f9cdf5068e4fd20aec15d03e62aba14bc0b705ca591c969835084b74c4c52a41698aba05a2122caed000e2942110c0291839087e417873f212a44cc2bd8579291505a60b48214843b08ac76f421782c20856b2b9548842308947734201800e00a455a41e78b42181a06ec5a5222d019611080dd00c9078e10782fc83bf15ac1eb41d7805228f20c8c0731dfd06062b584aa82cb00a464440f59c123efc165901080d7509407f402980d613d4014406b80d60dea077ce1f1c620ca4714404b9bf2012c7ef40dd8de65442057ceeb013b114c77f406ba41600a2031c0f51aa9012e2298fc88053174401080dd0096259c56080290b7243844f7919914f2018c8a493db09de136410a818b14aa01ac8ac8a9280d70d641c4820080c72a6c4f78a7915462ac40bc816b078a3a5c97a90c707be0f847528e5d0bee003419590db1d0d00a65518abf0b5e29e456080290a56456454d8297156100a655f85af14f22b0447188df1526018c4f7853b00524f6c10a8a5480c7027475f8165091d012e2e880210096018c9ed801b042e4524a5080dd157e27bc5608aa314aa1d8c2d78a8500d6076c3f692e9116e) (ReplayFast.packedGroup 6 0x17e07e807900c259440a5816300be053a0b1cab314a22a0455c830d07160e3c768405f80d201842d2816d06b63b3c02f816282db0794539414b92b2254c4b48963167a25aa07ec0fd13dd01e607e802900f200c40b689d517de0754646814b176d05b601881d680f34cac03082fd01fa27bc4b380670f3a1b243798079061a3b3c0b4c35b14f1053e52b8ac3157a053c54340fd80520e3c07e4131956a2afc5428a55167a2b0207ec0fd0062268401040fd80c25adc0c68ab512ce2afc4728a850b4a03f4560931314aa44fc8a082092c3610ac54d8013098604c453c40fd8b4a01843ae81e314aa019c3d092d10a1d01e603c8ab280df12f40b6406186c200a403081e9004201ba030c06f00c207a40b4835506c6060c07e921104c9060e5c88ae5017a2892037ca65156a0184a2481e906c62b041aa8a8513de076453c8a550a62076c989818311863abc0c285a3034a05840098aa30f7201ba0f4d16f089607a410bc031004107a6030944906c62a1455f8ab514aa16940f481f1a6262b020f4c35513de29e40c19121002615942d28a6526562aecb09805f0c6e1ccc0f4806e83cb29ec9898a4a80c301840f8853309ea01861b081e5042e0184532835522de00840cc801901fd07961b08061042e079410c83631409086610c801922de0d8c505921113e108661b18a02842f01840f88361042b00c45a841f180c20d8453241e9a2d22a8a0f2c3630f3507662b28ab480c30ddc030418b80320082030c02900c1058e4a9830d14a501860308163089600820b1cab500c300c42258abf071e0d8c018826b06aa16944b38a850eca29e44f78ac10aca01a4aa494b52c260dbc030887310ea21dc0098335226622dc3ed9601231e1a3429e878f0d92058c1da8719227e3ad46b9842323f1058e364818b076a10b2098cabf1ed22a12095ccb51ecd048609881212cca04aa0a5c5b3132504c60908d7f04da3612090cd972cca3cba030cabf12ce295403089ee820f2d4400c8a6481ff2d445668b2914ca02f450440f196a2066c53240dd92ce29542448aaa80f32aa4529848912c901ae25784c712c101862d2806900bf15940c187b7275d00c6018810700be4cac030803100f1017e0188019162a01840ea803100be066c2818c5b242232541c9806b0ada019c3d080dd1b862772035c03100c2324402f8c5b0976290c9378bbe80c32fdc018c06b00c2017c078819b0ada006456f8afd0eca07546e1958f12fa2b5caf18af50ac600c425a82152c2621cc43a837d02c21ccc196882522221a34161852306ea4d5c8608bd081e301ac03080fc80d70764030c06b00c2017c1b1920f03a2066c078932b18ba370c4ef95e30432311c10b91ae81e3066c2b6920f03a2140c07880670eba0e4c3d280dd01fe309c6e189d681ff483c07885a713864b443798c4a81e3324c6138c5c80d70184907806b26560992035c06103a2017c0788c27174203fc517406180d6017c1b1819b0ada2f6c030838f0c36267a06ecda10eba17340c695e3029501ae0e8824e80bf01ac5fb805f00ce4c9c0b1405f80be01ac5fb405f80d604c45fc812103a2017c07f806b033616ec2d380dd144a1ccc1c78363069a45a40b08bd9243641bc44a4163826204840e8805f01fe01ac0cd85bb17e628941c7872506c656541a6413180d62e4206ec1d10b4e1d8caf3813101ba22d445f852f212a4594b0281f081af060c38d406b81ae01ac0cd856d00ce17342dd850306c606343ae839304ce36843d0834d113a45a40a5c6f32c5d01ae06b806b0242017c03385a7177e1ac43ae83930f424b442c840d780d601e4090406b8242483c02f819b03a601ac0a5856d01ae158c9958c468297483c99582b1148901ae0cd805f03a6052c2b680d700d63a04399872522da140443a414b8242483c2258264824300645728019162a03f40cd856d0032074c15580d680f3484464a406b81ae498474088bf22ca1c9202fc079265601e40cd850300be15b4090899f11fa01aa090c19b0ada140c09089dd127201ae944806a8243066c2b6850303a6035c2b189b900d717340c68da10eba0b0202fc05f17ee289400c881d03d1017e03c80fd01e2017c52186b1177d017e00c819b0b76173403388450336074c1c9805f00d626e202fc75d00ce16ec2d385630ba60854b09887310ea05843998825222222dc292916d078e0f642a3831b2b56017a078c019103a28fc1d58bba80d7110c6208a2d122a2444aff8565030601acac28c33042a49e4017816301e103f600c812080f3066c0f2856d00f2277c64a893f17f24a24623856301af584c41f821480f3066c03c81e52c7203f44cf88fd09ce08641b1818d01ae436407d814a81fb066c03c81e52c72071c2dd801924222c54473897d2512139c10c8af50ac60d8c0c691af01ae43640b8814b06ba03f43468b0309520df20f2c1e517f2099652286b1178101e60cd85a700f232546498bf903a6311c2b185d3042a584c4398875104a444445b83c7065a2f0203cc019103a169c0f280792422267c5fb821909d644f41b196c283cb006440e81e524222fdc127ca2503d303fc5c841e580322b94090c9fd0d622b7a07fc12101fd066e009819b00da45bc9978bc124222e420cdc01300322b7c1ea8ae482db131c57d406d80260064036816d265e5aa4456406d80da))))) (q (q (q (ReplayFast.packedGroup 6 0x6c05e80170f06066c1b181a10546017c361801b03360d8c0d08783017a4ca40cf801683430e64b3694d88337066c018805f017a1b0c00b8029046e06820a7c029029d068602f819b27c21b0c00d80bd0f061e1c786825106d60f9c71f8012833f43747f9419b86c2017c2c786c282df1ad405e416382c605bc48441998aca0d6476d4185831a0d4a0c0ceb51dc20cac7824177892e57a20b7c00711c105b61038e4282c700a4018892e82a7044411c9336825f3efc7ca82bf202104760038a78822304440148932822300c44728007121903fe02f81f30179034e10f91e2817f598c75a40bd94de02f40108a6f000e112c5b940bd94de001c0188b7280ff09ec0694025877e06343b5802500fd02c66018007154102860038a9c813704bc5ff407f8ed615b48488064809f0d1c5e7402f800e259a012c60d0bf657da008c49b1675003e3af85ff21ba0d3a006c56d0a0606341fb875f0c0618042f9800d0b7a00441b1836501da003c91f86450c9a156432483fb004a1484235888302e206d48fe802310fa00bc282959b028e119405882e106f100be38f804f08b21c0c7f090310e1640aa012c18d0a0615b43af800f0ab2192432686450b7a00441b280ed06c61e0c38c80251e5e3f847b28fd91fbe09cc37c8458804b0634281856d0ebe003c2ac864900220d8c32287830e3219342de836501da009422c9661205e1bf4818402590fa06ec075400f8b7a00441b280ed0c721dd40128783001e00bc3208d3f1a3633ec67f8d430c3e1bf433a82c904da1a7c7b18258805f34fc68d8cfb19fe34f430982c904e232840dd8ce0801f192c323800e804b00441b2852111063382008c269005215b40c6875f0bfe00341a8834f21ba14840e491af0f060ecc00885cf0b1a50bc113856d0b7a02340a281a080231d7c0c683510bfe0d3c86e91af076614843c1877f0ada16f428f80290a060fdc2fe800d0eea48fc322855912da56cc324845f08b6110c38f807f002200bc07640118572191431c827505520b841748011004a3f4c5a78b47167d01fe2de8503005a23640ae9150805f0e6c2024025804a3f2c7ea86fb1fad009601287050dfe3f6a012c19f1f99004600882591ee2377c7308e2b2cc2046c01780a1213d004640290c30f82220440b8011004a433c08d80070005009670c8e151122386a008ce3b1c72224471e400f8a9a1d7c91b400d8b7a06340b1836306f205cc29087830efe0dc42de95ad0a0606342b6816306ca026c3a1917717460d8ca5e81c7004a0044006800f0016066485380bf00fe078404c80bd0c1e1a242e140bf8052140c00e8227020e0ae4285811d01fe3d5c74e80bf1fed03fe15c850b01fe35a46cc8d7f06520444ab440ff85120a3c797409b82e614842de818d02c60d941b1856d17464ecc012800d0332142c3c1809b0572429c67d8cc91a7e349405fc1530c3e0ca4123816e8137026c64e40bd8bfa0fdc22040ad86ae299204dccfb28d23302018c181013600c41b1835500be17448b780bf01fe00640568a11017a1ac456940ff82ee02fe018836306c202fc07f832102d903fe018836306c202fc53280ff00620d8c1b080bf2892126418082ff12c903fe018836306c202fc0b6803106c60d848b780bf0642061456040bf833616f402f8809076a00641aa85d1017e3ad411f80fe830b2a144f78abb0a6229543b493132bfa168c4658aa308aa1e4c9b38aaa80630e3c2c28031030906862b795b280db01b455f418583022afa0c1c3311e09058e2b6816283031dd40b44045808a039a0bfc2c51efd05de02f8a6e82db259c53282ff093105a602f837e82c705cca98414f804227aa0a5c18925d5017e1bb805f089604c6014812d80422ad202fc031157e04b4a24805e825b112c09685a50062096c560412d80622a12086c5bb08d503f654184bb14fd021e084808681bb037412189b50342274a079c95f003226fa02fc37700bd03b62b690c11746535c23540dd88160e8461e84b918a5018ea9a8063023e048c6d440d78ed205da030cbb70c6231da02fc02900c2017c06b8217156d035e030809a80bf0184646839300ce1e8402f80610d0e00c44b486c90c52295a04dc031157d0186014806080f30204079406180c2085c030805f26561a1c0188bb7006216cca538bef13aa32245878a3d02fe46ec8d28c550fc6004c0e987db01ae30fa034c08104c1018655a807903de01a402f809b02962a140ec8a7900c20e44b5b961304be069c8f4831f02b227a412582cf0515026e03c8391025a017a03cc131265601a602f806100d20e5404d9651041e069c4b3904b01da044c55a807910e62b0455d810d1555026e034868700bd01a6098839700ce1e8436486f301ba2ad202fc02900be0854532805f80be112c10b405f80522ad4014805f02d22a140cc806112ce01a46cd809b03b22afc034816900c2584c2d28a790e660dbc8d28161002606047f981df04a5017e02f80fd0896085c0a5ca55041e27ba07ec0290896085c0f7813080f3585caa484c70aca27b202fc05f00520854532805f80be01e410b405f805201e407e805f0296076455a835f0722065410480ed2282073c37b8967157e018415c8a850b4a55243b2961310e621d445b877b1582237c53c88e315560d6c39a84b12c821b4c3688cd32c5217c20a5c0790261) (ReplayFast.packedGroup 6 0x131c25789a681a7047425980d28217042c252811c83a7532c2578c0080cb019410b812c80cb058c03241c7848e052208ec0291602021c607410b80522be40438c0281a700a44bc89a9010f0d1c0428087221a1372043c3a306f6021c100834703b60e1406980070746259c668848e81a7021c100800702c6034ca53847d03a6167c2d085a315622a8c2b6800d038e042a069c201068e021405680d3070a001c560802522720472056c007015904760038ab0810f0804003921503ee047404381f103a6168455841f1801a08041a38385000e0e8c0b181d30b46087c944827b2cde4b82043c11d02de07dc90a820103de0e8c0b1802906ca022c23e945b0cd2092411d8243010e074c0f88171080907c63ea956f2cb5074e1008347000e07c2043c1d3010e1c5cb4741f7800e485456083a3068e061c0b78201000e058c9898f010b42168c4b38ab11546130c0fb8a9a859300a44b142c7867e0bda161d2ed01090b0611b816a857305c4011411d8746061a042c085023a00c45cb41d9841a076423342b58c3a4392119c5990465067e2fe843b033d0ac67008dbf065a387210fc02901622a245528a7714be087c8f34165891e00c40b240bb857202ea02ec2b900b902f64c780bc8427084c05e405f80be02f2107c20f0179011615c8044855b0ae494d42ab8b8602f20f2c1e501790aa615c836a85230ae47bd428f85724ce2145c2b90521077e0ef80bc85130ae4ad7427bac9a02f213ac2b9070109ce15c90b484e30ae4988426785724da2132c2b929b1069e0d380bc834b069405e425b85724fea12ac2b926d5094615c880c8307060c05e424f8d5a02f2126c2db0179092612480bc84970ae412a424785be02f2121c2d9017908fe16980bc81c3038405e423d85aa02f211dc2cf017908de15a80bc81b3036405e423585724292111c6b70179086617080bc842f1aec05e40d581aa02f206dc0db0179085635e80bc81bf037c05e40bba5361d347a085bb207d005e00d805f017a005c05d844b0062017c05e80211d6a08fc53240bb80be02f49f094071b4e50da054c0a92d5900b6016932b005202ea0a5c68502d50446088814a84270444b40407d822201f2107c111090d033e08880ce83ef04440fb405b8222016a0f6c111073d07a6088855483cb0444240401f8222007a0f1c1111e2d0786088839c83bf04441c441d98222575a0ebc11124e9020e088808283ab04441a541d3822257ea0e7c1112461071e0888428834f0444a7b41a5822252ca0d0c1112201067e08892a681f3044407c419d8222199a0cdc1111171060e08888f282d7044430740238222008a078c38f01e105a65758007149d053e1129420825b05a41bd40c78052001c0638b3682530c7459d407580ea34b2073c22701ce3b9208acbfd17f626a207fcf2f1f7e0c8c7d840e7844e0d22063c00700f64cbc56440c5818a33ac694832b1a390316062900319ed031619183311a41024e6968cfb0646349203accfb06623512039cf55066240b2030cee503063ad2020c02900c100b6063805f0052024c063805f017a030c0208075005a0124a5b807280eb017c020925501ce01d400980c3018901d607380c700be010492a802900ea024a074c0e901fe0c941568e6281ff088c6f140e984260afc16283251bdd039e0618041018e017c7bd805f017a3b7c1658dca81c735541658d96805b3d0401689ba815708f407183250155027e04f80e71fd20cb480740e7813e0ccc1928ff881c73eb46ff82bd1f11031e061814f1dfd030e02f801b06fd02ee018812c8157084c735409f9d3e3a0c1938e8a810b00a45db4041829e03fc0a780411776027c05d805f017a005c5af805f017a00a47ad8fdf05763e9412680ab1d4203a40738129010a368c0ce8031143102ee020814f1776027c02f80bd002e2d7c808409f8082017c05e801717762d7c0a783b51dfd024e01880ba8083017c05e80c70186027c020814f06fe038c86d90a70e5e1e242de836b01260cd478d40c78186053c02f81250179030e04f804100be0b5c30280e321b5027e0a780fe8133017c03880bc8083053c020809900be02f478994830249026602f80bd076a031a020c0c3013e045404c8040816f33ec1948cc88133017c1da814f017a336402f837f01560b5c02f80b701ce038c04c944903c1026604c93a68083010404f4115813e0ed40a7805f033602f204fc09f01e3017c2c2837e813f030c02f80b7029e02f41d883b306fe1e143bf819f034a027c07880e301560e540f08ccb022903c602f80bd05de05ac72e409f80be02f41d8819f016e093404f80f10341069602f80b719ca339c21f81a18b3a02d41ca965e833f067c12681a1034a0b341d38df0834b3eb41918fba83430b1c0f6419f879610fa0b5c325100503c66728cf3195101060a7805f017a0ed402040c380be053c1bf801b018616f43c4816b2c8d030e078824d029e017c05e837f0036067c1d8877306ce08d40618e070656374a0cfc48502f103c602f80bd029e03c411f8e5d040e4f92078c05f06fe006c05e80f10b7a1e240cdc23b2c8d03c66c1802906c203c20b5c05f047602f20a7c02900be02f436187810f0e1e0c00b8031033619fc1688edd016e53c4360916f0a823f9484880131e82360c1b08363029e05ac11b8cc505f64faa0cdc05f0d86)) (q (ReplayFast.packedGroup 6 0x323a0e9c361002d017631693c10e52118402e41d1879e45a4723851d0e8610ec0b5419f8bea067a088c20d0221073e13a800e829708e40a5407180e208620e2c76b02c6073c357872b0389072e15f8430838f09e41f641ab82c607820c1d44d111103a6094836c81c7006452e40ab87fa03a407183550522021412a878304a2060c05540e981d2038c0c1c26700163b8c1aa827323d20e3c0c340e98d1a038c148808504aa18d412880e881eb2a4c00c8c1c81c7060c1488267007e09cc07a82930542038c7ef81c70522099c01f8273030603d414982a101c601347ec81ab1f91071e1488267007e09cc0c180f505260a846cb80e3838e038c6d141c7809a071c70c81231ee640bc13e9022838f0b2c70a8e11059601de03b8dde835701dc7b241a79bda0afc70c40f5852203d40c1c78307f9052e320814a82df0a7cb8040bb81765bca0b6c9a90032256a0b4c00706b227ba094c3a9025103f601480fc824f114409381690632001c00187c30f8e22343da882c82d3206c40c888d110220b209ec789239a16f41544131800e04760438a54803b189c00e41158eea0922089c1d10b4e444c04240b1810a02c40ed80071656388459a4109a9f211dc0e4410386923b9207ec1af045503ee200861704b903ce140808481bb0cec2ed83370409034e7978e7b066a3f8a068c0d7010902de7978fe306563ec2059c72d21b901ee019805f207a143442387c701a2001c03d8c1681632cec0438a46801f07c400740a18052518a046c339066e0bd2039c3bd1cf501ae05f8084801f07940074065858e0be2007c00f0491016e0b68f3b01423ff2007c00f00b6019411e824d048e058c042802900be1e0c10b82a326ea069c107826900e61bc427884f700d60bcc1a0808d028e08940d880d3037e02dc1038cc7247d0236047808d06d101ae042824d00b61e0c0b1806526ea0bc409e80b10a9601aa039c085049a003c3c18163042e069c107826900ca4dd411e802901660bdc32883f300e502ce042824d00ca003c3c193750546058c10b823d048e017c05981830eb2083a059c0290c8e07e417b834100e645e4210841f19c248fc6838cfd1a8232fc67c8575193d01cea4b84fa801f003c02d8065047a0934042805f06f61e0c030914b066e0ce417982f500d702cc3c1808500523ad47798ce11e0a0cd413b927b1c9603ecb2f400f80b6017c1bd914b00ca08f41268163010a00a402f87830f02093c0d38227044a45340c6821f00d60d1419b80751fe606bc0d9800f28b6156486a807305e21bd424581c680e70bdc809813d00e501ae10f8065047a037417a82f904be09a409e90d500d503763c1818d02c6069c1278217229608f4126808501ba17fc18f83f90b96042417983391fe627840d99547038d03760c681a700be060c0ef864b0c9206ec1b28121158e06aa06bc2b71d69016e124823d049a058c04280290f061e043c38217049e016c1cd81950162452c06b825f04d20ce40b58ff3063e2784142810681af0bd417981fb080d034e1518ffd1e7606c4050c3351d0d016e10b816300b6087c127816f0f06028400c8065047a0934042802900be0e6c0ca94a52dc602c40c7811321b613dc2ff86f505ea097c19c80d306162a2454a8a8b03d6035c53e40d39e4e3f441988fb68163069c10b9131041d0286124821702c6016c098406f83b2041489a406b8e0640aa032c02900be045403580b100de01ac081808701fa019424f802900be088c64484c50966028406984c915e1028600380290e022a9a037c06b0206001c07e82c880d70454081808701fa017c03780a100d607dc4ba822312f5028600384c7096202841118aa8814312c4050406b822a03f401480f300de040c00380fd00d603f41118103000e2592037c0fd00ca127c014805f00de419408995e103a60372037c1150206021c07e8065023a0b34264806f12e904760b481158206021c07e8065093e017c08a811d097a072c83285348397047425184bd0206001c07e8960823b040c00380fd059204540818087000e00a425f84a719122a9c90e8a50822b040c00380fd0052045408e84b91531047607e8103005204540038962822b017c25e84b50a59040e02f802900ca03f40e9810b02060452085c10b135212fc644410b897a12ec4d541038206042c26482971809042e08e83b91355040e6448c030992047207ec0fd048a03f4032802900be110c0e58007010e079464484a5096e040c0828aa709aa2a62081c49f0052042c0818af083cb017c0e9c16f06f5072e07e805f044105a6111805f02d2021c60340fd80be0dec032849f02c6017c10a81e5043e12ec26081d3039604246598a9680cb127c123805f0d92019410086e5046609ec1248215043e131c0e5895f021203f40a441cb800e00645e38c0b242205a207ec4c101fa2a5c5448aa50396023c10142cd859a131c2618af2859b25cc260897a84f708cc122c05f06f600a402f8215016108ce10086e500ca00a413d8c89097e12dc014805f00420b245478a99010e4a2c119824484f7080437284bb02c9080603281f10402087c124c05f06f5087e0b781648403017c10081d38dee12ec25780a103a5080601480b10042129455341f78052047404380d3098e12bc4bb41f1842a04b20edc0291596021c59b411d823a303c25989a8823b) (ReplayFast.packedGroup 6 0x21bc44b4083826a035406d80ce810328a45e986b1152901d61c195f3033501a604280ad06aa021c0038a5503120ebc0204047800e412443f883905862992021c16908fd010604380070052013c55a8ac114aa026c2ae85a1070e130c8bd87512531007e0dd829f06d1005e02082bf008d005610d846b21d1002e00b812c8013058c042802900be03cc03a889d012600240a7801f01ce002c00a81a90366010c281851b02e205cc322801d21f213b404140438052021402f80f300ea2274004814f002a06bc00f8733050a02c200ac08501e6005403a400b825a01d43bf800f010a03cc44e80930f0a002a00fc08501e604b403a889d01261dfc3c2800f003e002e00596530141007e014808500be03cc03a889d0012053c00f81af02c6010c1308184808703cc0048029010a017c03a889d029e189c3a587272bd9007e0428015913a040a004c08501e604b403a889d01261dfc3c2805f02c602cc00480430e9a40fc07f81d7003e09ac00a81790256142c28d851702d6056c32283ff0d71005600f808501e604b403a889d00121d3404987850efe40fc0b1801500d2061200ac01f01e600243a68085025a01d444e80930f0a1dfc81f86270e964f7c2ff872702ae0204153808b036e02445388014810305ec00fc16301e600243a68085025a01d444e80930f0a1dfc81f804303ae189c00f80810e961c9c89540818086075c28b81850222191400e876103a243e200fc0f30012010c014805f0a4d00260798075113a003c02f8085018a03fc00f8081001205e4094850b0a363d247b594b1200e09b420c400981e604b403a8085113a024c0628009003e1dfc3c2800f02c606240ba8503014206120bac0f300ea2274313874b0e4e0d3a004c62702c600240c982412ca61d0c28b864505810206062801f010a03cc0968075113a024c3bf8785001e058c153803d2ca602840eb819d004602040ba419d913a1dfc3c2816302ae067c1a7401f81e604b403a801f02f70a74a2d401f8c8e227431390f90c8e003c0b1823703c6007a062c00f043102ce95e818a80eb04b4079800f00be021401482a30166437439787890b1616f40bc821b00ea03140ce4101810a00a405680e2818b0e6c920950305ca086203ac0f3010a0a8c0ac812d001e437439787890b7a05ec01e8179031a086c2ff85f700ea0864a2d80c50cde13b4080401f803e0634171419f8c4e15240e681e2833b089c030418582e60ae20b5c6f7001e3d248038419045a110ca5887f92072206418a415b9e9200e4803414f844a040a079c0851fe6003602f80f30bb6189c85c872b0e96452c86d815b001a0214014814f01e6189c85c872b00be00a42ed874b2296436c0ad86bf001b1e140b18029001a052ca49856d03920f8cb3c819f0b9e1012045c08b273905a644c8002829b001c03bca9300ee3062050d03f0141051e2e781468143028410c407982c6055c0fe95cd00f2084a062c66d0ce203142b9856b02f1051e0428029044e336c666833119a9031604285ff0c8a4374062412b82d22a4a08ec11d1525045637a85cb0906167207bc0330c3a114c85640ab822a0c12020c04107a501de0428029000e03d40ef8aee80db0e3455840499bea01240d38e19010a02ac0268e1d01ee01b4708824b0bee18acb1d8e151c020c9c704816f052601dc6aa404985960af47d28085015640dc09580492c460782095c2cb009a408c0559037010a0af47d2824b046a17dc315963b205e3fec193901102de0a4c6d181d91ee501b6042804900d903de0428235051201b6b1182b08083010419983251f5d010673c83271ce1004e042801300821ce403640b58b9208a2050c0b52111019609687830efe058c0a68187014203dc09587450e8609bc33082a103aa08dc032412b966603de050814d030e2274096878302c61ccc1b494f9110606d40328237029607ac0b1839b294a0b9417681850e32189c0f140a1829a061c096878501420da4a7c8883036a06e407b850b0a3600340d181f081ef04b40a680a106d2220c0da80f729f2061c0b187330256010c0f681ea825753e43c1821881ef1dfc8a6816529f2061c3c18163047e08dc0a5812b13060b9c1768121028e03da0a5c7450e8600340b540a1829a061c09687830052058c0d0823b046e2ccc28187450a2e1d0c1b28165014200f4a93814b033a59dca3185cf0a2506860d08b3283bf4cbc60e41d3908222120d0c14d030e145c09687830f0a0aac1b280a1825a1d0c28b87450a0605343c287830052058c4dd95cd03421afc0b280a11dbe338477f87070dfa3be478195050d0206720a6c1d302590196096878300ca0862017c147029a00bc04381de81ef053407b41f19d6a3baca9e8d7318123be2032c1630efe1e0c0f8871d03f2019409b820106d2058c032800d18361a2c0ea42018e32198414d81d505ee1a2c60d41f98f0607c438c86270e3a05e47a0830303f240e426f83650cdd07e609b806483e31e0c3bf81630e661b7c36d81d502f24f7c0da81b102ae061c1218365258207aea9e80b083cb2cdc0038a6081c7038c59b41e19ff60cb4750402f805e26ba0c2c18506d1077e017897e81ef00bc4c34031805e26bc003896a805f03dc01780311359076e01789ac81ef00a43c5802112c50146774811f00a203dc40941d9824609f200ccac10032))) (q (q (ReplayFast.packedGroup 6 0x3f400094d7001e021481b8ea10666007c031404b803a517c05c803f005e003c00090c104a618440218032800719e400780030f861f1c42087b50d42015c05840339dbe3bfc77c8eeb0cf21c1c0198453086d010e01f80b9005e092400e80b9007e00bc00780012182094c308804300aa3bfc33c805f0096028c3ba909b0d4901560218001017200fc017805f010a00a407e840f017a018a025c007005203040b68227015d010e00e803f0002094c30890c129ae02e4017800f28be045c02180550096113405881450139015600380a3001e017c042802900aa02c401980cd0f861f1c42087b507920f342858057205e195407180c680af021433c8707217e40ca02ac0a3001e3f7c7e486790066033409687c70eea3d62021c0b928be00fc017805f001e0004860800700aa051476f80431dd501563908475089a3012021c117000e007401f8001218202e4017800f0066010c229844d028a3bfa021c0a3062e033200ec03f00024304a6b80b9005e003c02f945f002202147d08fa51efe01547d38f9d0e0e00cc00e80570086001c043813b1c5a0c5cb1a4087802200a40b682271d95015e008803f0002535c7d38f7f017200bc02f8085022e046c7658e2d29d603f40dd8e6f0666018a021c00300861f0c39c81d2803b00447bf8fa1001e3e943838f9d00be02e47cf872108ea11c407d4001817200fc017800f00be517c008808504d60a7c14a806300023e847d28d071efe3d7c68487070c2610cc71680571d9604e407e8e6f06660c947d38f8d0e56176c00e8087024e3e7a00ec05f01fa00a411581bd012202244de801d29bd02260de89bd0b76147a043d42b0836118c22d92b90faa16743bf93bc80ab004405c803f005e003c7d2844308a2114c7cf942b1f39000605c829f00c60a54135803f005e003ca2f800100aa3f647b28fdf0c7a19e40448613012a10ba017c265005d015637b829500023d94a2f8fd90c7a09ac014805f001e3f7c086843d0e0a38bc7e9813b091a13e4048821c800302e414f806304d6517c15e800f013e023c37b810d00020154383863d0e1640a404394570621021e007805f0052045c08d8eff1c76123427c80910455015637b82bd001e017c0518085005240bc33c8c310e12203c23d9027022e046c77c8e3901fa123474e84f9213a106c0584001857a003c0518007010e0e941878055205e30c44088813100e1f1412b800101910156383863d203201541788e3a811f027c15e800f014602e414f806304d6517c01480eb205e10cc31e8e3b28aa0acca2585eb206a03cc221808f089a04ec24684f307fe026a079c63d0626001c445807e811f003c02f945f010a00a422190b32856023c0488721205228fc1ac810a81d7027c15e80b9053e018c14a826b28be02246188811102a201c3da82590bd202542f6409f857a003c05180b9053e018c14a945f1ee23dcc38386130cf202249a780958cf20b142218451216650ac1ff90271ede071c7e94089a8be0a543d48fc920423db43098c311022223403f4081807e03a4a6b80f3035e01ac019845321561a82035c085204a0ccc74b406380223efc7ca82bd001e0864808945f201a1c1c03190c10f52401a031d0110c261c1c33c826b052a3dac31e81c703960ffc22190b32961017604282311b7d0126008812503ea0252017c01100923f7c0bf8df880431e0c36a805c803b16f4b4240118296004433e8021001608ec11f805f010a00a4031806b02420a140c6833906860204172802f044e06fc0d8814929fa03fc02d8413003902060a58011001608ec0358109024101ae010814d0376052c0058011047601ac19c80ea80d700840a681b50376002c035406382960084005812d001e0624031814d037607040988081073606242e782092486063c02b8595013e054c044801c829b052c008800b04760024143810985ce0202031c14b002219f4010800b0476003c11f805f02420a1419f814d041a00c403181fb02110536010818905ca08220a5c021001608ec1b28009261d0046005805f002104c617682eb041100860108609004200a40c58ab50042002c02f802901ea008401480190016017c0278021031627bc005805f00520e1c250800b025a003c11f80850332568c2d1849f0ade065a040c00b001e1c6408681648043002c096823b001e017c01081790b7a020403287890eda4374094408180160084014805f044a08ec04280091d5604c459d82af128e05640a740218052002c02f822504760214a10814b0052002c02f812d044a021419b833d233604c45498e4b042200840b385290101052e005805f00520894035c23b00d504360869031205e1bf47ec40f18066221485480c88017061c005836101e104a60428029044a0602088cd99065235a2076c36501d90436b308fdf0df21c1c7f04109832a0cfc10582e500e103fe0428d2319f20ca466340bd86aa03a40a680f3031a15b40848281017a147c3c2958b015502f60c6856d039246bc01481630c66146485c8783029600940c58227078204fc0a2815503e610ec05e40f381d205342b6808501e61ef47f940f381d2001c04280f3167601840d7828481e7001c14490c10156476403b40cf8432112439040b39c321c1c70a40b1a0461c1c810409f8b16566204dc1830cb1024e4dd810d1e81005e00b809e8117) (ReplayFast.packedGroup 6 0x340048005030e04b400787751d9635cc75a8edf2a7a3bfc6ba861f0fee200423d87b51dd241347288e250e0e1bf438484431df23c0c8a18ef28013061c1214005801a00a41138609002600340148227000a000400a800d0062001401482270312000404280090392007c0ff833700e6007408f81111afd0026009801b01c2036400b800f001a50f40148227000a000400880850a7e156c2b681bf0e920a0400482850efe176c15780cf01c604040f2817708b1007e009801b01c2036400b800f000a00340148227031250f400080110392007c284815f03ba1cac0118749274e1d2c3bf85bf0be6189c067833d022a0232011c72b0b764ef4a49877f08be25b200fc00d0026006c0708017000a00a4113818902c6084c0088163010a429ca95810f00e9006e00b800d0052089c0028001010a314400d90a7050201cc1aa81bf004600c40c58a93032e0c2400f952b2a5e299a00fc18b00520e0c00f4023801a00860148609044d007e3278ab48037004c002800d0052089c00080158362005200bc013000a00340148227003606c400b401b801a00a41138005010a3fcc02d81bf000254bc3048339031604845324017800200a400ac009050a0abc0834013830e0036061800c800b0014006800500be0a2c87383b50036005414882dd008a004c0164015810a0f4401e400d80be00440c882dd00650016008802904560014006824305ba0642006c0011ae6338400880851d6a035ca1080bf0bb60da419c826b1d76014c12b88050ff200340108190801b00046b9800f1aea3bfa002c0290456000404289bb02f243a415690390a16090c221953d1d6a060420c851b1dd50006042801f002a0004002800d0096005c8748102802f0054000800d0096001400f808500c2001400f802f002a00340428029002e22740734017802a0004006804b002e029c0544017802a0004006804b02c606dc00f807d002e0014004802f007600a481c803503ba01e40118059050e041a01ac0150002003402592c0805f0054000800d0096005c002803b003e021406a81ab02b2040a006c0050002007c042800d027e5082006c00d0002005400f8034801b0214002801f1fe6005c0078011006e3e546958f491f7e404433c812d0efe00bc141800d201900de00b800f000a021401b8f5b065e3a8201bc015007e0dec0028e5d0002005c67c80111e3a021400f8ff30502176c007803b0eea1e143bf896d01420394221845d08be402c7a980370c3a0ad444b8841079210040068f56807f0014042801f1fe600441978e7b1cde331c13f8679025a1dfc017c61f010a001400f82811fe6005c007800100761dd43c2896d01420394221845f0d4a59d40454017800a00f40028001002e04fc0194017800a000400a801f005e562c00b8783028d00be0028015003e00bc04240358b9e50bc05a402f839e3fca00bd58b0f0202ea002c001003e004412182dd025e000412182dd052200b4a2f8011010a0ccc0178017000a0afc7d0401780020b741218291002a007c0428e7b002e096a017c0850002090c16e8291005a0ccc19380151d423fec00bd58b02b2417409e4005810a000412182dd052200b4199832704e217d42f980150022058c15f87071cde3e34ac5815920ba56f40ea81648003005400f8001002237b47048017007e517c6fc802f1c2a003c70c80b3000a377c14a94d71c3a017407481af1b9500163098679051a18f4002887100fd005e000801f1c1202146ed832f064636fc700815913c2372a00ac01f00020044042805f002a382400b8ddb01320cc41918e1d14361e0c9e14017802a017c01f802e802b017c00f8011010a005414882dd04e201342fb8035051e0a2cb79809321b6005a01ac01500be0b74008813f032100b60088fa7206e0afc7f14015802a00f402f4015803e00b4237846d006a02147f98015054500d63c1812c803f007caa7803500be0ed4019403d802204940248142806b021400f8035007a553c021813f017d010e00f80350266004419b94ee806700440194035803e553c01e801100c6010c7658e4b1d6a00d41b4826b05320a9476f8ebb1df20aec02a4043803e018c021954f007a021402b80dd017d015e1b281ad0382007c031954f007600f40428eb5017e337c6708339067a456c75d8559012e0ffc20b83f1082a3be4a218ef31c4a07dc0be40438086015c031c029081d015e042803d003e553c06b4043803e553c01e813f01a1007e00f804306d200040dd8dca80ab18f4a2792688007004400140438022010a01ec011036a00f400f83690087017c0b7815c807b06d4874804306d20a7c025803d00ca04a201ec1b5007a1452025c13f01f9010e008805f076a05bc019cecb299a3b7a00fc011053e000e0ae80c48003004405c80010006031200ec0ef0109000e05c800100220572000c0b9007e517c017800f0002094ca6b90c10c2200740518043003e045c02a86790096000c019844c80ab045c051902f2046032c8148033828a00ca025c0851fc63f2407b873901e1007e00e80a30002430401f94d7017200bc02f945f0052012c07e8055003e015c03180e9037a020403585230e0e114c7f1807b1cf50206042903306663a7202bc01d00aa19e402580a3007e00041298611218202e4017805f003e02040314055817200fc017805f0096)) (q (ReplayFast.packedGroup 4 0x21400c812b0037001c00281ef00223e54005800f202200046cd80138026041471a4019800a5aec0034017800e0014b5d800d0016003c02f8005000200440b1808502563efc1b4826b1cf63dfc6cb8fdf02f22c4c28580150486037c87481a5016e3cbc0a8907d005635d47e487f7077600e40a084031c5e04dc7e94015800200140058d9700223dfc007811700e237e414982a10146009c7b28fd9045e0322009c0a500a1003600380098c12062a003c00b00be0474005800700be00a403b8aef183a044c0558a27179e48440128c24800b00240618187001200a4113800d03162ad40048029044e0034018822b000a004c07a818b010a0d540c48029015a00640278ab1070e079c02081650cd201a2009c0090052089c115800506aa062400081630ada07a40e44005801200a411380f5001200a4006803104560014000801500da011c1b28012802b0dec007800d00620024014822b000a16f4000801100e203b4009ce091b36048c7df400d804200260088ecb000a372c004805f057a3b7a004c12d000a372c0008d73030e0024712811903b500260008d73000a372c0048edf024600c4033879d000235cc76f8123001e3bfc01380111d9600a4006844308a611447758ef3218e4e7c0e29626801b028c3df40098006001600080110052) (q (ReplayFast.packedGroup 3 0x1ba000c0070c12002c02f8009000e07bc007800500020044042818b02563efc8088d9b00263e52004c00b0006001c02f80050022007c1b440038006005c0b080070016017c0028163010a0034004812b1f7e0da400a807301a60cdc2ed808301b900260018001002e05840028007041a070c042807301ba034a001c007001200140058003002e0584003805f02c6021400c812b00360da400e833904c6057c0d24017800e0014b5d8017000e0654005805f000a058c1b480210006036c00e833f04c603e409a819a803b004400e40218016017c00b8369000e0014008801f852600761cd8468802f005c006800b00be) (ReplayFast.packedGroup 0 0x58003000a001c00081630486)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32030 : (runProg 6 (evenMask 217) (s32030,get4 s32030 0) p32030).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H3_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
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
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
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
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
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
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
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
  have Z1360 := (m.sepC 26 (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2227 := (m.upC 42 1 [43, 46] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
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
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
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
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4609 := (m.poolC true [35, 59] [16] 0 0 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4611 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6033 := (m.poolC false [5, 9] [40] 0 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6669 := (m.poolC false [39, 63] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 27, 57] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [15, 54, 57] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h87 h88 h90 h91 h93 h94 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s32030 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3496,Z7744,(R u1 Z3 1)⟩,⟨Z761,(R Z4939 u90 90),Z761,Z761⟩,⟨Z1849,Z5761,Z1849,Z1849⟩,⟨(R u113 Z2513 113),(R (R Z6991 u64 64) u128 128),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z175,Z3765,Z175,Z175⟩,⟨Z1001,(R (R Z5143 u78 78) u93 93),Z1001,Z1001⟩,⟨Z2017,Z5859,Z2017,Z2017⟩,⟨(R u113 Z2718 113),Z7242,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u87 Z332 87),(R (R (R Z4544 u60 60) u93 93) u124 124),(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1214,Z5293,Z1214,Z1214⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6412,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2847,(R Z7395 u16 16),Z2847,Z2847⟩⟩,⟨⟨(R u43 Z516 43),(R Z4786 u90 90),(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u94 (R (R Z1571 u78 78) u90 90) 94),Z5498,(R u94 (R (R Z1571 u78 78) u90 90) 94),(R u94 (R (R Z1571 u78 78) u90 90) 94)⟩,⟨(R u45 Z2311 45),(R Z6794 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u94 Z3193 94),Z7578,(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R (R Z7826 u64 64) u128 128),(R u65 Z32 65)⟩,⟨(R Z824 u78 78),(R Z5002 u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1882,Z5784,Z1882,Z1882⟩,⟨(R u49 Z2530 49),(R Z7055 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3826,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1030,(R Z5167 u78 78),Z1030,Z1030⟩,⟨Z2050,(R (R Z6028 u64 64) u128 128),Z2050,Z2050⟩,⟨Z2757,(R (R Z7289 u64 64) u128 128),Z2757,Z2757⟩⟩,⟨⟨Z360,(R (R Z4681 u60 60) u124 124),Z360,Z360⟩,⟨(R (R Z1305 u90 90) u93 93),(R Z5345 u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨Z2204,Z6526,Z2204,Z2204⟩,⟨(R (R Z2892 u88 88) u128 128),(R Z7424 u88 88),(R (R Z2892 u88 88) u128 128),(R (R Z2892 u88 88) u128 128)⟩⟩,⟨⟨(R Z587 u16 16),(R Z4857 u93 93),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u87 Z1618 87),(R (R (R Z5629 u60 60) u90 90) u124 124),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2330 45),(R (R Z6873 u64 64) u128 128),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R Z3261 u128 128),(R (R Z7626 u64 64) u128 128),(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3635,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z895,Z5053,Z895,Z895⟩,⟨Z1939,(R (R Z5811 u60 60) u124 124),Z1939,Z1939⟩,⟨(R u113 Z2602 113),(R Z7175 u16 16),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z262,Z3879,Z262,Z262⟩,⟨Z1101,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1101,Z1101⟩,⟨Z2066,(R (R Z6100 u64 64) u128 128),Z2066,Z2066⟩,⟨Z2783,(R Z7322 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z392,(R (R Z4728 u60 60) u124 124),Z392,Z392⟩,⟨(R u91 Z1392 91),Z5389,(R u91 Z1392 91),(R u91 Z1392 91)⟩,⟨(R u107 Z2227 107),(R (R Z6706 u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R Z2972 u60 60),Z7448,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨Z611,Z4879,Z611,Z611⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R (R Z5651 u60 60) u90 90) u124 124),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6917 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3373,(R Z7660 u88 88),Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z141,Z3708,Z141,Z141⟩,⟨(R u87 Z968 87),(R Z5083 u78 78),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1979,Z5839,Z1979,Z1979⟩,⟨Z2661,(R (R Z7214 u64 64) u128 128),Z2661,Z2661⟩⟩,⟨⟨Z292,(R (R (R Z4178 u60 60) u78 78) u124 124),Z292,Z292⟩,⟨(R Z1144 u88 88),(R Z5245 u90 90),(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2088,(R (R (R Z6292 u16 16) u64 64) u128 128),Z2088,Z2088⟩,⟨Z2821,(R (R (R Z7352 u16 16) u64 64) u128 128),Z2821,Z2821⟩⟩,⟨⟨Z459,(R Z4761 u78 78),Z459,Z459⟩,⟨(R u91 Z1444 91),(R Z5438 u90 90),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨(R u43 Z2246 43),Z6753,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3105,(R Z7502 u88 88),Z3105,Z3105⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4905 u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1779,(R (R (R Z5735 u60 60) u93 93) u124 124),Z1779,Z1779⟩,⟨Z2483,(R Z6959 u88 88),Z2483,Z2483⟩,⟨Z3452,(R (R (R Z7686 u64 64) u88 88) u128 128),Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3505,Z7757,(R u65 Z19 65)⟩,⟨Z775,(R (R Z4949 u60 60) u124 124),Z775,Z775⟩,⟨Z1859,Z5766,Z1859,Z1859⟩,⟨(R u113 Z2517 113),(R (R Z7000 u64 64) u128 128),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z182,Z3793,Z182,Z182⟩,⟨Z1005,(R Z5149 u78 78),Z1005,Z1005⟩,⟨Z2022,(R (R Z5863 u60 60) u124 124),Z2022,Z2022⟩,⟨(R u113 Z2726 113),Z7251,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z336 87),(R (R Z4578 u60 60) u124 124),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,(R (R Z5300 u60 60) u124 124),Z1218,Z1218⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z6448 u64 64) u128 128),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2856,Z7401,Z2856,Z2856⟩⟩,⟨⟨(R u107 Z545 107),(R Z4802 u93 93),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1582,(R (R Z5503 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u109 Z2316 109),Z6807,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3205 u128 128),Z7584,(R Z3205 u128 128),(R Z3205 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3595,(R (R Z7839 u64 64) u128 128),(R u1 Z37 1)⟩,⟨Z828,Z5020,Z828,Z828⟩,⟨Z1886,Z5791,Z1886,Z1886⟩,⟨(R u113 Z2551 113),(R (R Z7081 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3843,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R Z1037 u88 88),(R Z5174 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z2054,Z6042,Z2054,Z2054⟩,⟨Z2762,(R (R Z7295 u16 16) u88 88),Z2762,Z2762⟩⟩,⟨⟨Z372,Z4689,Z372,Z372⟩,⟨Z1315,(R (R (R Z5349 u60 60) u90 90) u124 124),Z1315,Z1315⟩,⟨(R u43 Z2211 43),Z6562,(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u113 Z2924 113),(R Z7429 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z592,Z4863,Z592,Z592⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z5635 u60 60) u90 90) u124 124),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2334 45),(R (R Z6900 u64 64) u128 128),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3318,(R Z7633 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z921,(R Z5058 u78 78),Z921,Z921⟩,⟨Z1950,Z5819,Z1950,Z1950⟩,⟨(R u113 Z2613 113),(R Z7186 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z268,Z3884,Z268,Z268⟩,⟨Z1108,Z5198,Z1108,Z1108⟩,⟨Z2076,(R (R Z6232 u64 64) u128 128),Z2076,Z2076⟩,⟨Z2787,(R Z7330 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z402 u88 88),(R Z4738 u90 90),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨(R u91 Z1407 91),Z5403,(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨(R u107 Z2233 107),(R Z6715 u16 16),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R Z2995 u90 90) u124 124),(R (R Z7452 u64 64) u128 128),(R (R Z2995 u90 90) u124 124),(R (R Z2995 u90 90) u124 124)⟩⟩,⟨⟨Z615,Z4885,Z615,Z615⟩,⟨Z1754,(R Z5710 u93 93),Z1754,Z1754⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6930 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3388,(R (R (R Z7672 u64 64) u88 88) u128 128),Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z158,Z3733,Z158,Z158⟩,⟨(R u91 (R u87 Z980 87) 91),(R (R Z5089 u78 78) u90 90),(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1984,(R (R Z5844 u60 60) u124 124),Z1984,Z1984⟩,⟨Z2673,Z7219,Z2673,Z2673⟩⟩,⟨⟨(R Z298 u78 78),(R (R Z4244 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1188 87),(R Z5267 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2092,Z6306,Z2092,Z2092⟩,⟨(R u87 Z2828 87),(R Z7380 u16 16),(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z472,(R Z4766 u78 78),Z472,Z472⟩,⟨(R (R Z1465 u90 90) u124 124),(R Z5455 u93 93),(R (R Z1465 u90 90) u124 124),(R (R Z1465 u90 90) u124 124)⟩,⟨(R u107 Z2269 107),(R (R Z6763 u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u45 Z3121 45),Z7526,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R Z4915 u78 78),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨Z1784,(R (R (R Z5740 u60 60) u93 93) u124 124),Z1784,Z1784⟩,⟨(R u49 Z2490 49),Z6967,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3458,Z7693,Z3458,Z3458⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3521,(R (R Z7765 u64 64) u128 128),(R u65 Z23 65)⟩,⟨Z810,(R (R Z4963 u60 60) u124 124),Z810,Z810⟩,⟨Z1867,Z5770,Z1867,Z1867⟩,⟨Z2522,(R (R Z7021 u64 64) u128 128),Z2522,Z2522⟩⟩,⟨⟨Z187,Z3800,Z187,Z187⟩,⟨Z1009,(R Z5153 u78 78),Z1009,Z1009⟩,⟨Z2038,(R (R Z5869 u60 60) u124 124),Z2038,Z2038⟩,⟨Z2742,Z7268,Z2742,Z2742⟩⟩,⟨⟨(R u87 Z345 87),(R (R Z4609 u60 60) u124 124),(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R Z1222 u23 23),(R (R Z5307 u60 60) u124 124),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2177,(R Z6464 u88 88),Z2177,Z2177⟩,⟨(R Z2865 u64 64),(R Z7411 u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),(R Z4830 u90 90),(R u107 (R u91 Z554 91) 107),(R u107 (R u91 Z554 91) 107)⟩,⟨(R u91 Z1604 91),(R (R (R (R Z5605 u60 60) u90 90) u93 93) u124 124),(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u109 Z2322 109),(R Z6822 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3234 u64 64),Z7593,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3615,(R (R Z7847 u64 64) u128 128),(R u1 Z41 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z5039 u60 60) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1890,Z5798,Z1890,Z1890⟩,⟨(R u113 Z2555 113),(R (R Z7127 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3866,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1042,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1042,Z1042⟩,⟨Z2058,Z6070,Z2058,Z2058⟩,⟨Z2772,(R Z7303 u16 16),Z2772,Z2772⟩⟩,⟨⟨(R Z379 u16 16),(R (R Z4699 u60 60) u124 124),(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1322,(R Z5371 u93 93),Z1322,Z1322⟩,⟨(R u43 Z2216 43),(R (R Z6625 u64 64) u128 128),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2942,Z7434,Z2942,Z2942⟩⟩,⟨⟨Z603,Z4868,Z603,Z603⟩,⟨(R u94 Z1652 94),(R (R (R Z5640 u60 60) u90 90) u124 124),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 Z2338 45),(R Z6905 u88 88),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3326,(R (R (R Z7642 u64 64) u88 88) u128 128),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3675,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,(R Z5068 u78 78),Z932,Z932⟩,⟨Z1959,Z5826,Z1959,Z1959⟩,⟨Z2626,Z7191,Z2626,Z2626⟩⟩,⟨⟨Z272,(R (R Z4038 u60 60) u124 124),Z272,Z272⟩,⟨Z1128,(R Z5209 u90 90),Z1128,Z1128⟩,⟨Z2080,(R (R Z6248 u16 16) u88 88),Z2080,Z2080⟩,⟨Z2801,(R (R Z7335 u16 16) u88 88),Z2801,Z2801⟩⟩,⟨⟨Z406,Z4750,Z406,Z406⟩,⟨(R u91 Z1411 91),(R (R Z5409 u60 60) u124 124),(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨(R u107 Z2237 107),Z6723,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2999,(R (R Z7467 u64 64) u128 128),Z2999,Z2999⟩⟩,⟨⟨(R u45 Z622 45),(R (R Z4891 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1769,(R Z5715 u93 93),Z1769,Z1769⟩,⟨Z2435,Z6935,Z2435,Z2435⟩,⟨Z3399,(R Z7676 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z163,Z3756,Z163,Z163⟩,⟨Z992,(R Z5101 u78 78),Z992,Z992⟩,⟨Z1990,(R (R Z5850 u60 60) u124 124),Z1990,Z1990⟩,⟨(R Z2679 u124 124),(R Z7227 u88 88),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨Z309,(R Z4448 u90 90),Z309,Z309⟩,⟨(R u87 Z1194 87),Z5280,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2096,Z6320,Z2096,Z2096⟩,⟨(R u87 Z2832 87),(R Z7385 u16 16),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z489,Z4774,Z489,Z489⟩,⟨(R Z1489 u30 30),(R (R (R Z5461 u60 60) u93 93) u124 124),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u107 Z2275 107),(R Z6776 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u109 Z3143 109),(R (R Z7560 u64 64) u128 128),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z746 u16 16),Z4921,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1815 107),(R Z5746 u93 93),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2505 49),(R Z6972 u88 88),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3464,Z7710,Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3546,(R (R Z7814 u64 64) u128 128),(R u65 Z28 65)⟩,⟨Z820,(R Z4986 u90 90),Z820,Z820⟩,⟨Z1875,(R (R Z5776 u60 60) u124 124),Z1875,Z1875⟩,⟨(R u49 Z2526 49),(R (R Z7033 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z191,Z3816,Z191,Z191⟩,⟨Z1023,(R Z5160 u78 78),Z1023,Z1023⟩,⟨Z2046,Z5972,Z2046,Z2046⟩,⟨Z2750,Z7281,Z2750,Z2750⟩⟩,⟨⟨Z354,(R (R Z4640 u60 60) u124 124),Z354,Z354⟩,⟨Z1227,Z5312,Z1227,Z1227⟩,⟨Z2198,(R (R (R Z6490 u64 64) u88 88) u128 128),Z2198,Z2198⟩,⟨(R (R Z2888 u88 88) u128 128),Z7419,(R (R Z2888 u88 88) u128 128),(R (R Z2888 u88 88) u128 128)⟩⟩,⟨⟨Z565,(R Z4837 u90 90),Z565,Z565⟩,⟨Z1608,(R (R (R Z5622 u60 60) u90 90) u124 124),Z1608,Z1608⟩,⟨(R u109 Z2326 109),(R (R Z6838 u64 64) u128 128),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3248,Z7610,Z3248,Z3248⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3619,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5045,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u109 Z1918 109),(R (R Z5804 u60 60) u124 124),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2575,(R (R Z7166 u64 64) u128 128),Z2575,Z2575⟩⟩,⟨⟨Z247,Z3875,Z247,Z247⟩,⟨Z1095,(R Z5186 u78 78),Z1095,Z1095⟩,⟨Z2062,Z6085,Z2062,Z2062⟩,⟨Z2777,(R (R Z7308 u16 16) u88 88),Z2777,Z2777⟩⟩,⟨⟨Z384,(R (R Z4722 u60 60) u124 124),Z384,Z384⟩,⟨(R u91 Z1388 91),Z5378,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨(R u43 Z2222 43),Z6657,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2965,Z7442,Z2965,Z2965⟩⟩,⟨⟨Z607,(R (R Z4873 u60 60) u124 124),Z607,Z607⟩,⟨Z1678,(R Z5646 u90 90),Z1678,Z1678⟩,⟨(R u109 Z2358 109),Z6910,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3351,(R Z7647 u88 88),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3683,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R Z958 u23 23) u27 27),(R (R Z5075 u78 78) u90 90),(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨Z1967,(R (R Z5832 u60 60) u124 124),Z1967,Z1967⟩,⟨Z2651,Z7198,Z2651,Z2651⟩⟩,⟨⟨Z283,Z4098,Z283,Z283⟩,⟨(R u94 Z1138 94),Z5221,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2084,(R Z6280 u16 16),Z2084,Z2084⟩,⟨Z2816,(R (R Z7339 u16 16) u88 88),Z2816,Z2816⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4757 u78 78) u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1425,(R (R Z5415 u60 60) u124 124),Z1425,Z1425⟩,⟨(R u107 Z2241 107),(R (R Z6747 u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u107 (R u91 Z3041 91) 107),Z7484,(R u107 (R u91 Z3041 91) 107),(R u107 (R u91 Z3041 91) 107)⟩⟩,⟨⟨(R u45 Z633 45),Z4899,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1774,(R (R (R Z5722 u60 60) u93 93) u124 124),Z1774,Z1774⟩,⟨(R (R Z2459 u16 16) u64 64),Z6944,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3433,(R (R (R Z7681 u64 64) u88 88) u128 128),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z167,Z3761,Z167,Z167⟩,⟨Z996,(R (R (R (R Z5124 u60 60) u78 78) u90 90) u124 124),Z996,Z996⟩,⟨Z1994,Z5855,Z1994,Z1994⟩,⟨(R u49 Z2688 49),(R Z7236 u88 88),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z328,(R Z4536 u93 93),Z328,Z328⟩,⟨(R (R u87 Z1198 87) u88 88),Z5287,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨Z2100,(R (R Z6346 u64 64) u128 128),Z2100,Z2100⟩,⟨Z2841,(R (R (R Z7391 u16 16) u64 64) u128 128),Z2841,Z2841⟩⟩,⟨⟨(R (R Z508 u78 78) u90 90),Z4779,(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R (R Z5485 u60 60) u124 124),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1566 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2300 45),Z6785,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R (R Z3181 u30 30) u64 64),(R Z7570 u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨Z750,Z4931,Z750,Z750⟩,⟨(R u107 Z1828 107),(R (R (R Z5751 u60 60) u93 93) u124 124),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2509 113),(R (R (R Z6981 u64 64) u88 88) u128 128),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3489,Z7728,Z3489,Z3489⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3498,Z7746,(R u1 Z4 1)⟩,⟨Z772,(R Z4941 u93 93),Z772,Z772⟩,⟨Z1850,Z5763,Z1850,Z1850⟩,⟨(R u113 Z2514 113),Z6993,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z176,Z3767,Z176,Z176⟩,⟨Z1002,(R (R Z5144 u78 78) u93 93),Z1002,Z1002⟩,⟨Z2018,(R (R Z5860 u60 60) u124 124),Z2018,Z2018⟩,⟨(R u113 Z2719 113),Z7244,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z333,Z4566,Z333,Z333⟩,⟨Z1215,(R (R Z5295 u60 60) u124 124),Z1215,Z1215⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6420,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2850,(R (R (R Z7396 u16 16) u64 64) u128 128),Z2850,Z2850⟩⟩,⟨⟨(R u43 Z519 43),Z4795,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1572,Z5499,Z1572,Z1572⟩,⟨(R u45 Z2312 45),Z6801,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u94 Z3202 94),Z7580,(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3581,(R (R Z7829 u64 64) u128 128),(R u65 Z34 65)⟩,⟨(R Z825 u78 78),(R Z5007 u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1883,(R (R Z5786 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u49 Z2532 49),(R (R Z7056 u16 16) u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3827,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1031,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1031,Z1031⟩,⟨Z2051,Z6033,Z2051,Z2051⟩,⟨Z2758,(R (R Z7291 u64 64) u128 128),Z2758,Z2758⟩⟩,⟨⟨Z365,(R (R Z4682 u60 60) u124 124),Z365,Z365⟩,⟨Z1309,(R Z5346 u90 90),Z1309,Z1309⟩,⟨Z2205,(R (R Z6530 u64 64) u128 128),Z2205,Z2205⟩,⟨(R u49 Z2902 49),(R Z7426 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z588 u16 16),Z4859,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1625,(R Z5630 u90 90),Z1625,Z1625⟩,⟨(R u45 Z2331 45),(R (R Z6880 u64 64) u128 128),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R Z3262 u128 128),Z7628,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3637,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z904,(R (R Z5054 u60 60) u124 124),Z904,Z904⟩,⟨Z1943,Z5812,Z1943,Z1943⟩,⟨(R u113 Z2603 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1102,(R Z5192 u78 78),Z1102,Z1102⟩,⟨Z2067,Z6174,Z2067,Z2067⟩,⟨Z2784,(R Z7325 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z394,Z4732,Z394,Z394⟩,⟨(R u91 Z1395 91),(R (R Z5394 u60 60) u124 124),(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨(R u107 Z2228 107),(R (R Z6708 u64 64) u128 128),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2978,Z7449,Z2978,Z2978⟩⟩,⟨⟨Z612,(R (R Z4880 u60 60) u124 124),Z612,Z612⟩,⟨Z1731,(R Z5652 u90 90),Z1731,Z1731⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6919 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3375,(R Z7663 u88 88),Z3375,Z3375⟩⟩⟩,⟨⟨⟨Z146,Z3710,Z146,Z146⟩,⟨(R u91 Z970 91),(R Z5084 u78 78),(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1980,(R (R Z5840 u60 60) u124 124),Z1980,Z1980⟩,⟨Z2664,(R Z7215 u88 88),Z2664,Z2664⟩⟩,⟨⟨(R Z294 u78 78),(R (R (R Z4179 u60 60) u78 78) u124 124),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1185 87),(R Z5262 u93 93),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2089,Z6300,Z2089,Z2089⟩,⟨(R u87 Z2822 87),(R Z7357 u16 16),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z460,(R Z4763 u78 78),Z460,Z460⟩,⟨(R u91 Z1445 91),(R (R (R Z5440 u60 60) u90 90) u124 124),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨(R u43 Z2247 43),Z6756,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u45 Z3108 45),(R Z7507 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z4908 u78 78) u90 90),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨Z1780,(R Z5736 u93 93),Z1780,Z1780⟩,⟨(R Z2484 u128 128),Z6960,(R Z2484 u128 128),(R Z2484 u128 128)⟩,⟨Z3454,(R (R (R Z7687 u64 64) u88 88) u128 128),Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3506,(R (R Z7758 u64 64) u128 128),(R u65 Z20 65)⟩,⟨Z776,Z4951,Z776,Z776⟩,⟨Z1861,Z5767,Z1861,Z1861⟩,⟨(R u113 Z2518 113),Z7012,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z184,Z3794,Z184,Z184⟩,⟨Z1006,(R Z5150 u78 78),Z1006,Z1006⟩,⟨Z2028,Z5864,Z2028,Z2028⟩,⟨Z2731,Z7253,Z2731,Z2731⟩⟩,⟨⟨(R u87 Z340 87),(R (R Z4579 u60 60) u124 124),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1219,Z5301,Z1219,Z1219⟩,⟨Z2155,(R Z6452 u88 88),Z2155,Z2155⟩,⟨Z2859,Z7403,Z2859,Z2859⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4810 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1588,(R (R Z5506 u60 60) u124 124),Z1588,Z1588⟩,⟨(R u109 Z2317 109),Z6808,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3211,Z7586,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3608,(R (R Z7841 u64 64) u128 128),(R u1 Z38 1)⟩,⟨(R Z829 u78 78),Z5024,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1887,Z5792,Z1887,Z1887⟩,⟨(R u113 Z2552 113),(R (R Z7094 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3847,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1038 u88 88),(R (R (R Z5175 u60 60) u78 78) u124 124),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z2055,Z6044,Z2055,Z2055⟩,⟨Z2768,(R Z7297 u16 16),Z2768,Z2768⟩⟩,⟨⟨(R Z375 u16 16),Z4691,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1316,(R Z5363 u93 93),Z1316,Z1316⟩,⟨(R u43 Z2212 43),(R (R Z6566 u64 64) u128 128),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u113 Z2928 113),(R Z7430 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z597,Z4864,Z597,Z597⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5636 u90 90),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2335 45),(R Z6901 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3321,(R Z7635 u88 88),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z922,(R (R Z5060 u78 78) u90 90),Z922,Z922⟩,⟨Z1953,(R (R Z5820 u60 60) u124 124),Z1953,Z1953⟩,⟨(R u113 Z2614 113),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z269,Z3885,Z269,Z269⟩,⟨Z1111,Z5203,Z1111,Z1111⟩,⟨Z2077,(R Z6234 u16 16),Z2077,Z2077⟩,⟨Z2790,(R (R (R Z7331 u16 16) u64 64) u128 128),Z2790,Z2790⟩⟩,⟨⟨(R Z403 u88 88),(R Z4740 u93 93),(R Z403 u88 88),(R Z403 u88 88)⟩,⟨(R u91 Z1408 91),(R (R Z5405 u60 60) u124 124),(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨(R u107 Z2234 107),Z6716,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z2996 u90 90) u124 124),Z7463,(R (R Z2996 u90 90) u124 124),(R (R Z2996 u90 90) u124 124)⟩⟩,⟨⟨Z616,(R (R Z4886 u60 60) u124 124),Z616,Z616⟩,⟨Z1755,(R Z5711 u93 93),Z1755,Z1755⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3392,(R Z7673 u88 88),Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z159,Z3735,Z159,Z159⟩,⟨Z989,(R (R Z5091 u78 78) u93 93),Z989,Z989⟩,⟨Z1987,Z5845,Z1987,Z1987⟩,⟨(R Z2675 u124 124),Z7223,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨(R Z299 u78 78),(R (R Z4304 u60 60) u124 124),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1189 87),Z5269,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2093,Z6310,Z2093,Z2093⟩,⟨(R u87 Z2829 87),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z475,(R Z4767 u78 78),Z475,Z475⟩,⟨Z1477,(R Z5456 u93 93),Z1477,Z1477⟩,⟨(R u107 Z2270 107),(R Z6766 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u109 Z3134 109),(R (R Z7530 u64 64) u128 128),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z696 u30 30),(R Z4916 u78 78),(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u43 Z1789 43),(R Z5741 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2491 49),Z6969,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3460,Z7695,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3524,(R (R Z7767 u64 64) u128 128),(R u65 Z24 65)⟩,⟨Z811,Z4965,Z811,Z811⟩,⟨Z1869,(R (R Z5771 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2523 49),(R (R Z7026 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z188,Z3810,Z188,Z188⟩,⟨Z1017,(R (R (R Z5154 u60 60) u78 78) u124 124),Z1017,Z1017⟩,⟨Z2041,(R (R Z5870 u60 60) u124 124),Z2041,Z2041⟩,⟨Z2746,Z7270,Z2746,Z2746⟩⟩,⟨⟨(R u87 Z346 87),(R (R Z4610 u60 60) u124 124),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R Z1223 u23 23),Z5308,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2178,(R Z6469 u88 88),Z2178,Z2178⟩,⟨Z2867,Z7412,Z2867,Z2867⟩⟩,⟨⟨(R u107 Z556 107),(R Z4831 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u91 Z1605 91),(R (R Z5606 u90 90) u93 93),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨(R u109 Z2323 109),(R Z6824 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3235 u64 64),Z7595,(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3616,(R (R Z7848 u64 64) u128 128),(R u1 Z42 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z5040,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u45 Z1892 45),(R (R Z5799 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2556 113),Z7135,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3868,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1065 u23 23),(R Z5183 u78 78),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z2059,Z6072,Z2059,Z2059⟩,⟨Z2774,(R Z7305 u16 16),Z2774,Z2774⟩⟩,⟨⟨Z380,(R (R Z4700 u60 60) u124 124),Z380,Z380⟩,⟨Z1323,(R Z5372 u93 93),Z1323,Z1323⟩,⟨(R u43 Z2217 43),(R (R Z6626 u64 64) u128 128),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z2946,Z7436,Z2946,Z2946⟩⟩,⟨⟨Z604,Z4869,Z604,Z604⟩,⟨(R u94 Z1654 94),(R Z5641 u90 90),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u45 Z2339 45),Z6906,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3327,(R Z7644 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3677,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z933 u90 90),(R Z5069 u78 78),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨Z1962,Z5828,Z1962,Z1962⟩,⟨Z2628,Z7192,Z2628,Z2628⟩⟩,⟨⟨Z273,(R (R Z4040 u60 60) u124 124),Z273,Z273⟩,⟨(R u94 Z1129 94),(R Z5211 u93 93),(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2081,(R Z6253 u16 16),Z2081,Z2081⟩,⟨Z2804,(R (R Z7336 u16 16) u88 88),Z2804,Z2804⟩⟩,⟨⟨(R u1 Z414 1),(R Z4751 u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u91 Z1412 91),Z5411,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨(R u107 Z2238 107),Z6727,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u43 Z3011 43),(R (R Z7473 u64 64) u128 128),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u45 Z625 45),Z4894,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1770,(R Z5716 u93 93),Z1770,Z1770⟩,⟨(R Z2456 u64 64),Z6936,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3417,(R (R (R Z7677 u64 64) u88 88) u128 128),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z164,Z3758,Z164,Z164⟩,⟨Z993,(R (R (R Z5116 u78 78) u90 90) u93 93),Z993,Z993⟩,⟨Z1991,(R (R Z5851 u60 60) u124 124),Z1991,Z1991⟩,⟨(R Z2680 u124 124),(R Z7228 u88 88),(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨Z315,(R (R (R Z4458 u60 60) u90 90) u124 124),Z315,Z315⟩,⟨(R (R u87 Z1195 87) u88 88),Z5281,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2097,Z6334,Z2097,Z2097⟩,⟨(R u87 Z2833 87),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z500,Z4775,Z500,Z500⟩,⟨(R Z1490 u30 30),(R (R Z5470 u60 60) u124 124),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u107 Z2277 107),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3145 109),(R (R Z7563 u64 64) u128 128),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z747 u16 16),Z4922,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u107 Z1818 107),(R (R (R Z5747 u60 60) u93 93) u124 124),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2506 113),(R Z6974 u88 88),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3465,(R (R Z7711 u64 64) u128 128),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3547,(R (R Z7816 u64 64) u128 128),(R u65 Z29 65)⟩,⟨Z821,(R Z4987 u90 90),Z821,Z821⟩,⟨Z1876,Z5779,Z1876,Z1876⟩,⟨(R u49 Z2527 49),(R (R Z7035 u64 64) u128 128),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z192,Z3817,Z192,Z192⟩,⟨Z1024,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1024,Z1024⟩,⟨Z2047,(R Z5984 u88 88),Z2047,Z2047⟩,⟨Z2751,(R (R Z7282 u64 64) u128 128),Z2751,Z2751⟩⟩,⟨⟨Z356,(R (R Z4662 u60 60) u124 124),Z356,Z356⟩,⟨Z1254,(R (R Z5324 u60 60) u124 124),Z1254,Z1254⟩,⟨Z2201,(R (R (R Z6492 u64 64) u88 88) u128 128),Z2201,Z2201⟩,⟨(R Z2889 u88 88),Z7421,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨Z573,(R Z4849 u93 93),Z573,Z573⟩,⟨(R u91 (R u87 Z1615 87) 91),(R Z5624 u90 90),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u109 Z2327 109),(R (R Z6847 u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3252,(R (R Z7611 u64 64) u128 128),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3620,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5046,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u109 Z1924 109),Z5806,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2576 49),(R (R Z7169 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z249,Z3876,Z249,Z249⟩,⟨Z1096,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1096,Z1096⟩,⟨Z2063,Z6094,Z2063,Z2063⟩,⟨Z2778,(R (R (R Z7319 u16 16) u64 64) u128 128),Z2778,Z2778⟩⟩,⟨⟨Z386,(R (R Z4724 u60 60) u124 124),Z386,Z386⟩,⟨(R u91 Z1389 91),(R (R Z5379 u60 60) u124 124),(R u91 Z1389 91),(R u91 Z1389 91)⟩,⟨(R u43 Z2223 43),(R (R Z6669 u64 64) u128 128),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2966,(R (R Z7443 u64 64) u128 128),Z2966,Z2966⟩⟩,⟨⟨Z608,Z4874,Z608,Z608⟩,⟨(R u49 (R u1 Z1688 1) 49),(R (R (R Z5647 u60 60) u90 90) u124 124),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 Z2360 109),Z6913,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3357,(R Z7648 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3684,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z959 u23 23),(R (R Z5077 u78 78) u93 93),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1970,(R (R Z5835 u60 60) u124 124),Z1970,Z1970⟩,⟨(R Z2652 u60 60),Z7200,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z285,(R (R Z4110 u60 60) u124 124),Z285,Z285⟩,⟨(R u94 Z1139 94),(R (R Z5236 u90 90) u93 93),(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2085,(R Z6288 u16 16),Z2085,Z2085⟩,⟨(R u87 Z2817 87),(R (R Z7340 u16 16) u88 88),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R u65 Z446 65),(R Z4758 u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1427,(R (R Z5416 u60 60) u124 124),Z1427,Z1427⟩,⟨Z2242,(R Z6748 u16 16),Z2242,Z2242⟩,⟨(R u107 Z3042 107),(R (R Z7485 u64 64) u128 128),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u45 Z634 45),Z4900,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1775,(R (R (R Z5729 u60 60) u93 93) u124 124),Z1775,Z1775⟩,⟨(R (R Z2460 u16 16) u64 64),(R (R Z6945 u64 64) u128 128),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3434,(R Z7682 u88 88),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z172,Z3762,Z172,Z172⟩,⟨Z998,(R (R Z5126 u78 78) u90 90),Z998,Z998⟩,⟨Z1995,Z5856,Z1995,Z1995⟩,⟨(R u49 Z2694 49),(R (R (R Z7237 u64 64) u88 88) u128 128),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z329 87),(R (R (R Z4541 u60 60) u93 93) u124 124),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z5288,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2101,(R (R Z6348 u64 64) u128 128),Z2101,Z2101⟩,⟨Z2843,(R Z7392 u16 16),Z2843,Z2843⟩⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4780,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),Z5487,(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1568 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2301 45),Z6788,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7574 u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨Z752,Z4933,Z752,Z752⟩,⟨(R u107 Z1830 107),Z5756,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2510 113),Z6982,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3491,(R (R Z7729 u64 64) u128 128),Z3491,Z3491⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3500,(R (R Z7747 u64 64) u128 128),(R u1 Z8 1)⟩,⟨Z773,Z4947,Z773,Z773⟩,⟨Z1853,Z5764,Z1853,Z1853⟩,⟨(R u113 Z2515 113),Z6997,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z178,Z3773,Z178,Z178⟩,⟨Z1003,(R (R (R (R Z5145 u60 60) u78 78) u93 93) u124 124),Z1003,Z1003⟩,⟨Z2020,(R (R Z5861 u60 60) u124 124),Z2020,Z2020⟩,⟨(R u113 Z2720 113),Z7246,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z334 87),Z4568,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1216,Z5298,Z1216,Z1216⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6444,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2852,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2852,Z2852⟩⟩,⟨⟨(R u43 Z525 43),(R (R Z4796 u60 60) u124 124),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨Z1575,(R (R Z5500 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u109 Z2313 109),(R (R Z6805 u64 64) u128 128),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u94 Z3203 94),Z7581,(R u94 Z3203 94),(R u94 Z3203 94)⟩⟩⟩,⟨⟨⟨Z35,Z3589,(R (R Z7832 u64 64) u128 128),Z35⟩,⟨(R Z826 u78 78),(R (R (R Z5009 u60 60) u93 93) u124 124),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1884,(R (R Z5787 u60 60) u124 124),Z1884,Z1884⟩,⟨(R u113 Z2549 113),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3829,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1035,(R Z5171 u78 78),Z1035,Z1035⟩,⟨Z2052,Z6036,Z2052,Z2052⟩,⟨Z2759,(R (R Z7292 u64 64) u128 128),Z2759,Z2759⟩⟩,⟨⟨Z366,(R (R Z4683 u60 60) u124 124),Z366,Z366⟩,⟨Z1310,(R Z5347 u90 90),Z1310,Z1310⟩,⟨Z2206,(R (R Z6532 u64 64) u128 128),Z2206,Z2206⟩,⟨(R u49 Z2908 49),(R Z7427 u88 88),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩,⟨⟨(R Z590 u16 16),Z4860,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1630,(R Z5631 u90 90),Z1630,Z1630⟩,⟨(R u45 Z2332 45),(R (R Z6882 u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3263,(R (R Z7629 u64 64) u128 128),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3639,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z906,(R (R Z5055 u60 60) u124 124),Z906,Z906⟩,⟨Z1944,(R (R Z5814 u60 60) u124 124),Z1944,Z1944⟩,⟨(R u113 Z2604 113),(R Z7184 u16 16),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z265,Z3881,Z265,Z265⟩,⟨Z1105,(R Z5195 u90 90),Z1105,Z1105⟩,⟨Z2068,Z6176,Z2068,Z2068⟩,⟨Z2785,(R Z7327 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z397,(R Z4733 u78 78),Z397,Z397⟩,⟨(R u91 Z1397 91),Z5397,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨(R u107 Z2229 107),(R (R Z6712 u64 64) u128 128),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2989,Z7450,Z2989,Z2989⟩⟩,⟨⟨Z613,Z4881,Z613,Z613⟩,⟨Z1742,(R Z5708 u93 93),Z1742,Z1742⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R Z6920 u16 16) u88 88),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3378,(R Z7665 u88 88),Z3378,Z3378⟩⟩⟩,⟨⟨⟨Z148,Z3713,Z148,Z148⟩,⟨(R u91 Z971 91),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1981,Z5841,Z1981,Z1981⟩,⟨Z2667,Z7216,Z2667,Z2667⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1186 87),(R (R (R Z5265 u60 60) u93 93) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2090,(R Z6302 u88 88),Z2090,Z2090⟩,⟨(R u87 Z2823 87),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z466,(R Z4764 u78 78),Z466,Z466⟩,⟨(R u91 Z1447 91),(R Z5441 u90 90),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨(R u43 Z2249 43),Z6758,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u45 Z3115 45),(R (R (R Z7511 u64 64) u88 88) u128 128),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z693 u16 16),(R (R Z4910 u78 78) u93 93),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1781,(R Z5738 u93 93),Z1781,Z1781⟩,⟨(R Z2485 u128 128),Z6961,(R Z2485 u128 128),(R Z2485 u128 128)⟩,⟨Z3455,Z7689,Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3517,(R (R Z7762 u64 64) u128 128),(R u65 Z21 65)⟩,⟨Z808,(R Z4953 u90 90),Z808,Z808⟩,⟨Z1862,Z5768,Z1862,Z1862⟩,⟨(R u113 Z2519 113),Z7014,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z185,Z3795,Z185,Z185⟩,⟨Z1007,(R Z5151 u78 78),Z1007,Z1007⟩,⟨Z2032,(R (R Z5866 u60 60) u124 124),Z2032,Z2032⟩,⟨Z2734,Z7255,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z342 87),(R (R Z4580 u60 60) u124 124),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨Z1220,Z5302,Z1220,Z1220⟩,⟨Z2175,(R Z6456 u88 88),Z2175,Z2175⟩,⟨(R Z2861 u64 64),Z7406,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z4812,(R u107 (R u91 Z548 91) 107),(R u107 (R u91 Z548 91) 107)⟩,⟨(R (R Z1593 u23 23) u27 27),(R (R Z5507 u60 60) u124 124),(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u109 Z2319 109),(R Z6818 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3226,(R (R Z7587 u64 64) u128 128),Z3226,Z3226⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3613,(R (R Z7842 u64 64) u128 128),(R u1 Z39 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z5026 u60 60) u124 124),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1888,(R (R Z5793 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2553 113),(R (R Z7106 u64 64) u128 128),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3854,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1040 u88 88),(R Z5176 u78 78),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z2056,Z6062,Z2056,Z2056⟩,⟨Z2769,(R Z7300 u16 16),Z2769,Z2769⟩⟩,⟨⟨(R Z377 u16 16),(R (R Z4697 u60 60) u124 124),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1317,(R Z5369 u93 93),Z1317,Z1317⟩,⟨(R u43 Z2213 43),(R (R Z6568 u64 64) u128 128),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u113 Z2934 113),(R Z7432 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z599,(R (R Z4865 u60 60) u124 124),Z599,Z599⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5637 u90 90),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 Z2336 45),Z6902,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3322,(R Z7639 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z930 u90 90),(R Z5064 u78 78),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1955,Z5821,Z1955,Z1955⟩,⟨(R u113 Z2616 113),Z7189,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z270,Z3886,Z270,Z270⟩,⟨Z1114,(R (R Z5205 u60 60) u124 124),Z1114,Z1114⟩,⟨Z2078,(R Z6236 u16 16),Z2078,Z2078⟩,⟨Z2793,(R (R Z7332 u16 16) u88 88),Z2793,Z2793⟩⟩,⟨⟨(R Z404 u88 88),Z4743,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R u91 Z1409 91),Z5406,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨(R u107 Z2235 107),(R Z6719 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z2997 u90 90),Z7464,(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z617,Z4887,Z617,Z617⟩,⟨Z1756,(R Z5713 u93 93),Z1756,Z1756⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6933,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3393,(R Z7674 u88 88),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z160,Z3739,Z160,Z160⟩,⟨Z990,(R Z5097 u78 78),Z990,Z990⟩,⟨Z1988,(R (R Z5847 u60 60) u124 124),Z1988,Z1988⟩,⟨(R Z2676 u124 124),Z7225,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z300,(R (R Z4360 u60 60) u124 124),Z300,Z300⟩,⟨(R u87 Z1190 87),Z5272,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2094,Z6312,Z2094,Z2094⟩,⟨Z2830,(R Z7383 u16 16),Z2830,Z2830⟩⟩,⟨⟨Z478,Z4768,Z478,Z478⟩,⟨Z1480,(R Z5458 u93 93),Z1480,Z1480⟩,⟨(R u107 Z2272 107),(R (R Z6767 u16 16) u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u109 Z3137 109),(R (R Z7551 u64 64) u128 128),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R Z4917 u78 78),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨(R u43 Z1801 43),(R Z5742 u93 93),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u49 Z2495 49),(R (R Z6970 u64 64) u128 128),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3462,(R (R Z7696 u64 64) u128 128),Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3525,(R (R Z7768 u64 64) u128 128),(R u65 Z25 65)⟩,⟨Z812,(R Z4983 u90 90),Z812,Z812⟩,⟨Z1870,Z5772,Z1870,Z1870⟩,⟨(R u49 Z2524 49),(R (R Z7030 u64 64) u128 128),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z189,Z3811,Z189,Z189⟩,⟨Z1018,(R Z5156 u78 78),Z1018,Z1018⟩,⟨Z2043,(R (R Z5872 u60 60) u124 124),Z2043,Z2043⟩,⟨Z2748,(R (R Z7271 u64 64) u128 128),Z2748,Z2748⟩⟩,⟨⟨Z348,(R (R Z4611 u60 60) u124 124),Z348,Z348⟩,⟨(R Z1224 u23 23),(R (R Z5310 u60 60) u124 124),(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2180,(R Z6486 u88 88),Z2180,Z2180⟩,⟨Z2869,Z7413,Z2869,Z2869⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),(R Z4834 u90 90),(R u107 (R u91 Z557 91) 107),(R u107 (R u91 Z557 91) 107)⟩,⟨(R u87 Z1606 87),(R (R Z5607 u90 90) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u109 Z2324 109),(R Z6825 u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3236 u64 64),(R (R Z7596 u64 64) u128 128),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3617,(R (R Z7850 u64 64) u128 128),(R u1 Z43 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5043,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u45 Z1899 45),Z5800,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u113 Z2557 113),(R (R Z7136 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3873,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1072 87),(R (R (R Z5184 u60 60) u78 78) u124 124),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2060,Z6073,Z2060,Z2060⟩,⟨Z2775,(R (R (R Z7306 u16 16) u64 64) u128 128),Z2775,Z2775⟩⟩,⟨⟨Z381,(R (R Z4710 u60 60) u124 124),Z381,Z381⟩,⟨Z1327,Z5376,Z1327,Z1327⟩,⟨(R u43 Z2218 43),(R (R Z6628 u64 64) u128 128),(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨Z2953,Z7438,Z2953,Z2953⟩⟩,⟨⟨Z605,Z4871,Z605,Z605⟩,⟨(R u94 Z1663 94),(R Z5642 u90 90),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2356 109),Z6907,(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3328,(R Z7645 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3680,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z934 u90 90),(R (R (R Z5070 u60 60) u78 78) u124 124),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨Z1964,(R (R Z5829 u60 60) u124 124),Z1964,Z1964⟩,⟨Z2647,Z7194,Z2647,Z2647⟩⟩,⟨⟨Z276,Z4042,Z276,Z276⟩,⟨(R u94 Z1130 94),Z5216,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2082,(R Z6256 u16 16),Z2082,Z2082⟩,⟨(R Z2810 u23 23),(R (R Z7337 u16 16) u88 88),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u65 Z434 65),(R Z4752 u78 78),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1413,(R (R Z5412 u60 60) u124 124),Z1413,Z1413⟩,⟨(R u107 Z2239 107),(R (R Z6730 u64 64) u128 128),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u43 Z3016 43),(R (R Z7478 u64 64) u128 128),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4895 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1771,(R Z5719 u93 93),Z1771,Z1771⟩,⟨(R Z2457 u16 16),Z6938,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3418,(R Z7678 u88 88),Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z165,Z3759,Z165,Z165⟩,⟨Z994,(R (R Z5118 u78 78) u90 90),Z994,Z994⟩,⟨Z1992,Z5853,Z1992,Z1992⟩,⟨(R u49 Z2682 49),(R Z7230 u88 88),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z318,(R (R (R Z4460 u60 60) u90 90) u124 124),Z318,Z318⟩,⟨(R (R u87 Z1196 87) u88 88),(R (R Z5282 u60 60) u124 124),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2098,Z6336,Z2098,Z2098⟩,⟨Z2834,(R Z7388 u16 16),Z2834,Z2834⟩⟩,⟨⟨(R (R Z506 u78 78) u90 90),Z4776,(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨(R Z1491 u30 30),(R (R Z5478 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2297 45),Z6779,(R u45 Z2297 45),(R u45 Z2297 45)⟩,⟨Z3158,(R Z7567 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z748 u16 16),(R Z4924 u90 90),(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u107 Z1819 107),(R Z5748 u93 93),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2507 113),(R Z6978 u88 88),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3467,(R (R Z7722 u64 64) u128 128),Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3553,(R (R Z7817 u64 64) u128 128),(R u65 Z30 65)⟩,⟨Z822,(R (R (R Z4988 u60 60) u90 90) u124 124),Z822,Z822⟩,⟨Z1879,(R (R Z5780 u60 60) u124 124),Z1879,Z1879⟩,⟨(R u49 Z2528 49),(R (R Z7036 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z193,Z3823,Z193,Z193⟩,⟨Z1025,(R Z5165 u78 78),Z1025,Z1025⟩,⟨Z2048,Z5992,Z2048,Z2048⟩,⟨Z2754,(R (R Z7286 u64 64) u128 128),Z2754,Z2754⟩⟩,⟨⟨Z357,(R (R Z4664 u60 60) u124 124),Z357,Z357⟩,⟨(R Z1278 u27 27),(R Z5343 u90 90),(R Z1278 u27 27),(R Z1278 u27 27)⟩,⟨Z2202,Z6494,Z2202,Z2202⟩,⟨(R (R Z2890 u88 88) u128 128),(R (R Z7422 u64 64) u128 128),(R (R Z2890 u88 88) u128 128),(R (R Z2890 u88 88) u128 128)⟩⟩,⟨⟨Z579,(R Z4854 u93 93),Z579,Z579⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5625 u90 90),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u109 Z2328 109),Z6859,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R Z3258 u128 128),(R (R Z7617 u64 64) u128 128),(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3632,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z883,(R (R Z5048 u60 60) u124 124),Z883,Z883⟩,⟨(R u109 Z1925 109),Z5807,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2579 49),(R (R Z7171 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z258,Z3877,Z258,Z258⟩,⟨Z1098,(R Z5188 u78 78),Z1098,Z1098⟩,⟨Z2064,(R (R Z6097 u64 64) u128 128),Z2064,Z2064⟩,⟨Z2780,(R (R Z7320 u16 16) u88 88),Z2780,Z2780⟩⟩,⟨⟨Z388,(R (R Z4725 u60 60) u124 124),Z388,Z388⟩,⟨(R u91 Z1390 91),Z5381,(R u91 Z1390 91),(R u91 Z1390 91)⟩,⟨(R u43 Z2224 43),(R (R Z6688 u64 64) u128 128),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R Z2968 u60 60),Z7445,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z609,Z4876,Z609,Z609⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5649 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 Z2361 109),Z6915,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3359,(R Z7650 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3688,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R Z960 u27 27),(R Z5078 u78 78),(R Z960 u27 27),(R Z960 u27 27)⟩,⟨Z1973,(R (R Z5836 u60 60) u124 124),Z1973,Z1973⟩,⟨(R Z2653 u60 60),(R (R Z7201 u64 64) u128 128),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z286,(R (R Z4112 u60 60) u124 124),Z286,Z286⟩,⟨Z1140,(R Z5241 u90 90),Z1140,Z1140⟩,⟨Z2086,(R (R (R Z6289 u16 16) u64 64) u128 128),Z2086,Z2086⟩,⟨Z2818,(R (R Z7341 u16 16) u88 88),Z2818,Z2818⟩⟩,⟨⟨(R u65 Z449 65),(R Z4759 u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1430,(R (R Z5432 u90 90) u93 93),Z1430,Z1430⟩,⟨(R u43 Z2243 43),Z6751,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u107 (R u91 Z3044 91) 107),(R (R Z7488 u64 64) u128 128),(R u107 (R u91 Z3044 91) 107),(R u107 (R u91 Z3044 91) 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4901 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1777,(R Z5732 u93 93),Z1777,Z1777⟩,⟨Z2479,Z6955,Z2479,Z2479⟩,⟨Z3439,(R Z7683 u88 88),Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z173,Z3763,Z173,Z173⟩,⟨Z999,(R (R Z5138 u78 78) u93 93),Z999,Z999⟩,⟨Z1996,(R (R Z5857 u60 60) u124 124),Z1996,Z1996⟩,⟨(R u113 Z2708 113),Z7238,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z330,(R (R (R Z4542 u60 60) u93 93) u124 124),Z330,Z330⟩,⟨(R u87 Z1200 87),(R (R Z5289 u60 60) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6398 u64 64) u128 128),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2844,(R Z7393 u16 16),Z2844,Z2844⟩⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4781 u60 60) u124 124),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),(R (R Z5491 u60 60) u124 124),(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u45 Z2309 45),Z6789,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7576 u88 88),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨Z753,(R (R Z4934 u60 60) u124 124),Z753,Z753⟩,⟨Z1833,Z5757,Z1833,Z1833⟩,⟨(R u113 Z2511 113),Z6984,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3493,(R (R Z7732 u64 64) u128 128),Z3493,Z3493⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3501,(R (R Z7753 u64 64) u128 128),(R u1 Z18 1)⟩,⟨Z774,Z4948,Z774,Z774⟩,⟨Z1858,(R (R Z5765 u60 60) u124 124),Z1858,Z1858⟩,⟨(R u113 Z2516 113),Z6999,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z179,Z3774,Z179,Z179⟩,⟨Z1004,(R (R Z5146 u78 78) u93 93),Z1004,Z1004⟩,⟨Z2021,Z5862,Z2021,Z2021⟩,⟨(R u113 Z2725 113),(R (R Z7247 u64 64) u128 128),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z335,(R (R Z4577 u60 60) u124 124),Z335,Z335⟩,⟨Z1217,Z5299,Z1217,Z1217⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z6446 u64 64) u128 128),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2853,(R Z7399 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R u107 Z542 107),Z4798,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1576,Z5502,Z1576,Z1576⟩,⟨(R u109 Z2315 109),(R Z6806 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u94 Z3204 94),Z7583,(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3591,(R (R Z7836 u64 64) u128 128),(R u1 Z36 1)⟩,⟨(R Z827 u78 78),(R (R Z5018 u60 60) u124 124),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1885,Z5789,Z1885,Z1885⟩,⟨(R u113 Z2550 113),(R Z7070 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3830,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1036 u88 88),(R Z5173 u78 78),(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z2053,(R Z6037 u16 16),Z2053,Z2053⟩,⟨Z2760,(R Z7294 u16 16),Z2760,Z2760⟩⟩,⟨⟨Z369,(R (R Z4684 u60 60) u124 124),Z369,Z369⟩,⟨Z1311,(R Z5348 u90 90),Z1311,Z1311⟩,⟨(R u43 Z2210 43),Z6556,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u113 Z2921 113),(R Z7428 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z591 u16 16),Z4861,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5634 u90 90),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2333 45),(R Z6885 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3317,(R (R Z7632 u64 64) u128 128),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z908,(R Z5057 u78 78),Z908,Z908⟩,⟨Z1949,(R (R Z5815 u60 60) u124 124),Z1949,Z1949⟩,⟨(R u113 Z2605 113),(R Z7185 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z267,Z3882,Z267,Z267⟩,⟨Z1107,(R Z5197 u93 93),Z1107,Z1107⟩,⟨Z2069,(R (R Z6230 u64 64) u128 128),Z2069,Z2069⟩,⟨Z2786,(R Z7328 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R Z400 u88 88),Z4735,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨(R u91 Z1400 91),Z5399,(R u91 Z1400 91),(R u91 Z1400 91)⟩,⟨(R u107 Z2230 107),Z6714,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R Z2994 u90 90) u124 124),Z7451,(R (R Z2994 u90 90) u124 124),(R (R Z2994 u90 90) u124 124)⟩⟩,⟨⟨Z614,Z4882,Z614,Z614⟩,⟨Z1743,(R Z5709 u93 93),Z1743,Z1743⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6928 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3380,(R (R (R Z7666 u64 64) u88 88) u128 128),Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z152,Z3715,Z152,Z152⟩,⟨(R u91 (R u87 Z979 87) 91),(R Z5087 u78 78),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1982,Z5842,Z1982,Z1982⟩,⟨Z2670,Z7217,Z2670,Z2670⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z4242 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1187 87),(R Z5266 u93 93),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2091,(R Z6304 u88 88),Z2091,Z2091⟩,⟨Z2827,(R (R (R Z7376 u16 16) u64 64) u128 128),Z2827,Z2827⟩⟩,⟨⟨Z471,(R (R (R Z4765 u60 60) u78 78) u124 124),Z471,Z471⟩,⟨Z1456,(R Z5442 u90 90),Z1456,Z1456⟩,⟨(R u43 Z2251 43),Z6759,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u45 Z3117 45),Z7520,(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R Z4913 u78 78),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨Z1782,(R Z5739 u93 93),Z1782,Z1782⟩,⟨(R Z2486 u128 128),Z6963,(R Z2486 u128 128),(R Z2486 u128 128)⟩,⟨Z3456,Z7691,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3519,Z7764,(R u65 Z22 65)⟩,⟨Z809,(R Z4955 u93 93),Z809,Z809⟩,⟨Z1863,Z5769,Z1863,Z1863⟩,⟨(R u113 Z2521 113),(R (R Z7015 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z186,Z3799,Z186,Z186⟩,⟨Z1008,(R Z5152 u78 78),Z1008,Z1008⟩,⟨Z2034,(R (R Z5867 u60 60) u124 124),Z2034,Z2034⟩,⟨Z2737,(R (R Z7256 u64 64) u128 128),Z2737,Z2737⟩⟩,⟨⟨(R u87 Z343 87),Z4600,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨Z1221,(R (R Z5304 u60 60) u124 124),Z1221,Z1221⟩,⟨Z2176,(R Z6462 u88 88),Z2176,Z2176⟩,⟨(R Z2864 u64 64),(R (R Z7410 u64 64) u128 128),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4829 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u91 (R u87 Z1603 87) 91),(R (R Z5601 u90 90) u93 93),(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u109 Z2320 109),(R Z6821 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R Z3232 u64 64),Z7589,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3614,(R (R Z7845 u64 64) u128 128),(R u1 Z40 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5033 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1889,Z5796,Z1889,Z1889⟩,⟨(R u113 Z2554 113),(R (R (R Z7117 u64 64) u88 88) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3861,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1041 u88 88),(R Z5179 u78 78),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z2057,Z6064,Z2057,Z2057⟩,⟨Z2771,(R Z7302 u16 16),Z2771,Z2771⟩⟩,⟨⟨(R Z378 u16 16),(R (R Z4698 u60 60) u124 124),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1321,(R (R (R Z5370 u60 60) u93 93) u124 124),Z1321,Z1321⟩,⟨(R u43 Z2214 43),Z6616,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u113 Z2937 113),(R (R (R Z7433 u64 64) u88 88) u128 128),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z602,Z4867,Z602,Z602⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5639 u90 90),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2337 45),Z6904,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3325,(R Z7641 u88 88),Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z87,Z3672,Z87,Z87⟩,⟨(R Z931 u90 90),(R Z5065 u78 78),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨Z1956,(R (R Z5825 u60 60) u124 124),Z1956,Z1956⟩,⟨(R u113 Z2617 113),(R Z7190 u88 88),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z271,(R (R Z3962 u60 60) u124 124),Z271,Z271⟩,⟨(R u94 Z1126 94),Z5207,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2079,(R Z6244 u16 16),Z2079,Z2079⟩,⟨Z2795,(R (R Z7333 u16 16) u88 88),Z2795,Z2795⟩⟩,⟨⟨(R Z405 u88 88),(R (R Z4748 u60 60) u124 124),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨(R u91 Z1410 91),Z5408,(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨(R u107 Z2236 107),Z6721,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R (R Z2998 u90 90) u124 124),Z7466,(R (R Z2998 u90 90) u124 124),(R (R Z2998 u90 90) u124 124)⟩⟩,⟨⟨Z618,Z4888,Z618,Z618⟩,⟨Z1768,(R (R (R Z5714 u60 60) u93 93) u124 124),Z1768,Z1768⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6934 u88 88),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3395,(R Z7675 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z161,Z3741,Z161,Z161⟩,⟨Z991,(R (R (R Z5099 u60 60) u78 78) u124 124),Z991,Z991⟩,⟨Z1989,Z5848,Z1989,Z1989⟩,⟨(R Z2678 u124 124),(R (R Z7226 u64 64) u128 128),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨Z304,(R Z4446 u90 90),Z304,Z304⟩,⟨(R u87 Z1193 87),(R (R Z5274 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2095,Z6318,Z2095,Z2095⟩,⟨(R u87 Z2831 87),(R Z7384 u16 16),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z483,(R Z4771 u90 90),Z483,Z483⟩,⟨Z1481,(R Z5459 u93 93),Z1481,Z1481⟩,⟨(R u107 Z2273 107),(R Z6774 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u109 Z3139 109),(R (R Z7556 u64 64) u128 128),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z724,(R (R (R Z4918 u60 60) u78 78) u124 124),Z724,Z724⟩,⟨(R u43 Z1802 43),(R (R (R Z5744 u60 60) u93 93) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2496 49),(R Z6971 u88 88),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3463,Z7708,Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,Z7813,(R u65 Z27 65)⟩,⟨Z813,(R Z4984 u90 90),Z813,Z813⟩,⟨Z1873,Z5774,Z1873,Z1873⟩,⟨(R u49 Z2525 49),Z7032,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z190,Z3813,Z190,Z190⟩,⟨Z1019,(R Z5157 u78 78),Z1019,Z1019⟩,⟨Z2044,Z5953,Z2044,Z2044⟩,⟨Z2749,(R (R Z7277 u64 64) u128 128),Z2749,Z2749⟩⟩,⟨⟨Z353,(R (R Z4612 u60 60) u124 124),Z353,Z353⟩,⟨(R Z1225 u23 23),(R (R Z5311 u60 60) u124 124),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2197,(R Z6488 u88 88),Z2197,Z2197⟩,⟨Z2872,Z7415,Z2872,Z2872⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),(R (R (R Z4835 u60 60) u90 90) u124 124),(R u107 (R u91 Z558 91) 107),(R u107 (R u91 Z558 91) 107)⟩,⟨(R u87 Z1607 87),(R (R (R Z5614 u60 60) u90 90) u124 124),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u109 Z2325 109),(R (R (R Z6828 u64 64) u88 88) u128 128),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3237,Z7608,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3618,(R (R Z7851 u64 64) u128 128),(R u1 Z44 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5044 u60 60) u124 124),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u45 Z1904 45),Z5803,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨(R u113 Z2558 113),(R (R Z7151 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3874,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R Z1093 u93 93),(R Z5185 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2061,Z6077,Z2061,Z2061⟩,⟨Z2776,(R Z7307 u16 16),Z2776,Z2776⟩⟩,⟨⟨Z383,(R (R Z4712 u60 60) u124 124),Z383,Z383⟩,⟨(R u91 Z1387 91),Z5377,(R u91 Z1387 91),(R u91 Z1387 91)⟩,⟨(R u43 Z2221 43),(R (R Z6649 u64 64) u128 128),(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨Z2964,Z7440,Z2964,Z2964⟩⟩,⟨⟨Z606,Z4872,Z606,Z606⟩,⟨(R (R Z1676 u88 88) u128 128),(R (R (R Z5644 u60 60) u90 90) u124 124),(R (R Z1676 u88 88) u128 128),(R (R Z1676 u88 88) u128 128)⟩,⟨(R u109 Z2357 109),Z6909,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3339,(R Z7646 u88 88),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3682,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R (R Z957 u23 23) u27 27),(R Z5071 u78 78),(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1965,Z5830,Z1965,Z1965⟩,⟨(R Z2650 u60 60),Z7196,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z277,Z4048,Z277,Z277⟩,⟨Z1131,(R (R Z5219 u60 60) u124 124),Z1131,Z1131⟩,⟨Z2083,(R Z6269 u16 16),Z2083,Z2083⟩,⟨Z2815,(R (R Z7338 u16 16) u88 88),Z2815,Z2815⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4755 u78 78) u90 90),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1424,Z5414,Z1424,Z1424⟩,⟨(R u107 Z2240 107),(R Z6732 u16 16),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u107 Z3037 107),(R (R Z7482 u64 64) u128 128),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4898 u60 60) u124 124),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1772,(R Z5720 u93 93),Z1772,Z1772⟩,⟨(R (R Z2458 u16 16) u64 64),Z6942,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3432,(R Z7679 u88 88),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z166,Z3760,Z166,Z166⟩,⟨Z995,(R (R Z5119 u78 78) u90 90),Z995,Z995⟩,⟨Z1993,(R (R Z5854 u60 60) u124 124),Z1993,Z1993⟩,⟨(R u49 Z2687 49),(R Z7234 u88 88),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R Z321 u23 23),(R Z4534 u93 93),(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R (R u87 Z1197 87) u88 88),Z5283,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2099,Z6342,Z2099,Z2099⟩,⟨Z2840,(R Z7389 u16 16),Z2840,Z2840⟩⟩,⟨⟨(R Z507 u78 78),Z4777,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u94 Z1560 94),Z5483,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2299 45),(R Z6781 u88 88),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7568 u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4927,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u107 Z1827 107),(R (R (R Z5750 u60 60) u93 93) u124 124),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2508 113),(R Z6980 u88 88),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3488,(R (R Z7726 u64 64) u128 128),Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3557,(R (R Z7822 u64 64) u128 128),(R u65 Z31 65)⟩,⟨Z823,(R Z4990 u90 90),Z823,Z823⟩,⟨Z1880,(R (R Z5783 u60 60) u124 124),Z1880,Z1880⟩,⟨(R u49 Z2529 49),(R (R Z7052 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z194,Z3825,Z194,Z194⟩,⟨Z1029,(R Z5166 u78 78),Z1029,Z1029⟩,⟨Z2049,(R (R Z6026 u64 64) u128 128),Z2049,Z2049⟩,⟨Z2756,Z7288,Z2756,Z2756⟩⟩,⟨⟨Z359,Z4666,Z359,Z359⟩,⟨(R u91 Z1296 91),(R Z5344 u90 90),(R u91 Z1296 91),(R u91 Z1296 91)⟩,⟨Z2203,Z6520,Z2203,Z2203⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7423 u88 88),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R Z586 u16 16),(R (R (R Z4856 u60 60) u93 93) u124 124),(R Z586 u16 16),(R Z586 u16 16)⟩,⟨(R u91 Z1617 91),(R Z5628 u90 90),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨Z2329,(R (R Z6862 u64 64) u128 128),Z2329,Z2329⟩,⟨(R Z3260 u128 128),(R (R Z7622 u64 64) u128 128),(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3633,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z894,(R (R Z5051 u60 60) u124 124),Z894,Z894⟩,⟨(R u109 Z1930 109),(R (R Z5808 u60 60) u124 124),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2588 49),(R Z7173 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z261,Z3878,Z261,Z261⟩,⟨Z1099,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1099,Z1099⟩,⟨Z2065,(R (R Z6098 u64 64) u128 128),Z2065,Z2065⟩,⟨Z2781,(R Z7321 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z390,(R (R Z4726 u60 60) u124 124),Z390,Z390⟩,⟨(R u91 Z1391 91),Z5386,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨(R u107 Z2226 107),(R (R Z6700 u64 64) u128 128),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2971,Z7447,Z2971,Z2971⟩⟩,⟨⟨Z610,Z4878,Z610,Z610⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5650 u60 60) u90 90) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u109 Z2363 109),(R (R Z6916 u64 64) u128 128),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3372,(R (R (R Z7651 u64 64) u88 88) u128 128),Z3372,Z3372⟩⟩⟩,⟨⟨⟨Z139,Z3707,Z139,Z139⟩,⟨(R u91 (R u87 Z967 87) 91),(R Z5080 u78 78),(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨Z1976,Z5838,Z1976,Z1976⟩,⟨(R Z2654 u60 60),Z7204,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z289,(R (R (R Z4177 u60 60) u78 78) u124 124),Z289,Z289⟩,⟨(R u94 Z1141 94),(R (R (R Z5244 u60 60) u90 90) u124 124),(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2087,(R (R (R Z6290 u16 16) u64 64) u128 128),Z2087,Z2087⟩,⟨(R u87 Z2820 87),(R (R (R (R Z7342 u16 16) u64 64) u88 88) u128 128),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z455,(R Z4760 u78 78),Z455,Z455⟩,⟨(R (R Z1437 u27 27) u60 60),(R Z5435 u90 90),(R (R Z1437 u27 27) u60 60),(R (R Z1437 u27 27) u60 60)⟩,⟨(R u43 Z2244 43),(R Z6752 u88 88),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 (R u91 Z3045 91) 107),(R (R Z7500 u64 64) u128 128),(R u107 (R u91 Z3045 91) 107),(R u107 (R u91 Z3045 91) 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4902 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1778,(R Z5733 u93 93),Z1778,Z1778⟩,⟨(R Z2482 u128 128),(R (R Z6958 u64 64) u128 128),(R Z2482 u128 128),(R Z2482 u128 128)⟩,⟨Z3451,(R (R (R Z7684 u64 64) u88 88) u128 128),Z3451,Z3451⟩⟩⟩,⟨⟨⟨Z174,Z3764,Z174,Z174⟩,⟨Z1000,(R (R Z5140 u78 78) u93 93),Z1000,Z1000⟩,⟨Z2012,Z5858,Z2012,Z2012⟩,⟨(R u113 Z2714 113),Z7240,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z331,(R (R (R Z4543 u60 60) u93 93) u124 124),Z331,Z331⟩,⟨Z1213,Z5290,Z1213,Z1213⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z6400 u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨Z2846,(R (R (R Z7394 u16 16) u64 64) u128 128),Z2846,Z2846⟩⟩,⟨⟨Z512,Z4783,Z512,Z512⟩,⟨(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R (R Z5496 u60 60) u124 124),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94),(R u94 (R (R (R Z1570 u78 78) u90 90) u93 93) 94)⟩,⟨(R u45 Z2310 45),(R (R Z6792 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u94 Z3191 94),(R (R (R Z7577 u64 64) u88 88) u128 128),(R u94 Z3191 94),(R u94 Z3191 94)⟩⟩,⟨⟨Z758,Z4936,Z758,Z758⟩,⟨Z1837,(R (R Z5758 u60 60) u124 124),Z1837,Z1837⟩,⟨(R u113 Z2512 113),Z6988,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3495,Z7741,Z3495,Z3495⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32030 ok32030)
