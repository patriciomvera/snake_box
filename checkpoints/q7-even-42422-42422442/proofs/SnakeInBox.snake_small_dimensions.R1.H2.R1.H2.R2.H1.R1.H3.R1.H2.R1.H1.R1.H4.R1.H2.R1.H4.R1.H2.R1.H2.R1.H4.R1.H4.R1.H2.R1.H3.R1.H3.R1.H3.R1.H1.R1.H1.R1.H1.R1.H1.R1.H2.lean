import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s25317 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 14228676692) (lf 57349) (lf 57349)) (node (lf 11611234445) (lf 1144001175226892318) (lf 11611234445) (lf 11611234445)) (node (lf 14027432077) (lf 7231970428395444469768) (lf 14027432077) (lf 14027432077)) (lf 1153054011731804368)) (node (node (lf 110510650499205) (lf 10201022488) (lf 110510650499205) (lf 110510650499205)) (node (lf 64325524299797) (lf 864786792409727022) (lf 64325524299797) (lf 64325524299797)) (node (lf 974871) (lf 1153025969217847332) (lf 974871) (lf 974871)) (lf 16980549853)) (node (node (lf 114358941221000) (lf 12886310976) (lf 114358941221000) (lf 114358941221000)) (node (lf 68723839311925) (lf 1044957718492545036) (lf 68723839311925) (lf 68723839311925)) (node (lf 2089183) (lf 9002866895261339729980) (lf 2089183) (lf 2089183)) (lf 3162407)) (node (node (lf 6509764625) (lf 139650862661696) (lf 6509764625) (lf 6509764625)) (node (lf 1613893) (lf 1004406082942500914) (lf 1613893) (lf 1613893)) (lf 131957033582792) (lf 3514795))) (node (node (node (lf 1335435) (lf 11544059962) (lf 1335435) (lf 1335435)) (node (lf 34637770743847) (lf 98959939239976) (lf 34637770743847) (lf 34637770743847)) (node (lf 44535523156041) (lf 846766893925957646) (lf 44535523156041) (lf 44535523156041)) (lf 139104664576213)) (node (node (lf 13624500363) (lf 94568201519128) (lf 13624500363) (lf 13624500363)) (node (lf 103915996881045) (lf 116554675683386) (lf 103915996881045) (lf 103915996881045)) (node (lf 6510288981) (lf 1153019372282200102) (lf 6510288981) (lf 6510288981)) (lf 140204578824383)) (node (node (lf 117110136283283) (lf 113261375242286) (lf 117110136283283) (lf 117110136283283)) (node (lf 69823350956091) (lf 1004393986301149204) (lf 69823350956091) (lf 69823350956091)) (node (lf 1990887) (lf 1153049061109858372) (lf 1990887) (lf 1990887)) (lf 3227955)) (node (node (lf 10773348927599102173218) (lf 116562057658446) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 13490512007) (lf 140750105501756) (lf 13490512007) (lf 13490512007)) (lf 15772262573) (lf 3424633))) (node (node (node (lf 10000343173) (lf 105562780467216) (lf 10000343173) (lf 10000343173)) (node (lf 130853629149350) (lf 819750801236213806) (lf 130853629149350) (lf 130853629149350)) (node (lf 132505178579145) (lf 8560027921910960783380) (lf 132505178579145) (lf 132505178579145)) (lf 8523800631)) (node (node (lf 7527046280383705464964) (lf 98966650126366) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819292327) (lf 16107110496) (lf 12819292327) (lf 12819292327)) (node (lf 679963) (lf 1153024870108856362) (lf 679963) (lf 679963)) (lf 3162371)) (node (node (lf 10671546503) (lf 12080578612) (lf 10671546503) (lf 10671546503)) (node (lf 69823216607263) (lf 140752454975524) (lf 69823216607263) (lf 69823216607263)) (lf 16443580645) (lf 3350935)) (node (node (lf 127005875364007) (lf 16913399932) (lf 127005875364007) (lf 127005875364007)) (node (lf 128106595147913) (lf 1071984269629177960) (lf 128106595147913) (lf 128106595147913)) (lf 69826438094895) (lf 3441023))) (node (node (node (lf 11208302727) (lf 79171279978512) (lf 11208302727) (lf 11208302727)) (node (lf 92487031301390908245950482) (lf 139649520484410) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762974726248130400632900) (lf 6936741473815424745508) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 17114833147)) (node (node (lf 1140973577) (lf 12214255656) (lf 1140973577) (lf 1140973577)) (node (lf 12886376600) (lf 1071979315988381704) (lf 12886376600) (lf 12886376600)) (node (lf 9224371956932425629850) (lf 140750642249776) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178773)) (node (node (lf 86871821664394) (lf 13690830906) (lf 86871821664394) (lf 86871821664394)) (node (lf 9371810785588483047582) (lf 1071979318270083114) (lf 9371810785588483047582) (lf 9371810785588483047582)) (lf 15638257863) (lf 3539279)) (node (node (lf 57727649128457) (lf 783713200473751582) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302231115) (lf 6936714436824497684488) (lf 5302231115) (lf 5302231115)) (lf 140203773255855) (lf 13087653934)))) (node (node (node (node (lf 155659) (lf 1966243) (lf 155659) (lf 155659)) (node (lf 846771849111306380) (lf 1080976071358775326) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 1695823) (lf 7674701293364533772296) (lf 1695823) (lf 1695823)) (lf 16846332147)) (node (node (lf 900799099506311300) (lf 113259898847256) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12148170917) (lf 819754094670823476) (lf 12148170917) (lf 12148170917)) (node (lf 2023641) (lf 765703199339659302) (lf 2023641) (lf 2023641)) (lf 9445872513900345000124)) (node (node (lf 114358941221000) (lf 14228488276) (lf 114358941221000) (lf 114358941221000)) (node (lf 139101174472885) (lf 122606552645646) (lf 139101174472885) (lf 139101174472885)) (node (lf 876645) (lf 1153029269363392572) (lf 876645) (lf 876645)) (lf 3457321)) (node (node (lf 303139) (lf 13422559304) (lf 303139) (lf 303139)) (node (lf 117111747322053) (lf 1071979318806954034) (lf 117111747322053) (lf 117111747322053)) (lf 8255266859) (lf 3309929))) (node (node (node (lf 7158066364012550996100) (lf 139649520787582) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 61026049810447) (lf 1144014369366392872) (lf 61026049810447) (lf 61026049810447)) (node (lf 44535523123217) (lf 104457765781518) (lf 44535523123217) (lf 44535523123217)) (lf 139104664461493)) (node (node (lf 9887797105876965343236) (lf 819738698957897752) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 1499191) (lf 7822347334334842257472) (lf 1499191) (lf 1499191)) (node (lf 8120967257) (lf 1153024869840420902) (lf 8120967257) (lf 8120967257)) (lf 9445881521099197104318)) (node (node (lf 117110136283269) (lf 11677925422) (lf 117110136283269) (lf 117110136283269)) (node (lf 35738356146207) (lf 1004410478975811604) (lf 35738356146207) (lf 35738356146207)) (lf 1925315) (lf 3424567)) (node (node (lf 99517413499013) (lf 138552290541646) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486430125394151096454) (lf 1004410481794383934) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16980517037) (lf 3539321))) (node (node (node (lf 11074117765) (lf 116557896908816) (lf 11074117765) (lf 11074117765)) (node (lf 26941189333009) (lf 819754099771097140) (lf 26941189333009) (lf 26941189333009)) (node (lf 1080978823360118984) (lf 140747420860436) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 17114783927)) (node (node (lf 25840603766799) (lf 109961766567966) (lf 25840603766799) (lf 25840603766799)) (node (lf 16577388711) (lf 1004392885984198664) (lf 16577388711) (lf 16577388711)) (node (lf 1810643) (lf 1071954575231434800) (lf 1810643) (lf 1810643)) (lf 3285391)) (node (node (lf 1677893641) (lf 105565330604086) (lf 1677893641) (lf 1677893641)) (node (lf 140200686117047) (lf 1004406082137194534) (lf 140200686117047) (lf 140200686117047)) (lf 1876165) (lf 3506497)) (node (node (lf 1035923583015338118) (lf 139654889193596) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 119310502109321) (lf 140753864646772) (lf 119310502109321) (lf 119310502109321)) (lf 13503584176538181550126) (lf 10939924496))) (node (node (node (lf 891803995751907463) (lf 79171280125968) (lf 891803995751907463) (lf 891803995751907463)) (node (lf 8929043885775664726162) (lf 109962706485320) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 134704470204565) (lf 1044925280483147812) (lf 134704470204565) (lf 134704470204565)) (lf 17114816747)) (node (node (lf 44533509398543) (lf 13690830888) (lf 44533509398543) (lf 44533509398543)) (node (lf 33539064422427) (lf 1004384090159480844) (lf 33539064422427) (lf 33539064422427)) (node (lf 6241820749) (lf 140753863868464) (lf 6241820749) (lf 6241820749)) (lf 3424537)) (node (node (lf 122056462254230) (lf 1966138) (lf 122056462254230) (lf 122056462254230)) (node (lf 4362592317) (lf 122608163455024) (lf 4362592317) (lf 4362592317)) (lf 16577781927) (lf 3490133)) (node (node (lf 10994736881380318601250) (lf 9371729702649489375262) (lf 10994736881380318601250) (lf 10994736881380318601250)) (node (lf 13893197963) (lf 747672308155727880) (lf 13893197963) (lf 13893197963)) (lf 9372026984762365821102) (lf 13087719478)))) (node (node (node (node (lf 1204357) (lf 16912769148) (lf 1204357) (lf 1204357)) (node (lf 26941189349391) (lf 131951999516702) (lf 26941189349391) (lf 26941189349391)) (node (lf 100948774286038799349235726) (lf 8781587002582412951560) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 9224480056519836713138)) (node (node (lf 2885787659) (lf 10201530392) (lf 2885787659) (lf 2885787659)) (node (lf 134702322573477) (lf 1135006070466150452) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728663) (lf 1153014974235623462) (lf 1728663) (lf 1728663)) (lf 14093884496544365527102)) (node (node (lf 12013723795) (lf 16912842876) (lf 12013723795) (lf 12013723795)) (node (lf 138551351550132) (lf 122608163454990) (lf 138551351550132) (lf 138551351550132)) (node (lf 942183) (lf 8781695117560772362300) (lf 942183) (lf 942183)) (lf 3309867)) (node (node (lf 1351843) (lf 139651399532616) (lf 1351843) (lf 1351843)) (node (lf 8412670172896167502018) (lf 855787288863948860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1925323) (lf 3309935))) (node (node (node (lf 4630585349) (lf 684626312090026000) (lf 4630585349) (lf 4630585349)) (node (lf 61027123585039) (lf 131954280759336) (lf 61027123585039) (lf 61027123585039)) (node (lf 53331750395921) (lf 1044938474622779406) (lf 53331750395921) (lf 53331750395921)) (lf 1135041812513980596)) (node (node (lf 1207006482650996740) (lf 864774699392434200) (lf 1207006482650996740) (lf 1207006482650996740)) (node (lf 11437260579116744491030) (lf 927851480844189768) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 8120901657) (lf 801734195516145706) (lf 8120901657) (lf 8120901657)) (lf 141304359002305)) (node (node (lf 2080579607) (lf 12080070708) (lf 2080579607) (lf 2080579607)) (node (lf 34638576148511) (lf 122606552743972) (lf 34638576148511) (lf 34638576148511)) (lf 8929278100447367282850) (lf 3391803)) (node (node (lf 1026915284114751620) (lf 14228062292) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 44535120437257) (lf 1099000917376532542) (lf 44535120437257) (lf 44535120437257)) (lf 15369609389) (lf 3391869))) (node (node (node (lf 13221798021) (lf 138548129792016) (lf 13221798021) (lf 13221798021)) (node (lf 1369129474381430824) (lf 954862088592457780) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 696403) (lf 8560136008302017871892) (lf 696403) (lf 696403)) (lf 1693419988264583272)) (node (node (lf 81605370723237347941498886) (lf 10603986974) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 12282405017) (lf 1004400582565707784) (lf 12282405017) (lf 12282405017)) (node (lf 1827019) (lf 936852081955274800) (lf 1827019) (lf 1827019)) (lf 3293449)) (node (node (lf 10268876937) (lf 116560447045686) (lf 10268876937) (lf 10268876937)) (node (lf 105015642808479) (lf 140748629106726) (lf 105015642808479) (lf 105015642808479)) (lf 15369543845) (lf 3293509)) (node (node (lf 22542605918217) (lf 131951998861342) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 7674476113383164837896) (lf 128107668906121) (lf 128107668906121)) (lf 140203907735783) (lf 94568939978776))) (node (node (node (lf 79790579942186610048679940) (lf 1080977169930895376) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538661834789) (lf 139649520484472) (lf 33538661834789) (lf 33538661834789)) (node (lf 9002984002601856041108) (lf 9002812838871671652388) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 14020088513050675216444)) (node (node (lf 3288473613) (lf 1966120) (lf 3288473613) (lf 3288473613)) (node (lf 94902964506261946789871642) (lf 76971384373260) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 16980353237) (lf 8560145031993947045938) (lf 16980353237) (lf 16980353237)) (lf 3522847)) (node (node (lf 999903581552459926) (lf 109964048269376) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953575613) (lf 116011630624816) (lf 12953575613) (lf 12953575613)) (lf 66527500509225) (lf 3391835)) (node (node (lf 1053937981860438178) (lf 9297969747952281223198) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 42336231399437) (lf 7674611221371986198536) (lf 42336231399437) (lf 42336231399437)) (lf 17248952559) (lf 13087801408)))) (node (node (node (node (lf 1204359) (lf 98966985670696) (lf 1204359) (lf 1204359)) (node (lf 61026184060967) (lf 819750793317302312) (lf 61026184060967) (lf 61026184060967)) (node (lf 1071978771065200842) (lf 76969035284492) (lf 1071978771065200842) (lf 1071978771065200842)) (lf 66528305913909)) (node (node (lf 10403029131) (lf 94568201011224) (lf 10403029131) (lf 10403029131)) (node (lf 16443220149) (lf 7822284278442500816950) (lf 16443220149) (lf 16443220149)) (node (lf 2023623) (lf 1044926379994775590) (lf 2023623) (lf 2023623)) (lf 141304358985919)) (node (node (lf 10182836929063844724740) (lf 11677417518) (lf 10182836929063844724740) (lf 10182836929063844724740)) (node (lf 1564735) (lf 127558314950670) (lf 1564735) (lf 1564735)) (node (lf 1990885) (lf 1153055657642852412) (lf 1990885) (lf 1990885)) (lf 3211569)) (node (node (lf 1351717) (lf 16107798604) (lf 1351717) (lf 1351717)) (node (lf 1630279) (lf 1004417078730031164) (lf 1630279) (lf 1630279)) (lf 16980517099) (lf 3309941))) (node (node (node (lf 2483200005) (lf 95667175669776) (lf 2483200005) (lf 2483200005)) (node (lf 131404458746027) (lf 131955220398120) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912858316945) (lf 140750239547406) (lf 114912858316945) (lf 114912858316945)) (lf 1135041811574325428)) (node (node (lf 112709673787525) (lf 1144046256949018648) (lf 112709673787525) (lf 112709673787525)) (node (lf 12819292339) (lf 1080977173957427276) (lf 12819292339) (lf 12819292339)) (node (lf 761931) (lf 7010564482205951082538) (lf 761931) (lf 761931)) (lf 1157564759124345024)) (node (node (lf 10671562903) (lf 113261777895476) (lf 10671562903) (lf 10671562903)) (node (lf 69823216705567) (lf 1044957720103157796) (lf 69823216705567) (lf 69823216705567)) (lf 7852564549) (lf 3178813)) (node (node (lf 30239724216359) (lf 983136) (lf 30239724216359) (lf 30239724216359)) (node (lf 99135164195684672269221896) (lf 140752455237700) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 1080992568731861164) (lf 3539325))) (node (node (node (lf 2617319431) (lf 1080950781651435536) (lf 2617319431) (lf 2617319431)) (node (lf 1466419) (lf 1144013272942362676) (lf 1466419) (lf 1466419)) (node (lf 1728659) (lf 1153055654958497812) (lf 1728659) (lf 1728659)) (lf 2056315)) (node (node (lf 9346855575561) (lf 139648580960286) (lf 9346855575561) (lf 9346855575561)) (node (lf 12886393012) (lf 950373879711924232) (lf 12886393012) (lf 12886393012)) (node (lf 1728667) (lf 140750105313328) (lf 1728667) (lf 1728667)) (lf 3260685)) (node (node (lf 1269787) (lf 138550679928886) (lf 1269787) (lf 1269787)) (node (lf 864796144030826654) (lf 1004407181917274154) (lf 864796144030826654) (lf 864796144030826654)) (lf 7449927751) (lf 3391821)) (node (node (lf 57727112241161) (lf 954857689606422558) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 140746615275528) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 132507191861423) (lf 1597480))) (node (node (node (lf 84122371432583) (lf 11543969816) (lf 84122371432583) (lf 84122371432583)) (node (lf 64324987412517) (lf 864786790262194222) (lf 64324987412517) (lf 64324987412517)) (node (lf 974937) (lf 8560136017098110894116) (lf 974937) (lf 974937)) (lf 16980598973)) (node (node (lf 44533509398537) (lf 11678351406) (lf 44533509398537) (lf 44533509398537)) (node (lf 1548349) (lf 950363984375562252) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 1153055656971763762) (lf 778319) (lf 778319)) (lf 3227941)) (node (node (lf 4362330129) (lf 12885688384) (lf 4362330129) (lf 4362330129)) (node (lf 565315) (lf 130856849883184) (lf 565315) (lf 565315)) (lf 1080992019110461640) (lf 3408225)) (node (node (lf 95119232770189) (lf 1080963976730689566) (lf 95119232770189) (lf 95119232770189)) (node (lf 13758980293) (lf 1044909887320358920) (lf 13758980293) (lf 13758980293)) (lf 17248952553) (lf 13691805772))))) (node (node (node (node (node (lf 90117) (lf 1335392) (lf 90117) (lf 90117)) (node (lf 12684992677) (lf 1080969474288910366) (lf 12684992677) (lf 12684992677)) (node (lf 14832738501) (lf 7674692286165279014920) (lf 14832738501) (lf 14832738501)) (lf 1990771)) (node (node (lf 110511187370117) (lf 105563317338136) (lf 110511187370117) (lf 110511187370117)) (node (lf 64324987297813) (lf 9371810776238875213870) (lf 64324987297813) (lf 64324987297813)) (node (lf 103367511432038938879508502) (lf 1153035864822644772) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 16980549821)) (node (node (lf 114358941221000) (lf 13423181896) (lf 114358941221000) (lf 114358941221000)) (node (lf 1423172670715281460) (lf 1071979316256817164) (lf 1423172670715281460) (lf 1423172670715281460)) (node (lf 1826975) (lf 1153025970828460092) (lf 1826975) (lf 1826975)) (lf 3211559)) (node (node (lf 6510092313) (lf 112163608428616) (lf 6510092313) (lf 6510092313)) (node (lf 46734412161093) (lf 855781791305809970) (lf 46734412161093) (lf 46734412161093)) (lf 131957033566408) (lf 3539297))) (node (node (node (lf 1597579) (lf 13087637562) (lf 1597579) (lf 1597579)) (node (lf 25841409253391) (lf 98962489376808) (lf 25841409253391) (lf 25841409253391)) (node (lf 53331750412365) (lf 855775192826560526) (lf 53331750412365) (lf 53331750412365)) (lf 139104664576181)) (node (node (lf 909820593553113227) (lf 783709901938868248) (lf 909820593553113227) (lf 909820593553113227)) (node (lf 134702859460757) (lf 1144052852273938490) (lf 134702859460757) (lf 134702859460757)) (node (lf 8120901717) (lf 7010609516003201613862) (lf 8120901717) (lf 8120901717)) (lf 140204310388927)) (node (node (lf 99516071190661) (lf 116559910174766) (lf 99516071190661) (lf 99516071190661)) (node (lf 35738356211759) (lf 1004396185324437524) (lf 35738356211759) (lf 35738356211759)) (node (lf 1892547) (lf 1153055658985029712) (lf 1892547) (lf 1892547)) (lf 3424565)) (node (node (lf 10773348921001831055364) (lf 13825212494) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 15503843527) (lf 140751649865788) (lf 15503843527) (lf 15503843527)) (lf 16980517093) (lf 3449251))) (node (node (node (lf 11074084997) (lf 109960827043856) (lf 11074084997) (lf 11074084997)) (node (lf 130854635823274) (lf 95669054816302) (lf 130854635823274) (lf 130854635823274)) (node (lf 114912724066449) (lf 9002749779680795328532) (lf 114912724066449) (lf 114912724066449)) (lf 17114783987)) (node (node (lf 918828891648401546) (lf 100066161770526) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819292311) (lf 1004379691844468744) (lf 12819292311) (lf 12819292311)) (node (lf 1007691) (lf 1153025969620500522) (lf 1007691) (lf 1007691)) (lf 3187075)) (node (node (lf 12282224791) (lf 138550545711156) (lf 12282224791) (lf 12282224791)) (node (lf 96111964126363120197550110) (lf 1004396186532397094) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (lf 15638241477) (lf 3375425)) (node (node (lf 127005338427527) (lf 17047617662) (lf 127005338427527) (lf 127005338427527)) (node (lf 128107132035269) (lf 1099005867393450088) (lf 128107132035269) (lf 128107132035269)) (lf 13503584176538450182190) (lf 3473791))) (node (node (node (lf 13355786375) (lf 131951059337232) (lf 13355786375) (lf 13355786375)) (node (lf 92487031319405306755432466) (lf 954873083708735560) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 1153014974101405732) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 16980599027)) (node (node (lf 26939175854089) (lf 475176) (lf 26939175854089) (lf 26939175854089)) (node (lf 34638710399027) (lf 1099000913752653832) (lf 34638710399027) (lf 34638710399027)) (node (lf 6510321749) (lf 140751447654448) (lf 6510321749) (lf 6510321749)) (lf 3227925)) (node (node (lf 1302559) (lf 13825065018) (lf 1302559) (lf 1302559)) (node (lf 1144019320927797406) (lf 1099000916034355242) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 15638257831) (lf 3375445)) (node (node (lf 10920940892388331929608) (lf 7084333437505344225310) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 13893214411) (lf 7674584199774221926408) (lf 13893214411) (lf 13893214411)) (lf 9372026984762366017742) (lf 12080930868)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1966275) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1433647) (lf 1080977170870419486) (lf 1433647) (lf 1433647)) (node (lf 61028331806735) (lf 1153025967338799112) (lf 61028331806735) (lf 61028331806735)) (lf 16443662515)) (node (node (lf 900803497552822404) (lf 116558433779736) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 12148170901) (lf 9371765743541136310324) (lf 12148170901) (lf 12148170901)) (node (lf 1777815) (lf 6567806593440074252326) (lf 1777815) (lf 1777815)) (lf 2089087)) (node (node (lf 1204243) (lf 1409120) (lf 1204243) (lf 1204243)) (node (lf 139101174472877) (lf 122606686879758) (lf 139101174472877) (lf 139101174472877)) (node (lf 942181) (lf 8560226102284798001212) (lf 942181) (lf 942181)) (lf 3162411)) (node (node (lf 319523) (lf 16107765832) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 1099000916571226162) (lf 125908377215173) (lf 125908377215173)) (lf 7181262891) (lf 3342697))) (node (node (node (lf 1089541) (lf 819754099167117364) (lf 1089541) (lf 1089541)) (node (lf 34637770711055) (lf 105557411708968) (lf 34637770711055) (lf 34637770711055)) (node (lf 53331750412305) (lf 114354578391054) (lf 53331750412305) (lf 53331750412305)) (lf 139104664330421)) (node (node (lf 9887797105876965343236) (lf 7084369463003828371480) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 34638307680295) (lf 1080977173152120896) (lf 34638307680295) (lf 34638307680295)) (node (lf 6510288921) (lf 8560145025396877279270) (lf 6510288921) (lf 6510288921)) (lf 9445881518900173848766)) (node (node (lf 810731505810817156) (lf 138550143057966) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 69823350956079) (lf 1044957719029415956) (lf 69823350956079) (lf 69823350956079)) (lf 1925283) (lf 3506487)) (node (node (lf 125906229502117) (lf 139651802185806) (lf 125906229502117) (lf 125906229502117)) (node (lf 1646665) (lf 1004417078864248894) (lf 1646665) (lf 1646665)) (lf 16174915757) (lf 3187075))) (node (node (node (lf 13221601413) (lf 9664462864) (lf 13221601413) (lf 13221601413)) (node (lf 35737416622097) (lf 98967589699636) (lf 35737416622097) (lf 35737416622097)) (node (lf 941365585509941392) (lf 6936777493816350752788) (lf 941365585509941392) (lf 941365585509941392)) (lf 16577781943)) (node (node (lf 43433863553039) (lf 112160789856286) (lf 43433863553039) (lf 43433863553039)) (node (lf 105015642841255) (lf 1004393985495842824) (lf 105015642841255) (lf 105015642841255)) (node (lf 1810635) (lf 140749434142768) (lf 1810635) (lf 1810635)) (lf 3318163)) (node (node (lf 10330573011789929414664) (lf 109963377180726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 106115691307167) (lf 1004407181648838694) (lf 106115691307167) (lf 106115691307167)) (lf 1876133) (lf 3522881)) (node (node (lf 1035927981061849222) (lf 86865311236126) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 128106595131529) (lf 140753864745076) (lf 128106595131529) (lf 128106595131529)) (lf 140203907735787) (lf 13087408144))) (node (node (node (lf 1122313) (lf 1080969473349386256) (lf 1122313) (lf 1122313)) (node (lf 1089970077883973778) (lf 112161729740876) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 9003002018649834406084) (lf 140748494602276) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 2072701)) (node (node (lf 1140957193) (lf 13825065000) (lf 1140957193) (lf 1140957193)) (node (lf 67624059232299) (lf 1004392886252634124) (lf 67624059232299) (lf 67624059232299)) (node (lf 8389369941) (lf 7010609522600271380530) (lf 8389369941) (lf 8389369941)) (lf 3440927)) (node (node (lf 999903581552459926) (lf 983098) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 4362592305) (lf 104459175182384) (lf 4362592305) (lf 4362592305)) (lf 15503777959) (lf 3424599)) (node (node (lf 10994736874783047434250) (lf 7822230222052832739358) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8634004080183119200394) (lf 7674593206973476683784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 9372026984762097385646) (lf 1335354)))) (node (node (node (node (lf 1335429) (lf 16913031292) (lf 1335429) (lf 1335429)) (node (lf 61026184060971) (lf 1135039058096914462) (lf 61026184060971) (lf 61026184060971)) (node (lf 100949364644900102929465358) (lf 9002947931467330224136) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 2007157)) (node (node (lf 2885804043) (lf 138548666662936) (lf 2885804043) (lf 2885804043)) (node (lf 134702322573461) (lf 864791188308705334) (lf 134702322573461) (lf 134702322573461)) (node (lf 1827015) (lf 801731996492890150) (lf 1827015) (lf 1827015)) (lf 14093884494345342271550)) (node (node (lf 12013756563) (lf 17047060606) (lf 12013756563) (lf 12013756563)) (node (lf 138551351550124) (lf 122608297689102) (lf 138551351550124) (lf 138551351550124)) (node (lf 942187) (lf 1153049060572987452) (lf 942187) (lf 942187)) (lf 3326251)) (node (node (lf 1368227) (lf 113263388508236) (lf 1368227) (lf 1368227)) (node (lf 8412634141899923931268) (lf 1004407183125233724) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1925291) (lf 3342703))) (node (node (node (lf 1409392645) (lf 86871082516496) (lf 1409392645) (lf 1409392645)) (node (lf 91277957943850287122137102) (lf 1144019866924613672) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 53331750363153) (lf 1071960072789655566) (lf 53331750363153) (lf 53331750363153)) (lf 1135041812513849524)) (node (node (lf 95117487743115) (lf 954846690329395224) (lf 95117487743115) (lf 95117487743115)) (node (lf 11437512784544503578662) (lf 1080977173688991816) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14564368585) (lf 846770192460939306) (lf 14564368585) (lf 14564368585)) (lf 141304358904001)) (node (node (lf 3691192343) (lf 105565196386356) (lf 3691192343) (lf 3691192343)) (node (lf 69823216705591) (lf 1004400584444756004) (lf 69823216705591) (lf 69823216705591)) (lf 1876069) (lf 3440955)) (node (node (lf 1026919682161262724) (lf 138552693194836) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 57729259970569) (lf 140751649882174) (lf 57729259970569) (lf 57729259970569)) (lf 16980222125) (lf 3416479))) (node (node (node (lf 7231862348606289805445) (lf 139647641436176) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1369121227842846736) (lf 98967590010932) (lf 1369121227842846736) (lf 1369121227842846736)) (node (lf 1745107) (lf 9002857866071852417044) (lf 1745107) (lf 1745107)) (lf 1693419988264583256)) (node (node (lf 81605370723245044590043146) (lf 16107421726) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 12953510041) (lf 1004406080123928584) (lf 12953510041) (lf 12953510041)) (node (lf 2056415) (lf 1044938474622779440) (lf 2056415) (lf 2056415)) (lf 3178765)) (node (node (lf 14563877013) (lf 12214599734) (lf 14563877013) (lf 14563877013)) (node (lf 140200551833775) (lf 140752454991910) (lf 140200551833775) (lf 140200551833775)) (lf 1892455) (lf 3342661)) (node (node (lf 57727112241189) (lf 1144001175226744862) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 74770012028936) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 132507192058031) (lf 10940039198))) (node (node (node (lf 79791760605864921497911300) (lf 131951059795984) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 33538661834773) (lf 7084360467899201519662) (lf 33538661834773) (lf 33538661834773)) (node (lf 9003002017000365523092) (lf 1153019372147982372) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1711436586065559612)) (node (node (lf 44533509398541) (lf 983080) (lf 44533509398541) (lf 44533509398541)) (node (lf 94905178124558541550665754) (lf 122604942131212) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16980353229) (lf 8781505960878864318514) (lf 16980353229) (lf 16980353229)) (lf 3178785)) (node (node (lf 2080579601) (lf 112163071557696) (lf 2080579601) (lf 2080579601)) (node (lf 17248559295) (lf 122608700391472) (lf 17248559295) (lf 17248559295)) (lf 13282128667113555558440) (lf 3490139)) (node (node (lf 8633859947400709554314) (lf 819741997492781086) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 44535388872717) (lf 846751500763267080) (lf 44535388872717) (lf 44535388872717)) (lf 16175194321) (lf 13423108168)))) (node (node (node (node (lf 1335431) (lf 105564055535656) (lf 1335431) (lf 1335431)) (node (lf 34637904994319) (lf 95661404307496) (lf 34637904994319) (lf 34637904994319)) (node (lf 1071978771065200838) (lf 936825693675831308) (lf 1071978771065200838) (lf 1071978771065200838)) (lf 68727329169461)) (node (node (lf 11476770955) (lf 900814493675225112) (lf 11476770955) (lf 11476770955)) (node (lf 12148056213) (lf 9371810780636921724982) (lf 12148056213) (lf 12148056213)) (node (lf 1630359) (lf 1098969576328527910) (lf 1630359) (lf 1630359)) (lf 141304358953151)) (node (node (lf 10182981059645083369476) (lf 105564793733166) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738356244535) (lf 130856849883150) (lf 35738356244535) (lf 35738356244535)) (node (lf 1876163) (lf 1153049060707205182) (lf 1876163) (lf 1876163)) (lf 3244337)) (node (node (lf 55528894308389) (lf 13691191372) (lf 55528894308389) (lf 55528894308389)) (node (lf 5302198343) (lf 1044957721713770556) (lf 5302198343) (lf 5302198343)) (lf 16175161517) (lf 3252619))) (node (node (node (lf 4630683653) (lf 98965710602256) (lf 4630683653) (lf 4630683653)) (node (lf 131404458746023) (lf 138546787385384) (lf 131404458746023) (lf 131404458746023)) (node (lf 132505178595529) (lf 140751447654414) (lf 132505178595529) (lf 132505178595529)) (lf 2023543)) (node (node (lf 112711552868493) (lf 10603528222) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388647) (lf 131955086327884) (lf 12282388647) (lf 12282388647)) (node (lf 1007709) (lf 1153019372550635562) (lf 1007709) (lf 1007709)) (lf 141304291885248)) (node (node (lf 10268893319) (lf 116560312827956) (lf 10268893319) (lf 10268893319)) (node (lf 34638307647519) (lf 1071979317867429924) (lf 34638307647519) (lf 34638307647519)) (lf 7852564517) (lf 3244349)) (node (node (lf 88858040197222780681601030) (lf 16912449632) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 99135754527527676485877768) (lf 1044957723055947856) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1135035764260307116) (lf 3359103))) (node (node (node (lf 2617368583) (lf 94567663992848) (lf 2617368583) (lf 2617368583)) (node (lf 32439284441139) (lf 100067101835318) (lf 32439284441139) (lf 32439284441139)) (node (lf 1744981) (lf 747687701318516772) (lf 1744981) (lf 1744981)) (lf 8523849851)) (node (node (lf 1140973581) (lf 1409064) (lf 1140973581) (lf 1140973581)) (node (lf 105565331554456) (lf 936823495659749384) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056395) (lf 1071961172301299760) (lf 2056395) (lf 2056395)) (lf 3293453)) (node (node (lf 3959676955) (lf 139650191573046) (lf 3959676955) (lf 3959676955)) (node (lf 1144019871287656622) (lf 1004410480452206634) (lf 1144019871287656622) (lf 1144019871287656622)) (lf 7449927719) (lf 3359055)) (node (node (lf 26940786647049) (lf 94568604172318) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 7674512142180183867400) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 140203773485231) (lf 1409187))) (node (node (node (lf 110510650499207) (lf 95667712540696) (lf 110510650499207) (lf 110510650499207)) (node (lf 64324987412501) (lf 1144009971319914542) (lf 64324987412501) (lf 64324987412501)) (node (lf 729111) (lf 8781496945983028166692) (lf 729111) (lf 729111)) (lf 17249050869)) (node (node (lf 5436219409) (lf 12081004596) (lf 5436219409) (lf 5436219409)) (node (lf 35738222026805) (lf 1004407179904008204) (lf 35738222026805) (lf 35738222026805)) (node (lf 1040479) (lf 7674701321951836094524) (lf 1040479) (lf 1040479)) (lf 3260709)) (node (node (lf 6509813777) (lf 16107700288) (lf 6509813777) (lf 6509813777)) (node (lf 1614019) (lf 134155384815664) (lf 1614019) (lf 1614019)) (lf 131957033582820) (lf 3440993)) (node (node (lf 11611234469) (lf 9371765731446508404766) (lf 11611234469) (lf 11611234469)) (node (lf 112713566560397) (lf 140746615554056) (lf 112713566560397) (lf 112713566560397)) (lf 16175145169) (lf 13825761358))))) (node (node (node (node (node (lf 155653) (lf 786499) (lf 155653) (lf 155653)) (node (lf 11611185293) (lf 9371810767442782191646) (lf 11611185293) (lf 11611185293)) (node (lf 13758931085) (lf 8560136001704948105224) (lf 13758931085) (lf 13758931085)) (lf 7852679219)) (node (node (lf 110511187435657) (lf 109961363914776) (lf 110511187435657) (lf 110511187435657)) (node (lf 11363716799950764670996) (lf 131953073061934) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 1827033) (lf 1153049058962374692) (lf 1827033) (lf 1827033)) (lf 139104664395965)) (node (node (lf 13959831692) (lf 13691617356) (lf 13959831692) (lf 13959831692)) (node (lf 1423205656265465908) (lf 1099000914021089292) (lf 1423205656265465908) (lf 1423205656265465908)) (node (lf 12986944728738600517712) (lf 7674728343549600366652) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3227943)) (node (node (lf 6510092305) (lf 113263120072776) (lf 6510092305) (lf 6510092305)) (node (lf 97926681079912863791333380) (lf 1004407182454145074) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 1925227) (lf 3211625))) (node (node (node (lf 1335443) (lf 112163273670732) (lf 1335443) (lf 1335443)) (node (lf 34637770743823) (lf 100059450884136) (lf 34637770743823) (lf 34637770743823)) (node (lf 44535523155985) (lf 846770192460890126) (lf 44535523155985) (lf 44535523155985)) (lf 134706483601589)) (node (node (lf 1155085) (lf 7084333434206809341976) (lf 1155085) (lf 1155085)) (node (lf 134702322458773) (lf 7600959383852160712768) (lf 134702322458773) (lf 134702322458773)) (node (lf 5973385241) (lf 8560136018197622521894) (lf 5973385241) (lf 5973385241)) (lf 9445881521099734106334)) (node (node (lf 117108257235077) (lf 11677728814) (lf 117108257235077) (lf 117108257235077)) (node (lf 35738356211743) (lf 122605479002132) (lf 35738356211743) (lf 35738356211743)) (node (lf 1892515) (lf 1153055660595642472) (lf 1892515) (lf 1892515)) (lf 3359031)) (node (node (lf 88255274414891845003001860) (lf 16107814990) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 13893165191) (lf 140750105600060) (lf 13893165191) (lf 13893165191)) (lf 16175112365) (lf 3473785))) (node (node (node (lf 13221568645) (lf 112159850332176) (lf 13221568645) (lf 13221568645)) (node (lf 130854635823270) (lf 95669055127598) (lf 130854635823270) (lf 130854635823270)) (node (lf 132505178579089) (lf 1153011674492731412) (lf 132505178579089) (lf 132505178579089)) (lf 16577880247)) (node (node (lf 918828891447050372) (lf 10603675678) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16577454263) (lf 122604673417224) (lf 16577454263) (lf 16577454263)) (node (lf 104576584825608356753915930) (lf 1153055656434892842) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3195139)) (node (node (lf 12282159239) (lf 139650057355316) (lf 12282159239) (lf 12282159239)) (node (lf 106115691372719) (lf 122606686961702) (lf 106115691372719) (lf 106115691372719)) (lf 15638241445) (lf 3408193)) (node (node (lf 819750800901554310) (lf 16912449656) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 114912455598217) (lf 140753059438696) (lf 114912455598217) (lf 114912455598217)) (lf 13503516619794991923246) (lf 3506559))) (node (node (node (lf 11208417415) (lf 927836090902626320) (lf 11208417415) (lf 11208417415)) (node (lf 819754100241744018) (lf 109962706288712) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 134704738771141) (lf 846766893926055972) (lf 134704738771141) (lf 134704738771141)) (lf 16980599019)) (node (node (lf 3288473615) (lf 12885426216) (lf 3288473615) (lf 3288473615)) (node (lf 34638710399019) (lf 140752454746120) (lf 34638710399019) (lf 34638710399019)) (node (lf 6510321741) (lf 140753058463792) (lf 6510321741) (lf 6510321741)) (lf 3277077)) (node (node (lf 4228112399) (lf 14227767354) (lf 4228112399) (lf 4228112399)) (node (lf 1581121) (lf 140752455024682) (lf 1581121) (lf 1581121)) (lf 16040911047) (lf 3391829)) (node (node (lf 1400875) (lf 1080959578684112926) (lf 1400875) (lf 1400875)) (node (lf 13758980235) (lf 8560027915313891016712) (lf 13758980235) (lf 13758980235)) (lf 9372026984762366017710) (lf 13087703092)))) (node (node (node (node (lf 1106053) (lf 1335416) (lf 1106053) (lf 1106053)) (node (lf 26941189349415) (lf 954849990474891294) (lf 26941189349415) (lf 26941189349415)) (node (lf 61028197556239) (lf 7674728314962298044424) (lf 61028197556239) (lf 61028197556239)) (lf 16577880243)) (node (node (lf 1138699) (lf 10201333784) (lf 1138699) (lf 1138699)) (node (lf 16443154611) (lf 954862083492184116) (lf 16443154611) (lf 16443154611)) (node (lf 1728711) (lf 7010528451209908797478) (lf 1728711) (lf 1728711)) (lf 14093884496544902529118)) (node (node (lf 3422724115) (lf 1966252) (lf 3422724115) (lf 3422724115)) (node (lf 139100905971885) (lf 122606955347982) (lf 139100905971885) (lf 139100905971885)) (node (lf 827459) (lf 8781587031169715273788) (lf 827459) (lf 827459)) (lf 3195179)) (node (node (lf 352291) (lf 13422755912) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 140751649783858) (lf 117111478853765) (lf 117111478853765)) (lf 1958123) (lf 3162479))) (node (node (node (lf 872488965) (lf 98966985719860) (lf 872488965) (lf 872488965)) (node (lf 61027123585063) (lf 6442926120) (lf 61027123585063) (lf 61027123585063)) (node (lf 53331750395977) (lf 17180262414) (lf 53331750395977) (lf 53331750395977)) (lf 134705544077493)) (node (node (lf 1207006482650996746) (lf 864774695634288664) (lf 1207006482650996746) (lf 1207006482650996746)) (node (lf 34638307680279) (lf 131954281021504) (lf 34638307680279) (lf 34638307680279)) (node (lf 8120901705) (lf 1153025969352065062) (lf 8120901705) (lf 8120901705)) (lf 9408965512754617893054)) (node (node (lf 954862087049461892) (lf 139649654702126) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823350956063) (lf 140752454844436) (lf 69823350956063) (lf 69823350956063)) (lf 1990851) (lf 3522871)) (node (node (lf 810742502000967812) (lf 14227865684) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 44535120453701) (lf 1044957721847988286) (lf 44535120453701) (lf 44535120453701)) (lf 16980418765) (lf 3219847))) (node (node (node (lf 11074183301) (lf 16107307024) (lf 11074183301) (lf 11074183301)) (node (lf 35737416572945) (lf 900818893063913524) (lf 35737416572945) (lf 35737416572945)) (node (lf 1080978823360118928) (lf 9002812830075578630164) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 1144050111280365750)) (node (node (lf 43433863667727) (lf 113260301500446) (lf 43433863667727) (lf 43433863667727)) (node (lf 9076653868811560468630) (lf 1004396184519131144) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056413) (lf 855787287454646320) (lf 2056413) (lf 2056413)) (lf 3211529)) (node (node (lf 10268893333) (lf 112162400469046) (lf 10268893333) (lf 10268893333)) (node (lf 140200686117039) (lf 1044957720237375526) (lf 140200686117039) (lf 140200686117039)) (lf 16443547845) (lf 3547567)) (node (node (lf 8486322024707295297670) (lf 864777994169024542) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 119311039013001) (lf 630578715562180616) (lf 119311039013001) (lf 119311039013001)) (lf 132507192090831) (lf 10939990040))) (node (node (node (lf 40134926016521) (lf 1080973871395962896) (lf 40134926016521) (lf 40134926016521)) (node (lf 1089971177395601554) (lf 11543707744) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 8117540287063797563540) (lf 6936777502612443775012) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1711436586065756252)) (node (node (lf 26939175837705) (lf 14227767336) (lf 26939175837705) (lf 26939175837705)) (node (lf 34638576115755) (lf 1004393985764278284) (lf 34638576115755) (lf 34638576115755)) (node (lf 8389369933) (lf 9002857882564526833714) (lf 8389369933) (lf 8389369933)) (lf 3473695)) (node (node (lf 122058542669978) (lf 16912449594) (lf 122058542669978) (lf 122058542669978)) (node (lf 4362575921) (lf 116011227922480) (lf 4362575921) (lf 4362575921)) (lf 9076870068535266164902) (lf 3490135)) (node (node (lf 96218878664843) (lf 1080962877219045406) (lf 96218878664843) (lf 96218878664843)) (node (lf 1679437) (lf 8560036922513145774088) (lf 1679437) (lf 1679437)) (lf 9372022478413690945710) (lf 1597498)))) (node (node (node (node (lf 1597573) (lf 17046986878) (lf 1597573) (lf 1597573)) (node (lf 34637904994343) (lf 1134993975838441502) (lf 34637904994343) (lf 34637904994343)) (node (lf 8781650092566125297862) (lf 1153035862943596552) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 68727597867093)) (node (node (lf 2885902347) (lf 139648178307096) (lf 2885902347) (lf 2885902347)) (node (lf 12685058213) (lf 100062001053750) (lf 12685058213) (lf 12685058213)) (node (lf 2023647) (lf 846767993437683750) (lf 2023647) (lf 2023647)) (lf 141304358985975)) (node (node (lf 7748434236364146507923) (lf 98967723868206) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 138551150149804) (lf 122608700391438) (lf 138551150149804) (lf 138551150149804)) (node (lf 1892581) (lf 9003083068043453907004) (lf 1892581) (lf 1892581)) (lf 3457327)) (node (node (lf 1400995) (lf 116561923440716) (lf 1400995) (lf 1400995)) (node (lf 8412670170696942895236) (lf 1004410481660166204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16040943787) (lf 3482023))) (node (node (node (lf 2483134469) (lf 9664004112) (lf 2483134469) (lf 2483134469)) (node (lf 105015105904807) (lf 112156629106728) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912858317001) (lf 140750105313294) (lf 114912858317001) (lf 114912858317001)) (lf 1103514964915290292)) (node (node (lf 112709673787531) (lf 954846691940007960) (lf 112709673787531) (lf 112709673787531)) (node (lf 11437512784544503578646) (lf 131954817892424) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 14564368537) (lf 855777391849898026) (lf 14564368537) (lf 14564368537)) (lf 141304224686273)) (node (node (lf 3691241495) (lf 109963242962996) (lf 3691241495) (lf 3691241495)) (node (lf 34638576082975) (lf 1004406082002976804) (lf 34638576082975) (lf 34638576082975)) (lf 7047258181) (lf 3506491)) (node (node (lf 8412526040113556504708) (lf 139652204838996) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 57729796874249) (lf 140752455188542) (lf 57729796874249) (lf 57729796874249)) (lf 1135039063198040268) (lf 3441021))) (node (node (node (lf 1105927) (lf 774706006990241808) (lf 1105927) (lf 1105927)) (node (lf 1369129474381430800) (lf 131953476337716) (lf 1369129474381430800) (lf 1369129474381430800)) (node (lf 1728707) (lf 1153024868632461332) (lf 1728707) (lf 1728707)) (lf 1693419988264484952)) (node (node (lf 81605370723245044590043142) (lf 10604183582) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 12953493657) (lf 1004407179635572744) (lf 12953493657) (lf 12953493657)) (node (lf 1826971) (lf 1071960072789655600) (lf 1826971) (lf 1826971)) (lf 3195149)) (node (node (lf 14563877001) (lf 16107618358) (lf 14563877001) (lf 14563877001)) (node (lf 140200551833759) (lf 122606955397162) (lf 140200551833759) (lf 140200551833759)) (lf 7449944167) (lf 3424585)) (node (node (lf 26940786663433) (lf 810742501530304542) (lf 26940786663433) (lf 26940786663433)) (node (lf 7969930299079227113608) (lf 846751500762988552) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 140203907735759) (lf 13087522846))) (node (node (node (lf 79791760605869320014209030) (lf 86871619387416) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 64325524299827) (lf 819750793585803310) (lf 64325524299827) (lf 64325524299827)) (node (lf 729171) (lf 7010609514903689986084) (lf 729171) (lf 729171)) (lf 1711436585662906428)) (node (node (lf 3288473609) (lf 16912449576) (lf 3288473609) (lf 3288473609)) (node (lf 94905178124558541550600218) (lf 846753701330124812) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1826911) (lf 1153025970157371442) (lf 1826911) (lf 1826911)) (lf 3178789)) (node (node (lf 4362330137) (lf 113262583201856) (lf 4362330137) (lf 4362330137)) (node (lf 17248559293) (lf 114354779979824) (lf 17248559293) (lf 17248559293)) (lf 132506789404873) (lf 3318163)) (node (node (lf 1053936882281627786) (lf 7084369466302363254814) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344237589254090412032012) (lf 855758700152225800) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 141303419363561) (lf 13423370312)))) (node (node (node (node (lf 1597575) (lf 95669055676462) (lf 1597575) (lf 1597575)) (node (lf 61027123601455) (lf 131953072652328) (lf 61027123601455) (lf 61027123601455)) (node (lf 1071978770998051014) (lf 936825693676109836) (lf 1071978770998051014) (lf 1071978770998051014)) (lf 112434676557187077582389300)) (node (node (lf 13624254603) (lf 954857689203769368) (lf 13624254603) (lf 13624254603)) (node (lf 16443154597) (lf 1144014369366736950) (lf 16443154597) (lf 16443154597)) (node (lf 2023575) (lf 140748628820006) (lf 2023575) (lf 2023575)) (lf 141304358887615)) (node (node (lf 99516071190675) (lf 109962840309806) (lf 99516071190675) (lf 99516071190675)) (node (lf 35738356244527) (lf 17181696014) (lf 35738356244527) (lf 35738356244527)) (node (lf 1876131) (lf 1153052359242137662) (lf 1876131) (lf 1876131)) (lf 3309873)) (node (node (lf 55528088969221) (lf 138552156323916) (lf 55528088969221) (lf 55528088969221)) (node (lf 13893181639) (lf 1071979319478042684) (lf 13893181639) (lf 13893181639)) (lf 16980467917) (lf 3375481))) (node (node (node (lf 4630814725) (lf 100065222246416) (lf 4630814725) (lf 4630814725)) (node (lf 104465350082726) (lf 139654083887144) (lf 104465350082726) (lf 104465350082726)) (node (lf 114912858284177) (lf 6567779561946705330196) (lf 114912858284177) (lf 114912858284177)) (lf 8523817079)) (node (node (lf 774698310208405636) (lf 11544018974) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 12282388631) (lf 131955220545614) (lf 12282388631) (lf 12282388631)) (node (lf 761883) (lf 8560136020396645777450) (lf 761883) (lf 761883)) (lf 141304291786944)) (node (node (lf 12282175639) (lf 12080382004) (lf 12282175639) (lf 12282175639)) (node (lf 69823216672815) (lf 1099000915631702052) (lf 69823216672815) (lf 69823216672815)) (lf 6778560549) (lf 3277117)) (node (node (lf 88859811120685952419553314) (lf 17046683744) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 128106595147973) (lf 1071979320820219984) (lf 128106595147973) (lf 128106595147973)) (lf 1957999) (lf 3383707))) (node (node (node (lf 2617434119) (lf 918813493921382416) (lf 2617434119) (lf 2617434119)) (node (lf 32439150206995) (lf 109962706092090) (lf 32439150206995) (lf 32439150206995)) (node (lf 64327672045589) (lf 8560036937906308562980) (lf 64327672045589) (lf 64327672045589)) (lf 8389615675)) (node (node (lf 26939175854093) (lf 11677319208) (lf 26939175854093) (lf 26939175854093)) (node (lf 12215287960) (lf 1004417075240370184) (lf 12215287960) (lf 12215287960)) (node (lf 1663131) (lf 140750239547440) (lf 1663131) (lf 1663131)) (lf 3162383)) (node (node (lf 10671579283) (lf 12885426234) (lf 10671579283) (lf 10671579283)) (node (lf 1144019871287656606) (lf 1004417077522071594) (lf 1144019871287656606) (lf 1144019871287656606)) (lf 16040927463) (lf 3440975)) (node (node (lf 57727649128485) (lf 1144008873956327454) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 6125057697579801018376) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 140203773452463) (lf 1597612))) (node (node (node (lf 110511187370119) (lf 98966247473176) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538661720085) (lf 7379562416274619760686) (lf 33538661720085) (lf 33538661720085)) (node (lf 974919) (lf 9002857874867945439268) (lf 974919) (lf 974919)) (lf 141304224719037)) (node (node (lf 114908697043081) (lf 12215222326) (lf 114908697043081) (lf 114908697043081)) (node (lf 68723839311931) (lf 1004410478438940684) (lf 68723839311931) (lf 68723839311931)) (node (lf 778271) (lf 8560145037491505184828) (lf 778271) (lf 778271)) (lf 3309861)) (node (node (lf 6510092319) (lf 12885884992) (lf 6510092319) (lf 6510092319)) (node (lf 1630403) (lf 17180549168) (lf 1630403) (lf 1630403)) (lf 1080992019110461640) (lf 3473761)) (node (node (lf 103915460059277) (lf 864777994169171998) (lf 103915460059277) (lf 103915460059277)) (node (lf 14027432133) (lf 7674647250169005228040) (lf 14027432133) (lf 14027432133)) (lf 17248952529) (lf 13826023502))))) (node (node (node (node (node (lf 90119) (lf 1597536) (lf 90119) (lf 90119)) (node (lf 12684992653) (lf 1080973872335487006) (lf 12684992653) (lf 12684992653)) (node (lf 8117504253868195217548) (lf 1153024867827154952) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 16577896691)) (node (node (lf 684626317392527492) (lf 112160387203096) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 12685058227) (lf 1135002771931267118) (lf 12685058227) (lf 12685058227)) (node (lf 1777863) (lf 1153055656032239652) (lf 1777863) (lf 1777863)) (lf 16980353213)) (node (node (lf 13959831688) (lf 13825835086) (lf 13959831688) (lf 13959831688)) (node (lf 106115557138605) (lf 140752454778892) (lf 106115557138605) (lf 106115557138605)) (node (lf 843877) (lf 8560172059089269456956) (lf 843877) (lf 843877)) (lf 3309863)) (node (node (lf 1297089471254298640) (lf 116561655005256) (lf 1297089471254298640) (lf 1297089471254298640)) (node (lf 97926681115941660810297348) (lf 1004410480989077554) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (lf 7449960491) (lf 3228009))) (node (node (node (lf 1597587) (lf 11544060024) (lf 1597587) (lf 1597587)) (node (lf 61027123585067) (lf 100062001020968) (lf 61027123585067) (lf 61027123585067)) (node (lf 53331750412361) (lf 103358119936014) (lf 53331750412361) (lf 53331750412361)) (lf 139104664461525)) (node (node (lf 1206973497100812292) (lf 9297942723055982067736) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 9002857884217955877012) (lf 1080973874617188416) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 6510288969) (lf 9002857875967457067046) (lf 6510288969) (lf 6510288969)) (lf 9445881521099733975230)) (node (node (lf 117110136316053) (lf 16107552814) (lf 117110136316053) (lf 117110136316053)) (node (lf 69823350956087) (lf 1004407180440879124) (lf 69823350956087) (lf 69823350956087)) (lf 1990891) (lf 3408183)) (node (node (lf 10773348927598900822020) (lf 13825409102) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 15503777927) (lf 140752455172156) (lf 15503777927) (lf 15503777927)) (lf 16980517069) (lf 3506553))) (node (node (node (lf 10000375941) (lf 113259361976336) (lf 10000375941) (lf 10000375941)) (node (lf 35737416622121) (lf 95669055324206) (lf 35737416622121) (lf 35737416622121)) (node (lf 132505178546321) (lf 1153014973027663892) (lf 132505178546321) (lf 132505178546321)) (lf 17114783975)) (node (node (lf 918828891648401540) (lf 105563719991326) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12282290327) (lf 1004384089891045384) (lf 12282290327) (lf 12282290327)) (node (lf 1827037) (lf 855781789896425520) (lf 1827037) (lf 1827037)) (lf 3252619)) (node (node (lf 1253401) (lf 12214288438) (lf 1253401) (lf 1253401)) (node (lf 106115691372703) (lf 1004400584578973734) (lf 106115691372703) (lf 106115691372703)) (lf 2007269) (lf 3440961)) (node (node (lf 1035927981531652258) (lf 17046683768) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 128107668906181) (lf 140753462091886) (lf 128107668906181) (lf 128107668906181)) (lf 13503584176538449985582) (lf 3539327))) (node (node (node (lf 13356032135) (lf 94567664451600) (lf 13356032135) (lf 13356032135)) (node (lf 1089971177462849698) (lf 131954818515016) (lf 1089971177462849698) (lf 1089971177462849698)) (node (lf 121510330671253) (lf 855774093315014692) (lf 121510330671253) (lf 121510330671253)) (lf 17114816755)) (node (node (lf 5435957263) (lf 13422362664) (lf 5435957263) (lf 5435957263)) (node (lf 33539064487979) (lf 122604941852684) (lf 33539064487979) (lf 33539064487979)) (node (lf 8389402717) (lf 140753461166128) (lf 8389402717) (lf 8389402717)) (lf 3293461)) (node (node (lf 86441664369572064459407374) (lf 786490) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 35738356260913) (lf 122607492284464) (lf 35738356260913) (lf 35738356260913)) (lf 16040911015) (lf 3424597)) (node (node (lf 10994520702000933650442) (lf 9297942726354516951070) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 15772278987) (lf 1153011673687425032) (lf 15772278987) (lf 15772278987)) (lf 8855513644349823500462) (lf 12215148598)))) (node (node (node (node (lf 1138821) (lf 1597560) (lf 1138821) (lf 1138821)) (node (lf 34637904994347) (lf 9298113863140357341214) (lf 34637904994347) (lf 34637904994347)) (node (lf 100949364644900102929465414) (lf 8560226073697495678984) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 16846315699)) (node (node (lf 1006739467) (lf 16107372568) (lf 1006739467) (lf 1006739467)) (node (lf 134702859460787) (lf 98964100350004) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023635) (lf 8560054953404329705510) (lf 2023635) (lf 2023635)) (lf 14093884496544902398014)) (node (node (lf 12013707411) (lf 1409144) (lf 12013707411) (lf 12013707411)) (node (lf 105565801316524) (lf 14965669902) (lf 105565801316524) (lf 105565801316524)) (node (lf 876647) (lf 1153035866433257532) (lf 876647) (lf 876647)) (lf 3244331)) (node (node (lf 417827) (lf 138551887888456) (lf 417827) (lf 417827)) (node (lf 117111747289221) (lf 140752455090226) (lf 117111747289221) (lf 117111747289221)) (lf 2056427) (lf 3285391))) (node (node (node (lf 2483101701) (lf 83572547584016) (lf 2483101701) (lf 2483101701)) (node (lf 61026049777679) (lf 139646432919592) (lf 61026049777679) (lf 61026049777679)) (node (lf 44535388905489) (lf 855787287454646286) (lf 44535388905489) (lf 44535388905489)) (lf 1135041812513980628)) (node (node (lf 1207006482449645572) (lf 83569326637080) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 34638307581975) (lf 1080976074177347656) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973286937) (lf 1153049059096592422) (lf 5973286937) (lf 5973286937)) (lf 141304359002353)) (node (node (lf 1237015) (lf 100067638165556) (lf 1237015) (lf 1237015)) (node (lf 34638576148527) (lf 1004393987374891044) (lf 34638576148527) (lf 34638576148527)) (lf 1990819) (lf 3359035)) (node (node (lf 1026919682631049378) (lf 16107864148) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 57729796874309) (lf 1071979319612260414) (lf 57729796874309) (lf 57729796874309)) (lf 16980418733) (lf 3375485))) (node (node (node (lf 13221666949) (lf 9664659472) (lf 13221666949) (lf 13221666949)) (node (lf 11215908654132681310224) (lf 918833291573428276) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 1080978823225868432) (lf 1153019371074240532) (lf 1080978823225868432) (lf 1080978823225868432)) (lf 13872496543863466164312)) (node (node (lf 81604190059559036492267526) (lf 116558836432926) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12953510069) (lf 122604673695752) (lf 12953510069) (lf 12953510069)) (node (lf 1810587) (lf 882808885621522480) (lf 1810587) (lf 1810587)) (lf 3227913)) (node (node (lf 10268893321) (lf 113261912113206) (lf 10268893321) (lf 10268893321)) (node (lf 140200686117023) (lf 1071979318001647654) (lf 140200686117023) (lf 140200686117023)) (lf 16443547813) (lf 3227973)) (node (node (lf 26940786663461) (lf 86867861372958) (lf 26940786663461) (lf 26940786663461)) (node (lf 128107132035209) (lf 630578717843881992) (lf 128107132035209) (lf 128107132035209)) (lf 132507192090799) (lf 13087473688))) (node (node (node (lf 40134926082057) (lf 1080976070419251216) (lf 40134926082057) (lf 40134926082057)) (node (lf 1482805) (lf 16107536504) (lf 1482805) (lf 1482805)) (node (lf 9003002018649834406036) (lf 7010564478907416199204) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1711436586065756220)) (node (node (lf 44531361882121) (lf 786472) (lf 44531361882121) (lf 44531361882121)) (node (lf 34638576050203) (lf 1004396184787566604) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832804045) (lf 1153024870645727282) (lf 14832804045) (lf 14832804045)) (lf 3490079)) (node (node (lf 122058542669974) (lf 17046683706) (lf 122058542669974) (lf 122058542669974)) (node (lf 1441187619047702576) (lf 122608297689136) (lf 1441187619047702576) (lf 1441187619047702576)) (lf 1908841) (lf 3359067)) (node (node (lf 129204361732267) (lf 810734802398773278) (lf 129204361732267) (lf 129204361732267)) (node (lf 44535388921925) (lf 1153012773199069192) (lf 44535388921925) (lf 44535388921925)) (lf 16175194345) (lf 12886237248)))) (node (node (node (node (lf 1138823) (lf 17047249022) (lf 1138823) (lf 1138823)) (node (lf 26941189316623) (lf 810743593928343592) (lf 26941189316623) (lf 26941189316623)) (node (lf 999913480378728646) (lf 1153049057083326472) (lf 999913480378728646) (lf 999913480378728646)) (lf 68727597867061)) (node (node (lf 5033517067) (lf 711652307900809240) (lf 5033517067) (lf 5033517067)) (node (lf 12685058197) (lf 1144014369366425654) (lf 12685058197) (lf 12685058197)) (node (lf 1826967) (lf 855775192826642470) (lf 1826967) (lf 1826967)) (lf 141304358985967)) (node (node (lf 1220629) (lf 100067235512366) (lf 1220629) (lf 1220629)) (node (lf 1135012671898681516) (lf 122609505796110) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 1925349) (lf 1153052359107919932) (lf 1925349) (lf 1925349)) (lf 3178801)) (node (node (lf 1466531) (lf 13690994764) (lf 1466531) (lf 1466531)) (node (lf 8412670172895966150788) (lf 936852082156765244) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 15772246187) (lf 3277173))) (node (node (node (lf 4630618117) (lf 11543904272) (lf 4630618117) (lf 4630618117)) (node (lf 131403384971431) (lf 113256140750888) (lf 131403384971431) (lf 131403384971431)) (node (lf 132505178595533) (lf 1098982770468175886) (lf 132505178595533) (lf 132505178595533)) (lf 9298262528114529304756)) (node (node (lf 95117487743109) (lf 83570937561112) (lf 95117487743109) (lf 95117487743109)) (node (lf 11437512784544503480342) (lf 927853679867445324) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564270233) (lf 140748897255466) (lf 14564270233) (lf 14564270233)) (lf 141304291885296)) (node (node (lf 10268893331) (lf 112162266251316) (lf 10268893331) (lf 10268893331)) (node (lf 69823216705583) (lf 1004407181514620964) (lf 69823216705583) (lf 69823216705583)) (lf 7047258149) (lf 3522875)) (node (node (lf 1368103) (lf 1966176) (lf 1368103) (lf 1368103)) (node (lf 99135754527527676485877828) (lf 1099000917779185732) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 1135039063198040236) (lf 3506557))) (node (node (node (lf 1006706695) (lf 711647909854298128) (lf 1006706695) (lf 1006706695)) (node (lf 1369129474381381648) (lf 98967590207540) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1990867) (lf 1153025968144105492) (lf 1990867) (lf 1990867)) (lf 1693419988130267224)) (node (node (lf 1187857) (lf 138549069316126) (lf 1187857) (lf 1187857)) (node (lf 105565331554456) (lf 936823494854443016) (lf 105565331554456) (lf 105565331554456)) (node (lf 2056403) (lf 1098981670956531760) (lf 2056403) (lf 2056403)) (lf 3244301)) (node (node (lf 972861642219094152) (lf 12214796342) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 140200551768223) (lf 1004406082405629994) (lf 140200551768223) (lf 140200551768223)) (lf 7047274535) (lf 3375437)) (node (node (lf 57727649128487) (lf 94568603664414) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560226109437932765320) (lf 936823494652575752) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 140203907735727) (lf 1335336))) (node (node (node (lf 79791760605869320014209028) (lf 10200875032) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 29140480991253) (lf 9371765740242601426990) (lf 29140480991253) (lf 29140480991253)) (node (lf 729159) (lf 7674692301558441803812) (lf 729159) (lf 729159)) (lf 16980599029)) (node (node (lf 5435957257) (lf 17046683688) (lf 5435957257) (lf 5435957257)) (node (lf 94905178124557991190806554) (lf 1004406080392364044) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 794719) (lf 1153035865762168882) (lf 794719) (lf 794719)) (lf 3195173)) (node (node (lf 6509813785) (lf 116561118134336) (lf 6509813785) (lf 6509813785)) (node (lf 140750441922748) (lf 127558314950704) (lf 140750441922748) (lf 140750441922748)) (lf 132506789388489) (lf 3375457)) (node (node (lf 1053937981793255562) (lf 819742000042917918) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 12249052440094493458444) (lf 936823494652854280) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 132507192074449) (lf 13691543628)))) (node (node (node (node (lf 1204363) (lf 100067102187574) (lf 1204363) (lf 1204363)) (node (lf 61026184060943) (lf 1144009971319816232) (lf 61026184060943) (lf 61026184060943)) (node (lf 1712209) (lf 1153024868095590412) (lf 1712209) (lf 1712209)) (lf 112434676543674628493180980)) (node (node (lf 11476885643) (lf 94568201322520) (lf 11476885643) (lf 11476885643)) (node (lf 16443154581) (lf 1144019866924613690) (lf 16443154581) (lf 16443154581)) (node (lf 9076798002143725928598) (lf 7010564480006927826982) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 140204578889919)) (node (node (lf 117108257235091) (lf 112161863598126) (lf 117108257235091) (lf 117108257235091)) (node (lf 35738356244511) (lf 1004392886789505044) (lf 35738356244511) (lf 35738356244511)) (node (lf 1925351) (lf 1153055657777070142) (lf 1925351) (lf 1925351)) (lf 3162419)) (node (node (lf 10773132748219717271556) (lf 139651667968076) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 15503794375) (lf 1099000917242314812) (lf 15503794375) (lf 15503794375)) (lf 16980467885) (lf 3408249))) (node (node (node (lf 9463472261) (lf 9664151568) (lf 9463472261) (lf 9463472261)) (node (lf 1071961176664260774) (lf 810743601981456430) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 132505178595473) (lf 6936714443421567451156) (lf 132505178595473) (lf 132505178595473)) (lf 8121147447)) (node (node (lf 918813498284261508) (lf 95668115193886) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16577388723) (lf 116556286394452) (lf 16577388723) (lf 16577388723)) (node (lf 680011) (lf 8781496949281563050026) (lf 680011) (lf 680011)) (lf 141304157569216)) (node (node (lf 10671546515) (lf 16107601972) (lf 10671546515) (lf 10671546515)) (node (lf 69823216672799) (lf 140751649669156) (lf 69823216672799) (lf 69823216672799)) (lf 1908965) (lf 3162431)) (node (node (lf 88859811084653856798556166) (lf 1966200) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 110514274869385) (lf 140752455336016) (lf 110514274869385) (lf 110514274869385)) (lf 69826438291535) (lf 3408255))) (node (node (node (lf 10134560903) (lf 927820693310341136) (lf 10134560903) (lf 10134560903)) (node (lf 32439284424723) (lf 113261241024570) (lf 32439284424723) (lf 32439284424723)) (node (lf 64327135043605) (lf 1153012775078117412) (lf 64327135043605) (lf 64327135043605)) (lf 8523833403)) (node (node (lf 44531361898509) (lf 12080021544) (lf 44531361898509) (lf 44531361898509)) (node (lf 12886392984) (lf 1044957718224109576) (lf 12886392984) (lf 12886392984)) (node (lf 2056347) (lf 1044942872669356080) (lf 2056347) (lf 2056347)) (lf 3293455)) (node (node (lf 10671579275) (lf 13422362682) (lf 10671579275) (lf 10671579275)) (node (lf 1144019871287591070) (lf 1044957720505810986) (lf 1144019871287591070) (lf 1144019871287591070)) (lf 16577798375) (lf 3457359)) (node (node (lf 57727112224777) (lf 6715398556030482104350) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 738665108900970504) (lf 1663051) (lf 1663051)) (lf 131407143362735) (lf 11678277678))) (node (node (node (lf 84122371432581) (lf 100065759117336) (lf 84122371432581) (lf 84122371432581)) (node (lf 64325524299813) (lf 7822284274044454305838) (lf 64325524299813) (lf 64325524299813)) (node (lf 581655) (lf 1153024869706203172) (lf 581655) (lf 581655)) (lf 17249050813)) (node (node (lf 9731932296) (lf 1409082) (lf 9731932296) (lf 9731932296)) (node (lf 68723570860085) (lf 1004417075508805644) (lf 68723570860085) (lf 68723570860085)) (node (lf 1827023) (lf 8781505966376422457404) (lf 1827023) (lf 1827023)) (lf 3326245)) (node (node (lf 4362280977) (lf 138551351017536) (lf 4362280977) (lf 4362280977)) (node (lf 1663171) (lf 17181696048) (lf 1663171) (lf 1663171)) (lf 128108541542600) (lf 3490145)) (node (node (lf 12684992683) (lf 86867861520414) (lf 12684992683) (lf 12684992683)) (node (lf 114912724033677) (lf 7010609499510527197192) (lf 114912724033677) (lf 114912724033677)) (lf 141303419314385) (lf 14228414548))))))
set_option maxRecDepth 524288 in
private def p25317 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x300c0e6803905d21bd437c87ab0f361c2c36b82eb17e2026c6d342eb80122f8c0c481eb1b46161c1728d91182104ae0cb820b0256005c00f81cd0a4209b2095c20b032e04ac0e6801904da2f5c29382111b4104ae105851f0ace07dc608821317e101765fb8beb00ba085c5eb405d832e00245f1818915b22b7402e87ab0dea0ba4601828705d6068c015803d007200d46068bdb17a20dec087812b025a054c0a68467072e1464307860d0132127c01483a107260fec270816104ca0ae40b74397821e09ae0cb826a85d70a1c0048be30a76304c30585330d0618c2174c00917c60be40d28c13032e182c6cf828d00122f8c0c48ad915ba151c148819f0346353c29e85371a56303460782bf06f6013c2348d4707290a462a3800917c600ac01e8039006a30345ed8bd106f611a420141a5831214ec13f81a080bb2fac12c819700122f8c0c487010e160e5c0d2826f05160a1c1468bdb1806304c6d48bf105220bac17282e9181201743358c1508ba30442ad85871ad511761b98d770d3a1ae202ec00917c6062401c819f0df61e3c3cb853b15b62b5c28881eb0a1e144c2c581bd037e187430f805d0c7e117415a84c50e4e1ecc3b8451180122f8c29d8189000e02440df8bd10a22155c30f8c0f08be14fc606804b0d8d36a62c9800917c606245fb8039033e1be43cd86d71b4a369e5e8871f17ad369604d820103e91c7e04780dd014d0e5e380800917c60624154871f037506960cb81a504c90a46385870103d2079c2878007037d06960cb800917c6062400880270216044c0878bdb0072099c28c860f0c16304c29d8283034a1bec3c786e500122f8c141803915b22b7408d845b08be303414883969b4706240f34da183ee2fc26cfc28d057a04441344d9d8966127a6cdc53f0af536662f7857c9b2f1a0c31c4d9380ce072a6c6c04f1a7d362e137819300122f8c6018d4f04e209fc5fe8c130576182c69547878f361e1a6c1cc0306ea30526b6c18d05ca0d9c6b14d6b831a1c0438581bf000e07aa36ac7ad0da935463de879c8e771c3c3828d508d831b0400546e38dc61e6c39d4a2186ca0b6a3ccc18b041606fc38fc05b17ad1b86343867901311b260728bd68d8f116c22f8c0d0d870dec201c405072d0fe6371879b0dad0a4620183f909c100262a58291182635ac00881910012180c3028bfd051209aa004cd6b009a2f6c1488c1300a2303422f8203180600ac0078d6d001206a41448bfd031e043408d86e10d861c7c13182e71b062fc2004c20318060a446098d6b002200ac0248bd100a230340268bdb00123054335845f1ada2fdc0c881af03f62fc4510818d1b161b2460486c717fa0434173811b04c61b8436cc7ab0e3d1b261b382e506051b1e60a837305720b62004c45f0a7235b45fb819100120c141b38c090d8e1b2c0868bfd05120ae413246c78322180c3028bfd05120ae4134400988be1cec39e86c70d921b8c36c811b00123632365c61f02361b2c3cc4d6b9b262f6c1018c030522304c6b681910a9606c40d981fb05122fc45108bfd031a0b9c302810d04c635ac390879b0e1d36560af81689b27064414d854b0365364611d8c089b1f158c2bd4d8d81e2029a6c5c091031a1ce439e86c30d921c2c36c81eb015e16142c383ed182217c42da4d8986f60e5a6c3c067093d080e14a854b0322080c0d74d858f5a1c624e8c1c5038e005c28f81f685230a440fd854f032227426c1c1910b2607d2148c54f03220a444e8c29d035d0a465f8854f0322080c60189d105ce2ff41488d53002206ca4e8c29d13a128865f88bf704222f5a4e8cbf10a9e35b40c881b3001a27446c18a2093a32fc45fb81910416274410981c90ace30426c1c20517a2080c601802b012206346b68bf71ad6358c385824d0d86360636980a69aff06442a581ae9afb1eac3804d7b8322152c0fd81ae9adb09bc0c8854b035e06cc101804d18062f6c1408273182635b45fe4d79832201442a881b29aef17c460a47058d8e1c126bac36d04a135ce2c7859109c135c61288d6f8e021eac38b4d6d8c1618c433d8c149ad735a41028bd09ad302440f34d678e0635963d6870c9ac7024418181e71abe1ce26b0cd5f0da51b9e1bd80510aa20e4a365c6cb0dcd357e3d5870a9abb1dd436d4d5b8dae1d3e3cd874e9ab3064402885510361355e3cd86f89aab165c05081f49aa7182c1354d51831a016c11181be9a9f2f8c601827d17b531466a78c5110de10844384d4f90da2abc2128ab298a310bc2148ab898833144620828118f1314613f828318a1353602c8557037d21560b288549a97159c2c685ec94231e843d187468b07160c50349d197d62fdc1068bf08b0727442b88a108b03160c28a858097cb075c0e78be49a9313fc69c4d45846e35126a3c3c7077a127a6a2c5950bcd2dc65b98b71093d2be657c8afb093d350e2808361166d3506699817107bb057c01443d787ba121c1eb4d3f86f611a42a683969a7b1de43b2c7b30ec90fd61f083f48d3f140424f869f09c134ee27f839d07c610d420b4d39873a106a2f5c59503ed17a62f5851f0bd134de04f81f49a6b15542c385c49a6704fc0ae81708b3b1674698c5ad0a6134be2cf85af0a6134b612d82b4813b12c43294099813202742704227831a089c17281e89a57043c1344d298312068a693c047017d) (q (ReplayFast.packedGroup 6 0xa26d7c5d70d7d36b63d9879e9b57197430b8da985fe19c26d3c6491ad714043588d6a9b4b114430a84629b471d943cf4da180fe01e40144d9f8c32194a6ccc63d0d91365e15a8d9385e61c9c398c7b30e61364632d873c8e4b1ef439245db8bb6360a6c5c6531aa335443924d858ea21e726c1c6430c8e14c2237c4b508dd1d2e3a6874a9aef1f0c3afc7950ebd35ae33086a69a9f18ac27886889a7f185c3294d2d8c7e34b2695c12708dd305604c8028982710fc20d4c1188fa0eea0d7c545035d303e281834702dd1bc63a686f0981b137c3444c0984fe31ca5fec2b50e531e8c39446e98f461ba2286c50d0f752fde2ea8414852314041a782910d4d2fc633486670a612fae22b86670c212f8e1148cd497af114c5eb4bdb8732127a5ebc4ef08dd2f46229846e95bb0e242354adb88a611aa3bfc7810efd043e087826495b314041ab85d70d552b5e2ae853f1b3117762ed85dd0a61216e32e82fd0ce1215612d8cea8f33172c2e885308e5b1d3439647978b2607ca3b3c7770ea31ef43dd473f89f61904193868e8e7b13ec320833f0d1d1c361ce83da8e031ecc3d846f98ece19c43d187b48ddf096c17946db8f461d9a364c4fb0cb60d0c34786c58f621ecc3df467d8aba1a9230fc7810ddd14463bf87810f4d14363de87428687196c338416b82be05aa0d1c03d03450976277838908d908e62b58569093d067632486a68157064c2b58d9280bb064c16c82c9093e15ac288400980121b245fb400997ee02ac604836b0011002e36c86f480132f5c5fb80ab1812082c02e8bfd00122f8c0c4800b17d60aac0e7805b049e35bc0dd400b833a2fdc055805d17fa00245f1818915ba305411c879b0df2002c137827704f2362c5ed8c130cfa0c5c606853d007a068c0ee82d9181e070412e43178a9a11a431c425d8a820b642bd8631059217d430486ad0d7508e65fb820b0e360952005c00b17ee01745fe800917c6062437c87210e7a07746078563047215042fc857a8473304c29d8605034e0014131419d97ee00245f1819d04721c6c38b879b0f561be439f873d039e07745f58c0f0ac6064c00580ab1812082c56e810702ca0d0c15481cb00ca05bc42b423997ee082c12a419d80ba2ff40048be304e2360a005c0ab001606740818bf700122f8c5e88bd701ba08e40ee8c0f0ac60972175c5431a8e15fa148c4df02e109765eb8c0900ba2ff41768bf1032a0b8c6018add0b2607fc69b81f5002e072c163817110a908e65fb80ab181201745fe82ed17e22f5c0ce8bd101ba040c1718c0303fe216a0fec71904a506760558c0900ba2ff41768bf103370654386400b97ae2fdc0048be317d6073c02e8bfd0156302415582e318060bb45f8820b0312016c12281bb0b2a1c0438187ab0f5a1bd4362873d04ba066c5e88035011e068c286800a8337065404d81fd03e902ae0cd80ab17e1066e11c800917c608d45fb81cf17d502ae11c800917c60624055879b0e1e2fdc0e78beb0476187a055c0ab0e421be411c800917c62fdc0e78beb00ba2ff40048be303122b6456e819b182609e430281a7000a00f401c803504c630345ed8bd105ce10146018371052e081c18b419b858200245f181890522069c1378d8b06e20b62055c721047201745fe800917c60624285853b0336304c0558bdb021a098413182a905ce300c1b8829905b102ae0048be30a76304c29e8c0d04720674284820b0312013c69f83ed080a2f4404881eb0e221dd436d80ab17ee03745eb423980ba2ff40048be3031208e45f5823504762fc46088bd708ba1c3c3cd86f90e7a09bc13b827904e22f6c6098c0305d614cc29e8c0d08d2365a175c05d17fa00245f1873d04f2304c0c48291034508e611c82eb180508e602e8bfd00122f8c138823885d701745fe800917c608e4137827918261a0c1b88310847308e45f8800917c6088c5eb4239847230442ad87990e021eac37a805d17fa00245f1873d04de09e41388c1318060dc40ff82ea8e7b00245f18189033e0684015803d007200d429d8c0d17b62f4460984051a7d1c362c98da48e17361437b46e18d06151c2dd40c7813e1382061c0c3001e031a363c54d0c61187e6088bd708bb161c114809303d5088e02d82230312187c0df85070a1e068422e85128c3f062438087030f561eb437a870d03421424289461d8f1e1cf2289c093044607aa288c06703910c5e02380c50dc20c5a22ecd5f0de9100e3ba875087f735f437a43978a3e15ea175c683062d0ba62af853084db0e84014405d832e00245f1818915b22b745fb805d039e07745f58c0f0576158c0e5801900ca0994136826f05160a3428c860d17b6304c01c853b034e1bf42bf87750756351c3a88c0d06f2117c1c3412b8422024c6d1405d80ba0aec0cb812b05d214840e342e9832e0aec1368019038904ae5fb805d057604ac0cb8397080600641328bd7050e300c17486f50f561c2c1758bf1046a0fec604439797ee017415d812b032e00245f181890a42158c1338c0f072e09bc143853717e2068460186f50f561c2c5eb82eb81260baa201c05d0576065c0e542278b0e089a1cbcbf700ba0e5c15d812b046a302420183fb1805100e0cb828704ce149c0ff81f487f70ba41b386f71b0a09421cbc2bb0256065c0048be3002e007c046826504da0a2c143852117b6) (ReplayFast.packedGroup 6 0x68a604ce631ce230246774e7184ea09e463f4e63990e398c68c49ff8c821eee3dd8504915f152c738486993fe22bc0b988689ce308140da4e6f8a0614041b14e6d894618642748e209cd7128c27486190c7e3882734c6171bf3196c6fc868e973f194c288c5110a092a7631e863f15392e2e049821103cd2e065c58b9f166a09e45c04b8b9cd22e2c13f8b329cd309d41388b3c9ccf08043cb4e6596822e9c1388b8e9cc709c467c472d8e5a1f1a730c4a30c2a13ac710409d813a36166c28dd69b5b36b46d54e5f9bae0ccc099825b1cbb19045fe4e5b8c7e375c199825b17fb2ff43e04d659aca1c6272cc39d08760f6a72bc5d70d5539562eb86a88f771eec3bb4e538c2a194a0f9c595046e07ca728c65f066e1a3a21bc4370831393e2ea84149c9b186c6d44e4b8a8e16342984da98cba36a2724cd5b06f1391e1a48bf10d4d1d4e3a986fe9c8b2f4456d81251c8715241c94e418752127a71fc65d0edd38f63b687a69c771484318473785e61cdc3dc46098c1218c271cc5a70b460e4a71bc39d082937be2d18dee9c6b0f843b74e33891212740ab4e318736303a717c5711ba138063208e009c5b15446c4477d8ebe1df2715c423181d38a62c685b89c4f0e043098ada9c4b126420e4e2386aa05c2710cda308c5387e02583929c2b38543e14d77881e35dc3464e1d893a05c2706c43b1c19386e32483550d59386624086529c2f14c41f385cd082938563af84129c27360c3524e118cbe383e31e868e9c1b0e7420b4e0b87ca101a704c39b082134f669e84608cf319e42704e078e4a34b26f1c4e30c32378a702c13f0051380e31e8e018cb61a3a31cc54d072518ce31c85190c651c2e694870b04ad379e1f084109bc7141469e84629b8b04fc08a400b8016063a6b6c6490d4d35a62a183929ac716540fa4d4d80a215440da4d438cc21a9a6a0c6610d49304e6f886a4981f0f842074bf7809e0e4a5f2c6fd1aba02c24e8c39d07a51ef6020804508d905160a287b380c6127a3d6c4e71bc51eae0a18c0e8f4706346b147a18a0635023cdc4b71bcd1e563208dc48f27083c6b6478f8a06350a3c6c43b17ed1e2e27f8c12834714f40d14781832a2742289c18b0a251d360ea8be4870b07646a64261831a35a20ddc18b0375063e0c7826084c7063c13141bf831606fa0dec18b037907ae0c681ea83cf06340f341e9831a07a21bcc37907090e1e1bc8386834306240d041a78312069a208c4f90821118e228846288c31144230450589ee1412347c4fb0d1d059e27e81668d2313ec348468d89f61a32207c4f9081d104e27c8412833f06240cf47378e9a1cda262c78109891db63c0876c8d9f1e6c36746f78f5a1bda384c7950e11120e3d184828eeb1e8c3d047238f461c8a3b5c7b30ed51d663d987588edf1ef43b7472f8f7a1cba3a0c7410f251dce3a0878a8ea71d043a946df8eea1b7a368c7750da11b963c786e48d831eac36047718f561e3236ec7ab0db913163b984c48edf1dbc262476b8ee21312241c76b09051db63b68482857b0a343058111057a09a256ec4b309de2b726ffc13902e11a4e27d8692813b18fc04e446b89e211aa33ec5010cf9377625b8ddc9a7310ec69c4dbf8cc236fa0b5c50302d5043e0cb810e88bb063422e4d53832e354a6a2c5671a8917ae0ca85ea836b06440da41b3832206ca1c8c37b07210e561bd83948c23115c3084d37832a34da08ac459022906c60c881b0835b06440d641cb8326072a0e6c193039907260c981c8838f064c0e341c583260712239c45308e511b6229846c88e3114c23843eb86fe0faa1c9c37b0725105e27f841687530df41d441f7832a07da0f8c19503e107d60ca81f483e706540f9441989fe106220ac4ff0829106e27f841a883b13fc20e46ad8a021ab2352c5010d491aa628086a884d3065c1344265832e0992133c19704cd05be281816e82d3140c0b446a78a021a9a355c5010d55369e1a48da697d7190c5f54d55832a3552699c5031a6537f609b815682e3140c0b84dfb873e127a0b6c50302d937e66c286529bef14842bd4df589ce196c31e8de29be704cc15b446b88a6189c235467d8c8e19f26f8c6270c421e626f7c5991b0537b62af857e9b2b140c6ca4deb8a8a15f26f4c08507a9379e223808502ae126c1ed4de38952378a6f2c63f0ca5378e6d68670942328441b741af832206ba6f0c74b06dd1436286836e9bbf12b42b886548ccb199433185308eab1e8c3aa4ddd827202140ab4d398bb234e26edc66106ae36fa6ecc6550f3a1eee3de84fb0f761a3a390c79b0e41375e32f84fb066619043474dd58272140c083816900f201fc0ae83dc9b9f14046e74dd38a060e7421e84169ba318fc32a4d2b896a34aa0cec50306aa06726e7c5d50d4a12646094d398a0634e2533c57114cd01be03783bb87360eea695c62b1a5511be22984f108dd37360428447020d372e0ab813d05b12fde1ce8bf69b930f546e3c49b02ad1da63c087688eb71ef43ad4797832a1e5a6e2c33d1b7136fe2808dbe9b870adc39287429b8311ec23c82b695bb114c56e425d88a609726dfc6af0bae1aa2235c38b08d536f629180289b77091c0dc8c969a57114c2788d2a9b7306e415b4db78876352238ac7950e2936d62298d2a9b5b194c3d8cdad0f61368e6d186529b670f8c2704db1823e))) (q (ReplayFast.packedGroup 6 0x2d7407c82528a17035c05f429396b6117458a402b959a0f2c5af40058a7614dc29e850b0a1214cc137802b0006001401780391646084c0f5870f0e422b1c5ca8b29176e0a4c5c382e704c52b1e2028393158e36345e18c8b15c52b1e56383cb16552d8e0c4871b0e2e355c6af81a3033e068400180390a66142429d82011646084c0f54b2396b62c8c5b1840508d239ca57bc1a51dee09bc57b8afd1aea1c6c6ab8ae9833e2ba40d04b0586ca1af257ec21f15cd2ba629d8b050a6e2c0429e8afd005e00e45618f0715d128ae28086b6844f1404281835e834b089c77b826f15e62da45b78a2b16aa069437a8d5f1e263c447878b789e2313fc2808d4b1e213c4e7878b7904763c465a28223161d3c3e22e8b0e9e1b1404281835f1e170b3c7374f0995da2b9c02d81ba96e30cc453d4227844e28ae1008af2844f3bdc13784ff0a022bcc5b48b5505ca069437a8d5f044e2de451585e90be22dfa515c20b03ce024c58741a58312124c24a8497090a068c0cf81a516e200e45bd84051b1a2c924e5ca2b13960cb45174f0788d23b62782cd5703413c0e2ae84ff0a0216342f785e29e03140435d8b409dff156c0df4e798a02140c73c4ef79df63bda77ec5a10a613bde0fc850116823bd635d8a378b521af251ac2d11ded165627f85010b2a159c2f6486389fe14042ca855d0bd9218627f8a37084a28d242ec85d0b56218a42fc0730d9e1c6a42ec4ff10c2217c211885c83f33bdc77a81f91dfa0db416a88e483f32d540fc8af29dfb3bd414a8af703f22d5a77acef5052a081457b4ef79dfa3bdc4774efd8a0622ea77ac8e305ce3bd41b688e51df7140c47788bb02ee3be616a88769def05dc43b4ef585122d9a6b2cd65049d3bce01a819e9de3086c58d49d7866e0d044eb4481917a0ace43c817712150ac61598481056102a601b83791ab602a2777c02f1a513bb601a8d289dd70f143734ee98b0e084c1298d659aca07aa0f9c56706f606540f98665001e027c0508bdd09c13b9e02d85571adf085c1298d6f037d3b96048820d03d53b8e1a5816c9dc317043484edf8736109c2084ab395662abc2138ab89567108c2168ab29dbb16342da4ed98796150c02283949ad7129c21385049a63129c65cc4e70a0911de3e187c50ebe1dfc20784770a0932c625a807f024a055a645c0450a860f2c1c94be98b26152c0fd85b88d0b26e434288d497bf15c446d4bdd89e213cc6c44a6f832a064c0cb8d311972322c10a8cb093b327640ee81d703c22f724ecc9d903be074c5f449d993b22f7a533c8db14ce29ba0b2c165117d34de0e981d718c9319e2f78d9a98b7152c0d8486983a6075c633485782f622f2418c869106206040bb885685e30bc43588376817b004c05e4c5984f23162288c5110ca9275641f817b11890bc618588ff05e20c2c1848da713aa23f24ecc1d918b5275612d88fa8d0b05dc44845ad92ae25ac12d894085e335ac6d383090d623b0c18582f9091e127433086a90a0216b40f28d550b2a07d469b816b09c213c4342890f05e227545248a4b066233d2178c9d911fe23f40ad8e8706620bc2698cd31041e08846494d31998e083464f4cf181323ae405e4c6f95b604b22d6c6b11ad6191c32186610d5216b401080231a6237bc63745ad8d0e1ac433086a90b1a35ac24785010b5a31bc2ea85a307d63b6c2708ed902c131be18586b10cc21aa42c685b90a7e0c246bf8da71d86236c6378a550d061a1c6b5848906161ac433086a90b1a16e42a48adb1b4e0c247618ed9121e276447f833111f927664ec861919f131be6638c6f03ba33c22d6c6870d621984354858d1ad6191c321848f0a02169c2d68edb1db20584270837f07c634c42f3819304793b6e01280271b053b666b58ed7893a05ba023c04702590bc6393873105e13b567418d289da714741c94ed189ca1412767c34f07b93b36272842d0a0912fe25f84829d970134028846c9d93175421f86009d6f3adc3444ec782de137424d841c9d8b151c3184ec384ce183c30686a68f4334cc0a081710f42137475241418936050420b8ec187d200a275fc41b0832126c26e817084bb12cc12e4ebd89660f6a75dc6b3069e0dda75cc047009611b275bc6611bde304a1eecd3302de05b40a083dc9a3b170468e4eb59b061aaa457c049115d3ace32e86709d632fc42edc6a70bb61aa2757c43b0baa1802756c5730ee61bfa755c65f0f753aa6245849b07b13a9e22183d69d4b0e9420b489782ee2302418c89702f620c2751c17b105d3a8609a8e5a9d3f190415a47538ea60de274ec447021137160ae8dc49d37056c17f865d1d253a6619881351d0e056c395861f02cd3a5e32987b10ce934c62c68d3088270f842094e9589b61aa2702c1411c093a4e12d83311b263a1a748c63f0c7a256a747c48909160a4271ece3d0ca93a361a786a69d170d2c0b74e87826a3a1a744c3eb09c13a1e1988d2c9d0b139c6d64d238c7e3982641cd2319ee09e46414e839aae1b5a740c3e10eb6104a6d6c6171b5939fe30b8e7d85fe37d273dc5210c6906d62a781b49cf339dc4efc9df14eb0d0419b89f293bf277c19c8a749cef39d4199833f13c139d619d832f067a2802459c4a9116539ce0278d889ce31ca43e08dd69167128c25888b29cc715842af849e957f138c23148b5916a12ac55f418d831a) (q (ReplayFast.packedGroup 6 0x2b1458c8563059e071a562c1e1158a0b3c3874a8195aa07845d6436786ce08541284a7b8a0229de35d8b7e844b29dc04ac095044929de280850304a227f41a08a9e93d327845a28acf03a22cc24f0c9e1039e075456449e19596076c59748a3825619ac28086bb163908ae0be8924844b1404281822514f60cb44f042258a02140c18f832113d104ae786812b044a08ac4518b6e84573c3409582250456228e51a866b0a020b3c35d88a2946b14042818e7913d22dc453b422b9e1a19ac002822b1696075c5d68bb50bf228aa115cf0d02562d64112866b04562ebc22e87130e822ed451585f90bfa2eb45d58595881634d2115c4ff0a02352a112c225043608445ac422596de08945aa412b9e1a28d4095859504562d2c10d8b44845708ac10b8b6e946b28d433585010d760b5454041658a060592540c503124a29e643d8177117d28d6786800503f6272c0958a3511470b3c16888a30a0629e44f1c9e3150205dc4524a7985fa2e9a451c50314f227840ba88a2956f2d4c5bf8ab1839e2d02541cb3516d2073c5a44a3d80c2072251cc1c7038a158c0308ade946b2dfc519cb41039e076c5a98ae50e1f01840e242238e1e088a50ec2e70f45274e03085630391272e27f85011e06352c430c86113962cbc0ee8b4c9397075c0e78b3890c32cc45bb81d316892176597821916751dce27f8501147a28742e08a38800b3bec00241a586d20dac5b4412b8ee604ac10e81a4825704ac5b7477396362ebc10d8b78800b001447247578a06231a2aac8d1030a20ca165c17902fa212a002c005059628d42aa45ed8a060ca445d42cb8596170e5b7836d172515661968327064227ca2aac5010a060d72299c01d0a610e166ae80a6865305f447742cb8a02140c4e585010a060b2c4e6833914650b2e2808503063e0c844e94293867e0ccc4fe42518a02140c53c89e306722a0a002c295000a0c341838f0083f3016477f41e986622a7a0d2c231161d04ae10f8b1280570cd419b8a04800b0014015812b012209bc77986fd1aba00d405380db161d04ae0ff8b54805709bc0028ef30dee1c64183802b0a02140c0ff80f102562d84129820b043a0d7c5ac412b84a613fc280850304160d7c6a58b59042a2d0a015c26f000a3bcc37b871902560694107802a834b024477986f70e3203c477484ff0a022ebc129820b041a352c5a5412b800a09bc77986f70e320c1c280850306be082c015c0f104a500161378ef7000a0c1c1038af315d21bd437b8d7d0e32069457781e915f604ac57e802b160507a6280850306be0d74105823505523c220d2caf30926125428084970a0612140d28af906be082c128825302f2061446841a5841e04ae1b58250812b1404281832b06520c74500402b8a02140c105859506be2bb410a8afa800b3bdc13784ff0a020694002802b005e067c37a86ff0dee35f46af87730e3202540f48b030b263c0c58085370526082c2f485ed0be6154c0958afe83d30694002802b04de3bdc017819f0dea35f437b87191abe080404a412b876a15ca04bc5010d7902560c48555012e04ac04a8f0304a6038c58c8385161502562808503173a2d3c02c81bb037e0aa428781e905ca02545d7412b8a02140c0fc8b9d1636038c095824f05ce0b941b28b89175e0b2c1ae41f989fe14042c685670bc617cc299409789fe14045ab8b611e062d7c1c28b431a9608ec5ac8b0d06ce038c127402b800a069477b81f904de025c104802b0aab082c27f85010446352c2aa8b0d041a2c2a2aac211042e2d0a111cb6104222c6a015c02b16c22e745708b1b0126088c06b836d049e359438d85091e09088e58d8223169e00fc28085030aaa2f0429b81a10dea1bdc6af871902560b9c1728b89175e0b2c04a455580c202241e78bbd01d22172015cf0300562d7c58c8f03173613fc2808223169a352c11d8555175a1c5c1728d5f025500ae27f85010a6e068437a8d5f00562b345698ac5044604ac56582e51a9608ec56a402b8ab214dc0d086f70e3200ac128455989fe10042f980fd089900ae29b81a10dee1c6401545558b1a13fc28085670bc617cc128802b8056094a04bc005034a3bdc137820116063c0c580853703421bd46be809705270a4c5768429846e1652149c557037e016c573409789fe14041058d4b15da085c573400595ee0804002409586ba0d94128402b86da2c440748b98800b09bc77b81a515ee2d8c38780050dea1bf46af877108061b440158293007a025404b870f085214ce12980e301f22c5a27ac58703d510a62998558812f01ac27f8493090a0eac1ea83d9080217ec22680d7049e01cc02b836d16210256149803d0a7a2d8c04b83ab0aaa025204bc09706f2025c38784ff04a6035c2ac84f5085210cc55e85ab156d156627f84010895025e38784ff07da094c06b844b012e13d65ae845d162d025e27f8431084a10bc558409585260eac1c3837908a213a41f6870f15c6161c22e81e903d6025c04a84f504a621841fb87570eb61dbc32f85c70b8615642084ae3959a2d7c1e78b5d04a62186218886080570014137804b080a15241c983ab0aaa00aa002c26f033e00140d0402b8e1e15240258405072600ac2c386f51abe07ac04680bf0a67035c129402b96be14cc01545558a6e155475681a0958f15542b9470f8426087c58645338786) (ReplayFast.packedGroup 6 0x464167800b000a01040cc82e503f61b2a0d3c7cf0faa05dc4034199833219ac08c82cf0082002c1b985c31455066608c82d5034e0664115c6b51395069e01c812b098e134c344819982320b543c74041800a04640208373034e0b3c03081cb03320b9414d80a38326002c26a84d1092e06a41448205022a028c4f141a7800a2f140eb8b528333002c002823503f62182020c19902320b3c005800509aa125c0d381d7052a010459b822b16950a5608c82cf0256002c26a8497166a2d24115c19103520a2414d8061022a072c11581ed13c5010608c82cf00160104100822b0479042e2b381ca8083001401c8199034e075c08c82cf06ca04ac005820b052a06540f681fb10c22bac03081cb1612148c06e82550e361c6439086d500820a2c2fa80330e3d010659e826f054e2ccc020860505c600a40858262852b0464167800b04de08ac5768793168508ae03081cb0ace090a0d3c12b04de2ce45cd8bad03f6081414a419980720464167800b000a09bc115819910c201840e5856703ba2f0c29d82e506e60c1458080351632069c741871e860b0804121422b800a0464167819904560dcc172422b82320b3c095800b05aa0ddc2e189ca80730464167812b000a0a7401c8b6915062cd404a822a80730a7401c8361060917d658f81cf03ba2c8404a8b2a86c30a7c24b84d5051a045414e811905aa0b3c095800b000a131c242837306c21ad42e188610326018443181cb04121454290852303da18bc3de80288b8702542fa824486c319ec515430582320b3c00282e59682073c0ee8b53012a2f1201cc29f051a0a7408c82d5059e0d941378b67164a2b2c28182e3007202545a282ab115227cc0bb8a9480732cc401c8b770a6e069c37d861d06050a565af8793160109460bb882e834b17e46cd416585ca1e8c1028af28233069409580050dca046414d829f0a020a5435d85010a062ed45a0835d0582059208cc6e5034a04ac280850302320a5435d8bb506ba0b441b0825082330a7437281a502560014502866b02320b7c128836d0b860b045414119851a0a74095826f0a02140c0a382d106ba2e4c5938b37170a043401c836d02321b8c1824a058dca069400285010a061aec50282d106ba2ed2502c5010d760b7c50282c11769281628086bb1562140435d8b528dcb069409580050a02140c5b48b6f06ba0b0415c8b4516ce281414e829f10c22cc459281d1021a2b3c53b803904de140c335862b1db22dcc29e81a70df61b9430e8119060a060c0ba88d0940b0a5453d49fd92f2279e0bb888293c7148c0e18028914f2cc456781df16ed218e01f8061010e072c0598dbc8d973c0c36582410ac6072a3abc493090a158c2fd83d50afd1b2e030824086c30db45d3422b83ba2e6a0d2c12b034a08aa14ac4d30a02131c113ca370d1104ae183830d0256089c115c5010eae260419c895c844f14041b58a7683d307a4502418f86722a4a095c12b052a140c280830706ba0c3400282c1031d089637a821d9abe11720c7c5010d762ada0b2c1cf16a504ae0958295166d04ae002826f052e0a1c14c8b27170a2ec401c8605021a14ec0d386f50db2063c1548b6f03ba073c0ed8bad16962b5404ac563007701840e5400b80760c1c002826f052a0a5c14382990016246c281822b117d002e281850106be04ac1548095166e2ec45938b850a7600e4302810d0016069a04ac503012a05941a0833713f905962808503140a0cd454f412b8a0614041af812b1cea39e404a8a9a82572cdc5d88b27170a14ec01c8605021a069c37a86d9031e06e45a5822d0f022ebc5ac8229162500ee0028165044e00ec09581c7038a08742b180611cde2a02095c225053a0a2401d822702ca04ac00284d30a02140c26386cb06c20dcc16a86890f1d1b2e3658b4b03ae08641068bad175e218c5ac46cb8a02140c10a8e751cf22d245a382e3152d087610e822d1de1117e0bb888e8077089c1128165025600144f1826f098e1214144829d05362f444538a3516962ec45938b8503aa075c302810d15aa2eb476c8ba90076117c29c86ca914f140428188a693c7140428181c7038a158c030829d13c6229e1b084d3098e0b541b98689114d278e51a8a80844f0b3c11348a78a062a1c4f38177114d272e28188d310bb223c0bb89b68f1f140c1b3c89311ae05dc4dd422786ce089c160802b0b850d9e16882518a06220c463817712f1089e1128495092e0a2411382cc844b059400289cb044a2a0c12882cf05a20d9c0e7885d06da140c4f14367800a059412882cf044a1404281835f00562d2a128c00502ca08944e585010a060d9c0e78b4f04a20d843c7425182ca00141128367039e272c5a782510f1f2d2c10e8a3486cf00140b282251506272c42e8b2f06ce094451a8b3686cf0d9c3c7425186e628ca112c225038e07142b1806104a22ce44e9c1e1159109460ee81db1471089616782c100562cdc0ee81db175a274c56a416582ca140477a8b7e805714042818095044a00ac128416582ca2da4167812b000a13fc2808b790bd2272c1448b6716fe0dcc35a8b6f05c639e4551422d8ace071a0b2c005059e05945628b4516fe0dcc5b7822d146905965bf837316de08c40b24acb96de228e1b98b7e825704ac00288a3158a2b2c58582cf1e162c4c10a8a34959704ac5874ac5961e)))) (q (q (ReplayFast.packedGroup 6 0x2d6634486211a5d2c2e2ea8b0a96af14bc3184b558a2a38ea564c5230a5a19345644b4f9cc615e22f2c52306fa14a41bf85e48193032474c4b4d8a2a39ca5a5c4a31c412b9e32e8ae69693021474e4b4796822cb413b8b8e968b01447164b438b2607da59ec57116750e462a48390967718f432f83391bb1145e33e8d9a872f145c1cb4b3985362cd602681b29667192c3228d2e9663398c6cd4b2f838a071c032823896571adc1bb4b29814207da593c191032a0822592c3c31ad12c8e2518da49643152c0d94403807a14f41c384030dfa062258fcb151d892c6e1a48d6c963318fc31e8a28962f19243554b158a32149c2da4a0589fa2812516ce9b14592c4e1f084230b8211dc3494b1188463b4257fc6b315fd026e04d80c0961f153c0d94b0d8c7a39a2585c43f08312bfe2ea8afe9613176420c474d89fe0e743a64b0386922c06359837695ff068c75784db07ce15dc7094afd8952139430c8ae295ab2b543d74afb866e1eea57cc59b0a612bde30a8ae295e70ce47084aef88621eea576c34f02d92bae32d87ba95d30e742fa4ae78e0213b430a866c95c710b41c18d3d0a092b862a7863095bf106420e839d089d2b563a88e0295a710b43dd4ad188623b42436c42d10d92b3e1a682f0959b0ce47554a978f7a055a500c7b10ca12746192831f152d15662ac89d114012b2e18086170ce12b261be8455093d2b16549842313092b0e3e58185100d2ade4c5857111e12ac63ea817d100d2a8e05980b700512a7e25a811f1bf92a4e210842d13452a1e401817d0fa515561658554950717f42fd8ce4822b04dc08a4a8199be0db46834a7b827601a253bc43f020d28e61c185711a41173e6aa82430bb2173c1f546f9890e371a1d0c3a100d11b8e04286f90dc5274618f89d0946f19842eb86af0d4928d63b3865f05f6096c519c7bf0e620bca515c45109d21daa03bc7ff100200a203ac7e90fce00a2000c075000201da328c65108f2195a50ec79d0ea21d9a502c15b1c7d27ee31f8d8b1d0d27ce09d807d02ad1c8625684e90706186439049e38c92190c13449e189da0e0c39c49df86420c6c4ad49dd828627661a8816e93a713740b449d186360c844fd417f82fe272e0c1884a916b075c77348a982b63a4a453c4a91bc5228e0c989e285270c9c1494863827e05a2418c1db1ddd1e8e45988b48f27277c3458e768ba7138c2e9473f8cb61cfa3c7c55d18cd1e360a18e22834714043c641898312068a235c4b308d51d9e32f83211c1d0e9620d8419074a3b023abc6470c862fc43cc86a88e9b114c6ce47398c2a1c866d184608753109c1cd840e80c7018c1df83a88df3148c28d857f0cea15ea231c4a109d6185437c84628df70dec296851b096a11b456d81270c611b9631e8eaa8bcb179420e4675888e19d230ec9d90c3a1d3462e81db17d91b8e1bd837d096e0f6236cc80702f61f2a365c5a701891b0e280845506fa181632486048ceb0dec1be8085096e0f52337c43f06fe0df4727461d93b22fe463481d11931181609e849e8c07354474345f587d2105a2c7cedd0b6a163c35245d3894214122e1c43b13a114ce33784bb0ce9135628287670d2113462588d851ba1088e1118b5516f208a458744958096152436144858ba6173c29843fb866a27721b0c1771d450c1604d8e668607016c6b741218242229a172c013018901260248c5a852b151402481b084c7140c45e822b82fa242a0ddc563038d06ae43088da82cb077446d412b87f606ea08cc545008606c2051c6d10df9010636e80d0807305d445e400b82f625e2002c12b000a046416a803900820a7414680a313c204842b185410af6002c0d5812106ee05942ff810683572b4c0ed8b3482cb140c0d581db166e059459941ab8a062b4456a816585c620c2005c00500820a7401c80a313c2046416781210ac6072c00b800d0a8215ec095800b046a08242d585fb020e02fa051c041053e125c26a828d022a0a7401c8119059e0d94095800b000a09bc5678b31114e2d9c59281d10a822d144518563039600340c9810d16d22dbc17180a30516180c13186d90e720c0a051cf030485010601c81190256002c1b2820b000a09bc0518b69008206ac5b781fb02ca2d520d5c1190146228a020cacf1662229c0e88b4500822dfa051c039023204ac00580050456028c10489e1024208d40208376814708ac01c8119059e04ac005800509a612542638485032206a40d58289053618445e880a315a607540f08b491736158c17240a389aa131c115829b090a2f4424b8289022a12542698611035606a40c8803902320b3c005820b000a09bc14a828b01460b9627f8493090a072c00e85310b3616846cd8d8907b203fc2248c51001207845dd428b83de07b44f1828a852b0d940fd829503aa2b0c5668a1d15a10a565a18aed143a2d1a145c533039508ae01c8119059e00142698495098e121410289e1032604842b1853f039615ec006801d0eae166c2d585311b1218441458bd08243048456f81db167104860ee89d28083158c0d2403982320b5409580390082134c263878f04561a22020c03900822dec095811905aa0b3c00580050a02140c26384850cd62dfc1b98a2b16de17e42f883050d0a18540cc87bd15b62f441bd829b02422184104819300c207b4014419992a2259419989b48083) (q (ReplayFast.packedGroup 6 0xa1419489fb02c634ac51b8489093225c4042844707b60f5471985771ce528de1688a36973b34ac4bb4b89814a03fa5abc66117112c8e04c80c48eaf198435785a30ead11ce5e8847309661b9a3abc7570d4d2bde39882f49557109c5554a058a9236224fdc32913f91b6e4a88383129919f675089bc8c7311b431c8bd086530ca433e86db0ae212b40be89bd1676259a4f0c63d1bb119f60be89b702fa0a1436d857107561abc4f08967063e19f468d82d906a624941238ce48cfb1abc330867d0b4615fa4f0c28517f2058c5588a8705a237bc51b49d1861a242a029c4b7024a014a3b4c19703260b3236dcbf90c5a05f45ce466d894618644fd464f865a2742316c17d131107e60ea81f88c4b110c5e043ef8bb21e2a142c28512fe0a144bd83ef13c21894142862d12e21d944ae84a30c2a13ac336879f0ef2193c6b5897507c618f458589808cdb197427586518e0219b2316c76913c20a1431284a30c2a13ac04284b70c5a252409e82d102ae24cc08b8da50db61ed45d8462d8c2a18b2312c2850ed225dc69e83ef088a1894502828513c225244b8865112663a6c4ae465189ce12a4591879d0f4e1d443bf86511ad62f0c4ba462584ba04940938add18ba18942a08b56940b04f465882d107de111414289e10fde24cc47284e70c2e18944b885331aa21e7a312c4b509de114c12e8389010a2ef408f83d5092609b404c83e50c4919464a48d9113010ee61cd842107710fbe4f08651050a1da41f7897312ee28144a48615010a18b631f862c87df1da4328828512e60a14168893312ee0fbc4ae4a0589ce12a44bb8af712e11da65028285110519464f08bab050a1da44b989330ca225ea6a8c701176336a44ae46518c2e139c2548651129218fc6f28b9f0f3a10b4211875112e225d46c88bb11301194627384a90ca21e9c3bf8505085a37344b84651896a239409e8cb10c2e1fc43f784530ca2194c299856f0c7a25c44c08447010a1e6c28083db07ae2a7c1cf826d0716119c5f8809916912eae5d58d3d850a25ea19dc135067636e25d5ca05050a278444189730952139c1688b2312921e743d387510efe36442828981085a108c4b88bb112e92ea62a4854715b52de630b8de496470b4409388e5129237446a5856f0f3625c2573c0bb120128160bb89e093cf12c431f8e3c853f097414f8adc93c30a144bc4769850a279a3b2c57111c918b625b84e70952398439c8b9f022e0e0420f8dc887df114430b84e709520fba230cdab0ae228021f7cdab15ce1ebc3db8779140a1da428283ef08c118962218389080d0a165d58115859604545bc87bf0eca05d40be828502c62ac4543888d0c4a049c591462596f21f043ba88ef05a2254c6a58989096e02144f98157026e242c5d48447136d079625689e0822b2fe469e817d12a626f408a89ad094613ac30a8de50f3e1c0442d8966822b05f408a8997026a0c9431f8163150e2ac414284b5024e09744778bd7131218b43128d4b0f3a1c9415b81b9124a17744b382fd0cba079208ac115064a05f46a8836f1aab0bf44b34d5182fa058c2aa88ef0e8e1dd46a58989173b37344db411589da18fc0b1855502fa04544d684a313c2398439c8989022e0e0425b8085136e1be45c9c44707a904561b68163150e2ac42aa817d050a049c4778247121626dc49285d712ce12d409a83250c7e056c32e8b931b2e184c12c8bd1099e04540f2879d1a9626244f98b9c9a9712b471741e582b604d4392872f056e0bd40db81e5048134f65fc82d10509345655181049647045c59189ac99bf185442d4ca78a3600a2634c4450209319e2518e52817f3ae405f4053871a1ef475c8ecb00a5316e12388f0976b10847184285850a2ed2591c4eb16450a161428baa8a6715c4328428597f20a1430b817d0a662de462d87c10eea19442b782cb095a128c4d68997131231761c480851d4d14ce0be85331379316e1968b0c8a672ed40be89bb0a6605f44b38bed9d36254a1d6c3ad1c7914ce0be85330c660c0430b8365062226b44b38d1909d60c7c6d58d010f721a741a982c10e9634544928ca704320dba299cbf918a20c0430b828517da0b2c222817d11de14cc328856f0ae226241c4808507ad14ce3cf87010a6531460be89b697f305d40be888c97db05f44cb4bc387c62c2a5e0c0bb02112ef656e86098a8e182237fc7410dfd2eee2738b9f89522e7a5dbc5d716e11c8e23d8e18850b2ed4165817d02ea259c4dd888d063e0bf432e84ed0c2e2b2c3da87b90e461dd43a583290ca20dbc2b881dd0ade26dc4c48285022e1e6a363c46d0d8e2f425dac17d12792ec622385d51a912ebe46e824d10712dde23d8b76975705f44dd4ba9810a2a8c0844b9d95462d225cdc4231bcd063e19f818e96e70f845b94461894613a42304b998c9637ea5cac36f03ba19425c9c63f05fa216c3d787b50f721c943ba874b056e19440eb836e97131abc6e74a378cc21abc51b83590d4d2e1e31f8e96970b13b442d462999ea315c13b8c808c4718a431185308af319f42bc4b7b8b2e0faa5bcc32d1c052dde3ba8e1896e71094208426d86fa09b25acc66516b11b5636a86cc8caf1dd43aa86571c4e0eda5b8c64906a61ab25b4c64906a6395a5b3c6490d492d8e1f08a2a96c318543384b5f8c8e1ab25aec6a71b5e1ab25adc3531b7d) (ReplayFast.packedGroup 6 0x1554463427383f60462138c273151e2a4413f8271189909d641d893d02f62302139c27504e631f413d8c6c84e709cc1408c7084eb30f461f827518852a465478c4b04f2314a547c28304fa09dc6764a8d8c0e183415342c985920252051c031014601ca544c09308ba034436f871087ab12dc136802900fa0f52509c34f05e127ce21f8dd493db05740b440b5827605a2029c085096e13bc1c4825d0886014c1ea811f04da02d470548af86e20b6a0e8c1d103b63272312c625115e31141398c72915f09f41388c4e8c4b31fc62a827719dd0f6660383b31a1104b60068019025a27ca111c2d5152a284c0428625044627b46b680b711de1b8c54e8117151a0b4c5448a8f0c7e12dc096801907b211640a68a8f1cc22a4445785a91aa12a5650980850c4a265c6b6822313da1b8c54e811714260b4c54a4a9d810a12dc4f98157026e2a8a54aca9513722a7473689ac952b02dc76789b9169a2a547358aa0969b254c468866d13592d0e17f896a94f72d0c10443d983962d341ec4a1393da1b8c509813702762a8c5a489bf09520214312822313da1b8c509813b026e2a8c50b8109083e2d2409e85050ef61dd44d784a912aa172c16a893e942f138c272899487b302ac0e5856307b1284e04284b70446055c08b82d305aa373431289bf127e25544cc8e6b135d27e617f893e93db088c0428625096e14742928013004a362416a89ed025a055a4f6c085096e126c7548b930af5228e31f864e8447373411181910326149428e80850af618743eb42238dc6088a1d0c7ed0fd20cc43ea40a381460622111c085153e114c31284b71ada02dc0598aa304da27cc09d812705a635a44f6830b08d613c469e8d8d114616a410089f904460e824fcc9f91aa223724fccb2f038e14842b1826902422e0450b4223965e08b411148a3861602145518a09016e02cc1368dcd14f6228c33286890b3e080435883730bc6090a4f6c085153e35b455182d313e6049c6ba89ed13f2284c4a989bb127a3a6c4b34a139b9a359c4aa4511895214424fcc085142527b66ba8085153e35b455184b713e6049c05b80b304da04ec16984530c4a27e46b789ec9427107c0834a09887a041a4fcc2d3010a3a2c4f6c1071b9a107c4688a09142612a4768877b0eea27e45bc89ec9aeb37344df43a1827602141d04d6f8a062cbc53d4d6d810a03fa6b4cd79036615141ec4d67938218fc5dd8617127d359630b8bba9aa327a4598cb310c3934f604284b707aa0f64223857b0ac629ea0f3c1e71ace06f2545c63d0c7e2a2a68dc7b70efe174a678c7b50eea319a653c191194e06ca62eccdd195a075c0ea81cf1a36302c6408c2b808615140d946798d0e19e254bc4b5024a2a5a60dc60b04cd305605c81089827056c09a833102cd2cd633086af03390a961528b349787015c01680d900e52ef625a8db4846706e41194bb183ba3bb25d5c05b042e06fa5adc06101152ca632082b6964313e42728e348c6f114c22b863696270d94142433b8c7e0cea574c49b02d11306260816695cf04e40b74abf87660de2555c26504ce006429081cc8c9f12a474245598c9e156240dc34d10352aa62508abe93e712dc4f9486382ba218a2cbc59716510a2e0c9828a954f114c678442989e239120f9c42903e5050609f8140954b19247234a999c4a1aaa53fc3fd0c0129f659082088ce7196c3394a73983603b46154a3188b2115c13449fb95562a9a40dc6b31ca91b0e21e8ae88aef15dc36143418682380a3b2c4e71b551b0e2ba8530886f175421b46a589ce0d0a32bc4570c6919561f184188b9718646f2443787c610da274c4ff1b650e3e1c7846c886b0f8c21a8e3687df19241a486aa87bf1a242d1863486530e741f7428587be0a141948c6912f50f7e142832915cd0a16142832912f10e8e248813b18290e661d1849e850b0ca44b983df050a13a41948afd12ed0a16194897309521394274842d0a0a27ec194828507321dec3ba84b509e20eac25489491bca184c72243df86520f7c4994399865225cc272832913f613a41428399130218f421684a90a0a1dec3ba87650ca90e6627884b5027a114c28086490d86127c1cc865712e612a421684e50a0a172c3bd46578cc212d427883ab0ae2206c51886af182639122e5c4b50cad13a619489790b961a941948973065225ec4fd8085096e0ca44c084e912b9229e2728b1289d318f427284a9159a13a459d46a5865225c22e5c32912f20ca44fd85cb010a25c22e5c5cb065225ca2e5c3df0b960ca44bd45cb8b960aa416c45cb850a12a419485cb14fe252414286af095219844fd83290c922d6c3528b570b7a29f425b8dcb022e2a6427284a90846229c2828a730eee03347404a99865225d253ec4e514fa2eac5524a7f8d5e13943308a990c922d6c3528b5714fe16f45548bab819a108c209877d0a09172e14289fb0652058c4a48a9f096a13c422986af0cc2140432486c30d4a1a9c5ab85cb05721e6401081611d111e662d18df117d61e621efc32907be25e25cec571146f197c4f043df87be12b44fd8329145625cc2168ed10ef61dd46a588e494570b444a443df865225ec142832913f62e742518a37130218f41ef44e98ade108c72c897487bf2e7427e897105a225cc4bc895d129213a40ad865f159a375c21187bf12ea28ac1ef8e0c946f))) (q (q (ReplayFast.packedGroup 6 0x398a2e4c0810211171e2e3850f0b91290e2788ada947f169457c42a18e821c4a0d6c04d054206b2450c4e71a36393244fc12704b9207640e834b124d22760c0884891372fcc44cc0e517a9207640e834b1231207644c834b124a20741a3834b069e0b5418c892d0cbe226c49488390952383c3e2877f0b4e2b4448f489b922e375c3df8701125224ac3b28914913320741a58925105321ec0c088389043060443d481d903a0dc41a5892906962264495834b104221ec1a58899095220a431f83191136380c3e087750ca6184c273865b0f76107c4f0856f0e5230fc1b98133056e0ad4493892312322374300857103a6075c2c6891d19b231ac56e82e70a9616ec0fd8cb691370d2c1a7892c913320a4410834b069e0c641b98929095218fc49385a310f6246449688dd0266197c6eb89e10f8215c4394891d056e07640e981d70b5231ac5fd8081036120a61a3834b122d20861a58919069e0c641a5881d125a24a446e865f095227842b889271b9a247240ec34b12490ab6156881d069623e240ec2ad055223e43e8c5031dc63a2c3e884d902be122c24e80ab0a3e159c0fa82428fa33b8c11e824502be358a156c7d111b60aa410582ad1ace207441048278d662432410c1b9192e082c0b68c2302be08443cb8c8c903b0cbc47f42ad91b60ab418c834f103a226453081330f2a1ca43e08e011b5120761a789130632236c0dc82ad0c82375c3e08729056e04cc450820b11b606e432083191bae1f0439482b7025e36543cb82b1055a04cc12c8775069e0aa42818d4b1136227c6d48c3f113a114c2598b2f06e61d723e8c2ad11b61f4409988270c7e208c40e81b9147e0c641a782b7105239c44104a3f9046207446d81950326065c4108c9f0eba0dd46c94823832a064c1a5823c8ebb06e41978ca1192232b4173837119510ab65218dcd1b720b5446d81391d1628fc0dc890f0c7e290c1548503148a208c4108a4b14ba27cc6a584ad14be1e743d384f907361c9452382ad161a2984359834f1d1e1d72156c82105520c646cb82ad1ace29843b686b316a1291e41082a905620c646cb8d331ace298413286b31941291652281b9065e296412d8a4694b32934256873b14b22956359834f1ad1291e15887250f3a352c4814a458ae2299452e88a31499290e16a88db02723a2c6dc8a3f037219ac6ca87970552290c5228ddd021e291c6508c91062a32a417388fe948f04e47458a3f1b2a1e5c1b9837511fe364c64f4a458b02299c6478caf06e632ac1078c98948704e47458db90cd60aa40c98d67038e0714555837306e214545aa800d0362302452a4a3f948a290c52388a3147d36e64888a131b5336a44888db58b4e24326d9c4451ba936be6eb88fe9b53243c6d4890b11fa244c48284a913ba050c31e84e511f223fc32f83370a9e1eec483842d120636ae0b484dd1ba536a6485890d122623fc48284e5095218fc6eb865f06661f043dd8729084610b448389031ba60ca426e88f911b605a40dc812f056d2b4e2728ad294e31f0c3af8bb48f7b190431f8a70828b05143de80869b4b049c2384da386ae2b9a51ac32714692e1e3098bbc87eb128c30a8b86877310841dc806b07e906d676581b49b3b0f3c2274d9b9c9618026ccc1330f29365e19e833314852c5e0c08836957f05ec41b4aa580622afa2e8c349162e17445524d9383720cbc64682e71945327e0dc8c9e9b17060c43c4d85858208b26bec18312012b661a7881b15b235d626f8e1c9adf364c1584d6d838e08b43238d409ad305bc0b6849d09be3a326b3c1c7038a148c00683dc993f0cbc64f4d5b8a4215fa42ac31b10a9354627886611d6d16de29f85ef0b6d351e14382669a7b033c36f870687ff0ffc5924ced8a86387a63ec4b515b531c602f814f010d31b60228e4298a720ec30b885097131e3426f8e1a87eb2e241fa46918cbe1a42626c65f13fd312e6f08782988712a431e84c309721eea61fc4a9187b185431e8df898330f7475c87bd01fd2a6674a8a98976704e474546f18656229a2a7c4e508461bc2152c54f05492afe29a8abe972718f43494b778ae218f42884b5f838e08b45af4b4b8a7e16d250ac3570d5a136c26f841d093605c24f8c63d13e1283e27586151b3128363598b68822b19ac08a4233849208ca4f8c619169527ae50689ea84d7115c13547af827205a2399c65d0c2e0c0412d863f0e6612f45658dad0f5e11ec70347338c7e0bcc6cb8b770e6527be50689ee93d727ac4f84a0d941e285430d8a0c941f185c30c8a0e9703356c05740db81c2036c5e749eb8c2a27aa302c5010c092de60c9819504812d365e980eb18310e8e09b83a28abf157c6a385808a2f198428b45cd8b9a38da590c079010a053c720405d965e0b1c02e4aa18b82032c70a868c953b1d6c3a88c0f08fa1a3254ac34b06ed28ce2b884270a211d8632f833304b628cc6eb475d97662cbc656473786e20dd466e46f18b820f8423b8ee089830674241c4df0f19072627e875d0ec2120c37884c080cf019c0e446718cba1cdc3384a9183721d0c39282b0951f1ef431c4a37828605c239dc337146d17162118ed116421dda289c73b0a25156e2c08541057a0a34305857b1cc612cc31a455589160b1c05542818e821712055c0ab0396019424f427f8ab6073c181400b84fe0b2c005884084ff) (ReplayFast.packedGroup 6 0x5dc16e84df0f1a1f543e988d30cc21acc2e88b030b4a0c52173c66105ce224c26b82f689fb05dc46b44d79376198426f81770f1a235a18fc18110a10bde16e82e78cc225b40bc897f063e199c26f8659148e235c26b831906921a841a6826712b224ac4e2825b02b63a6474388a90e4e0be439882f70452084417344d782f219844bf84d709be291c46b831f0cb20b4c4e2896d12b222a417c837689af198426f817912fe291c46b831f0cce135c26685010d2a27144dd84a905a6271427e896d04ce256409a833104b619b431f8e87170626cc39584b50d8e05345ed876c863f19844a141798cc205e418f89429443288449e431f82f20c7c26f893d0f5e28860be88c0863f288426f878d02f2250408a88c082f30d940bc84df0f1a0b620bcc179063e2b64462431f863e05e4180866106ca0c44570869915f205f446a88a311860d4c51b88be95c30c7c0bc866106ca0c443338ae115f326e4571c11511a12b86180817d11aa185c3b28d010f6a1ee457087750e9622ec5ca8c7495b723140be8966864b36840ab431f89be0c943c6831f06ca12fa568c8ff063a23e218fc179063e2b4456cc11512d51b1e25a86c6863f0c7c568c4df064a1e340bc830106ca0dac568861711a92b46330831119ae19841888667099a18cc3188ae10a9a150422d84b50d8e05446698bf318ca333c1d981df08050c9618c8179060219841b283110cce137c133832515a221545108dff11852b46568832511892b4618c836509be05c409c82da864b0c9418f894682f3198453083650622199c4b6817904ce256418d825b19d61a6467746978e5e1d0a0bcc66102f22984330896d12560c741b28311146e1a5c34c8cff185e087c6664acd830a214251bcd0305821a846548d17045e30d20bcc66111ea0d4c0bc866109be25b45308365062228dc46b831f058f328c66681cf03ae075463a8cfd18562ffa0bcc3530cc20d9426f82c702e2235c0bc8285138905e633084df06a60b1c0b888d702f22142530c2fb12d9275e17e893084d7116413543fb93ae0fec5304ac9843e094a561cd5d01e202c2558c5a712092abe47e8913067e22f2555c043153b07ec0d84237846e28f22abc1d70aad2a262f8890c839b159c11d81cc89eb084c27a4a6785fa25a22abc557175528160228a0484af095c532c1830001086629f85fb1b1d07e610c81f88a8f0a642a342438582090a383c05701c601ca2a3c6830a8d18de38386df01a1151e2a3863694bf10cc557435f86b22d9c1af40ef805a03bc03942e98c8a0ba252ec97902ff05fc4468185105d1d4e1d7803c8aab12742aa473984522a2207bc4eb0e7100f601e875281d703dc0754a598d662b62504c07b141129562728a58949708ec6c245b78b1a16da2e6c2b91a8d0f9e1f385cc942b010c5ad45e58bca0052024c205009102860508b7a8cdf19bc00a473989461ce2214c4b5085127f62588d3e8b97128c2e5418f865a063a032ce6f039a01946c349e7827232c41ee487186e205ba3a9c53d0ea60622095c35b103a0d8a001c007000604ac6944817809612542028ebd1c850a3e14781131aa51ff64db87f9911e0604426427b84ee09ec643438f89de0e3a3facc5918891f8621188708fb31e5c0af816c8dd712dc041815681d703d40758c1c8dc734a42838baa8db30dc46994693850633a2346c8df037224ba25fc4bf17f227f225fc8c710ea060c468447d8a3237da23cc5e1142911de33086af0d510f4e1bd86130c2e18543f28a4510010726142800a802b00543f641a78b820cac34940778656283a013c42309ca11e423e85050efa303a011c4e507c211dc54e868d0eee11e42824015901e202c40386eb03921f3c03b87fd002a06043e5401d8c7a1b8a00ac7cf002a009c011801d034e18ec31f863d00ea205c1a486b30d4e137c3c68a4a834f12fc3fa86d90fc2069c22384a906f60054013837d004600744f389dd1d16295403a848b102e0ccc1e9856f13c11b661bd84bf0fea111c254837d034e295440b86e30e760cdc211856f0ff20f4c2d384b3102630f440044bf884e14442b887d8839301dc3fe86d90cea201c25487f50736109c0e488170c7a12fc3f086eb159a2ecc3ea46eb89ca139c52e44bf8c7a197c37185c1097235da0e4c6750fea12a400a80270046007416980750c7e07241d0c139069e05ba0e4c015004e008c00e80750a461f541d081c9019a1f842eb834d039609120e4c135073613e460981c90dd612fc76f46e38952197c57d46d98db201dc52a81390a060054291851b003a0b5416981b31592072c25b81550afe1b8a523c34f1bfd279e32f865d102e284c40946e38c3a1f62302ccf119bd01de03b860513ce1b8c3e749e7948e1fc2302cac30fe101de03b880a8a5304cc4f344118642283a03bc7f5100e18143fe87f1101e2ac42538b110eee1d443b388170eb62ed42de877b0eea1de438080150a52009c0118523003a2e2403a8de500ee204c6ed81f708221f8203bc61306f600540138023003a1d9430a81830fca01dc52287ce94bb1fe42d388128c0b1fe42d587dc88ab11541be84b50c0910460e6842107c20e6c5da8411045e087c1148c8894b312845714a4b82ee1f52173ccd505ce332236cc6d90fa9291e0c1880688db12d42364a45896a3692264c4d709a6127a263c4c70992)) (q (ReplayFast.packedGroup 6 0x4e443841098f5610fc0828107007e005e00d87e300ea1f3440a8e5f0fd500460c886250fc500360dd86b5042a00341bb80110bf606ac08482d314461b642d1857f0b520b546bf85a70632236c4f4801702c230240d741bb842a00442fd81ab02121b642d1857f0a4216a42d382d305aa09a200bc5a30b521a0433b80171cf506ae0088215001a1b642d1857f0ac214846f685a70d6a0b5403f8151029e055426384c90c720f7a008c5a9042a1ad416a8d7f002206ac6748c8702ca34920d5c0110d6a00342d4821505aa35fc36c82d30b4e236c1bb831902c206ac0d7ca53149e2934524842d09ca15c40d6c63f0a2106ae35a821505aa1b6400682d306ee0c642d385a91afe00440b088db1812186408782671882198c2b88a6282c3236c5358a5714b629a453684e518120ab4253842d04b2276c28281350eee1c9415a82b10f7a06e456788f8802316a410a82d51afe168c2d386d90d0219dc00885210c6a00640b0812111b5058600b80fe803312d40a88a8e802f12d42298eb91645004600886b5042a0b5400685a91afe17cc16981cd0209004633b86810b52085435a82d51afe16642d185a705a6180421f8015002206540fa80a10a62005c04f8457039606ac2704011802216a43358da90d6a004410a800d05a616a416a8d7f06ee0d8c12081cb00f2073407f40118d6a3b242cc8215001a1ad43378a1306ee14042d186810b4e1b6416a80111a82122424e848f093237bc76d802107d6058434f401185a60ddc00c81ad02a205540088a8f0cad06b62f9810680331a8c303864c80230554590400d801a0c2c35a821506e20b4c0a6815105e206b446d816f155e302c39b81db1901003610a82d30b4e1b6418582150d6a088416a8d7f00320b944e7800d0022236c0d781f106e20bc43ec8bb3027236540e28da10c39006618582150d6a0b546bf85a70db2236c0d781f103760dc4518826704ca1b2c17885210032007c08981cb18ba21841fd86790b9e23e20f8c30b0b4e166437086b508520e445278a51149a28e452b41bb8d6a085436c81af0616088416a8d7f0b320dc417886290fb22ecc09c8d33055a36540f886a1103e368411f41af85aa0c2c0d7837105e206ec47d87d904ce14646ad47d9955e18a20ddcbb30fb20ab40dd8a408db3373410ac5a904291b2e36c82648d431c3c07f423f821218742f9823f0d410046132801f00221b2a0e9c81707ad003600680170189073646d8a25144e33940e981df193a07345fd4a2783ba076c0e78c17039a32ba512cc8518d607840eb8be718be073607e806106ee07343004269939e09a250cc487091215b2459ccbf043e3092110c37f143108564598a1e8377082c0dd8215196e32741108cdc842b0854656820f1921085610682151985288e04a8106882b0df41bf84150029287e20684809437108c466466389e2198c310868894330df43f28014890b176400a848485cb008417249ff89f22d8a4e7c01f00220312459c8b30b520d1c24048b79116233c0bb89ac91671ad41bb830b1b4e19ac6d484808f471e8c46c47e5887e105a3d1c177112906d625a81b48f2f1e5c3c6c09f02d106d62788d4d036a290a39ace630afd1c9e07c80e314e51bb629f8b4e8d8f128462646a18d42286450d8333143d1a863508337065e28a2350ca25067a28ba334c8bb11de23cc0b1866b02fa05dc3348ef911c91a56477817d11c919a633488df11c6238445188f48cd3288c5138a3b145a273a05cc4dd099e02e421c8407008a0402333c61514a9196619389fe8ca3061441b45e9848e0dba2e8c53703be34a2299c973132e060c44344db8a0213fc2f444d78b662812161c2c3093d131600a85e71d62178a252c7a31166128425288b68907199c33485dd1d69103615688fc85db340c1768cee87df064c0ca823e85cf096c17342ed85da3302173c32f037235ba0bccaf70e4d04c6173813102f20fbc498888112ce25ac20682d3128d1036254861709ce19646f286510f3d0fbe0bc82e70cce137c24183ef04ce135c52385d1081a230c4ab817b0c2e1d9441e87b50eea23f4111894b0a662382206c4e709ee0bfc26d865904b6228c46a89bf02b60cc4179817b0e6a213c30f8c131616269c0668929069a175c6798b83081a13122e8c9b917da23422a0c17b1079135e1f782e7090604c4446887f114622421f7c1790262137c1a4878d09ae21d444786b3141a0fbc43d85d5066a22240668c3889af0b4c0bc448382f204c443e848302f2250449f88df09be04c443e8a470a82135c48a454182f21f8c3f2893d05ce18fc35986690cb213341a685d71cae3ad41bb848917520be449d86150f59135e4a088c106761c9413a88fb0f3a088c6a5893489070b4c497417982f2137c173895d126625f44bc88a312921e3418ac1c9118d0bde0bb88c282cf060441f413182620bdc49e4131862a120c17b82e70cce19844dc88d112ce04c474d895309ae2d54318854102ce26da209c1731095059e4b3815b100e200c33386b3141a0fbc49285bd0baa0cd44d180cd02ce1bb43af890b1b36107c20985ab132d135e24182f705ce259c4dc88d11d36254c1a48617136e1acc50683ef124a175419a89a3019a30da241c2f702f225e217bc14705ce05e426f82f712fa257449988a312921e3425f43158906051c16e42f7828e) (ReplayFast.packedGroup 6 0x344c654853f0ac615fa054c091006e03cc4d980a90da6344c6af897709ea345a4ebc6fd1aba1c7c61a49b381e6168c05849778aba37aa436cc1f005a33640768c7f03b614f476a80b081df001c077478983c20ecc29a8ac70f121b445e18c348de721b443740a9875e0fcc29a80a88c9b152470f45b5876a0ec46898ced1a11168e1f98c6d1a110d1620589a485eb16d45a5864c8437084466040d9811e036405341878f622b2a0bcc345111501964b3897702f230d44db8cd900ca27744a985cf137a375c3e1875f0f7e1cc454a865f1276265c16f80d71006201c0b181470f5e37344f9818702b226244d186f305ea2ed46af809309e901965d189250436084410f82171a06330468b8ca90b46159c245849d028601924bbccd91096039461a493b9276277c4b78327128d24ee4ae898106662522065c0cb12e90c8e49d832312320c6c48b493b92ba246c1978948915322a418e832b12dd22a648c832112591e4e1ec8d1286470c74191894686930a144be417991a205e449d433581d230d20bcc179066a23421a2c891112a1ccc4494335937226f44b3865f02b60ce45798d030f7e1f04398872905ea0cd41a28cd912a604d44548b29127a0b54477888d03ae134219ac9bd12ce0ce46818793124a336410682c1195105e64db8179001a2b3c425892519b209244774179936e26ec4b388d1137205e41a48a0d1a060cd4492417982b619744a983311a060d3449288ef19b20cec2cb81788f270d8c681879312de0cc44ad4597842230d2063c5930b2e031c0fb493b839226e245bc97d0c2a1bc2457c61514012276276867290e31ccc427482d9ac213d2415c1d518bd07260b181c88d971b2c53e40bf88a602fa40fc72d1b3120660658b729003198c1338cee8d5710ec355874c8fcb0d2c7638ee284ef332c13b8c6a8fb315c44f045e5844217923e8c5e911b502f601080bc8f7b030c2778aa6850f0a1c6e2478d999632841068cba8f17091c5088d4a8c0b28446f240238846008a20ac4eb0c090e964f589ee84d310541d2404784d2375200bc047002d1b861a586e08ebb13ac66f4733894630f22aac4910aa909a61be82688ba300bc2e846f98a6e2ec2378c19912ed049625a812487ff012c1ff43e788760f9a1fac4eb07e90e8e24b83a28dc327743e846d98326359a2cac2290b290a8e18d873285330a645de40bf813202fa12ec25d05462b72365cecb04111aae24c86451c2d1aa61ab84828d4708242cd81f6834f170453881a68a5b1a7c60c451b827a276227fcdc506490a3625a8127177a0c941468dc487cb158c4f4439989fe192c1cc43d587ca09741c48441023e0f521c7c3e1071d0c9609c8d95064909a628d852d04d1173e1ab85d70b9d176e3578d508907120c2ed438f88423822092c125071d0516229814488e32fac2cc438d871a11c22fac5f50021009e2e080270de11a8620b80148d3f064c0ca823c8d2f27b40084227899e137c11344858b7a06ba134c48506fe09a2340c15902d1019e24f823900cd19e609c8d9502d205746d080fe8cdf17546db46578b623bf2326c54907ad18c61ab8479002a0f7223cc3571dae11e2314c67f0d7d07d635581f50d5917ae6a0859f1b0517766138be31965173e3558d750d51168e3c685ea8b33178400a85dc8ac30214081444389b205a2214c4cf02d10fee26c805c842b10fc75f41f58cc21afa0ccc21503ea233c4b28429132a26c44d783fb1366284c169800d135a26d40cc8e9110921394254865f15dd0fee4d8821512ca15844a883fb135907d622189ad135e00340fa4443888616644244443842a26bc4d689b3085226544d88dcd130e10b4698877b0eea1584221459982f626b22b0c2d30429146621f8b088887110c4a844c795be1132252c131163508564d684a5135e222c4d98215113912964d684c712ca26c4252893b05fe185c6fa89af0d6626d2252c9650cba26c444587ff1002131c4d68429132a13b425282cf12a205dc31f88cf135e1acc0cc89b503021eec4848849083e10b42118987134228244318d14898f26b444589651362146449d82ff0c2e228c3278df5116e254431d84c7136914661678951026605dc4678909060e18fc1bb88ed06320d3c40e81b9136a0adc3968e10898f050c1484429885226ba20ec31b05f6096c20e836e87f7228c1fd44439a9623b2214c5ab1211107634b82f287bf19bc1ef40bb817631a21fdc2d512750f7e22283dd00fe3052134c41d002908fe2218085178107d60bd88488357143c0f541098fd6204417e87ee8203005c49940478602298200bc9d71285004621f81f1035e17540088221087e06ac0238143002d011e21f8221035600440b484dd1ba6006c045810680230424110843f027206bc0b4816f0bb213742f587e5008e06ac008800d0f56041c0a8881d0322064c297851d032e0dcc3188271105620b43ae88188023175453b8151032e1f6c2d486bb0021011e03f8cb10202011c37c4109844210fc0dd8109035607c6083803f020906ee2ea81ae821310fc08281090376126c0a181390fca1374457816c839b060c3e641bb82d205bc26e830f0632374c05d880d100620543f587f70fe618f4254865f15a50426110843f020e041401f81ab035e175408441af887e10643c584dd15d106ae014814102c3274c75241098212))))) (q (q (q (ReplayFast.packedGroup 6 0xf3c06b818880ab33640208c7f011a343c02a8c1f006a024c6848c8b014d024e63f8035066a14f41f9882501620eac36b8d570afd015666c808d1a1e0cd463f804100ca00fc61a80551a2614dc0ee809b0756024c06180c50d860362049c2011982084404982530e361c5c3c38d5f035615ca04dccd91a1e344c0208c3500ca31b468483af1306262c56286010bb20c1410d891c80ab336463f808d1a1e0104032809b00aa028c1e0878f186a343c68b841b0689028e0208085186a01945d385ef0aea36dc68b821f081624844758889039e060c0bb8ca912ea23342aa8e8a80ab01040328cd9011a343c29f8c35007e0cd40518ab3081201541728e29139e09a202ac0550291028e0208c35007e33640468d0f066a01942f78d170816015417289cf04d22b144c940558a7e00fc5d18ba70402330439c8055011605540a787348137026c061408d98fe33640208065011a307c01a80a3079e029e4ef8d12814731fc0328041011a307c01a8cd918da34244eb857e8083301c0328cd90082028c60f80a71a1e074c0fe8d1307ae07845a284b30e1a01cc0e983ab01da00b4032819f01de1b5c38e86cf04ad07f60538d0f19b207f460380410146307c0e985391ab234220fecc070082028c60f80a71a1e074c66c80ed005a152c0c881fb033e14e466086d31a1202446af837b168a13d468b85ef0aba3b743318d2e83a71b9c68483f30762260a053cc0719b201040518c1f005a03b40e980a71a2607841d580e2814f307c2a5819119b201942fd8be91982024405386d31aba357c38e89db09ea161468b855d109a202c21e85e70bc6082c354825503d705f446941d3980e33640518c1f01da00b4020854b0dce34240c48d1307b2188c36b819f0b721e2468b419f83f6029c0488cc08313307c66c85fb17d2330404880a70da6357c27a814995ae345a051c049008101ce4828423120d010666c8c0717462e9c63f81db03a6035c02083ab00e6343c0518c1f070a03bc68486fd0df23bb47798d130a7609bc1e383bd1a32363431282bd093e0afc60d40a3980e074c02083ab18fe336403280a31a2614dc06b81db005e174438586fd0da22992051ccd90146019206cc8e9084623aa051c3ab01ae31fc0ed802f17462e9c42f80a31a1216ec777819f0a7634646c6855b0c49028e06b81db03121bf437b86d10e32095a039c3ab01ae336463f81db005e01cc60f83851a120f0c68986f90c461bf436b838680e7336463f81db005e30d438386cd0dee01cc2e88d1280e7336463f81db07fe0624684404183a6010408180411a1e301c66c8c7f03b616d4473404183a6035c6038cd918fe076c0178041183e028c68986f90dfa357436880a7000e01c403983d9029215245fb8c548147074c0208c1f180e336463f81db005e2e8c5d3853f0bf6028c7768189033e14ec6848d1907222fdc23286250a7e0af45a740a38dfa357406c8c348083035c603864d186a01040518d128083015c3268d0919b231fc0ed85fb044a112410084090312330437a8093042201020e9cc0719b231fc0ed81d3183e03b441a41d398fe3364603806503d60eac0fe8d0f066a21142118847109a0e7442f81d283fb31fc66c871f1a261f842e841eb99b2301c0f58d0f066a16d442141eb980e1c7c3b78d12831b17dc4bb40e387e230d2060c0e31869026e1008cc11916342404d878f1a2d026e01f8ba3174e084c04d83ab07820f4406081cf19520b24638849e8183063401e86f7086207f204dc03f0136073c04480611951026e0c686f51abe117461a408d98fe336401f80a5083e03f44188d1303ba162c04d80c11982023437f8c351a2e08442f98e29089e15241d581ea8b1703f44188d1303ba107c052820119821bfc68b85f3089e30d41d583c50422024c0f5cd09031a100c01e86f509c6174c6af877903d61d642c583f68dff20c4689853703ba1bfc1d583c5158e34243c286f703191bfe10988311a2607742258c6d0812342469a86ff031920c62fd8d9c8b7317cc71440a398fe301c02b8cd903b634241ec80a2844b31fc66c853f0bf60ffc2dc8e291a12164c68b853d19820894418485f8756076c01785ef1a2e236c1008cc104263ba4129800710bd1f860ed802f0b751dbe63f8537180e33640ed844f0be6345c3268d0907b22b1c3c286f703111c7e63f8cd907fe342429e85fb089e0eac0ed802f1dde16ee37e86d10b751bce37986d58862297a2c4c7e110dd038e0718ac881df00b46ae86d101de029a1f8c02d01b21b5438343878da2029c003807285df330461a853501220de41f884e5006e2e845d2871f04221b5c36987050e9e357c2ab838703d613d45c58ca90ba6162468b8567147a1ddc11d876f05de340a4f7ccd9183e343c4f6c3f301e600dc41280b10a1214d43698d131abe09cc4f5c9db1981277e4eb86f8904b00dc07983f31c9202c21bcc03717020de2311c1e10d9e16ee3838c348a730eac60380ed0a96064401b83811a1e0f5c1f980b10dae1b4c3a78d5f06f2142429c8d1913b633042c98be903f616ec2ba88250c4635ea4edc0910b2e07aa1c2cc1f19b203b401b8c7f03b6062405186fd000e0e1231bc08f0aae016c31b49b3806e168c4d986d70da61d3c6af89db1a2614d41d7837893b717bc1398d1713b3330404884f48aff31fc0c486f9039e) (q (ReplayFast.packedGroup 6 0x1acc0bb88bd0302077c41b41e18302242a094c12909660e320efc4c1143d03462eb834d07de1acc40d834d1cae120c26680d083ab0d5c2f08a9883a7251c3ae8950837f196c32f896c836316ac18941ab8c2a13ac63387b11d65046e2ac811a833f09341b7418f9bca0b444aa418d85a2230a0c4c8ad1bae22aa0c3c9c712d60ce446a40d9915e036206dc18701b62d320c3c0f501ca03c45e641498d8a19ca08dc11b03d22a6a08dc18f052627d208cc35701fe1a7c05b83dc822318fc6f9410d85a220f2085c2c5058503e61c586aa81df196c31e81871a7d03b644584111101038e07480f3179903662758b60818324a44e385c1134d01de4c8898d131e01dc4c3409181220302068c489175102b669780ac819f162443940c595662ad455d84211579030e0888264815f05fc05788828183342c60183b31a0902f633286111a5d02c61be837f0d4102be0c08a5c815b02f42ce80c2815316bc2f540a7845a015602a85dc808301046328bf303be334a051c2a10b29015e44d805701c2309a04dc84d030a25ea02fc05f0f65025610b8d710aad024e16a87fc8123024468383b5180102461d783b11809023647a892b03722562044c183112501c64938c5b12f501960328baf0496091c41a406592362394124884080b319a447a405781ea226202ac8b304260844619404180822f840f08c78808307740ed8c04807b21341248926806f269421389b6806b0eac1c9402d99b200dc687803d1a2600d402c802d00820fb40248c1f01e6026c6608597012202b43698d5d1abe1c74130825303ae32a4030810b14960aec176403d806a016401b8d0f005a336408c820515ae307c1d583cb13da342201acc7f19b200d468981dd006e343c02083ed00a900d663f8cd9008200b402c80571952073c01b8d0f07da0194660803d183e00d407980b10dae1b4c6ab8d5f1a521424772403d99b2015c65481cf07da1014684803d07562b5a02bc5ef0aba14fc2c6819315ae28f469d805680cb016401b8d0f005a336402083ed0336307c01a80f301621b5c6ab8705186a019465481cf0dc501962ae823680b300dc6878cd91a2e01041f6805900e23304024806480e300dc68b805900e218040fd890c80e300dc687802d19b201041f682730232330410280658b0e307c4ed80f3012201c43884059806e343c66c804107da31fc02c8d1303ba015602a8c1f080a1d4c684405998fe00dc6878cd91a2e30d4074805904fe32a202cc02d0ac6025451e82431a2e336461a821f006e343c20580e900820fb411a8d030336307c04780ad0da6357436e87710e3a034c2e3832d04a900de046854b005a01042008c1f07fa342401b8cd907da024c68b85f30b1a016468985350146330404880af06f21b5c1d5870500ca010c0c880610ace28f4044823b08721312051c02d011a026e2a58aaa812702342a5802d008601042008c1f07fa342401b8cd907da024c54e8cc08127024441680ae811b01042008c7f183e0ff4684803719b20fb40498d13011a1be2049c0410802307c1fe8d09006e00b466c83ed079e15fc046cac30df901c66ae80ac80cb32a42ab8c3480b30f3c0c6405581e600d45f286f880630eac044402f87561602016c02f180e33640188d0f00ca307c0168d1303c20ed4071402d808200bc66c8c070062019460f802d07da343c07c80b10dae1c143698d5f00e2015466089db0a1e0234654805903aa08340df408d8bde15742c6854b03222b5c69d85e700af08ec2624055808200bc66c8c070062019460f802d07da343c07c80b10da6357c03885ef0dba07ec61a810300aa015c0478ca903aa085c43383f1084e0342038cc1f19b2345c4ec8d1719b2301c68780f903f630d4081865508162192032cc070062343c0208405040a34241d8829507ae240a018c04107da0ff42008d09183e00c407680b10dae1b4c6ae87050e9e1b3c6af871d154a344c10c8ca900b207540fc8d1700ca33044ed820d0a1e06fa032c6dd01da00b42fb8c3500ae023c02a8ca903aa085c038824f02ea033a02ac55d0a8a351469d857c805f301c66c804107da31fc01781db00aa307c43680ed1a1202c42a486d70da635746ab87051abe1c7437c8eef1de6344c28385090a76346403280c11a2e16dc4f58ba303e630d45d58ca880cb09bc1bd8cd900aa31fc0ed8b270b66030468b855d0cae182c18b862480ab336463f81db07da10042028d0f1a120ec401e4041808201542a58043036201540498065008202341d589ef1a122d1422d8c1f19b2343c19a80430a9607ec53e826f16720a2462a8cef006604340cf83f9023502360498c1f00ca343c0468d1300aa010437385a31a120ebc4c1409380920152032c04100aa010c2a581b101360eac02080551dd634240498c1f011a344c20f8cd900ca07ec177409b80820154021854b0362010402a8eeb1a12024c60f8037011a344c0218cd900ca07ec660809101361124227840901ae067c61a86d3042218dc36e8ca901a628540be8a7d156e0b544be409b808201540498c1f03f633040488eeb1a1200dc0468d1319b217cc68b821309ea1c443898d5d0e82067c69a80d70812112a049c20501fa030a046c05519b201041398119191633041028d09183e023468789ef075626cc054408d80aa010408c8205183e322c68480371062) (ReplayFast.packedGroup 6 0x20d2112c077061a24320e9c077061a19ac6d441b18d5e19841af8476834f01dc1868d8b01d90436588888681db01dc184830d120101de07689bb021a01dc07689c88113138c213865880ef06c4076807702fa235a03bc1b101da25b40448077125627143b387c10eea2b3407689dd031a25644c78d4b11e901de0d880ed06ca0c4c40988110112074c08682f9049a21440c68225017627cc4e28077133a26a431e81a6849b06140d8c0ed12fe0b54044c1b101da02220d8c0ed12fe095c076c10d01da26f407681b104e603b44b380ed03620be44dc89790ece0c843e3874b049a212c0cf88ee849b03b417c89b9036225e41908a0f135a1d9c3df87010626074c11280bb113a14ca11dc5d90fc908d6199833913ed06c618380ed121506260be88bc81db06c4076818902fa23120d8c1b1031203b40f9c185107d06c60d8818d03120d9411280ed03a62594189895f01762584333896a83630624076824e831303b44ae830711fe03b6086818903e608ec076822503e60624086824d021a0a640c480ed03a606344e389b5132206c4333899e83e70a6408689810313062407682d109ce0c8417c81490525062614c8213053203b4086818910820b444be84a90c7a197427382f9129224ec6eb87bb0f7e10cc218870112e225cc352825d116d062614c87f10fde03b40e9818d03e625c40d886f1116e29544b940ed853212fc076810d049603b414c825281db03b40bf829903f603b614c82ad03a60624190865d09ce0be40c187cd0f9e224431e84a901da1d9c36487bb0f8a184c20f877f057e08d4442888904fe374c0a089d28313043414c82ad0cba139c0e98189095625f431e82c313ba02ec49d85330f76108c21689751a7225c2161c63d09ce0be4161891a83130a6427382f9059205240c442c9853222c431e84e705f2277445282c38292394213fc0b704fd0afe698842d017614ca156c31305330b54183829905432c5c43c4299860e0b3c50f4297938e26444d58e9114650a5646c817b10a50a4e6eb8e1112ad0a2645f817b10710a1e44a818110a509fe22385c884e707e44dc42618ea22bcc34241d3936e074c4e04257860e24420e9c25705a2074a12bc257111e060c4bd425783a61eac11b4253821a26020e9c1d312d1093e0c18880849b0614429424b830622520e9c10d03a6270c10289bf101620240be88d306420be45078185135e07cc4264243931a0634427423b82fa23620b3c167110108de22f88d283a7074c183890c83a7074c109c31512f9074e0e98213060e23fa109c95d03a7074c109865d021a139c17c897b046e375c3df87010686184c4df8b610332024c18386e10bca08ec447423785aa22e2109c1d312f60c1c1568b1683a7252418388fc821b074c08689b8840b060c44741d383a604341028211830a213a102c1d3021a27144878211040a139c407880d031a07cc4c689b1094e084c3bc877b0eb21d544df80bb0376266c4d383830771084e2538505085a26fc05d899a8423074c08681df830622420e9c1df05aa074a0f4c8d702f621420efc1df03a5078e267848b0a59074e086897c834721d40c0883282eb22040bb88c482db13f4449410d82ea0b4408681d302ea07a40b682f9124a26ec401880712a623bc4b383230c7e06e42f484150e861d1c4d687250eb61dd425a81270676370415b8de51a96234423f8613131226dc0f98bbd17ae212c2658997034620644d1417583d205b408681d303c622340ba821b11a1078e17c8925111a254c4778323026618fc2f481b91b85074e0f4810d12f101b66a5857100da1e9438481e2821b05b417c810d03a625b4495831d02fa060c0c288d711262144168818d12b2263c3c588f483a704340f4897e831b0a5c6ee410d82da07a42808211021a12fc0e4818d117e231418e82f9055218fc1ac81ab119e114c25a8669165e36ea086c211095205b40f48183030a084c18982370486043417c82d10fd21f9c191891703e6074c3dc874b0bd22382121c1390cba0be431f87ad082a184c121884908522ef2121c65d05f218fc3d683d30c26105411d89230c7e10543ff865d0f5a0f4c18d84a9135e02ec4f9899513422c443c1874b0bd223b211dc139096a049c0f98a4519622f5c6ee8ed2846f07a40b684a90422060c0c2821310f608dc10d887e846f0c740c1817f0cba139c25482f90c7e1eb420a86131116223c0dd8889046a1e0c3a585e910ed08d65888d6b110e2b74442421385f2246444087ed0fd620fc0f982d112ca251c19186150c0a091c471421183d20c540f4895d042628ac17c863f0422089609c84290531084e0f4816d0426252410dc355028605ba109c883030221044ae865d123612a417c863f065e06ac3d686f10c2623940dc81110e561c943bf879d1a9625c44bd8add037614cc588897483e712d40938287064905b60b681f303d2072446b421183561bc20b6c1e902d907ee057884082db0d5c0b6816f09be12745ae41f3842607cc0f4821115c6139c17c88c50cba002c16888c30c7e06ac3d688cf0c26049c25a8bbd17ae132c33488cb11a6146446684230a2215bc2b881fa843315c406c4213842205f4571421183d20c52102c17d11a907f618e85e883f71e6c46441f995c625e20f9c4bf03d30b540ef40d19036034426686fa83bf0c1c4858879121a))) (q (q (ReplayFast.packedGroup 6 0xa644978941128a2a2c25483331d5603ec39b42998532255c157ce910c9d0a66451825b06590a56098881b12d226fc4e082af127d071e15f82dd058e0bb40e389c912b2204c4e289431022375c0bd8e5b0f82235c0978775069637fc2e583dd0477133c14c41c7858e0bb411d8307069605ec14a8275038e2352183c307128216b44ab832d938e0c4c3b0831f82b237fa183c4e709523a44327892f128a0ccc75580fb199908ee273808d05fe27e44a08945151612a40bd83331d562304215823b12710bb6429883d06660bb2163c96b107e25b44988e9112d235940bd842b118a08ec4b142bf85ba04c440d8969138204c440d89bf055e2ecc13a42af91462552026c04d05a61eac0d141c78c2e37d2026c04d038e0dc4155c84b12a624941af822d849208a60dc8228814f029c65441c7809a26ec4258953124a0d7c4dc81b9049208a41b98cd906b20b54446830d038e26f2114cc970f0208b465a8cdb045230a2026c04d00ee0dc4155830705ba2b9c15741e99256228c494408d92b2251c17f892e809b013418c837303d20d3c40e808d04920bb416a82c6811b33641778c9d011a06e44a382ff06860b5449741e983d20c1c15782d504a2092453c425184a220ca157c2af049224644958915117e3a6c49442af90a220cc427883f1d3620ea0f4c37319b2068c0f482d504ea0bfc4ea404d855e013415f82d5058e092441042c7865a20ba15fc30705c60afc36c82c6860f20f41248916858f0b1c1768249123224ac17f891485db2144429884f060e20ea157c04d055e0b540d183430db20b8c64b81b910510b8e171832f067a25ba171c919066624b2157c2bf0db234cc13282af12b2251c4ad891712ae24bc19b8306855f0abc64b8cc7011a06e42d6892d060e2452157c2af192a324c171896f067a2462157c1b9055e246449689151cb624a2026cb01009a0bb418f873706bf254c492832f12cd0bb601e82ab86e20dd403b873706be0afc6998265199616b474882ab0db2327215fc2bf05d90d7e0988ec316be1a9c6658c9d0c7616b4155c08d055612a427389471b5a24ba1acc9bb12ce0bfc49e41c7869e068a026c9b7009a00f41ac87fd05aa306c35b8b551996071c1bb85ad193a04ac748808d0d1a193c4b443598ffa0e841a2c34110990cd64de89bb12a62494187888c809b013401e83350ff90d0e41e833f830221fa19ac2d50d6e0ddc66c812b066a27145a18940866b33a41778c9d011a185c34642ef8f0208b465b8ce7045230b2026c04d069e0dcc17781a305aa0c5e46889bb12a6259c49e8e9b13710bbe01e81a305aa33a466c81e904ea0bfc30b896a809b1ff402682d515ce26dc49f884d137e0bbc0f4817b1aca18fc46142ef88622662026c7fd06ee140416a813116be0134573813116be0bbc49f884d062e26ec4a989671d362342026c453096a13bc5eb811f009a05440a68b30862f0a240bd83171185013e0278e4285370a6c239431f863e2a120e8c33f066a0744415434182f6234a189c8d50626255a19fc33517ce073c5f7433597f60744635432d90a220f441c884f061a214a192c88f1382249c1868954863f092443943178c6606e4124817b074a326a18ac63d13f90c4e09a833f1cba3642188c17710fd0c3e6cc833d0e5a3802186cd99067a1ca43e08e02861305dc43d887f06821cb419d430789522c32182c4ad0fb10afe15f84a9052a0a240f4830516190bb617689b8860b0cf453a42ef8d662b04176c84f02f62352172c31f11250b260cc84e3156e1442161c95311a20cec49242bf918205ec41d41a383460d84209888c855b15044a941a383462342153c6b30949049644f84b70b4e1104277838915ba049420386090b561ef2136cddd023e02142238675027232c425a8d9513ce011c13682c1052d04760428ddd096e04e46ca8123023a0b4414b826c854b069c35f802c84db00a41368068838b0d2c1ee40438086329a05ac139038a071c14b80b50a2a148425a863504fd0a6654b8198852f140c2218b2e809b0a946bc804d18dd04fe21f8297093604fc2fa42979b2a1a5a13fc4cf18190506411834b00ee050454a41e386963a2c0f18ee2828317f407640a78f02029a04ac1d7012904961bf8124816302c40a0427381621e82057c0d7015d06d669581b484bb125c2aa424380ee2a32112c0771a9d084e03b82a683a701dc18741a780ee0c42092c12507a9063617d885481db02c40f883dc81132cac03bc0770112274205cc3e308723a94274815f02ba02e4014408980ee0224076817d061a22f2076c0770612084c044c077061a03b40c2883700ee069c695822503a6376c076818513ba0634129824304e609743bb877b0ea21dd413f8089052e23da13fc94712d6352c47140898cbe1d9c04442738442138c50b87ff1b6509762538d6b0a0a1fec20f80468113129c4d889570112269a121c7af02b208840c680771a56376c121899112be1fcc4c389850952197c6d984510b8a260a129c5d9035d074e11281a71b4603b40c281d31099089603b830d01da05f411288bc849b14343b3422580ee0c3447f80ed030a01dc186883700ee03b40d38185044a093459a830d1a5606345ab825311fa242448189070c7e138c213825797be1442129c077061a243a126c2f91152074c41c8853109e1d9c3e3874b0bd2) (ReplayFast.packedGroup 6 0x29ba040c4a9112a21ec70889e10b561f042b888870e5222144538795111204bc6d5405981122074447830f13850056021808d059e01dc01e808100b220444098959138a3b3c00a800f035202dc27182090332164c0f181f6810301dc75d89b680b3139c046807700863aec1678059002a255202cc0771d7626fa00ac03d00ee0d3c75d863f00b20054053882303c6046476780ed0102107c16440a7807a01dc75d863f00b2005440481291d9d01661a78aed02de137424d8dd3082e2adc20f85108087023416782d5018e00f402c80a706ce0b3c16a865d008626e44a98335137a2234468823509f6134439e815b0e6626dc2b887bf0f8206644c48729053e0ca408889971346075c27683e10ed62df41b98b6a80870b3c02180bf05ee0b3c16a817711aa236418684d1038e384411b88bf0ae21ccc3e288c903321dfc194829f119a2c4446540438cba0b3c16a889510ea22444478043038e098418484a9065205e43bb8889053e0432053c08d059e016416a80c706ce0b3c03b80a7137203341a68b01136d03364688953124a0b0c39587250c3e1e746098d4b019a26dc4c4866f1345029e16782d500ee029c05f82f700ee05dc46a80d1069a2c0446940d182ee1f543e984e7117e0cbc0dc81110e561c943bf879d0a0a352c46988c90b562bfc50d88ca814f21d444880a7069a2c0444740a790fe1f3c3e6887b04a21cac392861f0f3a304c6a580cd111e221457f8888811b023416e87ab011a1a1404680c7014e03444dd893d137a2234468831504c21e72068c16d058e225c17f86171bea1e8a053c08d05ba0a9c4db808d05ba0a9c11b408d818e00f41698223012602340688bb3014e254c4978957055e2562053c2d302ce024c07b89c51372250449482ff053206e41b98371014d03de07b89bb127a05cc4de40f7895203dc4e48b9d131d03de254865d114625143ec893481a30c5c0a084a91d2203dc068864f12b105064e285ad0626271a07bc63f0952034432789c91d42235a068c94511822cf449a408d87420232064c25b193e07a2046c2d3012600f411180c7062e0234497895712b2252c30b84e708c10236063808d05a60c5c04980c9138a250446a865d05fe056c173892901a226fa064c03d044618fc0648943131e235c3018dde819318fc01e84e7114624d42b88511127e10b405d8936811b0b4c049803d04460664064895712b202344a5865d0431032616983170332138c049803d044603244e289410b5a235417f861b02b60cc433840c98c7e138c250845109ee03244a188c1126a185407b81350ae20eb45cf40c98cda228c46b40c7807a25b44b388e3018e0b541678881019208a41058177118a2074096c1410111032616a80770fda1fac01e80c9033205d41a781e307ba04a600781a9016e29ea064c2cf128e25ac31f82d509ce1fb43f5803d0c2a05d45cf834f07ba107c0f840c792ce25b406382dd0f5605d2063c931007a0b4c111896b128e257c31f8d65085a25a405d8960807b00f447780c7007a060441a40c7818e16a401e804c818f00f4478404d9df20134049c8f311c623d446f88ef11462382026c2d310ed00f601e804d0b52024a05fc4ab096226e204ec83d1cbe20ba021c875110a0ce4182403d807a0b74026830b00860d1c1bb86b50ff9010e0d1803d809a0b4c05f830b007a082c04e8377103a16a4021409d85a61ad45d98043850e09d41a288d112a619f44dc403d809a0b4c05f830b00860ddc1b1881d0b5200f41778c9d03722552021c2d30d6a0dcc01e82ab025202740b3865f16de2db402184f1096a2cbc4268c97018e04e46998a9704ca331c2d684a913c221a455b846b0365031e0bd8289045a230a021c03d0252059c04e865f0556066425080c7027234cc36c816b04ca325c66385ad13c207644348ab717ea04b402140c786820afa05fc04d0d6208ec06485b30cc22b3c280830b08a613c425a80bf018e1b2a064c04d052a2b3c6d38a13033216a415f88d302f609d415689b90192249215fc84f107a20ec3368832852b284c143c9d512cd094643f833b10f508ee25282dc845325ac440896d12de24641868946838f0ce419988c283570b8c19b8916813b256c04e892c82e70ccc72d847b1619059e1718917066e256a094c919128e02761718228809b059c4dd8967009a0b3c169893d111a26e4258809d137a18f46d684ed132e16ac4db409d859e0a9c4db404d82ce254c4018967100e212c4dd804d137206ac4de8dd706661f0439987750332352c4c481c705aa223404e81730c2604a446841c7937226ec4b389531bae1f043ba893d0c2e1c8c72d41ab82ce01340d58295136d06ae4a989b90c7e200c4b389bb062e0d6416e8a47027218c40d5823a82cf071c169828705ca0b4c16782bf02ce09440c082c7912a39fc43e42bf90a6213c41f8c531cfa20ea143c2d3059e0a9c3fc4251830222420e3c04d038e0b54172804d038e0afc16a816704a20cfc32e84e7050e1ff46eb83330c821f040c08775112205e46a584a9110a1eec0d1829f1a7210c4215899284a3059c42987cb109e20f43e4882f0666134404e82510e6615c43098199108604a609481c4857f01340e382950126071a14ac34d00ee2c020e3c1c7052a0dc417c82dd058e0bb415f89c912b2250c0bd8761063e235a15fc2f909ce)) (q (ReplayFast.packedGroup 6 0x4e452382d5069e284c148815d0db223ec04989e3019102fe55f890a816b02844898097121620dc26088568143242c41b88571216028447e808d0ca22402050c0b511f2242c41b818501420d2c48040b5921612a447f8dd70f861f1438a877f121a0cf448580b519723b445588910816b242c41b8081086210cc0738905120610d42de823311b50286485883703022b9c43c4097921612a441b80a1120a10c476887770ea2025c480808d11fa02d46d78912816b025c41389008143242c32880810142240c54484348143242c48088370866028448886b512190286480808d11fa12a465c877b0eea352c46d409b85a623f2040c8371216215c41b8081120e242c2158097121a242c480808d11fa23e43ee87db11fe026c4898dd70f8a1dfc05085d30cd6242405a84f1038a04e454b40a1811a23f447f83330c8224442738eab013f12a4487409b94b22402040c8370416078443c890b02f622f448786510101026631e890e812f19444854081906e241c47c890111fe242c04688fd0c7e0cbc04b8913142624444518080812f10ac32f8c431541025648387db0856109c039883700a6240a040c2d511f501661df83c9093d013e4e08301127d00ae3308da708aa016401587ef12f61d5c59a8bb7009e06c202cc6611b4e115432489b7166a1abc5db81b10d4e200c027c2b90f3100ae324813d00561da41aa8a868057369c22a802b05720d541a981eb0f3206c2015c75703d6279c04d401992f624fc17d8968800312d4229813d0c96145469584f10002020400c8b991cc608e424f8565005611bc63e815117ee187433f8a7f11e100ae3418000803300043418d2b09e20204169846f02a202fc28188f30bda07244e64001800206d4325813d096a114c1698019047207042b182c100562cdc02c81651759006600082d30032098c4804019800206d409e84b509e2114c5cc8e6311b618746da80188007321467281cf195d000669584f1010216cc2d48015018e04f425a84f108a6000463e80971c85000600085b30b52192c2928523018e04f425a84f108a619ec33b800301322e6424f8639074e047c5518d26800708042a982a9174e2d045bf8b6500062f1c2c3804f0ac62d4c0e785131639013e5e384930c9615b45e281c103ba1dca001cb7f1682154c26d8f030ace082c5e2886116a614dc0de80030e06079c37b81a1163a0bec04a400189e2031c2d98209009e19dc04f867b0b5212d4229813d0732051c22d80a1089a112406b808507562d045838b7f15ca076c00084030d9a2ee437b8b250df22f12027c5b30b52005409e84b509e2114c2378c7d009e025e5cc84d3012e1a22050c4b508a604f41cc80c71a5613c433d8677013e124c5bf8bbf174e2d0458380c501e60284596827d127d028625a84691bd2213204fc4b508a604f41cc80a10c9614942918b99093e138431c83a7013e36c2063c4f1027a2a5a05fc3e502410236046801512220b4c0468da7016b00542408da90541029e30a861b12810236167808d09ce005415388ff11f6243c48984a90c7a36b2046c015121901b603686f310e502262788b58810312d46bc8ecb161e31f2036c6d5156a10bc55d406795aa1d9202ccb6f16da019a026cbfb01ca2f62021c1b9049201b201ec5971981005601e8015001a26dc02187ab007a0054006804305a608da021c03d002a00344db803d002a00344aa803d002a0034478803d002a0034021804d05aa08dc4b4888f026601641998dd70f821ca46cc8b29103a202c40489bf07ba13440d4886880b300f400689c2809b013401e8015001a26da026c043007a0054006804d11c623dc47088df0cbe1904199825b0d1e397c3e088770e52088c15a88f308f60202026c043007a0054006804d12b6016416e895b128e197c01e82231766255c0d584a901032adc4f04059807a00344618311128e00f4111895709522adc59d404d809a01645d982dc80b30b7401e8015001a010c4b4822300b212a455b89c31676234a02cc5ad11aa271c0c381350c822ff4149404d808600f400a800d009a01640958ae705b9016601e8015001a010c02681b905ba00f400a800d0616088c2c08ae706e602d46578ab7137d01361718969009a24b448a88bf0c82096c09a8e71056901364b482e3037224fc4e1825b1ce20ac2021c03d002a00344db8015142600f400688f100860b5411b4043802a369c16e803d002a00345098da70d622b3c6b6896905e20c64111851712aa26fc2548ab711a6374465781350f3a06e43928d2d1229005601e80c7011a0b541678043002a02040b38059009a224c47a895913922714495881f1c21016619a88ee809b031c04682cf002a00f4021808102ce139c02c88dd009a1f5c47988f7163202fc755841f11e2003c2d588e9114e10b447580a711cd016627380c70cba02341678015007a010c040816705aa016443f89570fce256c48b80bf1d2227847558571083e0c944a585ab001e253445380a7129d016601e808d0086005404082d500b222444e3830f125102061a5812c80b3005404682cf1d2212a427380c70cba00f402182d500ee059c2f280590102003c044881d03720c3c08888150e561c943bf879d0a0a16ac6a5841f133e264421189ab014f02c46d540898db202241ee400f80ee003c0d480b70d4502260ca87df1b26) (ReplayFast.packedGroup 6 0x7040d482408237046c1ae8d1f190209e467a412d830e11c4054401f8112080c03b8025002a09ac0b9826504ce007c0898b150c1e1a1c33f813506ba04b20b9c1a905720aec11e41358a0202a42f08172825b01dc0878c1b03da3b0c08d80c99a3e32041418c568113022404b409d8506313a044c18700ee009433f813500ea1a0c06480c5035600544ee8089025a0b5a044c07703fe07b417c8089089e0804429883f107a02743b081390d01080649d80db078a0f345218a17030a25244c0895d0d8e1bc2044c1ed19ee02240c2894904b625720ffc86304c9032604b818700ee009433f8135002a259c0f689dd12a6032409c816902b226e44bc8a351379032603b80c883f710c4216884283a7005403a81a6818b00540d380c500ee009433f80a903a50316062809703a701d4038418982ee025a062c5d7018a031e00a8628818b175c2f0858d083e01dc00a80c7031207ec062809b02f7021417040c78bae17842c68077004a0054068813503fe163c0638201140626dc0bd885d03a621aa100c0150bc2175c03b8025026a031c0d581f1083e26dc505842b030621642b0888e818f031c0f889b7140e109c50541ff883e06ac0bb8105013507ee0c4818705ea03120fbc34903e305f41658b13137107b60f6807703df005449941ed83da0d940d341ed80ea01dc49f41e9830a20ea0f3c9bb1aaa25e20f1c32112cd07860868168819322344de80c912a5076e2b680cc83b3092c4de41d5830622120c7c1831111025e00a81a6812b232c4cb817d12e501c600a897b12d2270c04a807100ee1af404b89c105fa00b204bc9c3136e02540388969137e1af40c1888f0ece1f043ba84a902fa234c04b8613031d025e03b827f0f5d0256190896880e326dc0c1888f136e24fc4df89c302fa234c04b89dd12d201c404a4097936e05f4469893f1386025c4aa408186b604aa006c0810019074e11f800c801f003c00641c78b4a003205ec0bd00190716113800c815302a400640bb817600320dec4d700190486090800c81df03bc00641b585160032002c005001906ce2d0800c8363167c00641ab840e00320d4c1ff0019068e0f7800c834307b400641998b3600320cac5ab001906262d8800c830f16bc006417984120032059c0b3001902de05b800c82ef16cc0064175864e3a7a0b9c4e11ae60faa0b2c16502d700544bd416582ca270c469816b06ca1afa0b5c00d101226dc0b5893f137e05cc4aa8147109a368c08e898b0c7e34ac4d784e3156e144421685b3133105ce0b582d1127d05ae0b5816d86aa2b9a0b5c26f02cf0d9416c41658d162c1204bc3650f5e25a400c809682b736540144147830a26da044c83d04b620fa040c0810111050604084fe823b020408e40b9810202e207cc08101f102f604080bc815b0204056413581021aa2097c081051904b6040867881530204054412b8102279a094c08105d104860408a3e823f02044f941198102176a086c0811c0903de04083a281e702042bb40ef81022cca076c08107b903460408d82819f02045f840cd810214c2014c0810051032649e8e5f12cd031e4fd8aac817f05fc0fd40b5830621da04fc6951175026e04d80cf084a10ac55d409b957a16242188ab880eb16a40064025802a00943f7406789ce12a40774025804a20443f188030fd605f43e9809f00ea019a04bc1590ec101d604b87e705462032012c09b0fc620244018025004220343e981850f9200443f58075102a1fec25487670f8a1dfc58885a70fed01d60ca8025002600840c9819700361abc6ed8b350fd61f7c03a825b0f19019e40a80671019027e18d8321102a025c3f3409b82fa200a04cc01505b1025e3248193032e0d540a182cc812b0bec126409384f61fd2046cb27001902060408221101502063e58807030a00543f84073894e3b3200ac015001900f625486e4807318f46cf400d807a21e40398901007201cc480800d010223f418d88fe810301cc480800d13ba2b42039c08100e622f4485808d081901ce159803d801a00f4039890101260b4c557409386322b9a039c03d1226003419088fe807b00f445e807304562402039c8ff007a22f40068331013500f60068da311fe23e4197831d11fa1eac480400d921a243c01e890b011a23f431f84a90102003448884e700e636b447f4073807a23ec16a803d0102242c0468a1e807b242c48788ff007a107c48080810fba1f6c04988fd02fa18fc45e890d00e6060c20a88791212011c04a89e703760d6a039c90d122201cc04b4093920235f443c8093031101ce0408b570b4e01ca049c90d0126244459a80968127277447c82fd0fa21d14380876505a223ea01ec9010306027c48889010126244c04c88fb10f205f445e8da3027223fc0e98797121e12a401e88fd166a243201ec2fb11f2096c05a836f121a1abc01e40b58e861d24397877f0a0a12f425d82f281432a442f4409f9202024c489809911f621e404087dd0fb605f445e88ff114224244f3835511fa228c487409990f2062404087dd0fb6368c168811d121e23f4481863f01322444695890909c6095a04cc4e704ad024e0498900812f025c040409383120264050809f012502863458da90101025e6d481888127139c5754081921e242c0408837012e028448980b511fa02fc45e81d511fe06040c288791202)))) (q (q (ReplayFast.packedGroup 6 0x137c4798155095237940088613025e23b40f885d3047e107c02386bc803f23c413e88ef016a01d400f82d104fa23d43eb88f311c2043c30a88ed096a184c00f812717ae2914477817d117604e40c2883504f632c40e38392821f09f447784e7095237943cf870110b6238a00fc8f511e623bc46f801f11c2228c471401f802a007c45d813100ba043a00fc01f04fb0054472427b9b46047200fc01f11e909be2fc85fb04dd09e600a891a84ef00541524275802a25fa138c01512e105260a4873e815f0054057426f847607ec1d8820284cb00544b9419f82fa26e201bc037131502fe4778015017e0d5c4de897912ce0d444a98dd70f8e1d2c3e087750632212c137819e817f005457380be831b00540458265031909be00a80bf12f2259c0f382fb002226e469582d1135a254c2518de504d7184c05e87ae83c700540f1897884cf005416f41c9802a0722048c01512f9000e0018090819f000c067426380061e4a046c00301190036001800c84c3000c400402d800600b2020c00300810156001805480af000c02b40bd800602f212bc0031cc90636001818c8233000c08c425180062a02126c003172d092e0018af48493000c6524241800631e211fc0030d1108f60018cfc8477000c68442398006343211bc00319a908d60018d108467000c63d422f80063182116c00319f508ae0018b908453000c68542278006334a111c00319ad08860018c948433000c6684217800631da109c0031861083e0018c20841b000c65e420b800632ca104c003184d081e0018c1e8407000c68742018006344a0ffc003195107ee0018c0683ef000c66c41f58006340a0bcc00302f106ae2cc81f4832f065c0d541359a5604d416c40f981f220fa0fac0d103e9073e0018d3719a6073c63c41f191da23cc471841511e907be00a86b883db023c02d82171a7a155a0f4c1d3136d076e00a89b712f6074e0be818302ca223a0d4c2d10021040600a86be81a7123c0d440178202005c06941c5896a3ae407b41678efa01ca07cc16712cd028e051845c81ab005417040d381f225fa003c0d3000e03520d5c213004906a6246845703b5069e1f4802883130d540b7417b895612a44484173849e259a0b3c18512b9055617d86ee82a7060c4b3413f827e23920a6c8911372060c4be413f929206e448d41358c4e188400080cc81d70614075412d8bb2106a075c85101d6214a08dc96b11c615c44af4113907e0bf4088c015108103e617f895c81e71ccc30a83691be903ae0be8365017e20cc07980eb107a1cfc3e08775027203e44248127096a213c2548de50c2610a45e840f9907a0c9c43840f385a203ae0088067109d00e650e803881d3005405f40e383f6260c219884481bf13b44dd40cf842609c401140c7845e044204dc12708d901b620f809b1a9201b204bc491091a116404b4069890e122c034408b802224ca011c1ef002328840b3893f06ca00444a2810f0d5e022a008c93d00461a2c008893906ca2774498891511521aec32f854f0b4e24da011c68b002224e4063802313ba24544548d1c804716f40088939018e07b40678d0306ca24c4080865f0b4e008c49b40cf864224c2008c93d0286031c0f481711a66057c00840cb87ce037a063c93d0196033c063893881bf114c259874d0732191407c80f30b85033e065835506a224f44a289310cbe24542e08023032a24da065c35500e103262e08ee10f861f143af877f075212e46b540c7827e07a2062c0150509030e2118571070612a41cd83b709c61d543bd8504817b00540e240a99bca20f204ec0cb1235025e0348028803f0454479400981d6002400f8bd30e4e038a045c4c1171217c435f40898756022a03bc0cf0d5901762f88e1b0d75007e07480df179d000e0e98002801700540054003817a005431480030152007c0d4820303da005402e812d013a01dc0448c630506331203bc077012d027600181ed040602a402e812d003e06a403b8015188e022404bc2b9013a030c0b4408983da0324107836b1235017615e860b051e17340b84003802a12fc06380a9003e06a41018015018a027c0aa814f03da000c044809700ba151c00580850235000e089800b010a000a08dc11b026a318c62f820d123504d60ee81cf16a61bb46574003801607dc2c085830005044e15d870e80bb07b403b8089168e1a0c2a3805d096a18ca062c0c5022504b663586931891044e0548157096e12d40f68015001607dc0c488d1119623244678afd11a9031603b813d026e099405ec0c70152080c0f680bd011102a605480c5002a18a425f807700e2043e098819c818b23c400a80a90c52054c0a8801f040601dc0e882c1018a002c28183fb1bfd03160d580fe81530054314801501521a0c0d340bd8d0601dc0c48b1e815300540d3811302a605341018077004a07b4087812d018a01c40d881870152034424f8565017904b60f6807704d62e3459f82791791046e0f8824713c9044e03b801505b503165c78b4104f22f2a04ec0770226099200fc189003d025e13b8c48803f074c00f4093802a12fa00fc01f012d02260498c73013a33e200fc01f0112031410181ab00ee00940f680150d06061c33f812d1906046c07780bd026a177c224844d02f603fa09ac01503da080c044801f0d0619fc03b8025025a046c0c380ef017a) (q (ReplayFast.packedGroup 6 0x660388809009e26dc0b58019137e25a40e981c90306350c469888f0c92003c699895504f6063200cc16b136e01c400c835703d500660b589b702ca00640c1888f02fa00b20b2c16b136e2024038816511a6003c08e820482cb31440b5404f936e05ac102813511a605ac038800f101209ec027802c826b0724006402d82ca00b200ac0150269053600a81aa827f005409f4095802a025204ec0150139017600a805c829300540f34019802a0062092c01503f1043e00a893a81f3005429940f1802a252206cc0150d79030600a835a817f005435d40b9880a023205ac0150645029e00a87ee813f00544634091802a2602042c085006d005e00a8016810314740c8852f0c5e065a006c081134e024440689b9030a05f40c1884f11aa224409c87af1b5605bc4b584cf09b2137c01b800f063202e44e3899b00e61ddc3a88691090a26fa000c0150056000435e800c811719bc00740818122067c040808b11aa102406085bd137200540078091010220340c281831712213c448811d05b1022e46a809f137e022c05a409f937e027c03a89b9032a266c2118081012224a44e2896b063a0bf411682030d3a08e204fc09111aa02d44dc80811252271c19580271336027c053869112d5027e273809e814f1f143bf8751012226e40408929138e009c4cd8503017e10ac42781df1372140c048880d00a604e44d884a1014d02fe40685d30a0a26c40bd805380a6049205ac9b9010202444948037001e109c25389c7065602d41d484c30972135205ac75b0ebe1ddc3e18d6b09763b82040c96b137202044e284e701220bf406c8957016a05244e340b5817e23546d180b481b302fc4ee88d4817f067c04840b5802a0532045c01512fa26e4223821080cb03c40fb400f802a022c00780370436007c07c810f095a15c403289bb03ce254c32e80d9063637444d687a9016a1d2c2f4892480cb005404580f9006e007c10d80bf001e01944ac82fd038e139c19189170bd206143a4883d0efe06ec6b5894e80cb022c07c810f003e00dc2b884ad017e37443d3877f00e60614032899d01762142032c015006e03e408784ad003e15c46e887a90e961e9c3bf800f063602fc17e81c709ce0dbc2f48d6b00ca06ec49040f9802a007c10d80bf011600dc13a89490256139c07c8571035a109c2168141086e0992095c01512f1000e13185fd000504662b8801e81f30054087897c817f022c007816b017e0bf44e040bf84ee022e045807502d502d6401835708f202fc09589a313ba223427c839b12a60c6c11585288117022c03a81e88117005403a8661001e067405a8225011605ac17d80f904c102d633580b50cc2067403a8ab7023200dc25681770722348436d8dd10f4e1dfc4cc838300e626b208cc6610a7e15e207cc25b12a9030e3578661044a009408c400f802a03e4084810f006e003c4b689670fd606bc4b189690b4e04644b089650186007a0d7cb5712d1050600a8974825f00544414109802a2572007c96712d2005400781f312b9003e00a895d001e043c1aa8141128e04240d789628213139c0848036801f050401b821512c6109c0878037095a32e43c1874b0eee1d6c00781c7123204bc1cd838f181e087c118836e838f175c0d4c35717122b9c133411b9a96007a084c4270235003e00a8037021e0c0404582fd02120d541ab8947030a18fc089800f032a071c4b08393085a07945dd89650c262914127410985fa04244b18037084e043c0d482fd09ce2e244a3811b823606b2084c479002a19ac084830101160614089800f087e09ca0d4c2fd028316f42ea84e7006e258c1cd8d6b0eee1d6c715812f832a2582087c9b9042226e40878da303bd043e01b80b5025e24a408789b9094e25ac18e8141084e26fc0dd89a6828326e46258cb8825f24a405a89b909ce00dc4df81bb134e109c1cd8d6b032a1ddc4cd875b071e087c607410f85fa25aa05ac9c5010301d44df4037816a09c44c6810f131e00dc040898b131202d44648271030a06ec421410f80ea262a040c081132102d63168270810309c44c6898902fa0054040863d131212a44c5895f131e23243b387c10eea02d404580390306261c329888509e2184c09c8a971c7231f205ac95f0ece1f143bf8989016a22146958987030a174c42187f30176047c56289828103005434589890cd600dc35d898b12be232419082fd030603ac0fa888504a602041ad40b583062622050c1b903fd00de4c488c903aa26240508037129602064c88067035100de00a80a11322196c4c484a909ce1fcc33582a9064e1964399841f006e03ac4c38047010102864c487f3016a261c25a810f12960614421895f1b460bf4451831b123a00440938141003e0964050410f8fe60d540958185108502d64af8615131212a43f989850eba1edc3da81850efe1dd44218b11197237944c1803712960d541ef40a78eee26fc22389b90ec620340c1817d112223546ee80471b5609b408b811d134e26c45548b11014e266c04fc5a71389007e00a809f11e209f44778185106a007c47b80b511ba043c4758027017623a2087c27d11de061441a818310ee1f5c08f40b5802a02d447089dd013d02d613e88ef016a005413e88ef11c6007c47b8dd70f8a05f445d877f0f821dd43df87310c820c8432f87d7030a20d43d784cf02b2) (ReplayFast.packedGroup 6 0x157c06281010d322dc40048bdd038a099a00dc01b032a00ba00dc549003606542bd401b81da03a407a80b900a2019c022801f0a92158c07581d101b203140808699001213cc00d404580960114004401b86a6068404b801b01ee099a016c02d01050026026805102f2066c00440d180960114004c009004901de068807681f712540bc40db827202ba026c0a901f6036c02680e38bfa013a06dc059015302a40258045014502a62a4810880a301446bc408394fe013a026c0db009901f607f804e80a3020c054819101e615440288035168a049c09c807d022502a60798b450106049c2a88051006a038c0c8800d001e04940e4809f030a02140898a9f014604ec0a6408d802202cc431810700f600a2041c0f3168a02a413384cf0126050c0b44021819612d408140138042004c285808c80fb04e46ca80cb00fa055c091850b014501f609c808300fa014a087c13511a104261fe8034817b17641344067880a05e202fc05f01110176088804e80630bf4000401797260032000c967002e259c4408001030a0422015c05f093e00c4077401783060422000c109017a251c168811d12320424498800d003e091c00089650c3200ac00b8633044500ae4b38109017a251c08788c5005605b44b7402b821202f44a3800d126200044b2813d12ce045c0bb89608003042405e8947001a24c44b387eb021e2314015896f00ce003c03a8187000100ae098802b00ba130202cc059009d045e31e84e513e21c8408b8112829b02cc014411f8bb2013a08ec11d118a04244ee80bd128d04764b3810f82fa0422079c195009d02f64b3818512ce043c4b28145001e02f44b780f3001902f60a98881028a003c4b3810f12ca138c05e800d02fa18fc4628d2318ce04e408b87a702261dfc5338d6b0116258a089c0cb010a055a087c2a912ce043c0c188811a560262087c967017a005c3f5818302fa22044628139096a049c0ab807f80fe030e03c8054817b00344b3818515b6047c0b984b502720aa405e80c3023a2464038c2a9003e0a5c12380708187003c4b384a9021e25bc3d78df5161a133c5c38022817b013c0b98adb12ce12a408f87eb027213c40618a970f5e05740af80bd0052184c03c8de5020e1e9c20f81130efe3b444b0411f823e00320a3c00f028b01d4027411f809e259403a83f5001d04761ab816e820b0214083404f809e051c0b540d78072105a018c0d70061021e06b8086802304140084107820e004202cc059002101ee03d8010810b02140084113888a0042088c43f002103f607e8010816702cc00840b7816e004203cc079002101fe03f801080bb0174080410d8636055206ec0dd03d9037e27280de82070eac1ca403787b600da07fc43b006d03ee1e2803681eb0f1c01b40ef877e00da076c3bd006d03ae2ba803681d30f2c01b40e7879200da03dc07b006d01f603e80368107020c01b40e5896600da047c39f006d016e02d818b011e1b046c040c1818209ca071cb4500a215445ee80a91af10096081801080371404323849e80330064022801b0a9a362469580250362005200dc019140a05442374019808a061c5028c6d17ba035413384b3000a01d400c8145010e006c07740e18f5e04ba05dc265086204aa007c00f1375011e3ba8d4b0019009e00e800c801f270413a8185002202ec13a817d11ae20440c18893030a004408f89a9133a13942118047006e003c25389c9004e24ac4ee8959037e1962023c27502fa235c408818311260614008811f1352267421184471692011c0568007023a005a036c1a300d9036e07a80e11859002e06b800a819712dc01b40ad99c60db4101406d8a56149c28f8121003206cc0bc81990a56149c28f80ad0202066400885910b1a131c0368c3b01ca338a020c041003d031623e80d9072e0532054c29d0535028e07f80db0021028648f842d1249018606880be80ab04e40294049835a230a020c571001900f60868052800f076c2f885f90bfa001c020801e800f0864113819b0412039c00882370816082c02a8d350f221b7c01e8006808317f42fc85f10092010405081dd045203ec0308010814317e402485fd0be2085c1198241041e066c051822e80c3012400f81cf01fa035c0ee82350452084c124840b00c2028410f825503361c5c10e820c8143087c1b5819b047a0834160845d0b0e072c38985530501000e137800280b3111c01b405390c6056a01ec0c5001900e61ce80368023014c088884b01d6014c088885310961f2441f832100b20044054882f01422114272817d106604e400684a9007200f442480e3084613c454b804f108e03b469c80cb018102a64e581108143169c0274059907e014c088884b00b22124250800b10a6003431e876701d21f043ba826b0ca501660888d2b02fd014e005804f0222212c3e4800f0a0220fc0b2884901862144006817f022612a40298845014217c402c8b850f6a2e2405440598272003425984530a02184c6298bbd148a049c26781571bfe1a6c02c40a18f9214040298845001a030c42884b308a605ec62985cf05a220e441e801f165e02820bdc4a902222e143da84c101531dd4054416580ea20fc088884b001e2144089817f0cba04443e48139001a1d7423187b9022e1d2c3758631003e07f441c407183720882027c019109900b60ca817703dd))) (q (q (ReplayFast.packedGroup 6 0x8ec0168014802f03cc00b402581e6008c0018025002f02a42a1801700690096004836d00520012011c003000a0024011836d004a00a60148ce0804b02a408340238012008c131820103f602a41da80ac80470024001800d023209440548015800e0092001c3810006008c1c0800500120db400a8029805e0062011c0090ade008c014836d17f60ec401b80ac80530e04001402380120014017802d001e00940188006802f02dc0124005802e26f40798017001213ec4cb8805100601040f1804d13460f8402389dd0002254c6eb86410f7e1f043e187c50eaa1ba4394875f007a107c02c8e0907362ed42de85bf009e001403580fd00fe223409984af165205d43b6814b04be2bc4019805a800b03cc023800913ba254c0008dd70f7e1f143e087550e5213ec320803d00b21f0c3af8997100601344d183e1083e38245da85bd0b7e013c3e3874b0cbe078c43180a3016e001405981e10052133c0ac89ff083a26b4011809b111a04cc594836f036e0524034862b1485013e0798059083e1cc4000865f001227744a98803009a268c0f18997009e028c05b800501660784267815913fe04344d680230136223409984af165222d40378302809f0e6c20f89530c82058c40184fb00d603f403f888d026612bc594876d077603741b6824a807b03cc4ee8953100601344d189970012041c03f888d026600f4549839b095e1db4126836d16e9011e0238924809b01740308011007e02c40b0804e808f200c006801f008e12b42b8873b0001011e02c803d8022041c01f80b300f600f2020c10f002f03cc00b809501e6005c07c80f3002e01044c9899f0272011c0b780010632197c02689dd0192247a026c0f3002e267c000865f0f5e05642678047094e01044c984270fee00244a6807f1bae196408387bf142e0134398809b021a008a020c05d002e0044083803f0081013e0588052808303cc3fb80f90186025200bc00909ca005c0be809311b2011c216801f16ee003200bc04109ca002400b89dd0002013c4d58065129e197c21684a70cb1013e431805d00c2047c008803f16f209a200bc00900be013c02e806110c600fc03380730eee060c3a8806d02721ebc03c816f09ba015418c8419002e2052036c1d90f9a21ec134832b002f16f400b406780ba002406b804709ba0fa40e681e0809f010402780658012011c0c7404f808224844d5842d009d017e020801100ba26ac008805d1242107c027c4e5004f009c0004041809e004402c80730eee1d440208009000200343b381d8809f0f842728423014a0024020804f00b201b4039404f809e041c0c18093007e1f34046404188460f84272804700e61de43ac83f7008e01cc3bd8755094e108c05280a300d601041dd404f8022029403a404780b20412004c0f3025600240a0804f04ca011c052805f00ea041202fc0f300120504132812b001a12a4588877b0eea0074078811b00b10026004804f014e01fc030404f812603cc095812f095600740788265009e107c02e80591da205043bb83e100ca0e6c392875b0ea2103c2de8067012206a400680b5018e09e2027c0f30256011c05280a704ca007402f8075028201840288863007e013c060407580e61de43ac842d09ca0f841fb405f825601d409784ab00bd01d602380a700c2035c431803f00f6069a02fc0f304ca04ac2728047014a050402f83e1162201b63bc875907ed019e6eb8000808f03cc00f801d01e20994095801100b201cc023877a80cb059c1c7401d801a0024000814300c602444ee8279025603cc13284e5003a017c216816909ba107c06b406384360022030c05d020d017e079826508460502027c0bd009d000e001804e80a3022c027404b825a013a022c121009d00ee5b4804e806f2a0c027402f8d5e013a016c5ff009d00ae2eb804e804302bc3d7800a8037019410340198062003a00acce117f60ecc6724009826a027a002c04d01a20134004801f00a201b400a80190ad6001440b80a2800b014400f8009002a01b400c81c1000a070c2a4801b01ce00840444005800a026200dc0090a92007c00a852100a201b400c81c1003615a40e1856b0a4a127c0168179005600a4059814f010d00b60da802b826e099a00dc05108b2114c0da80fa80331494026854900a2218430e8a1901a600642b6801b00be023a00cc0190a4a1524015401982ee0062015c0610c02013a00dc14f143201342a4856d0056023c01a8405002100560268009003e1524028806d002a218430e802f0036099c0108151029e00b422980d3037a0202016c49f01de018c32a80348037014400a854900da006c22b824500a2002400f861d10c215241a9802d1b1200d407280ef021500be2a4802f058a19141f780cc805f152404c826702a2090c00dcb7901990056027804d0a9201440368193019a0024300819500ea362401a80e50036005428080be80371264322803b006d00560268009032a15246c4803501ca180403a805100da064c066845701560b0403b80be8013007c2a4805100da011400d8c8b1b1200d407a80ed001200bc0c980cd009609740c9845305d6132428080050046035404c82bb0c22095c00a80be809704a43068607019e119c1338bbd013100be02881a503a1002602285490036362422980351916007c02885250ac603ac4f481d101b2) (ReplayFast.packedGroup 4 0x1394588800108ea197c3b581590041003e00780128023197c000400f800e001404880011bae146c078400981e6001c132812b00e61ddc3a880030016001404880011bae277407840078006003c00281450292001c05f801b0005001e079800b015e04e46ca850b007e015a002c00d000a004c09c81890012000c0088145000d003e0c28002800f002400181850012001c0028001001e0bf400980cb0272254c038892480230614003800312a600444924013815e000a008c043003d0026002805101e6018c078800d025612a41328003000e02ec768863f0eee1d6c392809d02822e6c23f813f016a0ada003c0030016000c00480db000d002607983570006004c01584df0d5a190c3238044800f0d5c0b840058016000e0798009000a000c0038011005e00340078125022a139c4658093095201ac0428073085a007c3bd85710eaa3044288401181e6001c0018005001200440fb8145001e024c04a808501be007c00682470ae2049408a88bf085a00ec02440118012051400c40078012000400382fd028d001e0088005000e1304133401181e6001400384c1000600240428da303ee007c387824703fe0034050891f124a245c0eb814501be06b2003c001000a00bc004800f05fa001c07180108007000c02c81068007000c0118025002e)) (q (ReplayFast.packedGroup 2 0x3aac23a876b02b20382006c0070039002600680f3000a001c048863d0016002403e8265025601cc3bd87751bbe007a005c0f3000e02ec001400981e6001c132812b09ca002413c8005004e0242004c0070012002c0a080390095002e001800b01e6001c13283e1000a024427d8003001e1efc3e2877f0256) (ReplayFast.packedGroup 1 0x3cc0038265000a0244001800902820034078864107c2002c27d812b026a139404f80110002375c19987bf0302))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25317 : (runProg 6 (evenMask 217) (s25317,get4 s25317 0) p25317).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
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
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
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
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2091 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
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
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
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
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4171 := (m.poolC true [13, 47] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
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
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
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
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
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
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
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
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 24] [46] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6065 := (m.poolC false [5, 29] [40] 0 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 39] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6180 := (m.poolC false [9, 18] [46] 0 1 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6360 := (m.poolC false [18, 24] [46] 0 1 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 54] [46] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [20, 24, 30] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h56 h64 h71 h78 h84 h88 h92 h93 h112 h118 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u71 := negOk (f:=f) (i:=71) (fun eq => h71 ((cell (p:=z) (x:=6) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s25317 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z4168 u14 14) u78 78),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u118 Z1131 118),(R Z5267 u93 93),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R u118 Z1985 118),Z6849,(R u118 Z1985 118),(R u118 Z1985 118)⟩,(R Z2891 u88 88)⟩,⟨⟨Z180,(R (R (R Z4910 u14 14) u78 78) u93 93),Z180,Z180⟩,⟨Z1326,(R Z5546 u112 112),Z1326,Z1326⟩,⟨(R u43 Z2224 43),(R Z7467 u64 64),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u118 Z3201 118)⟩,⟨⟨(R (R Z401 u71 71) u80 80),(R (R (R Z5092 u14 14) u22 22) u78 78),(R (R Z401 u71 71) u80 80),(R (R Z401 u71 71) u80 80)⟩,⟨Z1532,Z6084,Z1532,Z1532⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7774,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3498⟩,⟨⟨(R u16 Z795 16),(R (R Z5156 u14 14) u78 78),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1731,Z6500,Z1731,Z1731⟩,(R (R Z2679 u84 84) u124 124),Z3763⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R Z4326 u22 22) u93 93),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1159,(R (R Z5341 u84 84) u93 93),Z1159,Z1159⟩,⟨Z2050,(R Z7073 u71 71),Z2050,Z2050⟩,Z2978⟩,⟨⟨(R u65 Z239 65),(R (R Z4963 u22 22) u124 124),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1350,(R (R Z5738 u93 93) u112 112),Z1350,Z1350⟩,⟨(R u43 Z2243 43),(R Z7521 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,Z3252⟩,⟨⟨Z495,(R (R Z5108 u14 14) u78 78),Z495,Z495⟩,⟨Z1576,Z6180,Z1576,Z1576⟩,⟨(R u113 Z2512 113),(R Z7826 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3557⟩,⟨⟨(R Z905 u22 22),(R (R Z5172 u14 14) u78 78),(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u107 Z1819 107),(R Z6597 u64 64),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R u118 Z2770 118),Z3860⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4758 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z1197 u71 71) u88 88),(R Z5419 u22 22),(R (R Z1197 u71 71) u88 88),(R (R Z1197 u71 71) u88 88)⟩,⟨Z2087,Z7197,Z2087,Z2087⟩,(R u43 Z3018 43)⟩,⟨⟨Z296,(R (R Z5060 u14 14) u78 78),Z296,Z296⟩,⟨(R u92 Z1391 92),(R (R (R Z5863 u56 56) u112 112) u124 124),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u45 Z2308 45),(R Z7604 u64 64),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3317⟩,⟨⟨(R u107 Z556 107),(R (R (R Z5124 u14 14) u78 78) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1592,(R Z6348 u64 64),Z1592,Z1592⟩,(R u113 Z2550 113),Z3613⟩,⟨⟨Z980,(R (R (R Z5188 u14 14) u56 56) u78 78),Z980,Z980⟩,⟨Z1873,Z6680,Z1873,Z1873⟩,Z2807,Z3883⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4794 u84 84) u112 112),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1278,(R (R Z5463 u22 22) u93 93),Z1278,Z1278⟩,⟨Z2176,Z7414,Z2176,Z2176⟩,(R u109 Z3134 109)⟩,⟨⟨(R u16 Z358 16),(R (R (R Z5076 u14 14) u78 78) u84 84),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),Z6020,(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R u109 Z2328 109),(R (R Z7672 u64 64) u88 88),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3412⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z5140 u14 14) u78 78) u93 93),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1623,Z6440,Z1623,Z1623⟩,(R u113 Z2604 113),Z3688⟩,⟨⟨Z1008,(R Z5224 u93 93),Z1008,Z1008⟩,⟨(R u45 Z1892 45),Z6784,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2833,(R (R Z4136 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R (R (R Z4174 u14 14) u56 56) u78 78),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1142 u88 88),(R Z5288 u56 56),(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1996,Z6857,Z1996,Z1996⟩,(R u113 Z2924 113)⟩,⟨⟨(R Z190 u84 84),(R (R Z4914 u14 14) u78 78),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R u92 Z1335 92),(R Z5593 u112 112),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u107 Z2229 107),(R Z7489 u88 88),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3207⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R (R Z5096 u14 14) u22 22) u78 78),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1558,(R Z6112 u71 71),Z1558,Z1558⟩,⟨(R u49 Z2491 49),(R Z7781 u64 64),(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3512⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R (R Z5160 u14 14) u78 78) u112 112),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1768,Z6524,Z1768,Z1768⟩,(R u49 Z2699 49),Z3799⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4366 u22 22),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1164,(R Z5362 u84 84),Z1164,Z1164⟩,⟨Z2056,(R (R Z7110 u71 71) u88 88),Z2056,Z2056⟩,Z2990⟩,⟨⟨(R Z269 u14 14),(R Z4991 u93 93),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1360,Z5768,Z1360,Z1360⟩,⟨(R u43 Z2248 43),(R Z7538 u64 64),(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3261⟩,⟨⟨Z505,(R (R (R Z5112 u14 14) u78 78) u124 124),Z505,Z505⟩,⟨Z1580,Z6208,Z1580,Z1580⟩,(R u113 Z2516 113),Z3575⟩,⟨⟨Z926,(R (R Z5176 u14 14) u78 78),Z926,Z926⟩,⟨Z1833,Z6604,Z1833,Z1833⟩,(R u118 Z2775 118),Z3864⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z4762 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1207,(R Z5431 u22 22),Z1207,Z1207⟩,⟨(R Z2096 u112 112),(R (R Z7237 u64 64) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,(R u107 Z3044 107)⟩,⟨⟨Z308,(R (R Z5064 u14 14) u78 78),Z308,Z308⟩,⟨(R u92 Z1395 92),Z5972,(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2314 109),(R Z7640 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3324⟩,⟨⟨(R u16 Z576 16),(R (R Z5128 u14 14) u78 78),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1605,Z6368,Z1605,Z1605⟩,(R u118 (R u113 Z2554 113) 118),Z3618⟩,⟨⟨(R Z985 u84 84),(R (R Z5192 u14 14) u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨Z1878,(R Z6710 u64 64),Z1878,Z1878⟩,(R Z2812 u56 56),(R (R Z3978 u14 14) u78 78)⟩⟩,⟨⟨⟨(R Z139 u71 71),(R (R Z4854 u93 93) u112 112),(R Z139 u71 71),(R Z139 u71 71)⟩,⟨Z1304,(R (R Z5478 u22 22) u124 124),Z1304,Z1304⟩,⟨Z2201,(R Z7429 u88 88),Z2201,Z2201⟩,(R u109 Z3145 109)⟩,⟨⟨Z363,(R (R (R Z5080 u14 14) u78 78) u84 84),Z363,Z363⟩,⟨Z1474,Z6036,Z1474,Z1474⟩,⟨(R u45 Z2334 45),(R (R Z7687 u64 64) u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩,⟨⟨(R (R Z772 u71 71) u80 80),(R (R (R (R Z5144 u14 14) u56 56) u78 78) u93 93),(R (R Z772 u71 71) u80 80),(R (R Z772 u71 71) u80 80)⟩,⟨(R u16 Z1628 16),(R Z6460 u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,(R u113 Z2616 113),Z3713⟩,⟨⟨(R Z1064 u22 22),Z5234,(R Z1064 u22 22),(R Z1064 u22 22)⟩,⟨(R u109 Z1931 109),(R Z6794 u88 88),(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2837,(R (R Z4144 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4182 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1151,(R (R Z5307 u56 56) u124 124),Z1151,Z1151⟩,⟨Z2018,Z6871,Z2018,Z2018⟩,Z2942⟩,⟨⟨(R u1 Z200 1),(R (R (R Z4918 u14 14) u78 78) u124 124),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1342,(R Z5645 u112 112),Z1342,Z1342⟩,⟨(R u107 Z2234 107),(R Z7500 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R Z3235 u64 64)⟩,⟨⟨(R u65 Z446 65),(R (R (R Z5100 u14 14) u22 22) u78 78),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z6136 u71 71),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u49 Z2496 49),Z7788,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3524⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5164 u14 14) u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1778,Z6569,Z1778,Z1778⟩,(R u118 (R u113 Z2713 113) 118),Z3824⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z4740 u93 93),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1168,(R (R Z5378 u56 56) u84 84),Z1168,Z1168⟩,⟨Z2064,(R Z7140 u71 71),Z2064,Z2064⟩,(R Z2994 u124 124)⟩,⟨⟨(R (R Z273 u14 14) u22 22),(R Z5018 u124 124),(R (R Z273 u14 14) u22 22),(R (R Z273 u14 14) u22 22)⟩,⟨(R Z1381 u28 28),(R Z5797 u112 112),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2252 43),(R Z7567 u88 88),(R u43 Z2252 43),(R u43 Z2252 43)⟩,Z3294⟩,⟨⟨(R u43 Z519 43),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1584,(R Z6304 u88 88),Z1584,Z1584⟩,(R u113 Z2521 113),Z3591⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5180 u14 14) u78 78) u124 124),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨Z1850,Z6624,Z1850,Z1850⟩,(R u118 Z2779 118),Z3874⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4766 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R Z1223 u22 22) u56 56),(R Z5437 u22 22),(R (R Z1223 u22 22) u56 56),(R (R Z1223 u22 22) u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7260,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R (R Z3074 u28 28) u64 64)⟩,⟨⟨Z323,(R (R (R Z5068 u14 14) u78 78) u112 112),Z323,Z323⟩,⟨(R u92 Z1442 92),Z5988,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u109 Z2319 109),(R Z7654 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3357⟩,⟨⟨(R u92 Z605 92),(R (R Z5132 u14 14) u78 78),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1615,(R Z6397 u64 64),Z1615,Z1615⟩,(R u113 Z2558 113),Z3639⟩,⟨⟨Z992,(R (R Z5204 u56 56) u84 84),Z992,Z992⟩,⟨Z1883,Z6725,Z1883,Z1883⟩,Z2818,(R Z4062 u22 22)⟩⟩,⟨⟨⟨Z162,(R Z4885 u56 56),Z162,Z162⟩,⟨Z1312,(R (R Z5507 u22 22) u124 124),Z1312,Z1312⟩,⟨Z2205,Z7442,Z2205,Z2205⟩,(R Z3181 u64 64)⟩,⟨⟨(R u16 Z367 16),(R (R (R (R Z5084 u14 14) u56 56) u78 78) u84 84),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1487,(R Z6053 u88 88),Z1487,Z1487⟩,⟨(R u109 Z2361 109),Z7707,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3467⟩,⟨⟨(R Z776 u71 71),(R (R Z5148 u14 14) u78 78),(R Z776 u71 71),(R Z776 u71 71)⟩,⟨(R u92 Z1652 92),(R Z6466 u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,Z2648,Z3735⟩,⟨⟨(R Z1090 u93 93),Z5245,(R Z1090 u93 93),(R Z1090 u93 93)⟩,⟨Z1950,Z6812,Z1950,Z1950⟩,(R u118 Z2868 118),(R (R Z4152 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4262 u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1155,(R Z5328 u84 84),Z1155,Z1155⟩,⟨(R Z2046 u71 71),(R (R Z6889 u71 71) u88 88),(R Z2046 u71 71),(R Z2046 u71 71)⟩,Z2962⟩,⟨⟨(R u65 Z225 65),(R (R Z4955 u22 22) u93 93),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u92 Z1346 92),Z5666,(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2238 107),(R Z7507 u88 88),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z3241⟩,⟨⟨(R Z480 u14 14),(R (R (R Z5104 u14 14) u78 78) u93 93),(R Z480 u14 14),(R Z480 u14 14)⟩,⟨Z1572,(R Z6152 u71 71),Z1572,Z1572⟩,⟨(R u113 Z2508 113),(R Z7796 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3546⟩,⟨⟨Z883,(R (R (R Z5168 u14 14) u56 56) u78 78),Z883,Z883⟩,⟨Z1784,Z6580,Z1784,Z1784⟩,(R u118 Z2762 118),Z3848⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z4754 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1189,(R (R Z5399 u56 56) u84 84),Z1189,Z1189⟩,⟨Z2079,(R (R Z7151 u64 64) u71 71),Z2079,Z2079⟩,(R Z2998 u124 124)⟩,⟨⟨Z286,(R Z5053 u56 56),Z286,Z286⟩,⟨(R u92 Z1387 92),(R Z5819 u56 56),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2299 45),Z7580,(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R Z3312 u124 124)⟩,⟨⟨(R u107 Z545 107),(R (R Z5120 u14 14) u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1588,Z6332,Z1588,Z1588⟩,(R u49 Z2530 49),Z3598⟩,⟨⟨Z941,(R (R (R (R Z5184 u14 14) u78 78) u112 112) u124 124),Z941,Z941⟩,⟨Z1859,(R Z6652 u64 64),Z1859,Z1859⟩,(R u118 Z2783 118),Z3879⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z4780 u56 56),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1254,(R Z5442 u22 22),Z1254,Z1254⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z7292 u64 64),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3105⟩,⟨⟨Z354,(R (R Z5072 u14 14) u78 78),Z354,Z354⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),Z6006,(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u109 Z2324 109),(R (R Z7659 u64 64) u88 88),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3376⟩,⟨⟨Z618,(R (R Z5136 u14 14) u78 78),Z618,Z618⟩,⟨(R Z1619 u93 93),Z6420,(R Z1619 u93 93),(R Z1619 u93 93)⟩,(R u49 Z2587 49),Z3672⟩,⟨⟨Z999,(R Z5216 u22 22),Z999,Z999⟩,⟨Z1887,(R (R Z6747 u64 64) u71 71),Z1887,Z1887⟩,Z2823,(R (R (R Z4128 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z172,(R (R (R Z4906 u14 14) u22 22) u78 78),Z172,Z172⟩,⟨Z1316,(R Z5532 u93 93),Z1316,Z1316⟩,⟨(R u43 Z2213 43),Z7456,(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R u118 Z3193 118)⟩,⟨⟨Z372,(R (R (R Z5088 u14 14) u22 22) u78 78),Z372,Z372⟩,⟨Z1519,Z6070,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7732 u64 64),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3491⟩,⟨⟨(R u16 Z785 16),(R (R (R Z5152 u14 14) u78 78) u112 112),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6484 u88 88),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R Z2675 u124 124),Z3759⟩,⟨⟨Z1127,(R Z5254 u56 56),Z1127,Z1127⟩,⟨(R u118 Z1975 118),(R Z6824 u88 88),(R u118 Z1975 118),(R u118 Z1975 118)⟩,(R u118 Z2877 118),(R (R Z4160 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z4170 u14 14) u78 78) u112 112),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u118 Z1139 118),(R Z5273 u56 56),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u118 Z1986 118),Z6850,(R u118 Z1986 118),(R u118 Z1986 118)⟩,Z2893⟩,⟨⟨Z182,(R (R Z4911 u14 14) u78 78),Z182,Z182⟩,⟨Z1327,Z5550,Z1327,Z1327⟩,⟨(R u43 Z2225 43),(R Z7478 u64 64),(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u118 Z3202 118)⟩,⟨⟨(R (R Z402 u71 71) u88 88),(R (R (R Z5093 u14 14) u22 22) u78 78),(R (R Z402 u71 71) u88 88),(R (R Z402 u71 71) u88 88)⟩,⟨(R (R Z1540 u14 14) u22 22),Z6092,(R (R Z1540 u14 14) u22 22),(R (R Z1540 u14 14) u22 22)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z7775 u64 64),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3500⟩,⟨⟨(R u16 Z796 16),(R (R Z5157 u14 14) u78 78),(R u16 Z796 16),(R u16 Z796 16)⟩,⟨Z1742,Z6501,Z1742,Z1742⟩,(R (R Z2680 u84 84) u124 124),Z3764⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R Z4328 u22 22) u93 93),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1160,(R (R Z5347 u84 84) u112 112),Z1160,Z1160⟩,⟨Z2051,(R Z7087 u71 71),Z2051,Z2051⟩,Z2979⟩,⟨⟨(R Z244 u71 71),(R Z4968 u93 93),(R Z244 u71 71),(R Z244 u71 71)⟩,⟨Z1352,(R Z5752 u93 93),Z1352,Z1352⟩,⟨(R u43 Z2245 43),Z7531,(R u43 Z2245 43),(R u43 Z2245 43)⟩,Z3255⟩,⟨⟨Z499,(R (R Z5109 u14 14) u78 78),Z499,Z499⟩,⟨Z1577,Z6184,Z1577,Z1577⟩,⟨(R u113 Z2513 113),(R Z7842 u64 64),(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3566⟩,⟨⟨(R Z906 u22 22),(R (R (R Z5173 u14 14) u78 78) u112 112),(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u107 Z1827 107),(R Z6598 u64 64),(R u107 Z1827 107),(R u107 Z1827 107)⟩,(R u118 Z2771 118),Z3861⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z4759 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z1198 u71 71) u88 88),(R (R Z5420 u22 22) u93 93),(R (R Z1198 u71 71) u88 88),(R (R Z1198 u71 71) u88 88)⟩,⟨Z2088,Z7200,Z2088,Z2088⟩,(R u107 Z3037 107)⟩,⟨⟨(R Z297 u78 78),(R (R Z5061 u14 14) u78 78),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u92 Z1392 92),Z5956,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u45 Z2309 45),(R Z7611 u64 64),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3318⟩,⟨⟨(R u107 Z557 107),(R (R Z5125 u14 14) u78 78),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1593,Z6352,Z1593,Z1593⟩,(R u113 Z2551 113),Z3614⟩,⟨⟨Z981,(R (R (R Z5189 u14 14) u56 56) u78 78),Z981,Z981⟩,⟨Z1875,Z6684,Z1875,Z1875⟩,(R Z2809 u56 56),Z3884⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z4795 u56 56) u84 84),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1279,(R Z5475 u22 22),Z1279,Z1279⟩,⟨Z2178,(R Z7422 u64 64),Z2178,Z2178⟩,(R u109 Z3137 109)⟩,⟨⟨Z359,(R (R (R (R Z5077 u14 14) u78 78) u84 84) u93 93),Z359,Z359⟩,⟨Z1467,Z6024,Z1467,Z1467⟩,⟨(R u45 Z2330 45),(R (R Z7677 u64 64) u88 88),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3415⟩,⟨⟨Z724,(R (R (R Z5141 u14 14) u78 78) u93 93),Z724,Z724⟩,⟨(R Z1624 u93 93),Z6444,(R Z1624 u93 93),(R Z1624 u93 93)⟩,(R u113 Z2605 113),Z3707⟩,⟨⟨(R Z1014 u28 28),Z5225,(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨(R u109 Z1918 109),Z6787,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2834,(R (R Z4138 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z4176 u14 14) u56 56) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1148,(R Z5294 u56 56),Z1148,Z1148⟩,⟨Z2006,(R Z6862 u64 64),Z2006,Z2006⟩,(R u113 Z2928 113)⟩,⟨⟨(R Z191 u84 84),(R (R Z4915 u14 14) u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R u92 Z1336 92),Z5597,(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2230 107),Z7490,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3211⟩,⟨⟨Z406,(R (R (R (R Z5097 u14 14) u22 22) u78 78) u112 112),Z406,Z406⟩,⟨Z1560,(R Z6116 u71 71),Z1560,Z1560⟩,⟨(R u49 Z2492 49),Z7782,(R u49 Z2492 49),(R u49 Z2492 49)⟩,Z3517⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5161 u14 14) u56 56) u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,Z6528,Z1771,Z1771⟩,(R u49 Z2700 49),Z3800⟩⟩,⟨⟨⟨Z35,Z4422,Z35,Z35⟩,⟨Z1165,(R (R Z5363 u84 84) u93 93),Z1165,Z1165⟩,⟨Z2058,(R (R Z7112 u71 71) u88 88),Z2058,Z2058⟩,Z2991⟩,⟨⟨(R Z270 u22 22),Z4992,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1371,(R Z5770 u56 56),Z1371,Z1371⟩,⟨(R u43 Z2249 43),Z7541,(R u43 Z2249 43),(R u43 Z2249 43)⟩,Z3262⟩,⟨⟨(R Z506 u78 78),(R (R Z5113 u14 14) u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1581,Z6216,Z1581,Z1581⟩,(R u113 Z2517 113),Z3578⟩,⟨⟨Z927,(R (R Z5177 u14 14) u78 78),Z927,Z927⟩,⟨Z1837,Z6608,Z1837,Z1837⟩,(R u118 Z2776 118),Z3866⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z4763 u14 14) u78 78) u112 112),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1209,(R (R Z5432 u22 22) u93 93),Z1209,Z1209⟩,⟨(R Z2097 u112 112),Z7239,(R Z2097 u112 112),(R Z2097 u112 112)⟩,(R u107 Z3045 107)⟩,⟨⟨Z310,(R (R Z5065 u14 14) u78 78),Z310,Z310⟩,⟨Z1397,Z5976,Z1397,Z1397⟩,⟨(R u109 Z2315 109),(R (R Z7642 u64 64) u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3326⟩,⟨⟨(R Z589 u28 28),(R (R Z5129 u14 14) u78 78),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1606,Z6372,Z1606,Z1606⟩,(R u118 (R u113 Z2555 113) 118),Z3619⟩,⟨⟨(R Z986 u84 84),(R (R Z5197 u84 84) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1879,(R Z6712 u64 64),Z1879,Z1879⟩,Z2815,(R (R Z3980 u14 14) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z4864 u56 56),Z141,Z141⟩,⟨(R Z1305 u93 93),(R (R Z5485 u22 22) u124 124),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2202,(R (R Z7433 u64 64) u88 88),Z2202,Z2202⟩,Z3158⟩,⟨⟨(R u16 Z364 16),(R (R (R Z5081 u14 14) u78 78) u84 84),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1475,Z6044,Z1475,Z1475⟩,⟨(R u45 Z2335 45),Z7697,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3463⟩,⟨⟨(R Z773 u80 80),(R (R (R (R Z5145 u14 14) u78 78) u93 93) u124 124),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u16 Z1633 16),(R Z6461 u88 88),(R u16 Z1633 16),(R u16 Z1633 16)⟩,(R u113 Z2617 113),Z3719⟩,⟨⟨(R Z1065 u22 22),Z5241,(R Z1065 u22 22),(R Z1065 u22 22)⟩,⟨Z1939,Z6800,Z1939,Z1939⟩,Z2838,(R (R (R Z4146 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4184 u14 14) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1152,(R Z5308 u56 56),Z1152,Z1152⟩,⟨Z2020,Z6872,Z2020,Z2020⟩,Z2946⟩,⟨⟨(R u1 Z206 1),(R (R Z4919 u14 14) u78 78),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1343,(R Z5653 u93 93),Z1343,Z1343⟩,⟨(R u107 Z2235 107),(R Z7501 u88 88),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R Z3236 u64 64)⟩,⟨⟨(R u65 Z449 65),(R (R (R Z5101 u14 14) u22 22) u78 78),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z6140 u71 71),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨(R u49 Z2499 49),(R Z7790 u64 64),(R u49 Z2499 49),(R u49 Z2499 49)⟩,Z3525⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z5165 u14 14) u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1780,Z6572,Z1780,Z1780⟩,(R u118 (R u113 Z2714 113) 118),Z3825⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4751 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1173,(R Z5381 u84 84),Z1173,Z1173⟩,⟨Z2067,(R Z7142 u71 71),Z2067,Z2067⟩,(R Z2995 u124 124)⟩,⟨⟨Z276,(R Z5042 u112 112),Z276,Z276⟩,⟨(R Z1382 u28 28),(R Z5798 u56 56),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u107 Z2270 107),(R Z7569 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,Z3299⟩,⟨⟨(R u43 Z522 43),(R (R Z5117 u14 14) u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1585,Z6308,Z1585,Z1585⟩,Z2522,Z3593⟩,⟨⟨(R Z933 u84 84),(R (R Z5181 u14 14) u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨Z1853,(R Z6626 u64 64),Z1853,Z1853⟩,(R u118 Z2780 118),Z3875⟩⟩,⟨⟨⟨Z87,(R (R Z4767 u14 14) u78 78),Z87,Z87⟩,⟨(R (R Z1224 u22 22) u56 56),(R (R Z5438 u22 22) u112 112),(R (R Z1224 u22 22) u56 56),(R (R Z1224 u22 22) u56 56)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7263,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R (R Z3075 u28 28) u64 64)⟩,⟨⟨Z324,(R (R (R Z5069 u14 14) u56 56) u78 78),Z324,Z324⟩,⟨(R u92 Z1445 92),Z5996,(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u109 Z2320 109),(R Z7655 u88 88),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3372⟩,⟨⟨(R u92 Z607 92),(R (R (R Z5133 u14 14) u78 78) u112 112),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1616,(R Z6400 u64 64),Z1616,Z1616⟩,Z2575,Z3641⟩,⟨⟨Z993,(R Z5207 u84 84),Z993,Z993⟩,⟨Z1884,(R (R Z6736 u71 71) u88 88),Z1884,Z1884⟩,Z2820,(R (R Z4122 u14 14) u78 78)⟩⟩,⟨⟨⟨Z164,(R (R Z4894 u56 56) u112 112),Z164,Z164⟩,⟨Z1313,Z5511,Z1313,Z1313⟩,⟨Z2206,(R Z7443 u64 64),Z2206,Z2206⟩,(R (R Z3182 u54 54) u64 64)⟩,⟨⟨Z369,(R (R (R (R Z5085 u14 14) u78 78) u84 84) u124 124),Z369,Z369⟩,⟨Z1489,(R Z6056 u88 88),Z1489,Z1489⟩,⟨(R u109 Z2363 109),Z7709,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3469⟩,⟨⟨(R u16 Z782 16),(R (R Z5149 u14 14) u78 78),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R u92 Z1658 92),(R Z6468 u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,(R Z2651 u56 56),Z3739⟩,⟨⟨Z1091,(R Z5247 u93 93),Z1091,Z1091⟩,⟨Z1956,(R Z6820 u88 88),Z1956,Z1956⟩,(R u118 Z2869 118),(R (R Z4154 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z4274 u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1156,(R (R Z5329 u84 84) u93 93),Z1156,Z1156⟩,⟨(R Z2047 u71 71),(R Z6895 u71 71),(R Z2047 u71 71),(R Z2047 u71 71)⟩,Z2965⟩,⟨⟨(R u65 Z226 65),(R Z4957 u22 22),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u92 Z1347 92),Z5671,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2239 107),(R Z7510 u88 88),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z3244⟩,⟨⟨(R Z484 u14 14),(R (R Z5105 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1573,(R Z6160 u71 71),Z1573,Z1573⟩,⟨(R u113 Z2509 113),(R Z7811 u64 64),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3547⟩,⟨⟨Z898,(R (R (R Z5169 u14 14) u78 78) u124 124),Z898,Z898⟩,⟨(R u43 Z1789 43),Z6584,(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u118 Z2764 118),Z3854⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z4755 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1192,(R (R Z5410 u84 84) u112 112),Z1192,Z1192⟩,⟨Z2081,(R (R Z7162 u64 64) u71 71),Z2081,Z2081⟩,Z2999⟩,⟨⟨Z289,(R (R (R Z5057 u14 14) u78 78) u84 84),Z289,Z289⟩,⟨(R u92 Z1388 92),(R (R Z5828 u56 56) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2300 45),(R Z7587 u64 64),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R (R Z3313 u112 112) u124 124)⟩,⟨⟨(R u107 Z547 107),(R (R Z5121 u14 14) u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1589,Z6340,Z1589,Z1589⟩,(R u49 Z2531 49),Z3601⟩,⟨⟨Z957,(R (R (R Z5185 u14 14) u78 78) u112 112),Z957,Z957⟩,⟨Z1862,Z6656,Z1862,Z1862⟩,(R u118 Z2785 118),Z3880⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4784 u22 22) u84 84),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1255,(R (R Z5451 u22 22) u124 124),Z1255,Z1255⟩,⟨Z2155,(R Z7399 u88 88),Z2155,Z2155⟩,(R u45 Z3108 45)⟩,⟨⟨(R u16 Z355 16),(R (R (R (R Z5073 u14 14) u22 22) u78 78) u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R u92 Z1462 92) u124 124),Z6007,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u109 Z2325 109),(R Z7664 u88 88),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3378⟩,⟨⟨(R u45 Z634 45),(R (R Z5137 u14 14) u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1620 u93 93),Z6424,(R Z1620 u93 93),(R Z1620 u93 93)⟩,(R u49 Z2588 49),Z3680⟩,⟨⟨Z1001,(R (R Z5219 u22 22) u124 124),Z1001,Z1001⟩,⟨Z1888,Z6758,Z1888,Z1888⟩,Z2828,(R (R (R Z4130 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z174,(R (R Z4907 u14 14) u78 78),Z174,Z174⟩,⟨Z1317,(R Z5541 u93 93),Z1317,Z1317⟩,⟨(R u43 Z2214 43),Z7458,(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R u118 Z3195 118)⟩,⟨⟨(R u16 Z373 16),(R (R (R Z5089 u14 14) u22 22) u78 78),(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1520,Z6072,Z1520,Z1520⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7770,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3493⟩,⟨⟨(R u16 Z786 16),(R (R (R Z5153 u14 14) u56 56) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z6488 u88 88),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R (R Z2676 u84 84) u124 124),Z3760⟩,⟨⟨(R u118 Z1128 118),Z5257,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1976,(R (R Z6828 u64 64) u88 88),Z1976,Z1976⟩,(R u118 Z2878 118),(R (R Z4162 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4171 u14 14) u78 78) u112 112),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u118 Z1140 118),Z5276,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u118 Z1988 118),Z6851,(R u118 Z1988 118),(R u118 Z1988 118)⟩,(R u49 Z2902 49)⟩,⟨⟨Z185,(R (R Z4912 u14 14) u78 78),Z185,Z185⟩,⟨(R Z1333 u28 28),(R (R Z5577 u56 56) u112 112),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u107 Z2227 107),(R Z7482 u64 64),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z3203⟩,⟨⟨(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z5094 u14 14) u22 22) u78 78),(R (R (R Z403 u71 71) u80 80) u88 88),(R (R (R Z403 u71 71) u80 80) u88 88)⟩,⟨(R (R Z1545 u14 14) u22 22),Z6096,(R (R Z1545 u14 14) u22 22),(R (R Z1545 u14 14) u22 22)⟩,⟨(R Z2456 u64 64),Z7776,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3501⟩,⟨⟨(R u16 Z797 16),(R (R Z5158 u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨Z1754,Z6504,Z1754,Z1754⟩,Z2681,Z3794⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z4340 u22 22),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1162,(R (R Z5352 u84 84) u93 93),Z1162,Z1162⟩,⟨Z2053,(R Z7098 u71 71),Z2053,Z2053⟩,Z2982⟩,⟨⟨Z247,Z4969,Z247,Z247⟩,⟨Z1353,Z5754,Z1353,Z1353⟩,⟨(R u43 Z2246 43),Z7534,(R u43 Z2246 43),(R u43 Z2246 43)⟩,Z3258⟩,⟨⟨Z500,(R (R (R Z5110 u14 14) u78 78) u112 112),Z500,Z500⟩,⟨Z1578,(R Z6188 u88 88),Z1578,Z1578⟩,⟨(R u113 Z2514 113),(R Z7848 u64 64),(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3572⟩,⟨⟨Z907,(R (R (R Z5174 u14 14) u56 56) u78 78),Z907,Z907⟩,⟨(R u107 Z1828 107),(R Z6599 u64 64),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R u118 Z2773 118),Z3862⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4760 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1199 u71 71) u88 88),(R (R Z5426 u22 22) u112 112),(R (R Z1199 u71 71) u88 88),(R (R Z1199 u71 71) u88 88)⟩,⟨Z2091,(R Z7201 u64 64),Z2091,Z2091⟩,(R u107 Z3041 107)⟩,⟨⟨(R Z298 u78 78),(R (R (R Z5062 u14 14) u78 78) u93 93),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u92 Z1393 92),(R Z5960 u71 71),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u45 Z2312 45),(R Z7632 u64 64),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3319⟩,⟨⟨(R u107 Z558 107),(R (R Z5126 u14 14) u78 78),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1603,(R Z6356 u88 88),Z1603,Z1603⟩,(R u113 Z2552 113),Z3615⟩,⟨⟨(R Z983 u84 84),(R (R (R Z5190 u14 14) u78 78) u124 124),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨Z1876,(R Z6688 u64 64),Z1876,Z1876⟩,(R Z2810 u56 56),Z3885⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4806 u22 22),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1301 u93 93),(R (R Z5476 u22 22) u112 112),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2195,(R Z7425 u88 88),Z2195,Z2195⟩,(R u109 Z3139 109)⟩,⟨⟨(R u16 Z361 16),(R (R (R Z5078 u14 14) u78 78) u84 84),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1468,(R Z6028 u64 64),Z1468,Z1468⟩,⟨(R u45 Z2331 45),(R (R Z7681 u64 64) u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3417⟩,⟨⟨(R u16 Z732 16),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1625,(R Z6448 u64 64),Z1625,Z1625⟩,(R u113 Z2613 113),Z3708⟩,⟨⟨Z1042,(R Z5231 u56 56),Z1042,Z1042⟩,⟨(R u109 Z1925 109),Z6788,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2835,(R (R Z4140 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z4178 u14 14) u78 78) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1149,(R Z5300 u124 124),Z1149,Z1149⟩,⟨Z2012,Z6863,Z2012,Z2012⟩,(R u113 Z2934 113)⟩,⟨⟨Z194,(R (R (R Z4916 u14 14) u78 78) u112 112),Z194,Z194⟩,⟨(R u92 Z1337 92),(R Z5638 u112 112),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2232 107),Z7493,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R Z3232 u64 64)⟩,⟨⟨(R u1 Z414 1),(R (R (R (R Z5098 u14 14) u22 22) u56 56) u78 78),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1563,(R Z6120 u71 71),Z1563,Z1563⟩,⟨(R u49 Z2493 49),Z7784,(R u49 Z2493 49),(R u49 Z2493 49)⟩,Z3519⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5162 u14 14) u78 78) u124 124),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R Z6530 u64 64),Z1772,Z1772⟩,(R u118 (R u113 Z2708 113) 118),Z3818⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4426 u93 93),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1166,(R (R (R Z5368 u84 84) u93 93) u112 112),Z1166,Z1166⟩,⟨Z2060,(R (R (R Z7117 u64 64) u71 71) u88 88),Z2060,Z2060⟩,Z2992⟩,⟨⟨(R (R Z271 u14 14) u22 22),(R Z5002 u93 93),(R (R Z271 u14 14) u22 22),(R (R Z271 u14 14) u22 22)⟩,⟨Z1372,(R (R Z5779 u56 56) u112 112),Z1372,Z1372⟩,⟨(R u43 Z2250 43),(R Z7545 u64 64),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3263⟩,⟨⟨(R Z510 u78 78),(R (R Z5114 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1582,(R Z6232 u64 64),Z1582,Z1582⟩,(R u113 Z2518 113),Z3579⟩,⟨⟨(R Z930 u84 84),(R (R (R Z5178 u14 14) u78 78) u112 112),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1838,Z6612,Z1838,Z1838⟩,(R u118 Z2777 118),Z3868⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z4764 u14 14) u56 56) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1218,(R Z5434 u22 22),Z1218,Z1218⟩,⟨(R Z2099 u112 112),Z7246,(R Z2099 u112 112),(R Z2099 u112 112)⟩,(R Z3047 u124 124)⟩,⟨⟨Z320,(R (R Z5066 u14 14) u78 78),Z320,Z320⟩,⟨Z1412,Z5980,Z1412,Z1412⟩,⟨(R u109 Z2316 109),(R Z7652 u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3352⟩,⟨⟨(R u92 Z594 92),(R (R Z5130 u14 14) u78 78),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1607,Z6384,Z1607,Z1607⟩,(R u113 Z2556 113),Z3620⟩,⟨⟨Z988,(R Z5198 u84 84),Z988,Z988⟩,⟨Z1881,(R Z6713 u71 71),Z1881,Z1881⟩,Z2816,(R (R Z4050 u14 14) u78 78)⟩⟩,⟨⟨⟨Z160,(R Z4872 u56 56),Z160,Z160⟩,⟨(R Z1306 u93 93),(R (R (R Z5500 u22 22) u112 112) u124 124),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2203,Z7435,Z2203,Z2203⟩,(R (R Z3179 u54 54) u64 64)⟩,⟨⟨Z365,(R (R (R Z5082 u14 14) u78 78) u84 84),Z365,Z365⟩,⟨Z1477,Z6048,Z1477,Z1477⟩,⟨(R u45 Z2337 45),Z7703,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3464⟩,⟨⟨(R (R Z774 u71 71) u80 80),(R (R (R Z5146 u14 14) u78 78) u93 93),(R (R Z774 u71 71) u80 80),(R (R Z774 u71 71) u80 80)⟩,⟨(R u16 Z1639 16),(R Z6462 u88 88),(R u16 Z1639 16),(R u16 Z1639 16)⟩,Z2626,Z3722⟩,⟨⟨Z1071,(R Z5243 u56 56),Z1071,Z1071⟩,⟨Z1943,Z6801,Z1943,Z1943⟩,Z2839,(R (R (R Z4148 u14 14) u78 78) u93 93)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z4186 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1153,(R Z5310 u124 124),Z1153,Z1153⟩,⟨Z2043,(R Z6873 u64 64),Z2043,Z2043⟩,Z2958⟩,⟨⟨(R u1 Z211 1),(R (R Z4920 u14 14) u78 78),(R u1 Z211 1),(R u1 Z211 1)⟩,⟨(R u92 Z1344 92),(R (R Z5658 u93 93) u112 112),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2236 107),(R Z7503 u88 88),(R u107 Z2236 107),(R u107 Z2236 107)⟩,Z3238⟩,⟨⟨Z455,(R (R Z5102 u14 14) u78 78),Z455,Z455⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z6144 u71 71),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u113 Z2506 113),Z7794,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3540⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z5166 u14 14) u78 78),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1781,Z6576,Z1781,Z1781⟩,(R u113 Z2720 113),Z3830⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R (R Z4752 u14 14) u78 78) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1185,(R (R Z5392 u84 84) u112 112),Z1185,Z1185⟩,⟨Z2076,(R (R Z7144 u64 64) u71 71),Z2076,Z2076⟩,(R Z2996 u124 124)⟩,⟨⟨Z277,(R Z5044 u124 124),Z277,Z277⟩,⟨(R Z1383 u28 28),(R (R Z5807 u56 56) u112 112),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u107 Z2272 107),(R Z7570 u88 88),(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3305⟩,⟨⟨(R u43 Z531 43),(R (R Z5118 u14 14) u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1586,Z6316,Z1586,Z1586⟩,(R u49 Z2525 49),Z3595⟩,⟨⟨Z934,(R (R Z5182 u14 14) u78 78),Z934,Z934⟩,⟨Z1856,(R Z6628 u64 64),Z1856,Z1856⟩,(R u118 Z2781 118),Z3876⟩⟩,⟨⟨⟨Z88,(R Z4769 u22 22),Z88,Z88⟩,⟨(R (R Z1225 u22 22) u56 56),(R (R Z5439 u22 22) u56 56),(R (R Z1225 u22 22) u56 56),(R (R Z1225 u22 22) u56 56)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z7264 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R (R Z3077 u28 28) u64 64)⟩,⟨⟨Z325,(R (R (R Z5070 u14 14) u78 78) u124 124),Z325,Z325⟩,⟨(R u92 Z1451 92),Z6000,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u109 Z2321 109),(R Z7657 u88 88),(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3373⟩,⟨⟨(R u92 Z611 92),(R (R (R Z5134 u14 14) u56 56) u78 78),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1617,(R Z6404 u88 88),Z1617,Z1617⟩,(R u49 Z2576 49),Z3654⟩,⟨⟨Z995,(R Z5209 u22 22),Z995,Z995⟩,⟨Z1885,(R Z6739 u71 71),Z1885,Z1885⟩,Z2821,(R (R Z4124 u14 14) u78 78)⟩⟩,⟨⟨⟨Z166,(R (R Z4904 u14 14) u78 78),Z166,Z166⟩,⟨Z1314,(R Z5521 u93 93),Z1314,Z1314⟩,⟨(R u43 Z2210 43),Z7453,(R u43 Z2210 43),(R u43 Z2210 43)⟩,(R (R Z3184 u54 54) u64 64)⟩,⟨⟨(R u16 Z370 16),(R (R (R Z5086 u14 14) u78 78) u84 84),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1490,Z6065,Z1490,Z1490⟩,⟨Z2382,(R Z7711 u64 64),Z2382,Z2382⟩,Z3488⟩,⟨⟨(R u16 Z783 16),(R (R Z5150 u14 14) u78 78),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u92 Z1664 92),(R Z6469 u88 88),(R u92 Z1664 92),(R u92 Z1664 92)⟩,Z2660,Z3756⟩,⟨⟨(R Z1093 u93 93),Z5248,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1965,(R Z6821 u88 88),Z1965,Z1965⟩,Z2871,(R (R Z4156 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4314 u22 22),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1157,(R (R Z5336 u56 56) u84 84),Z1157,Z1157⟩,⟨(R Z2048 u71 71),(R Z6976 u88 88),(R Z2048 u71 71),(R Z2048 u71 71)⟩,Z2968⟩,⟨⟨(R u65 Z227 65),(R Z4960 u22 22),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u92 Z1348 92),(R Z5701 u112 112),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2240 107),(R (R Z7511 u64 64) u88 88),(R u107 Z2240 107),(R u107 Z2240 107)⟩,Z3246⟩,⟨⟨Z488,(R (R Z5106 u14 14) u78 78),Z488,Z488⟩,⟨Z1574,(R (R Z6168 u64 64) u71 71),Z1574,Z1574⟩,⟨(R u113 Z2510 113),(R Z7816 u64 64),(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3550⟩,⟨⟨Z899,(R (R Z5170 u14 14) u78 78),Z899,Z899⟩,⟨(R u107 Z1815 107),Z6592,(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u118 Z2768 118),Z3858⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z4756 u14 14) u78 78),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z1195 u71 71) u88 88),(R (R Z5414 u56 56) u84 84),(R (R Z1195 u71 71) u88 88),(R (R Z1195 u71 71) u88 88)⟩,⟨Z2082,Z7191,Z2082,Z2082⟩,(R u43 Z3005 43)⟩,⟨⟨(R Z294 u78 78),(R (R (R Z5058 u14 14) u22 22) u78 78),(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u92 Z1389 92),(R (R Z5843 u56 56) u112 112),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2301 45),Z7600,(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R (R Z3315 u112 112) u124 124)⟩,⟨⟨(R u107 Z548 107),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1590,Z6344,Z1590,Z1590⟩,(R u49 Z2532 49),Z3602⟩,⟨⟨Z958,(R (R (R Z5186 u14 14) u78 78) u112 112),Z958,Z958⟩,⟨Z1866,Z6664,Z1866,Z1866⟩,Z2787,Z3881⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z4791 u84 84),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1260,(R (R Z5455 u22 22) u93 93),Z1260,Z1260⟩,⟨Z2174,Z7406,Z2174,Z2174⟩,(R u45 Z3115 45)⟩,⟨⟨Z356,(R (R (R Z5074 u14 14) u78 78) u84 84),Z356,Z356⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z6008,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u109 Z2326 109),(R (R Z7666 u64 64) u88 88),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3382⟩,⟨⟨(R u109 Z657 109),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1621 u93 93),Z6428,(R Z1621 u93 93),(R Z1621 u93 93)⟩,(R u113 Z2602 113),Z3683⟩,⟨⟨Z1002,(R Z5221 u22 22),Z1002,Z1002⟩,⟨Z1889,Z6779,Z1889,Z1889⟩,Z2831,(R (R (R Z4132 u14 14) u22 22) u78 78)⟩⟩,⟨⟨⟨Z176,(R (R Z4908 u14 14) u78 78),Z176,Z176⟩,⟨Z1324,Z5542,Z1324,Z1324⟩,⟨(R u43 Z2222 43),Z7459,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3197⟩,⟨⟨Z392,(R (R (R Z5090 u14 14) u22 22) u78 78),Z392,Z392⟩,⟨Z1523,Z6076,Z1523,Z1523⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7771,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3495⟩,⟨⟨(R u16 Z787 16),(R (R (R Z5154 u14 14) u78 78) u124 124),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z6489 u64 64) u88 88),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R Z2677 u84 84),Z3761⟩,⟨⟨Z1129,(R Z5258 u93 93),Z1129,Z1129⟩,⟨(R u118 Z1981 118),Z6833,(R u118 Z1981 118),(R u118 Z1981 118)⟩,(R u118 Z2880 118),(R (R Z4164 u14 14) u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u118 Z1141 118),(R Z5281 u56 56),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1991,(R Z6855 u64 64),Z1991,Z1991⟩,(R u113 Z2921 113)⟩,⟨⟨(R Z188 u84 84),(R (R Z4913 u14 14) u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u92 Z1334 92),(R Z5579 u112 112),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u107 Z2228 107),(R Z7488 u64 64),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u118 Z3204 118)⟩,⟨⟨(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z5095 u14 14) u22 22) u78 78),(R (R (R Z404 u71 71) u80 80) u88 88),(R (R (R Z404 u71 71) u80 80) u88 88)⟩,⟨Z1556,(R Z6100 u64 64),Z1556,Z1556⟩,⟨(R u49 Z2490 49),Z7777,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3505⟩,⟨⟨(R u16 (R Z799 u14 14) 16),(R (R Z5159 u14 14) u78 78),(R u16 (R Z799 u14 14) 16),(R u16 (R Z799 u14 14) 16)⟩,⟨Z1755,Z6508,Z1755,Z1755⟩,(R u49 Z2694 49),Z3795⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R Z4358 u22 22) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1163,(R (R Z5358 u84 84) u112 112),Z1163,Z1163⟩,⟨Z2054,(R (R Z7109 u71 71) u88 88),Z2054,Z2054⟩,Z2989⟩,⟨⟨(R (R Z268 u14 14) u22 22),Z4977,(R (R Z268 u14 14) u22 22),(R (R Z268 u14 14) u22 22)⟩,⟨Z1358,(R Z5757 u56 56),Z1358,Z1358⟩,⟨(R u43 Z2247 43),Z7537,(R u43 Z2247 43),(R u43 Z2247 43)⟩,Z3260⟩,⟨⟨Z501,(R (R (R Z5111 u14 14) u56 56) u78 78),Z501,Z501⟩,⟨Z1579,Z6204,Z1579,Z1579⟩,(R u113 Z2515 113),Z3574⟩,⟨⟨(R Z908 u22 22),(R (R (R Z5175 u14 14) u78 78) u124 124),(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u107 Z1830 107),(R Z6600 u64 64),(R u107 Z1830 107),(R u107 Z1830 107)⟩,(R u118 Z2774 118),Z3863⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4761 u14 14) u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1206,(R (R Z5428 u22 22) u124 124),Z1206,Z1206⟩,⟨Z2094,(R Z7226 u64 64),Z2094,Z2094⟩,(R u107 Z3042 107)⟩,⟨⟨(R Z299 u78 78),(R (R Z5063 u14 14) u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u92 Z1394 92),Z5964,(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2313 109),(R Z7635 u88 88),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3322⟩,⟨⟨Z565,(R (R (R Z5127 u14 14) u78 78) u93 93),Z565,Z565⟩,⟨Z1604,Z6360,Z1604,Z1604⟩,(R u118 (R u113 Z2553 113) 118),Z3616⟩,⟨⟨(R Z984 u84 84),(R (R (R Z5191 u14 14) u78 78) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨Z1877,(R Z6708 u64 64),Z1877,Z1877⟩,(R Z2811 u56 56),Z3886⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4808 u22 22) u112 112),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1302 u93 93),(R (R Z5477 u22 22) u56 56),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2199,(R Z7426 u88 88),Z2199,Z2199⟩,(R u109 Z3143 109)⟩,⟨⟨(R u16 Z362 16),(R (R (R Z5079 u14 14) u78 78) u84 84),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1471,(R Z6032 u71 71),Z1471,Z1471⟩,⟨(R u45 Z2332 45),(R (R Z7686 u64 64) u88 88),(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3418⟩,⟨⟨Z750,(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),Z750,Z750⟩,⟨Z1627,(R Z6452 u88 88),Z1627,Z1627⟩,(R u113 Z2614 113),Z3710⟩,⟨⟨(R Z1063 u22 22),Z5233,(R Z1063 u22 22),(R Z1063 u22 22)⟩,⟨(R u109 Z1930 109),(R Z6792 u64 64),(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2836,(R (R Z4142 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z4180 u14 14) u78 78) u124 124),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1150,Z5301,Z1150,Z1150⟩,⟨Z2017,Z6869,Z2017,Z2017⟩,(R u113 Z2937 113)⟩,⟨⟨(R u1 Z195 1),(R (R (R Z4917 u14 14) u56 56) u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1340,(R (R Z5644 u112 112) u124 124),Z1340,Z1340⟩,⟨(R u107 Z2233 107),Z7496,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R Z3234 u64 64)⟩,⟨⟨(R u65 Z440 65),(R (R (R (R Z5099 u14 14) u22 22) u78 78) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R (R Z1566 u78 78) u93 93),(R (R Z6124 u71 71) u88 88),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u49 Z2495 49),(R Z7786 u64 64),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3521⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5163 u14 14) u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1775,(R Z6532 u64 64),Z1775,Z1775⟩,(R u118 (R u113 Z2712 113) 118),Z3823⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z4733 u14 14) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1167,(R (R Z5372 u84 84) u93 93),Z1167,Z1167⟩,⟨Z2062,(R Z7137 u71 71),Z2062,Z2062⟩,(R Z2993 u124 124)⟩,⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z5007 u93 93) u112 112),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨Z1377,(R Z5792 u56 56),Z1377,Z1377⟩,⟨(R u43 Z2251 43),(R Z7560 u64 64),(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3292⟩,⟨⟨Z512,(R (R Z5115 u14 14) u78 78),Z512,Z512⟩,⟨Z1583,Z6296,Z1583,Z1583⟩,(R u113 Z2519 113),Z3589⟩,⟨⟨(R Z931 u84 84),(R (R (R Z5179 u14 14) u56 56) u78 78),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1849,Z6620,Z1849,Z1849⟩,(R u118 Z2778 118),Z3873⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z4765 u14 14) u78 78) u124 124),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1222 u22 22),(R Z5435 u22 22),(R Z1222 u22 22),(R Z1222 u22 22)⟩,⟨(R Z2101 u112 112),(R Z7247 u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(R Z3073 u64 64)⟩,⟨⟨Z321,(R (R Z5067 u14 14) u78 78),Z321,Z321⟩,⟨(R u92 Z1440 92),(R Z5984 u88 88),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u109 Z2317 109),(R Z7653 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3353⟩,⟨⟨(R u92 Z599 92),(R (R Z5131 u14 14) u78 78),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1608,Z6392,Z1608,Z1608⟩,(R u113 Z2557 113),Z3635⟩,⟨⟨Z990,(R (R Z5203 u84 84) u112 112),Z990,Z990⟩,⟨Z1882,(R Z6719 u88 88),Z1882,Z1882⟩,Z2817,(R (R Z4052 u14 14) u78 78)⟩⟩,⟨⟨⟨Z161,(R Z4879 u56 56),Z161,Z161⟩,⟨Z1307,(R (R (R Z5503 u22 22) u56 56) u124 124),Z1307,Z1307⟩,⟨Z2204,Z7436,Z2204,Z2204⟩,(R (R Z3180 u54 54) u64 64)⟩,⟨⟨Z366,(R (R (R (R Z5083 u14 14) u78 78) u84 84) u112 112),Z366,Z366⟩,⟨Z1480,Z6052,Z1480,Z1480⟩,⟨(R u109 Z2360 109),(R Z7704 u64 64),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3465⟩,⟨⟨(R (R Z775 u71 71) u80 80),(R (R (R Z5147 u14 14) u78 78) u93 93),(R (R Z775 u71 71) u80 80),(R (R Z775 u71 71) u80 80)⟩,⟨(R (R Z1647 u28 28) u64 64),(R Z6464 u88 88),(R (R Z1647 u28 28) u64 64),(R (R Z1647 u28 28) u64 64)⟩,Z2628,Z3733⟩,⟨⟨Z1072,(R Z5244 u124 124),Z1072,Z1072⟩,⟨Z1944,(R Z6805 u64 64),Z1944,Z1944⟩,(R u118 Z2867 118),(R (R Z4150 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z4188 u14 14) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1154,(R Z5327 u84 84),Z1154,Z1154⟩,⟨(R Z2044 u71 71),(R Z6877 u64 64),(R Z2044 u71 71),(R Z2044 u71 71)⟩,Z2959⟩,⟨⟨(R u1 Z213 1),(R Z4926 u93 93),(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R u92 Z1345 92),(R Z5662 u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2237 107),(R Z7504 u88 88),(R u107 Z2237 107),(R u107 Z2237 107)⟩,Z3239⟩,⟨⟨Z459,(R (R Z5103 u14 14) u78 78),Z459,Z459⟩,⟨(R Z1571 u78 78),(R Z6148 u71 71),(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u113 Z2507 113),(R Z7795 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3545⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R Z5167 u14 14) u78 78) u112 112),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1782,Z6577,Z1782,Z1782⟩,(R u113 Z2726 113),Z3847⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4753 u14 14) u22 22) u78 78),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1187,(R (R Z5398 u84 84) u112 112),Z1187,Z1187⟩,⟨Z2078,(R Z7150 u71 71),Z2078,Z2078⟩,Z2997⟩,⟨⟨Z285,(R (R Z5048 u112 112) u124 124),Z285,Z285⟩,⟨(R Z1385 u28 28),(R Z5818 u112 112),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2277 107),(R (R Z7577 u64 64) u88 88),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R (R Z3311 u112 112) u124 124)⟩,⟨⟨(R u107 Z542 107),(R (R Z5119 u14 14) u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1587,Z6320,Z1587,Z1587⟩,(R u49 Z2526 49),Z3596⟩,⟨⟨Z936,(R (R (R (R Z5183 u14 14) u56 56) u78 78) u112 112),Z936,Z936⟩,⟨Z1858,Z6648,Z1858,Z1858⟩,(R u118 Z2782 118),Z3878⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z4773 u93 93),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R (R Z1227 u22 22) u56 56),(R (R Z5440 u22 22) u124 124),(R (R Z1227 u22 22) u56 56),(R (R Z1227 u22 22) u56 56)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z7271 u64 64),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R (R Z3078 u28 28) u64 64)⟩,⟨⟨Z353,(R (R Z5071 u14 14) u78 78),Z353,Z353⟩,⟨(R u92 (R Z1460 u84 84) 92),Z6005,(R u92 (R Z1460 u84 84) 92),(R u92 (R Z1460 u84 84) 92)⟩,⟨(R u109 Z2323 109),(R Z7658 u88 88),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3375⟩,⟨⟨(R Z613 u80 80),(R (R (R Z5135 u14 14) u78 78) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1618,Z6416,Z1618,Z1618⟩,(R u49 Z2579 49),Z3671⟩,⟨⟨Z996,(R (R Z5211 u22 22) u93 93),Z996,Z996⟩,⟨Z1886,(R Z6742 u71 71),Z1886,Z1886⟩,Z2822,(R (R (R Z4126 u14 14) u78 78) u84 84)⟩⟩,⟨⟨⟨Z167,(R (R (R Z4905 u14 14) u78 78) u84 84),Z167,Z167⟩,⟨Z1315,Z5531,Z1315,Z1315⟩,⟨(R u43 Z2212 43),Z7455,(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R u118 Z3189 118)⟩,⟨⟨(R u16 Z371 16),(R (R (R Z5087 u14 14) u78 78) u84 84),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1492,Z6068,Z1492,Z1492⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7722 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3489⟩,⟨⟨(R u16 Z784 16),(R (R Z5151 u14 14) u78 78),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R (R Z1675 u80 80) u88 88),(R Z6476 u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,Z2666,Z3758⟩,⟨⟨(R Z1094 u93 93),(R Z5253 u112 112),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨(R Z1967 u54 54),(R Z6823 u88 88),(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z2872,(R (R Z4158 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4322 u22 22),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1158,(R Z5339 u84 84),Z1158,Z1158⟩,⟨Z2049,(R Z7008 u64 64),Z2049,Z2049⟩,Z2971⟩,⟨⟨(R u65 Z237 65),(R (R Z4961 u22 22) u112 112),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u92 Z1349 92),(R Z5716 u93 93),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2241 107),Z7514,(R u107 Z2241 107),(R u107 Z2241 107)⟩,Z3250⟩,⟨⟨Z489,(R (R Z5107 u14 14) u78 78),Z489,Z489⟩,⟨Z1575,Z6176,Z1575,Z1575⟩,⟨(R u113 Z2511 113),(R Z7817 u64 64),(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3553⟩,⟨⟨(R Z904 u22 22),(R (R Z5171 u14 14) u78 78),(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u107 Z1818 107),Z6596,(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u118 Z2769 118),Z3859⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z4757 u14 14) u78 78) u93 93),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1196 u88 88),(R Z5418 u22 22),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2085,Z7193,Z2085,Z2085⟩,(R u43 Z3009 43)⟩,⟨⟨(R Z295 u78 78),(R (R Z5059 u14 14) u78 78),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 Z1390 92),(R (R Z5854 u112 112) u124 124),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u45 Z2306 45),Z7602,(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R (R Z3316 u112 112) u124 124)⟩,⟨⟨(R u107 Z551 107),(R (R (R Z5123 u14 14) u56 56) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1591,(R Z6346 u64 64),Z1591,Z1591⟩,(R u118 (R u113 Z2549 113) 118),Z3606⟩,⟨⟨Z959,(R (R (R (R Z5187 u14 14) u56 56) u78 78) u124 124),Z959,Z959⟩,⟨Z1867,(R Z6672 u64 64),Z1867,Z1867⟩,Z2804,Z3882⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4792 u84 84),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1266,(R (R Z5457 u22 22) u93 93),Z1266,Z1266⟩,⟨Z2175,(R Z7410 u64 64),Z2175,Z2175⟩,(R u45 Z3121 45)⟩,⟨⟨Z357,(R (R (R Z5075 u14 14) u78 78) u84 84),Z357,Z357⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),Z6012,(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u109 Z2327 109),(R Z7668 u88 88),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3388⟩,⟨⟨(R u109 Z659 109),(R (R (R Z5139 u14 14) u78 78) u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1622 u93 93),Z6432,(R Z1622 u93 93),(R Z1622 u93 93)⟩,(R u113 Z2603 113),Z3684⟩,⟨⟨Z1005,Z5223,Z1005,Z1005⟩,⟨Z1890,(R Z6781 u88 88),Z1890,Z1890⟩,Z2832,(R (R Z4134 u14 14) u78 78)⟩⟩,⟨⟨⟨Z178,(R (R Z4909 u14 14) u78 78),Z178,Z178⟩,⟨Z1325,Z5545,Z1325,Z1325⟩,⟨(R u43 Z2223 43),(R Z7460 u64 64),(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u118 Z3199 118)⟩,⟨⟨(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R (R Z5091 u14 14) u22 22) u78 78) u93 93),(R (R (R Z400 u71 71) u80 80) u88 88),(R (R (R Z400 u71 71) u80 80) u88 88)⟩,⟨Z1526,Z6080,Z1526,Z1526⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7773,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3496⟩,⟨⟨(R u16 Z794 16),(R (R Z5155 u14 14) u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z6492 u64 64) u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,(R (R Z2678 u84 84) u124 124),Z3762⟩,⟨⟨(R u118 Z1130 118),(R (R Z5263 u93 93) u112 112),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1982,Z6848,Z1982,Z1982⟩,Z2883,(R (R Z4166 u14 14) u78 78)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25317 ok25317)
