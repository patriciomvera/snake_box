import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s21212 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 6641539518842936737816) (lf 57349) (lf 57349)) (node (lf 1035927981061849222) (lf 129754318340146) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1071970524325265550) (lf 16980598971)) (node (node (lf 92919001391241) (lf 102265185058846) (lf 92919001391241) (lf 92919001391241)) (lf 3557187621) (lf 5973286937) (lf 3391803)) (node (node (lf 927828394254614662) (lf 112162400469046) (lf 927828394254614662) (lf 927828394254614662)) (lf 16980074669) (lf 8929278100447367282850) (lf 3449251)) (node (node (lf 84122774184073) (lf 129751768203276) (lf 84122774184073) (lf 84122774184073)) (lf 99135754527527676485877828) (lf 1067481769849749676) (lf 12482723875))) (node (node (node (lf 7158066364012550996100) (lf 7822284261949826400280) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 127554691580040) (lf 134151425392676) (lf 127554691580040) (lf 127554691580040)) (lf 5436448785) (lf 2072801)) (node (node (lf 10403045515) (lf 109962437656616) (lf 10403045515) (lf 10403045515)) (lf 134702322458773) (lf 1007643) (lf 3424585)) (node (node (lf 114358941221000) (lf 113262180548666) (lf 114358941221000) (lf 114358941221000)) (lf 4362592287) (lf 16443547845) (lf 9664225296)) (node (node (lf 12550627475) (lf 130851414065166) (lf 12550627475) (lf 12550627475)) (lf 8560226109437932765320) (lf 7315726417) (lf 13825761358))) (node (node (node (lf 11074183301) (lf 11274616860) (lf 11074183301) (lf 11074183301)) (node (lf 11611234469) (lf 134152364916786) (lf 11611234469) (lf 11611234469)) (lf 941365585509941392) (lf 3244301)) (node (node (lf 112711552835723) (lf 9298077842039919706156) (lf 112711552835723) (lf 112711552835723)) (lf 3691421737) (lf 6241755165) (lf 3473749)) (node (node (lf 83418980840614172431630340) (lf 7822347338732888768584) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 565315) (lf 15638257865) (lf 116559171977244)) (node (node (lf 87421510402190) (lf 9002749779680795328532) (lf 87421510402190) (lf 87421510402190)) (lf 100344827939109294114947140) (lf 13724904574675183108148) (lf 7084261372214724771856))) (node (node (node (lf 1122313) (lf 954875276826345500) (lf 1122313) (lf 1122313)) (lf 32439284441139) (lf 729159) (lf 3522845)) (node (node (lf 5301739535) (lf 112162266251316) (lf 5301739535) (lf 5301739535)) (lf 16845889723) (lf 942183) (lf 3260771)) (node (node (lf 2080563219) (lf 78074452492296) (lf 2080563219) (lf 2080563219)) (lf 8412634141899923931268) (lf 9224444023324234301610) (lf 11544059948)) (node (node (lf 95119098552453) (lf 1359910) (lf 95119098552453) (lf 95119098552453)) (lf 8707854109071898132620) (lf 1684411689229664310) (lf 8265042144118633463824)))) (node (node (node (node (lf 1204357) (lf 92369177608216) (lf 1204357) (lf 1204357)) (node (lf 2751782921) (lf 127556503011396) (lf 2751782921) (lf 2751782921)) (lf 5436465229) (lf 2072701)) (node (node (lf 6198790635083801870468) (lf 109961766567966) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 3557072917) (lf 14564368537) (lf 3375425)) (node (node (lf 44531361898505) (lf 9298113876334496874550) (lf 44531361898505) (lf 44531361898505)) (lf 16980025517) (lf 7852630117) (lf 3391869)) (node (node (lf 118757524684948) (lf 107761535320076) (lf 118757524684948) (lf 118757524684948)) (lf 99135754527527676485861384) (lf 1957999) (lf 900827140743299136))) (node (node (node (lf 4630585349) (lf 9298077831044803428376) (lf 4630585349) (lf 4630585349)) (node (lf 837764100167843978) (lf 127554489745446) (lf 837764100167843978) (lf 837764100167843978)) (lf 6510223377) (lf 3162371)) (node (node (lf 13624500363) (lf 123156577386536) (lf 13624500363) (lf 13624500363)) (lf 3691405351) (lf 1810587) (lf 3457357)) (node (node (lf 12013707411) (lf 7822320312737077985344) (lf 12013707411) (lf 12013707411)) (lf 4228309023) (lf 7047274535) (lf 10200834072)) (node (node (lf 10478164980977407000588) (lf 7674701296663068655630) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1663051) (lf 202317388120144) (lf 14228676692))) (node (node (node (lf 1006706695) (lf 11543085084) (lf 1006706695) (lf 1006706695)) (node (lf 15906218149) (lf 134153170223166) (lf 15906218149) (lf 15906218149)) (lf 1744981) (lf 3457297)) (node (node (lf 112711552835717) (lf 9298113870836938735660) (lf 112711552835717) (lf 112711552835717)) (lf 3691323417) (lf 16980386013) (lf 3408215)) (node (node (lf 99516071190661) (lf 8265069198701746569292) (lf 99516071190661) (lf 99516071190661)) (lf 1613893) (lf 15638012073) (lf 1335324)) (node (node (lf 855771350710796430) (lf 127553281785876) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912724082885) (lf 16443662549) (lf 9297933711458680799248))) (node (node (node (lf 79791760605869319544422404) (lf 1135030259721961500) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 133602945179827) (lf 1777863) (lf 3473695)) (node (node (lf 87420906365067) (lf 116560312827956) (lf 87420906365067) (lf 87420906365067)) (lf 12550758555) (lf 1990885) (lf 3309929)) (node (node (lf 10671562903) (lf 7674512142180183867400) (lf 10671562903) (lf 10671562903)) (lf 5302198343) (lf 8389501005) (lf 13087703092)) (node (node (lf 8412490009117514285188) (lf 130853024677926) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 12322785372643846045710) (lf 16577880247) (lf 112159850332176)))) (node (node (node (node (lf 1204359) (lf 8264952076524132401176) (lf 1204359) (lf 1204359)) (node (lf 7046766601) (lf 130855843250256) (lf 7046766601) (lf 7046766601)) (lf 44535523123217) (lf 1711436586065690716)) (node (node (lf 7379454317793767399558) (lf 123155906297886) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 12148170917) (lf 1777865) (lf 3506497)) (node (node (lf 1225023080250834952) (lf 7822284280641524072506) (lf 1225023080250834952) (lf 1225023080250834952)) (lf 138550948823212) (lf 6778560549) (lf 3506557)) (node (node (lf 1269787) (lf 8707745985290935238668) (lf 1269787) (lf 1269787)) (lf 128107132035269) (lf 16040935654) (lf 1008913531800387648))) (node (node (node (lf 4630814725) (lf 8265096191712208519192) (lf 4630814725) (lf 4630814725)) (node (lf 1053944578863022218) (lf 107763548586026) (lf 1053944578863022218) (lf 1053944578863022218)) (lf 123709085573321) (lf 3293443)) (node (node (lf 15944059559941) (lf 98967589650476) (lf 15944059559941) (lf 15944059559941)) (lf 105015642742935) (lf 6510321749) (lf 3408207)) (node (node (lf 1220629) (lf 112163071557696) (lf 1220629) (lf 1220629)) (lf 105015911309471) (lf 15638257831) (lf 107212987154460)) (node (node (lf 1279072873654419468) (lf 1212436) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 13758980235) (lf 16846315699) (lf 16912769148))) (node (node (node (lf 11208302727) (lf 12080021532) (lf 11208302727) (lf 11208302727)) (node (lf 7449436199) (lf 134154378182736) (lf 7449436199) (lf 7449436199)) (lf 12544308438262509764628) (lf 3293461)) (node (node (lf 918828891447050372) (lf 7822239241346715402292) (lf 918828891447050372) (lf 918828891447050372)) (lf 1405152774043533336) (lf 1843297) (lf 3318163)) (node (node (lf 810731505810817156) (lf 138552156323916) (lf 810731505810817156) (lf 810731505810817156)) (lf 97926681115943859833552900) (lf 16040960235) (lf 954870333990141982)) (node (node (lf 1351843) (lf 9002812830075578630164) (lf 1351843) (lf 1351843)) (lf 114912724033677) (lf 16980549845) (lf 7822239221555506102288))) (node (node (node (lf 92918464454791) (lf 6641602572536254922782) (lf 92918464454791) (lf 92918464454791)) (lf 133603213631667) (lf 1630359) (lf 3326245)) (node (node (lf 113810124972175) (lf 7822257256844736544822) (lf 113810124972175) (lf 113810124972175)) (lf 105015911211163) (lf 1990887) (lf 3408241)) (node (node (lf 12282159251) (lf 114358336749576) (lf 12282159251) (lf 12282159251)) (lf 15503843527) (lf 110016824868412175078228012) (lf 954863182198366262)) (node (node (lf 3691323431) (lf 1556542) (lf 3691323431) (lf 3691323431)) (lf 131405666967755) (lf 1908953) (lf 123154966773776)))) (node (node (node (node (lf 1335435) (lf 8264961083723387158552) (lf 1335435) (lf 1335435)) (node (lf 128104447385737) (lf 97867541135396) (lf 128104447385737) (lf 128104447385737)) (lf 53331750395977) (lf 2072813)) (node (node (lf 9597722763) (lf 7822239234749645635624) (lf 9597722763) (lf 9597722763)) (lf 134702322573461) (lf 1007709) (lf 3227973)) (node (node (lf 114908697043081) (lf 8265042167208377647162) (lf 114908697043081) (lf 114908697043081)) (lf 4362592315) (lf 15638241445) (lf 878301992559493136)) (node (node (lf 3959676955) (lf 93468018163726) (lf 3959676955) (lf 3959676955)) (lf 128107668971721) (lf 131407344877774) (lf 954873085252239432))) (node (node (node (lf 13221568645) (lf 927828389891653660) (lf 13221568645) (lf 13221568645)) (node (lf 59926403964941) (lf 114361155321906) (lf 59926403964941) (lf 59926403964941)) (lf 114912724066449) (lf 3514795)) (node (node (lf 42334217805837) (lf 102266124582956) (lf 42334217805837) (lf 42334217805837)) (lf 1107989974220161174) (lf 6241820749) (lf 3539279)) (node (node (lf 46732801155093) (lf 123158187999296) (lf 46732801155093) (lf 46732801155093)) (lf 105565935550622) (lf 1908841) (lf 107214597963804)) (node (node (lf 1288063580369010702) (lf 130851816718356) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 8634004080183119200394) (lf 68727329415221) (lf 837748699420655632))) (node (node (node (lf 13355835527) (lf 927847081589604380) (lf 13355835527) (lf 13355835527)) (node (lf 7449600015) (lf 130857722298476) (lf 7449600015) (lf 7449600015)) (lf 990910679573102740) (lf 3391773)) (node (node (lf 17043571204103) (lf 8265006135112823734324) (lf 17043571204103) (lf 17043571204103)) (lf 11585104749883086422042) (lf 193520556802128) (lf 3473761)) (node (node (lf 954862087250813060) (lf 123159530176596) (lf 954862087250813060) (lf 954862087250813060)) (lf 117111478853765) (lf 16846282987) (lf 837761900606865448)) (node (node (lf 29140078370853) (lf 104464611000356) (lf 29140078370853) (lf 29140078370853)) (lf 130306960629901) (lf 139104664461525) (lf 7379562399781945344016))) (node (node (node (lf 84122371432581) (lf 7084369466302363254814) (lf 84122371432581) (lf 84122371432581)) (lf 8929043885775664726162) (lf 5973385289) (lf 3522863)) (node (node (lf 7600770206283894702214) (lf 7822320307239519846454) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 12953542829) (lf 1925315) (lf 3277173)) (node (node (lf 1253401) (lf 81373255860236) (lf 1253401) (lf 1253401)) (lf 40136939708425) (lf 130307497500845) (lf 12214362166)) (node (node (lf 819747502366670982) (lf 1933420) (lf 819747502366670982) (lf 819747502366670982)) (lf 113813078204559) (lf 8389615723) (lf 900803493189877784))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 7526983234382605828120) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1384489) (lf 114361960628286) (lf 1384489) (lf 1384489)) (lf 1712209) (lf 16846315707)) (node (node (lf 110511187435657) (lf 7822284265248361283614) (lf 110511187435657) (lf 110511187435657)) (lf 3557187605) (lf 15101272277) (lf 3506491)) (node (node (lf 1187857) (lf 7822347328837284118582) (lf 1187857) (lf 1187857)) (lf 12953493677) (lf 7852597349) (lf 3187075)) (node (node (lf 119307280490633) (lf 7231889365801174908940) (lf 119307280490633) (lf 119307280490633)) (lf 99135164195684672269221896) (lf 1135037413930401964) (lf 12483584058))) (node (node (node (lf 1089541) (lf 105563317338136) (lf 1089541) (lf 1089541)) (node (lf 127554691563656) (lf 9002812838871671652388) (lf 127554691563656) (lf 127554691563656)) (lf 6510223433) (lf 2072769)) (node (node (lf 11476787339) (lf 112161460944936) (lf 11476787339) (lf 11476787339)) (lf 1098977826827436180) (lf 1558312547454107674) (lf 3457353)) (node (node (lf 3422724115) (lf 116560715481146) (lf 3422724115) (lf 3422724115)) (lf 4228341815) (lf 16443547813) (lf 13087408144)) (node (node (lf 12550627467) (lf 8781397854696597929998) (lf 12550627467) (lf 12550627467)) (lf 8560262138234951729288) (lf 202317522370664) (lf 13826023502))) (node (node (node (lf 13221666949) (lf 918828887084204060) (lf 13221666949) (lf 13221666949)) (node (lf 130303739125925) (lf 107764890763326) (lf 130303739125925) (lf 130303739125925)) (lf 1008921229322190992) (lf 3326221)) (node (node (lf 95117487743109) (lf 112161729380396) (lf 95117487743109) (lf 95117487743109)) (lf 3691421721) (lf 8389369885) (lf 3490133)) (node (node (lf 99516071190675) (lf 116561655005256) (lf 99516071190675) (lf 99516071190675)) (lf 1614019) (lf 15638257833) (lf 116561319460892)) (node (node (lf 104464276209814) (lf 93468420816916) (lf 104464276209814) (lf 104464276209814)) (lf 100344237589254090412032012) (lf 112434676543674628493180980) (lf 7379409277394614468624))) (node (node (node (lf 22541666230281) (lf 13690830876) (lf 22541666230281) (lf 22541666230281)) (lf 92487031319406406334308386) (lf 729111) (lf 3359007)) (node (node (lf 2080497675) (lf 7822347327737772490804) (lf 2080497675) (lf 2080497675)) (lf 12550824107) (lf 106994141370981130044981282) (lf 3309923)) (node (node (lf 2080563207) (lf 78074452492296) (lf 2080563207) (lf 2080563207)) (lf 8412670170696942895236) (lf 1941613) (lf 13087637548)) (node (node (lf 125906229502117) (lf 104464745218086) (lf 125906229502117) (lf 125906229502117)) (lf 8707854107422429315212) (lf 2023667) (lf 109960827043856)))) (node (node (node (node (lf 1335429) (lf 94568200896536) (lf 1335429) (lf 1335429)) (node (lf 7046766631) (lf 129755526299716) (lf 7046766631) (lf 7046766631)) (lf 44535523155985) (lf 14020088513050675347548)) (node (node (lf 7379382255801213173892) (lf 112160789856286) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 7852171301) (lf 15101272265) (lf 3408193)) (node (node (lf 44531361882121) (lf 116560447045686) (lf 44531361882121) (lf 44531361882121)) (lf 105565599989932) (lf 7315693637) (lf 3416479)) (node (node (lf 972861642219094152) (lf 114358605185036) (lf 972861642219094152) (lf 972861642219094152)) (lf 128106595147973) (lf 909415) (lf 918841539252813888))) (node (node (node (lf 1409392645) (lf 112160387203096) (lf 1409392645) (lf 1409392645)) (node (lf 1053944578930204834) (lf 130853024677926) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 114912858317001) (lf 3227907)) (node (node (lf 7453250302387237781643) (lf 138549740404776) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 7986470967) (lf 2056395) (lf 3490125)) (node (node (lf 12013723795) (lf 8265042170506912530496) (lf 12013723795) (lf 12013723795)) (lf 106115691405495) (lf 7986864231) (lf 10939990040)) (node (node (lf 1279072873654468628) (lf 8781505941087655018510) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 5302231115) (lf 7852679219) (lf 1135030264486920288))) (node (node (node (lf 2617319431) (lf 819754091852234780) (lf 2617319431) (lf 2617319431)) (node (lf 130303739076749) (lf 129755526299716) (lf 130303739076749) (lf 130303739076749)) (lf 64327135043605) (lf 3522833)) (node (node (lf 774698310208405636) (lf 116559775957036) (lf 774698310208405636) (lf 774698310208405636)) (lf 4362510377) (lf 14832804045) (lf 3359067)) (node (node (lf 117108257235077) (lf 116561923440716) (lf 117108257235077) (lf 117108257235077)) (lf 46734412161093) (lf 1049465172316979368) (lf 1597468)) (node (node (lf 303139) (lf 129752305074196) (lf 303139) (lf 303139)) (lf 114912724082829) (lf 139104664576213) (lf 94567664025616))) (node (node (node (lf 79791760605869320014209030) (lf 15033171996) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (lf 102816485367955) (lf 2023641) (lf 3490079)) (node (node (lf 113809185431691) (lf 123157382692916) (lf 113809185431691) (lf 113809185431691)) (lf 16845856939) (lf 1876163) (lf 3342701)) (node (node (lf 10268893319) (lf 1114120) (lf 10268893319) (lf 10268893319)) (lf 13893181639) (lf 8389500973) (lf 878307492667850806)) (node (node (lf 8412526037914533249156) (lf 1392682) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12322920481182758551566) (lf 16577781943) (lf 8265069165716397735952)))) (node (node (node (node (lf 1335431) (lf 9297969744653746339864) (lf 1335431) (lf 1335431)) (node (lf 92919941079177) (lf 134154378182736) (lf 92919941079177) (lf 92919941079177)) (lf 6510223439) (lf 1711436585663037532)) (node (node (lf 7379454317793767399556) (lf 138549069316126) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 12148170901) (lf 14564270233) (lf 3522881)) (node (node (lf 79724190736521) (lf 8265006138411358617658) (lf 79724190736521) (lf 79724190736521)) (lf 138551351476396) (lf 15906709733) (lf 3539325)) (node (node (lf 2080612379) (lf 8707800028486463782924) (lf 2080612379) (lf 2080612379)) (lf 114912455598217) (lf 131407344877774) (lf 1135014321366990912))) (node (node (node (lf 9463472261) (lf 116558433779736) (lf 9463472261) (lf 9463472261)) (node (lf 1417261) (lf 130853293113386) (lf 1417261) (lf 1417261)) (lf 114912858284177) (lf 3318163)) (node (node (lf 24740957921293) (lf 7822239236948668891180) (lf 24740957921293) (lf 24740957921293)) (lf 135802505322663) (lf 6510321741) (lf 3440975)) (node (node (lf 29139004465171) (lf 9298086860234290741312) (lf 29139004465171) (lf 29139004465171)) (lf 105565935583414) (lf 16040911047) (lf 92369915805724)) (node (node (lf 1302559) (lf 107762072190996) (lf 1302559) (lf 1302559)) (lf 15772278987) (lf 1126035163149394098) (lf 16913031292))) (node (node (node (lf 13355786375) (lf 12214255644) (lf 13355786375) (lf 13355786375)) (node (lf 4228210703) (lf 129757942218856) (lf 4228210703) (lf 4228210703)) (lf 134704738771141) (lf 3408153)) (node (node (lf 918828891648401540) (lf 100067638165556) (lf 918828891648401540) (lf 918828891648401540)) (lf 1531963) (lf 1585320401323098192) (lf 3375457)) (node (node (lf 954846693886673028) (lf 116562057658446) (lf 954846693886673028) (lf 954846693886673028)) (lf 117111747322053) (lf 16846266603) (lf 1008913529518686238)) (node (node (lf 1368227) (lf 8707800032884510294036) (lf 1368227) (lf 1368227)) (lf 121510062301325) (lf 16980549813) (lf 100065222246416))) (node (node (node (lf 110510650499207) (lf 7600833264370896437278) (lf 110510650499207) (lf 110510650499207)) (lf 133602945163411) (lf 2023575) (lf 3162407)) (node (node (lf 113810124955787) (lf 102266795671606) (lf 113810124955787) (lf 113810124955787)) (lf 138001528610987) (lf 1892547) (lf 3457393)) (node (node (lf 10671546503) (lf 127552476479496) (lf 10671546503) (lf 10671546503)) (lf 13893165191) (lf 139104127639757) (lf 954870335600754742)) (node (node (lf 88859811120682653817520134) (lf 1605700) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 114912858300559) (lf 135256306680024) (lf 138548129792016)))) (node (node (node (node (lf 1597579) (lf 100065759117336) (lf 1597579) (lf 1597579)) (node (lf 92919873962120) (lf 104464611000356) (lf 92919873962120) (lf 92919873962120)) (lf 5436448841) (lf 2072797)) (node (node (lf 10403029131) (lf 100066832859176) (lf 10403029131) (lf 10403029131)) (lf 12148056213) (lf 761883) (lf 3260741)) (node (node (lf 79724123619464) (lf 109963645616186) (lf 79724123619464) (lf 79724123619464)) (lf 35738356244511) (lf 16443613413) (lf 878307490117713936)) (node (node (lf 10671579283) (lf 1163278) (lf 10671579283) (lf 10671579283)) (lf 128107132035209) (lf 7449976937) (lf 13423370312))) (node (node (node (lf 10000375941) (lf 954849988058529820) (lf 10000375941) (lf 10000375941)) (node (lf 59926403915789) (lf 127555295051826) (lf 59926403915789) (lf 59926403915789)) (lf 123709085556881) (lf 3178761)) (node (node (lf 81000834017446539126980612) (lf 105564659515436) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 1107986125593821334) (lf 8389369941) (lf 3375445)) (node (node (lf 29139004465157) (lf 138551351017536) (lf 29139004465157) (lf 29139004465157)) (lf 1581121) (lf 7047274569) (lf 107215269134364)) (node (node (lf 1288063580368977934) (lf 134150351650836) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 1679437) (lf 68727329300565) (lf 927820693310242832))) (node (node (node (lf 11208417415) (lf 954868679756480540) (lf 11208417415) (lf 11208417415)) (node (lf 1360121175145234446) (lf 134156257230956) (lf 1360121175145234446) (lf 1360121175145234446)) (lf 1098999269854716052) (lf 3440925)) (node (node (lf 43431850270727) (lf 105565196386356) (lf 43431850270727) (lf 43431850270727)) (lf 12819325107) (lf 193520556769360) (lf 3490145)) (node (node (lf 1237015) (lf 138552693194836) (lf 1237015) (lf 1237015)) (lf 125908377247941) (lf 16040943819) (lf 878307491728326696)) (node (node (lf 88255274414894044227608610) (lf 114360215797796) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 8707854109071898132676) (lf 139104664330421) (lf 8265006115321614434320))) (node (node (node (lf 92918464454789) (lf 7822239229252087496734) (lf 92918464454789) (lf 92918464454789)) (lf 8929061900174174208146) (lf 5973385241) (lf 3162419)) (node (node (lf 927820697673220230) (lf 109963377180726) (lf 927820697673220230) (lf 927820697673220230)) (lf 16980123835) (lf 1925283) (lf 3309941)) (node (node (lf 1677910025) (lf 81373255860236) (lf 1677910025) (lf 1677910025)) (lf 57729796874309) (lf 139104127393965) (lf 13087719478)) (node (node (lf 1035927981128999074) (lf 1949806) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 1071971074416656582) (lf 8389615675) (lf 954846689523630104))))) (node (node (node (node (node (lf 1106053) (lf 7822131139562495524888) (lf 1106053) (lf 1106053)) (node (lf 2751782949) (lf 129755123646526) (lf 2751782949) (lf 2751782949)) (lf 44535523156041) (lf 16846250171)) (node (node (lf 110512261177481) (lf 8265006123018195828766) (lf 110512261177481) (lf 110512261177481)) (lf 7852171315) (lf 14564368585) (lf 3522875)) (node (node (lf 9346855575561) (lf 113261912113206) (lf 9346855575561) (lf 9346855575561)) (lf 16980123829) (lf 7047258181) (lf 3219847)) (node (node (lf 84122707067016) (lf 97865930522636) (lf 84122707067016) (lf 84122707067016)) (lf 99135754491495030974873608) (lf 9298226494919463764140) (lf 12482797626))) (node (node (node (lf 1409359877) (lf 7822320290746845429784) (lf 1409359877) (lf 1409359877)) (node (lf 1400875) (lf 8707800041680603316260) (lf 1400875) (lf 1400875)) (lf 53331750363153) (lf 1843393)) (node (node (lf 13624270987) (lf 113260972589096) (lf 13624270987) (lf 13624270987)) (lf 1499191) (lf 1810635) (lf 3539273)) (node (node (lf 10134659219) (lf 123157785346106) (lf 10134659219) (lf 10134659219)) (lf 34638576148511) (lf 15369543845) (lf 107212584484888)) (node (node (lf 837756402512576650) (lf 114358739402766) (lf 837756402512576650) (lf 837756402512576650)) (lf 8560262142083443769480) (lf 202317522370640) (lf 1008922877850550356))) (node (node (node (lf 13221798021) (lf 927836086473162780) (lf 13221798021) (lf 13221798021)) (node (lf 11611234445) (lf 114361960628286) (lf 11611234445) (lf 11611234445)) (lf 1008921229322158224) (lf 3375377)) (node (node (lf 112709673787525) (lf 9298086849239174463532) (lf 112709673787525) (lf 112709673787525)) (lf 4362526761) (lf 15101305045) (lf 3539285)) (node (node (lf 117108257235091) (lf 123158724870216) (lf 117108257235091) (lf 117108257235091)) (lf 1630403) (lf 15638241481) (lf 123158389325852)) (node (node (lf 104464276209806) (lf 8707628896098669903892) (lf 104464276209806) (lf 104464276209806)) (lf 100344827939109294114947084) (lf 13724936101521842143284) (lf 86871082516496))) (node (node (node (lf 40133852274697) (lf 13825064988) (lf 40133852274697) (lf 40133852274697)) (lf 92487031301390908245950482) (lf 581655) (lf 3408159)) (node (node (lf 2080497671) (lf 113261777895476) (lf 2080497671) (lf 2080497671)) (lf 12550824091) (lf 1892581) (lf 3342691)) (node (node (lf 3691241495) (lf 81372987424776) (lf 3691241495) (lf 3691241495)) (lf 8412670172895966150788) (lf 8389501035) (lf 878307492533633076)) (node (node (lf 6641602578041397330052) (lf 114360350015526) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8707854109071898083468) (lf 2023655) (lf 7600977371862391160848)))) (node (node (node (node (lf 1597573) (lf 7379508360984463310872) (lf 1597573) (lf 1597573)) (node (lf 2751766537) (lf 127557308317776) (lf 2751766537) (lf 2751766537)) (lf 53331750412361) (lf 1711436586065756268)) (node (node (lf 7379454313395251101828) (lf 113260301500446) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7852171285) (lf 1843417) (lf 3440961)) (node (node (lf 1225023080250851340) (lf 123157516910646) (lf 1225023080250851340) (lf 1225023080250851340)) (lf 138551351525556) (lf 7852564549) (lf 3441021)) (node (node (lf 118757524684936) (lf 129751768203276) (lf 118757524684936) (lf 118757524684936)) (lf 128107132035271) (lf 909391) (lf 954868685058244672))) (node (node (node (lf 4630618117) (lf 7822347312344609701912) (lf 4630618117) (lf 4630618117)) (node (lf 1053936882281627786) (lf 97867943788586) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 123709085573325) (lf 3260675)) (node (node (lf 1155085) (lf 7527082324569524437036) (lf 1155085) (lf 1155085)) (lf 105015642841255) (lf 1663131) (lf 3539277)) (node (node (lf 12013756563) (lf 109964048269376) (lf 12013756563) (lf 12013756563)) (lf 106115691405471) (lf 16577798375) (lf 10201096216)) (node (node (lf 1279072873654468620) (lf 90169885884436) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 13893214411) (lf 16846332147) (lf 15033720928))) (node (node (node (lf 9597689991) (lf 1008905279020367900) (lf 9597689991) (lf 9597689991)) (node (lf 1062944631225090188) (lf 127557308317776) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 12544200349672429617172) (lf 3178773)) (node (node (lf 918813498284261508) (lf 123156845821996) (lf 918813498284261508) (lf 918813498284261508)) (lf 4362510361) (lf 16980353237) (lf 3391835)) (node (node (lf 117110136316053) (lf 9298167931624653324364) (lf 117110136316053) (lf 117110136316053)) (lf 97926681079912863791333380) (lf 7315742795) (lf 878307491057238046)) (node (node (lf 319523) (lf 130851816718356) (lf 319523) (lf 319523)) (lf 112713566560397) (lf 139104664576181) (lf 98965710602256))) (node (node (node (lf 79791760605869320014209028) (lf 16912449564) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (lf 133603213615283) (lf 1777815) (lf 3522847)) (node (node (lf 87420906365063) (lf 138550545711156) (lf 87420906365063) (lf 87420906365063)) (lf 105015911276699) (lf 1876131) (lf 3285391)) (node (node (lf 12282175639) (lf 129751499767816) (lf 12282175639) (lf 12282175639)) (lf 15503794375) (lf 7315497005) (lf 900827140072210486)) (node (node (lf 8412526040113556504708) (lf 129753781469226) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 12322920481182758518798) (lf 2023657) (lf 113259361976336)))) (node (node (node (node (lf 1597575) (lf 98966247473176) (lf 1597575) (lf 1597575)) (node (lf 128104447402149) (lf 130857722298476) (lf 128104447402149) (lf 128104447402149)) (lf 53331750412305) (lf 2072827)) (node (node (lf 1006739467) (lf 94569274638376) (lf 1006739467) (lf 1006739467)) (lf 16443154611) (lf 1777817) (lf 3547567)) (node (node (lf 114908697059469) (lf 105565599039546) (lf 114908697059469) (lf 114908697059469)) (lf 1564735) (lf 16443580645) (lf 3383707)) (node (node (lf 1946378259) (lf 8781587004781436207116) (lf 1946378259) (lf 1946378259)) (lf 128107668906181) (lf 16040935630) (lf 12886237248))) (node (node (node (lf 10000343173) (lf 123155503644696) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 134151828045866) (lf 24741897609229) (lf 24741897609229)) (lf 123709085573265) (lf 3326211)) (node (node (lf 42333143965709) (lf 9297978762848117375020) (lf 42333143965709) (lf 42333143965709)) (lf 855784546461073558) (lf 8389402717) (lf 3457359)) (node (node (lf 29139004497941) (lf 113262583201856) (lf 29139004497941) (lf 29139004497941)) (lf 864796144299327646) (lf 16040911015) (lf 107213658325020)) (node (node (lf 1288046537603203086) (lf 114359142055956) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 13893197963) (lf 2007157) (lf 83572547584016))) (node (node (node (lf 10134610055) (lf 1008908577555300380) (lf 10134610055) (lf 10134610055)) (node (lf 7449600043) (lf 130857453863016) (lf 7449600043) (lf 7449600043)) (lf 119311307415701) (lf 3424537)) (node (node (lf 1171471) (lf 102266661453876) (lf 1171471) (lf 1171471)) (lf 11585104751532957909018) (lf 1585320401323098192) (lf 3408225)) (node (node (lf 954862087250813074) (lf 123159127523406) (lf 954862087250813074) (lf 954862087250813074)) (lf 112713432342661) (lf 15906726091) (lf 10940039198)) (node (node (lf 1400995) (lf 91270471270436) (lf 1400995) (lf 1400995)) (lf 130306155323533) (lf 16443547861) (lf 7084387473004291375120))) (node (node (node (lf 92919001325703) (lf 94568603549726) (lf 92919001325703) (lf 92919001325703)) (lf 6863008549520194945170) (lf 135254427353238) (lf 3457325)) (node (node (lf 113810124955783) (lf 7822284278442500816950) (lf 113810124955783) (lf 113810124955783)) (lf 9224227823600260169882) (lf 1892515) (lf 3482023)) (node (node (lf 12282224791) (lf 78074720927756) (lf 12282224791) (lf 12282224791)) (lf 8486430125394151096454) (lf 130307900154029) (lf 12214255651)) (node (node (lf 100616656707719) (lf 1704016) (lf 100616656707719) (lf 100616656707719)) (lf 131405666967751) (lf 2056315) (lf 810731499300290584)))) (node (node (node (node (lf 1335443) (lf 7084387477402337886232) (lf 1335443) (lf 1335443)) (node (lf 127554691580068) (lf 127554355527716) (lf 127554691580068) (lf 127554691580068)) (lf 6510223437) (lf 16980549869)) (node (node (lf 11476770955) (lf 102265856147496) (lf 11476770955) (lf 11476770955)) (lf 16443154597) (lf 1007691) (lf 3342661)) (node (node (lf 936828446616682632) (lf 112162668904506) (lf 936828446616682632) (lf 936828446616682632)) (lf 4362592311) (lf 15906676933) (lf 9663963152)) (node (node (lf 10671579275) (lf 114358739402766) (lf 10671579275) (lf 10671579275)) (lf 8560262142083443769540) (lf 7449976913) (lf 13691543628))) (node (node (node (lf 11074117765) (lf 1008893184392282140) (lf 11074117765) (lf 11074117765)) (node (lf 1351139264859291660) (lf 129754318340146) (lf 1351139264859291660) (lf 1351139264859291660)) (lf 123709085524113) (lf 3293449)) (node (node (lf 95117487743115) (lf 109962706092076) (lf 95117487743115) (lf 95117487743115)) (lf 1107989974220062870) (lf 6241820701) (lf 3391829)) (node (node (lf 46731190509573) (lf 8265060189303468556360) (lf 46731190509573) (lf 46731190509573)) (lf 21475369022) (lf 7047028777) (lf 109964249595932)) (node (node (lf 87421577519247) (lf 90169885884436) (lf 87421577519247) (lf 87421577519247)) (lf 59928820162573) (lf 68727329169461) (lf 9663905808))) (node (node (node (lf 13356032135) (lf 12885426204) (lf 13356032135) (lf 13356032135)) (node (lf 1360147564766478350) (lf 134156391448686) (lf 1360147564766478350) (lf 1360147564766478350)) (lf 1098997070629994644) (lf 3473693)) (node (node (lf 2080514063) (lf 109963242962996) (lf 2080514063) (lf 2080514063)) (lf 12819325099) (lf 15101305041) (lf 3514795)) (node (node (lf 2080579607) (lf 138553498501216) (lf 2080579607) (lf 2080579607)) (lf 117111747289221) (lf 16040943787) (lf 11275624488)) (node (node (lf 88255274414891845003001860) (lf 129753378816036) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 8117504253868195217548) (lf 134705544077493) (lf 105562780467216))) (node (node (node (lf 110510650499205) (lf 100066161770526) (lf 110510650499205) (lf 110510650499205)) (lf 8929061901273685835922) (lf 6510288969) (lf 3277113)) (node (node (lf 927828394321764490) (lf 7822338321638029361206) (lf 927828394321764490) (lf 927828394321764490)) (lf 12550840493) (lf 1990851) (lf 3252619)) (node (node (lf 1677893641) (lf 1146892) (lf 1677893641) (lf 1677893641)) (lf 44535120437257) (lf 1135037413930598604) (lf 864793393975787578)) (node (node (lf 1035920284480454790) (lf 1998964) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 936862535504150670) (lf 16980599027) (lf 1008889885857382424))))) (node (node (node (node (node (lf 1138821) (lf 86871619387416) (lf 1138821) (lf 1138821)) (node (lf 57727112241189) (lf 114362363281476) (lf 57727112241189) (lf 57727112241189)) (lf 53331750412365) (lf 1135045111048913082)) (node (node (lf 110512261243017) (lf 105563719991326) (lf 110512261243017) (lf 110512261243017)) (lf 64324987412517) (lf 1777877) (lf 3350935)) (node (node (lf 44531361898509) (lf 8265096208204882935862) (lf 44531361898509) (lf 44531361898509)) (lf 16980123821) (lf 7047258149) (lf 3375485)) (node (node (lf 972861642219094152) (lf 104463000387596) (lf 972861642219094152) (lf 972861642219094152)) (lf 99135754527527676485877768) (lf 1135037413527748780) (lf 13087752250))) (node (node (node (lf 2483101701) (lf 109961363914776) (lf 2483101701) (lf 2483101701)) (node (lf 3959791659) (lf 104464745218086) (lf 3959791659) (lf 3959791659)) (lf 5436416017) (lf 16913268928)) (node (node (lf 11476885643) (lf 116559507521576) (lf 11476885643) (lf 11476885643)) (lf 4228309043) (lf 2056413) (lf 3391821)) (node (node (lf 10403094675) (lf 138550948364346) (lf 10403094675) (lf 10403094675)) (lf 4228341791) (lf 1892455) (lf 878307490654584856)) (node (node (lf 1279038238836817932) (lf 8781451897892126474254) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 8560262142083443753096) (lf 202317522337872) (lf 14228414548))) (node (node (node (lf 7231862348606289805445) (lf 1135001672419213340) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 11611185293) (lf 127556100358206) (lf 11611185293) (lf 11611185293)) (lf 1008921229187940496) (lf 3408145)) (node (node (lf 112711552868493) (lf 113261241024556) (lf 112711552868493) (lf 112711552868493)) (lf 4362526745) (lf 15101305037) (lf 3359063)) (node (node (lf 117110136283283) (lf 138551887888456) (lf 117110136283283) (lf 117110136283283)) (lf 1663171) (lf 15638241449) (lf 138551552344092)) (node (node (lf 104464276177038) (lf 97866467393556) (lf 104464276177038) (lf 104464276177038)) (lf 100344827939107644646129676) (lf 16980549875) (lf 92368640737296))) (node (node (node (lf 79791760605864921497911300) (lf 14227767324) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 102816619602099) (lf 1540295949652901910) (lf 3440927)) (node (node (lf 5301854223) (lf 8265096207105371308084) (lf 5301854223) (lf 5301854223)) (lf 16845856947) (lf 1925349) (lf 3211625)) (node (node (lf 10268893331) (lf 7231790284410349322248) (lf 10268893331) (lf 10268893331)) (lf 1630279) (lf 8389501029) (lf 12080930868)) (node (node (lf 8412526040113757855906) (lf 127554489745446) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 12322920481182758551622) (lf 2023607) (lf 8265060158517142978576)))) (node (node (node (node (lf 1138823) (lf 7527082313574408159256) (lf 1138823) (lf 1138823)) (node (lf 7046766629) (lf 129756331606096) (lf 7046766629) (lf 7046766629)) (lf 5436465225) (lf 1711436586065756252)) (node (node (lf 7379454317793297612932) (lf 116558836432926) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 64324987297813) (lf 15101272217) (lf 3473729)) (node (node (lf 1225023080250851336) (lf 138550679928886) (lf 1225023080250851336) (lf 1225023080250851336)) (lf 138551351525548) (lf 7852564517) (lf 3473789)) (node (node (lf 118757524668552) (lf 134149814779916) (lf 118757524668552) (lf 118757524668552)) (lf 128106595147913) (lf 131407344877774) (lf 954870336271843392))) (node (node (node (lf 4630683653) (lf 113259898847256) (lf 4630683653) (lf 4630683653)) (node (lf 8633913990596238000266) (lf 104465013653546) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 114912858316945) (lf 3285391)) (node (node (lf 15944059559947) (lf 9297969755648862617644) (lf 15944059559947) (lf 15944059559947)) (lf 100617327796375) (lf 137453719077018) (lf 3359055)) (node (node (lf 801725406134829203) (lf 9298077853035035983936) (lf 801725406134829203) (lf 801725406134829203)) (lf 106115691372703) (lf 15638257863) (lf 13087473688)) (node (node (lf 10478164980977407000588) (lf 93468420816916) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15772262603) (lf 16443662515) (lf 15033983072))) (node (node (node (lf 10134560903) (lf 1135006070465789980) (lf 10134560903) (lf 10134560903)) (node (lf 2886000655) (lf 129756331606096) (lf 2886000655) (lf 2886000655)) (lf 12544308438262711230484) (lf 3277077)) (node (node (lf 918828891648401546) (lf 138550008840236) (lf 918828891648401546) (lf 918828891648401546)) (lf 4362412057) (lf 16980353229) (lf 3490139)) (node (node (lf 117110136283269) (lf 123158993305676) (lf 117110136283269) (lf 117110136283269)) (lf 97926681115941660810297348) (lf 7315742763) (lf 918841536971112478)) (node (node (lf 417827) (lf 134150351650836) (lf 417827) (lf 417827)) (lf 130305886871693) (lf 16980549861) (lf 7084369458605781860368))) (node (node (node (lf 84122371432583) (lf 92369580261406) (lf 84122371432583) (lf 84122371432583)) (lf 102816619585683) (lf 2023623) (lf 3178789)) (node (node (lf 113809185431687) (lf 7084387493895012302902) (lf 113809185431687) (lf 113809185431687)) (lf 138001528610995) (lf 1925351) (lf 3375473)) (node (node (lf 10671546515) (lf 91268592222216) (lf 10671546515) (lf 10671546515)) (lf 13490512007) (lf 68726792233005) (lf 954863182198259747)) (node (node (lf 1368103) (lf 1458226) (lf 1368103) (lf 1368103)) (lf 114912858300615) (lf 2007273) (lf 116557896908816)))) (node (node (node (node (lf 1204363) (lf 7822239225953552613400) (lf 1204363) (lf 1204363)) (node (lf 128104447402121) (lf 134156257230956) (lf 128104447402121) (lf 128104447402121)) (lf 5436465169) (lf 2072821)) (node (node (lf 2885787659) (lf 98967321215016) (lf 2885787659) (lf 2885787659)) (lf 134702322573477) (lf 761931) (lf 3195205)) (node (node (lf 114908697059465) (lf 7600959380553625829434) (lf 114908697059465) (lf 114908697059465)) (lf 35738356244535) (lf 15638241477) (lf 107212047613968)) (node (node (lf 3959660571) (lf 91268994875406) (lf 3959660571) (lf 3959660571)) (lf 128106595131529) (lf 16040902862) (lf 13087801408))) (node (node (node (lf 11074084997) (lf 138548666662936) (lf 11074084997) (lf 11074084997)) (node (lf 59926403964965) (lf 104465550524466) (lf 59926403964965) (lf 59926403964965)) (lf 123709085556937) (lf 3350935)) (node (node (lf 42334217707533) (lf 100067101294636) (lf 42334217707533) (lf 42334217707533)) (lf 1107989974220161190) (lf 6510321693) (lf 3490127)) (node (node (lf 46731190542357) (lf 116561118134336) (lf 46731190542357) (lf 46731190542357)) (lf 105565935583390) (lf 15503777959) (lf 100066497314844)) (node (node (lf 1288063580369010710) (lf 129752305074196) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 15772246155) (lf 68727329415253) (lf 711647907975233552))) (node (node (node (lf 11208351879) (lf 12482723868) (lf 11208351879) (lf 11208351879)) (node (lf 7449403407) (lf 134155988795496) (lf 7449403407) (lf 7449403407)) (lf 1098999269854716100) (lf 3375389)) (node (node (lf 17043571204107) (lf 7822284277342989189172) (lf 17043571204107) (lf 17043571204107)) (lf 11585104751532957843482) (lf 193520556802136) (lf 3440993)) (node (node (lf 954862087049461892) (lf 138552290541646) (lf 954862087049461892) (lf 954862087049461892)) (lf 125908377215173) (lf 15906726059) (lf 13087522846)) (node (node (lf 1466531) (lf 1343524) (lf 1466531) (lf 1466531)) (lf 130305886822541) (lf 16443416757) (lf 102264245534736))) (node (node (node (lf 110511187370119) (lf 98966650126366) (lf 110511187370119) (lf 110511187370119)) (lf 8929061901273753084066) (lf 6510288981) (lf 3457327)) (node (node (lf 711647915559436422) (lf 105565330604086) (lf 711647915559436422) (lf 711647915559436422)) (lf 12953542837) (lf 1990891) (lf 3506545)) (node (node (lf 12282159239) (lf 78074720927756) (lf 12282159239) (lf 12282159239)) (lf 1646665) (lf 139104127590605) (lf 12215148598)) (node (node (lf 127005875314855) (lf 1900648) (lf 127005875314855) (lf 127005875314855)) (lf 131405666967695) (lf 8389615731) (lf 864774695634042904)))) (node (node (node (node (lf 1597587) (lf 102264782405656) (lf 1597587) (lf 1597587)) (node (lf 1044928033423917192) (lf 129753378816036) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 53331750395921) (lf 16980484317)) (node (node (lf 13624254603) (lf 105564391079976) (lf 13624254603) (lf 13624254603)) (lf 16443154581) (lf 614427) (lf 3408201)) (node (node (lf 114358941237384) (lf 8265069188806141919290) (lf 114358941237384) (lf 114358941237384)) (lf 35738356211743) (lf 15906676901) (lf 10939924496)) (node (node (lf 12550660251) (lf 129751902421006) (lf 12550660251) (lf 12550660251)) (lf 7969930299079227113608) (lf 7449944145) (lf 13691805772))) (node (node (node (lf 13221601413) (lf 10603446300) (lf 13221601413) (lf 13221601413)) (node (lf 1351139264859242508) (lf 130853829984306) (lf 1351139264859242508) (lf 1351139264859242508)) (lf 1008921229322191048) (lf 3178765)) (node (node (lf 112709673787531) (lf 8265060173910305767468) (lf 112709673787531) (lf 112709673787531)) (lf 4362526773) (lf 8389369933) (lf 3424597)) (node (node (lf 46732801187861) (lf 112163608428616) (lf 46732801187861) (lf 46732801187861)) (lf 1581247) (lf 13282128667113555558440) (lf 112163272884252)) (node (node (lf 105014032031887) (lf 6567779561946705330196) (lf 105014032031887) (lf 105014032031887)) (lf 59928551661581) (lf 13724936101522781798452) (lf 6346391609265000529936))) (node (node (node (lf 7305658333200028598407) (lf 13422362652) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 8781505960878864318514) (lf 1466419) (lf 1466419)) (lf 1098999269653250196) (lf 3490077)) (node (node (lf 43432789811215) (lf 9298077846437966217268) (lf 43432789811215) (lf 43432789811215)) (lf 12819325083) (lf 123709823844560) (lf 3539297)) (node (node (lf 3691192343) (lf 76974940848136) (lf 3691192343) (lf 3691192343)) (lf 7822338331541218279556) (lf 15772246187) (lf 13087604776)) (node (node (lf 99517413531813) (lf 134151425392676) (lf 99517413531813) (lf 99517413531813)) (lf 8707800064226900869260) (lf 9298262528114529304756) (lf 7527172381168909221904))) (node (node (node (lf 92919001325701) (lf 7084387480700872769566) (lf 92919001325701) (lf 92919001325701)) (lf 1482805) (lf 6510288921) (lf 3359035)) (node (node (lf 927828394321764486) (lf 9298077847537477845046) (lf 927828394321764486) (lf 927828394321764486)) (lf 16980074677) (lf 1990819) (lf 3277175)) (node (node (lf 10330573011789929414664) (lf 114358605185036) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 57729259970569) (lf 1135037413930598572) (lf 878307492936286266)) (node (node (lf 8486322021408760414342) (lf 114361155321906) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 1071971074416656526) (lf 16980599019) (lf 10200776728))))))
set_option maxRecDepth 524288 in
private def p21212 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xd5e2ec835697570dac23a46818d0219925d4c189031a05145a8438f871e11d25d3c33102ea0ae25d2c3a9015a0f825d1c56307bd2b9e2de8ae69743131c21b84de973f064c0d54b9d89862c5a5cbc5bd172d1aae38886dd0d552b9e2618ae697371b0c3884b9982da062a573c60f027e2b9a34fc69f070103a607480ed0041198e38a8663169d2e5e2618ade972b064c5a74b9382ba06da5c8c4bd026e2c5a2edc8bb0bb62254167880a96df04c422d45db8bb6188446645db892a12dc45d8b6f112a0b1416588b91162176c45b88cb14ce2df636a86598e1619645be8b168bff17fc2fe85008e0310bc1ed46a18e021a8253bc137162e29dc2264b8f8e1604c432c8b168cc31a543304b8d816a25fa594c36b08662ca25c5c4890bb52e260628020970f02d40d64b8595a61a2a5c1c6af0c892e060988b39890e2ce25bfc5f3099a0e5422b4b7d82622bf256fc13f15bd2dee09f81aa8c63000c3688630945312dc0c9866c8bb7176c5144a9183aa2a425bcc13103552dde24980830242047c04c80d1007e00ec1cf8471030d2dd656986468d871b74361464b8d2a192a357c7150d5d2dce01980ca96df0bfc5b788b096e3128424c81aa96df225416588ba96d702d4205810c8de71bd4379435786ae115a59cc5d1167128a62668b4892df05a40e0818d031203a45b54211945208444b74b6d8382278402b81f896d7050c5a846798d2a19e233bc6f50ced2da609b81aa96cf037458fcb1f06792d96575868a96c7053c0a3802096c305d40cf81c896bf065c5a14b5d88e211bc15c4b5b875a12ba57cc3190db72be436d42b78292008215ac2b508e60ada5acc65f0dba1c425abc16d16ab12240c44aff89522bfa5a9c08315012d4603c806f00411a0638586808d8f1c5436384668d271a5434946b58dea1ad25a7c32914c92d3605a8980969709845374b49829a116a269c47d0846134a5a3c0f114e52d16032896a968704d40d54b4188ca05fa59fc06502fd2b261978ac9009a071a564c32f16022b240cd8020967b11f421284d496770cb45354b39899a116a59bc4b715e12c2e34486910e2a1b7433186db161606da59ac48d158119b6578815d0dbe06dc34a866c9667131c21d84de96631b5c32ac7010ca92cbe2f285e30a011c2638587090c212c0e5818662965b00ec0a88b2b802e0342335c66b15f32be419e4b2981e20ff2593c4cb08b52c961a9845696470c5419e4b2193f627ac12889e0963f1a4456b81b8963b144c2bf4b1b8dba1b6a58cc12904e92c5e0cb81aa962b06ac329cad30ca52c4e0c9815d159e06da588c15d15d1024e18c833c812302440028092961f144c2a54b0d81ba06ea585c46309ad2c2609b8ade960f17ec3074b05892a0622581c7150da52c061978aff82ea070a57ec49515b12bee0ce80e903812be636e869095ef179c0ba8af584ce0ae2579c33102ea29aa578c47f09ad2bbe0cc85fb02ca098419282d50d021c2c33281b695db0dac1d24aeb8e161c22574c31b033206da573c70d0d7e113a572c6d514cd2b8e36186dd0e22183a35ec3890d3f1af4385869e95c31adc5334add892a2b7235fc7010d7d29fe23b844f14fe299a56fc44f0d7e1c0432d81aa95bb05a40c44adb8c1e135c35bc6b70e112b660b681888b9f171c2e7850095af1b743354ad594ea06aa569c70b0cb12b460c98a69159f06ac566c6630e2a195a565c16914d50ede1db84ae959306740e14ac789960d4c22c455d8aba164229bc5e50a6d2b1627b84fb025a09ea561c03b01a12ac6238839e81a714c455840cf819e001c069429983ae04a414c8a949583131422d4abf8bce2af624885490be52aee051822c879b12bc04f83cd01a10f3e1e783d9095d2ae6094803b02a12ade1e684ae86df0dbc0104ab58682112c1a745378a6e11d2559c1a303420082558c057040118a63148002955f147c2bf4aad86821434225835095570744020829b03d919ee381867a87cb0f9437d4aa980b211d21b2c34306c92a9e02e8474954b1a6c37cc6ed0df118be2d5869b0c5e1be42e04aa383a200f412381e48dd7015c0fe46378c6e1baa339c7030ce515c60e880450a4a07aa016c509068200b41df83510b7a15c2372c4e30c6e1b92550c57d153f154c2aa84ae953b05dc15e4a9b83a2148c2d781ed001209e254cc5ef04412a5e1a180450a4a0d82328c343008a14941b14633890e11721f2c6330ca10f7e1f284a507bd1a6637e8698952b16bc13d4a9383a2011429281e8952315741164587898a120c26f45838b06139c2c34a8f8c8a03fe38a866281fb03f400780fe8d471bd43514a8d891610f426f4a8b890611d2544c3ad07f90e561ca838b08e9164e2ae8592950f18143018500950b15dc0e483a7833a00821d0c3a708d20e822acc55b0ab212ba541c49303152a06249818c94ff1b5453ec70b0d7929ee0ce80aa94f312f422681a914ef1afc380865a94eb196435bc70b0da918e631c86b694e70dac1d6842b07f925be4b7820b12e5165e2ae82308b2b165c277859494e312540c64a6f832e0b520c7c55f095d06160c7846d030915de0b7819b039115ce2b985770a0129b621080b5021929a60c98a6894d7067c0e14a69863e2992533c4770962135a532c165036d0f0e259841f0785027e04d809f095d298e27d84e7008207b2530c12904f1) (ReplayFast.packedGroup 6 0x8265bcc5b16bd288e00b815693a3027c0b980ca937f2744511828d137d2746145828913a132d64c28235143132ce01d81568363130405c81ae834f069c24d81b09963010c0104caf87d632b624b84d4995704c45634ca989661352653c4b3083a135246fc04108bd22be020804508b122b6457856b0ad222b2457c8df0ada22ba651c4571946116a652c45b08ae04a4651c04302a1328629b8200958f12145634173807600fc22c40e9992e03a464b81c7038a05cc1d3424b807a092a13bc4e904ed12ae25583da993f067c0e24c9d81fe2e5264dc46d08e20e8a628cc5114c932661b980ef07f9325e0cd816f038532562de834c8ce319c41a04bc983362f22649c16f167532462038c8f87560faa5ecc0dd02192f060b98bd88d83106c1d58bc10d8132362c68952991715a42fd861099130ee425744a389461c421ccc36907312b8e571844e990f263c11a8a34990b11ec25d85bd180e1afc3868b06990715bc3084c81808231fe29181ec98fb0ca419188808d67010c1b2439980ca1aca1c6c399071a11d2297c52f0a5a11d235ec41b0d79092e28f824b03d931ee07881c098f30d2c2264c779636135263ac197098606b2639c42909b131c6043816d15012c360b28b0c962b2c540bf4ae58cbe1a0a0accad315c905560ac800902a931be298820098db2d0c635caeb0cc931a6003808a98cf189445d4c6588f21b02631c063021d318605180208cc7198c3694aaf8aae2aba62fc137097a064c62ecad5166d316e53a8b3698b30d1c2574c5781ce06d262ac64b021d314e25884d498a32c0c5334c4f81fe3042586c3291619313619281990da603fc5324c4b8abe02a41164c49864e06e2623c03d03d9303606f8c0d07d52e4e06f81b48d0f06641938b928ce31a1c3384c45827e1a7a621c19d01e60702620c193036d30fe1ba8474987b175c22d4c3b81ba06e2342c6850e2530e61d883e2986f2e7c61aca7509ad30ce58d84d6986302640654c2f86d60fea616c6d517ab2b4c5758bd4985712741e24c298e222c6c26c4c2780ea05ac4f24c25875618d25edc5e30b6511ce2398188883312c423b841906962f6a611c3630a3a0f825fdc36917f515362a6863498432c0c26a4c1f8102061260ec0810319306e13885b29833151c28045cf8b9e17ca4f2c4950315276e2928364840f28344f2820713b5305e239818c982b1ad436c4c1382d20632608c32503322992607c5e304ed303624f81b498170dac2214b9b82ba064c60246bd869612e435e844c8c172e6c30546b382ba037c0bf86550d653026350838896830e241c3844b1681301e25d81390b7a113a602c0dd0369300e1e28c018d4e19725ffc5490a8e0d825fec04d01152fee06f8bb497f300440a84bf78bfe12ba5fac3db007e0d8a5f9c03b019509a62f482690b652fc600b815097df028c54846b38cce1acc5da4bed88ca0e0a5b7c5b516dd2fae1d883dc97d30da41f4435f80720d7a5f3c51b0be52f9628d857e97c70ebc25746cd82ee1b325f0c15d032606d25efc4b709ae064c5eec6d301fe06d25d8c085092215245d846c1869611341e086a70d812f6e2268a7d0def1b5426a469f89720d2c34f844c8c7318e437b4bd982de00825ebc1c1033e0cca5eacb710c1d2f4e1a589b297a301841c14bcf8e1a183a5e6c5390be51486290836097970eb41fd4bc982de04ba5e3c31503912f1631886c89787145c1b04bc18b360f9a5d4c48508b52d0e2618b06953b07d454e4b09808a14940f64adf95a60992564c4b7178129fe13382b48e2b1344313470b88ae116c0a783608e0b17cc1a4853907011c0e1e086ff893a184237ec4570deb010c1b046e38dc602ea237c4910a920e8c23785f28ddb15241d046e383e61902370c5e70be51b7601a803908b11b460bb805308e90d6e1ad84568d9f158c30846cd82e20082365c48917511aa625e8ade8d2b05d4564462f897a2c221a8c2850c5d0d362588a7e84cb130c5a141cf839e0992131c1cf04c50d061a0834c869f0d041a741db86820d420e5c1cb03b507760e581dc8d0b1a5434244a38dba128a32fc6dd0cbd07ce37e81f28d2f1c1434b46a78dea1aa233ac6f50ce9192637a86488c5b1c2c316469d8e161a9a31ac7150c6919fe38a867e8d0f1a1c34e463d8da218f22f0c6ed0bc119f6376867c8c9f1bb432746298e0618a22f0c6ff0bc1138e37084e28d931b8c27144a38d9e128a31ac6cb094518b636684a288cf1b2423340038c6a000a315c62d000507ce3158002839b07340f94bc188fe13525dfc01704f52c9624284cb16492ef60b481c286af13341ab4b1983ae2c62556c02f1559034e0e980d29577075455d46eb83a61baa54ac1d715292a6e14b8a9a8b2714d42c9459783aa165a0f6c1d103d907ae0e881ea86c70d0c1b141e783a2079a0f4c1d103d107960e881e483ff074c0ff420183a60802114c1d5045107f60e981fc83f7074c0fd41f983a607e21dcc34707710d7e1a1835e86c30d0c1b04375868a0dd2118c1d5046108ae0ea822a845f0754117422d83aa08b213dc1d704f509f60eb827c84f3075c13c427583ae09d213bc1d704ed29860eb8a60977705b45384ba189162e825b0c33116c12ee60b38186976f0db423a4bb5836a2ece24f83e897630dac21983a4975f0eb41f04bad95f600822ecc0330111)) (q (ReplayFast.packedGroup 6 0x1ad43698cae9893037462446638cc61352558cab116a5373e1b88474982f29d41da407180e21b4a235c46b182d37360b38143030d372e09b844e9b93103c1f34dc7864e23ba6e2c3271451370e005801d02a1360e0428d82890b116c22f8485152d370656681b89b7f02f408d4dbd847627e26ddcb0b067936e621184da9b6f14941b14db582622c5a619cc330d2136ce26780c70af634d2135c14304d536c618f8852808f124c0a580469b5f2de422d4ab7899a180430b82e5156e115a6d6c68b15a62dc26d5c31b123536a62da8b348b97172c60d4da790a204e44334d838872360a6b7c15d1add369621a86c08d471a8c36c43a5874a2d4a28ec51d0a36115a038c6af00e112666d28d91180212626d2c4c30ade36446d1cb590c212a262178a889b4316d422e4d9f864a19b26cec4ef0afd245e2118413122d2506211841312810e9623883a495c712ec5714d9b88720d4c1ee466d896a19b26ccc33d170a06b2013c02703b909ae0d0826a9847308c1ee4d97970a0cf26cac081031a088c10d816b18dd364e21d85869b23130405c81ac9ab335640dc4d8f89d6008269ac3ad085e0f822d4cd350b5118e62c6863886b302cc0d641738ad61832023c3590dba05cc45780468cd719ac0db4d8d8ad2130c05a8421035a30ae32e86610d4e1c4c6154d8b8642039c58f4d898d160cf26c3c40f0b4d361606383de80e70d4c242836f00e60e7a6c1c0c7024136062fd8b650c1d11a6263842d08d22f2a6bfc0df163d35f621684de9af710f42c34099813204826bcc4b509ad18e62d3863907d935de190833c9aeb355c3064703897e1c0a6b9c6f30e1d35c60c98b669adf064c19081b6980702d46018b869adb192c3624d6b8bd62eda6b4c959171623aa541c16d010e2a0a641c4bf19051a7e1b4869e8abf157c1dc4d6798d630426b2c6f10b510f1e6ab83c69ac7122c1b58431073d0dbe1a2836e9ac3158c3064d5f8a72087a6aec4a10369356e21080b70ada0f126acca8f0219355e1a485b51a19355621a858695c704e457147098bf62452077c68b09421c2202fc05f004101c620480e7191d017e36681f500e203bc1b9805e9aa7249418d89389a8b13946a240d381a6088a200c4f3068a13e41a384009aa30af415a85e904f5353e02081ea9a9b15b42d44ac1825209ea02dc1f903f6016c29b452189062b042908c1887270e4c36e83609a9715b46a4c0b71319346e68d870e97870e445e14d4787e612ba6a2c4ef0af916b62d686069a8726dc0be896c9a6f087469b82229a83147c0f64d3f8a4607aa69ec327124934ee35b8b069817139410043a18746302c1d04d3986d61b0269bc05104010b5e11382d69a6b1bcc3474d33863e0c6c47947418e822202698c19916cd34be2c68c8f0c721692647c58d191d2d965b2833c9a5b001400380f695db122c2188aec9857184424cc499185534ae2b4860c9a5321d446380df0f95348611784e703d9030e1a28474817b02f40618020977312240a28bb884d709ac0974a4b9442296c11b8a349463263c225897a8fd7292c11c8a30825f059c097447388d611ca3a1c1d703a60aea3a0c31b1a410e961d2839f0a2e0d9239bc421083a10243f5406d8e821d0c010406b8e721cdc010400180d600040364d2782da3072692c1190309348e245843109bd11a623484de88db10d426f846908da0ff425681c098f312e463c4d21862e21f2645c4bf19152e1e2608b868d7b11e435e469f88f21a7a5b3c32116cd2e7e0b781c0876b12dc5cf40f3876a03ca68fc0a30451301e23d8c06967705a459d4c1989063062640c2a119010d5e2428356986f04fc61b4d1d89a6108c36c8d1b8de616a268ccb9709422b9a68bc19f0c02133c2574d15833e0702689c065021d34460b4818d15f62d4261bc4b108ee30da687c0810a952b8e2de8ae298ef31dc3884d0d8906131422b4d05868e13e41a284f3086a3412685c343068e131c21d83da9a1310e46814d07830211d2682c59107f527064df8281138110062c884009937326c54042f185e212ba681c343068a020c249839e9a0312c465d8c5299ff065c3094cfd890e116267dc495068a179c0b6847499f32b2453a8b5e99ef1e2c1a5878e8d8303ac1da83fc8d770da42608481069604dc226869f0d761abc360460b8976182c2274c19898a1162317c5431831184e23d862e8c1b183424c861299eb15ac2d24cf3893212843364cf18c32189a0f4c519043200dc0f44cef842e14c402881fe99db015c0fc4ceb806a0232674c05103f9019e028853103f90126024806699cf21bc194889a925311f44944ce58cde19ec1314ce3866e0ae20e6c04b039933860fa8b6299bf15d42804cdd8146165a665c5d71995314e23b8c5294bb013407c4255949228d412a8a5c99b7017402b83fc99b30e4c54b4cd7891e2cca66ac58d08260faa669c28905062862512c9d30512289253dc487099a174422b40f381e629ea5fbc4cf17ed00e61cb851700720d8a665c495029a2c9c665845c881b11f420684d499a3049c0508020999f05d419781c6999b122403c814b030d151e2a385f29997179c0b685f30316332601c8517072e0d82663c6f30db1023e01a808e998b006c00680d09987192c36f4cc1816a044265fc52303cd32f604f8bf2997729d40d646f795a61bda65cc07f00ea) (q (ReplayFast.packedGroup 6 0x27bc2ef836517522a5a2efc9fd136227cc22f8e96816f27f446f804513e6112c3f780b3016e2182229caab053a3a342ef8e2508a622ba74bc44b0a1a0d443f780b715593a5611980ce9d2708cc61e80cf12f93a3e17382910b6209ea746c29d18fd30f64fc823913d51e76431879f0f3a3a3461e894f096e2bcc48e80930d161a445698b1b162e2cdc0988afd105530f619d879f0f3a18844a88e8f15e62474749882b187a2e165c280929d272bcc748ce5f06193a3e3cf879d1d1b2404163882b1cbe0afc4704e8b810229c25b6c1f116d93a260c98dbb896e36ea743cb59173930f65c8894b098a120c0cb8265173a23840988c3c9d0b36a43454a0d941e2834741c59b142132ee25b8197016632ec26c48df808a237a740c4bd026e0c6c5894e7f833219aa73ec081023539ee1b4841107d939e62fe8268839f12dc05981ce9cef04dc2264e7598b62c5a739c491073d1aae3558610878f197433086a70e261844306849d078d320e6c884a11905372e25e8dca979f1afc2508bce87070d241c14e71890e115a737c5d7164d2e6e07f8b9a9cdb04c473441a9897a04dc0d44e6b96ea069a734c5b5164d2d8e5b1845a9ccf13342574e658676189a731c0ff188139861998af49cbf12544b74b498bae2d2272ec0370309396e297854a9c2701844f241cf839e1362547cc3b151e2f6261dc3211875366e24684de8ab7156c1dc4355833219b2093c491175501ce1aa84ad095210e45638d9b008e049c70d80bf00e62d8a1aac4ad095210e41aa80c507b9353e5698b1687ef0fdc2ca4af582d22bd215ac5231a9d075e0eb81d3056914162828e1296d70eac5b583e89503021c540414382ce050c5824e59820a05fa72bc31b16c90066009801901f539561d880fa9ca7075c0ea82f48c73038431c40a5814a03ea728c97d020a25aa727ccf70f11143e28789d69b3b13946ce450f93d608d44be40278a1e009a6a3c1bf1a8d2bde1988af68a5b123c69343638a5a14bc1ca848706c5333e0788cce9ba32b345bdc4bd16f5140e012850306fe112c1a78dd10a7d39360b48d149c97179c15c4e4982da0ae2723cb1b15e135f62638d7c9c8b130c6ea4e43883a1362720cafd177600d40ab4e3589ca14c42ef85f28d030c9c343868105ad32a633f8e048d6f1adc6544e179c6a071a62ec13518b90b5e0cb82d69c0b17ec16b4a6f8bf629ba619cc33067933be1908e0e99d72d0c098825f0b6a0a8a668cbe30a012fae2168ddc95eb123c0e1c1c31c2d2ad62f38af4954b1a4c049452180ba07f20e1ccd1038501de0b580771501078e5f28e050afd032626286dd0a4103060f18579049a03040648020873701441cd809119d62c140b68cee8b8714342258ab5154a171212bc9fb1336095c4f045078a0e07720e6c2a90399124e0b4818d1a22045c0cd81c088db10d4236436f82d603b40e040478106124c2658353158e10e4023839f028a0dbc05f8bea872706141c9858687cb048c22585ab02820f942e14dd9828237640ed4e3f8022005c07d4e3d824e06925eec19317ba136271dc1d103a6086a71ccad30daa1362661c083030919ce70f81cf998604320e6c6730cf6073427081ce9c6f29d45ce4e35892a33460c68189009a00d46684d8f83a2363c0f54e33806e38c628c81ea98eb307c0408aab04351bde25f80b50dee31d26a7c2a11a9d38be20a8e029c5b01340458387800e03ea0bdc48108ca05ec1c34b4989122d22715c4bb1c1136a62618ad315d62e746d48b069c53195c3838b9d168636a60988da89c4f0fec1ff837301ed389667e85de9c4714dc61f4e21826a2c4a70fc4b3083e136270ec4b318492e0e1d5840b01c20fac5b5cb8316d5386e093815097af05a45eb8e169a27109c6894aed8a92021c576446d81e211b425284a907fa11c40e04e1981be064c0da86690c922daa70bc169038d3856004800705c6090411784f704f5384e1bf83409257040c3ec84271255384618f81651c1f064c335496f92de066c6884e0d896e135a705c0cf1699382609b8b129c0f066418d81b89c0b144c2f94caf82da179c3a14c0d8d5e03fc60644618cd232bc35a846107d9380e25a84d89a671b545758c8f896a375a1adc5d5090e0d6a3a0c409191d06866998740825f06840974c1b8bd2306a63cc47918f12e7e0cd8b9e968312045a04c4588f231125fdc41117f51aee20486ba9c030ebc2b04d3b896a34ec6bc4dff8ba22c921d1c54907450a5e14b85af8b5e177a6fec4b51bb537ee19080dd04b932b62a0836d86da0e725dac41501be11f459e83690da632b43578bb49bf3104c26c4bcd8b6a2f326fbc5230bbd37d629e8d1c9be716f40b94b0d961a37c658184d89bdf14646f6c04103d92cc6598817e9bd7146c2ef4de9893e33526f3c6030c0a18bc54385e50be537961a3834307c514ee29d8bc4976701842374b27890e2c9a364c5b70b761b220ddc6af01fe037c0dd81b908ca2eca69cc0ff189110ce2198d3881570ec40554de386e217fa3ecc42308521f626f0c3e307be0eb42224ddf866e0af2671c16d19c504be137812e9bbb0eb41ff4ddb8d6e18426ecc64f0d35375e2fd8dd58ad618426e9cb5b105d0d761ae84589ba31a5c3734c0d81be303423283ec989306646244c2f875a10ac6174cad8cd203fc35a86d3195a0fa2657c66901fe) (ReplayFast.packedGroup 6 0x181e3a786068e8f12dc3a3474f8eae19b40b28cfb0ef519b618d8e7e8c0f012439740c380921e8c303872f092a05a4061866d0dbe1a4c3a78317067919b625a840d09b238bc20187231a061e6a258c4b709621d1a31acdf90f45181e024872f19f61dec3a883170db6299a024c7a300921d2c74087511d0205e4303866c80931d2c3ab80490c6a1d461a187a914f61eca398c3430f4918d65c88ad30daa0b1c59b86e8809305e402486350e621eac3a886d510c22cdc3a946358c6a05d442187a88c6b0b1c3bd460790c21ea2024c74b0bf612ec27e82d309f2182430381971722195c56986350daa0eac1638b3700921ba63d7874f091a1ba43bd474f8bce1dea024c74f0ea6131c02447ab86862b4c5758b91173a2d0c45a87508f4b1eac53d87a48e8f0d0c006801f003600540368a7b0e8d19b60cc831b0cda2c443328aeb15a60d0c3a28b91173a2d0c3d288b5826216d431948618686003400f8c191a1a211e2eb81508f9318043e4484588f62b8a421c4870bce030a2e0c4870b8116162eb85848f93067c62c45858912161237dc9bf0506270210cc2191c651be62f386e982ea030a062c479172d01f6062807d02411b9e4c38235145d1b0618c89248d67163449a469b899a115a34bc0b91a01198e54f8b1c8ca7010414d81e4804f0a2c013464d966e04d461642978a460a5a31ec24105220b8c690463b885232ea1c3c157000a0e1a30fc14d16a909de13b81ea8bd714bc2f945df843631bc11145cd82d23a2a091c421024517162e68e7887eb0fd42ca45c3800e07b22e0c5d708b916fe2f4827105710a8e1518e1e8b6312dc63945ad816a387c53a81a68b0b053422e453f82622c12294ce4104df09bc72544e1829a39ba264c4d708c62ba2205c15d0cd50f962eb8b34869f189445e834f0992348c27088c6869f22f41f2834f0ec221d40b4830f15e6067c54088b716da22521a7cba111862e841a787cb087a2dda1a7c53f09922e841a78431084227d21a7c583081621141a788c48817102c29488488a7f123c6918a8d09be100c42487cb118e14a606f8e1908ca2daa285c16916a5128e2518c8a8a0b0cf418a8af487cb22f41f2880a8a07102406a8d2e89c31654245c58d13f50f965d083e5151a033c31085830a06138424545038b06210c423856913f1122e06788c1108e1f2405a897c87cb18945d084c910920f9426e8503098a232409b88c1091614144628409136a00ec59581528a0b0dac36080d1007626c2245c4c9109222ec1f28ba109ba23042c184c5091614144fc83bd12f9141646481371182160c507897f136a0efc50386b300861394273854502a60b1c5068125116a163c2f38baa8a07230406787c908422e32270c8c30ad22d343e543e59742230c26485691742160c4fc434f8ad20d3a1e8c481167d0f364578c7e86ef12f45b44365954e388a1a8c13700ca31e46b68cc0869f040c70541238326037409143418326184a17ac193076a2b340db42a394ea2e1a0c7c18f05e9019e10b8066823312ec08c429d93ce083c4ea41e9853a32fa0e6c65302fd06fe27885eb04f60ae203bc08316a601dc0c28167196105f625b81930cc5048e05a8d58823311e422740fd836a1b4c05bc46309a90286194806989863882025cad71821012600d801f034a316201fc193172d00f625e8e08805f16b430385b1054500a60df80a11c4e03f2012c03f079900062ef89d7005227cc4f58239046614940228a93155607b4746820304fe0a444be89fd136227bc28485ab024600044fa85a113ee086410a896b13c205f401281cd009618ec326806902820ddc2248db680030114119852503da09fc549820307a22a5c4ed8cd9016e0ddc224896b020617040be80010c7a1bea014c5df13ae00bc4fb804913d608e44be82330a322aac014850b007a311c746827f052226c44fe89ef02fa112c09183e50ade3762024c02f009225ac11981e913ed01262ef89d6805f0d244f582390bbe08cc024837706fe0dec01789d70082320414d897d12d627d408c80cf01960f4c00780170116055c0c184568427055c0a881db8912115a017c9b10bbe275c024837b06fe142c4f582390ac600bc2c289fd089625f44b589f502320a3474983bb155a1a6c37c856b0b8900be14e89fd0522112c017804906f60dfc28589eb0472158c4be896b13ea27bc08c83511d260eec0ed404993d608e42ef82330092275c4be803d15463a3413f829b13fa14144d8404993d6177c02480290472275c4b582130b86093c4f0404993d608e42ef82330092138429489d712fa278401e82131d1a25ac4fe836504fe0a341428c47136227bc274812914c20abc0ab815109120632024c2030a1627ac11c85df046601244eb897d0b8600f44b58e8d13fa140c29f89b10dce0a6c1a740498a1627ac12785bf0dce1ba434b863d06820eec10185df13ae278405b8213020601244b545bf840616fa2e1c23313ae25f44cd80370c3d16fe285853e8a0b00bc2b585c286cb142c01483650d361be42b585be839b048c0e6434f8d2e00a41bf834f0a0a11241dd8157002e2b0a30fc1131861177e11b89ea8b0b08cc2918c4708a730f44be43658ada0d0205bce951d2608cc4f580b70c3e160a05bc97d046a275c28f8233016e187422984f70b0902de119851f155626c405b8d410522)))) (q (q (ReplayFast.packedGroup 6 0x267e23b8b96933b04fc09a88209333001c5f8499786de2eb24cacddb09a9216e09c885a931306646cf49878b1a297a4bfc5170a2a115a4b9c47d084605f2025c32500962d2a4b0c1970982309432b8b5e927b12dc65b48fd82da2d4a47cc4b71679231e25b814182820cf2462cb650c2123065ce8ae514dd061e5a881868a6714cc1ba44a7898617d42538ad315d606ac5b7860e913315c42918e2490f72c5c56986d518e5205e33f86888097012c34147d1863636023d5c42d075a2fd45d747a38ad2346c645479f86ca0af230ec61d17c91e6e29185f28f332a5c15a845680530fec01483f881ef005400d80f68ef70b6c1284773960631223b8c771084210743f047718fbe10a449e476f83262c7a3b6cd7110ed0fe61fc84ae85e7378422342f185e60bc237bca311311107e20f86f680fb10e403e41b9890206e2121c47b1ced032624180c8841b090c5574027841a009a31ec6030c7915462a88b1c8ed311ec6e54603852238522e5c6030b95100620080488abf341402440a98152157a1adc4cb06b51d5e6938d94897312e4632475388fa36e22e5c5e90b951d3e14d804102a11c3e2d38cc718a51ba66368c108c6b12dc31a4673883e19ca353c4c10d4e127c24e8da3170d1a9e26080b5078a300c35384a10e1e1842327c19306b119360198c3086bb205409b8850853b180c60d4211852a0b940968a948417132c1ae42098422082c1048972840b0a74102820b143916664fd89f90b3627da22cc1751aa1111619680f1193d00ae22c802b0fa212dc04981418d222c6c639402b902e065c25b876f0ee2166443d84450da61b5407f8ad315d2381c58b81ad02b605840b18095026200ac315864f02820b2c44c808113c9111625b844509b1166625b816906322d4c47c847d1865116657c8b36888b065c2148413083a108c3e8890311fa23e41d68a731652035418c8b1f10f5103624a8c128733055c010816b0d950a860b68489183909f625b864c837310441cc40e788ae0a8422c40c3899a1f22024c0490eae1d3c3b480e719f601243d184f9003613ac00a80c301f21c8c31080df082e1ecc0dc879f0afa15a44cf41b98e461cbc0068015133a10dc3cd808b00ca2582061c4f909d6030c3cf8d0b118218843a940c38e5e10240dc843d10c2030a0dcc3bb0e5e003427c801f09d618843d9857d0e9621840a9856904fa274a073c0e70ef504060c981b881cf1e8c073801b00920054080831f067613e42798599067216344d54071800227e2024c74f088a01c402487870dd21034163872e8e9f1d3c3b4c0710f5d1116038876d0e9e1eba07ec48d166501c607e844500e21e7c3b4876d918e25fa3b4c97f033e1e8c1d5879716760cb40e2872f01aa11fc66a8c15194d01c607e879f0f46101c259875700e213620c0c18102351d7e0c98264888b03f43d1872309a213e427984430b1e003400d80cd082a1e7c3a580b50b1a2652206c169003600543af40fd81fa1da439140fd8f461034222874b0b1a03f2222c757088a25fa3afc0fb1a29111659d88c4881b1cbc3af8769002a25fc4c3801b0f5611fc3d1841509a212c426a86df0c96003400f884702a61da400a808b088a1db420687730e7a01944b8440d8f320194206477382be1b5c32a813707a21e6a3b6c00d003e006c00a876d00d61dcc032813712d11d7e23f87a3082a13444c384910df212c426a86d70caa1b5453e884708fe0d0c3d4874b0ef604dc6e5815f059216d40bf8bb30ebd261e3d1875708fe105426884b109aa1b4c07f815d1726064c3a547698ed225fe024878692d70c54620476992d633ec3d184d109621da43a58df90da603fc230872e92d71d2c3b484d109621e8c209877b02ca039c5ee48df8262307a3b4c7690ead211e1a1800d003e121c2658457108e23262658cfc8ed32bcc3bd88c70f2e2cec39782c305ee1da2463caf30ef60b1c39785cd058a1d7a462c4d1068e345c313427d826a09f43b448c186860d1c21d84c707b922d656f86d488c305740c98c5681fb12dc0c9841501be118460680fc8f5703ec5b047a5896e2da23b1c1310b6a1d1a3a9c0c70afd1d1e7438b428e33316c5c846fb8bf6128e1d584a2874701941d184910f110e8e1a1834500c201941d18788881b038408742318bae2c92024c2310f4a1e8c02484b10e5e1ebc3a58413159233e436a876915a609f45ce86230f6509f61a18131026e17043d442518df60a144df4231881a1c8c169801f09fa1c64152827d081a1e8c27c801b09e60054118820101f616640708747133209444cb4747934e0aa44d146e78dce286a024c0490f2d1c6620687a309f2006c279801519f61c642c780fb0b1a1cc607089a08c6b308462046078a9617ca258c4b10e8a130c25e8730881b1e8c20686d30e8e104c31a8c530c0d1d1e3d287ae8c6b103436986348c0f12d43a3440d8f4a1ebc20684b1896a12c2206c0ff0f4601243cb849506861eac684879b081a1b5457586230f661d4c6eb86110ec6158c06383df1bca12a467d86070ef630443ab47ab8f4601243cb86230f3e1d4c3a581971c391e96024874f8c4a1e5a303c01b002a05a460981c1022e03ea061c74b0f521aec3cd40498c0e030c3a780488ea717ec3d9474f862e1ba2024c0490e5e030c3d7862102d21ecc3a58b050262365c5ce40c38186) (q (ReplayFast.packedGroup 6 0xade0158866809710a4586402b905a252c16c804b0d2a00ac15b87148c7732bc67d8e5e856f24dc15b863b05a632bc67d8e5f06150ade15b863b8fde208446345db892a17cc0c58067057900ae34a804b05b220b45be863b00560c5c25b894100560c5c16984d102d20ccc11486270c32173450280010bb518ee3c6878f117618ec3f78bad1cbe235a5d6c2d304fe0c2a5bec82d009624dc01582bf09a2189c18488e894eb02cc6cc4695905a012c34a494182821fba264c65715a603fc36a84c88d2b24dc447831b032e36ea2e7c68b01250ade2f38caf092a031c0b684cf0af636cc6f282b708722b5c4f683af1ad60e542e742b7896e25045be84d88097252c416804b05b1050e27d802080971254311804b0fde050c65782b715ba103437c80350d290ade3b9888e828712dc0a1888f15ba04c44ad84291c722e720a1c4b7121610a46f88c108097188c5d684b7009623f457e813112b6250c5ce8a7509a5012e412888f12b6242c608804b01fe23a43698143056d2eb6206806f15ba00d40b48afb175a055c19f8c96975b050c3d487a700411dce25b84290ee52ea60418d0e96171fbc63188a6933b065c1ac42d9905a0b644198805966e1b7c3498093126d0b66402882d10662ea459b86d301fe1a1c447832f02ea19fc0cb8e4b04be188c41282d9044e2eb2412c5fb12b5208618c8936900b252c4168bb3005626740cb84b710420c8c04988c70d222c2c3f78b1b100a1d4c41284d897672ecc4854bbf8d0a23d25d9c197175220cc59b86d30cfe0c8c311895b1c0a2eb618188ca91eb0c8c16b402b805623d25d4c8e9127a20ca416c867105a248a5cbc6df0d2622be18e833c905b22bc4168b9717522bcc4474ba98e2a2ea45d6893697530c045d485db111e05a453582dd0c3201c25d6c7ef12160c744634ba98b9a223a5cbc82d172d1e6e28c879a972f234449b482d929622bc4168b8d865614a60b68ab50a5126ae06e80b7021e136403086d51356062a416cb3b0c46242c447895b171a09ac41682b78f4e1ea43a98e031286100c21484130fde254c66183ad0866326415b4b8d9676223c484c8e902ca2e5419480ff05ea1b4c0988e0308520b043f78c1f114d22be4338923115e2bcc4844b899bd20992484c833121224dc59b86d301fe35bc4474b47859a23a2484c90912452a5e36a8e0c921322bc57988af1066252c484832b04ce2d7459b86d301fe223c5f0846101aa03744a98a890fdd24264198623166e1b54569875f92b6223c3af88e891a30c8474448af915e20cc4688a9691e302fc5c448d185ee248a459c35909423912457c86710662e3425b8b370daa2b4c5758b471212234447888af04ca12846ea82f911652d1e16188e8905b32743694825882620945a3882c971b188c4198a97921626761638936915f23d416688d0890b2cbc23a42f18166069a159c2c7059a242c57b88e881cf039c24240a981520bc2158c2b105660d92073ca9701cd1bae57986ea90b716344ab4799815212ba242c8af0f3234fc24246bb90a623ec48289010d76242a052c4c716b5016602c84af07f20292234c4c708d2395425747f7933a216c3fb45e98bd232ca1fdccb514590346002800f01a10d1e1a2834707f60122019c09d0065277e69e88908bd3005c00480d0806700cc06845b3851a277a27fc4ff0bd2008413985b28017002c00e81568307060c6834b87802200140ab4b6d83ae333c02480e8879b12241e64b6b944638f2571c1e50ca62b8a4bec9d71b7a25f2114c2291a3e271e05381c0879b133458483cd0d35117e266845e92f7271c14289ce8c0725ec11c89ca8b8713a4560422b845608a427385c2845f08bc30181ec88af0f3422b4b6996ca0a2414089c696cb334c4de4b55802e00240654a23800e288a5a8c09d158508be27384e9177e08ba5a6c519155529262918c46946f29241428a36967f00dc0f24237846e272a25cc3ab09712cae2988ce917752c0e0a6818495f311e468c4ae98e22197c0d34ae5885231da44bc89711551bae64b8175038e11640df86ea95c701e40c2426d84da16ca56fc4cb1ce12b5e21c857b07bd2b3e2bd84cf1bc12b3656e813102b22e72564c1691c2e2ef244bc89710dd228e25a8c8b083a30a244bc89b113a210445185fb0096225a451c8a9064a059460882f50cca03fc0988aeb0da6299c64588a71cde228a557c08118ea086c28c8220870f38fc1c34aad884215a41e24701875a1c02551ccb90309073e25b8359067a073c0c88aa28a9b17e42a68610954f121c3704aa381aa2f1a542c10f067a035418a8a84816f191432480ff0db202dc0da4a938986108405a8569078a2e1a52fc3650575068e1168c4b0456068c2574a51834221e643c8323065221fa43ccdc710f128e650c8a410502288250cc28b050a2862518ca39050a2942517c4c317a9283e68686f5166928365c28b90940f0c8444445c78b8e16ca4f6c4cf07c108d6000898113da08d44ee49e789962d6a28fc48708e9092628f824915551aae25b8e39034d0f1624f84a10d560f124edc1971b1917762ee845a93ab328c0aa49d38906328a4e0c65708c6398a4dfc00517f126ae5698b78934f031c1f049a3832e2b3c62448998852226235bc41d0d6e322a4d0cdd719521c1a44cc4c309b2129c36a47738ee6136215ac2b51131) (ReplayFast.packedGroup 6 0x346446984bd0d8a1c4c35682430ed2143417e88b70ad602cc4e08e4507d6191c24e865d1ab619d411e823f04a600c40ee8d130ce1122e09f8bae86ff1ed41aec2c70fa5097609f835c83e70dfc7328cd703e609740b6852d15fa182c5dd425d84ba12f4449890f15a204c460f82c5115509760d98cd704b90df6236863083e707cc1bf8e650916335c25e837d02da14b457e8bbb16a604c40308503032606ac32d86bf17f2247463c891a89171124236863119ae157c25e833b0b16122a318c169092a179c31d8afd1c82142c0948a5e8b17065c2e6879d0df6241416288a489171e0c748437f9cca12340f984bd0916249c41b8e8108f6224c53b846d12ae2ccc3ce834b0812251c2ca885b06fd122e0f98e65091a12f4245881f0e5a1ca40cb858b0dc6201a245c4bd08f6122c74085fb172229dc33083490e26375c64586110ac618c4599879c8c6321d4445843b1b09122e5ee888108da165424589208b1711b44178b330df61e72271c83508ee207c41a83191865097619d890f112625442368bd70b9a0c744ab885b01aa22ac3a081f10d7219e412e41f39cca123427181f30b1605b466b852d031a2bf4305cb5300c204c44a888ab0d7a251a2c5c1f309c62bcc2a6c83717ba224a0f9ce6509c62bcc246844903e605b466b852d031a2bf45a98061026214a418a84bd17ea140e445886f0d7a22220f9c4e30bce39942af848d020612f4281819317ba0c8439687291b16383c58f833d1b3220bc0b1816101aa038c344868b0d1e10d45698aeb0de606ac2a6813d03e618c4320860b105615a46958bcd0b161b22305c3bb1bba02ec2c48c288a072bcc40385030bc30b3c437450395e611ec68c8877026e12f4281888b0a5615a45be80b90d16069c615833d083610245038bb11119140e579847b1a3221dc24684c70876140c295c2fd10e9140e23d8d1910ee099c09b87550bce15ac2818b710cba2b4c33086f30d161c4c19e8bcd062a16242c68b5d17962232281c47b026e179c25e86110c161c442da865f0d860a742f981a7048618bc0568349075e0f72271c37d1cca0cec48782c7106e138c708889289c7243c2368bd70b9a165442d8ced115607c44f4437d9cca0cec1be81b306720c844f8437d891a0cec1be8cd709c621f4480846d17ae15a4281890489c712341be833b09c60ce418e89f089c712f466b879d15ba04c460d437d8892315c236859516660df440d890512021aec2c688e886ff10f4508437d897a1e74163882f183622bc2048bd90d150d060c984bd026e11ec1a082c702ba06ac2da85b70b761de43ba86570cb6197433086550d7e1bcc389817f0486153416780610692226c23788fb06f20df41bf86c70b4e14ac2f084e298af21f4629c2c7100d2f56708890c8d530c843544a6d816a39ac5364baf8b7a28ba5d6c31d02811af629e86bc8eaf123c3ab4a2783e2016c51345798af2337a463c1df138d1b8e18c84bd118e2ecc73f8bad0ede34c437149c786322f524e0cad315d60faa2cbc42d175d081e209820687a7165c66e89c687970f2c1e984ae8d53064c5bd89c10d51312e18a81409887064c6e88c3a97ab024c344868b0cfe2b4c5758bd4983b1a2434581df0cfe2b4c5758c1c987b04c4709496f81c2105c12e810f0b4e07bc0308d5e8eb317340b4849512de2c1460984ed09ea074c0e881311752081458b8758986312a40e04c2d82e602ea371cbf901c603940b0813d0dc530a62b58bcd8c1a2f342d14b5996b21832612c31f18430594335491f827e32522d2cd730b4905ee1e8842702f524660708cd4922f245c48c8917081e247a60ec31717a9306e18e88af1b5a2312544c0f11511205e18c8093102e29ba606cb85162d300e2f88364972f11dc5cb84d69033384440c4bf986362fd60c98d97035523162b488c497e30c846cb4bdd864200f25eccaeb0d3a15a4695844b0e0503d662180f500412f565378ceb17392f1e070841180ca10440874bbf8632248a5d9ce5719152eb60c9831b1b312e9618a80d5193d238e17f8b6101aa03c46468b370da61abc64882cd11c50fae26188b2821b163420b80e10b4a0fac08686ff8ac62e92377c5a50dde1bc43578aeb0dfe0faa5cdc05908e92a960ae8cee9213322c55287128d9f2bac3678bae8ebf0ecc2b042b7856e219a05bcbd901ba02da15bc623056d1a560b6832b15690ade15b875f1676223c5cd875f056e1a5417b895b1212242a5cdc75f171a0ada5cac16b0319026604c811e961b15b44674a0599f62b223abc1df0ead0ade3118923056e252c4ad88a30d29240e5cd865691d310f42048a108ebf1894433862310662eb45ca8a050ebe0adc4a58959166e1b4c35789030fde2c344744903865a327c22280d512060b0c3a088e292071d0448146a78ad210843534bad85ee28125caca0515e61d7a586c1350b591d7e419875f12b22cdc36980ff111e2e54485475f92b6256459b86d515a61d7c15b894b12b22cdc502832b0db21bcc23f8ab502b6223c5868a2896fb2bac5698c82940b28144914b0d97be10742b48994940b20cc4ac8623056e256c23f86b7129526860cb8d90932b09642d249419c8a35cc67a48d7834e2dd408848c7832e130c4d0482d8bf62efc7224821898639145ac83588f1b0da431c42b787760adc34ac62512b10b6625a85fb1329))) (q (ReplayFast.packedGroup 6 0x30453386df0d26024c148802f02d21b545698029097a08943eb8429039d096e2f38e48818300a401784bd0182096a18fc5e702da176a12dc5d30676224417f8337124a0c845ea833d0bce05b43458b8f0bb5030601780290f5a1ebc72f87f1097a0bfc3608925032e29d418488cc805f00bc060825b106a299c36a8ad3100e0c5e12e83b484b7030401782d118be0b3443b40c1805e0a44060402f84b600bc18b8a0d059a2352168c2cd11d5096e01784bd04b620d423b8c33063a2bcc40d425b858e2bcc16688d2805f0a44014825b062e0b4418b84bd005e28340ba87d7124a31cc21486d50dbe2b4c34981cf839e0c2445c4317897a138a168c47b026e174c25e802f141a249453386d30daa1abc56981c9924a05d461981ab059e0c540c8849f113a072455f80d501e2245c48d8be912410a4617f802884d301ec2ef425b897a0b1c5cb883482f72c5c44040c18182299c36a8ad302f62e4462f88808183030441a4253913a0b2c46a422582d21d645828db50f0d07ce0b5806f031905ee23b84bd103e201c18d8c32818322447408924805f243438c88f2805300a473281f3005e05ec49384bd0fe6065c19d8b670126224c3458659018105ee4938a0d106d038e2138b4080a3085c595402f8052399419d8051005e0cdc0bd80e30bce05b415c825f102e07766b8888081c712f40d082251ae2162c43e819714ea271c07181df0a5500be25e833b005e05a40608caf19f62bf45dd8af50262018418a833d0d161a3c5698649152606ac58b8191123a070426380d51b36100c08740c182d20ccc5eb8bbd01aa12a40c88d9b080629c458280610262043c5ba81aa805f123425e80c102ea1be40178123181a09742f3848d138e0a4402bc0e5057500be2f384bd0e8600bc0cb85fb1042303409b880b118e0972017c5e7091a112440f813708f6077468c85b511aa2afc2a385f3123614e42a18065084e0d443c688d7123a248405680b3098e0eb4216805711720f7461185750af2077c021802f04d1030619d833303de094c16382bf062e20540608a271011094e506881a844b23cc708888082f7123425e825302f6048c0cb89db04b62c5c569868b067a0c6c2f0880682f7123425e8225032e276c0bd825b826e201c415831b1afe35f4417417b8bce2c5c3a3865b15a616d435086550d162afc2f9833d0a720c6c403817b1111089625e881f110204dc0ee81931c5605740d585b50cb62afc32a83d11b5507be40f81cb858e23ca091c81f059e2272060c2c7103e065c2fd831710420cf460e880a80a300a40f987d70e3a1c8402886e30f8901463eb8a0d0f6a12f456e8131181900a602881cb1cca07cc0144057898e1eaa014c7f3091a112401488ed027e015c621889280af393406a8a6d12a235f42ca885b070e26e2014c7b30f621fcc25e826b05a2224c0c9831f0bce05b41338ab505760c540f780dd024630ec4a886650cd2131c569867706b237ec12d88cf0b12216c1128beb047a10b41d6802900ae07dc0608a86863f224c0c984bd08920cec4878a69063e19943348ad30c9219dc3798359119e0b1445581df067203740918951098e0d3c576842d075a251c2138a8f135202b46968c22869f255c42d896e85a309ac3d987b1091a39340b48add01aa304c0a4806101ea255c2ca885b082e2e0c0878a1112a2191421b86af1cf6251a11ec42d075a336c0fe83710a6a2f2a09ec42d179501460e5823d02da2bcc028813d0eda0b446b8816085a32bcc2458d190d1611e419e8c71140d058643b82cb10dd04f655a8315067a1a2c4e082fd01c5039623a85370a41038e6b8887480a308f457981f30f8a01443e685bd0d51014673281cb15e607cc3e281930e421c740b685e7054a05e424684bd04fe099c55a82bb062a0cf458f866b0d160394071816115a606ac098813d13ca18ac028867d05a214dc0fe42d184060b4211ec1cb1cca12340f9823d069e14342c581931c22234c01f848b018a118c33288fb17260b2c4828aed1135162e43e854d857e21da286cacb1c9a0c5406a833d0d121a2c3578ad309162a4c4708ba11afa2374472858d1cf50d3e0f98e65039608f41a78d710a1914ae162886e8a1b21f4457868b138214aa1a7c48d159639340b4831501aa063419e80610d161a3c4e08649021e109c17e834e847b1f4c11e8503857e1f3211ec7d3097a08f470887c4847b09ac391871f091a39340b48add01aa06340a480f50fda163411e87e3010e0b143e3423d881e1bbc2b582fd0f95072e0f9823d039620dc0f9823d0396153457b8341859a23b20e5c1cb0f6a0d0440a848b0d160cf41908af3100d0d0657b8d71100d072e224813703960bf4131c1551361077625e834083970cec189847b1a32140c09b82cf054a0b4c13389ef13620a7c14d89fd13ae16dc2dd82630cf619bc0e581dd01660dfc01884a114f1140e3e68af717ba1f1211ec23d07d720dc163890e86ff02cc5748e44847b39940f984bd06fe08f419e868b0d1e2b4c53e8aeb0c922a4c1f5881b120204dc12184c716e2069c1a48611015a158c1f183df075a10dc4828bc711f50fae1bf833d0d16122c4e082c710160bf440a43418c262f3c3b4425384a6206c1a0887c84a73844629423d863a206c23d8d1911a604dc11e8661034e02cc17e88b6847b0c7440d82cf08f6) (q (ReplayFast.packedGroup 6 0xdf444d890106b611e4136c5f31bce150c136851c839f1ed40e782cd0f990c760ba82d186620ace254879e840f123421b8353164a17242f7836d0a39073e3da8af706b9072e15988328283121c2eb8b628187050c01480c31cca0c740e58169040e050425b8a7b06922ce409882d1039e21ec53d83490ba2121c479891d0bce37fc23a85f312360d9c29c847d084a23e4351838085a3050425b8a7b167204c42e884870fae1f4c58b85e715a611d42f986d507161d4c3f14141971612dc53d8349167204c428181cf02822c5c15f8ad311c21b546ff8b3d11b9081e18e81cb0fe235a43d68b39028a05a453d8043068617442668487057e24342f384750be60d9c29c852f0a2e0e2c2ff86f5128a109c31c895506e60e9c5ad41cb85a20ea459c8a7b00860d241a185d1099a121c0e585e702ea081c23a8ca31b86386c0e781c1070e016471f835b1bc5072e25b8b390262125c0e58ad31bfe10621d4c4b7167204c43eb8e750f690b4641a8a7b06860b1c486820705a10c763f7831d12b2248c0cb82a286af387c2d682a3039e1b5409884a106922bac6d0860e839f02d470f82a30daa127c34e83c282830afc46a40fb999217ca061c1430052128c7328601033e133425783a914f60d2459c8131090e03ec0b48357096e0ecc0e78535090e180406184cd039e067c2908141062a394c02c84750bca178c2f3851d1201073e0cf81cf0fa514d605a83c31802069a1d9c357096e2eb417f850286af2ce407d8169026213343008487033e1fc410f81a715a61a2c457890d039f179c0e7421f81660c0446640fb94f62ce40218601033e133425782ff0186121c6e1899902a22bcc5e080111a2a03ec02c83b308ea17942f68b2f04020d5c292820517fa087c017889a8a5714dc28e45219896327a28ec35b09962a1c66844798bca2cbc5438be2880f101c23c8c908a1b127c1d484a7095d12a65ad8605150e2cbc6e744a38fde0c7405a84c112b21fbc0a08ba50ce50df605a8aad1b190dbe2eb870b12fe1b820c8c4a9032236ba103ca7b1672174426684870bce05d42e286e10a5e1d0c28b83950a02152c38583af05262fdc15d819d19c107262f38487157e1e7a0a1c33b0392050c310820706de0df418643b99b52173a1bec1c90286081c1b784c51af611b4024848d0676175c3858b3509da25fc0a780e90dc20cca1b7c79d098a11b4310848d033e2bcc25183b9058e039c1be883681cf123431084c5033e128c2c38d7b08da01240b485cd159639341b78afb199a039c0548115022e25f41268bb90ec200821bec59506fa20ba251c51d15410ee62ca890f120a0df62b4858d1429081e0148143040e20cc2e6837d0a69081e0a180290392252c23689530c42256c26082b31246065c41284a2828707240148e650c121d44290852b090e133459c8a7b008614340b485cd028a2bec0a18207195e1b2a0a1c16915f6067c30080c106de12bc0a183b88a1b14340e5cb3914f6010c09885d1090e072c2f381750be614bc1ca851717fe152a0e5c4b70396125c4158ad30daa390a286c5d1099a121c17f8ca50a1a151e2a3844d1035151e16382bf102914ae30487510f4e14ac2e682910a6b229c162890a8a570cec419852b100a248a295c833063a14ac471890a8a570b1c419452192b214842e68d69059622a2290cb390262253c2608521181a2492290c83505fe0b42286c5e7174d138e6578cfb0d95125e0e58b17103d11e660a84d8889b0b3416388d288331b54224438791c2247449e882a867305a430f41c981fa0722113c925044e233216bcac70ec62c920e5c4b70395089654a8ca483972cdc16386d51a9e23ca0e4c3bb0052072424a81690b9a3994304831d0ea22e2c59c8a7b1bfe0d6c66681450ae2072c1038caf1a21081e19d8333044a016c07489e30eee07c43ae41cb82d22bec0cf8af30182345c1b7805b0792008427a87ad0f421d742a5820683930eec0148e65089a072419c8b39026220d41c3881e839311e42e88b391bfe121c09882d7096e2cdc23f86d30daa1abc5698b170392072a16bc9250d82024c344868b058e19fc3578ad3121a2c5c5b885e702ea125c16b8475119a0d9c6d9841888f30eec18e444d899e0eec0cf86010f920c742e88b391bfe121c1ad8d1716b60ebc17f8ca31b8600440928b2f08ea17ac1ba4449896e2cdc26b847d104d10664a289550b1a37221c3c4b718190d6621c8cac86a3130c60641cb962e072a1a7cb250a950d3654f857e867300ac418431d80562562129c2dd05c60ae2112c31d063223ca017c2c7058a2022014c0290c4200ba0e7cb9b16c103060788e4c805f00a401780c1039e125425e825308ee299c36a86df15a61a4c04982250bce05b419c813f05960d3461b8c3316f621bc2da8881062a064455f8601057a281c20c888b0c362d6c1b24339897a11dc43b8321186508961128c3284a723ac44881930642365c5bd41cf818200bc01481cf097a112419c847714ce30cc36a8319063a2b4c53e88d50f0e1e0c4798253027e0a441a681a7089a1f5c2da80ad016602d41a48abf11722b3c48e433991d624940cb8b8516f50a460b484951a2218c40cd8c7a839f00bc06081cf08ee12f456583151865073e4758af3057e2432060c0c1039e0a4453386df0d26024c6bb8880844b0c8418e887c839f) (ReplayFast.packedGroup 6 0xb52064c12f019105860e5821f0b6a17240b0818b82622d5a097c48d0bce05b40c586d119f632bc0978ab3004212a41d88365095e0aec17782bc82c328bc3a3868b1996220419e831502c205b42f382bd098633ec657848d0a5a1f141be888b153a07dc176c51d063a2aca10fc5e7039605b4262848d1a1a17cc29c897f072a087c50742b399f632bc0b685e7053a14745598a9d03ea0bb415d421f99ae1f14444842706da0aca0e5c2d5043e1d5424685d70dc214e459a814f1a1a072c2c3840307222f0c21682b38f8a22243c6888c8397123426285d70dc225fc59a814f0262343443085e7100e0d44440829d03960dbc1ca854102ee1b34543850104db2acc1db41cb86a2220426183531112178429c85431bce14741598191111a197437981ca818700bc0148003018609b470883311ae21f4a1b6c48d1af90ce6559851c866338440c98d551b162412136c26d10f90c6e14289ee85ab1884449426d898a2d242a6425f884e0da45f483e7020a166c1c240c38186151a0bdc073040d030e014802f01861884708890f0bae2cd4098826c810b021437640c38006315a014c02f0c4200a4061895a824705b42f3848d0a5a0392061c0290186000c091888f0642130c0c9833d0d162b4c5bc8afc8247223c1908e0f02ba20ca061c0030052223c708890a805f39940018029018600bc0918b39026205ec19c825f10ee174424385e70be612dc59c813105aa220458b8ad30daa05843a9854911110b5624385d10bce17cc29c8caf167229ec0218343026213342e5830110ea0b2c4378bff0a92150c317857311120ebc21187530d561b6405680b30de60f843e281cb085e223212fc21f167212dc09883b515a61b5419884d6843f21dc166880682f7048c0618891067605ec10f8d531672064c09889250bce0cec671825f067a1a24345867f15a62dc416a421f8602180424385d10bce17cc29c8caf03262ce453d8043069204c44668321067a19ac345868d08c6119456986a11b22069c4a7821f1bfe1fc44a282b30702103c4aa417b91d60b3441a412392b22344447402f8006399401480c3005e0db42c584b7167204c409188d3076a2b4c36a82cb0b6213643a9889b0fa6104c47d8bb11209048e25b8b3902622b42017c0c3074e00ba061c0c307520c6c59c8ccb026205ec17f83b3024612dc2648b16876712dc4038e75110105ee59c81310ba6332c55f817b032612dc56a844882f72ce409884b708921b5417f8ad302f50c6e061888f05fe00ac25b841d09b21b7c349892306360cf21d4c0c307522e2c1d98b3902620c8451484b715a2206a1d9cb8b18ad0ea606183a7911e12dc015841d09b21b4c07f8a691215030e06189591122064c665833b106a0bfc0ae8d530cd5030e4ac88911716030a1c3c7ef054600aa07dc4950bae05342708585030a11cc07d436d921a0afc475435d8ac2380425286fd08b50d062028be886730ed456986d51c1a0cc6190846305e90c760a5820a8567132c21783ad15be2d6c64c8343156509b6261819317e206aa0f7c3211b11073e6958c2c839716346c34195890e132c5938ca3194a04947254143826238dc3a940c3954a2062058c13101270ed417a8ad308c62a5a017c907057e239a001c0c30c42030c0a180290676000c058802f06720c32017c95b0fde000c017809301c2254a058c0290286030c00180b1032a0fac3f985e702ea2a2c19d8927106e0c64186848d0bae343437083490a720e2c19e89470d1a019424084271811065606180b10052050c001819501b60ee419d84c310c2207c1be891d061a1e0c2f3817515160d9c24685d71cde34343708b25029e0d2429c891b00ca120421383810c721a9449086930c960dcc542419583de065440d8e85115d065622685d7166a04c41a840db87721f5a058c02912b600a40588b47106502c601481430fde030c00180b10127130c4918197104a276c0498bbf1b32252c34580ad098e10b436740b1906632343f789531246105c0708825012625044e3868f1196077c3248b0a815f14e43c64019803201242c384c508820d6c23c80af151502a671f85768007000c72680d5005e02c47268acb0b0e13141fb8af302d2123406d8a810862016c0548b2081b739345658587098a11041708d468163393456584c502d2067c246835b1afa012400c847908ea02be1708058805f12343f7895b09861e9c3d4850506fa1a244a586af174235f44a18953191a39ea001c1cb039e00bc13688370986205439587290e5a1314430819f091a0df4415835b040e209c21381950d121a2c05886af15a62bac2868131026604ec59a85b50b921834307851d0ace159425085f50bee149c0d680a50dca02bc417800301b62fa20cac19f0e5611e419e82bf062a206c0ba82b28163218439584c306fa20ac1038827084e13141ad8479102a1ca4396848d0d121a2c3578ad315d628bc28681a716e206ac30885b50a1216e405880af032a159459a89d30022049423a84a906ce0dd441783e90a4e036c5e2426d839600bc0e7834104da0b34198426d833e0b1c2628861091a09b41ad819f059a234c3b385e706390cc6261837d11c109b65638dc3040d00be2eb8af7039e1314430819f091a0cc441b872b1036130c1be882b06b611e4136802e8663175c262848d058e243c3bb84c3059e))))) (q (q (q (ReplayFast.packedGroup 6 0x24e4311800312721254475819300ba257426180d3056e04fc2de803f0fe237cc388865f0d8606c42288119129e0d244a2808308722ac201fc193007e122c23186651809034e02e823312ba130c09780d30b06253c2b780b911d6064c4c08225039607640d788df15c508964a7840308362ddc4a241d98986072c0d781311a4a2892069c7af0f5a08cc023835b099607dc0f680d3030702fc365816702d623c2069c94512ba15ac24a88eb04660c4406988a903b2060c50f8a1905ca0d32069cd27010239f40698aae8307076429e8a210bde2872097c95d11d601743f880b3030e197433a856b048a0a2c11f4101800602cc05c87dd19ae24c206dc625014308cc310831280bb017400188bb0c4a233202ec0a100ba01a631288ea80bb0284312862312ba089402e80a10c4a01a40d982f913bd031665280db19450286050805d044a000c49c80c501490396539892c818b000c46d819304ca195c07f8be102f20b4449b86610e2613140348315091a118406e89350fba031430685b513a6329406dc1711c9503162b185691262031c2cb40a180ba0894001893911b623dc05080a58c4224ea02ec05d119a089402e80a5018a036c41a830712ba130c0b68495124a179c57e813113461fc469380e5067e0af206dc0c5014a017411280db0c46257206dc90d11d62bbc49240c585f202960b1805d8c420894312800311b6017405240c385be0b9415c405d8006208c001893b098606cc06187dd06fa01744988915018a24dc69c8e288187000c2f3816d19ae14b44988afd17762d4c44f8183125a0d9c20d853d188a030c49b405d8986000c3cb879503260df449884c7018a24dc02e81f706b60c5406e81010cca2b4c0d58131158e04ba062c193000600fc24580c508c6097a052c30d000622ec001893b0f2a208c3cb88f709860b0444f80a50fba335c60f8e8b010224c4098816702d615a405e8dbf024203542018435087a036c49a892d097224da052c0030582227c194800309860df449881650f2e1e54246819314ca1994569848b035624dc09881f7094e309c55980a481b7335c4988d551af6161c49a892d08060eac06d86b10d3a2bac6ba83c084bf199449681b5172603545398934814b130c00187970f2a12340c9837d188224c433286670cd2131c5698aeb09161a8435a81ab035a24dc0988cfd040e143459a80a5069224b42da893504be1832112c2250c460aca198c62111b10ace00182250c4224e2112c2b30c4a0894475431d826204dc59382b6844b0acc312895d00320acc3128225112109a600281e104d10bbe2658ca4844b05e446682f9124a17ec42282b7090e0b0c4868175065e179c57f8c97044a0ae2176cbed07a10b562b487e8856700643138003110e000c46d800312760acc49b82d188f63462159c00312760b54246800305661f742368b3315e624d449889150e122582159c5e702ea2a2c1b384c300061e5c3ca813506fa24c4159892d0902019421382d1122a2d7c3a3865b0b6a1a841c18d0c85a30d6c2f38175098a12340cf82d085ab000c15ac2c311ed0ace00187970f2a0b5c48a819f040d006600c8623003218840b140e78006319a00cc01901ce20d40b182711121019e15d80670be509c619781d71409058e001893881cf039c3128af30006221a02ec5e702da2a2c24782b9057a09c429b805d02c5006600c82b3106a22444ae892511d62434130832315ba04c446042b38566006441a8b3b11210ace31380198032039e312830c80331894001888700060acc00c893b11b6123c599846d1c9a035400180e7126a24c449b874109161ac200cc00311b62b2c0b48e4d033e123c001893b0fba130c1be8931174235f4496801915f224da159c00310450a7602480f1080109b606784cb13a109162b58b59030d090e0638ad6843f09145a842178bc6171a089c1130c99082e25e824283ef122418e41dd89e238d20e7c4e506c5072e25f8c2a80ef0d0c03b41c9842e0e6a0c3c4c30c9d05865d08d7d06c9053e728899a824715bc091414b829e082a091c4c301720f1c6c840db87560d02064c16915f6061a061c48d0bce05b469381c900ae0af416d8336812b355c695402f8a7a1e8a014c68514dd000e01780030052030c04a814b0ba2332c2e48161098a03246b887f30a5a048c15a88ab0bde0812064c5b502da05842f3848d0676130c0648337057a072406d87d103b903262ea85b50bce05b424680c900ae039416d82bc819313142468321067a1a2c517813117322a0c36e80c8839313145468d5506c9058e24682ec8297030c2f38029005e02540b68a8b098a1234001833b166a34342f9814b12fe0e2c29783610a960acc19b8d7d0391025604a8029005e000c06181610c42064c41b832108150256001802f0052030c0b081930986072c2da85d703ee2a9440a872d0e520c846b88cef026604ec6cc833d0ede058c04a868b0c522bac31f81ce83ef28bc0f741cb898600a401788610006030c0b08193098a123459a8d0d0262010c0d5865715a603fc34581cb03ee0b5410f89d3194a04945918e4a843f0a742f386e112fe087c177854b150e14041ca817704da1b32177c52f0a62056c4b58a7e843f2ffc2a1821e85ab35bc40f421f8bce099c14e81f5067107de6b7872a83eb05dc0fa82ba8397130c5fc416182c2) (ReplayFast.packedGroup 6 0x2f62ca86b31429009e2468b33117600fc2c184d1003209fc05e82a5140227744b68a170b56339401340bd807e350c098888704ca2c4c50082a711ed028e310862501c224ec05786250132028c070848d16660f1a051c62101c2221c49d81930c421234599826501c21c2449885690c221c1c38880ff0cbe2f840d680d5015a046a04cc62501c2028c41180af09a20064581848d166606140a4825f08d60a7c2f9818d02d6373431080e10c4a0bf445d85830abe05840108ab30132137421a838300e1028e05786210c4a03841878823091a2ccc2af84d1003218840c2846b031a2c0c6e6829b053e05240b585f304be06140a481610eae02f4010811b014609340eccd45161d058627684f51c76152a057c4050c4a03843ee84d10032188431280e1015e0bf445d80b302c206e60678583007e26320b0c0e10c4a05845d08b4512590586070862506da06e2057c625037218840ec80e11276130c1be8931098e179c0ba84d1003212346cd8ba11afa0584201892d015e24d20b0c29502c10766070836d09a2006431080e103b20f942eb8131122a0f04686834909a20064118893b125a2e7421381e2878309941e0893a83c7078c32d41d981c2245449b8197097a11ec09b8613035616d432d86550d7e082c1a481d911ed06e6070862510ba0fdc070862510ba0fac31280e10fba189407088870816189407081b905fa22ec481818687c31a9c4988d7d126906e6205862501c212343538931174235f448a83e102ba104449b83e5026224b40dc8934882311ec09b840f839a2e721f4c3e90359102e1f5862501c2208c24684c3030a0634098815b110e1f740c986a7035624c432b8ba11afa03fc357892d17f624d2204c4170ddd0d363318be70699101607083a687ef134400c40a58c4a02921f5c6210c4a038449d43e9993a195a1f3c193098617ec608866515a62bac31681ad0dfe1842057c0af0dc10f86032892c87b70f9449b436d86da208a1e3c931122a11b426181970df624d21e1c7dd07830df449843b99262130c1be87dc874f189442e42b982ca0e9a0f7c293057103860f780fd01c10ede17e884906420e9e2b5833d074e19aa070c00301c221441e0800301c221445dd800304790e4e57983c0847b0b343ff40e183de0e0400180e105fa21242b58393107e08f44298db1184a0cf41d3c49b01dd08f600187bd01c20bf4424856b091a179c13383a702da0edc5cc82bb084e105c14f885f10ca2afc11e43a780061ef43ff8ba1168a217a1c9c00306da2bdc086c3b30ffd038600187bd10ae0384698883e81c3000c19d8609061e1ef4001836d0ffe131c001833b06820cf4344868f0d5e1924379839310ca043407084370822217a1c9c00307261624167884103be088c29c85490b4e109c42f439397d630bc06a8d1310bd07be1c0860900060cec0f78393061a0f0c428883f10c60ee43ff8bbb078102565758095074d0f0e0018af310a20f0615f88528727157c246800307261d2441f886307821ffc2358dcd01f606340c2886708e205ac0988149053e097c01085f310be14e420d869f1b4a21921e0c00310c60ee60ae84bf06422314250866a8727000c1b682b390c61ffc1d9846d00062194204856915e6215c16f85a5191507be2468381000607bc1598393107e218c3de87ff097e15a421083b710a636c461280ef06790ede2f38b9902da0a7c14982b90dc20c5429c85a906790ace0f783810c12000c1db883f10c61ef42b482b310ae0bf44248583019e35221dbc1ef0702000c43183ab07670b1c42943ab80062bdc4848856875305d42f3848d06de175c2c3838d0dc107be1c081ef074a0e4e001836d0ffd07be00181ef07260e9c38986931aee20fa1d3c0031a5621442de886683df000c1c9883f03de000c04a84210f7902562b48aeb012a0e2a1d2c2cd072d0e6e001883e872f000c42843938006218a1c8c34907171a745758702870b2bbc480438385d61e620ddc41703750e063108379800621b2085c10b12ed0db62478c1286cf04ac13a4365801e31a21b1c00904e90246119822c80a7121c2488650809f1764048804f00a612442a2839707b60ebc2424361884e1dc207cc6cd0575015607c8aa900aa03e2046c04d01190d462148350811b045c0464351883a108c3ef434190ba0c6618c88568663106c3f343078b1a2552176c15d0cd90b7e2c688648567322c6358b1085570aac586894c855715ac2b488be84df13a427b857e84cb000c26084c3125d08de4de82371385097e041843d074909162558cbd07bd08fe00089b6844b0d2403082c90556227c23386ed06f224b20f1c06509021a8432a82ec82c3058415d41c9898e137c2f386e103920aea0ecc15f059205fc1e8889f00c211bc496412f9832120c2628392814308b4000405d8006236a00cc00300320174311833080bb017400c88eb0466189418940198142188c05080190c4a04bc15b82d112b904be00c805d04660c440ec80a10656075c0bc82250bce121c11f812f03c508fe4cc832b165a00ec42381510d9a09ba0f1c2330a1e25f42ab81e2844b006409a89b083b300640508625058624320e5c3cf0b05028602e80a102c506c659f81e500820612097c79b155504662b5856d1051036e140898481a704a4659403f8ad615b4497401980ba000c00c80db106a)) (q (ReplayFast.packedGroup 6 0x3d46bc84d9056e11fc20e8e6f105500fe424803f1015013e027810f0606026617b80dd096a215c44088b9032615ac02680e50fae247404c881f012a307c661889d1bea246a06ec30305ee03720a5c33f1591037625a87830f0e215c45c856b009a1f5c72f881f166e1b545698aeb16fa1844306891d02462dc204cc19315e21b545698377076a04c4737802a809f013c08740678b6a175c67f82b6809f0264181806701f60adc23b80dd009e03d4424404f832e03d4027887480cf019c41f885313121ffa033c5fb007e201c40580671035048e2da831c81330c0c04c80fb056e11dc09188490e921d2c0418e5f0f79048e07d8acd056d044e71b8d7881330c0c25a811310921ffc647847f0e221adc04180991636218c3de886509a60eb4594885e82270c0c19f8197007e202c395872f009a03d407287b5056e20ac0748487029500fe0cb84b508fe00fc59b86b71a761b5446185b515a60c740d5410f804e189a06ec85301ba22da080c477125103d65708c8e81df12d456d40e58ad602e420e849881c7104c2c6870e81bf175c55340dd9a66383205ec1970f4902be2b585a2814b121c3828ade813312d4647841318ed0256098814d076a056415b404d89860132041c4b515ca323a033cd671c8901462c684130ddd013e1928c50809b16c436a8ad315d622ca01fcd33166d00f60988b391b4d00e60988b390fed00be2f3816d0575009e3108027007e0de401f802f007203f400182b2807300f41cd803e804f009c01f83a50099009e3108039005e013401f803d004e0e6c02884c5091a019c1d4823106c900e6026803f007a00e41cd8af700a100e601f800310da1894017803d007e12341cd804d0006009c030874b0e92215c3de88670bf612ec02883ab0bce218c2638341067a3604345868d0b6a2bac35086550dc2184429c80390ac6038c42f8437157a013c1ef405180060eca026c02f009a00fe052862510ba134400c803d0c4a025417e803f117615ac304888708da03f42c180bc807f189404a803d007e2bdc443403f812a014431284c30786189401e82fd1176221c0cf802700c21f743ca88f70166057c3cb803f06fe235c2508427010624b41038936812b025401e862501fa0f1c44340958c4a0ee4312848d005e009c3ee8ba11afa24d471686b30b2a1cc2033c5e702ea1d0c37c86d1028101460178625104500f6028803d005e01341d2803c80a3014403383810079019e0ae803d00060edc01e800305da215a028c03d000600bc3ff404d80061ffa01ec6210c4a0144312885d009a189417e88bb005e009c030848d00ce1f7401e893b0326208c498815d0246020c49b403d8c4a00f449d408388f60ddc09b81cc807b1894246843b098e157c0c982fd004e018426188230f2a057401e893702f60f94496813109022c52033c8bb020602cc0dc81b3020622ec0598ba11afa0d9452e8b7312ea037c1f08932809b189442e8625061a00bc01380611276208c48a84c302ba02646458411126224dc11883e5125a04c4240840e805f18840178067004e01340408083000621b466b800310c6210442f8569083614f404a8d64809b00bc312830d00ce0134057800310a20e4c41f40af80061ef4001886d1aee1a2c001886308420252026c625005e0c340338027009a02bc1cd404d891e35f4013819f159639342ca82e1009a11a2057c00300c21ef424784c709be100c6be800310ca037c0878645064206ea033c02f0c4a01461fb885c805f0144001802f0c4221b2028c0a5005f123c312802700ce02040418cd7015e0d7c01782fd00a203740018841058a214a06ec8bb126e227c498892d0ad60d2c20d853d07161bc46a6402f99ae0374001885710be218c420841b005d03763048937113e24c4496834b0ad214f450481d9141502be66b80ae80cf1824312802700ce0bf413580dd15962bcc726816905b60b7406a804d0226058456e803505360394001874b10921d243de886701ea15ac25d886505be1022072c8bb0f2a23dc3cb823507f603d46ce82a90b2a1acc1008a2a81bb019c17e8625004e01840b080e502da2ad418a80dd0006212441f87bd10ce0cf42b584bb01de2d9a06ec8bb10ba221c3ee8193030e03746e040e581ca000c424883f10a636c415c40e59176217447b88870fba05dc08081650326061c32b865d01fe19245c981b5022224d406a842701c9019e247802702d605b40b88add05260a7c033417182d618940b881770006215c41f8bb310c505de1dc885c82e305b4247802715b20a4c14f81c882d71894247816b02e2000c3a587491cc105c631287950f2e39820b5c625004e01840b580030342215c41f8853033230820b5c87910ba23dc44387dd122a05940c986a7126206dc2638d7d07ce19a449a84030c92037c0874161898a2d22028c5e715b205b4133829f0576014437040678bce019a0a4c883000620ea097c7d500061ee2070c7c100061eda051c5e7014502be24784c5029a177409740a395b205b40f7402781c2009c1d3403d8f2a05740c9847b026e00f40d583150cb62b4c32a86bf02fe082c1a4822511ee179c55a817102ee23c41ee83df095a0d3204cc1930e22197c0d5803f826204dc1ed40278132189405780e109a2188424680191666028c16982fd1176160c01f8d4305360a4c14f802708da) (q (ReplayFast.packedGroup 6 0x264054807500c205a4005805d092a328401a40a9881a007204cc01d00ba125402d840d00c2002c01ac01d167605a42d884290dbe315406a89e104ae093c1e989ea800b0014008816280170074005871f0e46052a005c01d001600ac04c400b84fe007424a805d02d23a2c02d81f3053a2bec56e840d006a002c0a286cb1b1e13b427a8ba9040a1d7204cc169053a2bec00587670d95002e206829d15ba00d400580a280fb17945db405d84e20072028c2f111750076001801d00ba026459b86d515a61344028813500fa0b0c3e782f1117624f447783010c4d01f600e8af300fa0266001801d10450176015805d003b188c04c8b370daa2b4c01580a9003a05bc476813505e20be4467416f803a01443f9401d8152026459b86d515a60144015816f036e04d413e82d105e216b42da82b7065a007417c88c2836f00ac0b780a9009a0be4458416f81520cb404c8b370daa2bac5698051005612dc3e6813504fa0b445b886110b6a0adc00e82d4815302640db82c3127a05bc01588f3124e0cbc0ba827d05a21a9c2da82b7015224720dbc16f013200ac59b86d515d611fc46a88ed083e044c5a1812311c105be04c805100561f3449e87d68153392c24382ee8133188c41b80990372247c0b782b6803b121c26580a9003a328a0b7c5b10daa2bac36986af0d4e06dc196819f00a200ac25b872b1056132c05485b50c1e12742fa89191ba502a6243819f09960d6c4238ca302de12a405441b7903e188c0db8487032e06e4151882b099620dc16b882708fa34ec5b78112837301443da41b7856e207c04c8159827e12dc0ac8b16813300ac40a407b94060a9c4ff405180f60144015809900060ad446d409995e601ec028807d8056000c46d893d122901ee001882300a3188c0158051166e1b4c03d819f065a2bcc22281c501aa06dc16180d500921abc3b388e501d21634209809907da23841b4807d11b906de59b86d515a61b4c35788d3121e2e24482407b80a200ac03d802b036e2cdc23f82c30daa2bac46a88ed012a044c6458b43056e04c473488e0836f2cdc36a8ad3005612dc4698b5f11e501ee01f81b680a3014417c802b00a200fc03d8315103612dc41b881f102a17ec1608b4b10121a0c33f8b1b0e0e134c64588271b0620aa03dc02b00a200fc03d802b192e09d425b81b901e207140e384ad08e22ca4544882709a61b545758837103e322c41541b98b2a207c40a882f064609844c3407b8056014440d803f865e05d42f38ccf1602325c7258459007e1bac10881e100f62afc601822280a312dc0c3819f065a11140e280d50b2a202c028885b13f501462b58051105d06de57981868367000c48a41a782060d820d0c02b00310666248835882930adc0a4418f97160f320c3c02b062105ee015831282ef00ac185417180560c320b5c5fd042d058e1cc8150828f139c1ae412f82da138a088ccaf052104360158ae28203126c1e240df8c0a063a05ec5e503b902662598406809f13f427f403f865e2db2015c03f004e00ac435403f804e00fc18281630057013c01f8b8b0056026400180bd06790266015803f00060bfc18c404f807e0c14015800305fe0c6419e80bd00ae013c19b89f080af000c086404f807e2ce4149848714f6133418482ff02ea179c42180df013207bc30a839504da0aec02b81f504520ac4079804e813300fc26685e714f6121c04c80df072a0dba05ec6911636299c4334099807e133c2f387431672121c1188293028e07bc30c82bb02d60ac2015c03f060a2174015803f060a0bfc48a402b807e0c1418488bb032e02f45c5802b126224dc20e8696805700fc05e8b8b077600ac0ac80bd007e0c140cb84b7035604c457e8b8b077600ac04c8a670da6221c62788f6813300fc0b88b8b05fe0c14080891108ee05a425b83091176026409780b30852135436a86df15a6192c0d38c3d0221026601f830505fe0262080c101032e05c401f8b8b096e0c1418488bb070e299c36a8ad3133a00fc18287dc820300fc18281711716142c080819702d212dc26b86d515a614fc0d54171807e0c1417f8915017b00fc1828197096e208c59b86d515a602f40d58b81126d05ae1d6842f1a6a3264478416182d2070a0a6c74500061e42051c33f01d102663be877f1cbd025623b8098807f009c01f895d007e009c04a892505ee053204ac027007e053401f80a3012a009c486886b060620b446640a3804e00fc051814d92720376001886a8147009c01f88350bf60c0c466886b01461a0444840a3804e00fc43584c3060623342fd8dd7004e00fc4358303119a1c1c388867f0cbe26743f88027119a0b4c05188f51219028e0ba8ccf0452165411383071465019e4428003107900fe08780a300ce0bdc01f80fb012a0adc23b886d124e224c487832502ca0bd431a81310852108c3f98cc3128d028e033803f0f621ecc0a54067807e0c0c46782f710da20dc49384b700ce11fc61a8197134206ac18e8950813304dc0894095892a009c051833f0c4d013e2f387431086050201fc0271cca009c01f804f0132189a027c30305fa245201fc04f007e332c08782b701ea09c4181816d109221d404a8b04807f013c0878303007e323c3888b1b0cbe05346bc80dd08fe04c43ff83b5100d0536181803f0bce05d419781ef01bb323c3888b1b096a) (ReplayFast.packedGroup 6 0x3dc081800b05f200ac2e68169027503de07b8197804e05be0d0886a81ef0be4014886d05f200a401580f682c7132c0ed403582de00d4164884081b311fc06c886310ae107416c40f781ee215a0aec7ff08fe35e436c86f30da603fc06c8863107e058c20e815d1bfa26546ae416582ca0ada0a1c8570286065c07b85b5062a03120d7c1af096a21b20d7c7ff107e11fc26b86d301fe1a1c42b419986a606620b2c1af02c906ce36a8a7d0ffe301c42840f98012007c09480f882c712d43ff883f01b2058c57841af90ae1ffc64288508353217c6fa8840834f0064435419790ae1ffc1aa883e8323069c1a883310fc106263a580790f5d05f6428801d11d5044e3118112806b243401a885282df20d401a87fe82d3214c160885082c733cc6fe41138056189408982f902c60596014886c82c7006443441138c4a044a0a5c34506860e7203ac075172904ce03b8018822700ac09982f90225050e42b87ff08fe34ea099c86b0f7a04cc17c814308520cbc138885700561ffc23f8851190a34ec16c82b70b6a065406c41438f7a21ac2148e030da620fc07f8c4910ad04ce0998853028600ac3ff82c310a1050e3a4874b029501f6248807c8277225c39987350295026604c8e5a82671ef4429886b107e12d4025412386c609da089c029003103de41f885115de214a077c3fd07fe0dc42ae40d990c615a443640d7882610a43dd40d581ee1002060cac7104d02c619488b6814b11fc0ae8b3115e100a60148927005201e424380a500f20074440891d083a15a470186d515a62bac1da860d0b6a04c41c8845c8053029425b802901622544060890f182203fc3698e42818302c40148dc5106e2bf40988327012502c605e802980521dcc052802901aa01e406080b101f6228c1c288e08183029401580c081ab00ac06080b111461fa447e893f02862bf2060c47f127a1adc47040b1914620aa014c197014a007401482a3111500a6052802b018202c400e888b10fa322c1308c7d005102c601580c1127a02c400e80d508fa1adc44540d5803a016e02d87c4816300744518802814b044c4938123022602c4052807902c6035c5638b25026216d451780d481af121c0c984b70f0a1e0448d88f3085216c444c847d02ca1b5436b8bdf176a2b4c57586a101b2035c49083b5035a279c098813b026604140c888c90b6a0d24077860d071217dc2fc85670a75058e0b1816d00f2121c05880a5032612dc21489aa82c702c40c98123012a044c40f412382c6044e0588773014902c600e8881003a224c052807901aa2b4c5758b9d1cda2d0a052c0790996007425b835b030e048c5a480a502261e0c3eb8047123602c423e842302fa23ca089c4b7003a01e40c38123014a132c5a4835b02261fcc3d88047128e02c42698c4d121d044e03c84cb16920d6c16b8113016205bc3f1411385ae044c0988b270b6a1ba40b48d3a8227024c089832502d311f447d40b180f204fc5ab831501610296265888111261f143aa80c7008e222423e84d308460b6436a86d70ac62bac3508d35160e22342da836915be02941a48bd108d5048e0b481930246249c40f809502c5048e0918dc5106d048e03c82d70246209c0b7c47d022639b469d4169803a22044498123100d04fe24385e702da349c12d8b5702520a640df8606818b121c062412388fe044c0918d3a812b22d459b40798c4601de15b8077186e0adc03b891f017901de15b8477096e00ac26b813f0da6025403c8b8d00ee058e01588d480ef0adc23b84b700ee135c36980ff189204fe01580c1803a21da05ec01d112501e615b847700ee01e453380bd01820bdc40a40c1856e11dc03b807914ce02f436980ff1892207a05ec6d70caa1b5456986d301fe064c09b815d17c239640d4407980f2007403b82b708ee12dc26b86d515a600ac400813705e20be44384079856e007403c888080ef188c15b80bd032601dc060899f0fe5030603b802b0f9902f600e80770f89025607f8193017901de03b82b7186e025415b807714ce1b4c07f8193005602f65a788d2812b188c15b807714ce1b54569802b00a20c5a03bc62300560adc23b801d096e02f43aa8877112604fc2de8ae7089e12843628a7d0d7e198436a870d035e135465384d3012a183405684031116222403b8ba2817b007412e8877192a224a04ac4d309aa22242098433111901e640380951125017614589ac80b723f44444051892a07cc6938caf1c82179c57e80170012007c09480f9017a07f200ec05b02d2007401a800300ba2ce409885b10daa2b4c180805080b705a400e8035096e000c49b805d08ee10a426a86d515a6016c46d8163060222ea02dc05d05fe05a200ec01d092a01e401a800302d21f740608af30b9a016c47b889f03e216543598a2a82d301e401a81b282c704fc178415989e613e42c8834682af05a44cb40c1922a03043ee412f896e0d5a06ac6d50b6101e603c8197006a12dc001802b00ba055c0978b391bfe04c406a81aa82af12dc00187d909b21b54569812f1b6a2ce2097c1970006236c0ac8386822317445bf40d595a61b543ee8e1f126102662f6838e80f300d4001879500ba0074169803500060264054849502d2304c0c4807901aa0ccc0b040d5803e0d0c53d8156815305a457d812f19f6044204cc7971cbd017638a8035803a)))) (q (q (ReplayFast.packedGroup 6 0x1d22032c00b0052075403884fb09da002c311857e80c70c0401440618ab2051a028c00d03aa3182024c1d3003607e2009c01300de003c0c2401b8016307c040800f003601242ef404b91b2000c4264049981637b2007c00d001e001200dc2211bde086a00ac623030d003600a800b003613e4275800d0b02331404a401f801625f4014400d801a01242178158802b03043cb400d80d6012c006872700061c92006c06b002a00343a581310686000c09b81350f1e17043b240158e2e000c38d400d80d60144006873b059e1cd2006c015001a012c028808900d6000c3ad8063003d0146035804b009200341a2801500a2018404584910a92052c2018431029a12c423f84d50dae19540bf815b02be11d42f3873900061daa028c06b00a2000c1d1801f803e0534258801d014a1d3200fc06b009601241a1800d003e21846b181530f12259c2138cf7085a25a2028c04b00920d0c006801f003600540288861091a35f46b1815300da1cfc5e9873c80a301ac39d804b00920d0c1a2814d096231cc36b8655058e1ce4032873d092201441cf4065801a007c03283d112ca056c421815280a310ac028406b80960d0c00684f9003613ac00580cb045a02c44238a7b0afa01aa058c62503110256116806b801600a400684eb046a00ac0f6404b8096188c3d9804b001600a427c84eb0afe15ac4fc404b99f6003400f801b002a02c40258003057e01aa025c09519f61e4c013873b0986012a058c0950162125467d834301821c6c39d87650f26130c2c280b50097053400e804a816b1e4c024834309f213ac6be878b0afa02d42108569132626442188e4e8183000c3a540958c4233ec25880950e96000c02540958c420252058c049001a13e41a2801b09e6032c066800b01aa164409e8095829a00743a5404b8e361e443a6804b0ed501462a483a080530304466805100562c244248003117601e40148623119e12dc0268095062a22c40588193012622dc0988a650ef6199407f85b515a62bac369860d035a383470183bd08fa230c1a988bc8163212400e8874812b212400e887500a200ac5848849000622ec02688b10162024c14489d88053212400188bb0c4600a2028c0c11092000c45d805100f22332028c0c1119a00ac42480031176013400e8a7b119e22dc43a88b10326025402880c50262307c1608894818b212400e88750ec2233c26183b515a61b5470184d3083a22f402388c280a329ec467848710920314028884914f6031400e88cf0996232456f85b50262212451786d51c06100c06b83ad048a0f742b180ad15d2183206bca2f0daa380c06b87bf082a21ca06bc4c3145e1b5426b84630cca064c69481b4818b006442440c181ce212205ec0bf076227b205bc0b7149a294c2ce8a54816f02dc2d0859f14b102de7418a4e815f007400c404d8c46013401480bc809b188c015804d10da013457980af11da20dc59b81350daa2b4c1da8892815f02dc0b68e8b0656002c17b81b102da013446785e704b60b9c12980c3001602bc0e5850e816f188c05b80bd809a21b205bc6230016013446784b7017a064c3f980b3085202da026c0c10016182402680771091030601580c0810701343048077010623f40b684b51d1615ac0d44083809a182403b800b109218240268077056e020c07a8856810718240418271009a0adc03b82f70366299a041c609009a01dc00588490c12020c02680c105ee01dc0d74083809a0adc06084770c1201dc34a87bd0106215a060c04d056e182403b8a670daa2bac6f988508173298c11640af84a601c2051cb0908ad016e23f847d0ff10146461812f0f950136026802b00a20cbc1388aff018901460268175090e0cbc2f382bd0a6e392c0eb86f9005617542e4850115e62b14580404d8056002c028804d00b6028c0c980959162025440540a38056014402d8193009a1824014832b0146039404a80af02e616d40ca882a815f12d43888b1b0cbe134c1da8131018220aa02dc04d005601440058875017216d40b9871116362cdc403404d80a201343048029065612d402d80af0b6a0c7c0988c1701ad02be02d84b501ae1b540c58a2e80b7064c30480290656121c2f3805b02e616d42f9831f0a7204c404983b50cae197456980ff0de61b547068463036a0964057405b8e22197c0c583b4809b0144243800b10ea179c25a804d0ad603642da85f30a72347402d40d9809a12d40b987111636134c02d40d7801616c426987cb11fa22f205cc56b0c1200a419580c50996222c07280b9083a0402051c19301ca15ac3048029065612d447084cb018a16d430687111636197c59b84d3035632ac4064051814605b424385e7096a035c06c85b502e61c4458d84d310be23f45d5805081b3028c06b856b090e179c25a8609001617cc29c8d1d10be23f459287bd0b06033c6a5886281af002c42440a38016028c2da8849096a05cc3888e470ffd028e01586090146035c195819481af18240ae405182e61c4458d80d71c0500fe1ad834e8017188c0cb805100160be4015803f0225028e01487ff02ca0364265814280a30be40288029035d014600582f90056044c47e8afd00a20cfc12d85c3027d002e00581a1001600d6013886a8017044c01a826901ee0a74081800b0e92028a01ac13b004e044c07b8103001600d209dc0270226) (q (ReplayFast.packedGroup 6 0x860e880510ca2364c31385d1164e132c292807b002a03d40f5819b02520284086816b004202ac018853302720f2405b41399b26189c30a8e66804313bc1d780208157019428f4073817e0674055404583a20054039804507b904de24a80870dc2303a068c23301a100a64d38028814708cc051400b801600a209ac233055504ce1198bf2825f08cc5a6411984662922089c233034504366d980288203090c01440ff8466187207dc2331d1903de11981e8804b08cc01240f584662c22074c233188d039e1198bee81cb08cc54840d98466320206bc233158503561198a9a819f078401440cd846607b2065c247005103261208028818f077c01440c584660792061c24d005102e61198186816308cc0bd40a5846605da050c57b0051023e0638028811726fc047403f8bce00fc15e40838c4a05ba006c00d02ad020600680c880f700340a04077801a1472039c00d11e101960068b2e80bf00340394051801a2f02024c00d0925011e006805e807f00343664031801a18ba010c00d17ed006e00680e8802b00340104013802602045dd8e3b0056006a009c6230026210400a803101f60062018c00d002600540328489067e05844558033001600a4041801300ca011c450889b12e621ba00ac6250026210403b88a880270cfc101800b021a00c41028623005600540098049001a1254005818700d605b42df85e7171a030c2954031801a00ac101800b021a00540358623000a004c0c380290bde00fc5828b2702ce00c4478807a807f00342f7820300160434015801500d6188c00280130052022c56f803f030607dc0a281cf046a01440c0408b8c46002c0c38005040604340158029006201ec0698a3880f708d4037c2e31471010e0a8815500861a6a036c02719e100d630c803480bb017414485b280bb01744dd403b8fb224ac3ed4035804e189c002c02b004e002c014826f000a00ec58e85ef0aae01bc01a824900da01340d3403580de002c01d8b1d0aae09bc2f78005067e00ac03d804d003200d203dc00b0aa200a4015806d1a82002413c807b04a901be005803b163a155c0028033005601bc5848249119200c2037c00b00dd021e24a85f280f70a344bd406f8a1e00a201dc00b007600140198029005601bc043803080df002c1378033005601ec0378b091a8209240458009119237ac15b8035009a09e44bd809582721ffa037c07b0016061c013806f009a21aa037c00d001600a4002833f00761b9c6ce826f006600ac035806d0a3618746f58a870aaa132c69b806f012a339a036c06d14720a341458a61137901ee005803b000a00cc014802b010e01ea04ac20303f60812043c4cb090e028c287403b801600cc106855717ca15fc1ad818705c628e4018c07b001f00ac42840058056092c01983d707aa002c0028be5163a003c01983bb13e6275c4fa803b139e295c144803080770a2c01889f6801f002c002857f163a2f94015824b00660f5c1ea833f077636740c3800f05ce0d6c6598b8702aa2d540928c930a523a2c0ff820519ce28e450d8a45148e00c4521400f801a002c0c3803b005600cc1ec806b001d0016015803307ae0f640058d9d04de139c2a98187010e37ac0028e24810f00342a9803307b2002c015818700d6021c01d800f997a0f3c0078ab2810f00ac12583d711920f3c172825102660cfc0158027109a013442589f1054e27ba03dc079034100c62888031041e0dec3388506800b003401d84cb00d60ce465e809f000901be64f84af037a29aa019c0c5019600cc005802b002a2c240138029014201bc5558a63169a13a403d8095055604640268a610162000406680a5010e326a052c191088e28c204ac0cb001600a4015801500de035402082fb1a42000203dc00b019600a4000806f002a05e40158999001602e2037c62301ae0adc05080c5019600cc005802b002a2c2404a80270052061c155804d014a0b0c08c8185010e307c0678191088e01bc17182dd00f5035e06280cb0066002c01580151612009c014845f01ae117c22e8489023101be06c8a3500de112c4e140d984721bda050c00b005600540f2800703ce139c06580a10051031600a800b0056036411580c481b7036c51682831385036e30182390506261206cc00d019600540058c811d1a001c0f4806b00122a8c01482fb023200cc01380d78556013416180a481ab288c0c7899880e328f4141807081a300ac11740cd80162aec73e40cb801600a431181870066005404a802b019629246408453136e0b8c1418a008197002c0148623030e00cc04a8a17051a0a144db8a0101620b8c22940b1802a002c329802b019e03442f48b2d155e0a8402440718c062712019c095001600ac31188ad13f1005604a801f012a00540058029019602b4005802b0052188c4568b2d0162350c0198070816300ac01388110fea203c409841d0202039200ac015012a002c01480b1019701c410f8033030902962b6856b11fd005604a800b005225f40058029012a005406280a505c600ac5968b64818b0254060c00b00e200a2052c2e3014902d61468a4a8163025400f40a596d2087c052823b01b502961408a3c802b002c00a40958016188c2c1408b8056092472e8d4081131cdc0448413082e1f9a044c7370fca10a44a4406f8fd6260a036cc87144101ae03287950006) (ReplayFast.packedGroup 6 0x3c1468285136e28040208129042500260248a16800f17c42f78007002e002400886190c361854006812b005601741b3816d00850046039810e801301cc0138627002e00442f685f10bde001c039806f0056186430d86150012018c010805d02522c6402180231c7a026c05380c2804715242a1802b00ea390423a837513ce01a2010c0630a92150c015847500ba04a45608b19008602a4010805903810086010807506e900860ce8373009e01fc0c6400980ba029417282e30011005e2f7800700ed00462f885ef000e003c015801700ca186c0108011024a27540b682751471004600385ef00ee008c00b802100ca185430d803500de00ac56084f10a9613dc2f685f1013204441ca838d14462dac0698010804701cc007802b015e217416588408043001c2f7805c80130024026401780e6009c31386150c3601b42f78007001e28e4006c06305c60b94026800f00f6002601580d3004a29ea003c5ef005600342b88e310082001c081802300ce032c0648035001e27f41468979135e26dc4d980970a9e0efc05d86410c861a6431b802c800f17bc015800d0ae238c402086330bda17c4004801700ce032c01a807300de009c313861b00c6048c13d84f10a96001c0ba838d024e0f7c04489f4800f0024015827b09ee3a3c0038219004e14e40d28011004210ac02a814f005e1f72010c443024e12bc157808107e6095a008c3df1ce60dac644400d802e019c0658035019200ac10c8073001e009c10a80cf0a9200442f785f10bda189c30d861500c600340108ca502aa1944018803b05e626d41468a128063009c313861b0a92048408d8337007e03ac61c843e8043018c010400d805608640ba8475177600ac10c806b004e3294328803107ea023413982f3001a10fc07980468063009c1ef8121032227d2010c16d1bbd0046015801700b6019c065821900e6009c2f885ed0a86189c30d861500c60d9c13a8011187e12bc23a83f907de008419981c6805f009c0018045107a014c07181488043047401080e1008a1f7200bc073021e00ac04380411c620854033803501920864039806b0c2e186c30a85f10bda2f6c2a48031002e023c6098e1b00c2055200bc06b005e005c3a7408f80c6003c19a8a51146d023603580270a9200c4700875f087d021e2f78071001d019e039806f001e00ac058812f019a03a401b8619000e019c31e807080cf00dc033800e80e701cc042c62300ca0b8c02f407b816a08da039c5ef0016003c03b812f00e101be00785190a2a01cc311806500de017a039c5190a26145428b807300b901de51c800e80e713a4007802b004e189c53d8a391582034c171804c80bb0174007407192f60a341418a4080cf01ec14686031385005616e82e30029019605c806680bf188c00280c0807f075c01f4017802e03e2028c0d10191013611a80c2804300844b8806512c500860108050806f036401580370c2e017c14b8df709ee03ec0038119001e03fc026405f8c2e00ac07a80d9119200cc058404d812201c201bc05f006e148c2b180d9001e00ac08c80db01aa03d40138623009a16bc4648134806f03ec01b80f7153203ec003863d0ac603dc00780d9042a0394039405f8c2e02c2025c1990096017c03b40838bce021a040c3f10ab50056174801480fb24f40d04079832612dc62e800e80e701cc51e8283139501ce0398283139a166c4e44073947e166c51d40698912076c37a845a80cf002c0b84065820e257a010c1090041014608589a48077009c01d804500a2019a02dc02b05ca04b413a405390b2011441c40518852108c3e1404b8b922c92024c28d047d011601380dd008a000c43680290092179c0018321067a1a4458d8a670ea6219c42f85d115790126024800310810126165800e808b0cec304810e805300a4001885280530afc007c02b004e003c025800f005601a2007c02b0092236c0058623005601440098815008a00a40078079096e064c4768b370daa2b4c5758b7d076a06b44708131015a132c5938487014616d46b0801e80a3188c015805300a2213a029c05300561f340228029032612dc00580b307d1014e026802b11a5014600586230ad600144fc404980560e5a022c02b004e05f2014c02b10ed00864d281051315006e489800310a9005606f8112801b003421780f1075a2a2464c80ef173e01cc0228471186100362ca800d05be27ea006c00d003a020a006c0150c420034020800903a2008401580af10ba02bc00d4021892a020200dc23d02f9003600a800d003610e401580f5010a031200dc439099e07440508101021a00a405e8525075e0144032807d072a163c05b401581fa189a006c00d099e29ec01380530142023c01583e307be12b41d881d10806018c057885d002a17c4024834100361ff4166884c80371b6c00d4015815e074400a81eb09ca0084076808d03fa0824420401b80b6136a00ac1d100a217340aa81c101da045c00a801b17920ccc156822080a7003426781d100da1c0401580cd09ca139c28c858f00a60ec405f83e280a70144029809108a501ee51a8a5b0472263a029c0a5033e02dc08a81c0804301440e0400d83a219446c986270ba2014c5938021002e0674006802b008500863288d930c4e00842e88053099601ec055802b0ae102ae00880c70b9a328a03dc02b01e9))) (q (ReplayFast.packedGroup 3 0xc00a80570c2e001c0158aa704c5005630b8007010600a2006c003002a005c00680630c46185c0038083005600640578a510126221a00ac015002f188c42e4015801a018c3118027002a006c40e801d00f221fa00ac00f00fa188c41140038c46003c00a8039001e000c04a80030262005c59c87fa802f000c015803c802b185c0068063000e003c0158131026e01c2006c623014a186c30a800d002a0002008c2e300a1003600686230c32185430d8617001e00ac50b89dd051e0a1c4db8a01002e08d404f80d30022035c0528455156d005e31182e30149004601580d303b62ae2006c6190c36185c50b802b01ea) (q (ReplayFast.packedGroup 2 0x39c10e811f0096022a007c005003d0026000800d0016000c0028009001a002c01b802b01ea00cc007813300262b7c0aa400f9332058c5114009806e003c2298011002d00060068003000a0034005800f000202145b44001801e00dc03880110002002200bc31b13f900560018064801b009c3138003801a) (ReplayFast.packedGroup 1 0x20034004805f00060014019800b000e005417482eb001e0274099801307960ba4175802b02aa279c03585990b26))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21212 : (runProg 6 (evenMask 217) (s21212,get4 s21212 0) p21212).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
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
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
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
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1495 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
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
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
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
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4489 := (m.poolC true [26, 41] [16] 0 0 (by decide))
  have Z4491 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6247 := (m.poolC false [15, 23] [46] 0 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 30, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  intro h16 h23 h24 h30 h56 h63 h64 h78 h80 h87 h88 h92 h124 h127 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u120 := (R u56 Z2840 56)
  have u60 := (R u124 Z3052 124)
  have u41 := (R (R (R (R Z6245 u16 16) u24 24) u80 80) u88 88)
  have u105 := (R (R (R (R Z6246 u16 16) u24 24) u80 80) u88 88)
  have u47 := (R (R (R (R Z6247 u16 16) u24 24) u80 80) u88 88)
  have u111 := (R (R (R (R Z6248 u16 16) u24 24) u80 80) u88 88)
  have u28 := (R (R (R (R (R Z7333 u16 16) u24 24) u80 80) u88 88) u92 92)
  have u94 := (R (R (R (R (R Z7334 u16 16) u24 24) u30 30) u80 80) u88 88)
  have good : Claims4 f s21212 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4924,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R Z988 u87 87),(R (R Z7349 u16 16) u80 80),(R Z988 u87 87),(R Z988 u87 87)⟩,(R Z2048 u111 111),(R u109 Z3141 109)⟩,⟨⟨Z184,(R (R Z5267 u63 63) u127 127),Z184,Z184⟩,(R u28 Z1309 28),(R u43 Z2251 43),Z3591⟩,⟨⟨(R Z352 u87 87),(R (R Z5686 u63 63) u127 127),(R Z352 u87 87),(R Z352 u87 87)⟩,(R u94 Z1554 94),(R u113 Z2521 113),Z3861⟩,⟨⟨Z593,(R (R Z6928 u16 16) u80 80),Z593,Z593⟩,Z1858,(R Z2783 u120 120),(R (R Z4549 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z5015,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z7432 u24 24) u88 88),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,(R u56 Z2065 56),(R u128 (R u124 Z3302 124) 128)⟩,⟨⟨(R u65 Z231 65),(R (R Z5389 u63 63) u127 127),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1353,(R u45 Z2311 45),Z3654⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z5737 u63 63) u127 127),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,(R u23 Z1580 23),(R u113 Z2556 113),(R (R Z4047 u63 63) u127 127)⟩,⟨⟨(R u109 Z663 109),(R (R Z7065 u16 16) u80 80),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1886,(R u56 Z2852 56),(R (R Z4670 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5087 u63 63) u78 78) u127 127),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u94 Z1126 94),(R (R Z7641 u24 24) u88 88),(R u94 Z1126 94),(R u94 Z1126 94)⟩,(R Z2098 u120 120),Z3375⟩,⟨⟨Z283,Z5486,Z283,Z283⟩,(R u28 Z1415 28),(R u45 Z2338 45),Z3712⟩,⟨⟨Z483,Z5796,Z483,Z483⟩,(R u49 (R u1 Z1688 1) 49),(R u124 Z2662 124),(R Z4166 u78 78)⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7200,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1964,(R Z2970 u60 60),Z4774⟩⟩,⟨⟨⟨Z141,(R Z5166 u78 78),Z141,Z141⟩,Z1255,(R u43 Z2212 43),Z3458⟩,⟨⟨(R u23 Z310 23),(R (R Z5631 u63 63) u127 127),(R u23 Z310 23),(R u23 Z310 23)⟩,(R u94 Z1496 94),(R u49 Z2496 49),Z3771⟩,⟨⟨(R u43 Z525 43),(R (R Z6732 u16 16) u80 80),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1780,Z2731,(R (R Z4366 u63 63) u127 127)⟩,⟨⟨Z921,(R (R (R (R Z7308 u16 16) u24 24) u80 80) u88 88),Z921,Z921⟩,Z1993,(R (R Z3021 u60 60) u63 63),Z4871⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4951 u63 63) u127 127),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u28 Z997 28),(R (R Z7378 u16 16) u80 80),(R u28 Z997 28),(R u28 Z997 28)⟩,(R u56 Z2052 56),Z3158⟩,⟨⟨Z188,(R (R Z5284 u63 63) u127 127),Z188,Z188⟩,(R u28 Z1321 28),(R u107 Z2272 107),Z3614⟩,⟨⟨Z360,Z5696,Z360,Z360⟩,(R u94 Z1563 94),(R u49 Z2527 49),Z3874⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z6975 u24 24) u88 88),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,Z1863,Z2787,Z4556⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5034,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1089 u87 87),(R (R Z7507 u24 24) u88 88),(R Z1089 u87 87),(R Z1089 u87 87)⟩,(R u56 Z2069 56),Z3317⟩,⟨⟨(R u65 Z239 65),(R (R Z5411 u63 63) u127 127),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u28 Z1362 28),(R u109 Z2317 109),Z3675⟩,⟨⟨(R u65 Z440 65),Z5755,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u23 Z1589 23),(R u49 Z2579 49),(R (R Z4117 u63 63) u127 127)⟩,⟨⟨(R Z693 u16 16),Z7146,(R Z693 u16 16),(R Z693 u16 16)⟩,Z1890,(R (R u56 (R Z2866 u24 24) 56) u64 64),(R (R Z4692 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5101 u63 63) u78 78) u127 127),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u94 Z1139 94),(R (R Z7665 u24 24) u88 88),(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z2155,Z3395⟩,⟨⟨Z292,Z5497,Z292,Z292⟩,(R u28 Z1421 28),(R u109 Z2358 109),Z3718⟩,⟨⟨Z499,Z5818,Z499,Z499⟩,Z1731,(R u124 Z2674 124),(R (R (R Z4186 u63 63) u78 78) u127 127)⟩,⟨⟨(R Z776 u111 111),(R (R Z7233 u24 24) u88 88),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1970,(R u124 Z2975 124),Z4811⟩⟩,⟨⟨⟨Z165,(R Z5185 u78 78),Z165,Z165⟩,Z1284,(R u107 Z2228 107),Z3464⟩,⟨⟨Z328,(R (R Z5642 u63 63) u127 127),Z328,Z328⟩,(R u94 Z1500 94),(R u113 Z2508 113),Z3799⟩,⟨⟨(R u107 Z545 107),Z6758,(R u107 Z545 107),(R u107 Z545 107)⟩,(R u43 Z1789 43),(R u56 Z2748 56),(R (R Z4468 u63 63) u127 127)⟩,⟨⟨Z932,(R (R Z7317 u16 16) u80 80),Z932,Z932⟩,(R Z2018 u47 47),(R u107 Z3041 107),(R (R Z4882 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4986,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u28 Z1009 28),(R (R Z7385 u16 16) u80 80),(R u28 Z1009 28),(R u28 Z1009 28)⟩,Z2056,(R (R Z3182 u30 30) u64 64)⟩,⟨⟨Z192,(R (R Z5306 u63 63) u127 127),Z192,Z192⟩,(R u94 Z1338 94),(R u124 (R u107 Z2276 107) 124),Z3618⟩,⟨⟨(R (R Z379 u16 16) u24 24),Z5711,(R (R Z379 u16 16) u24 24),(R (R Z379 u16 16) u24 24)⟩,(R u94 (R Z1570 u78 78) 94),(R u49 Z2532 49),Z3878⟩,⟨⟨Z618,Z7018,Z618,Z618⟩,Z1875,(R (R (R Z2835 u87 87) u120 120) u127 127),Z4572⟩⟩,⟨⟨⟨(R u1 Z45 1),Z5042,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1094 u87 87),(R (R Z7571 u24 24) u88 88),(R Z1094 u87 87),(R Z1094 u87 87)⟩,Z2080,Z3325⟩,⟨⟨Z258,(R (R Z5442 u63 63) u127 127),Z258,Z258⟩,Z1403,(R u45 Z2330 45),Z3682⟩,⟨⟨Z459,(R (R Z5767 u63 63) u127 127),Z459,Z459⟩,Z1610,(R u113 Z2605 113),(R Z4124 u78 78)⟩,⟨⟨(R (R Z697 u16 16) u30 30),(R (R (R (R Z7176 u16 16) u24 24) u80 80) u88 88),(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,(R u109 Z1925 109),(R u113 Z2937 113),(R (R Z4730 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5126 u63 63) u78 78) u127 127),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u23 Z1161 23),(R (R Z7676 u24 24) u88 88),(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R Z2180 u41 41),Z3418⟩,⟨⟨(R Z298 u78 78),Z5592,(R Z298 u78 78),(R Z298 u78 78)⟩,(R (R u28 Z1437 28) u60 60),Z2435,Z3756⟩,⟨⟨(R Z506 u78 78),(R (R Z5837 u63 63) u127 127),(R Z506 u78 78),(R Z506 u78 78)⟩,Z1756,(R u113 Z2708 113),Z4232⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7246,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1982,(R u124 Z2984 124),Z4843⟩⟩,⟨⟨⟨Z173,Z5209,Z173,Z173⟩,Z1293,(R u107 Z2239 107),Z3496⟩,⟨⟨Z335,Z5657,Z335,Z335⟩,Z1506,(R u113 Z2512 113),Z3827⟩,⟨⟨(R u107 Z554 107),(R (R Z6823 u24 24) u88 88),(R u107 Z554 107),(R u107 Z554 107)⟩,(R u107 Z1827 107),Z2759,Z4491⟩,⟨⟨(R u23 Z941 23),(R (R (R (R Z7335 u16 16) u24 24) u80 80) u88 88),(R u23 Z941 23),(R u23 Z941 23)⟩,Z2025,(R u128 (R u124 Z3095 124) 128),(R (R Z4897 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4997,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1031,(R (R Z7423 u24 24) u88 88),Z1031,Z1031⟩,Z2060,(R u128 (R u94 Z3199 94) 128)⟩,⟨⟨(R u65 Z221 65),Z5357,(R u65 Z221 65),(R u65 Z221 65)⟩,Z1343,(R u45 Z2300 45),Z3635⟩,⟨⟨Z392,Z5720,Z392,Z392⟩,(R u23 Z1574 23),(R u113 Z2552 113),Z4004⟩,⟨⟨(R u45 Z634 45),(R (R Z7055 u16 16) u80 80),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1880,(R (R Z2839 u87 87) u127 127),Z4600⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5066 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1105,(R (R Z7637 u24 24) u88 88),Z1105,Z1105⟩,Z2088,Z3337⟩,⟨⟨Z267,(R (R Z5463 u63 63) u127 127),Z267,Z267⟩,(R Z1409 u92 92),(R u45 Z2334 45),Z3688⟩,⟨⟨Z475,(R (R Z5782 u63 63) u127 127),Z475,Z475⟩,(R (R Z1623 u87 87) u127 127),Z2628,(R Z4144 u78 78)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z7185 u16 16) u80 80),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,Z1939,Z2953,(R Z4757 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5150 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u23 Z1168 23),(R (R Z7682 u24 24) u88 88),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R Z2203 u105 105),Z3452⟩,⟨⟨Z305,Z5612,Z305,Z305⟩,(R Z1491 u30 30),(R (R (R Z2459 u16 16) u47 47) u64 64),Z3761⟩,⟨⟨(R Z511 u78 78),(R (R Z5856 u63 63) u127 127),(R Z511 u78 78),(R Z511 u78 78)⟩,Z1772,(R u113 Z2718 113),Z4270⟩,⟨⟨Z894,(R (R Z7299 u16 16) u80 80),Z894,Z894⟩,Z1989,Z2989,Z4859⟩⟩,⟨⟨⟨Z178,Z5248,Z178,Z178⟩,Z1304,(R u43 Z2244 43),Z3543⟩,⟨⟨Z348,Z5674,Z348,Z348⟩,(R u94 Z1547 94),(R u113 Z2516 113),Z3847⟩,⟨⟨Z565,(R (R Z6901 u16 16) u80 80),Z565,Z565⟩,Z1841,Z2779,(R (R Z4511 u63 63) u127 127)⟩,⟨⟨(R Z983 u87 87),(R (R (R (R Z7339 u16 16) u24 24) u80 80) u88 88),(R Z983 u87 87),(R Z983 u87 87)⟩,Z2035,(R u45 Z3113 45),(R Z4912 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4929,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z989,(R (R Z7371 u16 16) u80 80),Z989,Z989⟩,Z2049,(R u109 Z3150 109)⟩,⟨⟨Z185,Z5271,Z185,Z185⟩,(R u28 Z1310 28),(R u107 Z2269 107),Z3595⟩,⟨⟨Z353,Z5687,Z353,Z353⟩,(R u94 Z1556 94),(R u49 Z2524 49),Z3866⟩,⟨⟨Z606,Z6964,Z606,Z606⟩,Z1859,(R Z2784 u120 120),(R (R Z4550 u63 63) u127 127)⟩⟩,⟨⟨⟨Z35,(R (R Z5020 u63 63) u127 127),Z35,Z35⟩,⟨(R (R Z1041 u88 88) u92 92),Z7442,(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,(R u56 Z2066 56),(R u128 (R u124 Z3303 124) 128)⟩,⟨⟨(R u65 Z232 65),(R (R Z5396 u63 63) u127 127),(R u65 Z232 65),(R u65 Z232 65)⟩,(R Z1357 u92 92),(R (R u45 (R Z2312 u41 41) 45) u47 47),Z3656⟩,⟨⟨(R u1 Z414 1),(R (R Z5742 u63 63) u127 127),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u23 Z1583 23),(R u113 Z2557 113),(R (R Z4048 u63 63) u127 127)⟩,⟨⟨(R u109 Z664 109),Z7092,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1887,(R (R u56 (R Z2862 u24 24) 56) u64 64),(R (R Z4672 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5094 u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1128,(R (R Z7660 u24 24) u88 88),Z1128,Z1128⟩,(R Z2099 u120 120),Z3380⟩,⟨⟨Z285,(R (R Z5487 u63 63) u127 127),Z285,Z285⟩,(R u28 Z1416 28),(R u45 Z2339 45),Z3713⟩,⟨⟨Z488,(R (R Z5806 u63 63) u127 127),Z488,Z488⟩,(R u113 (R u65 Z1714 65) 113),(R u124 Z2663 124),(R Z4168 u78 78)⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R (R Z7215 u24 24) u88 88),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1965,Z2971,Z4775⟩⟩,⟨⟨⟨Z158,(R (R (R Z5171 u63 63) u78 78) u127 127),Z158,Z158⟩,Z1276,(R u43 Z2214 43),Z3460⟩,⟨⟨(R u23 Z314 23),Z5632,(R u23 Z314 23),(R u23 Z314 23)⟩,(R u94 Z1497 94),(R u49 Z2505 49),Z3773⟩,⟨⟨(R u43 Z530 43),(R (R Z6736 u24 24) u88 88),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1781,Z2734,(R (R Z4368 u63 63) u127 127)⟩,⟨⟨Z927,(R (R Z7312 u16 16) u80 80),Z927,Z927⟩,Z1994,(R u124 (R u107 Z3028 107) 124),(R (R Z4875 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z4965 u63 63) u127 127),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u28 Z998 28),(R (R Z7379 u16 16) u80 80),(R u28 Z998 28),(R u28 Z998 28)⟩,Z2053,(R Z3179 u64 64)⟩,⟨⟨Z189,(R (R Z5291 u63 63) u127 127),Z189,Z189⟩,(R u28 Z1322 28),(R u107 Z2273 107),Z3615⟩,⟨⟨Z366,(R (R Z5697 u63 63) u127 127),Z366,Z366⟩,(R u94 (R Z1566 u78 78) 94),(R u49 Z2528 49),Z3875⟩,⟨⟨(R Z615 u92 92),(R (R Z6976 u24 24) u88 88),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1866,(R u56 (R u23 Z2794 23) 56),Z4560⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5035 u63 63) u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1090 u87 87),(R (R Z7509 u24 24) u88 88),(R Z1090 u87 87),(R Z1090 u87 87)⟩,Z2076,Z3321⟩,⟨⟨Z244,(R (R Z5417 u63 63) u127 127),Z244,Z244⟩,(R u28 Z1367 28),(R u109 Z2325 109),Z3677⟩,⟨⟨(R u65 Z446 65),Z5756,(R u65 Z446 65),(R u65 Z446 65)⟩,Z1599,(R u49 Z2586 49),(R (R Z4118 u63 63) u127 127)⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z7149,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u45 Z1892 45),(R u49 Z2902 49),Z4704⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5115 u78 78),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1140,(R (R Z7669 u24 24) u88 88),Z1140,Z1140⟩,Z2175,Z3399⟩,⟨⟨(R Z294 u78 78),(R (R Z5498 u63 63) u127 127),(R Z294 u78 78),(R Z294 u78 78)⟩,(R u28 Z1424 28),(R u109 Z2360 109),Z3733⟩,⟨⟨Z500,(R (R Z5827 u63 63) u127 127),Z500,Z500⟩,Z1742,(R Z2677 u120 120),(R (R (R Z4188 u63 63) u78 78) u127 127)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7234 u24 24) u88 88),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1973,Z2978,(R (R Z4812 u63 63) u127 127)⟩⟩,⟨⟨⟨Z166,(R (R (R Z5186 u63 63) u78 78) u127 127),Z166,Z166⟩,Z1286,(R u107 Z2229 107),Z3465⟩,⟨⟨Z330,(R (R Z5646 u63 63) u127 127),Z330,Z330⟩,(R u94 Z1501 94),(R u113 Z2509 113),Z3817⟩,⟨⟨(R u107 Z547 107),(R (R (R (R Z6767 u16 16) u24 24) u80 80) u88 88),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u107 Z1815 107),(R u56 Z2749 56),Z4476⟩,⟨⟨Z933,(R (R (R (R Z7320 u16 16) u24 24) u80 80) u88 88),Z933,Z933⟩,(R Z2020 u47 47),(R u107 Z3045 107),Z4884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4989,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1018,(R (R Z7386 u16 16) u80 80),Z1018,Z1018⟩,(R u56 Z2057 56),(R (R Z3184 u30 30) u64 64)⟩,⟨⟨Z193,(R (R Z5312 u63 63) u127 127),Z193,Z193⟩,(R u94 Z1339 94),(R u107 Z2277 107),Z3619⟩,⟨⟨Z380,Z5712,Z380,Z380⟩,(R u94 (R Z1571 u78 78) 94),(R u113 Z2549 113),Z3879⟩,⟨⟨(R u45 Z622 45),Z7023,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1876,(R (R Z2836 u87 87) u120 120),Z4584⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5046 u63 63) u127 127),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1095,(R (R Z7575 u24 24) u88 88),Z1095,Z1095⟩,Z2082,Z3326⟩,⟨⟨Z261,Z5448,Z261,Z261⟩,Z1404,(R u45 Z2331 45),Z3683⟩,⟨⟨Z465,Z5772,Z465,Z465⟩,(R (R Z1620 u87 87) u127 127),(R u113 Z2613 113),(R Z4126 u78 78)⟩,⟨⟨Z724,(R (R Z7181 u16 16) u80 80),Z724,Z724⟩,(R u109 Z1930 109),(R Z2942 u105 105),(R (R Z4732 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R (R Z5137 u63 63) u78 78) u127 127),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u23 Z1162 23),(R (R Z7678 u24 24) u88 88),(R u23 Z1162 23),(R u23 Z1162 23)⟩,Z2195,Z3433⟩,⟨⟨(R Z299 u78 78),(R (R Z5597 u63 63) u127 127),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1466,(R (R Z2456 u47 47) u64 64),Z3758⟩,⟨⟨(R Z507 u78 78),(R (R Z5842 u63 63) u127 127),(R Z507 u78 78),(R Z507 u78 78)⟩,Z1768,(R u113 Z2712 113),Z4236⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7279,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1984,(R u124 Z2985 124),(R (R Z4848 u63 63) u127 127)⟩⟩,⟨⟨⟨Z174,Z5215,Z174,Z174⟩,Z1296,(R u107 Z2240 107),Z3498⟩,⟨⟨Z341,(R (R Z5662 u63 63) u127 127),Z341,Z341⟩,Z1507,(R u113 Z2513 113),Z3829⟩,⟨⟨(R u107 Z556 107),(R (R Z6824 u24 24) u88 88),(R u107 Z556 107),(R u107 Z556 107)⟩,(R u107 Z1828 107),Z2768,Z4492⟩,⟨⟨Z960,(R (R (R (R Z7336 u16 16) u24 24) u80 80) u88 88),Z960,Z960⟩,Z2026,(R u124 (R Z3102 u92 92) 124),(R (R Z4903 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5001 u63 63) u127 127),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1036 u88 88) u92 92),(R (R Z7426 u24 24) u88 88),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,(R u56 Z2061 56),(R u128 (R u94 Z3200 94) 128)⟩,⟨⟨(R u65 Z225 65),(R (R Z5362 u63 63) u127 127),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u94 Z1350 94),(R u45 Z2301 45),Z3637⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R (R Z5724 u63 63) u127 127),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,Z1575,(R u113 Z2553 113),Z4012⟩,⟨⟨(R u109 Z657 109),(R (R (R (R Z7056 u16 16) u24 24) u80 80) u88 88),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1882,(R u56 Z2841 56),(R (R Z4620 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5067 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1114,(R (R Z7638 u24 24) u88 88),Z1114,Z1114⟩,Z2090,Z3351⟩,⟨⟨Z270,(R (R Z5472 u63 63) u127 127),Z270,Z270⟩,(R Z1410 u92 92),(R u45 Z2335 45),Z3707⟩,⟨⟨Z476,(R (R Z5788 u63 63) u127 127),Z476,Z476⟩,Z1625,(R u56 Z2634 56),(R Z4152 u78 78)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z7186 u16 16) u80 80),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z1943,Z2963,(R Z4761 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5151 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R (R u23 Z1169 23) u24 24),(R (R Z7683 u24 24) u88 88),(R (R u23 Z1169 23) u24 24),(R (R u23 Z1169 23) u24 24)⟩,(R Z2204 u105 105),Z3454⟩,⟨⟨Z307,(R (R Z5616 u63 63) u127 127),Z307,Z307⟩,(R u94 Z1493 94),(R (R (R Z2460 u16 16) u47 47) u64 64),Z3762⟩,⟨⟨Z512,(R (R Z5862 u63 63) u127 127),Z512,Z512⟩,Z1774,(R u113 Z2719 113),Z4276⟩,⟨⟨Z905,(R (R Z7301 u16 16) u80 80),Z905,Z905⟩,Z1990,Z2991,Z4863⟩⟩,⟨⟨⟨Z179,Z5252,Z179,Z179⟩,Z1305,(R u43 Z2246 43),Z3553⟩,⟨⟨(R Z349 u87 87),(R (R Z5679 u63 63) u127 127),(R Z349 u87 87),(R Z349 u87 87)⟩,(R u94 Z1549 94),(R u113 Z2517 113),Z3848⟩,⟨⟨(R u28 Z573 28),(R (R Z6905 u24 24) u88 88),(R u28 Z573 28),(R u28 Z573 28)⟩,Z1849,Z2780,(R (R Z4512 u63 63) u127 127)⟩,⟨⟨(R Z984 u87 87),(R (R (R (R Z7340 u16 16) u24 24) u80 80) u88 88),(R Z984 u87 87),(R Z984 u87 87)⟩,(R Z2043 u111 111),(R u45 Z3115 45),(R Z4915 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4931,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u28 Z991 28),(R (R Z7373 u16 16) u80 80),(R u28 Z991 28),(R u28 Z991 28)⟩,Z2050,(R u109 Z3151 109)⟩,⟨⟨Z186,Z5272,Z186,Z186⟩,(R u28 Z1311 28),(R u107 Z2270 107),Z3596⟩,⟨⟨Z354,(R (R Z5692 u63 63) u127 127),Z354,Z354⟩,(R u94 Z1558 94),(R u49 Z2525 49),Z3868⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (R Z6971 u24 24) u88 88),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,Z1860,Z2785,(R (R Z4551 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5023,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1042,Z7475,Z1042,Z1042⟩,Z2067,(R u128 (R u124 Z3309 124) 128)⟩,⟨⟨(R u65 Z233 65),(R (R Z5402 u63 63) u127 127),(R u65 Z233 65),(R u65 Z233 65)⟩,Z1360,(R u109 Z2315 109),Z3660⟩,⟨⟨(R u65 Z434 65),(R (R Z5746 u63 63) u127 127),(R u65 Z434 65),(R u65 Z434 65)⟩,Z1584,(R u113 Z2558 113),(R Z4052 u78 78)⟩,⟨⟨(R Z665 u78 78),(R (R Z7112 u24 24) u88 88),(R Z665 u78 78),(R Z665 u78 78)⟩,Z1888,(R (R u56 (R Z2864 u24 24) 56) u64 64),Z4676⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5095 u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u94 Z1129 94),(R (R Z7661 u24 24) u88 88),(R u94 Z1129 94),(R u94 Z1129 94)⟩,(R Z2100 u120 120),Z3392⟩,⟨⟨Z286,Z5492,Z286,Z286⟩,(R u28 Z1418 28),(R u109 Z2356 109),Z3715⟩,⟨⟨Z489,(R (R Z5810 u63 63) u127 127),Z489,Z489⟩,(R u113 (R u65 Z1720 65) 113),(R u124 Z2668 124),(R Z4172 u78 78)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7223,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1967,(R Z2972 u60 60),(R (R Z4783 u63 63) u127 127)⟩⟩,⟨⟨⟨Z159,(R (R (R Z5177 u63 63) u78 78) u127 127),Z159,Z159⟩,Z1278,(R u43 Z2223 43),Z3462⟩,⟨⟨(R u23 Z317 23),(R (R Z5637 u63 63) u127 127),(R u23 Z317 23),(R u23 Z317 23)⟩,(R u94 Z1498 94),(R u113 Z2506 113),Z3774⟩,⟨⟨(R u43 Z531 43),(R (R Z6748 u16 16) u80 80),(R u43 Z531 43),(R u43 Z531 43)⟩,Z1782,(R u56 Z2736 56),Z4432⟩,⟨⟨Z930,(R (R Z7314 u16 16) u80 80),Z930,Z930⟩,Z1995,(R u124 (R u107 Z3033 107) 124),Z4876⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4982,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u28 Z1003 28),(R (R Z7383 u16 16) u80 80),(R u28 Z1003 28),(R u28 Z1003 28)⟩,Z2054,(R (R Z3180 u30 30) u64 64)⟩,⟨⟨Z190,(R (R Z5297 u63 63) u127 127),Z190,Z190⟩,(R u28 Z1323 28),(R u124 (R u107 Z2274 107) 124),Z3616⟩,⟨⟨(R (R Z377 u16 16) u24 24),(R (R Z5701 u63 63) u127 127),(R (R Z377 u16 16) u24 24),(R (R Z377 u16 16) u24 24)⟩,(R u94 (R Z1568 u78 78) 94),(R u49 Z2530 49),Z3876⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (R Z6978 u24 24) u88 88),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,Z1869,(R u56 (R u23 Z2797 23) 56),Z4566⟩⟩,⟨⟨⟨(R u1 Z42 1),Z5036,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1091 u87 87),(R (R Z7567 u24 24) u88 88),(R Z1091 u87 87),(R Z1091 u87 87)⟩,Z2077,Z3323⟩,⟨⟨Z247,Z5435,Z247,Z247⟩,Z1397,(R u109 Z2326 109),Z3679⟩,⟨⟨(R u65 Z449 65),(R (R Z5760 u63 63) u127 127),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1601,(R u113 Z2603 113),(R (R Z4119 u63 63) u127 127)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R Z7173 u16 16) u80 80),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u109 Z1918 109),(R u113 Z2924 113),(R (R Z4706 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5122 u78 78),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1144 u88 88),(R (R Z7673 u24 24) u88 88),(R Z1144 u88 88),(R Z1144 u88 88)⟩,(R Z2177 u41 41),Z3412⟩,⟨⟨(R Z295 u78 78),(R (R Z5502 u63 63) u127 127),(R Z295 u78 78),(R Z295 u78 78)⟩,(R u28 Z1425 28),(R u109 Z2361 109),Z3735⟩,⟨⟨Z501,Z5830,Z501,Z501⟩,Z1754,(R u49 Z2687 49),Z4216⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7235 u24 24) u88 88),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1976,Z2979,(R (R Z4837 u63 63) u127 127)⟩⟩,⟨⟨⟨Z167,(R (R (R Z5192 u63 63) u78 78) u127 127),Z167,Z167⟩,Z1287,(R u107 Z2230 107),Z3467⟩,⟨⟨Z331,(R (R Z5652 u63 63) u127 127),Z331,Z331⟩,Z1504,(R u113 Z2510 113),Z3823⟩,⟨⟨(R u107 Z548 107),(R (R Z6775 u16 16) u80 80),(R u107 Z548 107),(R u107 Z548 107)⟩,(R u107 Z1818 107),(R u56 Z2750 56),Z4480⟩,⟨⟨Z934,(R (R Z7328 u16 16) u80 80),Z934,Z934⟩,(R Z2021 u47 47),(R u128 (R u124 Z3083 124) 128),(R (R Z4888 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R Z4990 u63 63) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1019,(R (R Z7392 u16 16) u80 80),Z1019,Z1019⟩,Z2058,(R u128 (R u94 Z3188 94) 128)⟩,⟨⟨(R u1 Z195 1),(R (R Z5326 u63 63) u127 127),(R u1 Z195 1),(R u1 Z195 1)⟩,(R u94 Z1340 94),(R u124 (R u107 Z2278 107) 124),Z3620⟩,⟨⟨Z383,(R (R Z5716 u63 63) u127 127),Z383,Z383⟩,Z1572,(R u113 Z2550 113),Z3881⟩,⟨⟨(R u45 Z625 45),Z7024,(R u45 Z625 45),(R u45 Z625 45)⟩,Z1877,(R (R (R Z2837 u87 87) u120 120) u127 127),(R (R Z4586 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5050 u63 63) u127 127),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1101,(R (R Z7576 u24 24) u88 88),Z1101,Z1101⟩,Z2084,Z3327⟩,⟨⟨Z262,Z5452,Z262,Z262⟩,(R Z1407 u92 92),(R u45 Z2332 45),Z3684⟩,⟨⟨Z471,(R (R Z5773 u63 63) u127 127),Z471,Z471⟩,(R Z1621 u127 127),(R u113 Z2614 113),(R Z4128 u78 78)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z7182 u16 16) u80 80),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R u109 Z1931 109),Z2946,(R (R Z4750 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5143 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u23 Z1163 23),(R (R Z7679 u24 24) u88 88),(R u23 Z1163 23),(R u23 Z1163 23)⟩,Z2196,Z3434⟩,⟨⟨Z300,(R (R Z5607 u63 63) u127 127),Z300,Z300⟩,(R Z1489 u30 30),(R (R Z2457 u16 16) u47 47),Z3759⟩,⟨⟨(R Z508 u78 78),(R (R Z5846 u63 63) u127 127),(R Z508 u78 78),(R Z508 u78 78)⟩,Z1770,(R u113 Z2713 113),(R (R Z4250 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7293 u16 16) u80 80),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1985,(R u124 Z2986 124),Z4849⟩⟩,⟨⟨⟨Z175,(R (R Z5221 u63 63) u127 127),Z175,Z175⟩,Z1301,(R (R u107 (R Z2241 u105 105) 107) u111 111),Z3531⟩,⟨⟨Z344,Z5666,Z344,Z344⟩,Z1518,(R u113 Z2514 113),Z3830⟩,⟨⟨(R u107 Z557 107),(R (R Z6885 u16 16) u80 80),(R u107 Z557 107),(R u107 Z557 107)⟩,Z1833,Z2770,(R (R Z4509 u63 63) u127 127)⟩,⟨⟨Z970,(R (R (R (R Z7337 u16 16) u24 24) u80 80) u88 88),Z970,Z970⟩,Z2028,Z3105,(R Z4908 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z5002,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1037 u88 88) u92 92),(R (R Z7429 u24 24) u88 88),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,(R u56 Z2063 56),(R u94 Z3202 94)⟩,⟨⟨(R u65 Z226 65),(R (R Z5372 u63 63) u127 127),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u94 Z1351 94),(R u45 Z2309 45),Z3641⟩,⟨⟨(R Z402 u88 88),(R (R Z5731 u63 63) u127 127),(R Z402 u88 88),(R Z402 u88 88)⟩,(R u23 Z1577 23),(R u113 Z2554 113),(R (R Z4045 u63 63) u127 127)⟩,⟨⟨(R u109 Z659 109),(R (R Z7062 u16 16) u80 80),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1884,(R u56 Z2843 56),(R (R Z4646 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5068 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R (R Z1119 u24 24) u30 30),(R (R Z7639 u24 24) u88 88),(R (R Z1119 u24 24) u30 30),(R (R Z1119 u24 24) u30 30)⟩,Z2093,Z3357⟩,⟨⟨Z276,(R (R Z5480 u63 63) u127 127),Z276,Z276⟩,(R Z1411 u92 92),(R u45 Z2336 45),Z3708⟩,⟨⟨Z477,Z5791,Z477,Z477⟩,(R (R (R (R Z1649 u16 16) u24 24) u30 30) u64 64),(R u56 Z2647 56),(R Z4156 u78 78)⟩,⟨⟨Z761,(R (R Z7190 u24 24) u88 88),Z761,Z761⟩,Z1959,Z2965,(R (R (R Z4767 u63 63) u78 78) u127 127)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R (R Z5156 u63 63) u78 78) u127 127),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u23 Z1173 23) u24 24),(R (R Z7685 u24 24) u88 88),(R (R u23 Z1173 23) u24 24),(R (R u23 Z1173 23) u24 24)⟩,(R Z2205 u105 105),Z3455⟩,⟨⟨(R u23 Z308 23),(R (R Z5624 u63 63) u127 127),(R u23 Z308 23),(R u23 Z308 23)⟩,(R u94 Z1494 94),(R u128 Z2475 128),Z3763⟩,⟨⟨(R u43 Z519 43),(R (R Z5868 u63 63) u127 127),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1775,(R u113 Z2720 113),(R (R Z4310 u63 63) u127 127)⟩,⟨⟨Z907,(R (R Z7303 u16 16) u80 80),Z907,Z907⟩,Z1991,Z2992,(R (R Z4867 u63 63) u127 127)⟩⟩,⟨⟨⟨Z180,(R (R Z5257 u63 63) u127 127),Z180,Z180⟩,Z1306,(R u43 Z2247 43),Z3585⟩,⟨⟨(R Z350 u87 87),Z5681,(R Z350 u87 87),(R Z350 u87 87)⟩,(R u94 Z1550 94),(R u113 Z2518 113),Z3854⟩,⟨⟨(R u28 Z579 28),(R (R (R (R Z6920 u16 16) u24 24) u80 80) u88 88),(R u28 Z579 28),(R u28 Z579 28)⟩,Z1850,(R Z2781 u120 120),Z4514⟩,⟨⟨(R Z985 u87 87),(R (R (R (R Z7341 u16 16) u24 24) u80 80) u88 88),(R Z985 u87 87),(R Z985 u87 87)⟩,(R Z2044 u111 111),(R u109 Z3137 109),(R Z4916 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4936 u63 63) u127 127),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z993,(R (R Z7377 u16 16) u80 80),Z993,Z993⟩,Z2051,(R Z3153 u127 127)⟩,⟨⟨Z187,(R (R Z5276 u63 63) u127 127),Z187,Z187⟩,Z1316,(R u124 (R u107 Z2271 107) 124),Z3613⟩,⟨⟨Z357,Z5693,Z357,Z357⟩,(R u94 Z1560 94),(R u49 Z2526 49),Z3873⟩,⟨⟨(R Z613 u80 80),(R (R Z6974 u24 24) u88 88),(R Z613 u80 80),(R Z613 u80 80)⟩,Z1862,(R Z2786 u120 120),(R (R Z4552 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R Z5028 u63 63) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u23 Z1044 23),(R (R Z7504 u24 24) u88 88),(R u23 Z1044 23),(R u23 Z1044 23)⟩,(R u56 Z2068 56),(R u128 (R (R Z3314 u120 120) u127 127) 128)⟩,⟨⟨(R u65 Z237 65),(R (R Z5407 u63 63) u127 127),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u28 Z1361 28),(R u109 Z2316 109),Z3672⟩,⟨⟨(R u65 Z437 65),(R (R Z5752 u63 63) u127 127),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u23 Z1586 23),Z2575,Z4084⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z7125,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,Z1889,(R (R u56 (R Z2865 u24 24) 56) u64 64),(R (R Z4690 u63 63) u127 127)⟩⟩,⟨⟨⟨Z87,(R Z5100 u78 78),Z87,Z87⟩,⟨(R u94 Z1138 94),(R (R Z7662 u24 24) u88 88),(R u94 Z1138 94),(R u94 Z1138 94)⟩,(R Z2101 u120 120),Z3393⟩,⟨⟨Z289,(R (R Z5493 u63 63) u127 127),Z289,Z289⟩,(R u28 Z1419 28),(R u109 Z2357 109),Z3716⟩,⟨⟨Z495,(R (R Z5816 u63 63) u127 127),Z495,Z495⟩,(R u113 (R u65 Z1723 65) 113),(R u124 Z2669 124),(R Z4184 u78 78)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R Z7227 u24 24) u88 88),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1968,(R u124 Z2973 124),(R (R Z4798 u63 63) u127 127)⟩⟩,⟨⟨⟨Z164,(R (R (R Z5182 u63 63) u78 78) u127 127),Z164,Z164⟩,Z1281,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3463⟩,⟨⟨(R u23 Z320 23),Z5638,(R u23 Z320 23),(R u23 Z320 23)⟩,(R u94 Z1499 94),(R u113 Z2507 113),Z3794⟩,⟨⟨(R u107 Z542 107),Z6757,(R u107 Z542 107),(R u107 Z542 107)⟩,Z1784,(R u56 Z2745 56),(R (R Z4466 u63 63) u127 127)⟩,⟨⟨Z931,(R (R Z7315 u16 16) u80 80),Z931,Z931⟩,(R Z2017 u47 47),(R u124 (R u107 Z3035 107) 124),Z4878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4983,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u28 Z1004 28),(R (R Z7384 u16 16) u80 80),(R u28 Z1004 28),(R u28 Z1004 28)⟩,(R u56 Z2055 56),(R (R Z3181 u30 30) u64 64)⟩,⟨⟨Z191,(R (R Z5302 u63 63) u127 127),Z191,Z191⟩,Z1327,(R u107 Z2275 107),Z3617⟩,⟨⟨(R (R Z378 u16 16) u24 24),(R (R Z5707 u63 63) u127 127),(R (R Z378 u16 16) u24 24),(R (R Z378 u16 16) u24 24)⟩,(R u94 (R Z1569 u78 78) 94),(R u49 Z2531 49),Z3877⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R Z6980 u24 24) u88 88),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,Z1873,(R (R Z2834 u120 120) u127 127),Z4568⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5041 u63 63) u127 127),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1093,(R (R Z7570 u24 24) u88 88),Z1093,Z1093⟩,Z2079,Z3324⟩,⟨⟨Z249,Z5441,Z249,Z249⟩,Z1400,(R (R u109 (R Z2328 u105 105) 109) u111 111),Z3680⟩,⟨⟨(R Z455 u105 105),Z5766,(R Z455 u105 105),(R Z455 u105 105)⟩,Z1604,(R u113 Z2604 113),(R (R Z4120 u63 63) u127 127)⟩,⟨⟨(R Z696 u30 30),(R (R Z7175 u16 16) u80 80),(R Z696 u30 30),(R Z696 u30 30)⟩,(R u109 Z1924 109),(R u113 Z2928 113),(R (R Z4708 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z5125 u78 78),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u23 Z1160 23),(R (R Z7674 u24 24) u88 88),(R u23 Z1160 23),(R u23 Z1160 23)⟩,(R Z2178 u41 41),Z3417⟩,⟨⟨(R Z297 u78 78),(R (R Z5508 u63 63) u127 127),(R Z297 u78 78),(R Z297 u78 78)⟩,(R u28 Z1430 28),(R u109 Z2363 109),Z3739⟩,⟨⟨Z505,(R (R Z5831 u63 63) u127 127),Z505,Z505⟩,Z1755,(R u49 Z2688 49),Z4224⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7236 u24 24) u88 88),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1979,(R u124 Z2983 124),Z4839⟩⟩,⟨⟨⟨Z172,(R (R Z5207 u63 63) u127 127),Z172,Z172⟩,Z1292,(R u107 Z2238 107),Z3488⟩,⟨⟨Z333,Z5653,Z333,Z333⟩,Z1505,(R u113 Z2511 113),Z3826⟩,⟨⟨(R u107 Z551 107),(R (R Z6794 u24 24) u88 88),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u107 Z1819 107),Z2754,Z4489⟩,⟨⟨Z936,(R (R (R (R Z7332 u16 16) u24 24) u80 80) u88 88),Z936,Z936⟩,Z2023,(R u128 (R u124 Z3089 124) 128),(R (R Z4893 u63 63) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4996,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1025,(R (R Z7393 u16 16) u80 80),Z1025,Z1025⟩,(R u56 Z2059 56),(R u128 (R u94 Z3197 94) 128)⟩,⟨⟨(R u1 Z200 1),(R (R Z5351 u63 63) u127 127),(R u1 Z200 1),(R u1 Z200 1)⟩,Z1342,(R u45 Z2299 45),Z3633⟩,⟨⟨Z386,Z5718,Z386,Z386⟩,Z1573,(R u113 Z2551 113),(R Z3980 u78 78)⟩,⟨⟨(R u45 Z628 45),(R (R Z7054 u16 16) u80 80),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1879,(R (R (R Z2838 u87 87) u120 120) u127 127),(R (R Z4588 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5056 u63 63) u127 127),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1102,(R (R Z7635 u24 24) u88 88),Z1102,Z1102⟩,Z2086,Z3328⟩,⟨⟨Z263,(R (R Z5453 u63 63) u127 127),Z263,Z263⟩,(R Z1408 u92 92),(R u45 Z2333 45),Z3686⟩,⟨⟨Z472,(R (R Z5778 u63 63) u127 127),Z472,Z472⟩,(R (R Z1622 u87 87) u127 127),(R u113 Z2617 113),(R Z4142 u78 78)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z7184 u16 16) u80 80),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R u109 Z1936 109),Z2952,(R Z4751 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R (R Z5147 u63 63) u78 78) u127 127),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u23 Z1167 23),(R (R Z7680 u24 24) u88 88),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R Z2202 u105 105),Z3451⟩,⟨⟨Z302,Z5611,Z302,Z302⟩,(R Z1490 u30 30),(R (R (R Z2458 u16 16) u47 47) u64 64),Z3760⟩,⟨⟨(R Z510 u78 78),(R (R Z5852 u63 63) u127 127),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1771,(R u113 Z2714 113),(R (R Z4252 u63 63) u127 127)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R (R (R Z7295 u16 16) u24 24) u80 80) u88 88),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1988,(R u124 Z2988 124),(R (R Z4858 u63 63) u127 127)⟩⟩,⟨⟨⟨Z176,(R (R Z5246 u63 63) u127 127),Z176,Z176⟩,Z1302,(R u43 Z2243 43),Z3540⟩,⟨⟨(R Z347 u87 87),(R (R Z5671 u63 63) u127 127),(R Z347 u87 87),(R Z347 u87 87)⟩,(R u94 Z1546 94),(R u113 Z2515 113),Z3831⟩,⟨⟨(R u107 Z558 107),(R (R Z6889 u24 24) u88 88),(R u107 Z558 107),(R u107 Z558 107)⟩,Z1837,Z2777,(R (R Z4510 u63 63) u127 127)⟩,⟨⟨Z971,(R (R (R (R Z7338 u16 16) u24 24) u80 80) u88 88),Z971,Z971⟩,Z2032,(R u45 Z3111 45),(R Z4911 u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5011 u63 63) u127 127),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z1039 u92 92),(R (R Z7430 u24 24) u88 88),(R Z1039 u92 92),(R Z1039 u92 92)⟩,Z2064,(R u94 Z3204 94)⟩,⟨⟨(R u65 Z227 65),(R (R Z5381 u63 63) u127 127),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u94 Z1352 94),(R u45 Z2310 45),Z3653⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z5733,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,Z1578,(R u113 Z2555 113),(R (R Z4046 u63 63) u127 127)⟩,⟨⟨(R u109 Z660 109),(R (R Z7064 u16 16) u80 80),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1885,(R u56 Z2846 56),(R (R Z4648 u63 63) u127 127)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R Z5072 u63 63) u78 78) u127 127),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1121 u24 24) u30 30),(R (R Z7640 u24 24) u88 88),(R (R Z1121 u24 24) u30 30),(R (R Z1121 u24 24) u30 30)⟩,(R Z2096 u120 120),Z3372⟩,⟨⟨Z277,Z5483,Z277,Z277⟩,(R u28 Z1414 28),(R u45 Z2337 45),Z3710⟩,⟨⟨Z478,(R (R Z5795 u63 63) u127 127),Z478,Z478⟩,(R u128 (R u94 Z1655 94) 128),(R Z2652 u60 60),(R Z4160 u78 78)⟩,⟨⟨Z764,Z7191,Z764,Z764⟩,Z1962,(R Z2968 u60 60),Z4769⟩⟩,⟨⟨⟨Z139,(R (R (R Z5164 u63 63) u78 78) u127 127),Z139,Z139⟩,⟨Z1254,Z7709,Z1254,Z1254⟩,(R Z2206 u105 105),Z3456⟩,⟨⟨Z309,Z5630,Z309,Z309⟩,(R u94 Z1495 94),(R (R Z2483 u80 80) u111 111),Z3764⟩,⟨⟨(R u43 Z522 43),(R (R Z6719 u24 24) u88 88),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1779,(R u113 Z2726 113),(R (R Z4312 u63 63) u127 127)⟩,⟨⟨Z920,(R (R Z7305 u16 16) u80 80),Z920,Z920⟩,Z1992,Z2997,Z4868⟩⟩,⟨⟨⟨Z181,Z5258,Z181,Z181⟩,Z1307,(R u43 Z2249 43),Z3589⟩,⟨⟨(R Z351 u87 87),Z5685,(R Z351 u87 87),(R Z351 u87 87)⟩,(R u94 Z1552 94),(R u113 Z2519 113),Z3855⟩,⟨⟨(R Z587 u16 16),(R (R Z6926 u16 16) u80 80),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1853,(R Z2782 u120 120),Z4516⟩,⟨⟨Z986,(R (R Z7347 u16 16) u80 80),Z986,Z986⟩,(R Z2046 u111 111),(R u109 Z3139 109),(R (R (R Z4920 u63 63) u78 78) u127 127)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21212 ok21212)
