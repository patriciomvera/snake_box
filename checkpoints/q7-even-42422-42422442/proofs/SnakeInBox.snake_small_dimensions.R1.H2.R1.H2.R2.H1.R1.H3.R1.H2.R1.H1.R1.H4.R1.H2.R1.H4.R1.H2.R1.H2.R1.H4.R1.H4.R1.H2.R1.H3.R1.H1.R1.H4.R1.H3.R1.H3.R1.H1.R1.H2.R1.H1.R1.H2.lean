import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s26801 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 131954482479139) (lf 90117) (lf 90117)) (node (lf 16174686381) (lf 136352864600136) (lf 16174686381) (lf 16174686381)) (node (lf 1745107) (lf 747687707224096804) (lf 1745107) (lf 1745107)) (lf 16846332147)) (node (node (lf 11610988683) (lf 15033983072) (lf 11610988683) (lf 11610988683)) (node (lf 136902151184567) (lf 9150666041026793046100) (lf 136902151184567) (lf 136902151184567)) (node (lf 8389369933) (lf 12617777212) (lf 8389369933) (lf 8389369933)) (lf 1121530463204868280)) (node (node (lf 1269787) (lf 1135001674701570078) (lf 1269787) (lf 1269787)) (node (lf 97926681115943859833552900) (lf 122607358967856) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7449927719) (lf 104466221613116) (lf 7449927719) (lf 7449927719)) (lf 3473689)) (node (node (lf 7046897701) (lf 1144024268058640456) (lf 7046897701) (lf 7046897701)) (node (lf 100344827939109294114947084) (lf 950367285863284792) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 130307497500845) (lf 3490133))) (node (node (node (lf 1335443) (lf 1116982328389730334) (lf 1335443) (lf 1335443)) (node (lf 12685041829) (lf 123159530176596) (lf 12685041829) (lf 12685041829)) (node (lf 581655) (lf 828759097586679856) (lf 581655) (lf 581655)) (lf 139104664576213)) (node (node (lf 13892706443) (lf 17047249022) (lf 13892706443) (lf 13892706443)) (node (lf 16980091053) (lf 116011228528702) (lf 16980091053) (lf 16980091053)) (node (lf 1013431976446263456) (lf 6789167521225479897124) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 14020088509751603462204)) (node (node (lf 103364831690892) (lf 131951999451166) (lf 103364831690892) (lf 103364831690892)) (node (lf 98531217785703672605851654) (lf 1044957720103157796) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 108807751488355205487820872) (lf 129757942218856) (lf 108807751488355205487820872) (lf 108807751488355205487820872)) (lf 3522857)) (node (node (lf 103915460059301) (lf 1117015864433901664) (lf 103915460059301) (lf 103915460059301)) (node (lf 100949364644900102929465358) (lf 14966816828) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 13503584176538450182222) (lf 3539297))) (node (node (node (lf 13221601413) (lf 131952939393136) (lf 13221601413) (lf 13221601413)) (node (lf 1098981675118133396) (lf 7600959383852160712768) (lf 1098981675118133396) (lf 1098981675118133396)) (node (lf 9076798002143725928598) (lf 15838806124) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 8523817079)) (node (node (lf 3422724115) (lf 1080976071694614604) (lf 3422724115) (lf 3422724115)) (node (lf 140200551833759) (lf 950367282910494732) (lf 140200551833759) (lf 140200551833759)) (node (lf 1892547) (lf 8560081975002093977638) (lf 1892547) (lf 1892547)) (lf 1148555360443678942)) (node (node (lf 12953329823) (lf 9298167906335885885470) (lf 12953329823) (lf 12953329823)) (node (lf 128106595147913) (lf 950367284655325222) (lf 128106595147913) (lf 128106595147913)) (lf 7315742763) (lf 3350935)) (node (node (lf 8707709974640019669132) (lf 8265006136212335362102) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 62127843434569) (lf 15571083368) (lf 62127843434569) (lf 62127843434569)) (lf 9372026984762366017742) (lf 3375473))) (node (node (node (lf 109960357789828) (lf 1116999922186387510) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076626847213796245654) (lf 9371900862525073948744) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 104576584825608356753915930) (lf 103364025614356) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 66528440295481)) (node (node (lf 253975) (lf 1117024659922944112) (lf 253975) (lf 253975)) (node (lf 7121298999747529801888) (lf 1071972719321268238) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 7852564517) (lf 107763951239216) (lf 7852564517) (lf 7852564517)) (lf 3514795)) (node (node (lf 15369347237) (lf 1144014372453990454) (lf 15369347237) (lf 15369347237)) (node (lf 5302231115) (lf 1004407182319927344) (lf 5302231115) (lf 5302231115)) (lf 13429788193594314408036) (lf 3457353)) (node (node (lf 16040583339) (lf 9372062982216054931510) (lf 16040583339) (lf 16040583339)) (node (lf 123709085573325) (lf 846754804398522382) (lf 123709085573325) (lf 123709085573325)) (lf 132507192107185) (lf 3506553)))) (node (node (node (node (lf 1106053) (lf 878301993499017246) (lf 1106053) (lf 1106053)) (node (lf 1466419) (lf 116561923440716) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 1044925282631090212) (lf 1744981) (lf 1744981)) (lf 2007157)) (node (node (lf 13758472325) (lf 16107724912) (lf 13758472325) (lf 13758472325)) (node (lf 21206925373) (lf 9298240000213807661152) (lf 21206925373) (lf 21206925373)) (node (lf 778271) (lf 13959954512) (lf 778271) (lf 778271)) (lf 8523833451)) (node (node (lf 1302683) (lf 7379517371482252951582) (lf 1302683) (lf 1302683)) (node (lf 117111478853765) (lf 122609506451536) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638257831) (lf 129754989428796) (lf 15638257831) (lf 15638257831)) (lf 3359007)) (node (node (lf 1400875) (lf 1080976072298594380) (lf 1400875) (lf 1400875)) (node (lf 114912724033677) (lf 1071972722139840568) (lf 114912724033677) (lf 114912724033677)) (lf 8855504637150434525356) (lf 3424599))) (node (node (node (lf 1409392645) (lf 100067102187574) (lf 1409392645) (lf 1409392645)) (node (lf 12685090981) (lf 139652204838996) (lf 12685090981) (lf 12685090981)) (node (lf 1827033) (lf 11812274224) (lf 1827033) (lf 1827033)) (lf 139104933028053)) (node (node (lf 13892837519) (lf 1080971125838446656) (lf 13892837519) (lf 13892837519)) (node (lf 35738356211743) (lf 130856044789870) (lf 35738356211743) (lf 35738356211743)) (node (lf 876645) (lf 8560081973902582349860) (lf 876645) (lf 876645)) (lf 139105000128700)) (node (node (lf 34636696870927) (lf 9371810767442782191646) (lf 34636696870927) (lf 34636696870927)) (node (lf 15503843527) (lf 1098994318561935396) (lf 15503843527) (lf 15503843527)) (lf 136905372803301) (lf 3309867)) (node (node (lf 130303739125901) (lf 1135039059036438640) (lf 130303739125901) (lf 130303739125901)) (node (lf 131405666967695) (lf 950373883738456132) (lf 131405666967695) (lf 131405666967695)) (lf 140203907735783) (lf 3309923))) (node (node (node (lf 7231862348606289805445) (lf 139649520787582) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 31339772796967) (lf 8265060184905422045248) (lf 31339772796967) (lf 31339772796967)) (node (lf 15101272265) (lf 96766418878476) (lf 15101272265) (lf 15101272265)) (lf 8523800679)) (node (node (lf 7748434236364146507923) (lf 1080977171206242382) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35738356260921) (lf 1062965519932293132) (lf 35738356260921) (lf 35738356260921)) (node (lf 1925283) (lf 8560136018197622521894) (lf 1925283) (lf 1925283)) (lf 9408965512754617893054)) (node (node (lf 123158188531870) (lf 9372026940224896368670) (lf 123158188531870) (lf 123158188531870)) (node (lf 128106595131529) (lf 1062965521677123622) (lf 128106595131529) (lf 128106595131529)) (lf 15906726091) (lf 3473729)) (node (node (lf 11879669903) (lf 8855337975369133785142) (lf 11879669903) (lf 11879669903)) (node (lf 7583965263) (lf 1099009165123027054) (lf 7583965263) (lf 7583965263)) (lf 62129856946225) (lf 3506545))) (node (node (node (lf 1006739467) (lf 13422362659) (lf 1006739467) (lf 1006739467)) (node (lf 4362543159) (lf 8265069198701746569292) (lf 4362543159) (lf 4362543159)) (node (lf 1728715) (lf 11409817642) (lf 1728715) (lf 1728715)) (lf 13872496543863466164280)) (node (node (lf 10671546515) (lf 1144046257687216240) (lf 10671546515) (lf 10671546515)) (node (lf 869298094524989600) (lf 950350790772703252) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15638241477) (lf 134152230699056) (lf 15638241477) (lf 15638241477)) (lf 3293453)) (node (node (lf 12282290311) (lf 13825835086) (lf 12282290311) (lf 12282290311)) (node (lf 15772278987) (lf 1062965522348212272) (lf 15772278987) (lf 15772278987)) (lf 132507057873101) (lf 3391821)) (node (node (lf 16040386703) (lf 113262583201856) (lf 16040386703) (lf 16040386703)) (node (lf 132506252353743) (lf 1044916486538067988) (lf 132506252353743) (lf 132506252353743)) (lf 132507057856721) (lf 3375485)))) (node (node (node (node (lf 1597573) (lf 878307491057238046) (lf 1597573) (lf 1597573)) (node (lf 1378164161560985618) (lf 138552156323916) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 12544308438262509879316) (lf 801732002264268838) (lf 12544308438262509879316) (lf 12544308438262509879316)) (lf 66528306045013)) (node (node (lf 1171471) (lf 16644595832) (lf 1171471) (lf 1171471)) (node (lf 173731159212093) (lf 116008409956372) (lf 173731159212093) (lf 173731159212093)) (node (lf 1826975) (lf 15973220462) (lf 1826975) (lf 1826975)) (lf 17114816755)) (node (node (lf 10671579275) (lf 9297978755151535980574) (lf 10671579275) (lf 10671579275)) (node (lf 7822338331541218279556) (lf 1004399484933111844) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9076870068535266164902) (lf 127556100358206) (lf 9076870068535266164902) (lf 9076870068535266164902)) (lf 3522847)) (node (node (lf 1342130965958639626) (lf 1117005968829251662) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 936861435992506508) (lf 950367286131720252) (lf 936861435992506508) (lf 936861435992506508)) (lf 69826572574827) (lf 3391835))) (node (node (node (lf 4630683653) (lf 1409091) (lf 4630683653) (lf 4630683653)) (node (lf 16443187365) (lf 139653010145376) (lf 16443187365) (lf 16443187365)) (node (lf 1728711) (lf 855787292420718652) (lf 1728711) (lf 1728711)) (lf 16712114389)) (node (node (lf 5436219407) (lf 954873085252239432) (lf 5436219407) (lf 5436219407)) (node (lf 12953575607) (lf 1826952) (lf 12953575607) (lf 12953575607)) (node (lf 106994141370981130044981282) (lf 103365099356196) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 2089087)) (node (node (lf 10551960982613777367054) (lf 8855355976573503766558) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 12101532530700077023300) (lf 1004396186532397094) (lf 12101532530700077023300) (lf 12101532530700077023300)) (lf 9150666052579048063176) (lf 3277107)) (node (node (lf 130304812916909) (lf 112162400469046) (lf 130304812916909) (lf 130304812916909)) (node (lf 8781650092566125265038) (lf 1062965524495695952) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 17114734831) (lf 3244397))) (node (node (node (lf 10134560903) (lf 12214362166) (lf 10134560903) (lf 10134560903)) (node (lf 101717107957927) (lf 8855392024062220468288) (lf 101717107957927) (lf 101717107957927)) (node (lf 1007709) (lf 792721504877281294) (lf 1007709) (lf 1007709)) (lf 16712130791)) (node (node (lf 1243039678052057092) (lf 1008922877850550356) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 1441187619047702584) (lf 1004392886386851854) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 8929278100447367282850) (lf 104465013653546) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3252619)) (node (node (lf 417827) (lf 900819992575541302) (lf 417827) (lf 417827)) (node (lf 128107668906121) (lf 14966636582) (lf 128107668906121) (lf 128107668906121)) (lf 16040943787) (lf 3178821)) (node (node (lf 16040468647) (lf 9298077847537477845046) (lf 16040468647) (lf 16040468647)) (node (lf 62128917192781) (lf 87970326577164) (lf 62128917192781) (lf 62128917192781)) (lf 62129722499121) (lf 3277173))) (node (node (node (lf 9597722763) (lf 13691543628) (lf 9597722763) (lf 9597722763)) (node (lf 8120639543) (lf 9150666036628746534988) (lf 8120639543) (lf 8120639543)) (node (lf 1663131) (lf 936845490254381104) (lf 1663131) (lf 1663131)) (lf 136905775456441)) (node (node (lf 12282159239) (lf 11544018974) (lf 12282159239) (lf 12282159239)) (node (lf 1630403) (lf 950362885400789012) (lf 1630403) (lf 1630403)) (node (lf 15906676901) (lf 103366441533496) (lf 15906676901) (lf 15906676901)) (lf 3440913)) (node (node (lf 3288653861) (lf 16644407416) (lf 3288653861) (lf 3288653861)) (node (lf 59928551710789) (lf 14966718512) (lf 59928551710789) (lf 59928551710789)) (lf 139104396091621) (lf 3359055)) (node (node (lf 1071961176731369614) (lf 136352327729216) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 132506252353737) (lf 103364831543356) (lf 132506252353737) (lf 132506252353737)) (lf 1085498367919587536) (lf 3539325)))) (node (node (node (node (lf 1597575) (lf 1008895937332641822) (lf 1597575) (lf 1597575)) (node (lf 12685090995) (lf 131955220676686) (lf 12685090995) (lf 12685090995)) (node (lf 1098997070630109332) (lf 792727002032767018) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 13724936101522781798484)) (node (node (lf 43432789794827) (lf 16913031292) (lf 43432789794827) (lf 43432789794827)) (node (lf 12953559213) (lf 116010289004592) (lf 12953559213) (lf 12953559213)) (node (lf 193520556818524) (lf 6567788577942053109796) (lf 193520556818524) (lf 193520556818524)) (lf 68727329366077)) (node (node (lf 12684894357) (lf 112160789856286) (lf 12684894357) (lf 12684894357)) (node (lf 1630279) (lf 950363985986175012) (lf 1630279) (lf 1630279)) (node (lf 66528037642313) (lf 127556503011396) (lf 66528037642313) (lf 66528037642313)) (lf 3309861)) (node (node (lf 1053936882281627786) (lf 1117009267364134996) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 1695823) (lf 1062965523153518652) (lf 1695823) (lf 1695823)) (lf 69826438324303) (lf 3440993))) (node (node (node (lf 11074084997) (lf 116559776604244) (lf 11074084997) (lf 11074084997)) (node (lf 16443023509) (lf 138555109113976) (lf 16443023509) (lf 16443023509)) (node (lf 2023647) (lf 13154451524) (lf 2023647) (lf 2023647)) (lf 16443547861)) (node (node (lf 1225023082331226124) (lf 1117002671837872200) (lf 1225023082331226124) (lf 1225023082331226124)) (node (lf 17114341567) (lf 950356287794053132) (lf 17114341567) (lf 17114341567)) (node (lf 1876163) (lf 6936741474914936373286) (lf 1876163) (lf 1876163)) (lf 14093884496544365527102)) (node (node (lf 8191210140627843104918) (lf 8265096195010743402526) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1477237857751474244) (lf 950360687585460262) (lf 1477237857751474244) (lf 1477237857751474244)) (lf 1117024664621465800) (lf 3178813)) (node (node (lf 6936768500368374268044) (lf 131953610063926) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 53331750412365) (lf 1062977069569114216) (lf 53331750412365) (lf 53331750412365)) (lf 140203773452495) (lf 3211631))) (node (node (node (lf 11208351879) (lf 954870335600754742) (lf 11208351879) (lf 11208351879)) (node (lf 135802102669479) (lf 8265060189303468556360) (lf 135802102669479) (lf 135802102669479)) (node (lf 679963) (lf 7674728318260832927758) (lf 679963) (lf 679963)) (lf 17114783975)) (node (node (lf 14295408773) (lf 1080987068958376032) (lf 14295408773) (lf 14295408773)) (node (lf 106115691389105) (lf 1004403881503293454) (lf 106115691389105) (lf 106115691389105)) (node (lf 7852630117) (lf 8560118009296671146032) (lf 7852630117) (lf 7852630117)) (lf 3318163)) (node (node (lf 1466531) (lf 1008906383632629814) (lf 1466531) (lf 1466531)) (node (lf 8560262138234951729288) (lf 1004400585250062384) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 62129722712141) (lf 3342661)) (node (node (lf 12819194023) (lf 9298167919530025418806) (lf 12819194023) (lf 12819194023)) (node (lf 6510223433) (lf 87970460794894) (lf 6510223433) (lf 6510223433)) (lf 13577312605488242360368) (lf 3408249))) (node (node (node (lf 1155085) (lf 13825065027) (lf 1155085) (lf 1155085)) (node (lf 8120705081) (lf 8265096221399022469198) (lf 8120705081) (lf 8120705081)) (node (lf 6510321741) (lf 1098979474886524984) (lf 6510321741) (lf 6510321741)) (lf 1121531563521933496)) (node (node (lf 153935386165268) (lf 954857689606422558) (lf 153935386165268) (lf 153935386165268)) (node (lf 46734143692805) (lf 1044951121959649300) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892455) (lf 129754720993336) (lf 1892455) (lf 1892455)) (lf 3293461)) (node (node (lf 7046832167) (lf 927851485944463432) (lf 7046832167) (lf 7046832167)) (node (lf 59928551661581) (lf 1044951123972915250) (lf 59928551661581) (lf 59928551661581)) (lf 139104396091565) (lf 3539279)) (node (node (lf 7583834161) (lf 113263120072776) (lf 7583834161) (lf 7583834161)) (node (lf 1080987069898670280) (lf 127554087354472) (lf 1080987069898670280) (lf 1080987069898670280)) (lf 1085498367650955440) (lf 3441023))))) (node (node (node (node (node (lf 155653) (lf 819741997224189982) (lf 155653) (lf 155653)) (node (lf 16174817457) (lf 138551887888456) (lf 16174817457) (lf 16174817457)) (node (lf 1728707) (lf 765702105733611556) (lf 1728707) (lf 1728707)) (lf 16443662515)) (node (node (lf 13758472331) (lf 16107044899) (lf 13758472331) (lf 13758472331)) (node (lf 16711688377) (lf 9298239993616737894484) (lf 16711688377) (lf 16711688377)) (node (lf 794719) (lf 1044939577892864062) (lf 794719) (lf 794719)) (lf 2056315)) (node (node (lf 2080595987) (lf 1144008873956327454) (lf 2080595987) (lf 2080595987)) (node (lf 117111747322053) (lf 116010826072120) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040927463) (lf 107764756545596) (lf 16040927463) (lf 16040927463)) (lf 3490073)) (node (node (lf 7046897713) (lf 927853684967718988) (lf 7046897713) (lf 7046897713)) (node (lf 100344827939109294114897932) (lf 950373882933149752) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 139104127393965) (lf 3539285))) (node (node (node (lf 1597587) (lf 1116999920575774750) (lf 1597587) (lf 1597587)) (node (lf 16443220147) (lf 131955623329876) (lf 16443220147) (lf 16443220147)) (node (lf 974871) (lf 882802293115224112) (lf 974871) (lf 974871)) (lf 16980549875)) (node (node (lf 10671480967) (lf 900827140743299136) (lf 10671480967) (lf 10671480967)) (node (lf 2072765) (lf 116011631181892) (lf 2072765) (lf 2072765)) (node (lf 123709958062240) (lf 6567833613938326896676) (lf 123709958062240) (lf 123709958062240)) (lf 139105067245805)) (node (node (lf 103364428988556) (lf 136350046027806) (lf 103364428988556) (lf 103364428988556)) (node (lf 13893181639) (lf 1062965521542905892) (lf 13893181639) (lf 13893181639)) (node (lf 136905372803303) (lf 134155988795496) (lf 136905372803303) (lf 136905372803303)) (lf 3162411)) (node (node (lf 95119232770189) (lf 1135030262943416416) (lf 95119232770189) (lf 95119232770189)) (node (lf 100949364644900102929432590) (lf 1044957721847988286) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203907735787) (lf 3162467))) (node (node (node (lf 11074183301) (lf 131954482970736) (lf 11074183301) (lf 11074183301)) (node (lf 1098981675520786580) (lf 8265042170506912530496) (lf 1098981675520786580) (lf 1098981675520786580)) (node (lf 15101272277) (lf 16375677044) (lf 15101272277) (lf 15101272277)) (lf 8121147495)) (node (node (lf 10134659219) (lf 1080976073842098252) (lf 10134659219) (lf 10134659219)) (node (lf 17114325151) (lf 950373879980359692) (lf 17114325151) (lf 17114325151)) (node (lf 1892515) (lf 7674647266661679644710) (lf 1892515) (lf 1892515)) (lf 1148555360443547838)) (node (node (lf 15100813471) (lf 9371954882630858309662) (lf 15100813471) (lf 15100813471)) (node (lf 128107132035269) (lf 950373881725190182) (lf 128107132035269) (lf 128107132035269)) (lf 7449960491) (lf 3375425)) (node (node (lf 8707709976289488437388) (lf 9150449851752004452406) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 5436465225) (lf 1099008065611399276) (lf 5436465225) (lf 5436465225)) (lf 1974385) (lf 3441009))) (node (node (node (lf 109960357789828) (lf 12886237248) (lf 109960357789828) (lf 109960357789828)) (node (lf 9076653869361651826838) (lf 8855446071655795523656) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 1827019) (lf 747687708834709540) (lf 1827019) (lf 1827019)) (lf 66528306077753)) (node (node (lf 450583) (lf 1117024662070427760) (lf 450583) (lf 450583)) (node (lf 869299194305118384) (lf 1098994317085540366) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 6778560549) (lf 114361021104176) (lf 6778560549) (lf 6778560549)) (lf 3547567)) (node (node (lf 1026915284114751620) (lf 12886310976) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893214411) (lf 950367285326413872) (lf 13893214411) (lf 13893214411)) (lf 13429734148749317144652) (lf 3490121)) (node (node (lf 16040419471) (lf 9372080996614564446262) (lf 16040419471) (lf 16040419471)) (node (lf 132505178595533) (lf 1044913188003184654) (lf 132505178595533) (lf 132505178595533)) (lf 132507192074449) (lf 3539321)))) (node (node (node (node (lf 1138821) (lf 10940039198) (lf 1138821) (lf 1138821)) (node (lf 1378131176212152338) (lf 123158993305676) (lf 1378131176212152338) (lf 1378131176212152338)) (node (lf 64327135043605) (lf 1071946880395362340) (lf 64327135043605) (lf 64327135043605)) (lf 66528306159701)) (node (node (lf 112711552835717) (lf 16643981347) (lf 112711552835717) (lf 112711552835717)) (node (lf 173731159212093) (lf 9298276029010826690656) (lf 173731159212093) (lf 173731159212093)) (node (lf 1843423) (lf 1062977066146562152) (lf 1843423) (lf 1843423)) (lf 17114833147)) (node (node (lf 1269907) (lf 7527091324072197799966) (lf 1269907) (lf 1269907)) (node (lf 125908377247941) (lf 1826976) (lf 125908377247941) (lf 125908377247941)) (node (lf 16040911015) (lf 130854501072956) (lf 16040911015) (lf 16040911015)) (lf 3440927)) (node (node (lf 163830118498314) (lf 1117004869317623884) (lf 163830118498314) (lf 163830118498314)) (node (lf 130306155323533) (lf 1098994319904112696) (lf 130306155323533) (lf 130306155323533)) (lf 9298240007368015970476) (lf 3473751))) (node (node (node (lf 2483134469) (lf 107214598930486) (lf 2483134469) (lf 2483134469)) (node (lf 12685090965) (lf 131956428636256) (lf 12685090965) (lf 12685090965)) (node (lf 1777863) (lf 1044932979212484658) (lf 1777863) (lf 1777863)) (lf 16980582645)) (node (node (lf 927828394254614662) (lf 1116998271643877440) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 69823350956087) (lf 134154579673204) (lf 69823350956087) (lf 69823350956087)) (node (lf 942181) (lf 7674647265562168016932) (lf 942181) (lf 942181)) (lf 139105000063164)) (node (node (lf 10551960965571011592206) (lf 8855337962174994251806) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 13893165191) (lf 1099000915631702052) (lf 13893165191) (lf 13893165191)) (lf 132506789388489) (lf 3326251)) (node (node (lf 103915728511141) (lf 1144046258291196016) (lf 103915728511141) (lf 103915728511141)) (node (lf 8781650092566125297862) (lf 1044951125180874820) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 132507192058063) (lf 3342691))) (node (node (node (lf 1105927) (lf 139651064365182) (lf 1105927) (lf 1105927)) (node (lf 34638307680295) (lf 8855355995265201438784) (lf 34638307680295) (lf 34638307680295)) (node (lf 16711950553) (lf 103363488743436) (lf 16711950553) (lf 16711950553)) (lf 8523800631)) (node (node (lf 1220629) (lf 1080977173353726030) (lf 1220629) (lf 1220629)) (node (lf 35738356260913) (lf 1098994316951322636) (lf 35738356260913) (lf 35738356260913)) (node (lf 1990851) (lf 103365233573926) (lf 1990851) (lf 1990851)) (lf 3162371)) (node (node (lf 303139) (lf 9298275992726942973982) (lf 303139) (lf 303139)) (node (lf 128107668971721) (lf 1071972720931880998) (lf 128107668971721) (lf 128107668971721)) (lf 15906726059) (lf 3506497)) (node (node (lf 16040468651) (lf 8265060179407863906358) (lf 16040468651) (lf 16040468651)) (node (lf 53331750395977) (lf 16376291444) (lf 53331750395977) (lf 53331750395977)) (lf 62129856913457) (lf 3539313))) (node (node (node (lf 1812045835) (lf 13423108168) (lf 1812045835) (lf 1812045835)) (node (lf 4362543159) (lf 8855365009061525962828) (lf 4362543159) (lf 4362543159)) (node (lf 2056403) (lf 828759099197292592) (lf 2056403) (lf 2056403)) (lf 1693419988264484920)) (node (node (lf 12282159251) (lf 1144046259834699888) (lf 12282159251) (lf 12282159251)) (node (lf 1597507) (lf 950356288330924052) (lf 1597507) (lf 1597507)) (node (lf 15638241445) (lf 103366038880306) (lf 15638241445) (lf 15638241445)) (lf 3326221)) (node (node (lf 15503646887) (lf 14228488276) (lf 15503646887) (lf 15503646887)) (node (lf 13893197963) (lf 1071972721602969648) (lf 13893197963) (lf 13893197963)) (lf 132507057873069) (lf 3440973)) (node (node (lf 855780697633505422) (lf 116561118134336) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 123709085556937) (lf 90170692010020) (lf 123709085556937) (lf 123709085556937)) (lf 132507057856689) (lf 3391869)))) (node (node (node (node (lf 1138823) (lf 900827138461597726) (lf 1138823) (lf 1138823)) (node (lf 12282388627) (lf 139651667968076) (lf 12282388627) (lf 12282388627)) (node (lf 134704470204565) (lf 828753600028540966) (lf 134704470204565) (lf 134704470204565)) (lf 68727329300565)) (node (node (lf 2080497675) (lf 16912449571) (lf 2080497675) (lf 2080497675)) (node (lf 12953559213) (lf 14161281160) (lf 12953559213) (lf 12953559213)) (node (lf 1843297) (lf 16375873652) (lf 1843297) (lf 1843297)) (lf 17114816747)) (node (node (lf 10805797013) (lf 9371765731446508404766) (lf 10805797013) (lf 10805797013)) (node (lf 8412634141899923931268) (lf 950360687451242532) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1908841) (lf 129755123646526) (lf 1908841) (lf 1908841)) (lf 3178789)) (node (node (lf 1342130965958639626) (lf 1144027566593523790) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1062963875027697804) (lf 950373883201585212) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 69826572574823) (lf 3318163))) (node (node (node (lf 4630814725) (lf 1597612) (lf 4630814725) (lf 4630814725)) (node (lf 16443187349) (lf 136355548954736) (lf 16443187349) (lf 16443187349)) (node (lf 2023635) (lf 1044938476770623548) (lf 2023635) (lf 2023635)) (lf 139104664461525)) (node (node (lf 5436219405) (lf 1008916280780783688) (lf 5436219405) (lf 5436219405)) (node (lf 106115691372703) (lf 1004392886252634124) (lf 106115691372703) (lf 106115691372703)) (node (lf 1892581) (lf 8560145024297365651492) (lf 1892581) (lf 1892581)) (lf 69827243663423)) (node (node (lf 105014166282391) (lf 9298077834343338311710) (lf 105014166282391) (lf 105014166282391)) (node (lf 1477224663142154308) (lf 950356289538883622) (lf 1477224663142154308) (lf 1477224663142154308)) (lf 1117024664621465828) (lf 3359031)) (node (node (lf 130304007577741) (lf 113261912113206) (lf 130304007577741) (lf 130304007577741)) (node (lf 8781650092016033906830) (lf 1071972723750453328) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16175194319) (lf 3309933))) (node (node (node (lf 11208302727) (lf 13087719478) (lf 11208302727) (lf 11208302727)) (node (lf 105015777091735) (lf 9150593972437638709312) (lf 105015777091735) (lf 105015777091735)) (node (lf 761883) (lf 10738581518) (lf 761883) (lf 761883)) (lf 16712130743)) (node (node (lf 1220755) (lf 1080980471888609364) (lf 1220755) (lf 1220755)) (node (lf 1441187619047702576) (lf 950350790370050062) (lf 1441187619047702576) (lf 1441187619047702576)) (node (lf 7315726437) (lf 127554758180906) (lf 7315726437) (lf 7315726437)) (lf 3260675)) (node (node (lf 1351843) (lf 918834391085056054) (lf 1351843) (lf 1351843)) (node (lf 8560262142083443769540) (lf 1044957720505810986) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 9224444023324234301610) (lf 3227973)) (node (node (lf 12819243151) (lf 8265069186607118663734) (lf 12819243151) (lf 12819243151)) (node (lf 6510223437) (lf 792710509358350348) (lf 6510223437) (lf 6510223437)) (lf 62129454063665) (lf 3309941))) (node (node (node (lf 11476770955) (lf 13691805772) (lf 11476770955) (lf 11476770955)) (node (lf 8120639543) (lf 9298239989218691383372) (lf 8120639543) (lf 8120639543)) (node (lf 2056347) (lf 11812470832) (lf 2056347) (lf 2056347)) (lf 136905641238713)) (node (node (lf 819742003734659206) (lf 900814494077878302) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 1663171) (lf 950363984912433172) (lf 1663171) (lf 1663171)) (node (lf 16443547845) (lf 107764488110136) (lf 16443547845) (lf 16443547845)) (lf 3457297)) (node (node (lf 3825524773) (lf 16912842876) (lf 3825524773) (lf 3825524773)) (node (lf 59928820162629) (lf 950360688390766642) (lf 59928820162629) (lf 59928820162629)) (lf 132507057823949) (lf 3408207)) (node (node (lf 1071961176328683662) (lf 138551351017536) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1008921229322191048) (lf 104464343171134) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 1085498367919587504) (lf 3359103)))) (node (node (node (node (lf 1204363) (lf 1008913529518686238) (lf 1204363) (lf 1204363)) (node (lf 12416606373) (lf 136353267253326) (lf 12416606373) (lf 12416606373)) (node (lf 1098995421161226388) (lf 882798994580340778) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 139104933028083)) (node (node (lf 43432789794823) (lf 17046683683) (lf 43432789794823) (lf 43432789794823)) (node (lf 139101174472877) (lf 116010423222322) (lf 139101174472877) (lf 139101174472877)) (node (lf 193520556818512) (lf 6789149506826970382372) (lf 193520556818512) (lf 193520556818512)) (lf 14020088513050675347548)) (node (node (lf 12684894349) (lf 113260301500446) (lf 12684894349) (lf 12684894349)) (node (lf 5302198343) (lf 1004407181514620964) (lf 5302198343) (lf 5302198343)) (node (lf 8121098345) (lf 129755526299716) (lf 8121098345) (lf 8121098345)) (lf 3326245)) (node (node (lf 97318390292645) (lf 1135023665873649748) (lf 97318390292645) (lf 97318390292645)) (node (lf 61028331806735) (lf 1071972722408276028) (lf 61028331806735) (lf 61028331806735)) (lf 69826438291535) (lf 3473761))) (node (node (node (lf 13221568645) (lf 116561320181844) (lf 13221568645) (lf 13221568645)) (node (lf 846777896962130068) (lf 139654620758136) (lf 846777896962130068) (lf 846777896962130068)) (node (lf 2023623) (lf 13959757904) (lf 2023623) (lf 2023623)) (lf 9298276040563618513108)) (node (node (lf 149538950479886) (lf 1135017070347386952) (lf 149538950479886) (lf 149538950479886)) (node (lf 140200686117023) (lf 950357387305697292) (lf 140200686117023) (lf 140200686117023)) (node (lf 1876131) (lf 7231889380094826070054) (lf 1876131) (lf 1876131)) (lf 14093884494345342271550)) (node (node (lf 8191210140627843104910) (lf 9298113863140357341214) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 128106595147973) (lf 950362886608748582) (lf 128106595147973) (lf 128106595147973)) (lf 1117024664621449416) (lf 3244349)) (node (node (lf 8707709976289488486564) (lf 136351656640566) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 62127843434573) (lf 1062977070374420584) (lf 62127843434573) (lf 62127843434573)) (lf 17114718439) (lf 3244399))) (node (node (node (lf 13355835527) (lf 1008913531129298998) (lf 13355835527) (lf 13355835527)) (node (lf 7010591510958326464662) (lf 8855355999663247949896) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1007691) (lf 114358739402766) (lf 1007691) (lf 1007691)) (lf 17114783927)) (node (node (lf 1745045) (lf 1117015865977405536) (lf 1745045) (lf 1745045)) (node (lf 106115691389089) (lf 950362884998135822) (lf 106115691389089) (lf 106115691389089)) (node (lf 7315693637) (lf 101166881374256) (lf 7315693637) (lf 7315693637)) (lf 3326211)) (node (node (lf 1351717) (lf 1080963977670688822) (lf 1351717) (lf 1351717)) (node (lf 8560262142083443769480) (lf 950360688256548912) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 68726792478797) (lf 3342663)) (node (node (lf 11476983951) (lf 9298239977124063477814) (lf 11476983951) (lf 11476983951)) (node (lf 7583965257) (lf 738668413341433870) (lf 7583965257) (lf 7583965257)) (lf 13577312604388730732592) (lf 3424633))) (node (node (node (lf 5167489035) (lf 13826023502) (lf 5167489035) (lf 5167489035)) (node (lf 991289) (lf 9298113889528636407886) (lf 991289) (lf 991289)) (node (lf 8389402717) (lf 12349341752) (lf 8389402717) (lf 8389402717)) (lf 1121531563521802424)) (node (node (lf 153935386165268) (lf 1008900885134966814) (lf 153935386165268) (lf 153935386165268)) (node (lf 46734412128261) (lf 1062965520469164052) (lf 46734412128261) (lf 46734412128261)) (node (lf 7449944167) (lf 130854232637496) (lf 7449944167) (lf 7449944167)) (lf 3375385)) (node (node (lf 7046897703) (lf 1080973873275338824) (lf 7046897703) (lf 7046897703)) (node (lf 100344827939109294114947140) (lf 1062965522482430002) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (lf 132507057627309) (lf 3375445)) (node (node (lf 925745) (lf 116561655005256) (lf 925745) (lf 925745)) (node (lf 1080987069898653896) (lf 129753110610028) (lf 1080987069898653896) (lf 1080987069898653896)) (lf 1085497268139327664) (lf 3473791))))) (node (node (node (node (node (lf 155659) (lf 819744752982736926) (lf 155659) (lf 155659)) (node (lf 132504104607917) (lf 139651399532616) (lf 132504104607917) (lf 132504104607917)) (node (lf 1990867) (lf 792723703497883684) (lf 1990867) (lf 1990867)) (lf 16846315699)) (node (node (lf 112711552835723) (lf 16107462768) (lf 112711552835723) (lf 112711552835723)) (node (lf 136352328261814) (lf 9372026969911710318676) (lf 136352328261814) (lf 136352328261814)) (node (lf 778319) (lf 12751994942) (lf 778319) (lf 778319)) (lf 8523849851)) (node (node (lf 2080595979) (lf 100066161770526) (lf 2080595979) (lf 2080595979)) (node (lf 125907840344261) (lf 116011094507580) (lf 125907840344261) (lf 125907840344261)) (node (lf 16577798375) (lf 114361826410556) (lf 16577798375) (lf 16577798375)) (lf 3522841)) (node (node (lf 1333122668064800806) (lf 954875282731991116) (lf 1333122668064800806) (lf 1333122668064800806)) (node (lf 130305886871693) (lf 1044951124375568440) (lf 130305886871693) (lf 130305886871693)) (lf 9298240007368016167116) (lf 3359063))) (node (node (node (lf 7158066364012550996100) (lf 1134996726899245086) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12013838485) (lf 136353669906516) (lf 12013838485) (lf 12013838485)) (node (lf 12618104422855913029654) (lf 936845488643768368) (lf 12618104422855913029654) (lf 12618104422855913029654)) (lf 16443662549)) (node (node (lf 113810124955783) (lf 918841539252813888) (lf 113810124955783) (lf 113810124955783)) (node (lf 16980091053) (lf 127557509906536) (lf 16980091053) (lf 16980091053)) (node (lf 123709957996704) (lf 6789194542823244169252) (lf 123709957996704) (lf 123709957996704)) (lf 139105067180221)) (node (node (lf 103364831641740) (lf 138549069316126) (lf 103364831641740) (lf 103364831641740)) (node (lf 15503794375) (lf 1062972118612672548) (lf 15503794375) (lf 15503794375)) (node (lf 132506789404873) (lf 134156257230956) (lf 132506789404873) (lf 132506789404873)) (lf 3244331)) (node (node (lf 130303739125925) (lf 1144037462198173792) (lf 130303739125925) (lf 130303739125925)) (node (lf 100949364644899552838074382) (lf 1062965523287736382) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (lf 132507192090831) (lf 3195235))) (node (node (node (lf 13221666949) (lf 136350985551907) (lf 13221666949) (lf 13221666949)) (node (lf 1499191) (lf 7600977398250670227520) (lf 1499191) (lf 1499191)) (node (lf 14564368585) (lf 6493920523659648335884) (lf 14564368585) (lf 14564368585)) (lf 8121147447)) (node (node (lf 12013707411) (lf 1117004870861127756) (lf 12013707411) (lf 12013707411)) (node (lf 1144019871287656606) (lf 1044951121422778380) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 1990891) (lf 8560090982201348735014) (lf 1990891) (lf 1990891)) (lf 1148555359906676926)) (node (node (lf 123708011454623) (lf 9150666011339979096094) (lf 123708011454623) (lf 123708011454623)) (node (lf 114912455598217) (lf 1044951123167608870) (lf 114912455598217) (lf 114912455598217)) (lf 16040960235) (lf 3408193)) (node (node (lf 11879669927) (lf 7822320307239519846454) (lf 11879669927) (lf 11879669927)) (node (lf 62128917192783) (lf 15839420524) (lf 62128917192783) (lf 62128917192783)) (lf 62129856946281) (lf 3457393))) (node (node (node (lf 13422895238) (lf 12885450816) (lf 13422895238) (lf 13422895238)) (node (lf 9076653868811560468630) (lf 9298239987019668127816) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 2056415) (lf 11007164452) (lf 2056415) (lf 2056415)) (lf 1693419988264583272)) (node (node (lf 2080563219) (lf 1135039058432458864) (lf 2080563219) (lf 2080563219)) (node (lf 869299194305118368) (lf 14161133582) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15906709733) (lf 127555160834096) (lf 15906709733) (lf 15906709733)) (lf 3178765)) (node (node (lf 1368103) (lf 13423181896) (lf 1368103) (lf 1368103)) (node (lf 15772262603) (lf 950373882396278832) (lf 15772262603) (lf 15772262603)) (lf 13429788191944845590604) (lf 3539273)) (node (node (lf 12819161231) (lf 109964048269376) (lf 12819161231) (lf 12819161231)) (node (lf 123709085573321) (lf 9530572814) (lf 123709085573321) (lf 123709085573321)) (lf 132507192074417) (lf 3187075)))) (node (node (node (node (lf 1204357) (lf 13087522846) (lf 1204357) (lf 1204357)) (node (lf 1378164161762451490) (lf 131955086458956) (lf 1378164161762451490) (lf 1378164161762451490)) (node (lf 12544308438262509879364) (lf 11006967844) (lf 12544308438262509879364) (lf 12544308438262509879364)) (lf 68727329415253)) (node (node (lf 13758734477) (lf 16644333688) (lf 13758734477) (lf 13758734477)) (node (lf 173731159212093) (lf 116007873085452) (lf 173731159212093) (lf 173731159212093)) (node (lf 1827023) (lf 15570567272) (lf 1827023) (lf 1827023)) (lf 16980599027)) (node (node (lf 1269899) (lf 7822239229252087496734) (lf 1269899) (lf 1269899)) (node (lf 117111747289221) (lf 950350791846445092) (lf 117111747289221) (lf 117111747289221)) (node (lf 16577781927) (lf 134153036005436) (lf 16577781927) (lf 16577781927)) (lf 3473695)) (node (node (lf 163834346430498) (lf 1144026467081896012) (lf 163834346430498) (lf 163834346430498)) (node (lf 130305886822541) (lf 14161477688) (lf 130305886822541) (lf 130305886822541)) (lf 9298240007367613317292) (lf 3490135))) (node (node (node (lf 4630618117) (lf 1409059) (lf 4630618117) (lf 4630618117)) (node (lf 16443220153) (lf 136354475212896) (lf 16443220153) (lf 16443220153)) (node (lf 2023641) (lf 1044936277747367992) (lf 2023641) (lf 2023641)) (lf 136905641205973)) (node (node (lf 3288457229) (lf 1116999922857476160) (lf 3288457229) (lf 3288457229)) (node (lf 69823350956063) (lf 1114195) (lf 69823350956063) (lf 69823350956063)) (node (lf 942187) (lf 8560090981101837107236) (lf 942187) (lf 942187)) (lf 1139548161054703804)) (node (node (lf 10551960982613777399830) (lf 9150485867354883948574) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 8486430125394151096454) (lf 14161313828) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 136904835899593) (lf 3162419)) (node (node (lf 97318390243469) (lf 105565330604086) (lf 97318390243469) (lf 97318390243469)) (node (lf 8191291231262545068174) (lf 1062965523690389572) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 16175194343) (lf 3228009))) (node (node (node (lf 2617368583) (lf 12214255651) (lf 2617368583) (lf 2617368583)) (node (lf 93696104730989123407855638) (lf 9298077853035035983936) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 16711885001) (lf 114358605185036) (lf 16711885001) (lf 16711885001)) (lf 16712130803)) (node (node (lf 5704425491) (lf 1135020366734786638) (lf 5704425491) (lf 5704425491)) (node (lf 35738356228145) (lf 950340894765252622) (lf 35738356228145) (lf 35738356228145)) (node (lf 1990819) (lf 8560172046994641551398) (lf 1990819) (lf 1990819)) (lf 3187075)) (node (node (lf 319523) (lf 9372062969021915398174) (lf 319523) (lf 319523)) (node (lf 119311039013001) (lf 1098994318696153126) (lf 119311039013001) (lf 119311039013001)) (lf 16846282987) (lf 3522881)) (node (node (lf 12819243175) (lf 8855355989767643299894) (lf 12819243175) (lf 12819243175)) (node (lf 62127843418185) (lf 16376389748) (lf 62127843418185) (lf 62127843418185)) (lf 62129722695761) (lf 3359091))) (node (node (node (lf 2885787659) (lf 13422362691) (lf 2885787659) (lf 2885787659)) (node (lf 66524816023607) (lf 8855446073854818779212) (lf 66524816023607) (lf 66524816023607)) (node (lf 1728667) (lf 846773497706807344) (lf 1728667) (lf 1728667)) (lf 1693419988130267192)) (node (node (lf 10671546503) (lf 1135043458626453624) (lf 10671546503) (lf 10671546503)) (node (lf 565315) (lf 1004399483859370004) (lf 565315) (lf 565315)) (node (lf 16443613413) (lf 8560226096787239862322) (lf 16443613413) (lf 16443613413)) (lf 3375377)) (node (node (lf 15503515783) (lf 15033794656) (lf 15503515783) (lf 15503515783)) (node (lf 8634004080183119200394) (lf 1098994319367241776) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 139104127639725) (lf 3457357)) (node (node (lf 1071961176731369638) (lf 123158187999296) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 132505178579145) (lf 96767761776688) (lf 132505178579145) (lf 132505178579145)) (lf 132507057660081) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 918823944785068062) (lf 1204359) (lf 1204359)) (node (lf 16308953267) (lf 116562057658446) (lf 16308953267) (lf 16308953267)) (node (lf 1098997070630109380) (lf 1044926382142717990) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 13724936103172250681444)) (node (node (lf 2080497671) (lf 16912769148) (lf 2080497671) (lf 2080497671)) (node (lf 1581245) (lf 116009483698212) (lf 1581245) (lf 1581245)) (node (lf 1585320401457348688) (lf 6272640672762163413028) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 1144052860663513322)) (node (node (lf 10805797005) (lf 105563719991326) (lf 10805797005) (lf 10805797005)) (node (lf 8412670170696942895236) (lf 950362886474530852) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 66528037642343) (lf 130854635290686) (lf 66528037642343) (lf 66528037642343)) (lf 3227941)) (node (node (lf 11611234443) (lf 1008922876307046484) (lf 11611234443) (lf 11611234443)) (node (lf 1062962225558880396) (lf 1044951124644003900) (lf 1062962225558880396) (lf 1062962225558880396)) (lf 62129856897103) (lf 3375457))) (node (node (node (lf 9463472261) (lf 109962706837576) (lf 9463472261) (lf 9463472261)) (node (lf 12684927125) (lf 138554572243056) (lf 12684927125) (lf 12684927125)) (node (lf 1728663) (lf 12617580604) (lf 1728663) (lf 1728663)) (lf 16980549861)) (node (node (lf 149536802717708) (lf 1080973874818842696) (lf 149536802717708) (lf 149536802717708)) (node (lf 140200686117047) (lf 950350790235832332) (lf 140200686117047) (lf 140200686117047)) (node (lf 1925349) (lf 104464611000356) (lf 1925349) (lf 1925349)) (lf 14093884496544902529118)) (node (node (lf 105014166282383) (lf 9371864810638310735902) (lf 105014166282383) (lf 105014166282383)) (node (lf 1477237857281687620) (lf 1004399485067329574) (lf 1477237857281687620) (lf 1477237857281687620)) (lf 1080992019110461640) (lf 3424567)) (node (node (lf 130304812884133) (lf 116560447045686) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 1098994321514725456) (lf 1712209) (lf 1712209)) (lf 140203773485263) (lf 3342701))) (node (node (node (lf 13355786375) (lf 878307492667850806) (lf 13355786375) (lf 13355786375)) (node (lf 135802505339063) (lf 9372081002112122585152) (lf 135802505339063) (lf 135802505339063)) (node (lf 680011) (lf 90169483231246) (lf 680011) (lf 680011)) (lf 17114783987)) (node (node (lf 14295408787) (lf 1135023667417153620) (lf 14295408787) (lf 14295408787)) (node (lf 1441187619047669808) (lf 950356287928270862) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 7047258181) (lf 8560090987698906873904) (lf 7047258181) (lf 7047258181)) (lf 3285391)) (node (node (lf 1368227) (lf 927841590339813430) (lf 1368227) (lf 1368227)) (node (lf 7969930299079227113608) (lf 14161362986) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 1941613) (lf 3260741)) (node (node (lf 16040583345) (lf 8265096208204882935862) (lf 16040583345) (lf 16040583345)) (node (lf 7583965261) (lf 846753704886894604) (lf 7583965261) (lf 7583965261)) (lf 13577312605488510992464) (lf 3252619))) (node (node (node (lf 11476787339) (lf 13825064995) (lf 11476787339) (lf 11476787339)) (node (lf 532537) (lf 9372026965513663807564) (lf 532537) (lf 532537)) (node (lf 1126021966727823514) (lf 846777895753318456) (lf 1126021966727823514) (lf 1126021966727823514)) (lf 136904835801273)) (node (node (lf 3825393685) (lf 918828892587393054) (lf 3825393685) (lf 3825393685)) (node (lf 1613893) (lf 950367283447365652) (lf 1613893) (lf 1613893)) (node (lf 16443547813) (lf 114361557975096) (lf 16443547813) (lf 16443547813)) (lf 3490065)) (node (node (lf 7046750245) (lf 17047060606) (lf 7046750245) (lf 7046750245)) (node (lf 44535388872717) (lf 950362887414054962) (lf 44535388872717) (lf 44535388872717)) (lf 132507057823917) (lf 3440975)) (node (node (lf 1450033) (lf 139650862661696) (lf 1450033) (lf 1450033)) (node (lf 1080978823360118984) (lf 107762878054468) (lf 1080978823360118984) (lf 1080978823360118984)) (lf 8892402629997261095088) (lf 3383707)))) (node (node (node (node (lf 1335435) (lf 1080953531370700830) (lf 1335435) (lf 1335435)) (node (lf 12416606357) (lf 138552290541646) (lf 12416606357) (lf 12416606357)) (node (lf 778263) (lf 1044928581165973546) (lf 778263) (lf 778263)) (lf 136905641320661)) (node (node (lf 10671480971) (lf 17046986878) (lf 10671480971) (lf 10671480971)) (node (lf 16980123837) (lf 116010825875512) (lf 16980123837) (lf 16980123837)) (node (lf 123709622460577) (lf 8560036937906308562980) (lf 123709622460577) (lf 123709622460577)) (lf 14020088513050675216444)) (node (node (lf 87971266199692) (lf 116558836432926) (lf 87971266199692) (lf 87971266199692)) (node (lf 4899528711) (lf 950367284521107492) (lf 4899528711) (lf 4899528711)) (node (lf 7584161865) (lf 134153572876356) (lf 7584161865) (lf 7584161865)) (lf 3227943)) (node (node (lf 97318390292621) (lf 1144030865128407124) (lf 97318390292621) (lf 97318390292621)) (node (lf 100949364644900102929465414) (lf 1098994320172548156) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 13503584177088541573222) (lf 3490145))) (node (node (node (lf 10000375941) (lf 123156846370912) (lf 10000375941) (lf 10000375941)) (node (lf 1098981675520901284) (lf 139654889193596) (lf 1098981675520901284) (lf 1098981675520901284)) (node (lf 1630359) (lf 1062977064535949416) (lf 1630359) (lf 1630359)) (lf 2023543)) (node (node (lf 149538950479884) (lf 1144024267454660680) (lf 149538950479884) (lf 149538950479884)) (node (lf 12819292319) (lf 950360685840629772) (lf 12819292319) (lf 12819292319)) (node (lf 1925351) (lf 8560054953404329705510) (lf 1925351) (lf 1925351)) (lf 115457101795695841518534718)) (node (node (lf 8191210140627843072142) (lf 8855446048566051340318) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 110514274869385) (lf 1004406082137194534) (lf 110514274869385) (lf 110514274869385)) (lf 1925227) (lf 3277117)) (node (node (lf 8707655931444491223180) (lf 138550679928886) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 5436465229) (lf 1099005866588143720) (lf 5436465229) (lf 5436465229)) (lf 16040911055) (lf 3285391))) (node (node (node (lf 7305658333200028598407) (lf 1080963977066709046) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 9076653869361651925158) (lf 8855365006862502707272) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 614427) (lf 96766955749396) (lf 614427) (lf 614427)) (lf 16577781943)) (node (node (lf 14295408773) (lf 1135030264486920288) (lf 14295408773) (lf 14295408773)) (node (lf 106115557105825) (lf 950367283044712462) (lf 106115557105825) (lf 106115557105825)) (node (lf 7315693605) (lf 103365904662576) (lf 7315693605) (lf 7315693605)) (lf 3350935)) (node (node (lf 1315106069256880132) (lf 1116992774689718326) (lf 1315106069256880132) (lf 1315106069256880132)) (node (lf 8560262142083443753096) (lf 950362887279837232) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 68727060930661) (lf 3408201)) (node (node (lf 16040419495) (lf 9372026953419035902006) (lf 16040419495) (lf 16040419495)) (node (lf 7584096337) (lf 747675612596191246) (lf 7584096337) (lf 7584096337)) (lf 132507192107241) (lf 3449251))) (node (node (node (lf 5167489029) (lf 14228676692) (lf 5167489029) (lf 5167489029)) (node (lf 12953526455) (lf 8855446074954330406990) (lf 12953526455) (lf 12953526455)) (node (lf 6241820749) (lf 855787294031331388) (lf 6241820749) (lf 6241820749)) (lf 9187586568371679461560)) (node (node (lf 18790940694) (lf 1080958479173025822) (lf 18790940694) (lf 18790940694)) (node (lf 97926681079912863791333380) (lf 1071972719723921428) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7047274535) (lf 134152767569976) (lf 7047274535) (lf 7047274535)) (lf 3408153)) (node (node (lf 3825606693) (lf 1117002670294368328) (lf 3825606693) (lf 3825606693)) (node (lf 100344237589254090412032012) (lf 14161428530) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 139104127590605) (lf 3391829)) (node (node (lf 7583834161) (lf 123158724870216) (lf 7583834161) (lf 7583834161)) (node (lf 696403) (lf 134151157121140) (lf 696403) (lf 696403)) (lf 7852679219) (lf 3506559))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 819741998096760862) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 131954281685164) (lf 113263388508236) (lf 131954281685164) (lf 131954281685164)) (node (lf 1728659) (lf 828752500516913188) (lf 1728659) (lf 1728659)) (lf 9224480056519836713138)) (node (node (lf 11610988677) (lf 16107044931) (lf 11610988677) (lf 11610988677)) (node (lf 1548349) (lf 9298276022413756923988) (lf 1548349) (lf 1548349)) (node (lf 1040479) (lf 13154648132) (lf 1040479) (lf 1040479)) (lf 8523833459)) (node (node (lf 1270031589404983306) (lf 7084369466302363254814) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 112713432342661) (lf 116012436684880) (lf 112713432342661) (lf 112713432342661)) (node (lf 15638257863) (lf 127555966140476) (lf 15638257863) (lf 15638257863)) (lf 3293467)) (node (node (lf 1333122668064800804) (lf 1008918478260535372) (lf 1333122668064800804) (lf 1333122668064800804)) (node (lf 130306155323589) (lf 1062965522885083192) (lf 130306155323589) (lf 130306155323589)) (lf 9298240007368016167084) (lf 3408215))) (node (node (node (lf 1089541) (lf 1135014319085289502) (lf 1089541) (lf 1089541)) (node (lf 16443138213) (lf 138552693194836) (lf 16443138213) (lf 16443138213)) (node (lf 1777875) (lf 1044931879700856880) (lf 1777875) (lf 1777875)) (lf 139104933028069)) (node (node (lf 13892706439) (lf 954870336271843392) (lf 13892706439) (lf 13892706439)) (node (lf 1564735) (lf 129756533162092) (lf 1564735) (lf 1564735)) (node (lf 1013431976446263456) (lf 7010555471708161441828) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 139105000128748)) (node (node (lf 1302559) (lf 139648580960286) (lf 1302559) (lf 1302559)) (node (lf 13490512007) (lf 1071972720797663268) (lf 13490512007) (lf 13490512007)) (lf 136904835915977) (lf 3260715)) (node (node (lf 130304812884139) (lf 1117024660526923888) (lf 130304812884139) (lf 130304812884139)) (node (lf 131405666967755) (lf 14966833214) (lf 131405666967755) (lf 131405666967755)) (lf 16175194347) (lf 3228003))) (node (node (node (lf 13221798021) (lf 136350985551939) (lf 13221798021) (lf 13221798021)) (node (lf 34638441930803) (lf 7822338327135587500096) (lf 34638441930803) (lf 34638441930803)) (node (lf 16711885013) (lf 10738565132) (lf 16711885013) (lf 16711885013)) (lf 8523800691)) (node (node (lf 12013723795) (lf 1135019269370642508) (lf 12013723795) (lf 12013723795)) (node (lf 1581121) (lf 1044957718492545036) (lf 1581121) (lf 1581121)) (node (lf 1925315) (lf 8560118003799113007142) (lf 1925315) (lf 1925315)) (lf 1148553160883421374)) (node (node (lf 15101075617) (lf 9298239963929923944478) (lf 15101075617) (lf 15101075617)) (node (lf 128107668906181) (lf 1044957720237375526) (lf 128107668906181) (lf 128107668906181)) (lf 16846266603) (lf 3440961)) (node (node (lf 12819243179) (lf 8265042165009354391606) (lf 12819243179) (lf 12819243179)) (node (lf 6510223439) (lf 15839518828) (lf 6510223439) (lf 6510223439)) (lf 62129856946257) (lf 3482023))) (node (node (node (lf 13422895236) (lf 13087801408) (lf 13422895236) (lf 13422895236)) (node (lf 1515577) (lf 9372026963314640552008) (lf 1515577) (lf 1515577)) (node (lf 1826971) (lf 828753601639153702) (lf 1826971) (lf 1826971)) (lf 1693419988264583224)) (node (node (lf 3691241495) (lf 1135039060579942512) (lf 3691241495) (lf 3691241495)) (node (lf 869299194305052832) (lf 950349691261059092) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 16443580645) (lf 129754184122416) (lf 16443580645) (lf 16443580645)) (lf 3244301)) (node (node (lf 10847144912192639614982) (lf 13691617356) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 13758980235) (lf 1044957720908464176) (lf 13758980235) (lf 13758980235)) (lf 139104396091627) (lf 3375437)) (node (node (lf 16040583335) (lf 112163071557696) (lf 16040583335) (lf 16040583335)) (node (lf 132505178595529) (lf 792714907404861460) (lf 132505178595529) (lf 132505178595529)) (lf 132507191877809) (lf 3219847)))) (node (node (node (node (lf 1335429) (lf 864780749256523806) (lf 1335429) (lf 1335429)) (node (lf 11289920813158002606098) (lf 136353133035596) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 12544200348022960848916) (lf 792724803009511462) (lf 12544200348022960848916) (lf 12544200348022960848916)) (lf 68727597867093)) (node (node (lf 918828891447050372) (lf 16643981379) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 21207416893) (lf 116008007303182) (lf 21207416893) (lf 21207416893)) (node (lf 2089183) (lf 15839002732) (lf 2089183) (lf 2089183)) (lf 16980599019)) (node (node (lf 10671579283) (lf 8264961087021922041886) (lf 10671579283) (lf 10671579283)) (node (lf 8412670172896167502018) (lf 1004393987374891044) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 15503777959) (lf 8560172060188781084734) (lf 15503777959) (lf 15503777959)) (lf 3490079)) (node (node (lf 1342130965958639626) (lf 1080977171810222158) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 1062963875027697860) (lf 14966784056) (lf 1062963875027697860) (lf 1062963875027697860)) (lf 1957999) (lf 3359067))) (node (node (node (lf 2483200005) (lf 1409187) (lf 2483200005) (lf 2483200005)) (node (lf 12416491669) (lf 138553498501216) (lf 12416491669) (lf 12416491669)) (node (lf 1777815) (lf 12349145144) (lf 1777815) (lf 1777815)) (lf 16712114405)) (node (node (lf 5435940877) (lf 1135014321366990912) (lf 5435940877) (lf 5435940877)) (node (lf 69823216672799) (lf 1728648) (lf 69823216672799) (lf 69823216672799)) (node (lf 942147) (lf 8560118002699601379364) (lf 942147) (lf 942147)) (lf 139104597409980)) (node (node (lf 10551960982613777399822) (lf 9298059819944828796958) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 1646665) (lf 14966620196) (lf 1646665) (lf 1646665)) (lf 136905372803273) (lf 3227955)) (node (node (lf 130304007577765) (lf 109963377180726) (lf 130304007577765) (lf 130304007577765)) (node (lf 8781650092566125297806) (lf 1098994320709419076) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 140203907735759) (lf 3178861))) (node (node (node (lf 9597689991) (lf 12215148598) (lf 9597689991) (lf 9597689991)) (node (lf 105015777091763) (lf 8265069192104676802624) (lf 105015777091763) (lf 105015777091763)) (node (lf 761931) (lf 127552744914956) (lf 761931) (lf 761931)) (lf 17114800375)) (node (node (lf 5704425477) (lf 1135020368882270286) (lf 5704425477) (lf 5704425477)) (node (lf 35738222010417) (lf 950349690858405902) (lf 35738222010417) (lf 35738222010417)) (node (lf 1597603) (lf 103365502009386) (lf 1597603) (lf 1597603)) (lf 3227907)) (node (node (lf 352291) (lf 12215222326) (lf 352291) (lf 352291)) (node (lf 128107132035209) (lf 14161330214) (lf 128107132035209) (lf 128107132035209)) (lf 16040943819) (lf 3547567)) (node (node (lf 11879637135) (lf 9150503894947532996662) (lf 11879637135) (lf 11879637135)) (node (lf 5436448841) (lf 639588122027474956) (lf 5436448841) (lf 5436448841)) (lf 62129722695729) (lf 3228021))) (node (node (node (lf 2885804043) (lf 13423370312) (lf 2885804043) (lf 2885804043)) (node (lf 466999) (lf 9298167931624653324364) (lf 466999) (lf 466999)) (node (lf 2056395) (lf 855780696961564720) (lf 2056395) (lf 2056395)) (lf 136905775554745)) (node (node (lf 12282224791) (lf 819749700785061918) (lf 12282224791) (lf 12282224791)) (node (lf 1614019) (lf 950360686377500692) (lf 1614019) (lf 1614019)) (node (lf 15906676933) (lf 114361155321906) (lf 15906676933) (lf 15906676933)) (lf 3408145)) (node (node (lf 1035927981061849222) (lf 16107536496) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1679437) (lf 14161412144) (lf 1679437) (lf 1679437)) (lf 130307900154029) (lf 3490125)) (node (node (lf 1071953479747289230) (lf 131954281152576) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 132506252353741) (lf 101165808287800) (lf 132506252353741) (lf 132506252353741)) (lf 132506789224625) (lf 3506557)))) (node (node (node (node (lf 1335431) (lf 954852741804097566) (lf 1335431) (lf 1335431)) (node (lf 1089971177395601554) (lf 123159127523406) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 972894631594852500) (lf 11141185574) (lf 972894631594852500) (lf 972894631594852500)) (lf 13724918087124272316500)) (node (node (lf 5301854223) (lf 16912449603) (lf 5301854223) (lf 5301854223)) (node (lf 16980123837) (lf 116009617915942) (lf 16980123837) (lf 16980123837)) (node (lf 1585320401457348688) (lf 6494001601647080685604) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 2072701)) (node (node (lf 10805747853) (lf 109961766567966) (lf 10805747853) (lf 10805747853)) (node (lf 8412670172895966150788) (lf 1004406082002976804) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 66528037642341) (lf 114362363281476) (lf 66528037642341) (lf 66528037642341)) (lf 3260709)) (node (node (lf 15772000427) (lf 1080980470345105492) (lf 15772000427) (lf 15772000427)) (node (lf 1062963875027648652) (lf 1044957721713770556) (lf 1062963875027648652) (lf 1062963875027648652)) (lf 69826572574799) (lf 3408225))) (node (node (node (lf 10000343173) (lf 109964250415176) (lf 10000343173) (lf 10000343173)) (node (lf 16443220133) (lf 139654083887216) (lf 16443220133) (lf 16443220133)) (node (lf 1827015) (lf 12751798334) (lf 1827015) (lf 1827015)) (lf 16980549845)) (node (node (lf 149538950201356) (lf 1117002669690388552) (lf 149538950201356) (lf 149538950201356)) (node (lf 12953575583) (lf 1004393985764278284) (lf 12953575583) (lf 12953575583)) (node (lf 1990885) (lf 127554355527716) (lf 1990885) (lf 1990885)) (lf 14093884496544902398014)) (node (node (lf 8191075032088930599054) (lf 9298086841542593069086) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1477237857751474246) (lf 950357389050527782) (lf 1477237857751474246) (lf 1477237857751474246)) (lf 1117020816129425608) (lf 3506487)) (node (node (lf 130303739076749) (lf 123157516910646) (lf 130303739076749) (lf 130303739076749)) (node (lf 44535523156041) (lf 14161674320) (lf 44535523156041) (lf 44535523156041)) (lf 17114718443) (lf 3162479))) (node (node (node (lf 10134610055) (lf 918841538581725238) (lf 10134610055) (lf 10134610055)) (node (lf 101717107859607) (lf 7600977402648716738632) (lf 101717107859607) (lf 101717107859607)) (node (lf 1007699) (lf 103363622961166) (lf 1007699) (lf 1007699)) (lf 16577880247)) (node (node (lf 1220741) (lf 1080987066810892384) (lf 1220741) (lf 1220741)) (node (lf 1441187618913452080) (lf 950360685974847502) (lf 1441187618913452080) (lf 1441187618913452080)) (node (lf 7047258149) (lf 97868346441776) (lf 7047258149) (lf 7047258149)) (lf 3293443)) (node (node (lf 1400995) (lf 954863188104085558) (lf 1400995) (lf 1400995)) (node (lf 8560226109437932765320) (lf 950357389721616432) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 68727060930667) (lf 3293509)) (node (node (lf 16040468623) (lf 8855392018564662329398) (lf 16040468623) (lf 16040468623)) (node (lf 62128917192777) (lf 9396355084) (lf 62128917192777) (lf 62128917192777)) (lf 13577312605488510795824) (lf 3375481))) (node (node (node (lf 7453250302387237781643) (lf 13825761358) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8120705081) (lf 9298276018015710412876) (lf 8120705081) (lf 8120705081)) (node (lf 6510321749) (lf 855785095008075832) (lf 6510321749) (lf 6510321749)) (lf 1121531563521933528)) (node (node (lf 18790662164) (lf 927836091842150430) (lf 18790662164) (lf 18790662164)) (node (lf 46734412161093) (lf 950373880517230612) (lf 46734412161093) (lf 46734412161093)) (node (lf 15369543845) (lf 127555697705016) (lf 15369543845) (lf 15369543845)) (lf 3522833)) (node (node (lf 3825606695) (lf 918844286689706056) (lf 3825606695) (lf 3825606695)) (node (lf 59928820162573) (lf 950367285460631602) (lf 59928820162573) (lf 59928820162573)) (lf 139104396091597) (lf 3457359)) (node (node (lf 532529) (lf 112163608428616) (lf 532529) (lf 532529)) (node (lf 1080987069898670284) (lf 114359947821136) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 1085498367919390896) (lf 3408255)))) (node (node (node (node (lf 1597579) (lf 1080971123556745246) (lf 1597579) (lf 1597579)) (node (lf 16443187379) (lf 139651802185806) (lf 16443187379) (lf 16443187379)) (node (lf 974919) (lf 801737499822407728) (lf 974919) (lf 974919)) (lf 16712114419)) (node (node (lf 113810124955787) (lf 17046683715) (lf 113810124955787) (lf 113810124955787)) (node (lf 1548461) (lf 116011094310972) (lf 1548461) (lf 1548461)) (node (lf 123709958062288) (lf 91270471270436) (lf 123709958062288) (lf 123709958062288)) (lf 14020088513050138345532)) (node (node (lf 103364831690900) (lf 123155906297886) (lf 103364831690900) (lf 103364831690900)) (node (lf 5302181895) (lf 1044951123033391140) (lf 5302181895) (lf 5302181895)) (node (lf 8121032777) (lf 134154378182736) (lf 8121032777) (lf 8121032777)) (lf 3457321)) (node (node (lf 130304007577771) (lf 1080987067414872160) (lf 130304007577771) (lf 130304007577771)) (node (lf 100948774286038799349235726) (lf 14161510460) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 13503521126143666995278) (lf 3514795))) (node (node (node (lf 11074117765) (lf 123158389948512) (lf 11074117765) (lf 11074117765)) (node (lf 1098981675520901268) (lf 7527172407557188288576) (lf 1098981675520901268) (lf 1098981675520901268)) (node (lf 2023575) (lf 15570370664) (lf 2023575) (lf 2023575)) (lf 8121147507)) (node (node (lf 1204243) (lf 1008918479804039244) (lf 1204243) (lf 1204243)) (node (lf 17114325175) (lf 950362884863918092) (lf 17114325175) (lf 17114325175)) (node (lf 1990887) (lf 6789194543922755797030) (lf 1990887) (lf 1990887)) (lf 140204578824383)) (node (node (lf 8191210140077751713934) (lf 9150593953745941037086) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 114912455614601) (lf 1004407181648838694) (lf 114912455614601) (lf 114912455614601)) (lf 7449976939) (lf 3309885)) (node (node (lf 8707709976289488486540) (lf 139650191573046) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 53331750412361) (lf 1099005867393450088) (lf 53331750412361) (lf 53331750412361)) (lf 17114718415) (lf 3342703))) (node (node (node (lf 9195012228) (lf 1080971125167358006) (lf 9195012228) (lf 9195012228)) (node (lf 9076653869361651925142) (lf 8855392028460266979400) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1007643) (lf 101165002326036) (lf 1007643) (lf 1007643)) (lf 2039929)) (node (node (lf 1237015) (lf 1144037463741677664) (lf 1237015) (lf 1237015)) (node (lf 106115288670369) (lf 1044951121556996110) (lf 106115288670369) (lf 106115288670369)) (node (lf 7852564549) (lf 8560145030894435418160) (lf 7852564549) (lf 7852564549)) (lf 3482023)) (node (node (lf 11611185285) (lf 1135007173199233078) (lf 11611185285) (lf 11611185285)) (node (lf 1663051) (lf 1004406082808283184) (lf 1663051) (lf 1663051)) (lf 68727060930637) (lf 3424585)) (node (node (lf 12819193999) (lf 9298276005921082507318) (lf 12819193999) (lf 12819193999)) (node (lf 114912858317001) (lf 792711608869978126) (lf 114912858317001) (lf 114912858317001)) (lf 132507192107217) (lf 3473785))) (node (node (node (lf 1207006482449645572) (lf 15033720928) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 16711622839) (lf 9150666037728258162766) (lf 16711622839) (lf 16711622839)) (node (lf 8389369941) (lf 936852087324147772) (lf 8389369941) (lf 8389369941)) (lf 1121531562716496056)) (node (node (lf 18790940692) (lf 1116987276192055326) (lf 18790940692) (lf 18790940692)) (node (lf 97926681115941660810297348) (lf 1098994317488193556) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7449927751) (lf 8560145037491505184828) (lf 7449927751) (lf 7449927751)) (lf 3424537)) (node (node (lf 7046832165) (lf 1135017068803883080) (lf 7046832165) (lf 7046832165)) (node (lf 100344827885064449117683724) (lf 950362887816708152) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 139104127590573) (lf 3473749)) (node (node (lf 12953460909) (lf 131954818023496) (lf 12953460909) (lf 12953460909)) (node (lf 942163) (lf 1310856) (lf 942163) (lf 942163)) (lf 111830139851395719213236274) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p26801 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xff430784109cd318dc20c4dc1825a370416a4e678f9e0b4a732cd5d0fb13746241847b1ba135f62008d7c9cc70ae41704e6187fa0bdc20647338fea1cca72fc7d90ccd39762db8e589cb737d43eb47858fea1e142124e598caa19642684e5788be37b272ac48b07e2112424f474d8e9e1d32729c2a3023d39463fd87778f8e1dda727c68b0d85393631b86a89a7712241578d3a9c971adc6fb84989c9314643354e418916050c72042b382120aca723c3d70929391628485349c870f6461d4e4181de0af469745298a4614a471fc68d0d5138f620f83369c77194c33d4e398d0a37b271bc3ef093d14a629484d10ace1a3c3534d3b8d0a34ec6964e3587b2125a719c49901c21e8409687118e9e1c42718c4730d511cd63ee87349c5f03e4716c7991c571f7437f4e298abe3492713c6510c9a13426eac7f51ba934ee69d8dec9c4b03540124dc39b8604b2711c7ed0fd61a7a6f4c7430e961fd43cf87090f3a04b422984989b7f0aac6f48df08f9f36fc3f946158c2a1cec3ea87ce9c4316bc1d54e1f891e0aec09c84730d85387624782bb1a5d380670087089c371a4c34884d09bf7101434886068e1f1c3c6fd82d29c33100420c4c7786061052637cc77059e31ba70bc4010829385615186a89c271e7c3ce4e1184fe19ea69fcd3f01f1019e24782c30b621b1a032c0650012019a707c48f05861b0a6e7c5291b9d1a0628184e50d01383628982670cfd382e2db85bb09a1382630f862f09a138162d886c08c37193c247861b0c4e1a2c7024e0785060b92702c6c11c07168c2d484d09bff121c6ff4e018fea1e526eac4871ba90ace24882b301de04e26ffc4990f2a1fd46eac7090fe637526ecc3fd1bb137f63ce8dfb8f3e1d2a6edc44d0a5e19fa3becddb0ef9128e245844b094537e63428d311bda37de3ca8df58fea1fca6f9c5770d5537c6243864b05561ada6f7c7951a6137b6243864b055e1ada251c147094537ae35b8de98fe61fd43a182d09bcf122c2514de586460d6a6f1c7ed0fd51d763be87ed0eb937861fe84111bbf357c6984ddd890e1a146de86b70fd6376e3f687f69bb3104407c8dd78efa1fb437e4dd5825a108c35b4dd38a061b026e8c69d093235666ac87ea9b9f193c247852309a21a4c2d186c09b9b025c05d462d880218b42a684d09b97186c31384d09b931e7c3874dc78cce37163ce879f0fc1370e1688dc18e1236fe3fa87429b7b1a1434e458d891616326ddc64f0c62111c33d4db9888a105a6dbc303082d143e13c80fc8a1b143c28684409b6b196c3614db38fc236c63cf87029b5f1b8c3894dad89ca14ca6d5c03d004936a62a58073035206626d3c44d08810e162a383848f7b150c0c7449d885610b424e473d8f7a1cf20c7c06f031d0c061768379060136960a5818c9b471c8c38947578f261d5a0aec14b02b90e161c284748acb15042b24da18a0a13423dac5c50f69367e39d828e9b3b0bb420582fe8e2b150c69346d18da21c526cdc4450881366627385348d03177429a46798cf210b434047ad8faa1eb26c5c14f0596362a0c5c14f03151b2e365800694ff0534124820c8fa713c42c347d185e611d2396c7d50f610c5e177838d062d1c1617684df08160c02371c7e50e591b6607e86198dc61c12068c61901a21b643e947b58a7e13ec2b084b10f5e1f943d146d18da21cec144405b80b611023aac2ef062d1b563aa87bd0fa11b3606085fd02a21d443aa86cd0daa1cb43e8820f04e6185a0c8c541029e064236ec6dd0f690646036837914fe064238ec6d10e39365e39587ab89621b743d5418d8a8206326cac5851b27151c2a484749b1f363c3964d918182082a6c7c6cd1b1b1ce414447318daa1cc26c5c06d0512062c391873882c7054c0b14d898e461b926c3c2ef008e13dc18946f985de011c27b83148db31b6437c47238fca1c8a6c2c42f04c5360e6b081229b0315946bfc07f0f661ba63c986e89afb111420c4d7b8dce35e63ea87529aef01b403f4d7582a6011c27b81629ae71f5438a4d7189ba00bc0ae4d6f8dca01fa3d3c6d10f4e12c253fc5630d4b1c8c3f287ae8b1b110c250458b8b1612d42c641b18d4a06c42c34a578fea1c224a2c945012e29fa496c92d14ae296c1de8a5c94af0f541e48a56925b0f6c1e783c314d524ae14f815f01ae090a370c60309ce18ea24ec48b093a1b0423783aa8a7714ec496851b12551b7e3ef87e10dbe1b843b08703066e108407d4d6d8f8e1d826b5c21d0432049229dc51d0a3e251229cc53b096614e26b4c48b0802110c2204c0982f205c46044d678916112c2514d6589160f841b183ac9ac7042409b4347891a353a19dc347067611022a7c10f027e0d76088802486af0d7421583568a9b153c2a684749ac3042c08680249abf1e5c6aec7ed0ef9356e08880769ab31fb43cb437d86c20df26abc36b076535561618a04883b108c20e86b69aa71234191836307be0eb26a8c48b07ca353e19183b09a9b122c1f5849e9a970d8c1c74d49981e351e6108d4582f6309a6a1c48901c209e40988d4181fa34fe38487f50df534f635b8d3b8e1e1e7c3fe4d398a821582087c0e9021e04fa2bec57d09a134de2b6857f09a134d613986669a670aa46964d31890611dc24c4d2f821204e2696c0e7025934ae24183dd093534a623c848307a61252693c14f0319) (q (ReplayFast.packedGroup 6 0x3c062d983ae9dff11dc3078efd9a62357e6af840c8eff295c095476d8eda1dfa77dc40f1aba1e5c24b4e79863639e277cc0e900493bde32086850d6d3bd62af85d69de7084c0644ef189e60c4a36fc6df0cd53bbe732840c9cbf183c23f84111bb235742118e5e9ddb0d841cf4edd88ba0e7a76dc1050d9d38d624b8d5f0821388620d8d87048537a634586c49b5f1b5c3c5420f9b5e083a6f0cdd701ed1f9e3048d3486631e1c19887e705ea182420d4d918c1e34d26b8c0fd0feb38ac3f247ed9b8a126a3f3c5190cd91f963cc849a86633aec3c385190662107c33547dd8d161b02310c6210d811f561b0839c863b01a418e87d48fb713a418747d58d9e1b9a3e6c32306a51f1e1378eda8f7f00dc01d84168f6f015422047a98abe176a3d2c0eb004918b630e862c8f47121476e479f890637a22a7c4910a9d1e4e23b8de08f230f9c710474f890638d20c7c14d031d0c0626d83008363151c0d8415182a236420c6c14f0319052e0a58d70825f1224097449b8906126a107c151041d08360a8820c84230544108420b82a2082a0b3c14d02cd064e0a7819285fb0bb417e42ff85da0bfa1cfc485073d10461fe8410881b0ff420646b7890e1ada095c489025504c624481308d73121c35c46b5890e1ad235ec4870d790e9624283a4874712141d1439d890a0e721d0c48507411c863a787208e0f1e7c38346f58f3e1bd23b1c79f0ec51b3e3ea86ce8f131f9c3c4476d8f8e1db2379c7c70de51c7e3e3871e8eb71f743ad47878fba1f6a3b4c7ed0f0d1d063f687688bff1fd42ff44618fea1182190c74106411e3e3a087be8eb31d043ac41078f26041a258c7e509611b2e3f286ca8f1b1f943db45ff8f9a17fa258c7a309611e2e3d484b08f131e9425844618f1e11823c3c79108c110963c584248eb71e2421247078f1a109236dc78708490c863ad8320820f1c1c08340078db6001a369c6d3000d1b3e36780069c8f120c7234eeb81ce04b6244812c892f120c24b4c77888a31da35dc4870d7534d63228d349a6712246994633891e18ca75bc3e71d6d3a363458e8c9c3b050470e4db9880236e2382c0310e091ef60a787bc9ac712446b14d57891a355a187c2ef061d0c5617783148c0f101430340c9880e03220b7c15502dd129624584a4893f122c24f441b8802106a20bc401082d0db6179836c86230bbc188431385de0c4a1d6c48d0759129e24584a6865b0bc4196419982ae06621d7c48d075d0eae24683aa876312341d843b3891a0eca364c48f0d911b0624786c08d8b123c362421782b2085a09ec491027934be2488d2e826f124409b4139892204e209dc49102751b0e24786c28d8f123c36344a188921282159c14105653ba63458e849cdb0ad47364dfb8caa37ea6d4c1571b5135362248d4c821f12440874ee7860e0e42738c6411ce13b9634986910b52373c70486789dc70424770c0ef057a04fe248813e8a5318ac15185290cf11066223840101b6106276fc55f18813b76095845d073d106631884189db7038c24ac48301fa38b424a4ed99daa34c276bc36307253b5636c87a08a4718ac15185230d5238dc75e4ed39cb6199a768c03500bd374e273863b097e14ca319c6591ba5188631986211c053b2671b8ea30d553aae3118e02866b147c19a4e698802036c7344ea38ace396271bc5710c6a1aba3cec48d064611023a9c3410881128624583eb09411cb639687528ebf3a8c3af476f8f3e1dba3c0c7810fdd1d862458e368e0713ac29a46ff83f602f224cc67b0cfe187c6e74415890612643ce87990f3e1f743f086ff1d550cd6200827b1d92108c20f80fd0e021c0c3e3879f0ec21f8419a866d05ea182420a4ecf8f8e107c3b083369d5709ec28f8eaa9d9b120c24c4ecb84ba1a72764c40104f6147c763866b08421f7c3f087c70f3e1d84381833501fe0bd406584169d8f09ec28f8ec581fa36cc3354ec3891203840964ec19c5603f23e7c7cf05a93afe0658e189d7b1a3c34684d09d771f743af4eb99c5a03fa755ceab01f93ade2d98d4e9d6b1a2c7024eb38d160b0c7464eb18cd61f5c3f9c7f5090e1fcc35b4e05891e3812397c7d50e5d3abe6e2866a9c23194c3158e1084e309c4322866a9d5b12447564db589220b046da4ead858604e26a7c4910152353a207c3fd081d37062448dc09d57108c3354ea98a8a3962753c31b066d3a962ed87db1d471f743e14ea18c9e269274fc1f905a939fe327867a8e130ab432082770912038473f87088daf001c3c986d69c6712247194e9d89ca134274dc0e101f134b624482af1a5938861918e209d3335b43804e8b8cd6165c74587de8f031e7c3c04e978a72323237bc74f0ded3a5671586f08ee31fd43b84e93806e017a746c48f1d193a46715874698ef100463b4db7880236da747c74d05ad3a362d886c49d1717643e2c7c70f893a26217843f0cf5148e32885230ced3a1e28d866a9d0b123c32786c29d0732141658c809d031d0c16a4e7f8fea39f637d80fc9b870f9c1a347eb8912370a12ec25d0fd534f62438d3c9cf739943334deb890e37aa712c0dd1c4939e628c83369cef080c1714e7586c611d2725c48308f61a1472547098e121fcc096845f0d6d39ce07c8e719b66199a12ec7ed0fb1096e12d843f04b939be71e86649a7b34f40964e6d8cb6393e2478e4e9cd7) (ReplayFast.packedGroup 6 0x3f1e15c85bf0d8d3e563298e7f056a3e2e33f86c30d8e18bc696c5031c35269628c8f289077140c27384d0863b14740fd89a5066e02ec18e80bc90531e544a7873f9bea295c69689748a2b1cfc37489a48643099c7e9400792c6001c4b6844d12e225ac0a0832111e1001e003896c86cb1fe4696400792c60d944148fc712c61454003896a9073190433340079a561e5c6ae83fd08ee104420680cf019a0bb441c829d028218ac4b888f11a561e643c387a10dee1e541ee8483065e25d407080cb14ae19044168006907334ac3cd87c507ba0a7441c89711a561e643c38d6e8a2b25ac4b1829d07ba1824695879b0f8a20e44b8832112c60504478432188ee0f7441d40078f0a199428a8fd90126025c04a8321000d20ee0708ea0907319e47ca86ae90533f1c414883f107a3f7a414cfdd105220ae41d88391fbd20a614e868b0d56155469887990f361e1c3e283dd1f1639b44b88d35105220ac7efc2b91d533f2c14e868b0d5613b47278ea90d893e2e7c58f9e9fbb18247e5c68b053a1aa27e3c96d04ce3f1c13e8fca9fb715142684fd79b8a34d27e5c26708ee0f747e94f8f85721b0a1b2c36512d53a8613d849486cb0d944b949a38f161d5c17e436586ca25b22aec00b0ab9211e6b7827b108b1f846d880fc8abb020c6c1436586ca11fc4b189a31a620f743cb87990f421e6c6ae87870dee1f14422840d082200c42ae88471ade3f524d0c6850c821a6c33285c50d69211e23f8d310f2e357420880cd081a00c417680e11a621e8437b87971bc61d043ca8a5707ba11fc4d08ed88abb0cbc329867f0aba3e2a422c9a30c12183c4228e3b1fa92116698879b0f8a1e8437b87991c560f744d182951fb6183c422884701c218242e181fb017603dc0488093012e025406580cf019a102c367899104861b9c6a98d75134a162c7ef4d6f84f633d628d866c8abb157c2ae82fd0eb21bac4d2c1fb017602f4034807e934303840fd827b017602f44228093012a3f5c3658d6e92b3025c7c783a086cb258c4d18fdd12b2050447d8fe106ca3c7c4d0436592c6050447d8fe1107a20fc19789a50cfe19ec2938e0904de30bc5c78b8d19ea0d3c1a483d506ca261a67accf51fc2038c75049a58c9e269471c8fcb0fed3a861978c2f01fa0d3c37e867f1f963a827f0c0e30c12183c4d0867b0c9e26941378e391e4b3c9407e4fdf8abe346a7eec3dd08fe258c7e9826f129d3f6e30486791f161a64682834f18693f6605b812b00f204040914fd78abe1a8434d845f08b604ac1c0828900d202543694fd5828223fa7e9c4950f8e03847e8c14111dd3f3e04b80b69f9b025c0954fcb8d0a378c6ae847f081a104434e869b00620a242af855d0e760e166bc82fc86cb0d941c8838f022a0e127e4c2b105c5268e13389a3132a3f1e69581410f3223e47158fc581c203f24d1cfc504ce09f47e387e11346384c3078d311e3e25627e3c26704fa146c33682710c1e257a7e2c267050626844cc814111fe3f0e0708ed89347257c4d18fc181c63b622dcc15d0eb21c6a2dac5b90b6a1342088c111013e04da7dfc0971e111db6206876d07051dbe3b787fc9ccb399433247078e0e1f827dec2f507293eee19580a71ac93ee63d3873a9f6f13cc1874fb59ac20094041811c9f673dec0914f6986460eaa751c55f1ed20dea2b8c5711d453ec61b084609f5f01041884fad88e20e4a7d5c4f306293ea623b83cb05ee3bea7d3c31509de0e4a7d2c13f1f47027405180249f43358408f4f5586363d526a5c3e31a95186e30d86a69f3f193c33f44998c9e1262700ce01092d3e763458f9b8c9e1b027ccc36307653e5e27b87549f2b15547c54f938b2e3e461d183a108423e3e22e812a9f1b0c8c1fb4f8b8a2607ec2ed4f899bea1dc434285970d6a107c1d14dcb8b7616dc6e54f878a8a16227c2c43b07653e0e16081389f0339ec2084f7f9c5e125a7bec58f0d693dee02083129ef338ac7904f77814a358a78ac3e71e293dd61f88449094d3dce0848f7181de0af409c4f6f8636025c7b68f209bc337842084f6d9d760cda7b5c3811ed3116c34d46d38e7a1b4a7b3cec11e413c6e304841b05ea0ce478d83329ecb108407e4f6388de0e527b0c03b00c13d7e32d82c10d91383e3458e0e9ebb18ac33c4f5b809e01827acc6851e9b19047a64f5781c23d5604b87a29ea71b0c36082a70b1e04c41d08f518eee1c327a7c4230ccd3d362cb86b49e9700ec01a83969e9315dc1518df31c6e3d1e2378393071e010418a4dd79bae03fa7a2c657042a181a7a1c45b0d693d0622f86b69e7f1bec72bca571bea34b672b8d2c9e7b110c7344f3b8d163ce632d82bf0d853cde221849e9e6b13442d2c3690b4a0eaa799c77707413cc67838d169e5f1a14796c6410d693cae6f68e5b1a691b6e1fe835b06ae0c6417a86db1aba1032794cf0d1b6609c2793c03700c13c9630c87fe9e4700d41c84ef38b7e0eba3aec3390eba1032075c0eb1de53c3e0418f0e9e431c2c3ba87a29e3f3c346d98d349e3b157434d4dc9855e37246f64f1b8842198c07e4f199cb21b0278bc6410d6d3afe3048ebe9e2b0c8c1d64f13888a39a2788c2a30d593c3e1b383909e1b038c13980fc9e1719047254f0986360e7a783c03b062139be28c8e6e8f4b03c43d24dc98ffa37240984f058896127a781c7951d99))) (q (q (ReplayFast.packedGroup 6 0x572838c1af04620b8a430c85f20d62182837c6f70f4141b61f0849e996b32d41258c9ea0d7146c7578ecca0d3003c0088e58a0cf110c6f350658282188282fc2b720bd418e1d09061889e125a82fc141053a0b9a82ec6c50d8e196470d505b88f20f4424b409f814a027c012505987b2126c786ce2d1e19415e3cc8d28a0ab010c0238416a0a7039c32282af1fdb3fb447bc8f71d99414672c84d10b761b022b8c6ab0ae21aa222dc7871c56116a3f6c3d70fda39226dbc44518ee36dc30480cb1fd1413e3e285d6a00340043cb44558e1a1ddc385848908a93afe28c80fd1d320ce222ac09706361d6c22a839e88b73afc69a439d88b60e72826c13d08e210f41d94ebf9d7e03e23b7c3610b2e0e043b786b49fd319147f4504b8196411a824cd370d55396e3338e5b0d69411e2d886c70d8a10b432c84171c3213cc70d504586d60092821c4451b6d03260648024a08300f402084168c43042409045718d1615c4310435da06604f409d80ed06b940fe72c86c692ff0f544bf503d9c3639763618e5d0d8940ee1ec8494a0730f9c2d785f8a06f10bc21e8358a06b05048184f7f88ee3dfa350c66704ba1a82819c0e91a5d40c614e902f8212047a6e3cdc71d9915f62a2857ca05b160c35543a987520fda7bfc3d31efd40ae1dc902986c20e82813c6091ce540962bc86aaa04711bc3624ef981da3be270fcde7085a10bc70f47078e0e19aa810c58f0d8139ee3078e7aa03f16c42f944259ada109280ec5191919406e054813a990f0bdc6434e7b9cf6103280cc58f202f0ae4363476d88fa0bdc3b64eeb85720b9a69fc0e71a7e3baa80ac6451f01404e2178de6a02315e40e1500f818603ca806c5790375402e0708d3f1d8540260228754a00f11447664df79bee125a802c5070a0a1102801c477082140063a083809fff0f7c1c84ffd8aee15e40474ffb9c5e34a27fcc0e301f12f363208f80978f2f1c34c8bcc9fef0bdc20747818f0236f2769c6851da61ada7fac6671b8a125a7f9c7871c5619ac21180f89fe301bc0c54fef87d212927f6c45308a234f27f5c09718ad3e06307847f1f013fa60718e729fcf0fbc2524fe58892379a34ecde30d3a0a1c08f4fd587ba125a7e9c79f05a1036618480d91b713f461d8842b093d3d1e72a83ef0aee3d1c6f94f958502194c6ed4efd84f603fa772ce2b0f3234c2768c60f0ccd3aae226852f06a537e632786c31dca1b1a4d4c00b00c126761408e3a9337163c362499780ea00924cac0a9076525fe2af8380896312c43a847d38a961f4a003c963028e001a190c3e90b6617e217cc65b0e7d001e003896306420be2415c2970c560b8c414c82b0d5d0c86190829d12de1ea613e882886430c844b6896b02821ea4478497984f603f24afc6090f0e34d24abcd3111ef395c3ca483f87c60eba41ec0531da120ae2f5867886433f2c14e868b0d5613b4190883f133e20f42b88eab0d810c864158fdf05720c8236dc5711c061b02190c29d0d161aac36283210db6178417146db8d161b1419085af053a37cc23b814104ce1b6c47a88f7077a3f4a36dc68b0d8a0a7435583210bba177c6f98e4f0c7a10ec216847709063f2c276860901c2255c7ee897906a61b6c01d875492af3f2c30487970f3235743c38971081a19a417a851f06a62592190c84110863aa217cc2f9064225b44b589731a621e643c389710c1e25d4480c64111f309ec333432185f2258c003832112c6196c15a896f0e7f16c4363432182820c8447d88f912023f5418e8fd0864325b44b580e11db209ec137895c863b36446e28d3085f3258c003831d05f21cfc190495585ea0e4247ec2811053080c7e4473f850225bc10182b11fc514563d086f701750c864b181411fca14544b68963028211dc4bf88290e9d0be64b180070642194c14082f88643258c0a088f1063a0c8428ac99b132a255c4ce864b055e392a190c31d12da1134003896308ee14542978321076a0a0c6ed8679087618241a982f51df90c86297896308ee11341908fdd1bb619e43ca87970f4210ec3048d5d1bc61bdc20682f506a60f9c1f6873f12be25844aa89530d0a025c34d8379016d14564d589a91bf2256a18ec9630282001c327831d05020ad43638515132e16c447e49978c9e1b1c7ca85b1132d3e5632786c30d221b1c7f38f9512f30f641e389789f2b3e547ee4fe7907e267c41e8e031b9e18bc33c4f9581c21b1c7ca879492f325ec2d789789f2b1dc452b896512de3d542d789688a2b193c140844d1bb621044218f94863b258c0a08007063a14547f2c8fb11f23f44479847707b21f1a28ac51512d53f8e14a82e29fbb11dc24b45159fba14527f0c5af07553f764b283d912d914564b1864f12ca25b4698879514ae1dc47ee431d8c9e0a0c17ccddb12dd001e4b1814712da25ac4b18007063a0a7434b8d310f321e841ee8ebb0dee2594032851d186a0ce414882f905ee14527efc2b91dd10c7618e896c9f2b0a047ca49818c1e3c7a18ec963000e25ac0a085c31a621e643d0879b1d761bdc3e283dd063a23cc032851d03f630ec19c85db017a0fec1fc82f50aaa01e41b18394863b34c43cd87c50f421bdc3cc8e2b1d76038407b80cf019a25cc4b283dd106220b428e81fb06391ea64148d30863b1ea418e497f91e625444bf8df913013f760708f5512d2) (ReplayFast.packedGroup 6 0xba25a3c69508e92c963548473023d1c5e38b88d890c321845928c0918292cfe0ff8fc8967b108c0964b358d16123c598c2f30806042423a4b2f88f20ee41b090011fb92cae2bc82a10d5d2c964308c2696430bbc1788eaa9637111c20b4b1781de098a588c27901f11d7e1e08ea70ebe176a587ccbb0b0a151c3604b0b87aa3bd23e6c3e70f992c0628985f28827104c18a4aed8896193c7c58e7e95a3114422f8e32862f01042778316958f29241e78a428b5b16b42d384d0956f154c2684ab38292047a001c03f00052ac627586d1807e058a334c5fd042110a6214815c89af13ac233c03902c510e6156891888531c4c3718210849708a412f41a9961606a40ff8e8c835306a455841f1832e06540b68e5b02dd063639c8723031906a60d48b7083d7065401241a9849641e4214827d053e06a483881eb168e135c8278cd083d741e4214827d0496119414f86a920fa2c2c16d8ba6835306a4214904f20f106a621c824b0cd205e40f881a9163607ac59f41f1853e2c5c59e81eb82be41da0d4c439049641e4214827d053e119c65e81a903d607c4029850b8a1605ba0d4c465034606a459586ad20f62c92233c24b087219a40bc86d108ce2c3c55981db15a1119e2148467053e3312368c29f0372057c83b8ab71b162cc2334d079085209f414f8b21172e2e8c33481a5036e2b1a334c465177e1ab483e4439a0f210a413e8438849741e4214827d053e08c41258b5f178e2c5c8389072849710a4118907904fa092c26bcb2f087305c40bf8b5120e22f02125c4290466087c118860920f20a0c13e8267058e2d645768b01091e124421c851320e22cd412589bb137e241432080e101fa36cc3344439962200bc5b384d70da20572214c43908522e3c83f867e958f2b1c5a9507fa0fe41e484282b10a1205bc0298ab0a0ff41fc5b85085a0f2420e14f82e299a3069466881eca0f71a6483e4b8fa0f62e3a840c34f00c52b1e6c58ac6a0f709ec83d826f137541fe5c7817716a141f62478491137a28f41578924a0f70a7c7e490799d1a2c2a0b6c4c102da009283bc05300bd41d6284816ea0e705fc5cb4ea98102009238ec48f09223aa438e8d0f13e91c7675489ac82cf1c94280804d809a1c740b34da38f7a368c0ae419189b60642838c50900a605ba762c5410325083e2fe80c1041e05725b0c0e11d891a9635287bc96032d8416d8b00a0d314fc2b14bc7962e2d7c0b88b3c977f2eec34c8bbe968f2f1c5d04b0fa0d241c4587817f168d41c60bc8171164141a65888b6702ea2cd2827c2db16152b460568ad09d5312447548fcf855a0aac4824ea9891e26fc24784910552249a746c48b0922052272dc01909a1343e157891499ff091c1064ced80de064a65ec48d092232f266fc54303253356029802499a3140c246848f0a8a17742e04ccd8ade1342664c697052133161178122997b01c465e4cc3878e126a65ec04f015532ee2a28584997301447934cb5888e18a470b45ab8b560ca41d5457386c60f8c2b9830b071d32ce1a484e900760c52656c3bd1f9d32ae27284ed0ced1ed626987b4994f02340914ca38bfa29fa608c03b09d20d24189492d8c82396a000c29d0002216242bc21704810006608868b053a1aa442b8ea91c9e008c00086590caa10ec2168ee91cda085c6078e8d0d8a131c25c80190b1241c40b788b305de004400c805f06b20fec2df892d198632ac0ba8cec993f1a2c14e8e4c9823160c6084c95992a126a64cc7c50f353256827879a9823215c4198ea8981f051c6f34857853a393c32c868b0d8a3ba442b88b30d55215e0008c0f10ae054c0aa815902fe05e464c4857800205640a98857194607fc4174857801e05540ac801700be215a607c15902a605546568cc5105e05c40ff8cd4980313bc27986ae90c321840bf8179180121866028175181d215e6158175182115f612180c5818a085a000c29d0d161b1400088610a8a393442b85e11c9e196432a857d0b1218d43544c45909e214c72c48b38bba36b22bec82f106615f2430c29d10b31a2c3554857858e001c173471791b61464459428b8072000e278816280030a7472786590caa18f43458ee91cda1aac35485830af218dc8388dad0002055c0cf8d3705ce0b8c13380030516092c38b817502f2329a38bccdf02e232ca145c85910ae11f4430814710b5000e7368e4f0caa196414e868b0d5641dc77485791b5a1aa4838857f0b0618dc362854520d21d5434b82c7000633346648c9d0066138c839828a80071a2c14e86a90d5600040cf82e30466393c32c8655035239b483b90710d2e0b1c64f80030e2e1cf41488cca8007135c0ae802f005605fc62240019cda393c32a8659053a1a2c35590771dd215e46d686a920e215fc2c186370d8a151483487550d2e0b1c0008003197a32e464a90751975000e355907b19a1000614e8e6d1c9e195432c868b0d5641dc77485791b5a1aa4838857f0b0618dc362854520d21d5434b82c7000641ec0008cff1965000634b8d0f000232d483c4d0fa0f63402001c0031996327c000c4d70001000e6668cc90006327267fccff1a1e000e27180018516000c39d87391ae61c8c0ae8001032541ee1259079909e214c69b507782aa05bc00c8d36800712b4254828b0e7635cc397815d0006084283ac28b09ae00cc839c73b1ae6)) (q (ReplayFast.packedGroup 6 0x3f8e12e866680e701cc0474f1981b626d2595cd2901961e64715827b1d351b6e07482950f5226da11dc23b123e2cac11d86db01d138f66be90a298bf13b431d46db98be0a54517888110fe38dc71e8fcb0d161b6a71ec0e71462425c1b2c70b06c91cd613986450f0e1cd469a824d0c12082411f485f8b5e217a71cc32b0765317e71e8a311c721a1479587f90c12183c3c38a2104e235f462f4e3d857221fc4409047130228826c3cd7d083608246c382409c430b6c6404b2b84762cac48f4c5f8a3e27f2595c23b01d22cac62f829504fa388407089fd146219047634c5f938e03841e7827b01fa1c046b6851f1c7a3b1a595c23b01d23f8c4db80e104f60a5413e8e21145e3c4c5108f190c12090c62f8b2b1ae93f8e11d80e904f63f8c304860f1afa28827f1c9b7052a09f471080e11e3328c4738ce7112f1388683e820512d92efe6ab83b1100b029c012423b900a08ea42fc791207211bc1b4852b1e312016071909a882b2efc39f423b81d2427411d8805082a0dbc14a827d1c42182431c862510be3f8a83ec2b505c53f8e493880b101a0ad47f1441588f21054484423b900a36e46be86250c7218242228ba3052a241411d892710bf11e442f8ecc9fc7196c70186c69d5315ac2684d85885a36124e4c10b01d508ee13e82b5047523e615c873e84770b8c1028d75047605647018bbf0d8d2016402827d052a23e4158820305c1240615882e091f3001c158820504fa3f8a42fc7990f0e240217cc2b505f120161e98ea908f2125c3cc8e2b10be272423c8805052a23e4153903184060b9a7fbc7991c564292402c479092e1e647158787052a2014307866704ce3fa615c82e490bf217c754c4232135217e23c8ecd0f3238ac42f89c9a14a243242fc85f137a11e476687990f0e09ec33386091656001a47ccecd0f2a37d4482907d137d20168528295100a20244888fcb0d1638dc36dc6230db61aaa46bc3e71fed217e23c860f1d9a1e643c388f881d3427c4f780e911ae3aa442f89c901b63fa2754c85f13923aa27fdc64113b93fa682c8a5e9eff0a5408f49c985663fa40658fa91efe27227f4c2b3028240c47f49059056605048188fe9063a29927f4c40908f242c430789da81d303a446bc8d711b2050414a885f01ae419415b80c290bf0a540a0902e81d3217c0748ea9019609cc0718ffa9d530acc06d89d681d3217c0748609056635f442e89d690bf217c75480cb1eff09cc0718f7e9d530acc4dc40c38212030c697485f81d2183c15981412062276c42ec47901db0f4c3e340e981d203b2061c13b00e2030a076c2b30282042414a811f0196036c4eb82731fd103a623c80e9206a032c2088d5d0f2e34a2074c2b301d2276c8598d3481d311e415981411d9a1e5c6ae8e6b019642e407680e908f23b343cc8787052a049469a885d10be256c83f8ea8a1731e643c387951bea0acc0a08d2f1c3a0a9c77b8d3513b93e361ac8f8d06ad42de69b8962a16b0a7c4b150b38fc2384c694500989de4022858c9d71abe2722857c2f71a2d1da6029806286e3378c6ae84810c1e10341b887689abf0f2c17b8d5f092d371e3208dc6a15b111429d50ab875e0ecc19183faa15307fc17150a7a14e38621b8c3710d35429e2228e20a14b03844bc50a39b0e106a850c1530475427e4908a2b213b038484dcd2921331e6484bce2b12f1425607080cb1fb1257e4af8fcaa127414c4dc507d95a21ada810ce9b1f9f38b47664fa1a0fe0a7c7d04faf8f8a1d227c1c60f1f050c467d7907d0621379615489be8e3f3f3c493463f88920f946f245a18e8e1d243c387c50cce175c31e9020830f0f54070851b108e25e45b086fb0e02107c321863f14ae1dc438f87c51eae06140c385db0bb20534270855f0ab2168444b87890f7142461b0809702563d441cf508f9d4a19aa844ca571bea4222846c0e1055a3bdc3fc90519c56143a3f5c2ad0fd6117c6f5473781c21cdc6d8850e9bdb0a7c34586ab1c2a15b42bf862320a134fe07180f91a7e1bec22f8df51bd9422e32082ad05aa37043a1845f0fe5422615690879e2e117c7614b9788862e5a842c2790cd5097612e869aa0ff021c14f907d81ae049283dc10d01020482839c2f108061102827cce50bd2339a67ec4b5097a14da1b5c10d06d601da679c15902aa098262fccfd18be102c6795045809e400601a806295b32b6456b84408ed30ff423e87689d1719047454ff78b663da27c5c6410b2e1aec72890289f0711f428c82f71ddf3bbc3364603848608ec30182169aaf02846ab4efb904a209c0124e0f9bce10b47074dab8546394c0698dab02413bd606d811e9d57120417b8e7a9d1b110c72dc0db1c31391e2438df50f0a115c78b4e3588fa3fda061c0ed01860092622c65b188937260738dc882db05540b64d0f8556343a415c4771c6917fe141882a87ff0ffc2ff4e1f852e2d9a209c4f30825366e3428df09167140c4594d8b889639fa668c0ef1f051e462478790860300b41804cc588ee3bea65ec443082d31be0a28e1e984f165c1ce86b898130ec41d7832b20892f1e72383d70f362f063e285da977f196432a8e1b1c061b125d3c4011b352e8e1778b9781b6105a5c7cc6f05920b2c6354b71857200025b3c62b0d5d2d7e03c81248fef1fdc5accde30d351dbe1dd876e96a7110c70b4b518526) (ReplayFast.packedGroup 6 0x30963048f1f04f20384177836f1de20024005800f007630947018e0b1f95380e4d790bd13713096093849d015630944d9809717c930967018fca96b33a34304844304f2423485f8b5906de09e47468b97088642343048f1f137e42fc06c80db1392227417786250c720fc42d68bbf143e0ef43b9855512ea08042fa81f7182230925dfc323177d42fe19a8a0496b328dc79b855f0ebb0f541f28773143d16d64f980e10b6a2d643ae8e5513d627bc7f1c60f108d3b3e04880b88ebb120407089eb13ca183c1e782f7081a1d743bd851914ae1dc44f78f55093a27a2738c0fd16c23b3c380449d8b5e0fa47f7849d093d2d664f5860f04f639c22dac27b172e3a3431286390c12036c7f18963053e16d472a89ef0abe0f543b98b5913d116d643182ef06de3dec4f28123079e11cc78f90a3135a16d4848c65b0d813f8e74686091ce3038473889f496b3110c3bfc3e5093d1dce24080e1012e1dcc20f8fe30cce117c3bf87d68ee7025c1b0848121220e7c22f8b590ee542f628c80fd1b6619b2851c0e113ca27a404b831b1ecd3f2e32d82bf0d8d361e34289f49443191413686668e6f361c39b82a3214609e40708fcb12da288481c8a2b03fa42ee16a90a7a0a21d1a764c2a31d91361e39b90a31e762882559c6ad1e8a34da510c70914611cde51790a304f22acc7e580e106de427c85c89b70c8a3c7c39b86090c1e09346c38a209c47036c8534ab3a14609e40d48127213e42e43848a31057e196c361847315651d163a2845f1c45427e06580db213e28ba85cc29f12d93b267648eb4a16711c409150b18c6a188c70550a78c723862851c1a913d9427e72f8a20a13b0ab484386fb0a1d421e52b8df5210d40e634590249ff7043423a4fe993da0ab45184fcb855226da7d9c47302452cae3d28b2a8a1b14340b74f97897213042994f8f88da11022a3c4b30a8d2d1e26584c705e62d1a7a0c4b9098214c2795c3590bd20d526d6c1ad156106a66d681a89e53011c7cb4e3d8bbe1b026d6c1471bce112469f4cf998020c3a67bce950175336e33387d714ae37d47a08ec2835306a45b8827b058e049c36d8a310c82146c5b04cbd8a262d8263cc34f0a7115f62be823c896b12d425b8694835306a45174c3d883635f483e8fb29783106c6be812520fa3dea5d3c4431c323bc465e4313868a1efc1894b2b864e2e9a227c54b03310e0e0a9815703710dfe1bf844f0705275e31b86ae920328c415789b68fef10b421782608477146c79441a9835208ec2af851b01c225e438083d503f62f0236fc16904c918062ed87c50e01151e25e85848477032c16381270476051c06d854704ce1fdc300860f04fa275c32284a51fca0ed452f851f0dbd1fde16381271f95180616381270476051c3008c928a8f036c16381270476051c2a3829910ae30f4300827b0fed215e10282e88a8f151c4b747f7858e049c11d814718f1180616381270476051c14a82331fd2036c1198295058e049c11d8147019618044b7827b0fee07fc48047f799ee3e0451146018466151e14a82c7024e08ec0a38b2a898b180434a41a999b6151c0d4836f0d2e40e40a38295024a047c08587f704fa157c6d68cf9098a06dc42b4dad8d2e162c67cc147191d322e027805e8fef051c14a811f021a04941b78243007e322c17443718d0a1fda0d4ccdb028e06a467c8267052a047c080847304fa0dc46f3842d1f1d34860a9824086e340e461e837099f3151c66d81a9028e40e413d8c3d18f1322e0d6808e987b183c511454799b6051c0d490390d2e0dbc32f860918be0a5408f810108e630f413e8dd30a8e157c0a3851b1915151e133814706e2379c2168eeb05b21b0a1b8c4890a8e33dc33387d906e2275c7958a8499ef19147fd4c3d99b6197c0d4869706de40e462f8cf71ba633e40a38295024a157c08f810d06de07fc04780350a3630f2368c4f5035a1b4267cccf7207207fc4b74cf7828e0a541744cdb83520b1c09386db19ee348466d82df1b5a07ec6744cdb9a420b1c09386db0abe40e434b836f052a336c1218cf9035e162a66dc295048633e434b865f09e2161465d84bd19b5348669081a920720b1c09386db0cbe0dbc34b8c5f216133de16381270db606a467b8d21192636b6307827d0a363ca44ea4d2184fa427267bc2c7024e1b6c2af90390d2e0dbc14a90a2833b06740394c5f898a317a0d4c1a91923051c833454981c23f322a3c685146d06a616381270db6157c14a836f207233dc0d4865f04fa42746be851b0a7234820d4c69720fa16142a3854b0a9212f465d858b0802197c0d48dad08ea38f464882df022a06e2648c125213e324271ec2311c7932466488c730b96323267bc295058e049c36d903906de429c31c8cf72163157c67cc27b19f133ee32d86c699ef1a5c2c58cbb0b0a12f40ff865f19b736b413d8cdb19f6172c67b50a385d2049484f8c8e8fef1fdc77b509f8366162a84ec6091e3e26da83ec4ed09de106a262c4b7098a1612823c1ff05c140e616381270b863f2e11d81471ce73dd469fc06517fd2cae10182e8847708ec36d891f019634a43cc8e2b1df91b6e11d86db1656032c0738d2904e638ba595c6db04e608ec59580cb1ce634fc5184e7384e6039c3228e730c123f2c5174d3f855e34fa595c645019609cc7c080db14411b6e11d8b2b0db5)))) (q (q (q (ReplayFast.packedGroup 6 0x430618d83b70665423602c816e9fa713bc2768e168efb3bdc3be8e6a9f4f11c40904d4181c235040954ea589a218963128f449c6711ec7194ea393620c745044e9788f640826e0c04f0049320e2408ea28e17401c78b47098e121c2a5d3cfa707211c2e5d3870b04da320c4de48878552039c6e0470b910e320c5d382c7137a061c50882a9174e423438587471a660b440808287024202344b94c83910e2e9c51e8ba71d2e0b1c0c38a110942280c32d865f057e1cfc51a851919053a5e153865b174e0b1c0c3873f1422128451a8a030a32197c74b4887974e28bc7528ba7110e09b44de4887974e3b945d389bd01ce1e7c4434ee5855226f2752cba7147a3f4c752827901962e9c5138ee51d353f4e06d8ea59d4a0a1c08f8eed88e63ce2752c279174e03847e9865b1dda11cc752509f87b202f25d3d0a3174e09e40d48a0b213e42dc4b650bfa1323de285bc08d053e04927f9c0cb1fe5428e7fb8f78a13b3de43cc908d9c56038428742d383fa0b4a4adc55f12b5422610884ab02b92e9e8468ba7094234fa81cc287024939ce271815c9cc33a4416b4c93861a1efc81c4ba7974e3d445094c5f8abe183c6478c5f19252e9e7398f51174e39844d889811411398674686091e3e26c25d3c2790cb63d440708a0d10e221cc5d38a090c1e397c06590bd1cc227da5d3c87310e2036c5d38e619cc2259a5d3c0db174e41fc4b35039a0aa0122387c70f025940a670590909f7f0ab432080e121122b44787c7951f7e34f2735c47f1cd51c1e28c831b07fa1c1a06cc30320863c3c06c4c838a72320a185c30b16a52cae1ec849a81b303645958e249f7f114c7664fa1811a04827c1c57b011a0e4a7bcc47b1d993dae2d890909d1f3a3c3f146df8cb61b7a7abc77112b13d4e2df90909ea3124c0d44ef181c204aa776c2a70d853b6e1dc8eec9d930c6c3dd4ebf855e26b26b7c2f71add3a9608f8e4f853e25ca6d9c51b13fd367e3458e149adf11f42064d698d163b226a8c20112d92b5e5c18b5b01622b5a3ddc09706c21eea039c1a300e51cde1529038835306a40c3873699f337b44b147bb82623d443dd477f88921dfa65ec1fd05ad31161de837c977f1d345acc277110f07dc16a43718c1e0dc2422c0cb02451eee1de839e8ee70f3c1b08fbe8c87110c70c463f88920c8c1f283548b6b0f3c05e45a1a0a20d922b3c7411bc63daa2adc6ed0175156618d8f56863f110c8208ba6830f061c2da85670c7e0c7c22485590d16127c35486ab076a182427685550d1609e40fe8f1f0b420b541538e4f0d8a1514622455984f21a5c0708f3d03fa422c514827901c207f4845889b113e07f41ea827901c225e428d88470ab638ac308860b16c215643a386430f4e367c16b431f8ace0c7c34586a90c1209e407090bd1e3e3cec4d7431f8ace09e40708f3d063e07f4845431f940a0c7c514463f8546061a2b3c5671caa0a8c3848a370d163cec35489b90c123c7a2b3c2a31e7a1dcc34586a90d56182431a8f1f0c7e3c7c2b38c451d691dce070909d01c20dbc51b8a0514520f3c17b8cf90a1e345c37d83e914ae1dc47aa8a1e8c7f3cec4dc46018c821faa2dac27b10c6219c0c380e105463cf44f5860113de0f5418f89e5089218fc4fa868b093e385435583e50c4616d44f4463f87aa0384320863f13d2165c04b90290ef21ddc38887fb0256117c35a463f8c82038418f89e508920f5423e832307ca3b0438587f90ed60d944d6863f0ee618243568f450aaa1eec22e837b05ea32f41a947bb90c6219c095809112c635442de8d368ee72114333463f8d0611bc796858f1ed10c7e1ea831e8c0327ac1b78e5513ca33e41e782f721460fa468b45b586c2025c7a98659216d0c7e17b8ebe830f16d413c831f0c021ac431f8a3503fa061a3aec27901c23bc231fc0e11caa1274501875d1ad22872300c31f0b6a038484e8a3c863f16d40708b590c7e2efc6d9831f0c1e288c1ea81fd0abe156e4bc851b0c010c7e18f855f07aa07e428d8ea51add0c7e3848279090203845118887110628641fe8e5f1e3e025c1de8773019a033c4dc855b063e425c3ba431f86c212241cf9029083e13fc18f858f0cce167484887d70f761a0c76d84609cc30a7c224848b1f42047c19380f11f1d36ce5df827901c236cc1f28e610c1e288c2df81fd1ed211bc84889b51de30aa485d4eef8e8e0b52730c0e107ca3c7c2df8f6908de424442389b89b672efc0708db31cc227ec7f189fe9cc3120413c850f0dfa1c046ae87c51cc2183c511855f03fa14642ed4e61a17a39845114db387aa0f3c4ff4bbf8902038472a849d0eba2efc30789fb142a35a604b831b1ef2143a5dfc75d1e3e2efc4d78cdb8cb60afc39f4bbf81c2143c37d86fd14ae1dc46ae8f551cc228523aec3cf077a27e231fcb590e1209e4514860f0c7e28dc2af8f83140a11243ae849e8c7f038431f8a1f012e0ef40fb8cf712f119b637980ba8c7f09e472f80cb0c1e228444e848101c20fa466d8a0508923c7c4df85b313922efc31f87cd0a2619b46d9850e8c7f0bd401d8eef0a2618fa66dc60f0902038417b840d0f0618642874c2584f219041568cda96b30384746860916b2211c7468609172e0bbc06d86390c4a309406c8e551e3e22144dc8e0b057e196c364896f08e6386c14f8325024635a4701c0810f49) (ReplayFast.packedGroup 6 0x169450046958d961b94302c1fb00fe02f22d2d1050f3238ac1ec888b111e289451984c501c243ac06690d9012602543658739051a147403285391865103e16e812709260524089829d058e37cc2bb86af21ca0234003432b9a5628ca186ca3b1466286c1ee8f9285bb21c409384930292044c4aa9112822721c41958a871e0621c41958a8702260b7450d8363024e124c0a482c714ae0c346a983df012228940708ecd02561e5c0808d5d081e001c14a8ca6861b21c418645738532001a195c87102260b7450d900b061b280451980650a72442a16ec097078e126c3ca8a3914763e245194113824e124c0a48871222a0d8c1f1811311ae2a1c7668a0107b20a5478090d88227445480583e306c6049c249814910e228041ec811305ba046c6718c4d072230ec056830d00c2013c62d411390e244548898127092605241958112898b038407b432b891a10042398b4707c609f44e480db1a42048c0418089004a0cac2d284c50d2a181411f41138ae610041b183e30b562774089811507220e4c177856904fa34847525115824e124c0a4887114360f1c24d829521b9444e4dd91119fda28ea69ec0e71a793a8e17a85551d45443e2bd83949bab0ab46ea4b3d825e04c422f841c8b7b16f41d947a38b1e080c2fc439f878e025c3a7831b0f2a0e7c3b887a28fe71fcc3a146bb94ae37d435c86bb08be2cf2886c51d178d442e28e8c3e9c5f38bc69551098a4e19fa883ce2d01ed4416698849b07ba2a02881c2f305de0e52880c6850d3d309e35d841f184d3b0e37d8e2b14ae1e6476150ff85ea2732543c47b08ee2a1a87ec3dd0f8d3b0e76684531d853fb607082af0c963fb269ec64b1a7943ee2238e18a1f314bc1ab46ff81ee032c09180790dfd43ae06780f6a1c709bc07e50dd812e0f1c86c44f389e60e3a86cc0e10f421bdc3cc8e2b0f2a295c8754edd8ee2295c04b8131025e108476e50d581c204c2866c65b057e432c8144f0f95a2038432090871e1d2ace3459091216216ec5594b5981ae048a2cdd0cd16b1026604c859b1b5d2efe5df87a0a13314ac84c50a3807e01ca850c42f04c9426629284d09fe728243078ff2a12b182487c509384da0aa416a50619ef234c4513504b86ce01da813c08d0b020e4c1ca830507f11f4620187d09fe709dc67a4045854a011206cc63d01b129061e38a408bab14642ea4ea3872a0e5c1b183f89ceb11ec6de4d4b8aee0fb41c74d2182b24282600c1591a410ebe1b183ae950b160c356479f81ce0aa43cf8e9e94cf1e1c86a49d781c22c424e6c477081921c609384930db60522415c28702451ea61f685f48db721c4829864109260b1c09389cd0b861b6c07087a910560a744d88203056239dc133897916c21bec71585131bea1e64766849b08a20ed435a858f0bf120ae0708493058e049c2e186db217e28423d4c9cd14ce0a743d4887114ce0a744e685770d5e275c304905310a6213c4da8c011a6226cc3ca87a1078e025c52b86f7212a20aa533c8712146299a41fc363107d299e3208a6701c2036c8218ec71405299e0709027144d27762468e7490e3124c1638127139a170c36d8871142627744e6829d0aee1abc6f990e5011a0b1c31b800694cb0d8c46b49dd90e2038485f8a3c90e32dc414a89dd09260b1c09389cd0b861b6c07082b904060b8c1338a6510e628444388e9720963a8a532d0dd217e25e450e8e2b078e1f924eec2f9139b124c16381271a961b6c8308a65139a424c07089dd20b209cc5338db71db22a12532c0e1217e124c16381271a961b6c7f98a6521b242627ccc58f06323e6286cc955141942660708a23204f42646984a6581c2190424990d904f63b1c76c8a6507ae2a0a805c36307be438a6b8c3d91ae13fce8308d4b146d3e4e04b8f929927022464943d7a08631dc06590268663146480583d70f323fcc19850f985ea320a402c0a11009255631b8954a1ef11c408a839492ab036c20d827d052a255412150f58d5e11cc1c6812292ab25542398ca71ae9255635685831ae9103e065811712aa103a879c0971f2143c63d28262a1df09ec83549c981a62722876d0991a55418683082c70926049c6a586db141943ae84a80f6a0c341846a5c3dd1a9543a60468581038613dc1ca4f1b81b63c6a873c0db083541866a583c707b228644ff8ff78b7e3da61b183df1ed1352e7fb849a808b0d8c2c1808d0d561abc1c983df008930062bb836307c6352c2d58393023637cc6008ebc873f1c3452b87770f2a41841cf50e588de0e4c1f6804588e611bc02281229e03024478050e38606410c08b8390a1c304ac4ac845321bf1dc43ca8496a1bb3f8421d90dca0c71c3452b87770f2a418a86ec5af202d3f861b183e31fc11e461b18790a1b70a8c72650b3881a104417a80cb21660e4253ac2a30c6e036c72686af08e630f24e6c9cd20a629d286cc2c7024e1b6c53949db8a36276a86bc46f212139967328410a1ab146c138475589de1d52209cebf13e901161ca80450825434e3a590d19c26126a805c3d709351f5e63982cf19011c2e3eb870b0fc13f3e8058e9b08a63f3a758c6411d61433e07382a9026143363a1874b0e1737d4709870aa19705640aa82649bcb0ab46f250c999321762863c2ad140931b616482cd18d91b7e07886de98fb2e3c63e50c598021d52861c2a520f5)) (q (ReplayFast.packedGroup 6 0x112c7084a65857a29926f9c6a90cf219ec2828ebc9bd7038c13980f89b7f09ac6df4de58c8209e46f54dd78286383a279c3ef0aee1aac3578f4708de13ca63ec6d70e5131d631784e50cf131b6042808b0049268e17689a2971f31f45c78c6d18e912a632786c6885312a425684289b6f41f420d8e19071a11147bd4ab788061014234846b156d338e2a08cec8dab0d0c18746178816367436a861681a317f406080d099871c946b9872f21111d4e1a8875296630d245984caf87660fd2521ca430786293a4d4c013135132966398c53015a311a626c0130016017a619c5c920d130c62e390688ceb0964838434b8cea0d2c29c4b67801606540b14b3d84d63fe2598c4e90a6d29ee224849e85770adc80d400185760002532c0ef01522976084813e86230dbc20482f706222fd250ac0d7010e048a4eecdd71c6926764ac8f8d07f52566226844b07f525561dd8f8a91fb41bc05c43e386c60f8c7c148f98d1636d2061c1170185233e1e385a4919b0504466442188420cda466c10901b63dfa465c49116611fce21187f291931dc46fa83a0912f183c612489384f2199a447cca5195e05e464d413b821204ea445c68b0d51220e10085ad0be521e61508b6690eb43443e4486d890a11e47d8486987b202ea1d1c65b0d910e861d183a1083e3d0a35ec4e50a6d0e960a18f7482631e640719050825f04c409784210846117422f83a51ca21af23d1c1431a5d1d3e1558e671b351cee3078dd08d670ab4359471f8b060a9435646ff8c9e3f1a365c52d0a4e386a359cdf514ae2cf234ac9e9055a287a316c9f50b2e27ba314c77114ae43ca302c1f70175169623d84968ae7025c52b87711dba0a9c363858f1f210ce61e3832b9dba1e5466140458926049c0a4804506563f7c0228493024e0524195864f1f8e0ce2195c493024e05240228b71065513166f2871e83e305540f8445b84e6116a22ac2731b6d0e3e1e1845486af0f0c7aa4339808a0cac09384930292131419c8a570f2a0d5c2b9844d0c9e123c15c86c70d8616ec23784730d2216941da83dd11962324705830519560e3a2d2c4971fba11ec53d88cd119e18b463b45738c9e15ca1abc33914ae1e5426280450656193c0938493029215cc1ab84971fba11ec20c8a7a8ae7025c1e3901920c50ce626280450656193c0938493067205221abc3dd07b2297219cc49306720d5c15c887710f61b1c36185bb08de386c8138968898b049c2498149008a0cac1cfc64f11f10d5e0708097025604c422982a7092e1b1c3ca858f1ead0cae0228871147211ec1958ff714360d5c1e38e0086af038450d8097078e04c424b82a70f2a1dc44ac858f0d8e196c3e389ba865703840228127092605244388a0107b21d3c1cf87950f321e8450d8a571c561bdc1b184c501960cac7ec829912e10cae04882b90b7e0b767c286c6851b149c33b41139f663852022c2dd0226049c2498149008a0a3451b8d2b07ba0a54195888b143d0cae1ee809721b10a361468127092605247f6832b076a0f7419c8889110a26e451183631aa63da414086531a62163c3ca86bb054e02840f482630f4a0224773432b851a049c2498149058e126c195857311150cae24d87971bc61e543b88a571fda11341958357050e0a744ce86091cea28d47c98a1c86af126c3ca877114ae0d5c7c98a1510ea21e434a4357a1ba2862146d00b2086032c146833987ba0f1c50c428d81c2441c24d404585ba049c249814906ae126c3cc87a11c561bdc2d28045113e226c5148a3701c243ac07b80cd052a436404980950d961b941b78604808b0b742d28127092605241638629051a0114003428d86de049c249814905ba0d5c24d85a50f2a395c3d180e10c520d8c3cd87c50f3238ac75d8df5058e0a5443480f721b202440498095067228d44498897144e43ac06682b10d961ce414681fb0a3a019419b85d918621acc447433986ae0a5486c8095012602443ca83630f361f143d086f70f3238ac75d87971bc637d41638685111e0ccc07080f700620bd4176868508f60d5c2498339019a102c34d886d0aaa1cec87b86cf0dfe220a447c319083e3df41d9486d851239d219cc0e114461bfc0fd851d022a0ce475185da90d30a541ab89ff10d221b44fd869581c21e8437b87991c560dbc07b90d9019a033c34a47a381c21e8437b87991c560d5c4dc89b5109a214487580f7019a0a5486c86958126025434a462986ae124c207c3f906190d5e1ee83d913fd0cae3b88a5713723e4c4d942dd85ba1e546988113024e124c0a4832b06ae3e545148fed13690cae595840f06563de450142dd8b4a044c16e8a650c5234c46618a148c530fb40938493029214bc3b88a5701c218a472b8a1f078e1e8c4ac46298f3238ac3cb8d5d0c52099c07e4629889a14bc6ed86790876194c304835321fe26d2207cd31165627ea16ec1270926052408982dd07c60a5420783d9061b019461d42dd85ba0c3414a8e5705ba126c86e88fd1365169620c811286af111c1f6852f0606410c1ab835300aa3a4a207ca051cae103a2acc2811f91103e47e89ae86570a742bb86290d5d0c363b88a57140a156450f42dd878e0f644fc411390e20b7408987951a622892089c871024e124c0a482c702261a5c14e82dd081e16943b88a5714660cac18683dd1117354c04890d88b4b) (ReplayFast.packedGroup 6 0x4404055880d012e418c0708f9313563f34450886702920404229848f03fa11d47e48c5100f20e540d88120a20311344a8905110a543fe2cb864b0d6943ee1778fdd10fa32d42d288989fbf124c43d832f07f20cbc1e3801100323f7a754cea91065233e1e382ef119e3f7444c90e1996a21f24d5c58f0b2e26ac4504ea78a3a3a9a831c0e1012e0f1c83190e0a1cb183c46850cf8af217ca629c0ab012e314a85dc3c507f23222854c51f0a3622d2849c8d30c1e239a839c60f11753c060a08f00a02f111470b4f6f903606a445f4f5987f22e9a279c8e311d6190443d831b02863dcc4dc826d09e53d260778a5c9e6311145d14f2d8c1e229a75ac44317453aa617782f3011a443a174c5831c3d0a5e1778cb5052e186c00382e89c8f10644684d43820238ca68ac2b9215126ae32790168d87075436149a78b2e34524c8c3f11641263e20c88d29317112c3b049838c9e019a4bec275197925de046910292c309e43208ed092bb1a641bd49538916112c83949518ca61244077907288cb11ac2328440908703847b748418aea3aa241bc78f0e5519de2258676906b066c23346fd815a315a2d0c1bb0bba21822bbc0ad17a1109618d842521810ba614182e88a47053428087aa828b051421782b70f4514360718e7c89e70aac07180fd1c8e1bea1d7c3af028626421d7c991028e23c4279897312a2253c4b182a9092609ac28681a90a460ebc72a8975093a3ad42168761130630844bb43af8cbe124c87289ab1a9a25ec6108d43075e263a291c0e70b4114362868523134e39544be452392de112c72a8837106a148a286c0e704d60aa473e8999184203f437d86fd1c56295c3a08747219e34cc16880ad0162114c22e828712a615541c0850d0aee269c42188411356372c445450d9316143478249538d561a2c4ba495192c6124c4ae81a912c2254c3888d4d12a125864b180e703fa429c849495d83fa3a044ae80e11b3e2584777c2751c913a4674880fc9d03039c1548e7d84d6392677780fc9adb07f41558c271d0134fe13980e3055642ea4ccc0e11cae09ac73e496185520ab44b044f392e613cc79d897489e713cc4b9439d86360f042cb839d1e591f8628c83db1c921f7c3f08d6d1b621082279c4f31323422c300c32f1a7d13ce7ac814712c643ec72a8e0113223cdc2798f49133225f44c583cf05ee3cc461d44f381c2124c0d482790c020a1c279896693233d640a3896321f6380472a849307de0fa44c881a912cd26464be898b0f76264287dce01028e258c7ac896f12e243d60fe8f909eb33d64875c14311e133660b98cd8a1cb269c0d489889bdf09ec61746bb8d7637ba871c2ab1cae09ac74050d38792434a86ec6310c85309e6fa87710b2e0f2461350d9835225c2869c2ad025d43461dd855f0d0a44042cb87d50fd104be2cb83a1012e04ba845cfe512c93d667b988f09e670244153813a8edf3d641b085970ede3c0c3fd80ad1e6542262248c0e9ecf165c496438f871e1d6c22c8fcc8f770c6c3dd4c21812e0f0c18d80e11ecd0e9e00b801d01560e9a603c34f07f52d7e6108c1302e2301a414c0cb16bd0ba6315882905d141f600c802301e641ca663c64f089a1b2c33f4cbf998e05fc65f4d2d8c9e12a469686c2a0a3038c871504789ce18ec25fc4bf0a6d40e604b86290ab533de67b80fca063032c59e45718d1615c2813ce2d167914364c483e91305096622082590a191e363c6859e9ce300d46454d9d806236723ffc05100bd19a6060866881a3102c01880d08e23038413c851907b639c2210c42101f9153e7d1854e88b7038c22d46bb855a1aea1d0c7110ffe1c343bb80970b2e0e82793c2ad0d763a0208ecf2700c200d408e502585364092811d0d305a93b4e30786411da52cce5ad8b5704922cca726cb5d0d322db253ac63701b6106c1518e4d21ea29d27ebcfd71d99406e30787929cff111c31882831cfd2c4613c8f4f1621406674880fea0170bd419942dda0460b727fcc63121f53fde14990469fbf018461d4145828a379a7ecc3c31e113f2647e8496875f02442df83ae9b97372c7ce4fb185ee43026cfc62b1b3d3e46070827921153e363c38ed09ddf38ac77746f58dea1d2a7c5c4e90ced3e267d383949f0b05640aa825a886f10dc215843d086240141a085348f770ab407087ba9f0721c40d44f7f89ca16127bdc2c301521b242378473076610f409f4f69811a439275cceb91d993a2e1e48e8a9eaf0aa44dd4f558056369e2a0806d00fe1a866c4819288fb1a8403c847c8acf0424668447d88fa157c768860f0ace1f62350c47d0abe183c7c086a1019640e2525c1fb149535ee0fb896296c335ec03f43a782aa055c0f7436d8a9a0e9c1b645058a3609ec5b0433b8a0a401419d8315088e14e2299c5350a66194c6d34f4799e232c40b98cca9e87032c81a45b98b720bf2733c5e31ccd3c0e2cb83c90d0a2c2c3e087d58ee237d43ea841f0d692d460ff8b509e030adc8184ee788960a0c14b8e1f0c5631d46f940c381ae0adc0614edd81ae030a43cc2b702820b8230dc57910f116de3458f9b1e0a186c327844b1b9616dc44586a7054a32ac2c44ea587d23c121d7c3e1075d06f60df823503793a8e2258e758286379a30dc68b0c9e38f430d4e679b9e1a447cd4e51857e2bb2294c27f0a51383e07787a29c03))) (q (q (ReplayFast.packedGroup 6 0x1c9c39e803902a6148c1128aef15ee0b3c1a785e9156633242a3452396aa01b403c846d08d2100c2038433086a148c0299071004a097c523c1e500ed148e66f87250e56150c0a785230bfa2dcc0bb8b368a471e9c29184f916860d3c55945a782a6269c2198427176617a433d8c7883f30bd403c846903f20e44149c34f00c907e60a981ab134e135c5aa84df0c1200b4036846908620a4c50681f9065e0d3c17e83ab0ea2281c39181930a860f245d94293880228243048433084e15e433d8a110c1e283a0fcc433084e19ec29c41ab83220bd403c8b5508d210cc21a8395108a06ac1bc829316fe2bc41128b7503f2098459d824913610a4e2a0837909be00b403686991b0106ae03c82f508d20e542008433086a2bec5c3822503f22dec1308b49049226d44d882f706ea26bc1a78bb08323135c0d58235044206d414981f903222dcc59b817716ad06460fc819108162bbc575817715d107e62758153086610d42849071156e079c12f419180f20bd4234839516aa01b420085a7148e1b345758afb03f206422d3c37506f22da45d88b87069e169c60ac1771691169e2758153080a100c28484d10a6a169c55b46cd89be1c143a886cd0e463b145c34c138072017a607c2471b1e05425afc07913552d1e0e88ab696430cbc0324ab389ca17a429a49a78a06269a52dc40b06f226124d5c46d0245269e202840309ca3f6a4c8c03500a642024a8c2471359211603c846d108924fe01a8403080e01c46e0493986f22ea2467c377175909561ec83dd14b5094e129825508c9223e1ea83dd14b121ee009801d003e01c46c148738cae3682187c30f1f6e3e2a437c47b1bee3cba3e9c09114b91eee2f383a88f4711fc73d40d189be03423bac4791abd157600f855c8e6b06943e946778c9e19da384c4df1b391b7e34b87088db70afc36f4003836e000a04cc59901311a76071873485430a84559462987923e4a30bc403168d157600e855c8b4b0ab475f455b82d6098a279cbed0ab613cc631455b82ee2d7a279c17d18cd114e26f861688a311442298d4903063052229cc1308a311446a38179185911460bb8d4483030604228888f02ee05ec654418188a632fc0be81811981114e64d8c9703063272228c17102ea33621dfc9391282183c49f42dd8b7e3dea0d8c2c30b7e02a416e4145a1ca2372076c3bf03620514076887b1102219c0d4887304f23534610886e877f03b40a2887108a106c60a280ed08a60efc0d88145024e21ec00f80190156025c008801900c22f92229c45311010efe1df80ed11020514229c6db08a30514093887b003e006462943bf911203b432f8c0f028e11244378f412039051607683bf11022034084814311961a0c0a2886704f211443458cd111323ad4429887d0c8a3e0423f860f1da2032c34e87d888a320341df888108a210bc73a4451901a04241df88810286100c2488b4701da051443382791142232c34187a3054e3c5c3fc87870c82199c30482a302423ac432f8011003e3f94357886f1ffa14642794145901a0efc0a28880873b1dd43fc839c877f20341df80ed08a221bc159905910a51146076845108a62264798887d05660c74429445388a63c4c43e44539e861e4a228c0ed08a221f430788991e8621f469887991c5603b46f582b310a5114630482ef202d0efe40680ed10f6219c1df80ed10f609e417782f308a6114423c847708f621cc43e889918ee352c59a860911123d9c4504453821209e417782f31d9a3ae43ca87970f32032c6fa87410f0e38ac6dc850f10fa108c7a78ed1081622641518b350246228446580790d0631147a688731a9622221dfc86704f221bc1df849b0f3238ac75d8787063635c419980ff1e9e102c78d887c852f41cc45841b188920bbc00882f100320fc422940ed836203b440641b1852e224443d85a5036222842ad8cdb1111156e3298097079207f42b9855a836318a40d8889110f622244c5899110e61eec4374629a1a621ea2d2c5a510a504be1e4812e8b4b0b1c0d880ed112221ec07382a90b4a0b14314898b132221cc764886e8c53228443d84c7098222242e089a68b4b112c245864f20f90e861e483a081db03b44408ea311210cae1358d6c852f22440d884a310cd06c644080ed8362224443d80ed052e18a444c832b101a0ce42d288670552214c66d88a08b4b0e7c450432b919e0f1c342880d065616946e482ad0f2a1dc4439877310de214c7ca88668c530a5c00c801f0156124c43d895107e614bc467880d05de32d41e3887d1fba1e543d086290dee163c05d81f5219e20ca4a8c2ef196a0f1c590880d012e3164439887d05ee21ba14bc87b052e233e04b880c852f124c1fb8019003e02ac43d83c718b503b644881b1119e260c0768899119e254414b886692a321cc23c887b078e125c3ca8df5114203b444c82ef196a21f424989ab10a62544226886f07e642ba4d5cdf10d06232a467c49305de00441788019119d03b624982ef00220bc400c80ed119f0fdc7ef886f089a114e02f835481db03b443d887310ce233c3ca87991bea3aec715845310fa26ac4298951089a3ec443749ab9b36260c450445385de111c4a88b1b2062214a076c87308f60acc076885283632244249887b05de0bcc201801f097200641e38ea911123f7c43790fb0f2a1e6452b87711c56) (ReplayFast.packedGroup 6 0x2c4e3278b0f99562c3a586c51b14452bf685583f695f708142ba901e95eb09d416b428183fe0a02579c64121dd0a0614082b1053a0b8a574c20521052b9e6e28a2095c313ac27a867c95a70ecc07648c992f2108c87743c5878a2322567c56f032e06fa552c57b0be517fe13e862b1d1217fa550cdf104d6038c79245ff84fa194c70885ff0c56387c33c8263089a31d47224a959a5637f474f4a938406407a547c143094904e609c813703fa074c6394a7f84fe12623e7cdf104d61f3a3e8c1471fcd12fe076848d0fa112de25b84be94b71424846498585e20bcc1d580ec9273240448f48fd85063d7241dc6730a6d16b62d980ed0b5920ae7d1835c86ff0f3417b837e8f1f194c13146d5a11a07b2366c4350866097a35fc3e1094914561ee85151a5517261ee88fd1a5517067d085a788e640b22cec46f0d7e0eca2c4c47f0d0a09e4285c6410c1e3b2c76844f99c561a740658dea895f03bc15e8fa48603042477c8f771b550a2e73080fc84973aec7158f650665091e2e29068846f136c01682fc845306bc6ba422181da40f42e0420f8d221a4c705903e83d705540ab81ec83bb356434d41b59fa617cc27484e71c2d06ae327844b1b16139c33f41a78b3a24e45d841a189d21b520c8c3451e0d05be23b8ff4829b05345dc415b95f62f0c2058bac829b2f0c3318b86829706445aa807908da052c0bb814d02de0694415815a82df052c0b88b2c829b052c0b8817703ba01e42368401029a2b9c1238b13164e2a545918cb3163a136c1bc816f0f6235e438281ab1651053623680791056052c0bc8177029a07740c88b5500f206d40d08af116fe2e645cd8b95043608c429f850106862dd45ce8b910bfa136420582ed0f161d5c18041a1834208a426b8b8482b70a2c0da414b834e052c03c8469080207ac0ad8f290df20e4c1a28a9682b7052c0f58b49034e056c57481dd169601e42368b4109b60de40b787b11af21c1441585a683d7069c0c88b550333152c0d284f102c6002c0cc41a782962ba401481dd169606445aa846b08022c340be817f16722d1454b8cb31682138c0ae871b0dba05bc5a4854b09ca07ac1b78375168617a463c8f7f0b1219cc0d386a883d72c34574802909c6057438c875700f211b43828b4d035708b4091416f8b9214fc1bc8562829707740c88b5508021b34014816f16be06ac0ed8509044207ac0be823720e232cc122820f029613e2107cb87175a086411684e316f6083c5e1414b880232cc26e814b0b9214fc38d86dd0ac60de42ce8293175108de0568a8e8443055c20284030f1d06ae0b7819116aa06ac0f5c1db095d06ae0bf80ad03b62b7a0b7c6cd03222d540ab807908d210040f5883b0a1606ac029898503b205bc0ca8b671aea13d41ca822117322e7452d8b90844310cc21a8221049506ae285819116aa07ac41d8237153e2aac0d08d7503562a8a11bc237153d2616201840700723352467c69917790d0e23484011e521be41a183929077055c20284030a9613c426841eb8a1201e423681eb154a060c41581b483d712cc0c88b5502ae100c203803900a607ac0b146cd83222d540ed86cc8f1f152c74e41dd83222d540f181dc848f05c412341dd8f1e07740b884ae83bb06445aa81dd015a2b4a3c7c78f04522d7a3c7c19116aa055c2a8883b0f1e2e140ee884582f22ce241dc4050806140c27584d08f1f06445aa81dd02ee2d3a366c0ad159919a62028403107506460c88b5f04420864596817d171916761ba88ce832306445be452380da12aa285c07908da20aa0c8c07908da20ac0c844f9815a2b82270c54319be172c27d872b0f1e1672257c0ad159d091e0bc8b1e832301b40c884af09c213e45778b7f046e091c5c544f9845208c45788247173913865898b1515ce08b40c58b290e4a1cbc33444af832201b40ad802b085203042578aee885310a46618192895f01b45788ae7045a00ac57f84e1042305742558712836b2a741148a9e832301b40a7819102fa13e401480c1036a19a41088151095e12b4122824903261c94367804b0a16169a27cc06d032205f45788ae7046e06d457f85fd194633fc57481e715e512ae391818a8323064457e8b9b095605f459344ab80da08dc5e482478cd206d6398872703150646133806d0312100466f87250a46091c578817d15ce08dc57f819115ea32cc0da42478e5e35cc036814f005203043348151042209141248247095612bc0ae86cf009613e22d3cb3b169a08dc58644f9815a13e45678b0d03ca2c62291c06d19be060c392872f0a462e545de823702fa2c7a291c66903062be227cd075167608dc5a642358a122d1a0d5c07905ea11a41ca8401154e296c548419183220bd403c84eb08d210040fa81ab072a2a9c1bc823502c62614021840b152108d6553837900f22d5403681bf037a08845488a9b08161b320fcc699153d06ae0c88a9d0322054c4d381ab16aa01b45548a9119be08943928a9b015a1cbc2fe8a8f19fe29fc55081e5152d06d611a8a908357100442281b5153a09d40038a928323064442281530356269c26b81af0322137c1768b5500da053c0fc836f06ea148c5b58aeb16ca150c112834f16ae2acc2fe84f91b2e064a291c60916aa01b40a785a70a86337c392852315e22e4c112834f16ea2acc2fe84f90f4d148e5aa806d19be)) (q (ReplayFast.packedGroup 6 0x3202026c04d02ce267c72a8556896b09d4209c28519e10b5e113826085a307dc66e416782ce013416882d70406156466e84a3120231e42ab852f0306341a1cfc17f19610b5e251891e85a312d4136c5ff123d059e026839f096a01342ff85571032206c15c820f0a562bec47d404d809a0b444cf816704da367c25f426d84da367c70082c508263402136c26d05ae12fe7008bb285af09b4225868b0c9e3ba47ce88590c4e163c7c382d7103a207c2db42d7854e1a9a136c26d1c0212fa136c80f102216da0b3c2d104da059c16b8655146607f466e8a3b055a164a32ac1a91426190407082790fd50b5e4f881a913cd059e48a892105ae25345b381fd1a02059c66e44ed96ca247225fc929058a241c6878d0084db0134168899f0caa1964640826d14663e0c506426d9902038434586ab111613b43048b9f174207f466e8f3b04da3d5c680870f03aa04043ee8d93097e223472c426d9f0609b44d846a785a63ebc3a24659809a0b444cf86551902196445688ab19f119667c189e68cab248479d86a70d161aac44584ed0c121a5c0fe8cdd0eca1f74362863d0cb2195415382d30e8e1e1c4498821104634dc1d747659f0e06bc1428c968e8b15540fe8cdd0bae074c0d98c57015e312a353c6971022203c6f683ae8bff282c0d48a2c85a312d4168804d0d4e1d1415885fe8e8b247c4808c7904de26da353cc81123e28b47c18a0a8d2b07f435342d196e20136640804d05a2051c48f404d85a2013464081470d2a2a2453781a907aa2a2c682864f1f8e0fda34aca2b141606a42af83d5145a3424682864f12b22c3a1ddc3f714d20f24682436d87f629641ed8d0485a301344cf83bb05a224844cf8919124a157c684836d12460b5e0fe827905ae1d1c336c7871c561d92168c66d03521a5416882a911122214519811113710b4613a80e11d220b4234ac66d0d2a1d141538ee51472225444c865b19f639440fe83d50b7e099c50e82d70ae61d0a3a2cd0103fa038415f8e7d13791a562af8d0906da1a541538f570cb633ec0fe83d50b1e16fc5858a1b0ae61f0234ac4810abe03840fe82d30e8a1c3a336ca0d0cda0a9c15489b103fa33ec66e85bf03ae3fac503466d9a0207f407082bf1cfa26c21ddc915133e279c0d489ef13e6157c68489f106db193c2258b0e809b1f541b6804d19ba07ec66e81f713dd013602681670776327468043bb83ea059c68083bb0aaf019461a43bb88921dfc24f83b50776249448c8927142a246a1ddcc9b0d2a19b41dd85568cdb25f404b866c877712046c3869f0fd20eec4fa45578aae295264dcc9b142501360268593193b248451b82ad13dd164e0b38d00809b01340b38d01124a28f42abc2ad13e5059e16281c703aa074c0e68245199e342c62b8ccb02ce1ef2026c55f0aae24645098c9b1a020b140ea81d3039a32741228d0b18ae332c3928593009932760e381d3199e33b462b4c9b855a279a3eac36d096b051c640436d933e1f542c58c8103fe337451584b506da312a25ac0b3015a341462b8c3507f60ea41a78d0b0b96341a1b6c58b173e2e8404081151b2a12d427284751a0e172c2e98d0b06da34123eac99f1a121f540ff8cdd03f628aa64bc1d11e8d1f563ea8972933f052464049879b12337a3eac99f0abe261a1ddc9ef13d218b41dd87d48a171a144f5850b13e1324e4f589f10c1e27ca2adc65d0ab531e66788e211a010abe1578d3c968f14245a34c7786be3ef2633c7e1084642f2316c62d13d1318e3428a3a98b70adc15d80a92099316610282e2954b28c44ca8aa48ae315c44b74aa581c609e485382d08fc7080455247a98af61ea21e2c59707891c363208efd0a3618643f1908484db19141368e8f0ccd0ede1db870c9813038c8534a158902434243dc57b1ed11f36280859e88a700c4229436d88d20db22e0c985181116a614f8a14848f134c12345a3854a1702005c00b10f5157617887cc846f0de411b44b38026157204dc5a90b4616bc07684d08133026c04c433b89660cea188c32f06212f661ed8e6e90870f0c421457797b215dc5f64c538cba10ec32b8f34876f1ddc1db4c47815a2f9231cc51b1d150c2e31c830a845708ac6234c5181ba324a623c22d0c850ede1b083b68f9b12e426587cc97930bc41798ad2841f083c72e479f84d61e7a1dbc3b71e112ece16284c51a011f3e15587ce97630f6c61d4ba984ea03f25cdcdfb16590ee61dc90df20552df6329827f0cf92dd61d680ec9647157c5914b6b84fe084a5b3c2ad1245265615589b68f9b16b4179899501d9153e297844d0f99097e1ee80bc81cb03946d74213857a097c131821302d2153a5b2c91705ee2462045c3b501750216042808b1df23e925afc1c1072a0e4c1f586f8969f07246674b4b89d214d25a3c67b1b3219fa3c0c781082119b633687488b0316046664b4387c23b5a58bce8318e50b7632d82c1162d04f6161813d206603b4415413d85860b74054843f02792ce63ee856d1cb11a9e0ea8cdc8c4f32ac31386a6965b16fc0768e0a9653386c7cd4b279f3a1a2c31586770d021a9a591c3d10bad044613f8e50814b04440528024963f0f0c05d46f58dea02e21cec3db073a3aec73c47658a3625e421190848db33a9c36c8764963b107c7b64b198cae097a58acc8f0366311a3b7c64107aa157c34284810edd) (ReplayFast.packedGroup 6 0x1fc0168d03069201920b1cceb0e0a17f4258415d9a12342c033804d06de32c461a8163189600ac0ae8da7199d057602680671a1634240ae8c3482c732c426e836f02ba333c0b18c570f7a1cac36e8c31052634120b1c4dd009e41141bb832f069234146818c3100661cb417e415d9962137429f836f0392071462b8ccb0a020a4c68285c718620e6c3c687ae80e30714033ccdd02c63414038815d00cd01c66588cdd079a32c4026806700e2337411085dd0a0613942a281550d0207a40ce407182c6341466e806700e20576001815c80e3337465883cd1962058c6828cdd06ea33741108163130a342c0338c35009a0dbc5cf8ba103b6333c0388c4b00560962038d0710a120554272803500e241143d2834106a214cc22085690cae42620b1c067009a0e2c62583871a0600b41b78163199e01b403f85230dc9058e0b18d0b00ce01341c58c4b02fa33720b1c067046e13c461a8039009a0e2c62583871a0600b41b7825902c6333a12cc06d130e01fa11bc067009a0e2c6588c4b070e340c0168cdd06de0eec38c86e9015a01fc62b806d199e076c110417d83c61bf2033cc3500ce05f411b425789ea16b211bcd07069a33720bec06702a630d402684eb09ae05f40df82370a06023c2a8839705de32cc59884d10c3a3fe42238e27045e19ea11bc17d00ce30d42758039009a2e7c5d082370bee0e5c65983490a6a14e419d8cb91ff108de66e817d189630d40338039069e104a0becc3500ce05f426b408f869e023a0aec0b31895019e61a8cdd00ce01347a58c8b06ea3412033cd09046e312c658802b19ba1374026836f02ba1c4c38d87230dba36940568c3300cd08de66e8cb1186a0f346588cdd132208860b88cca833b354c0f3822082fb0234026408f8bc60e7a026c237009a05f40d98c35006a023a0bec003186a32c466e83cd006a2e7c5d0819d06820d440be817119e2332c33a87ff0881067601a817105fd018e64c905a809b08dc0268c35006a018c0ce81ad011f3134047419d9a1232c412c84931962095c68284dd1822340c0198373033a0cbc2dc419d9822340c1b98035033a333c2a08255208a170c2f28c570ac61a94685425784ae09666838175107a332a12bc5ef180d018e11b8c351a1201342498cdd04ae018c68282591a0e0d360bc8ccb067f014c60942598ba200d460884d71a06068c26d8373199e15042b187af0e46338c039cc8b18ad018e01a8b9f174201cc66783991a0e05e40c18ccb19e2014c3ff8063067e0d3412c43998a820d3c1bb83fb07e6411402985c30bc60e6462b8ccb1a16338c41b87cc84af337461a8237173e2e84658817d02fe05c46788d071996014c838867504ae1d4c8004377806a42021bac0b118ad09561e9825485ff1da466542d19392009211bcc4b0aae08dc68182d109de30d41a28d0505fe119c1bb42ff996208dc6818c351822341c01d817520ee332a168c2371a06155c6258d09186a0d1460882d11a0a341c2e684d305fe3ca41bb84f7106a333c06d802980da15046308563005235fa17fcd071a1234142e68c4b196205d466582ff038617ec4c442ff815e10fa11bc557186a0cbc1ba844f1896337411b8d0908a60d3c68384d5076a00b4176804d0926164c667814f00da041c23c80ad18ae0ea468585cb0a8613ec66f84e10e4a1eb46bc87a70a420bfc32381830c163fd22c9c4f10072058e0d2816288a7337462580b31a0908de19782d109b608dc3ab80b3020e02b43d98d0500da315c2298cce889f0dd461a844f1a1212d62788467835e119a227cc350aae0cbc62582d1089e34141a78d07046e1d5c3d984db009a124c083824700d2342c3dd8c56889f08dc3ab87b309b6041c618806d00d2019e6858067199d0dd661a8c4b0aae32c41ba8cdd016634141a783cc8753177c1d443759896155c61a84b51a120db465884e3065e0134249810706ea34142f6833f069e0fdc683844f199e15642c9813382ea04ca2c9cd0b09c6312c0168da318ad15660e884bf82ea332a227c19f0396355c2274107805a041a25ac02d065e0b4411b87570eb21ecc375807f00da01a46678c5708a6341405981c919b9114e1a781e31a0e091c685443f839e315a209c0ad1eb6315a1e6c17f1a0d0eee65884e3005a05721cfc5030e050dde0598cdc820f2d8417e406b80d6041a1b6c06d00d22d3c62b42d186ee0de46828167868a340a099c1cf1995019e0f18c56809b01340b3804d0266019c15e8f0114ca03bc084813f01460db46a882d086db292452783bd1a0a0fcc1b68cdd186a0d3c02f8d0700720e7a1b6c20112c5019e033804d02660eec1b682d087773c044f6436d8402080c4b1852b096a09d46808cf1039a332c2ab865f065e14bc6838175196235d4118822f0436340c6868c6119d617f422940678266336c026813300ce260c21f8e1d096a260c4e08a5304e6104a173c1ff05cd04ce026813302cf050c64041338776013451581331a0a0db4532816686db0f341b641678362059c0998d05097e14ac68086951a9d0f361e6888e897f0f5452441338362059c5cf83fb14ca27b425f8959190214ac68081330f3a28c44db81fd04d61d3c6df8cf1145e1a0c33786a88a57265451844bf82ce06c44f68a65145a2a944db43bb87ee34141dd8a6d077a29f21ddc3f71a0a0f541dd41678282))))) (q (q (q (ReplayFast.packedGroup 6 0xa7c24990d9053e43aa10cc4991b9e08b410c8dfa8457157c3b642238446128c115443f9f6e1f6c33c42238546088a1d3c5ef0bc60e9a111c22306250ea66238bd685a707dc57a42238456112c6f3811b1cea3c1420c829f12ea0ea44b180b3076a08ac143843f075e1204342844f08960a1c329827f0cfe19ec2898609044636f43f787f10ec61d342b482a71bba0b4c20f833712f510fe2c583e50a4210fc1628d1312e61a146df895a887f112c329827f0cfe35ec103829318510ea672a8963045602cc14383a908a625ca1d4c44b0ca609fc187867f03ee144c2f7904f18920e661bc8ce086270a7c059896684570a5485a829f12e202cc1cc8f3708862e5c711822b062609e46174399853e02cc24982870caa0ea41cc89030286047608e8bfe87330e641d743a9850e124c0598655053e112473a83af0a02240a1cdcb530c860bd4065855921810e3e18d848901ce19141c78f2081670a5405943779cea050c084842f1d5904e615f820e816742d41d4813901660e6c21f864f1e0a0f840fe84c506ee0a7c4b444c5853e23c225fc64f089619dc116867e887f3c141f0843e87530e6c0598287075210de13c85568737353414f8964827302cc73a842f0212050c09c430d9842383442140b3886e14cc059898b07de35343b0842d050e0a7c4b1849d061a25940fb828b14360dde04b83c30ae60dda186c8f312360f0c18640b38166262c21b40b38a6602cc21b4351898a12fa059c3511fce046c1f78d4d0166074c0328be5187602bc5eb40b39fce046c1f78d4d00ca02ca1bbc6ed163d0d461a883ef1e6e35340328c3707360a1c1bb850b13d50dde1bb8b66816730ec5eb80b3185114ce0a1853317fd15a6329867f168e096a2b1c22b1b75156674c80fe890b0c6c1e1848501c2025c61088431e4219841c7455787b632f43f08519163a1d1a2a1cf611e45015602a8d648a170a1c23f89f104f6142a299c14309420472291ccf319aa058a290c6b1055a327448c891b142a24921b5c19506d514063428de506ef0ab41bb411d8212140400c811c8a03042408e89a90012005c027817c89fb0f246e644ef8b7e435c1d544e384f609bc4e144dd852a42d225fc9f50b4a12fa26bc4850e0d134e819882a897f343c48344b584ea2fba258c60f1411119e47886df12e1114e342844f9b7e253a21fc29f12ea23c48698968886f0a7c4b740a581de33cc0528136882728048218a24879b39044dc43bb8f86176a1d4c29f12e10e6e14f8974873316244b5438d9c8226f21bbc58912390dd6307847f0f010db605880b3179d0d4614f83ae851709e4070828a82eb2f8c5ee817517b506960d28d74819302046b0811701910d365ac8ba6836b10b40da4341877a0f4c527419d8b7e03b40ab819c86770424162431585e20bcc5ba42ff82ae077c82e42d185a20492172c57f16710b46091810902910ad6345902c80a301443db42579ec61aaa123c64f0d863e6a11bc2390cf1088615a82e4839b07440e684a8809b132c1798b2d009907ce1ed888e820f01b408341c5a06e29720cec1e1041d063e0a98256826713dc099417d9df2358a0b3cef9027d058e3d2826080ff0234558405b815601fc02d415d886611ac3604133808e106418a411597aa02b45f0408fa112019203fc057015501ce1f380ed213101c65ce8b9108162bc2034c16905a1019e19783f4809b0bc4569402b822a11d2014c067005201fc015806700521784026836f173e2e846588c97186a074466581751a0e139421b868111660cbc1a883490ce2340c220815d0066138c17e8ccf0eb21bac034817d189501a601a87fe805300ac033804d06de34240388d0709a601cc625808f186a0744665817b19e201a468283970b9a13dc41a822f0052333a034c02b00ce30d40268d0900e2341c0398c4b06de075c0e58c57199e01a476287290dd235dc016816700c9023e0388d070056019c2ac8cb080e7134c1b781cb199e053c2a08559196206b43688d751a1a340c17681d1199613f403940718056019c02685e50a0601c4665813302c6023c3814163809a019c0158071199604cc6258d0906de32c40ae8f55199d057603381cb0055023e61a808f06920e5a099c5030bca34246d68cb10396333c2a08c3503ae315c0c78725026600cc0b141339a060d245a5407180560744033402b80ce01c4015807f896a30d2015ccb100fe341c0158ccf097e30d4685854300ce01341b7883d026501fe658815d00e2342c033804d06de17ac0158ccf0a8601fc7a38c35033a04ce625836d026506761038e7105b207ca03fc07109ca019c2f58d0b009a0dbc0e78e4518ae0cbc3de87250e5235e4374817d18960e34681803309c60bf2015c06700e232c4026836f0392315c6d48c4b06da00ac03f86e702c6340c1c380af1a09058e6b98e7282bb01c46858067009a0dbc0d9819f1896333c1b6854302671a840be407382f633c4117821b02c63182038cd0b1a12019c026836f02ba341c12387af0f621c8c6bc8071186a00e40998ccb033a333c3de8072833b20d427a84f71a1a340c0bd870519e208bc6304133838a333c3de843e80e3342c026836f048e1ebc3918067196201c466787bd0266315a0bec02b1aed01c66588071097d05766858067009a0dbc0ae8dad09d6312c61a8835199e01b466f87290dd2) (q (ReplayFast.packedGroup 6 0x392c342847b1ef2177c1fe901b1dfe183c39d87950f2e03d42448df50f0a378c1ff8f2f0d360a2427f84db0a7e3ee223ec0e304e611f476c893a88fb3c347bc444f854e3c2c4df442580e62d42209c57b1f590a0e14c828283bb157c0ee905a869712fc3cc428d8ca21134884428380e634520b9c173181903ee29c8c2c80e701cc07d903504660a640a086210d5e06cc82f408f88f23fd2039c08f053203ec81285790d5e1a34347820509f208c480681570b5a17dc2f980730526113c284817083d711e423b8a08811f0a0c04740e98ada34dc713828c811f104c07481471bce1294224834b011e14ea074c413123e07ac2098267058e248c23e80e91261104e0f582990826051c8338de7094a11241a5808f084a189c2c985ca884b288c506831113fd104e0f58267058e09b4209866f1465104e23e841283d703ec14c808d0b0607ac16f85e483d7168c07d413b944a28ec23b858a81f703ec212814120fe0504102829909ce0adc269813b02aa054c0ab81eb19161682212c28304ce13b421281470aae252c54580e1008a125453b4557884a13b4492814710e228ba212c4ed147213b449284ed0aae09f451e80fb04ce26f482984248aaf0a6407d82051dd513b607d827d040a0a6413384ed028e0b6c2ab826d123e02342bd8675038605842fd45579ef21e64715855710e2414448244ed8ce23bac2128a2d1eea1f44833808f0c4d109633d891f120a249c7f78f750fa2419c04780e30c8a121c556891b122e246427684248cf706a433a8fef1eea1f444fb8c21140d19d64db8a311e7e4142313c627144919c623d8f790f3238ac82885b7120903ee14180fa8cdf038432b40fb81f619ae15b814105320b9a07dc27d01f5195e76a8d2a88fb34ac32187990846425a209c0e9141903ee23e89bb01f6324423e8a3908fa038c07d8267081228b4519866f07ba032c7bc8d710f2e104c50087411bc6283c6dc90951af919563048c8288fb03ec648847c8a0b036c092447d88fa26e4282890f1222180e695847b0c05141623e89b901c2141487689d88a0b11f44dc80e1136e11ec1ee8ea088fb03ec23e81471e6e0ed428280db172e3a3485b82f50c12249469a87d91bc61d044908c83123114160a384930352191406d90b70cd511f623e8505047624f2282c47d0a0a28aa2e5c1fb0b9511f607d847d0ca90e9e69589a50f320e9c49746558caa17fc4a3465594ce17863cc8d2a88fb0b1c438826701b642dc23e85e10a0b1914282447d8c8a11ec83580e90cd503ee23e89bb0caa11f451680fb2112019429c853b8a7630fa07dc47d0caa28b414c80fb144a051c84480650c4f28041888a0e81f711f41338655145a051c83f80e30532023485b8fa10942032c0808471174e0f8407d86fb14ae152450d447d88fa241423e89b90caa06a431380cb0ce227644ed89d103f6195a338c1a91372099c3388e5f13aa07ec28d86578b96051c32b46278352189c4ec89d1028e42da313c1a9137219c485b814705be189c4ea467181c23f8c504447d8caa11f2313c1fb0c4d11f632282670ce2247c4908925123a051c7c080cb216e24641ea847c8ce3191433889810a0a28d2338c505144519ae2828a0c8cab1954335466f94723a5c491466b950e3b34330c7991c56155a32ac2670caa19664da8fc31209195632286551ef21e643c38ed1161a19aa32bc4a10a71195651a86438a363abc69546278c1e146c6748dd319c9187669586039c5a23222ffd0511c5a3de22fdc87f110210522e6c5cd17d50c96192832907e917963578231038505c66148c0d02e2305a1c7c097071d178642e8a72892b11e41e984948bbf3de443887991f1a24322e8c85d1269097632086850c1e097476845cd97da05fc5fc45cb991a0b7c67245b997e22ff434c8bfa8b6f038476a8ecc8b6303848838ecc8b4b06d44dc4221850e09f411045938a3e36ca2c5cecd0f2a248c72b89ba8b134324766457d943a1e445014569904a209c1ec83c7125e217c49b404d897201322b1c6131e3908f60ac81530479134e15b84d28abb07ec28a423f850a08fa2acc2151631155e82889ba8a6741444df45218c12032c121450b850e15f2280c2870c0506d610181b489c709d427144f9850e38da120c287048108fe143823e84870a1c121423d850e08f2273c4cf0ab9137608d888a898b0a1c690421399e6084a25fc28709f11266143869c816702cc5af44898592303a229c11b1a010ee623c83b8889f139c41d43c5815203b47d143a7888a116a151c091078a286a143c2a3050d0e661258798862716cc62d430fa13a28ea169c3c714890a7e13d8e86830b14740c241398272081c07642958c3e3d12143c2951c9e3de43d0874d09ba0a1c1694295823642e2116c3d907a628fa111c2c11e9106d62d882b903d616c415c873f036a083a10cc3db0f0e3aec7158f1b17b1081e2df8fca82eb025c0ba411b8626086414a829f12c608b408d8d6712e1046e0598223053e0a544b1822d075e0a8c2c5811b040e25c4225864f0ac60c3c4b7855f1a3625ac17b8964840f088c0598449093e25c425f8563034235ec1038c490732339a116c3af0926197c1d381431fca08b21d3c1a911e1086614f82950626395410c8d67075e258c116c11d08cd0866111849d01da050c116844b097e3c141d38218845b) (ReplayFast.packedGroup 6 0x1e843a686f701de258c06c827503ee0b541538a6514ba25a404883c70c0903e606c84771d9a1e6471580c312c609d407c40c388120b1c003860101862592088c47703b9030e0a38971018609f4143811101b211dc3588f0f054e0b841018254828f030c13e86531bb625bc14381470196049403c80c304fa036423b8ecd0f421bdc15882e103ea097a0a3c11101b211dc2d880d88223030c15988f08187030c06c894f12de255c4788111062625a2088c0d9078e036423b87c68187253c06189730d0a036423b83dd12ae125c4788795021237d415d90ff12d1030e417883301b20a744ab88f120ca030c81a40d992da0ebc1108963028e422c1a580d90c1e11fc08880cb068e190428f8e64822325b41a5822112c6051c84581110236047c092810b02120d7c4258849120606a44c680891f6a12147dd899286bf25b41108963028e046c08f810911e225b41a586410442258c0a3908b01c23b1a1a5c96d0442258c251897084430d1c11082c71af60b8a110c96d21d608846b3896c844308844b84347822225d2110c11112ea09e44b683af01b2225c76982a7055623c4707894e822325b41bb88f1022208844b1894f055209ac0fb833581c239220c3c57312d104464b68833105e061c0888970830f08844b1896d030e09e44b38d4d040e25946108968844325b46488147094a25ac8458c6f094625c447880e1035208844b3894f0fa20f84139864512de135c4b4431f850e0492174d0870df6275a171c2ad01c23bba15bc0e304d603f2148c109050e036c4e481230522182415b429181b60424143812313920a4415bd0e718020bbc02084ae85372cac1ec8398852318dc4b9896d1ef20a063cc87871c5604a206cc96b0502422c0a180d911e10a06221833481b303644b1814721160cbc2c6811b01b62e5c0928389063d036624981a908862e8c245882f12ce038413c876112de1c440fe89650eba0fac1eb80d9129d05ae0b5826084ab25bc4b88af312e9072e0e581c9179107fe3428dd0836f1a4431241138d5e06dc08940f586961aba062c6af1c6206cc090407381ea0a6c039825516e207fc14082e3054e0adc315861b1c3e23f4744857f06d610644958e15068e11ac34181b7018a006426080ed00be14d4226879d0c7a04ec048829106be21f2148c8df0aba23aa062c0f504aa18ac140836b1c2a1a3414d8e1f00e60d1c0db8113018a15fc11e861b05d21a5c16382911be50dae70f857f00e618ac11e88fd0c363b9c26080ed0efe14d21afc6b70ffa384c698881b1b92216a148c65f088e11344ac81f3087e33bc6828d171a3e17f414884df0c290d2e0d78346853f3af4824425580e603d414d8b3f04a90a0e3c3829e84ab10940a0828304aa2412141c425028e0a0a1a3ce3f0a150a0e2128255050605044914283884a0504141825501ea0d1c48f829b00e608ec4908e770af20a9c357870b0fcd0d1e07a829b128608ec4a48579204a1abc43d85d084ab095407a8b71084a051c33a4255824e109407a887104aa01144e7847916e20ffa12ac42510e203d45b8911083e709540f942fb81221572144cf85051107ce0f98a63079e29b2131cf85010e0204173806904c50b9e0438e02853302041b5428980d243c2094c27b1e9e25e207ac0f5053201cc59f410586fe20a471a40f581ea051c21240f58cd60a244de8289136e0a2407a829900e611ec17386851ef21e543cb87991bea357475d8e2b020a316442b82a71c961ae431e8423083e163c6ed812912120f6419b80f70666144c06582f50cf21f8c58d8609121635bc4864129935e01142d883d91362032c19982f505ee2c6c4da4105920a26e47bc879b0f8a1e543b88a57058e18a4428884d136610644da83fd05f626c408289b91362157c342847b090615740fd910d012204a458589af08c2163c1a3835f15f90bee14c8073011a01147fb8121054e350a173c289050626fa102c0cf019a1b3a082c68508f63b343cb8de30e821e5452b8e3321aa11740818105012a0812144c66b05120a0c33a891e851319ac2ff892505060a247f68a3c85130a0c23d8fed1d9a1e64715853284db35bc2908fa8840b11dc1e8855f0d3e0dec14482fb0da506d60c18c3e82770ea461440fb811a104c65340f581ea28b407a8a3901ea19847bc40f58cd604ec4db813b01f603d403981b51286250449c8ef70ff2036c24c41b5827603ec1df413b81f603d409d81b5122624443208f790f3209ec06d87870cce18246be841b12120bd41ec824a836b04ec07d829910e20b9c153844f1e1e278a09dc0f5027617fc82c892f088a115422d9057126504ee139807310e231ea07dc0f5027606d448780730352272c06d9043138e12144e9806507c609ec28f80fa836b03d409d80e304e6191444081b504da28ac1eb87e113f904ee07a82050276244440480db0b4a3de43cb8de30e821e641ee8219121236e48218d7d05ea1954485420581ea01cc09d8205074e2ba4153834b1ef10e9e7bc87990f0e116c8568270840b0e9c82c8947125e0814222856908b61f9209dc29910e201cc0ff8e6281eb03d4516866b01ea26dc07a828302760efe0398939097e0d94518413b877e3c7a07ac07301ea0a640ff887881eb03d4141813a87ff162c4f040f58cd60a0c24182c7084a21c423e89131222243440388030c82))) (q (q (ReplayFast.packedGroup 6 0x26142c785b31152207c47586bb11a5062e06880730566013407a88a10382219c43e813d0d761e542c7824b0d6503d6039880c81a3062c00040738002062c03980ed028602a48098d6280e703d4000807311961a0c026869701da0bcc17884e7015229941d9831507f6219c44481fd038a31cc08b80d0838b03b417882f301520ecc27380cf05de004400c81d51f2e017c0e240d18b1e132c011821705de338466b8c5d01a2033c44888a104ee24b207ac001054a232c7d981cb0d4601cc06780ed002200640548a65050a017c07a813a83971abc11c80f90396070a15cc10904a904e60848143037d013634580ed091a100c179847502022cd409c8b71000201340c582b2809b203407684cf0b7e01344c2909101220ed424d879514ae04ac15c80e710a90ae66998852856f1cdc00042b3819e3dbc46d413996e2033c0768011099e130425c8019093a1dfc29880610b7e013409c8de903a60794142845084fb0a9442c40cf819e09f444040cf819e3a94076427d8382033c13e8493002200640308bff09ce0522158c61b000109f607682ef0a9d092e0488bc88317160c4bb40cf81da008c00c827d056609f475181c110ce033c13e82b11e0a0bbc076863f076a130425c818b102614d4885418b83fa03840c58bc9012209d467b418b8b1e09d40fe8f271141033e17780ed04fa0ac431f811b03820bac4548801116a3c140fb8275076a0f84461898f05ee0c444ee8c230496050c06780cd03961bc440f8c1b017a02ec036818b012a31f2159c64f1ace254c0a1820701e50ac6008801900bd09f6444888107ba34ac3cd87c504fa15540fd85d70b1e2f24048851484fb00044bb81fb110209f469587a10dee11dc1ee82ef00220064158858f0b12144c05d8091062a017c4ce42b191020bec5e4427d9c8e00040e082b10502106445381fd04f90ac615982b108322822159c2ef21c10ac6158841911a90ac6695879b0f8a1e8437b83dd0382157c20c88a703fa175c14ec58f17920a4604880ba850303b417782f3011a3ffa13ec0ed05e60bc445888d107b634ac28a87a10f36024437b87c507660c5484f858f07f601e42eb8555220509c60308bfe83bb0a1c0a341c180e600020dfc11b0241061e1528000828f06fc0004141811a000209ec1eb092d04c62d98984825b0e2c24f40f983820006143800081b32b9c7bc40998c5e2b84121400787b202da000c09912c6000400382f912de0acc47880d91cda25cc7bc87950cb603e41ee89710dfe061a07cc0e101b2000404c8963000e39b485f8972813303e404c41119d862ea204cc09912ea000408882c111e103e607080f902531e647158ba8822323c40fb800101f21e8437b87991c561e1c06c80ef14ba0244434811112de0f74302411192ca02644ba8833105e23e44b9811112d604a44b8844d14fd04a63078128822303642498419052225c207cc833105e02644ba80d91a623de4695896b0ae225ca000c00112c6253c07c8111055223c2088c001129e03e44b188f104d6038c06c8ec301f903e6003800112c6253c06c80f912e607747bc40f99d6609ac07180d90cae25ba022c03d0279001e04c8974800302644ba894f0002011400380d904e603e44b58c9f12e63de474b879901961e1c22d80c31a6a09c422286090a2625946db8331152625ba07cc0f901b1000602280d9129e00044b580f99a620c743cc895f12e5000602280d9129e000407c844520b223ca07cc04501b2253c22d87991ef203e2000c0d91c3a000421789731ef20c743cc845b12d50116003804481f3327c4b9404592e202644ba82b91c0d001e003894f01b2011406c885d12cd001e0a082c7000e03e404c89031cfe23fa07cc0d910e223bc82c88f3088a115422d905711e9026604c896b01f204b43208111088a03847638964825b02644b5841912e1044606c809912d639a44b9847b1cb6182420c897105023b3207cc0f911e1040e1438ef481f302644b5841912e202644b588cd12c603642498291129e03965508131200d030e1438504813302640a380c312c60364478810904423dc44a740998186258c06c84770d76163c76688f70f2a1acc0488bc901ca253c417827d0a5209f40618963055a036423b8ecd0f2a37d409686b70c8e192420f8dd5020620c441686b301221e6475d87971bc6357435d858f12e603e414e89690132184c20681110d350a7606c84771d9a1e6475d8dc3107e25944b383cb05ee0cca07cc0d908ee030c4b18ecd0f2a37d4156812d083a033c07c427d8186258c15680d908ee3b343ca8df5025a1adc3238649106220b447b894f01ca1e5c6f186b30d76051c4b7859104fa25cc1438563190a1eac13f872b18f63fc43eb81c718d109f606c80c312c611dc7668795025a375408081471ca6097e06585b084ab0a1c090412d81b2030c4b182ad15a1044629f84db05da02643c487b90b3e171c2e28111066e268a072c0d908ee030c4b18ecd0f2e357412a8609081a0bb480180310f321e1c3ca86b31bea295c35d82ad105a25c43208f170cca117c344868709aa13ec049809501ca04b212ac0d908ee030c4b18ecd0f2a37d41568127028e25c42338f1712e61a0c70a422188ee3b34101c7991c560ada0a3c14701b211dc76681dd8f3238ac828894e828f036406184930292030c06c84771d9a) (ReplayFast.packedGroup 6 0x27c44f6887112290156197836307c22ec402a854300c10156027805486af13f43768a570ee20d5a128c48f0a9a3e6a127ca0907a60ef453c40af816202bc5e941ed84a2093c0f644c78cb60992260c2c503d912fe281850903d90cce1e983d514550c6e3cc8ebb0f2a1dc47ec831b18ee0cca25cc31b201507a60f48f5e8963136c2b244af90ea176a24cc315026d125e6ef89cc892b0a1c091408982120224090448d850e3202244c10909070a1c21f447d82820efc5a142978c9a194414b81d50d59119e001812281d30a1c3eb400181d20002089c11300011186861800084fb09f4000429985320002062c0c500010046008800084c7098c00040fb81f600021ccc399000103260648000856b0ad400044558f520002059c0b300010dde1bb8000810b02140004451962a0002172c2e50001113e5678000888f16a4000443f9f420002212c5a300010d2e1a58000837b06f40004311862200021f1c3e30001108e38f800085430a84000441fa1d2000220ed07f00010b1e163800083e307c4000441b994e000220ad0110001104e495800083ab075400044098ade0002201c56d000106be0d7800082bf057c00041a3834600020d6c1ad000106ce0d98000810f021c000419b833600020cfc19f0001065e0cb8000832b06540004081810200021ffc56b00010806100800087f715ec00041c3838600021ebc57f00010f3e2ba800082c3058400041b9837200021e5ca8500010efe2c1800081d31a3435180e8853f0a7c00040e98afe03a2089c11304810ebe06983c502f90ea6143811e85cf15440e5401180220b9a14fc011053d0a26008828884c7004413140e9802203a21d3c01110090e660088c6c813f004404f438b80222daa1c4c0110a45029600880a48193004406442ff80220bfa034c01100d1058e008816282fb00440be41678022059a1c1c01116510dfe0088c5286ef00442c0408580220212109c01104250b9600882e4860300441804371802212ba1b5c0111f490d7e0088414841f0044107435d802221ca1a5c01110810d1e0088cc686630044696431580223be2189c0111ccd0c46008888285f7004484c42f980221b2a179c01120510bc600890cc85df004485842a180220a82175c0111ad10b860088edc858f00446f642bd80221e9215dc01115d90ace008835c854b00446fc429d8022372a14bc0111d790a060088e0884e30044712425980223962125c0111b0507ce0088d6083ab004469b41cb80221342012c011004904163a08d5d0209071623f837083770cbc29a4089810602240c5c0111df234ba0b9c1ad1ae9051660b8173185d04fe0a2813f077a0f1c536414587920f541ee8a68827f29f41e98a6a827b10b421d8359070e0d6a098c579000104660778653057a432a07ac89d109e03b632d815502b20b04077826481a3169c00040cf8232045c046c383000101ce0dd8000809b41ec0004045828604e4022802d8236050c817401f8022055c4cb401980221abc63a844b1be50046016804d09ce070400f8eb50292004400c8ba3088a09c2026c01f1d6a013400f8ba3003e004400c844500c207cc1fd8c3a809b070400f80ed1d6a01340a480a9003e03b40e08eb5009a05244658109174610bc24682f1027e167430b404d803e0504061402d803e0bbc31b90e6803f03b400f801100321dfc03084b9098200b40678531009a01cc0688131011a30fc07a88ec826303b400f877f009a033c14b88b8811b01cc01680d107b601cc076801f002200643bf8061005a046c02684c7097230ec61a83e10d321614620407381da007c00880190efe018425c80cf0996013431d8c42805b01cc00fc04d019e03b417981c1026200b400f88af115a229c452860f0eea228c46b804d0382007c45780cf115a229c307802d114a132c25c863b098e161471488a8803f00b409880ed003e16cc4c283b5027a1e8437b80ed0b662f24048898500470ed4302401f803e00b409881c5019e013426584b90c7603b417784c70b0a008c47188d301a2230c84e8d1d1a4a0dcc24b881f0f3206c43c3896111d5008e067804d0972132c31d8023011a07f4674408d8046013425c802d098e161400f808d0abe07f4673408d819e12c4462402383ea00b400f8131038a0f747ea87990f421e6c3c386f70f8a008c14e8b0a8047033c7f988c4803f04c402680cf003e239c47681c50c39007e026802d118e235406788ed01da0bbc00882f30046007c00c84e711ae3bec45d8f83190d018e0318b22805b3aa426384b9009a062c2c3855506de033c00882f3011a0a045d3802d0396051447141cb8996033c25c804d0c76130429890a91a4500b61da84b90982033c29881c1009a04c40e282ef01a20a1c0a280f5052e341c68c8c4f005a125c5e3879b0f8a17542c782591792334c0ef8d1105963cb445741c5809a11dc23d88d4828b04c4067804d038222b454388b903fa4432098c131028a062e4bb8000828b033c026818b11b6051426584b90c7604c42638587050214e438b8d2283173aa4098c2b309ce22fc06788db009a051446e84cb097218ec26388d90b0a38a207ac04d0a320a5a068c04d019e424c471407381a203b2026c0ed00e60134068c3e90261013602688a10382219c07a80cf112243d44444073838201cc02680ed01a20acc0c583dd076a)) (q (ReplayFast.packedGroup 6 0x10cc21a82610d9a11b4234840703ca01dc1c48a9a81630b3c0028d8c815b012c0b081c10062089411c822f050e054c20080b116aa02b40018b9917862da45c38b7b059e25440c18c9313e626b45d28bb90a4e092455b81e704e102c60258161006208bc021819916d22e1c60a8405080e07c2056c04b0062089411c822f0086054c2188433086a109c0588115157a2d6c0918a5b015a2b62091c431084e0d640298e92822b054c0188043045e08e4112804b01620a1c0c481bd02c210c42138123020e054c20289a70a12296c838834b039614f4555846908620ecc0a78d270e4a1c9c39e811503821004167828f13d227ac4f788650c2618343d385951551048e0a98031008608bc11c8225009602c409190711531048e0258031044a08e40a98043045e02c42188427020f0cfc1ac40b1838210cc21380b10cfa138c060cb5b108a2e12058c189037a269c0388189191607ba038c287153a2a7c0e08a9b01620b3c5998070816326b41248a9680e309d44d6404b82c200c41128239045e0a1c26a832f02a611ac2198435035a066c0d78b550d5a012c11a826100e22e1c5bd8ac9169209244d881a7069e2a9a038c0711722041c55f4071886610d4130807101621a6409181071576030455a412396ee2d04060c249137902c65d78107159501c655e81071701012e018823908d60a1c0d786ad044a066c5aa81ad045e0cbc0588071009502c6218842706b200c4236819b035a010c0a98469080e014c01281cf00ed01c621984270cfa01c4058810715962af456284f90cc628e2058c433086a0984213867d175e2e045bb8b4117561a64124866313bd01c65bf8b9502f62cea025c031045e13445dc403180e200c409184ff0da22a62018c28708da119c143846d006202c45aa403180e2048c01c822702a6101c0a784ff0da224fc5758b6316ae2da456a80c100620bb40378ec50e4a1b3c025851e824701c41188227050e0cbc0a98aaf02462d540a5893f000605441a7815b15e22e4456d8b99172600c426d8ce306e60e14392415b83ea0704118815b059e2b5a0adc15308d611a420281fb13de0bec0c7855282a3054457c818315dd05460a9893f02b605445bc8179166d05462188433086a109c0a88adf03062b620a8cff10e4a1cbc0a8824f03062112127cb8504922d120adc1530072101c291414b88da01c41138123155e00e41188469080e10cc21a814b07121b34523826082470a1c23680b189ae048a038c0b100e22aac0588071175e13fc26b8b5516da0a1c0018bc309b62bfc018832f02a624fc5718ce30e4a35e417e8373176a0d3c5de833f09cd02c60d684fe80e32dbc27f84d716aa0a1c0a980711722000c5d684d90d3207ec69c87af0e46338c56e893f154501c627f8287065e056c57880710e121d44391828702a610c4213824f06aa2e4c49f80b115b5093e26b8b55050e054c2008431084e070400181611732141467184ed15b624fc1ac415b89be13fc26b8b5502a6000c127815b08161a642a08a91127e2b34671872b0dba12c42b083730b9e2bdc1a78af889af1354851424f89fe00fc14384d502a611a420084070382000c0d181610a1624fc2828f15049e0d3c26b852380a6147e040802489af135c5aa45158a222ada26bc5c3178a135c572424f8802109c24f824f176d142e0e084010862109c1ac835509da14160fb81fb14a1052e0a58abd030605dc5629071156913fe14389aa89f32afc34c8aca820f136c1bc810689db178c2928ab689cf2ebc5e184db1786173c57184d78a8211b4671872b0dba15841388179042913560a9846d08d210142188433086a109c0e08141072a0a1c1bb841b045e08e411284d706b219f419f84d489af10cc21a85090a4e135613084e317190ace819809f0565134e028805e89a32e1c0bd8b48899f010c01f812480bb10d4218840700b91336170802c8997024477044ad85560b543a1874b1bea384c8038df0890f409c7bc44598c9e112c78283130cfd0f0e345829d0d510abe80c82d484a303841568e4881cf039c15741878d260942062c18701890e3e1e1838e84bb11fc12e4033806639ca173c15705cd0a660508298869b0a1c1a640c9810e03221e0c3c10db101a60aa8068842703bc109445785ee1d9c3bd895d1add0ede1db90d486cb28040d489f6855f0d9422c8457055d0d96243864b0eb60d921d2ce5500ca08040fb8c2886eb00b40658a050efa0dd41648bcc823b050c1d2811c88eb04240a1810287df302416a43cf899a18ec120405d80ba00921b6c3ef0ec21124221836d0df20ef60a083fb072d0db608d814107f608040e1427196922d3434c8b3a842b11ac2348475119e2e52105cc3518861a6462040af987602bc1b68bde830316cc1f481811fa1072606b80d30049060675281808327034c06b801e8303064c0e481db03be029c03a83e90236055c0c0820b1b5208541a585ab08e2048c24f8d85043a0ef210ac3e9079e0dfc138843d042a0992138c5b307d20fec08d83ab08e2048c7498271201218fc25b83208417046c0e180871392007a0c0c1c90b660fa42fb81c1032607240ed83e90262060479b877f096e411c142850a830307041428180832707242d983e9033217da002c7230dc6082c1068005095a064a23acbbb177211d21dec42d21410b9e28182e680c3) (ReplayFast.packedGroup 6 0x1b614e8b1280a7046c02e81b9001e0aec0ef806f001e0aec225864f0cfe0be4029405d802e046c02e82391f650176007805d0896193c33f80171f3618cc2a2828080bb08c400b405383c23e6a00ec5510a8a01ca00bc01d002e19dc036801d002e19dc00780210896046c237849f00a6362c6b382db054e112c24f847308d6007400b867709ba008408d848f05860afc02e8b13156604b420d9005201e015c037c06502750176032805d041628d44de81fd0a190176032805c80db008408d8e851f361a041cf81e100e5014e25483310b7e107c1fa401d802e362c03280530896193c00e8cab09ba046c6b382df00bb082c4f940538cee362c00e84e90896193c65581f5002e099c26e80210236091c2378473093e0194029802f07ea16fc36382a704160cd449240538896127c0078021058606c425483f503ae0e540878084805f05041ca401d9b1619dc0fa801704ce003c010864f08960cc429a82a705b2074c3198507058611942ce80df1c9224544f4830d13c9005e33b800f05f2091c01086770a5a149c0078331070607846c5844b09ba3534589811b00e6086c5cd400f8042112c08d815902a6055c0178d4d00a62c4c07c800f1fca045c120400f8236112c0108053005e35340ab8153162603e47f28117098a19cc00b800f00be3a8c00e877f01560554405817510ed014e31584dc805f055c0a980210896046c593802f011a01cc0968b12805f3a8c0fa8b2702ae054c0ac80210c9e112c08d8f05094610646b383b5005e41b458980f900f2045c262824104ce18242df86c7054e22544358053102e2054115881c80a70cd4431402f8896193c43b886b061a202a010c64f0896046c24e8e751e0a359c72a802f002e130c010832d00a6179c2f78f9b0d8e3e7c232825301e5014e0ab81530042005c3278073019e38f4262846504fe03ca017ce5508963c1473a849d0c9e046c24784590626381433b846b04663ecc017805304020194040805b17be05fc5f14053805e112c73a864f1c0a046c22c8f05062619dc1198fb3046211ac24e848f0102016c62a402f9e0a0c4c3278e050d2219dc317809b06be046c22c82331f66014c1188e550d6200bc02e85ed00ca32dc6018c05181601bc270405d9e0a0c4c3278e050d2219dc3178310805f3c14189864f1c0a1a4433b862f01360d7c08d845904663ecc02986930502087c2398e550622024403285ed088e02040f7816d017e01740bf8be7183e00bc60c405d98562fa460e802f805e01bc2144053838e36a42f9404b899a04e2023c28701b6106a018c1090c420b8408f4029850e0f0a002c005050e01b2002c031008e10047948153086610d421381c100ba001418b81a500520d240258239044a19f402980c104c2138a029c46d080e014c0128c8b209500a6018800508023ca40a9840506ee0e1c02e828708da10c4213835b0a12106c2198435044a0984038400580621004794814100620a1c002869709ee10cc2138343009608e433e80b3016200a2025c031050e1004025405d8062011c2008f2909ee054c2368407045205cc03b819b06860d1402e81d1039e2adc825816c80bb11b408381d720960172083c43108661452059c405080218ec5e540b18d322f12056c46d04a9001614380050062100411c804a800b01b4002407788023ca42348229035a0e4a036c03108023ca4236822f08350016018800508020894025cf2908da106a002c40100623ca4235800503ea0f2c025838707f601b403b80ad170a2e0c2e98a34815b012c00281f500da02c403bc40100623ca40a9840506ee32cc284807080db10040188f290096054c2028377086610d40b5404b880200c4794846900960e4c1a28aae8097100401881411e510016018804b08023ca423581c1079601b45ad8b5d16ae2da40cc800480db1004794846b079610cc2138229035a0d0c33e814d1471012e5c681c10aaa00c402384011e5211b42348433084e2dbc0d6819b068602cc33e843f09c6084c0a4403189aa0a1c018822f047208940e0804b00da01dc08380ad16c62d745ab8e4d022a0de455c81a3000b2d544f9828f04d2001439c411584ea2932056c4d5050e00c41178239044a012c0368077020e15540b0815308da1014056818302ee085413885090396048c08a8197156d048e0fc8aaa822b41c40f386cc815b13541438031045e08e4025806d00ee041c0e0812303462d540e08123029629340568b91022a2a7c1b9834f1725052e16781171609048e0fb8555149a060c0918ac117562a8c1a781a682470dcc1bc8ac3158a0d3c546410783822dfc5ad8b8117161a640568b5503462af41bc81f7149902b60c6828e80db00c411c822f050e11ac34b86ad0332000c5aa80ad16fe2af4036828f09561ce2056c46b0062089414382390d5a054c20281d5045e02b4219843504c20704058852709c502c60e08433084e19f427140ad88d600c414382390d5a054c20281d50862109c284810680ef00c4112822f086610d405686cd04c201dc0ec8b5480ef10cc21a8031045e08940568261048a012c11c815316de01dc5c58b8716e617f4091820d134e1cc45c487270e2901de0188225050e08bc056804301622e640018189086610d413086cd08da11a420381e500ee0e2454f411583062e52058c245008602c45bd80030312)))) (q (q (q (ReplayFast.packedGroup 6 0x42443580311c5e032c6aa81d5892a074e03c8081010e17240dcc09102cd014e02989ae832b073c029819513fa1e7c4d741958236001450081cf03fa014c3ae89ae80a7014c08dc0311409014e02980bb8b1e3f2a029c05313f206541e485c303ce40e2029c1cf00a602ec0ca909d13fa06a44fb886b02360f841b189c9088631441d38ef28237073c02980bb032a42744fe81a913ee0f841b1814102360d3205dc0bb032b03b448b411b88e63d4a05dc0bb000a280205dc1cf13fa014c7bc80a581c204a2029cf3b140500c605d803113fa359c50080530b8602ec0e781e703b234fc0fc4053806227f40ea81ce8063074c53a8031039e02ec4fd891708ee0ab45688dff0202097c1d44031832a014c0e780bb02120ae41d4803d0196034c69587950f3238ac59e886b135e00c4329827f054e02940f24053832a073c249805303a602ec45b811b083a118418081b8832b073c2498053140206544ff41d383a607fc4ff8917039e07f40f041ff9406074c05d81cf0d0a079c3e781f99ee626ba0f8c27f04ea31ea0e9c1d3032b08040ca41d3839e0e940e94195839e0e944fe81f1017606544d7827f04ea31aa0f8c1f7039d079e0e781fd13fd02ee0e781f70175079661389f88177073c0f2814313fa042405d8195135d02ee4fe8a651dc227e404883c7017641bc24d41e5922e073c0f0c27504a2073a00cc62b047a00620ecc1cf1f22245a0eac3a513fd074e0298a0082371ac40e7811b13f9074678885f50d063df20e7c1c113c907367b5807902b5071e3048412836f06dc0ad82f28373170c4fe90bb13f1014e32f86b113fa046c08489fd10d6166c1558053135d06ae0658494828b0ab4174400b8016245a020c60f0399002e0d589fd00162efc7bc400b837227e40d581c713f6002c45e8f790f420f1c37b81c1054e042406d8047088e05e41f98079010205140b382cb1d9d002e15382ab038618240e0810901b6396c8738179085e010452e800b135e21ac4e4809a839b070c78541c78c1e09e47bc87990f0e38ac7a7850e838711ec0ff82c91b8d06e60d581b9135e03b607681bd8212014a0dcc9fd021227e423d8f7901b21e5c304860f0e8227ec06d90e7092a0bd41e3807902820df44fb41ab8356245c13c89f9005a032c0d681b9202a29841d2832b14bd06e61ba8e41138906b60a18567135e00b40658279202a27ea0d5c475122d014e2238052834f132c05b41a58a3a0f6c19b419584d612b2000c44b1e0a18ac158800107e9059e0848166813b020404e81951ab503060e080c107a60b4a0d1c9b907ba07ec4dd82770a36126c25787990aaa1e1c67a8609028d0676153804a833707047f482ad14760c3c13c80e1147a35c48638f131db228a20ccc47304a9063e143825681e70a1c0794077850e01da0c6c287164901fe143807e83130a1c8624001850e0002018c2870061061e14384ce82270a1c08940d1850e03420c1c287083505fe143841482f70a1c14b4089850e0222026c287009900661438018820b0a1c0824179850e0b42046c287011905de1438fa682eb0a1c14f40fb850e03ea0b9c2870b7105be14382b482db0a1c718416b850e113a005c287001505861438f8882bb0a1c0e1415b850e3eca0acc287083d055e14390b282ab0a1c5c74151850e30f20a7c2871781053614381b882970a1c1254147850e1aba07cc28701f101ce1438072828b0a1c682413f86ce3fea09dc28718fd04b616e8500824b05641204123850e049487b841a82430a1c58b411f843a1b6a08dc91714023efc5024115850e12ca087c0ef1a5d041e14a81ca81e712ec264858500fd033e72487f305a901de0f98077039103061a08a488167361c4f940b184b21b22055c13f17ed026e18a836a810b0af42634083857a0992000c6af00021aa203fc15302ae01ca03bc083024101c61d38e39004901be2258e3a802f192c139860f04ba1e8c1b9801680db09fc3c740539392014a02ec3a70b81014e0848370805705641e7402187a602f4379879b1a5100761168ac6802f19040b7400f94860f6452040059e0a001400b800f0042193c08d801d00a60a0402e86730466091c7d981cd0b760504015405d9e0a112c00b80210c9e046c33f828d0c66142414983f508e6106c11c814480a71a4c123401d9e0a112c0028017001e0084327906d0b7e1b1c7cd81d30d2616741928280800b005c00780050c3e18bc596400580a6046c00280730386112c24f8017001e008432786c71f361a4c0ec81df02820074339828100570c94288401d9f3611bc00780210c9e112c0d5867f068e0e0c2838cae800b112c00b864f000a08c433f4005802e13d400783310ce60014225849f1ace014c010811b0c62187c00e81cb0c66140c283828d08de1be401581df07660fd403f83948057005c339800f09ea187c08d844b0946014c6b38005047200740e5828d0c6611cc247900500ba00840a380650022106c614802b149601b46178edf04de26e2036c1fb146900ae08d8c2f059e30d200ec48f097a1a4c0c3838308e20b9c0158146800b005c0078021023605740368669003a00141cf406d802e193c225867f04620574029811b00e611ac0f08e8480bb046c42c4053802e003c010844b00a604b40364053823601740dc80530896193c6558017023606747cd82331f65) (ReplayFast.packedGroup 6 0x5040748a231cbe032c0ad8f3881d3036c18581b681a318243078e8d1445031e1018f78818b014c0fb8275000203144a389490d0a083406740c580a607dc13a8251146d029651580a5213a28ca052c9210832288c5158053014a34c2032c0e1175100060008052803b0ca42de4001803a051c1df83d71242385434680c5145600040ad8003022604940ba806514663804782844b02f6085c19280c708c901960d48a0c8003032c490801d028e0efc70a868b018a0344515820d1466380400080a70efe019461b40d1828a06a450940019c0200044dc899911d1031600e8e150d16083449084930292063406280cb01d23f3a00ec01d020e2484070820d022100764908107145600740708a750c56034409184490efe127c4a283b500b1048e5388a8100163edc17b8065187103460a08d4d077e0344091818e803b182461281a9142605046a683bf01a2063c00e8123888e3eaa083c609124205bc31186350c56048c09e810703522302083c2ef020d04f647082c682471a2c86d816f024623845968106824707ac76687990f0e288479c89b8820f0b9413e40c188de0da408340ad87e2002a055c3eb0015023650989271ea228ea042c06500763c4c0c4408384f618e203bc3e5001501d604b877318420edc3bc82cd0dee2c7a02dd023145501665d48e950c09015e0a08122809f01e418f401f82be01a200ecf3d01b605e200ac3ed0015003e18f800f006e013a007c155001e15dc18f801d045e005200ec00f0aee06640bf808d063e0164069822f01ae08cc0ae814d003e152c03a81db03c6015c5f9801d00b6021432781d880b7087c7a2865d0b9a0d2c1bb8f7e80b335ac007401d8d92099410f400f97de00740aa8267063e035c05680d301b6073c00785770332020c046817704aa01dc09f805902b2077c1d3816b03ba05341fd82251eb2016c12c813d06ba086a02dc26702c6016c2268228803b0c7c06b80d30aee02341d38bed063e099c06b80d3001e15dc0cc808303be0774055848d059e03045fb801d07e5055618f80d701a615dc04683c4803b0c7c06d80d707f61d541ff801d044a08e404681550c0e0bec5f781b518e50556216843b1e5500760078577002b077c0a6400f830e07740a6831f01ae0234007807709120052007c4f1001e05fc39a801d0aee151c65d86d4803b0c7c06b80d3001e020c046810f002a01dc055400f97de0554041808d063e036c0c381dd029a0fec1128f29003a08a4087800f009a072200ec17121f2007461d4187863e035c2bb808d00ea064c0c58059001e0894279417183ba05342f48236802b003c2bb8059063e08940b8400f82aa0024056857700b200540098083011a096c5f98bef03de087c1d382290c9e016c226800f054a103a0bfc083063e0954239810b02fe061c11c84231e2204c4055817f030e013e12a808d009e07ca0bfc08304aa042c086808d063e05fc115841d039202ac027c04f194902ae0468577074e0fdc05540839fca01940df810d011a0c7c0e4823d029a05742bb81db010613944304083811a06fc004823d029a15dc0ef8bf303c604e40ed810d063e379c17f842d043e082410e8082847b08f46f3844900c908f618f8187037e08bc04681f3044a2fbc2bb80591ace379c3fb8228846b07b40f28053026a255405042318212111c0268300845b3c4c005422b82820efc0ae422781ae00d418f411f8412047c0e44209883a0a2201ec143027200b401e804d075d0606191800a82c31124005413394f6002a039c0eb198a079a021c36d028202340ae80730a5e010a039c14103ba0574046836d03c61154021c1330246058402180d3078a0522015c209044d006e0c0801b0056080403941c1840217d40f181dc803b070400e40b3838202ca007c1c1001d01860e08060845307042714179838205e2113c1c1047d087e0e083508437070419d42158382324a106c1c11939082e0e08c9a83ff070431641f98382361a0f7c1c10e3905260e0814883db07044f441e7838227aa0f2c1c113e107860e089ac826b07044f340eb838227b2064c1c110c502a60e08914814f070416240a1838227d202ec1c113e5014e0e089ee8037080419081c109d6054c015849d07d2122c10085b30302077401f805d080e006c6e1832308923adc0f08a5b0981006e0c085b304020fa478281530036014c0f7401b805608040c081dd0b660fa40a9803f00ba3c1424e80a90382042c00d801509d6054c29b84bf039203ac162402b814207041f481e50bba3f4425281810bd6053408b8131014e079c09a8f37093a127c782842f00560324370824303da0b12050c3e903ca17747e880a1014e054c001849f08560eac23881c90929079e1f481e51e0a1dfc2f58181097e1af20f2c20106410786008837f088107660e08284839f070483c41ad84620b5a015c4bb02a600aa0cac1c104f22452094c4a10015046e821800a80a733f425b850909d6072a018c51903fa09e421b8c670d321d7a005c031023604a40058eb31405002e094803100a6046c0e789830362002c500412980a6245a018c03113fd014e01889ff10d6046c02982eb1405014e070805313fa073c0948f7880a7046c002836d09260d92018c195122e046c0e7803113fa00140168dd71402280c06d81ac8063073c2e181e700a6038c1358195122e)) (q (ReplayFast.packedGroup 6 0x3c0c09b809f143500c601886df031228ea018c1e5014200c409a806500121afc094839d03d901960f280a10d2e170c23d83dd1a56322443787950f2e1e640ff8df51bc61e1c75d8e2b02ba268478d8214806306a43428d2b0f3238ac3cb8de31aba11ec34b836f0abe323c34d860900ca0794072814f042900962e180f500aa030c0128009213a283c1e880311912081c1fb4031804a03740a440258186015407a8025141e00c4388816300ea0f245034025817601c40b080c3092606a4446865b091e01344e4841d01a60af401283a902223e3a069c2bf0cb6047a05dc0c3092606a405d4075830201dc2774071818603d424981a90abe034c05d8493035201d450d888d009a042c03c80870b6a1bbc7a985bf020a11bc2398071144a03541d4410b83323d4a069c1fd01e9030e07a805501ba2464491803107aa056202ac0f501ba01544058923032a00c40fe81670282030c08a849508e2042c0bd851907b6176c06987c882f705840558391027a051c01240c3832a030a0b3c1fd124605240a68c73191e06cc18f405580aa3bb424140318abe03d406e8031123207f407088470d320a2a0a6c2790187032c72f80db123900c60a080f504f2037401886df063e032c72f80c2806303d40a082790aaa037402a81491686246c01880ab1f5a0e5c0c1814d0196397c48e416381ea05660fe866d0a360eea05dc0f503fa015450780bb01ea03843e48db1175102ee05d8b0a80ab03740a480e101ea07f402d871106ae015450d413d827a196c24780f102221194220840505e103d606e869703ca02a407080f5001206a409a812b02b205840968215108d0566242813b80aa07b2096c14d082d04ae06580db01c21a5c0f3821508fe3782092c0e10a9204ac0f680910302359207ac1e501ba02a423d88711d9a1e5c6ae80e501d73bb41d440e5819639ac06d81e681bb196c358824501ea0b04111804b0d8e0244004858f1ef236d43cd846f0f8a03740fa81fd14ca083c0f68159077204d206ec2450d6203d4160804b00120f7411181e30b1e074c2eb855503ae077206cc339078e04ec1658c7081a736c43b1842081a3410406e87bf20aa058c02440b18b1e02c2063c0d1124d02f603c8494814b02f465681fb03da000409f818a814705241d4405b82c202ac24f40298872284a009c013018e0022009c029002500e60a68015072d004e00480e304d635c401c8a390442289c06d8113082e38640a68609002500e600484191db2289a014c00900b60ac415b800904d6038c6b8822d1db2002451480e51449004e00480e304d635c4089845b01b21e646948a108013061c43f8029145a002415b800104760a844db400d84020002004c029001207645178125002500265178013001a028c0044013805228b4075891f02921b7a004c013001200a451680eb03ee061c43f816704460a9c0bd89b6801b061c052805f001a035c11380350072056c0a48501025a07a411140a5805237bc516402981d609d40fb81870c9e00a448f814901c2392415382a9136e09fc25a8209083a004c02f4029805204944db4029821203ac0c3887f0586260c0148183088e034c052809a831705540c0816a830f03ac5188187123e06260fb82e2830f03ac0c3812502fe26da0c3c87f01d606f4295412590fe06f2015ccdb000100a6358805b024a28b450580010232247c43f826b01c606c40148a17145e0d84240802b1d821daa0bdc26b07dd00ae02d8a3100020f540bd802b00f225fc1c08a2f0aaa09f20bdc05b0002046448f83d503fa09ac07182a71dd206c45178a1707ee157c1bd82f50782041c82880590e0202443e28a5d0bb610f4289816a824b08ec000402b800204640fe826b01c6091416a87430e8e1ccc3c38e2b024a04e449380050056248a092c00103fa09ac02d8119123e0424092402b8c8a37ac510824d01961824015412583560aba08cc1fd1d0103ce15481fd04d60b543a486f30e8e38ac60488870202438c74d80cb092a01e40c180f307aa02f2079ca13000a283a061c0c312390316089845a80b7038c000826b0cad014e08481d4800300044dc805b018a28ac029822114ea288a05ac275016a0b5404882a714b9000600088850379016e00081090312060c0c480c5145600040bd8053030e239407988c1098a049447481f50666099c30484ad00b6070c4dc811911c1061e51a80c51456014c7bc87951bea05ec0c389b91b3628da0c4c88501b6034c06b80cb000203140848a2b00a6062c24381888317031451580010212014c5418d310f3238ac59e818986e226e20c3c1bd000105ee00080ed02f505fe13580e303ee39220bdc001137206c40628a2b14320f1c0bcc7f520a1031602980010212050c01681391cea2a3c0658079085e0ed409b8091016e1bc47158b3d079902961b3809c8003014c0008a35124202940298001018a28d20bacef301223502021c3fb0085054e240845681d3194c07440b38d6202ca092c153024905c619783f880170d6c005416b86a6002a0b1c309001505761ef800a82ab0f9c005414d8606002a0a3c3070015051619e800a827f14bc005413d860a002a091c34f0015044e222800a82230c9c0054107889a002a074c0ef0715034618780a0818b031400280e9137228cc0688f1e81d324840628005146622147a88279141a) (ReplayFast.packedGroup 6 0xc40128001002a008c02089231436080406c40418016011c00a909d029a03ea018c017008e001c01887991c5605042498149063e032c020800a808f124c0a4800b16561e647158141063e032c020c0ff01ee09e40708922806334ac24d8001078e0adc2be401781da001a005c01700ba001c00580c90541005e00381e500160094000805b0012005c05481090ace00c40658117203602240f34031800e002c00b80a90446024408481e5004a000402d80091ef21e8437b8031026a07340f2800700160094000805b0012005c05483d3044602447bc87a10dee02da018c49500f202dc1ec83c703da008e0c08fe0802f0794003800b004a000402d80091ef21e5c6ae887101ca005c2c785af20c607b200bc3a9020211cc71982a70745002e0f281e104e619140058001002e1fb401181e70226116c2f0402384e63f0200bc1e10016079400b800903ca001c01180a9035204d40b7805d130204ac08d81e6804709cc3228dd7005a11d402e80cb1f02079a00bc001134a0782005c1e50016005c004400b800e079400582b700ba09cc071847b2075002e15b805d001a00247bc831d0f3203140f3400780620024003800b00ba0104000813103ca09ec02381e101c6416442e8ed9026a008c0f340478016011c025c0c90379011e0188009000e002c02e80a103ca02a403080e11e1e109484d820a808300c4004800b014207943208d2b05061e62018c007001601740f280c900b600c405481430272012c2448461010e0a9c0be8091046208d2018c05b0002124c05081a9026a11f40f681ff074212141e490f3024a1ddc22f87fb1e99003605681328017001c006800900620e9400081fd0082002c44680710212050c09c804b0912118403c8087054e283c24c83d5012202e43768c270462286a005c007001a002401883a5000207f40208f91008e002c23e804c801700c40068009074a000400381fd1f22011c13c86410fc20584020891907aa0164032891b0302002c28990850fbe1bcc3e285d90b1e0a441d8406581060002005c16b010a002a02cc6410fc201dc026c0831235011e006800900620e94000802d01961c32020ca391f2234fc1c6892480630034004889d1476001c51e8031124e0384046836d000211f450f8039812e0f2402c403184f2042408e81430272012c0008489009a01e404382a703fa284c24c8e9f07aa024437a400d800e003451d8a3d04f200c449381090072125406580ff1d7238ac23c84770f32284c5148d2b16560efc01180008073003451d8031124e04242498013137e01e40a08a131a520f4c3d086f7034d00c624980e103363b0c287400d801a01c42498013137622340de400d8926004c00382791f7e190400689250292109403d8d2907a6023c3cc86091c5605b405180cb1df9003613c800d0c82190a006c001021219047df82790926004c0038201001a04c403f81bd088e21344288031045a26d41fe8d310f2a1e646fa878710724214304860b0c22144c78881d10d0611bc0aa80151e2e1ad404e89b313620a9c27d87b5013616644368b2f017e01ac3c5403196560f6414d87990f0e3aec71588391e3603fc20589b48047050401c400d8212124c0098007137a29947708a1d01220f1c04f849a800f00c4000800700ca002403e808b001a0104011889d0379008e0778f790f421bdc3cc87870f2a37d478586411e5e0a9c842858f14ba144c04880230bf10106018800700ca0024009807d0116003413c81091ef21e643c387951bea00044df80410c823cbc41c89b5210a163c30480db008e0544580408b80fa001c0328009002600c44dd80010212132c7bc808b141e0f4c04fc7a10dee1812045c10907f60f8c0a08a1b078e080477081dd0122078c18d80150bed01f6018800700ca0024063800100fa01c2044c0db092901f60048f0b054e08040a4812080cb001c01883a50001001e018800103ca001c02dc493002f04741b680a9035204d2003c1e5014219040fc803100021a5c004847b1c963de415387950f2e1e643d08df50e82378c3c386f71e5e163c00b806100b6078407789c914ba024400382150d3619942aa85130be617c40fa808a800f024408480db092a01e4003810901b6125403c80c90226034420b812d013e0bd409a8c4503d9016e7bc87990f0e11ec6c890591fae034c0f34017814219040048e4b054e032402d8109021e022408181e1026a005c0f3405b80123de43cc8e2b214a02a2018c03100ca02840f2807d0012050c0548f83026a016c1ce813a80fb079434b847b1a561e543cb87991bea378c3c389a10c12085410c80ba80cb00c4032807d01860524493808d0e22016a03ec06500fa00c2069c609017501f6320827903fa1f847c8807d0187050c30180088177044c72d407d8292058424f80ab00ee24643b7891a80cb00c46318a3b03fa1f3c4dd806500e3062449140658212050c0048d2b0f2a29941518ee0806300c403281e50152028424481350ede157c0f681090192107408182b303ce0a9c0e2406580621a5c2e1806500e2249c08484890206284c62f8a2880e309e40fe8d3f0c8201c403d81410912053418f407b92323dcc4d8407198e6157c1ea8c8f08a2423c0d7819f00f601f428b8c65042231a2032c1fd00622234631892314761f3c0848489083a26ec50789c901de))) (q (q (ReplayFast.packedGroup 6 0x1c005890504fe112c3298099054e3804492847f1392202c00180050ab601b40b48019161600a408a80ab0732055c0e380688033202c0058905000e163c2cb891b00ee060406083aa802f003c00480130002001c2258005039e000c0fb827500161d34390861901fe032c0168ba901be0384482880b124e194c13f8e010132249416a82a704c6156c0368559092a13fc0e58165021a11040cb8185003e060407c891b08123c0c21c40159452094448e4013874a000a007c0070832000c007801307ba000415890610f421bdc001800f021207dc13a874d0c322ea407f80df019602f405a401383ee09d424d90230f321e841538e2b0dee2ea430280df0fa5003e24980070832000c13a814903e2002c32c400d839e09d4329827f096a2c0c00b40038016001c0f0800d026a004c00483d31a521e8437b8015001e079c0018b210322048c0838b7d0c121e4c0658019029202a418f807901490066005804b03c1003e20c80068007003409a80130012001c00581e10ca6032400d800f00f200fc001802103f600040408011056201a4074805d035a05240b9400f8036001c00581e1002609fc329800f17a205240af8212801f006c0098009001a04d41e980070016078413f80190ca6057c00782130291003e5fa800f06f206bc5fd401b80260024006813507a634a4003800b03c209fc00c87a10dee1e5c6ae847904da041c00d8149015216c405280cb009d006e0068135002600241e980070016078413f80190036194c109401b81ae021c0244015801a04d4009800907a630ec0068135002600241e98007001607843298b21020e00545838b09002f0144113805e802b001c5908107001a04d400980091a521e543b8800b03c2194c0a48491021203bc00a81ed1dc20244645855d1db600ec0008319027e05aa00acb21002a060401b803509fe1102009c00700263c1200acb210302322c02f83ad08d20142009c013003601dc0008b210a3a30fc003800d002a10640d04015802601dc003800d026a005417b8016802b004c03b8b211871004e1da8007000a07b400980ad000207fc0fd90391d4602a2009c1ed000e112c006800b03c2194c033811d061a02a2006c00d00120db400081fb028204e405480e1002602ac1f0835703d9004e003800d1e0a0022006c007001a004c59587a10dee02442ae8869000207d40214013801a2c84721849316561e6c3e287991d760f640a0800b03c2004c00a800107c60fec0f684b9005d00562e181fb0a3a06940b88f990bb100360a08493000e002c0f08653001a00040fd855d1a560f7404887a10f361bdc3e28013002a05740f684fd1dc602a200ac00103f6001c083800b03c230ec1c983910aaa051c0a285d700be0eb409e81fe802711c40bb8ee1029100360838141027e0fec00a820103820ef41c980af028e11a423184d28017001c0058013001a047400482b10bfe0172006c013000e02a400680051b3e002402e847b04de16da006c01301520914050821f001a3fb4004400d8026002c1b6801b001a04d40f68097076d004e00583a50025002e003800b002600141228023043e05fa011c00700163a8c009400b8016000406480a9004600f4004402387ba05e200cc0070832079c24982f51e5201cc290849680170004003800b0012004c7f680a11b3e017423d90fc802f10640f3400b8002049c1228007000a087c07980a1025e07b400580771e09002e0798127048a001c002821f014204bc0f68e570df6029c07183db1f8a03dc073845304ce032c18c801921ba017405981e71a76372422e809102a6359409a4007801600ac00380230016001c009802b004a3d441b6801b001a0e3c50340078056009400b800b000e00c415b89bd213a00240d4836d136100c600b802b0016009413c8007000200c47a889b102de26f438880ab0072046c4da847f0c1e05040c18157020211c43bd817514ae15244d94039801600c4012802b002e001c7a889b102de01044de4031802e002c012802b001242740d189bc8057002c0128279002e001c018802b137a213c48282b70d16375c000800903fa0f746958a950f320a9c3c38e2b00a6032c58886091e2215541eb840301623252015c00b004a09e400986450072047400081fd0fc2058401540398062001c40582c7124900c6005802504f200c401c80130c8a04741b6801b001a246448d8eab123a3c7c304839a807300c4012800b04f2005c4828039001607dc08e8009002e0424005802504f23de43d0874d030626c41e9847b109e0b54153849500f2021c04081b91f9100c6012800b04f2005c00380010062213c482810903fa01140168009152a0a9c0c181d31362056c4cd8062808b002c00b8025008309e401cc0cb1cbe3c62018c00104760092015c2790272050c0168079094e032c1da8deb0e0238ac379874701723ccc16a4025802e002c003888d1376004c01280451245009600580171376008c0058017137609ac009801b1436308400640238232000200bc017000e336c79d8001004a28e200bc0070056001c79d800b004a09e40118017000e284449281a91f0611e481080cb01d5008e003802300120db40b78001004a00c451c4025804a001a018c02300120db4000800702de005c0058055124a0384388807500722872011c4930016005c0038149008e) (ReplayFast.packedGroup 3 0x392437d8701054e295c37984fd143e0a64144802701ae057c22384130132040423886090c3e3bc46ec840d0122024c04a80cd003a081436b81cb0e4a1c6429e81971a4e00cc6504011801e0024003844b000607dc13a800b0022050c016800d0196213c0ce82ae8023000c0fb800f001209d412880170f06001c005890504fe3804492847f0022032c208860900dd00460018275001e0024009800103ee0944003800b120a38044928685019e0a9c00b844b04fe194c40587cb0fe21e0c00280990022156c00c8b210a3a06ec61f401188fe001c13f800301e200440a584130c12103434d82f50aaa157c02b80288033)) (q (ReplayFast.packedGroup 1 0x540a1800c8003005c3c1800f0012004c00080070896001400181f704ea002c008889d137e227c44d865304fe00347008143147a249c23f80e101fa) (ReplayFast.packedGroup 0 0xc0fb82750016001c20c800f001200142258001136a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok26801 : (runProg 6 (evenMask 217) (s26801,get4 s26801 0) p26801).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H3_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z4 := (m.upC 0 0 [1, 4] (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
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
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z699 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z708 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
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
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z994 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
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
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1562 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1564 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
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
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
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
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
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
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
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
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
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
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3958 := (m.poolC true [55] [16, 32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4469 := (m.poolC true [26, 28] [16] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4517 := (m.poolC true [28, 35] [16] 0 0 (by decide))
  have Z4518 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4519 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4525 := (m.poolC true [28, 38] [16] 0 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [15, 39, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 39, 51] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h12 h16 h20 h22 h29 h44 h64 h78 h84 h87 h90 h93 h110 h128
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u20 (R u12 (R u8 Z158 8) 12) 20)
  have u72 := (R u8 Z353 8)
  have u76 := (R u12 Z565 12)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s26801 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3958,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1231 87),(R (R Z5722 u29 29) u93 93),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6779 u4 4),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u113 Z2924 113)⟩,⟨⟨(R u78 Z281 78),(R (R Z4536 u29 29) u93 93),(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1446,Z5857,Z1446,Z1446⟩,⟨(R u45 Z2337 45),(R (R (R Z7369 u16 16) u64 64) u128 128),(R u45 Z2337 45),(R u45 Z2337 45)⟩,(R Z3104 u128 128)⟩,⟨⟨Z618,(R Z5220 u22 22),Z618,Z618⟩,⟨Z1756,(R Z6248 u16 16),Z1756,Z1756⟩,⟨(R u49 Z2588 49),(R (R Z7775 u64 64) u128 128),(R u49 Z2588 49),(R u49 Z2588 49)⟩,Z3436⟩,⟨⟨(R u20 Z1004 20),(R Z5480 u22 22),(R u20 Z1004 20),(R u20 Z1004 20)⟩,⟨Z1967,Z6542,Z1967,Z1967⟩,Z2779,Z3713⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4242,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u90 Z1338 90),(R (R Z5738 u29 29) u93 93),(R u90 Z1338 90),(R u90 Z1338 90)⟩,⟨(R u43 Z2223 43),(R Z6819 u4 4),(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z2978⟩,⟨⟨(R u87 Z342 87),(R (R Z4552 u29 29) u93 93),(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u90 Z1563 90),(R Z5998 u4 4),(R u90 Z1563 90),(R u90 Z1563 90)⟩,⟨(R Z2483 u110 110),Z7413,(R Z2483 u110 110),(R Z2483 u110 110)⟩,(R Z3184 u64 64)⟩,⟨⟨(R (R u78 Z721 78) u110 110),(R (R Z5264 u29 29) u93 93),(R (R u78 Z721 78) u110 110),(R (R u78 Z721 78) u110 110)⟩,⟨Z1807,Z6332,Z1807,Z1807⟩,⟨Z2649,(R (R Z7845 u64 64) u128 128),Z2649,Z2649⟩,Z3515⟩,⟨⟨Z1126,(R Z5500 u22 22),Z1126,Z1126⟩,⟨Z2020,(R (R Z6600 u64 64) u128 128),Z2020,Z2020⟩,(R Z2813 u23 23),Z3764⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4354 u22 22),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1358 90),Z5754,(R u90 Z1358 90),(R u90 Z1358 90)⟩,⟨(R u107 Z2241 107),(R (R (R Z6880 u4 4) u64 64) u128 128),(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u43 Z3005 43)⟩,⟨⟨(R u1 Z414 1),Z4634,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1617,Z6074,Z1617,Z1617⟩,⟨(R u113 Z2513 113),Z7507,(R u113 Z2513 113),(R u113 Z2513 113)⟩,(R Z3258 u128 128)⟩,⟨⟨(R u78 Z806 78),Z5305,(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1873,Z6374,Z1873,Z1873⟩,(R u49 Z2688 49),Z3613⟩,⟨⟨Z1146,Z5667,Z1146,Z1146⟩,⟨Z2055,(R (R Z6688 u64 64) u128 128),Z2055,Z2055⟩,Z2834,Z3826⟩⟩,⟨⟨⟨(R (R Z189 u72 72) u76 76),Z4504,(R (R Z189 u72 72) u76 76),(R (R Z189 u72 72) u76 76)⟩,⟨Z1410,Z5806,Z1410,Z1410⟩,⟨(R u45 Z2312 45),(R (R Z7264 u64 64) u128 128),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3061⟩,⟨⟨(R u43 (R u12 Z519 12) 43),Z4710,(R u43 (R u12 Z519 12) 43),(R u43 (R u12 Z519 12) 43)⟩,⟨Z1672,Z6158,Z1672,Z1672⟩,⟨(R u49 Z2531 49),(R (R Z7672 u64 64) u128 128),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3337⟩,⟨⟨(R u90 Z927 90),(R Z5453 u22 22),(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R u45 Z1892 45),Z6464,(R u45 Z1892 45),(R u45 Z1892 45)⟩,(R Z2756 u22 22),Z3656⟩,⟨⟨(R u87 Z1189 87),Z5706,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2077,(R Z6739 u4 4),Z2077,Z2077⟩,Z2870,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4208,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1254,(R (R Z5726 u29 29) u93 93),Z1254,Z1254⟩,⟨Z2155,(R Z6788 u4 4),Z2155,Z2155⟩,Z2946⟩,⟨⟨(R u78 Z291 78),(R (R Z4540 u29 29) u93 93),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),Z5864,(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1540 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R (R Z7387 u16 16) u64 64) u128 128),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,(R u45 Z3119 45)⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5249,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1772,(R Z6272 u16 16),Z1772,Z1772⟩,⟨(R u113 Z2605 113),(R (R Z7793 u64 64) u128 128),(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3460⟩,⟨⟨Z1042,(R Z5484 u22 22),Z1042,Z1042⟩,⟨Z1982,Z6558,Z1982,Z1982⟩,Z2783,Z3719⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4322 u22 22),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u90 Z1344 90),(R (R Z5742 u29 29) u93 93),(R u90 Z1344 90),(R u90 Z1344 90)⟩,⟨(R u107 Z2227 107),(R (R (R Z6828 u4 4) u64 64) u128 128),(R u107 Z2227 107),(R u107 Z2227 107)⟩,Z2984⟩,⟨⟨(R u87 Z346 87),Z4576,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨Z1578,(R Z6018 u4 4),Z1578,Z1578⟩,⟨(R u49 Z2491 49),Z7429,(R u49 Z2491 49),(R u49 Z2491 49)⟩,(R (R Z3207 u110 110) u128 128)⟩,⟨⟨Z738,Z5276,Z738,Z738⟩,⟨(R u107 Z1827 107),Z6342,(R u107 Z1827 107),(R u107 Z1827 107)⟩,Z2665,Z3524⟩,⟨⟨Z1131,(R Z5504 u22 22),Z1131,Z1131⟩,⟨Z2032,Z6630,Z2032,Z2032⟩,Z2818,Z3773⟩⟩,⟨⟨⟨Z87,(R Z4366 u22 22),Z87,Z87⟩,⟨Z1362,Z5763,Z1362,Z1362⟩,⟨(R u107 Z2273 107),(R (R Z6981 u64 64) u128 128),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u43 Z3016 43)⟩,⟨⟨Z455,Z4658,Z455,Z455⟩,⟨Z1626,Z6086,Z1626,Z1626⟩,⟨(R u113 Z2517 113),Z7534,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3263⟩,⟨⟨(R (R Z828 u72 72) u76 76),Z5309,(R (R Z828 u72 72) u76 76),(R (R Z828 u72 72) u76 76)⟩,⟨Z1879,Z6386,Z1879,Z1879⟩,(R u113 Z2713 113),Z3617⟩,⟨⟨(R u87 Z1177 87),Z5676,(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨(R u8 Z2059 8),Z6702,(R u8 Z2059 8),(R u8 Z2059 8)⟩,Z2844,Z3831⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R Z4517 u29 29) u93 93),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u20 Z1418 20),Z5818,(R u20 Z1418 20),(R u20 Z1418 20)⟩,⟨(R u109 Z2322 109),(R (R (R Z7331 u16 16) u64 64) u128 128),(R u109 Z2322 109),(R u109 Z2322 109)⟩,(R Z3076 u44 44)⟩,⟨⟨(R u107 Z551 107),Z4718,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R Z1677 u128 128),Z6178,(R Z1677 u128 128),(R Z1677 u128 128)⟩,⟨(R u113 Z2551 113),(R (R Z7687 u64 64) u128 128),(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3378⟩,⟨⟨(R u87 Z979 87),(R (R (R Z5457 u22 22) u29 29) u93 93),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u109 Z1930 109),Z6478,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2763,Z3672⟩,⟨⟨(R u87 Z1193 87),(R (R Z5710 u29 29) u93 93),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2083,(R Z6759 u4 4),Z2083,Z2083⟩,Z2878,Z3873⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4216,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1279 u26 26) u29 29),(R (R Z5730 u29 29) u93 93),(R (R Z1279 u26 26) u29 29),(R (R Z1279 u26 26) u29 29)⟩,⟨(R Z2178 u44 44),(R Z6795 u4 4),(R Z2178 u44 44),(R Z2178 u44 44)⟩,Z2960⟩,⟨⟨Z300,(R (R Z4544 u29 29) u93 93),Z300,Z300⟩,⟨(R (R (R Z1545 u14 14) u22 22) u26 26),(R Z5962 u4 4),(R (R (R Z1545 u14 14) u22 22) u26 26),(R (R (R Z1545 u14 14) u22 22) u26 26)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R (R Z7396 u16 16) u64 64) u128 128),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u109 Z659 109),Z5256,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1779,Z6304,Z1779,Z1779⟩,⟨Z2626,(R (R Z7811 u64 64) u128 128),Z2626,Z2626⟩,Z3467⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R Z5491 u22 22),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,⟨(R Z1991 u110 110),Z6574,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z2789,Z3735⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R (R Z4327 u22 22) u29 29) u93 93),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1348 90),(R (R Z5746 u29 29) u93 93),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R u107 Z2232 107),(R Z6848 u4 4),(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u90 Z2988 90)⟩,⟨⟨(R u8 Z363 8),Z4600,(R u8 Z363 8),(R u8 Z363 8)⟩,⟨(R u87 Z1603 87),(R (R (R Z6028 u4 4) u64 64) u128 128),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u49 Z2505 49),(R (R Z7460 u64 64) u128 128),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3211⟩,⟨⟨(R Z749 u16 16),Z5288,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R Z1858 u44 44),Z6352,(R Z1858 u44 44),(R Z1858 u44 44)⟩,Z2675,Z3559⟩,⟨⟨Z1136,(R (R Z5655 u29 29) u93 93),Z1136,Z1136⟩,⟨Z2047,Z6658,Z2047,Z2047⟩,(R u87 Z2822 87),Z3813⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z4471 u29 29) u93 93),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1388,Z5775,Z1388,Z1388⟩,⟨(R u45 Z2300 45),(R Z7056 u16 16),(R u45 Z2300 45),(R u45 Z2300 45)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z4676,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R (R Z1648 u16 16) u64 64),Z6112,(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R u113 Z2521 113),(R (R Z7611 u64 64) u128 128),(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3322⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5445 u22 22),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1883,(R (R Z6400 u64 64) u128 128),Z1883,Z1883⟩,(R u113 Z2720 113),Z3632⟩,⟨⟨(R u87 Z1181 87),Z5685,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2063,(R (R Z6715 u4 4) u16 16),Z2063,Z2063⟩,Z2856,Z3847⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R Z4522 u29 29) u93 93),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u20 Z1422 20),Z5832,(R u20 Z1422 20),(R u20 Z1422 20)⟩,⟨(R u109 Z2326 109),(R Z7337 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3087⟩,⟨⟨(R u107 Z558 107),(R (R (R Z5211 u22 22) u29 29) u93 93),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6198,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2555 113),(R (R Z7740 u64 64) u128 128),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3394⟩,⟨⟨(R u20 Z990 20),(R (R (R Z5461 u22 22) u29 29) u93 93),(R u20 Z990 20),(R u20 Z990 20)⟩,⟨Z1949,(R (R Z6492 u64 64) u128 128),Z1949,Z1949⟩,Z2771,Z3680⟩,⟨⟨(R u87 Z1198 87),(R (R Z5714 u29 29) u93 93),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2092,(R (R Z6770 u4 4) u16 16),Z2092,Z2092⟩,(R Z2887 u128 128),Z3879⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4234,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u90 Z1334 90),(R (R Z5734 u29 29) u93 93),(R u90 Z1334 90),(R u90 Z1334 90)⟩,⟨(R Z2204 u110 110),(R Z6806 u4 4),(R Z2204 u110 110),(R Z2204 u110 110)⟩,(R Z2971 u26 26)⟩,⟨⟨Z315,(R (R Z4548 u29 29) u93 93),Z315,Z315⟩,⟨(R u78 Z1559 78),(R Z5982 u4 4),(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R (R (R Z2458 u16 16) u44 44) u64 64),Z7400,(R (R (R Z2458 u16 16) u44 44) u64 64),(R (R (R Z2458 u16 16) u44 44) u64 64)⟩,Z3176⟩,⟨⟨(R u78 Z709 78),(R (R Z5260 u29 29) u93 93),(R u78 Z709 78),(R u78 Z709 78)⟩,⟨Z1784,Z6318,Z1784,Z1784⟩,⟨Z2645,(R (R Z7826 u64 64) u128 128),Z2645,Z2645⟩,Z3495⟩,⟨⟨(R Z1093 u93 93),(R Z5496 u22 22),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1996,Z6586,Z1996,Z1996⟩,Z2801,Z3760⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4346 u22 22),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1353 90),(R (R Z5750 u29 29) u93 93),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R u107 Z2236 107),(R (R (R Z6868 u4 4) u64 64) u128 128),(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u90 Z2992 90)⟩,⟨⟨(R (R u8 Z377 8) u16 16),Z4612,(R (R u8 Z377 8) u16 16),(R (R u8 Z377 8) u16 16)⟩,⟨(R u87 Z1607 87),Z6054,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u113 Z2509 113),Z7492,(R u113 Z2509 113),(R u113 Z2509 113)⟩,(R Z3235 u64 64)⟩,⟨⟨Z773,Z5298,Z773,Z773⟩,⟨(R (R Z1863 u4 4) u44 44),Z6362,(R (R Z1863 u4 4) u44 44),(R (R Z1863 u4 4) u44 44)⟩,(R Z2679 u84 84),Z3598⟩,⟨⟨Z1142,(R (R Z5659 u29 29) u93 93),Z1142,Z1142⟩,⟨Z2051,Z6674,Z2051,Z2051⟩,Z2830,Z3820⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4492,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1395,Z5791,Z1395,Z1395⟩,⟨(R u45 Z2308 45),Z7152,(R u45 Z2308 45),(R u45 Z2308 45)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u78 Z503 78),Z4696,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1656,Z6132,Z1656,Z1656⟩,⟨(R u49 Z2527 49),Z7647,(R u49 Z2527 49),(R u49 Z2527 49)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5449 u22 22),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1887,Z6452,Z1887,Z1887⟩,Z2737,Z3641⟩,⟨⟨(R u87 Z1185 87),Z5700,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2067 8),(R (R Z6732 u4 4) u16 16),(R u8 Z2067 8),(R u8 Z2067 8)⟩,(R Z2865 u64 64),Z3859⟩⟩,⟨⟨⟨Z247,(R (R Z4527 u29 29) u93 93),Z247,Z247⟩,⟨(R u12 Z1432 12),Z5838,(R u12 Z1432 12),(R u12 Z1432 12)⟩,⟨(R u45 Z2331 45),(R Z7360 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,(R Z3100 u128 128)⟩,⟨⟨(R (R (R u12 Z588 12) u16 16) u44 44),(R Z5216 u22 22),(R (R (R u12 Z588 12) u16 16) u44 44),(R (R (R u12 Z588 12) u16 16) u44 44)⟩,⟨Z1746,Z6214,Z1746,Z1746⟩,⟨Z2575,(R (R Z7765 u64 64) u128 128),Z2575,Z2575⟩,Z3418⟩,⟨⟨(R u20 Z996 20),(R Z5474 u22 22),(R u20 Z996 20),(R u20 Z996 20)⟩,⟨Z1962,Z6514,Z1962,Z1962⟩,Z2775,Z3688⟩,⟨⟨(R u20 Z1219 20),(R (R Z5718 u29 29) u93 93),(R u20 Z1219 20),(R u20 Z1219 20)⟩,⟨(R Z2100 u72 72),(R (R Z6774 u4 4) u16 16),(R Z2100 u72 72),(R Z2100 u72 72)⟩,(R Z2891 u128 128),Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z4205,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u87 Z1236 87),(R (R Z5723 u29 29) u93 93),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6780 u4 4),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u113 Z2928 113)⟩,⟨⟨(R u78 Z282 78),(R (R Z4537 u29 29) u93 93),(R u78 Z282 78),(R u78 Z282 78)⟩,⟨(R u90 Z1452 90),Z5858,(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7372 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3105⟩,⟨⟨(R u45 Z631 45),(R Z5221 u22 22),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1768,(R Z6254 u16 16),Z1768,Z1768⟩,⟨(R u113 Z2602 113),(R (R Z7781 u64 64) u128 128),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3437⟩,⟨⟨(R u20 Z1007 20),(R Z5481 u22 22),(R u20 Z1007 20),(R u20 Z1007 20)⟩,⟨Z1969,Z6546,Z1969,Z1969⟩,Z2780,Z3715⟩⟩,⟨⟨⟨(R u65 Z32 65),Z4244,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u90 Z1340 90),(R (R Z5739 u29 29) u93 93),(R u90 Z1340 90),(R u90 Z1340 90)⟩,⟨(R u43 Z2224 43),(R Z6822 u4 4),(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R u90 Z2979 90)⟩,⟨⟨(R u87 Z343 87),Z4556,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u90 (R u78 Z1564 78) 90),(R Z6002 u4 4),(R u90 (R u78 Z1564 78) 90),(R u90 (R u78 Z1564 78) 90)⟩,⟨(R (R Z2484 u110 110) u128 128),Z7423,(R (R Z2484 u110 110) u128 128),(R (R Z2484 u110 110) u128 128)⟩,Z3189⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R Z5265 u29 29) u93 93),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u107 Z1815 107),Z6334,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2659,(R (R Z7848 u64 64) u128 128),Z2659,Z2659⟩,Z3517⟩,⟨⟨Z1127,(R Z5501 u22 22),Z1127,Z1127⟩,⟨Z2021,Z6612,Z2021,Z2021⟩,Z2815,Z3765⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4356 u22 22),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1359 90),Z5756,(R u90 Z1359 90),(R u90 Z1359 90)⟩,⟨(R u107 Z2269 107),(R (R (R Z6883 u4 4) u64 64) u128 128),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R u43 Z3007 43)⟩,⟨⟨(R u65 Z434 65),Z4636,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u87 Z1618 87),Z6078,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2514 113),Z7516,(R u113 Z2514 113),(R u113 Z2514 113)⟩,(R Z3260 u128 128)⟩,⟨⟨(R u78 Z807 78),Z5306,(R u78 Z807 78),(R u78 Z807 78)⟩,⟨Z1875,Z6378,Z1875,Z1875⟩,(R u49 Z2694 49),Z3614⟩,⟨⟨Z1147,Z5669,Z1147,Z1147⟩,⟨(R u8 Z2056 8),Z6694,(R u8 Z2056 8),(R u8 Z2056 8)⟩,Z2840,Z3828⟩⟩,⟨⟨⟨(R (R Z190 u72 72) u84 84),(R (R Z4514 u29 29) u93 93),(R (R Z190 u72 72) u84 84),(R (R Z190 u72 72) u84 84)⟩,⟨Z1411,Z5807,Z1411,Z1411⟩,⟨(R u109 Z2319 109),(R Z7293 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3067⟩,⟨⟨(R u43 (R u12 Z522 12) 43),Z4712,(R u43 (R u12 Z522 12) 43),(R u43 (R u12 Z522 12) 43)⟩,⟨(R Z1673 u128 128),Z6162,(R Z1673 u128 128),(R Z1673 u128 128)⟩,⟨(R u49 Z2532 49),(R (R Z7677 u64 64) u128 128),(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3339⟩,⟨⟨(R Z932 u84 84),(R (R (R Z5454 u22 22) u29 29) u93 93),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u109 Z1918 109),Z6466,(R u109 Z1918 109),(R u109 Z1918 109)⟩,(R Z2757 u22 22),Z3658⟩,⟨⟨(R u87 Z1190 87),Z5707,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2078,(R Z6743 u4 4),Z2078,Z2078⟩,Z2872,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z4210 u29 29) u93 93),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1275 u26 26) u29 29),(R (R Z5727 u29 29) u93 93),(R (R Z1275 u26 26) u29 29),(R (R Z1275 u26 26) u29 29)⟩,⟨Z2175,(R Z6790 u4 4),Z2175,Z2175⟩,Z2949⟩,⟨⟨Z292,(R (R Z4541 u29 29) u93 93),Z292,Z292⟩,⟨(R (R (R Z1541 u22 22) u26 26) u29 29),Z5866,(R (R (R Z1541 u22 22) u26 26) u29 29),(R (R (R Z1541 u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z7388 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,(R u109 Z3134 109)⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5250,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨Z1774,(R (R (R Z6292 u16 16) u64 64) u128 128),Z1774,Z1774⟩,⟨(R u113 Z2614 113),(R (R Z7795 u64 64) u128 128),(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3463⟩,⟨⟨(R (R (R Z1063 u22 22) u23 23) u29 29),(R Z5485 u22 22),(R (R (R Z1063 u22 22) u23 23) u29 29),(R (R (R Z1063 u22 22) u23 23) u29 29)⟩,⟨Z1985,Z6562,Z1985,Z1985⟩,Z2784,Z3721⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4324 u22 22),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u90 Z1345 90),(R (R Z5743 u29 29) u93 93),(R u90 Z1345 90),(R u90 Z1345 90)⟩,⟨(R u107 Z2228 107),(R Z6834 u4 4),(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u90 Z2985 90)⟩,⟨⟨(R Z348 u72 72),Z4578,(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1579,(R Z6022 u4 4),Z1579,Z1579⟩,⟨(R u49 Z2492 49),Z7438,(R u49 Z2492 49),(R u49 Z2492 49)⟩,(R (R Z3208 u110 110) u128 128)⟩,⟨⟨(R Z746 u16 16),Z5281,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u107 Z1828 107),Z6344,(R u107 Z1828 107),(R u107 Z1828 107)⟩,Z2666,Z3525⟩,⟨⟨Z1132,(R Z5505 u22 22),Z1132,Z1132⟩,⟨Z2043,Z6634,Z2043,Z2043⟩,Z2819,Z3774⟩⟩,⟨⟨⟨Z88,(R Z4368 u22 22),Z88,Z88⟩,⟨Z1371,Z5764,Z1371,Z1371⟩,⟨(R u107 Z2274 107),(R (R Z7008 u64 64) u128 128),(R u107 Z2274 107),(R u107 Z2274 107)⟩,(R u43 Z3018 43)⟩,⟨⟨Z459,Z4660,Z459,Z459⟩,⟨Z1627,Z6094,Z1627,Z1627⟩,⟨(R u113 Z2518 113),(R (R Z7538 u64 64) u128 128),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5310,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1880,Z6390,Z1880,Z1880⟩,(R u113 Z2714 113),Z3618⟩,⟨⟨(R u87 Z1178 87),Z5682,(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2060,(R (R Z6710 u64 64) u128 128),Z2060,Z2060⟩,Z2847,Z3832⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4518 u29 29) u93 93),(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u12 Z1419 12),Z5819,(R u12 Z1419 12),(R u12 Z1419 12)⟩,⟨(R u109 Z2323 109),(R Z7333 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,(R (R Z3077 u44 44) u64 64)⟩,⟨⟨(R u107 Z554 107),Z4720,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1678,Z6186,Z1678,Z1678⟩,⟨(R u113 Z2552 113),(R (R Z7704 u64 64) u128 128),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3380⟩,⟨⟨(R u87 Z980 87),(R (R (R Z5458 u22 22) u29 29) u93 93),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨(R u109 Z1931 109),Z6482,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z2764,Z3674⟩,⟨⟨(R u87 Z1195 87),(R (R Z5711 u29 29) u93 93),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2086,(R (R Z6764 u4 4) u16 16),Z2086,Z2086⟩,Z2879,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4220,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u90 Z1283 90),(R (R Z5731 u29 29) u93 93),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z2201,(R Z6796 u4 4),Z2201,Z2201⟩,Z2963⟩,⟨⟨(R u8 Z302 8),(R (R Z4545 u29 29) u93 93),(R u8 Z302 8),(R u8 Z302 8)⟩,⟨(R u90 Z1556 90),(R (R Z5966 u4 4) u16 16),(R u90 Z1556 90),(R u90 Z1556 90)⟩,⟨Z2435,(R (R (R Z7397 u16 16) u64 64) u128 128),Z2435,Z2435⟩,(R u109 Z3145 109)⟩,⟨⟨(R u78 Z698 78),Z5257,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨Z1780,Z6310,Z1780,Z1780⟩,⟨Z2628,(R (R Z7814 u64 64) u128 128),Z2628,Z2628⟩,Z3488⟩,⟨⟨(R (R Z1068 u23 23) u29 29),(R Z5493 u22 22),(R (R Z1068 u23 23) u29 29),(R (R Z1068 u23 23) u29 29)⟩,⟨(R Z1993 u110 110),Z6578,(R Z1993 u110 110),(R Z1993 u110 110)⟩,Z2792,Z3756⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R (R Z4328 u22 22) u29 29) u93 93),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u90 Z1349 90),(R (R Z5747 u29 29) u93 93),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R u107 Z2233 107),(R Z6851 u4 4),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z2989⟩,⟨⟨(R u8 Z369 8),Z4604,(R u8 Z369 8),(R u8 Z369 8)⟩,⟨Z1604,Z6044,Z1604,Z1604⟩,⟨(R u113 Z2506 113),Z7463,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3226⟩,⟨⟨Z756,Z5290,Z756,Z756⟩,⟨(R (R Z1859 u4 4) u44 44),Z6354,(R (R Z1859 u4 4) u44 44),(R (R Z1859 u4 4) u44 44)⟩,(R Z2676 u84 84),Z3572⟩,⟨⟨Z1137,(R (R Z5656 u29 29) u93 93),Z1137,Z1137⟩,⟨Z2048,Z6662,Z2048,Z2048⟩,(R u87 Z2823 87),Z3816⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4472 u29 29) u93 93),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1392,Z5780,Z1392,Z1392⟩,⟨(R u45 Z2301 45),(R (R (R Z7067 u16 16) u64 64) u128 128),(R u45 Z2301 45),(R u45 Z2301 45)⟩,(R u107 Z3035 107)⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z4680,(R u90 (R u78 Z491 78) 90),(R u90 (R u78 Z491 78) 90)⟩,⟨(R (R Z1649 u16 16) u64 64),Z6114,(R (R Z1649 u16 16) u64 64),(R (R Z1649 u16 16) u64 64)⟩,⟨(R u49 Z2523 49),(R (R Z7626 u64 64) u128 128),(R u49 Z2523 49),(R u49 Z2523 49)⟩,Z3323⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5446 u22 22),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1884,Z6432,Z1884,Z1884⟩,Z2731,Z3635⟩,⟨⟨(R u87 Z1182 87),Z5688,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨(R u8 Z2064 8),(R Z6719 u4 4),(R u8 Z2064 8),(R u8 Z2064 8)⟩,Z2859,Z3848⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z4524 u29 29) u93 93),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u12 Z1423 12),Z5833,(R u12 Z1423 12),(R u12 Z1423 12)⟩,⟨(R u109 Z2327 109),(R (R (R Z7342 u16 16) u64 64) u128 128),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3093⟩,⟨⟨(R Z559 u76 76),(R Z5213 u22 22),(R Z559 u76 76),(R Z559 u76 76)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6202,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2556 113),(R (R Z7753 u64 64) u128 128),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3395⟩,⟨⟨(R u20 Z991 20),(R (R (R Z5462 u22 22) u29 29) u93 93),(R u20 Z991 20),(R u20 Z991 20)⟩,⟨Z1955,Z6494,Z1955,Z1955⟩,Z2772,Z3682⟩,⟨⟨(R u87 Z1200 87),(R (R Z5715 u29 29) u93 93),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R Z2097 u72 72),(R (R Z6771 u4 4) u16 16),(R Z2097 u72 72),(R Z2097 u72 72)⟩,(R Z2888 u128 128),Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4236,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u90 Z1335 90),(R (R Z5735 u29 29) u93 93),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨(R Z2206 u110 110),(R Z6811 u4 4),(R Z2206 u110 110),(R Z2206 u110 110)⟩,Z2973⟩,⟨⟨Z318,(R (R Z4549 u29 29) u93 93),Z318,Z318⟩,⟨Z1560,(R Z5986 u4 4),Z1560,Z1560⟩,⟨(R (R (R Z2460 u16 16) u44 44) u64 64),Z7401,(R (R (R Z2460 u16 16) u44 44) u64 64),(R (R (R Z2460 u16 16) u44 44) u64 64)⟩,(R Z3179 u64 64)⟩,⟨⟨(R u78 Z711 78),(R (R Z5261 u29 29) u93 93),(R u78 Z711 78),(R u78 Z711 78)⟩,⟨(R u43 Z1789 43),Z6320,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u20 Z2646 20),(R (R Z7829 u64 64) u128 128),(R u20 Z2646 20),(R u20 Z2646 20)⟩,Z3496⟩,⟨⟨Z1122,(R Z5497 u22 22),Z1122,Z1122⟩,⟨Z2006,Z6590,Z2006,Z2006⟩,Z2804,Z3761⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4348 u22 22),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1354 90),(R (R Z5751 u29 29) u93 93),(R u90 Z1354 90),(R u90 Z1354 90)⟩,⟨(R u107 Z2238 107),(R (R (R Z6873 u4 4) u64 64) u128 128),(R u107 Z2238 107),(R u107 Z2238 107)⟩,Z2993⟩,⟨⟨(R (R u8 (R Z378 u4 4) 8) u16 16),Z4616,(R (R u8 (R Z378 u4 4) 8) u16 16),(R (R u8 (R Z378 u4 4) 8) u16 16)⟩,⟨Z1608,Z6058,Z1608,Z1608⟩,⟨(R u113 Z2510 113),Z7494,(R u113 Z2510 113),(R u113 Z2510 113)⟩,(R Z3236 u64 64)⟩,⟨⟨Z774,Z5301,Z774,Z774⟩,⟨Z1866,Z6366,Z1866,Z1866⟩,(R Z2680 u84 84),Z3601⟩,⟨⟨Z1143,(R (R Z5660 u29 29) u93 93),Z1143,Z1143⟩,⟨Z2052,Z6676,Z2052,Z2052⟩,(R u87 Z2831 87),Z3821⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4496,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1407,Z5792,Z1407,Z1407⟩,⟨(R u45 Z2309 45),(R (R Z7162 u64 64) u128 128),(R u45 Z2309 45),(R u45 Z2309 45)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z4700,(R u90 (R u78 Z504 78) 90),(R u90 (R u78 Z504 78) 90)⟩,⟨Z1657,Z6134,Z1657,Z1657⟩,⟨(R u49 Z2528 49),(R (R Z7651 u64 64) u128 128),(R u49 Z2528 49),(R u49 Z2528 49)⟩,Z3327⟩,⟨⟨Z883,(R Z5450 u22 22),Z883,Z883⟩,⟨Z1888,Z6454,Z1888,Z1888⟩,Z2742,Z3651⟩,⟨⟨(R u87 Z1186 87),Z5703,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R u8 Z2068 8),(R Z6733 u4 4),(R u8 Z2068 8),(R u8 Z2068 8)⟩,(R Z2866 u64 64),Z3860⟩⟩,⟨⟨⟨(R u8 Z251 8),(R (R Z4528 u29 29) u93 93),(R u8 Z251 8),(R u8 Z251 8)⟩,⟨(R u20 (R u12 Z1433 12) 20),Z5841,(R u20 (R u12 Z1433 12) 20),(R u20 (R u12 Z1433 12) 20)⟩,⟨(R u45 Z2332 45),(R (R (R Z7361 u16 16) u64 64) u128 128),(R u45 Z2332 45),(R u45 Z2332 45)⟩,(R Z3101 u128 128)⟩,⟨⟨(R (R u12 (R Z589 u4 4) 12) u44 44),(R Z5217 u22 22),(R (R u12 (R Z589 u4 4) 12) u44 44),(R (R u12 (R Z589 u4 4) 12) u44 44)⟩,⟨Z1749,Z6218,Z1749,Z1749⟩,⟨(R u49 Z2576 49),(R (R Z7767 u64 64) u128 128),(R u49 Z2576 49),(R u49 Z2576 49)⟩,Z3432⟩,⟨⟨(R u20 Z998 20),(R Z5477 u22 22),(R u20 Z998 20),(R u20 Z998 20)⟩,⟨Z1964,Z6518,Z1964,Z1964⟩,Z2776,Z3707⟩,⟨⟨(R u20 (R u8 Z1220 8) 20),(R (R Z5719 u29 29) u93 93),(R u20 (R u8 Z1220 8) 20),(R u20 (R u8 Z1220 8) 20)⟩,⟨(R Z2101 u72 72),(R (R Z6775 u4 4) u16 16),(R Z2101 u72 72),(R Z2101 u72 72)⟩,(R Z2892 u128 128),Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z4206,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z1242,(R (R Z5724 u29 29) u93 93),Z1242,Z1242⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6781 u4 4),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u113 Z2937 113)⟩,⟨⟨Z283,(R (R Z4538 u29 29) u93 93),Z283,Z283⟩,⟨(R (R Z1464 u76 76) u84 84),Z5859,(R (R Z1464 u76 76) u84 84),(R (R Z1464 u76 76) u84 84)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R (R Z7376 u16 16) u64 64) u128 128),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,(R u45 Z3108 45)⟩,⟨⟨(R u45 Z633 45),(R (R Z5247 u29 29) u93 93),(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1769,(R Z6258 u16 16),Z1769,Z1769⟩,⟨(R u113 Z2603 113),(R (R Z7786 u64 64) u128 128),(R u113 Z2603 113),(R u113 Z2603 113)⟩,Z3439⟩,⟨⟨(R u20 (R Z1014 u4 4) 20),(R Z5482 u22 22),(R u20 (R Z1014 u4 4) 20),(R u20 (R Z1014 u4 4) 20)⟩,⟨Z1979,Z6550,Z1979,Z1979⟩,Z2781,Z3716⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4246,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u90 Z1341 90),(R (R Z5740 u29 29) u93 93),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨(R (R u43 Z2225 43) u44 44),(R Z6823 u4 4),(R (R u43 Z2225 43) u44 44),(R (R u43 Z2225 43) u44 44)⟩,(R u90 Z2982 90)⟩,⟨⟨Z344,Z4560,Z344,Z344⟩,⟨(R u78 Z1565 78),(R Z6010 u4 4),(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R (R Z2485 u110 110) u128 128),Z7424,(R (R Z2485 u110 110) u128 128),(R (R Z2485 u110 110) u128 128)⟩,Z3193⟩,⟨⟨(R (R u78 Z723 78) u110 110),(R (R Z5266 u29 29) u93 93),(R (R u78 Z723 78) u110 110),(R (R u78 Z723 78) u110 110)⟩,⟨(R u107 Z1818 107),Z6336,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2660,(R (R Z7851 u64 64) u128 128),Z2660,Z2660⟩,Z3521⟩,⟨⟨Z1128,(R Z5502 u22 22),Z1128,Z1128⟩,⟨Z2022,Z6614,Z2022,Z2022⟩,Z2816,Z3767⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4357 u22 22),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1360,Z5761,Z1360,Z1360⟩,⟨(R u107 Z2270 107),Z6905,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u43 Z3009 43)⟩,⟨⟨(R u65 Z440 65),Z4640,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R Z1621 u93 93),Z6082,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u113 Z2515 113),Z7517,(R u113 Z2515 113),(R u113 Z2515 113)⟩,(R Z3261 u128 128)⟩,⟨⟨Z813,Z5307,Z813,Z813⟩,⟨Z1876,Z6382,Z1876,Z1876⟩,(R u113 Z2708 113),Z3615⟩,⟨⟨(R u87 Z1175 87),Z5674,(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2057,(R (R Z6698 u64 64) u128 128),Z2057,Z2057⟩,Z2841,Z3829⟩⟩,⟨⟨⟨(R (R (R Z192 u72 72) u76 76) u84 84),(R (R Z4515 u29 29) u93 93),(R (R (R Z192 u72 72) u76 76) u84 84),(R (R (R Z192 u72 72) u76 76) u84 84)⟩,⟨Z1412,Z5812,Z1412,Z1412⟩,⟨(R u109 Z2320 109),(R (R (R Z7306 u16 16) u64 64) u128 128),(R u109 Z2320 109),(R u109 Z2320 109)⟩,(R (R Z3073 u44 44) u64 64)⟩,⟨⟨(R u43 Z525 43),Z4714,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R Z1674 u128 128),(R (R Z6166 u64 64) u128 128),(R Z1674 u128 128),(R Z1674 u128 128)⟩,⟨(R u113 Z2549 113),(R (R Z7681 u64 64) u128 128),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3372⟩,⟨⟨Z936,(R (R (R Z5455 u22 22) u29 29) u93 93),Z936,Z936⟩,⟨(R u109 Z1924 109),Z6470,(R u109 Z1924 109),(R u109 Z1924 109)⟩,(R Z2759 u22 22),Z3660⟩,⟨⟨(R u87 Z1191 87),(R (R Z5708 u29 29) u93 93),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2080,(R (R (R Z6747 u4 4) u64 64) u128 128),Z2080,Z2080⟩,Z2873,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z4212 u29 29) u93 93),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R (R Z1276 u26 26) u29 29),(R (R Z5728 u29 29) u93 93),(R (R Z1276 u26 26) u29 29),(R (R Z1276 u26 26) u29 29)⟩,⟨(R Z2176 u44 44),(R (R (R Z6792 u4 4) u64 64) u128 128),(R Z2176 u44 44),(R Z2176 u44 44)⟩,Z2952⟩,⟨⟨(R u78 Z293 78),(R (R Z4542 u29 29) u93 93),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨(R (R (R Z1542 u14 14) u26 26) u29 29),(R Z5954 u4 4),(R (R (R Z1542 u14 14) u26 26) u29 29),(R (R (R Z1542 u14 14) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R (R Z7391 u16 16) u64 64) u128 128),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5252,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨Z1775,Z6294,Z1775,Z1775⟩,⟨(R u113 Z2616 113),(R (R Z7796 u64 64) u128 128),(R u113 Z2616 113),(R u113 Z2616 113)⟩,Z3464⟩,⟨⟨(R (R (R Z1064 u22 22) u23 23) u29 29),(R Z5487 u22 22),(R (R (R Z1064 u22 22) u23 23) u29 29),(R (R (R Z1064 u22 22) u23 23) u29 29)⟩,⟨Z1988,(R (R Z6566 u64 64) u128 128),Z1988,Z1988⟩,Z2786,Z3722⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z4325 u22 22) u29 29) u93 93),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u90 Z1346 90),(R (R Z5744 u29 29) u93 93),(R u90 Z1346 90),(R u90 Z1346 90)⟩,⟨(R u107 Z2229 107),(R Z6843 u4 4),(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z2986⟩,⟨⟨(R u8 Z356 8),Z4580,(R u8 Z356 8),(R u8 Z356 8)⟩,⟨Z1582,(R (R (R Z6025 u4 4) u64 64) u128 128),Z1582,Z1582⟩,⟨(R u49 Z2499 49),Z7439,(R u49 Z2499 49),(R u49 Z2499 49)⟩,(R Z3209 u110 110)⟩,⟨⟨(R Z747 u16 16),Z5282,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1833,(R (R Z6346 u64 64) u128 128),Z1833,Z1833⟩,Z2668,Z3553⟩,⟨⟨Z1133,(R (R Z5653 u29 29) u93 93),Z1133,Z1133⟩,⟨Z2044,Z6638,Z2044,Z2044⟩,(R u87 Z2820 87),Z3795⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4469 u29 29) u93 93),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1383,Z5766,Z1383,Z1383⟩,⟨(R u107 Z2276 107),(R (R Z7026 u64 64) u128 128),(R u107 Z2276 107),(R u107 Z2276 107)⟩,(R u107 Z3028 107)⟩,⟨⟨(R u12 Z463 12),Z4666,(R u12 Z463 12),(R u12 Z463 12)⟩,⟨Z1630,Z6102,Z1630,Z1630⟩,⟨(R u113 Z2519 113),Z7547,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5311,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1881,Z6394,Z1881,Z1881⟩,(R u113 Z2718 113),Z3619⟩,⟨⟨(R u87 Z1179 87),Z5683,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2061,(R (R Z6712 u64 64) u128 128),Z2061,Z2061⟩,Z2852,Z3833⟩⟩,⟨⟨⟨(R u1 Z200 1),(R (R Z4519 u29 29) u93 93),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1420,Z5828,Z1420,Z1420⟩,⟨(R u109 Z2324 109),(R Z7334 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,(R (R Z3078 u44 44) u64 64)⟩,⟨⟨(R u107 Z556 107),Z4724,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6188,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2553 113),Z7718,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3392⟩,⟨⟨(R u87 Z981 87),(R (R (R Z5459 u22 22) u29 29) u93 93),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1939,Z6486,Z1939,Z1939⟩,Z2769,Z3675⟩,⟨⟨(R u87 Z1196 87),(R (R Z5712 u29 29) u93 93),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2087,(R (R Z6767 u4 4) u16 16),Z2087,Z2087⟩,Z2882,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4222,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u90 Z1284 90),(R (R Z5732 u29 29) u93 93),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨(R Z2202 u110 110),(R Z6801 u4 4),(R Z2202 u110 110),(R Z2202 u110 110)⟩,(R Z2968 u26 26)⟩,⟨⟨(R u8 Z305 8),(R (R Z4546 u29 29) u93 93),(R u8 Z305 8),(R u8 Z305 8)⟩,⟨(R u90 (R u78 Z1557 78) 90),(R Z5970 u4 4),(R u90 (R u78 Z1557 78) 90),(R u90 (R u78 Z1557 78) 90)⟩,⟨(R (R Z2456 u44 44) u64 64),Z7398,(R (R Z2456 u44 44) u64 64),(R (R Z2456 u44 44) u64 64)⟩,(R Z3153 u93 93)⟩,⟨⟨(R u78 Z699 78),(R (R Z5258 u29 29) u93 93),(R u78 Z699 78),(R u78 Z699 78)⟩,⟨Z1781,Z6314,Z1781,Z1781⟩,⟨Z2633,(R (R Z7816 u64 64) u128 128),Z2633,Z2633⟩,Z3491⟩,⟨⟨(R u87 Z1071 87),(R Z5494 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨(R Z1994 u110 110),Z6582,(R Z1994 u110 110),(R Z1994 u110 110)⟩,Z2793,Z3758⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4334 u22 22),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1350 90),(R (R Z5748 u29 29) u93 93),(R u90 Z1350 90),(R u90 Z1350 90)⟩,⟨(R u107 Z2234 107),(R (R (R Z6855 u4 4) u64 64) u128 128),(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u90 Z2990 90)⟩,⟨⟨(R (R u8 (R Z374 u4 4) 8) u16 16),Z4608,(R (R u8 (R Z374 u4 4) 8) u16 16),(R (R u8 (R Z374 u4 4) 8) u16 16)⟩,⟨Z1605,Z6046,Z1605,Z1605⟩,⟨(R u113 Z2507 113),(R (R Z7467 u64 64) u128 128),(R u113 Z2507 113),(R u113 Z2507 113)⟩,(R Z3232 u64 64)⟩,⟨⟨Z758,Z5291,Z758,Z758⟩,⟨(R (R Z1861 u4 4) u44 44),Z6356,(R (R Z1861 u4 4) u44 44),(R (R Z1861 u4 4) u44 44)⟩,(R Z2677 u84 84),Z3575⟩,⟨⟨Z1139,(R (R Z5657 u29 29) u93 93),Z1139,Z1139⟩,⟨Z2049,Z6666,Z2049,Z2049⟩,Z2827,Z3817⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4476,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1393,Z5788,Z1393,Z1393⟩,⟨(R u45 Z2306 45),(R (R Z7081 u64 64) u128 128),(R u45 Z2306 45),(R u45 Z2306 45)⟩,(R u107 Z3037 107)⟩,⟨⟨(R u78 Z492 78),Z4688,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R (R Z1650 u16 16) u64 64),Z6122,(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2525 49),Z7638,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3324⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5447 u22 22),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1885,(R (R Z6446 u64 64) u128 128),Z1885,Z1885⟩,Z2734,Z3637⟩,⟨⟨(R u87 Z1183 87),Z5693,(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨(R u8 Z2065 8),(R Z6722 u4 4),(R u8 Z2065 8),(R u8 Z2065 8)⟩,(R Z2861 u64 64),Z3854⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4525 u29 29) u93 93),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u20 (R u12 Z1430 12) 20),Z5834,(R u20 (R u12 Z1430 12) 20),(R u20 (R u12 Z1430 12) 20)⟩,⟨(R (R u109 Z2328 109) u110 110),(R Z7353 u16 16),(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,Z3098⟩,⟨⟨(R u12 Z568 12),(R Z5214 u22 22),(R u12 Z568 12),(R u12 Z568 12)⟩,⟨Z1731,Z6206,Z1731,Z1731⟩,⟨(R u113 Z2557 113),(R (R Z7758 u64 64) u128 128),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3397⟩,⟨⟨(R u20 Z993 20),(R (R (R Z5463 u22 22) u29 29) u93 93),(R u20 Z993 20),(R u20 Z993 20)⟩,⟨Z1956,Z6498,Z1956,Z1956⟩,Z2773,Z3683⟩,⟨⟨Z1201,(R (R Z5716 u29 29) u93 93),Z1201,Z1201⟩,⟨(R Z2098 u72 72),(R (R Z6772 u4 4) u16 16),(R Z2098 u72 72),(R Z2098 u72 72)⟩,Z2889,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4238,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u90 Z1336 90),(R (R Z5736 u29 29) u93 93),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨(R u43 Z2221 43),(R Z6813 u4 4),(R u43 Z2221 43),(R u43 Z2221 43)⟩,Z2975⟩,⟨⟨(R u87 Z340 87),(R (R Z4550 u29 29) u93 93),(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u78 Z1561 78),(R Z5990 u4 4),(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨Z2479,Z7406,Z2479,Z2479⟩,(R Z3181 u64 64)⟩,⟨⟨(R (R u78 Z719 78) u110 110),(R (R Z5262 u29 29) u93 93),(R (R u78 Z719 78) u110 110),(R (R u78 Z719 78) u110 110)⟩,⟨(R u43 Z1793 43),Z6322,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u20 Z2647 20),(R (R Z7832 u64 64) u128 128),(R u20 Z2647 20),(R u20 Z2647 20)⟩,Z3501⟩,⟨⟨Z1124,(R Z5498 u22 22),Z1124,Z1124⟩,⟨Z2017,Z6594,Z2017,Z2017⟩,(R Z2809 u23 23),Z3762⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z4350 u22 22),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1355 90),(R (R Z5752 u29 29) u93 93),(R u90 Z1355 90),(R u90 Z1355 90)⟩,⟨(R u107 Z2239 107),(R Z6874 u4 4),(R u107 Z2239 107),(R u107 Z2239 107)⟩,Z2999⟩,⟨⟨(R (R u8 (R Z379 u4 4) 8) u16 16),Z4618,(R (R u8 (R Z379 u4 4) 8) u16 16),(R (R u8 (R Z379 u4 4) 8) u16 16)⟩,⟨(R u87 Z1615 87),Z6062,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2511 113),Z7496,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3237⟩,⟨⟨Z775,Z5303,Z775,Z775⟩,⟨Z1867,Z6368,Z1867,Z1867⟩,Z2681,Z3602⟩,⟨⟨Z1144,(R (R Z5661 u29 29) u93 93),Z1144,Z1144⟩,⟨(R u8 Z2053 8),Z6682,(R u8 Z2053 8),(R u8 Z2053 8)⟩,(R u87 Z2832 87),Z3823⟩⟩,⟨⟨⟨Z139,Z4498,Z139,Z139⟩,⟨Z1408,Z5798,Z1408,Z1408⟩,⟨(R u45 Z2310 45),(R (R Z7237 u64 64) u128 128),(R u45 Z2310 45),(R u45 Z2310 45)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u90 Z505 90),Z4704,(R u90 Z505 90),(R u90 Z505 90)⟩,⟨Z1665,Z6142,Z1665,Z1665⟩,⟨(R u49 Z2529 49),(R (R Z7659 u64 64) u128 128),(R u49 Z2529 49),(R u49 Z2529 49)⟩,Z3328⟩,⟨⟨(R (R Z908 u22 22) u26 26),(R Z5451 u22 22),(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,⟨Z1889,Z6458,Z1889,Z1889⟩,Z2745,Z3653⟩,⟨⟨(R u87 Z1187 87),Z5704,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2069 8),(R Z6734 u4 4),(R u8 Z2069 8),(R u8 Z2069 8)⟩,Z2867,Z3861⟩⟩,⟨⟨⟨(R u8 Z260 8),(R (R Z4532 u29 29) u93 93),(R u8 Z260 8),(R u8 Z260 8)⟩,⟨(R u90 Z1440 90),Z5843,(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨(R u45 Z2334 45),(R Z7362 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3102⟩,⟨⟨(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R Z5218 u22 22),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z590 u4 4) 12) u16 16) u44 44)⟩,⟨Z1754,Z6222,Z1754,Z1754⟩,⟨(R u49 Z2579 49),(R (R Z7768 u64 64) u128 128),(R u49 Z2579 49),(R u49 Z2579 49)⟩,Z3433⟩,⟨⟨(R u20 Z1000 20),(R Z5478 u22 22),(R u20 Z1000 20),(R u20 Z1000 20)⟩,⟨Z1965,(R (R Z6530 u64 64) u128 128),Z1965,Z1965⟩,Z2777,Z3708⟩,⟨⟨(R u8 Z1221 8),(R (R Z5720 u29 29) u93 93),(R u8 Z1221 8),(R u8 Z1221 8)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z6777 u4 4) u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u49 Z2902 49),Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4207,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R Z1253 u72 72) u84 84),(R (R Z5725 u29 29) u93 93),(R (R Z1253 u72 72) u84 84),(R (R Z1253 u72 72) u84 84)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6783 u4 4),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z2942⟩,⟨⟨(R u78 Z290 78),(R (R Z4539 u29 29) u93 93),(R u78 Z290 78),(R u78 Z290 78)⟩,⟨Z1519,Z5860,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2394 43) 45),(R (R (R Z7382 u16 16) u64 64) u128 128),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,(R u45 Z3117 45)⟩,⟨⟨(R (R Z639 u14 14) u29 29),Z5248,(R (R Z639 u14 14) u29 29),(R (R Z639 u14 14) u29 29)⟩,⟨Z1770,(R Z6270 u16 16),Z1770,Z1770⟩,⟨(R u113 Z2604 113),(R (R Z7790 u64 64) u128 128),(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3447⟩,⟨⟨(R u20 (R Z1015 u4 4) 20),(R Z5483 u22 22),(R u20 (R Z1015 u4 4) 20),(R u20 (R Z1015 u4 4) 20)⟩,⟨Z1981,Z6554,Z1981,Z1981⟩,Z2782,Z3718⟩⟩,⟨⟨⟨Z35,Z4248,Z35,Z35⟩,⟨(R u90 Z1342 90),(R (R Z5741 u29 29) u93 93),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨(R u107 Z2226 107),(R Z6824 u4 4),(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z2983⟩,⟨⟨(R u87 Z345 87),Z4568,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨Z1572,(R Z6014 u4 4),Z1572,Z1572⟩,⟨(R Z2486 u128 128),Z7426,(R Z2486 u128 128),(R Z2486 u128 128)⟩,(R (R Z3205 u110 110) u128 128)⟩,⟨⟨Z724,(R (R Z5267 u29 29) u93 93),Z724,Z724⟩,⟨(R u107 Z1819 107),Z6338,(R u107 Z1819 107),(R u107 Z1819 107)⟩,Z2662,Z3522⟩,⟨⟨Z1130,(R Z5503 u22 22),Z1130,Z1130⟩,⟨Z2025,(R (R Z6628 u64 64) u128 128),Z2025,Z2025⟩,(R u87 Z2817 87),Z3769⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4359 u22 22),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1361,Z5762,Z1361,Z1361⟩,⟨(R u107 Z2271 107),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u43 Z3011 43)⟩,⟨⟨(R u65 Z446 65),Z4644,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1625,Z6084,Z1625,Z1625⟩,⟨(R u113 Z2516 113),Z7526,(R u113 Z2516 113),(R u113 Z2516 113)⟩,(R Z3262 u128 128)⟩,⟨⟨(R u78 Z819 78),Z5308,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1877,Z6384,Z1877,Z1877⟩,(R u113 Z2712 113),Z3616⟩,⟨⟨(R u87 Z1176 87),Z5675,(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨(R u8 Z2058 8),(R (R Z6700 u64 64) u128 128),(R u8 Z2058 8),(R u8 Z2058 8)⟩,Z2843,Z3830⟩⟩,⟨⟨⟨(R (R (R Z193 u72 72) u76 76) u84 84),(R (R Z4516 u29 29) u93 93),(R (R (R Z193 u72 72) u76 76) u84 84),(R (R (R Z193 u72 72) u76 76) u84 84)⟩,⟨Z1413,Z5813,Z1413,Z1413⟩,⟨(R u109 Z2321 109),(R Z7310 u16 16),(R u109 Z2321 109),(R u109 Z2321 109)⟩,(R (R Z3075 u44 44) u64 64)⟩,⟨⟨(R u43 Z531 43),Z4716,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1675 u128 128),Z6174,(R Z1675 u128 128),(R Z1675 u128 128)⟩,⟨(R u113 Z2550 113),(R (R Z7684 u64 64) u128 128),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3375⟩,⟨⟨(R Z962 u23 23),(R (R (R Z5456 u22 22) u29 29) u93 93),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨(R u109 Z1925 109),Z6476,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2762,Z3671⟩,⟨⟨(R u87 Z1192 87),(R (R Z5709 u29 29) u93 93),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2081,(R Z6752 u4 4),Z2081,Z2081⟩,Z2876,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4214,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z1278 u26 26),(R (R Z5729 u29 29) u93 93),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2177 u44 44),(R Z6794 u4 4),(R Z2177 u44 44),(R Z2177 u44 44)⟩,Z2958⟩,⟨⟨(R Z296 u72 72),(R (R Z4543 u29 29) u93 93),(R Z296 u72 72),(R Z296 u72 72)⟩,⟨(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R Z5958 u4 4),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29),(R (R (R (R Z1544 u14 14) u22 22) u26 26) u29 29)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R (R (R Z7394 u16 16) u64 64) u128 128),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,(R u109 Z3139 109)⟩,⟨⟨(R u109 Z657 109),Z5253,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1778,Z6296,Z1778,Z1778⟩,⟨(R u113 Z2617 113),Z7798,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3465⟩,⟨⟨(R (R Z1065 u22 22) u23 23),(R Z5490 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R Z1990 u110 110),(R (R Z6568 u64 64) u128 128),(R Z1990 u110 110),(R Z1990 u110 110)⟩,Z2787,Z3733⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R (R Z4326 u22 22) u29 29) u93 93),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u90 Z1347 90),(R (R Z5745 u29 29) u93 93),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R u107 Z2230 107),(R (R (R Z6847 u4 4) u64 64) u128 128),(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u90 Z2987 90)⟩,⟨⟨(R u8 Z357 8),Z4584,(R u8 Z357 8),(R u8 Z357 8)⟩,⟨Z1591,(R (R (R Z6026 u4 4) u64 64) u128 128),Z1591,Z1591⟩,⟨(R u49 Z2502 49),Z7448,(R u49 Z2502 49),(R u49 Z2502 49)⟩,(R (R Z3210 u110 110) u128 128)⟩,⟨⟨(R Z748 u16 16),Z5283,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1837,(R (R Z6348 u64 64) u128 128),Z1837,Z1837⟩,Z2671,Z3557⟩,⟨⟨Z1134,(R (R Z5654 u29 29) u93 93),Z1134,Z1134⟩,⟨Z2046,Z6646,Z2046,Z2046⟩,Z2821,Z3810⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z4470 u29 29) u93 93),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1387,Z5769,Z1387,Z1387⟩,⟨(R u45 Z2299 45),(R (R Z7030 u64 64) u128 128),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R u107 Z3031 107)⟩,⟨⟨(R u12 Z474 12),Z4668,(R u12 Z474 12),(R u12 Z474 12)⟩,⟨Z1636,Z6110,Z1636,Z1636⟩,⟨(R u113 Z2520 113),(R (R Z7604 u64 64) u128 128),(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3321⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R (R Z5443 u22 22) u29 29) u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1882,(R (R Z6398 u64 64) u128 128),Z1882,Z1882⟩,(R u113 Z2719 113),Z3620⟩,⟨⟨(R u87 Z1180 87),Z5684,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨(R u8 Z2062 8),(R Z6713 u4 4),(R u8 Z2062 8),(R u8 Z2062 8)⟩,Z2853,Z3845⟩⟩,⟨⟨⟨(R u1 Z206 1),(R (R Z4520 u29 29) u93 93),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u20 (R u12 Z1421 12) 20),Z5830,(R u20 (R u12 Z1421 12) 20),(R u20 (R u12 Z1421 12) 20)⟩,⟨(R u109 Z2325 109),(R Z7335 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3082⟩,⟨⟨(R u107 Z557 107),(R Z5210 u22 22),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6194,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2554 113),(R (R Z7722 u64 64) u128 128),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3393⟩,⟨⟨(R Z986 u84 84),(R (R (R Z5460 u22 22) u29 29) u93 93),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1943,(R (R Z6490 u64 64) u128 128),Z1943,Z1943⟩,Z2770,Z3677⟩,⟨⟨(R u87 Z1197 87),(R (R Z5713 u29 29) u93 93),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2089,(R (R Z6769 u4 4) u16 16),Z2089,Z2089⟩,Z2885,Z3878⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4230,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1306 u93 93),(R (R Z5733 u29 29) u93 93),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R Z2203 u110 110),(R (R (R Z6805 u4 4) u64 64) u128 128),(R Z2203 u110 110),(R Z2203 u110 110)⟩,(R Z2970 u26 26)⟩,⟨⟨(R u8 Z309 8),(R (R Z4547 u29 29) u93 93),(R u8 Z309 8),(R u8 Z309 8)⟩,⟨(R u90 Z1558 90),(R Z5974 u4 4),(R u90 Z1558 90),(R u90 Z1558 90)⟩,⟨(R (R Z2457 u16 16) u44 44),Z7399,(R (R Z2457 u16 16) u44 44),(R (R Z2457 u16 16) u44 44)⟩,Z3158⟩,⟨⟨(R u78 Z708 78),(R (R Z5259 u29 29) u93 93),(R u78 Z708 78),(R u78 Z708 78)⟩,⟨Z1782,Z6316,Z1782,Z1782⟩,⟨Z2639,(R (R Z7822 u64 64) u128 128),Z2639,Z2639⟩,Z3493⟩,⟨⟨(R u87 Z1072 87),(R Z5495 u22 22),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨(R Z1995 u110 110),Z6584,(R Z1995 u110 110),(R Z1995 u110 110)⟩,Z2795,Z3759⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z4336 u22 22),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1351 90),(R (R Z5749 u29 29) u93 93),(R u90 Z1351 90),(R u90 Z1351 90)⟩,⟨(R u107 Z2235 107),(R (R (R Z6862 u4 4) u64 64) u128 128),(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u90 Z2991 90)⟩,⟨⟨(R (R u8 (R Z375 u4 4) 8) u16 16),Z4610,(R (R u8 (R Z375 u4 4) 8) u16 16),(R (R u8 (R Z375 u4 4) 8) u16 16)⟩,⟨(R u87 Z1606 87),Z6048,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u113 Z2508 113),(R (R Z7482 u64 64) u128 128),(R u113 Z2508 113),(R u113 Z2508 113)⟩,(R Z3234 u64 64)⟩,⟨⟨Z772,Z5296,Z772,Z772⟩,⟨(R (R Z1862 u4 4) u44 44),Z6358,(R (R Z1862 u4 4) u44 44),(R (R Z1862 u4 4) u44 44)⟩,(R Z2678 u84 84),Z3578⟩,⟨⟨Z1140,(R (R Z5658 u29 29) u93 93),Z1140,Z1140⟩,⟨Z2050,(R (R Z6670 u64 64) u128 128),Z2050,Z2050⟩,(R u87 Z2828 87),Z3818⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4484,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1394,Z5789,Z1394,Z1394⟩,⟨(R u45 Z2307 45),(R (R Z7144 u64 64) u128 128),(R u45 Z2307 45),(R u45 Z2307 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z4694,(R u90 (R u78 Z502 78) 90),(R u90 (R u78 Z502 78) 90)⟩,⟨(R (R Z1651 u16 16) u64 64),Z6130,(R (R Z1651 u16 16) u64 64),(R (R Z1651 u16 16) u64 64)⟩,⟨(R u49 Z2526 49),(R (R Z7642 u64 64) u128 128),(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R Z5448 u22 22),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1886,Z6450,Z1886,Z1886⟩,Z2736,Z3639⟩,⟨⟨(R u87 Z1184 87),Z5694,(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2066,(R (R (R Z6730 u4 4) u64 64) u128 128),Z2066,Z2066⟩,(R Z2864 u64 64),Z3858⟩⟩,⟨⟨⟨Z244,(R (R Z4526 u29 29) u93 93),Z244,Z244⟩,⟨(R u20 Z1431 20),Z5835,(R u20 Z1431 20),(R u20 Z1431 20)⟩,⟨(R u45 Z2330 45),(R Z7354 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,(R Z3099 u128 128)⟩,⟨⟨(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R Z5215 u22 22),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z587 u4 4) 12) u16 16) u44 44)⟩,⟨Z1742,Z6210,Z1742,Z1742⟩,⟨(R u113 Z2558 113),(R (R Z7762 u64 64) u128 128),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3399⟩,⟨⟨(R u20 Z994 20),(R Z5473 u22 22),(R u20 Z994 20),(R u20 Z994 20)⟩,⟨Z1959,Z6506,Z1959,Z1959⟩,Z2774,Z3684⟩,⟨⟨(R u20 (R u8 Z1218 8) 20),(R (R Z5717 u29 29) u93 93),(R u20 (R u8 Z1218 8) 20),(R u20 (R u8 Z1218 8) 20)⟩,⟨(R Z2099 u72 72),(R (R Z6773 u4 4) u16 16),(R Z2099 u72 72),(R Z2099 u72 72)⟩,(R Z2890 u128 128),Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4240,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u90 Z1337 90),(R (R Z5737 u29 29) u93 93),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨(R u43 Z2222 43),(R Z6818 u4 4),(R u43 Z2222 43),(R u43 Z2222 43)⟩,(R u90 Z2976 90)⟩,⟨⟨Z341,(R (R Z4551 u29 29) u93 93),Z341,Z341⟩,⟨(R u90 (R u78 Z1562 78) 90),(R Z5994 u4 4),(R u90 (R u78 Z1562 78) 90),(R u90 (R u78 Z1562 78) 90)⟩,⟨(R (R Z2482 u110 110) u128 128),(R (R Z7410 u64 64) u128 128),(R (R Z2482 u110 110) u128 128),(R (R Z2482 u110 110) u128 128)⟩,(R Z3182 u64 64)⟩,⟨⟨(R (R u78 Z720 78) u110 110),(R (R Z5263 u29 29) u93 93),(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R u43 Z1802 43),Z6330,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u20 Z2648 20),(R (R Z7842 u64 64) u128 128),(R u20 Z2648 20),(R u20 Z2648 20)⟩,Z3512⟩,⟨⟨Z1125,(R Z5499 u22 22),Z1125,Z1125⟩,⟨Z2018,(R (R Z6598 u64 64) u128 128),Z2018,Z2018⟩,(R Z2810 u23 23),Z3763⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4352 u22 22),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1356 90),Z5753,(R u90 Z1356 90),(R u90 Z1356 90)⟩,⟨(R u107 Z2240 107),(R (R (R Z6877 u4 4) u64 64) u128 128),(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u43 Z3002 43)⟩,⟨⟨Z406,Z4632,Z406,Z406⟩,⟨(R u87 Z1616 87),Z6066,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2512 113),Z7502,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3252⟩,⟨⟨Z776,Z5304,Z776,Z776⟩,⟨Z1870,Z6372,Z1870,Z1870⟩,(R u49 Z2682 49),Z3603⟩,⟨⟨Z1145,(R (R Z5662 u29 29) u93 93),Z1145,Z1145⟩,⟨Z2054,Z6684,Z2054,Z2054⟩,(R u87 Z2833 87),Z3825⟩⟩,⟨⟨⟨(R (R (R Z188 u72 72) u76 76) u84 84),Z4500,(R (R (R Z188 u72 72) u76 76) u84 84),(R (R (R Z188 u72 72) u76 76) u84 84)⟩,⟨Z1409,Z5803,Z1409,Z1409⟩,⟨(R u45 Z2311 45),(R (R Z7256 u64 64) u128 128),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3052⟩,⟨⟨Z512,Z4708,Z512,Z512⟩,⟨Z1668,Z6150,Z1668,Z1668⟩,⟨(R u49 Z2530 49),Z7662,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3335⟩,⟨⟨(R u90 Z926 90),(R Z5452 u22 22),(R u90 Z926 90),(R u90 Z926 90)⟩,⟨Z1890,Z6460,Z1890,Z1890⟩,Z2748,Z3654⟩,⟨⟨(R u87 Z1188 87),Z5705,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2076,(R Z6736 u4 4),Z2076,Z2076⟩,Z2869,Z3862⟩⟩,⟨⟨⟨(R (R Z272 u14 14) u22 22),(R (R Z4534 u29 29) u93 93),(R (R Z272 u14 14) u22 22),(R (R Z272 u14 14) u22 22)⟩,⟨(R u90 Z1443 90),Z5847,(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u45 Z2335 45),(R Z7364 u16 16),(R u45 Z2335 45),(R u45 Z2335 45)⟩,(R Z3103 u128 128)⟩,⟨⟨(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R Z5219 u22 22),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44),(R (R (R u12 (R Z591 u4 4) 12) u16 16) u44 44)⟩,⟨Z1755,Z6226,Z1755,Z1755⟩,⟨(R u49 Z2587 49),Z7771,(R u49 Z2587 49),(R u49 Z2587 49)⟩,Z3434⟩,⟨⟨(R u20 Z1002 20),(R Z5479 u22 22),(R u20 Z1002 20),(R u20 Z1002 20)⟩,⟨Z1966,Z6534,Z1966,Z1966⟩,Z2778,Z3712⟩,⟨⟨(R u87 Z1229 87),(R (R Z5721 u29 29) u93 93),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R (R (R Z6778 u4 4) u16 16) u64 64) u128 128),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z2916,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p26801 ok26801)
