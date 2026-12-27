import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1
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
private def s21820 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 139651802185806) (lf 57349) (lf 57349)) (node (lf 15772000427) (lf 129757942218856) (lf 15772000427) (lf 15772000427)) (lf 134704470204565) (lf 17249067201)) (node (node (lf 110512261177481) (lf 14161428530) (lf 110512261177481) (lf 110512261177481)) (lf 12953460905) (lf 2105561) (lf 3490125)) (node (node (lf 44533509398541) (lf 114358605185036) (lf 44533509398541) (lf 44533509398541)) (lf 565315) (lf 128108541313192) (lf 14228676692)) (node (node (lf 12819095707) (lf 127554489745446) (lf 12819095707) (lf 12819095707)) (lf 100344827939109294114897932) (lf 139104664461525) (lf 7600977371862391160848))) (node (node (node (lf 7158066364012550996100) (lf 864793393640194078) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 59926672416781) (lf 1153049061915164752) (lf 59926672416781) (lf 59926672416781)) (lf 2023623) (lf 3457297)) (node (node (lf 13624270987) (lf 140753864646772) (lf 13624270987) (lf 13624270987)) (lf 1089973376418857106) (lf 1892547) (lf 3514795)) (node (node (lf 11879456905) (lf 93468018163726) (lf 11879456905) (lf 11879456905)) (lf 8412670172896167502018) (lf 8389501005) (lf 918841537910636588)) (node (node (lf 1466531) (lf 134151828045866) (lf 1466531) (lf 1466531)) (lf 8117504253868195217548) (lf 8523849851) (lf 102265185058846))) (node (node (node (lf 10000375941) (lf 9298077849736501100602) (lf 10000375941) (lf 10000375941)) (lf 1062944631225090188) (lf 1007643) (lf 3227941)) (node (node (lf 112711552835717) (lf 97865662087176) (lf 112711552835717) (lf 112711552835717)) (lf 11585104751532957843482) (lf 15906709733) (lf 3219847)) (node (node (lf 117110136283269) (lf 90169885884436) (lf 117110136283269) (lf 117110136283269)) (lf 57729796874249) (lf 1135037413527748780) (lf 1144030866671910996)) (node (node (lf 8412490009117514285188) (lf 1153035865627951152) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1712209) (lf 1711436586065756252) (lf 102266124582956))) (node (node (node (lf 13355835527) (lf 950349690858405902) (lf 13355835527) (lf 13355835527)) (lf 16040419471) (lf 8389369933) (lf 3244337)) (node (node (lf 13892722831) (lf 90169349013516) (lf 13892722831) (lf 13892722831)) (lf 8523341883) (lf 16577798375) (lf 107215269789712)) (node (node (lf 12550627475) (lf 107763145932836) (lf 12550627475) (lf 12550627475)) (lf 8560262142083443753096) (lf 7315529777) (lf 1134986279256293392)) (node (node (lf 128104984289445) (lf 114361960628286) (lf 128104984289445) (lf 128104984289445)) (lf 14027432137) (lf 69827243663423) (lf 12886425658)))) (node (node (node (node (lf 1138821) (lf 105563719712796) (lf 1138821) (lf 1138821)) (node (lf 15772115115) (lf 130857722298476) (lf 15772115115) (lf 15772115115)) (lf 9002984002601856041108) (lf 3227907)) (node (node (lf 900812293645844612) (lf 13959323728) (lf 900812293645844612) (lf 900812293645844612)) (lf 97318390276241) (lf 942181) (lf 3457359)) (node (node (lf 9731956877) (lf 134149814779916) (lf 9731956877) (lf 9731956877)) (lf 1613893) (lf 7449960491) (lf 109964249595932)) (node (node (lf 12953313425) (lf 17181229094) (lf 12953313425) (lf 12953313425)) (lf 130305886871749) (lf 1135041812513980628) (lf 1376284))) (node (node (node (lf 2483101701) (lf 1144019869072605214) (lf 2483101701) (lf 2483101701)) (node (lf 97318390292621) (lf 1153051262549065832) (lf 97318390292621) (lf 97318390292621)) (lf 5973385289) (lf 3440925)) (node (node (lf 1155085) (lf 7231754255613330292744) (lf 1155085) (lf 1155085)) (lf 134702322458773) (lf 1925283) (lf 3285391)) (node (node (lf 7674638247921714299016) (lf 1153018271159943182) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 8412670172895966150788) (lf 139104127639757) (lf 105565599850554)) (node (node (lf 10773348923200854310916) (lf 104465416306736) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8707854109071898083468) (lf 16980599027) (lf 113260301500446))) (node (node (node (lf 13221666949) (lf 1135019269169315916) (lf 13221666949) (lf 13221666949)) (lf 11879669903) (lf 2056413) (lf 3211559)) (node (node (lf 918828891648401546) (lf 127552476479496) (lf 918828891648401546) (lf 918828891648401546)) (lf 105015911211163) (lf 16443613413) (lf 3441021)) (node (node (lf 954862087049461892) (lf 96766955749396) (lf 954862087049461892) (lf 954862087049461892)) (lf 128107132035269) (lf 17114718439) (lf 94567664025616)) (node (node (lf 1324114368157466630) (lf 1153049059767681072) (lf 1324114368157466630) (lf 1324114368157466630)) (lf 5436465225) (lf 141304224768245) (lf 113261241024556))) (node (node (node (lf 1122313) (lf 950363984912433172) (lf 1122313) (lf 1122313)) (lf 855780697633505422) (lf 1810637) (lf 3350935)) (node (node (lf 13892706439) (lf 1153012773467504652) (lf 13892706439) (lf 13892706439)) (lf 140200686117051) (lf 16040911047) (lf 1144021517400522768)) (node (node (lf 10478164980977407000588) (lf 130852890460196) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 15772262603) (lf 1657385142991847472) (lf 105564391735312)) (node (node (lf 1044931881915957412) (lf 134153170223166) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 941365585509941392) (lf 14093884496544365527102) (lf 139650460008506)))) (node (node (node (node (lf 1138823) (lf 139649252048924) (lf 1138823) (lf 1138823)) (node (lf 26941055131685) (lf 17181868148) (lf 26941055131685) (lf 26941055131685)) (lf 12617996333166321254422) (lf 3350935)) (node (node (lf 2885787659) (lf 15973638254) (lf 2885787659) (lf 2885787659)) (lf 11289920815357025861650) (lf 106994141370981130044981282) (lf 3424597)) (node (node (lf 14026940559) (lf 1153029266142167052) (lf 14026940559) (lf 14026940559)) (lf 97926681115943859833552900) (lf 15906726059) (lf 138551552344092)) (node (node (lf 12886196368) (lf 9002803834970951778346) (lf 12886196368) (lf 12886196368)) (lf 114912724033677) (lf 9298262528114529304756) (lf 1572892))) (node (node (node (lf 4630618117) (lf 138551351378044) (lf 4630618117) (lf 4630618117)) (node (lf 130303739125901) (lf 1153055660864077932) (lf 130303739125901) (lf 130303739125901)) (lf 14564368585) (lf 3359007)) (node (node (lf 42334217707533) (lf 1152999579059339272) (lf 42334217707533) (lf 42334217707533)) (lf 1098977826827436180) (lf 8929278100447367282850) (lf 3482023)) (node (node (lf 10403094675) (lf 114358739402766) (lf 10403094675) (lf 10403094675)) (lf 15503794375) (lf 139104127590573) (lf 116561320345684)) (node (node (lf 125905692598437) (lf 129754184122416) (lf 125905692598437) (lf 125905692598437)) (lf 100949364644900102929465358) (lf 17114816747) (lf 11544100908))) (node (node (node (lf 2617319431) (lf 1144030866470584404) (lf 2617319431) (lf 2617319431)) (lf 12819243151) (lf 1728667) (lf 3195179)) (node (node (lf 43432789811215) (lf 17180983304) (lf 43432789811215) (lf 43432789811215)) (lf 855786745484361882) (lf 16443547813) (lf 3383707)) (node (node (lf 10671546503) (lf 127553281785876) (lf 10671546503) (lf 10671546503)) (lf 128106595131529) (lf 7449976937) (lf 109960827043856)) (node (node (lf 1035920284480454790) (lf 1153052358302613552) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 5436448785) (lf 141304224653533) (lf 12483723322))) (node (node (node (lf 1188989884648439812) (lf 14161313828) (lf 1188989884648439812) (lf 1188989884648439812)) (lf 1071961176731336846) (lf 16980353229) (lf 3227973)) (node (node (lf 9346855575561) (lf 7674638245168773726220) (lf 9346855575561) (lf 9346855575561)) (lf 17114325179) (lf 1908841) (lf 1474723)) (node (node (lf 1279072873654419468) (lf 8707800041680603316260) (lf 1279072873654419468) (lf 1279072873654419468)) (lf 1679437) (lf 16443662515) (lf 1135006071808557072)) (node (node (lf 1400875) (lf 129755526299716) (lf 1400875) (lf 1400875)) (lf 1990867) (lf 140204578889967) (lf 14228652116)))) (node (node (node (node (lf 1335435) (lf 105565598990364) (lf 1335435) (lf 1335435)) (node (lf 59926403964965) (lf 1153049061109858372) (lf 59926403964965) (lf 59926403964965)) (lf 1777815) (lf 3293449)) (node (node (lf 11476770955) (lf 1098994321514725456) (lf 11476770955) (lf 11476770955)) (lf 837768498751226002) (lf 1876163) (lf 3359067)) (node (node (lf 114908697043081) (lf 1153051256375050252) (lf 114908697043081) (lf 114908697043081)) (lf 117111478853765) (lf 16846250155) (lf 98967590559788)) (node (node (lf 417827) (lf 114360618450986) (lf 417827) (lf 417827)) (lf 121509793800333) (lf 139654554599654) (lf 17046683676))) (node (node (node (lf 9463472261) (lf 116561118920788) (lf 9463472261) (lf 9463472261)) (lf 130303739076749) (lf 761883) (lf 3490079)) (node (node (lf 112711552835723) (lf 91268592222216) (lf 112711552835723) (lf 112711552835723)) (lf 516135) (lf 7315693637) (lf 3424633)) (node (node (lf 12013756563) (lf 134149948997646) (lf 12013756563) (lf 12013756563)) (lf 1646665) (lf 1135037413930598572) (lf 1135017070347386952)) (node (node (lf 125906229502117) (lf 8560226095687728234544) (lf 125906229502117) (lf 125906229502117)) (lf 936862535504150670) (lf 9372081034555501134010) (lf 14228455508))) (node (node (node (lf 11208302727) (lf 950357387037261832) (lf 11208302727) (lf 11208302727)) (lf 11476983951) (lf 1126020867216195738) (lf 3326251)) (node (node (lf 113809185431691) (lf 1152999579327774732) (lf 113809185431691) (lf 113809185431691)) (lf 1126002723126591642) (lf 7449944167) (lf 3506559)) (node (node (lf 3959676955) (lf 93469494558756) (lf 3959676955) (lf 3959676955)) (lf 7969930299079227113608) (lf 7449944113) (lf 138548129792016)) (node (node (lf 97318121824393) (lf 127555295051826) (lf 97318121824393) (lf 97318121824393)) (lf 114912858316945) (lf 1153060609606975708) (lf 13825900622))) (node (node (node (lf 110510650499207) (lf 14161362986) (lf 110510650499207) (lf 110510650499207)) (lf 167129056116752) (lf 1810649) (lf 3408201)) (node (node (lf 44531361898505) (lf 8707664920497642422284) (lf 44531361898505) (lf 44531361898505)) (lf 12953575601) (lf 128108541542600) (lf 1597632)) (node (node (lf 10551960982613777399822) (lf 97867675353126) (lf 10551960982613777399822) (lf 10551960982613777399822)) (lf 100344827939109294114947140) (lf 2007157) (lf 918839886764146704)) (node (node (lf 90068884532266470469812234) (lf 129756331606096) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (lf 64327135043605) (lf 1153061708850118846) (lf 139651399532616))))) (node (node (node (node (node (lf 90119) (lf 138552693194836) (lf 90119) (lf 90119)) (node (lf 102815948431499) (lf 130857453863016) (lf 102815948431499) (lf 102815948431499)) (lf 9003002018649834406084) (lf 17249050817)) (node (node (lf 756683911430455428) (lf 1071972721737187378) (lf 756683911430455428) (lf 756683911430455428)) (lf 11879653521) (lf 2105553) (lf 3539277)) (node (node (lf 44533509398537) (lf 127552744914956) (lf 44533509398537) (lf 44533509398537)) (lf 1614019) (lf 128108407095464) (lf 16913031292)) (node (node (lf 10671546511) (lf 129753513033766) (lf 10671546511) (lf 10671546511)) (lf 114912724082885) (lf 139104664461493) (lf 9298077826646756917264))) (node (node (node (lf 1089541) (lf 927847086958428190) (lf 1089541) (lf 1089541)) (node (lf 59926403915789) (lf 8781713142954398154832) (lf 59926403915789) (lf 59926403915789)) (lf 1630359) (lf 3277077)) (node (node (lf 11476885643) (lf 5239505895649074839560) (lf 11476885643) (lf 11476885643)) (lf 99517816152213) (lf 1892515) (lf 3195235)) (node (node (lf 14026940553) (lf 96766553096206) (lf 14026940553) (lf 14026940553)) (lf 7822338331541218279556) (lf 8389500973) (lf 1135014320024813612)) (node (node (lf 1351717) (lf 17181261866) (lf 1351717) (lf 1351717)) (lf 8707800064226900869260) (lf 8389615675) (lf 12886196254))) (node (node (node (lf 11074117765) (lf 927851487286640712) (lf 11074117765) (lf 11074117765)) (lf 1062946280693858444) (lf 104576584825608356753915930) (lf 3309861)) (node (node (lf 774698310208405636) (lf 104462731952136) (lf 774698310208405636) (lf 774698310208405636)) (lf 11585104749883086422042) (lf 16443580645) (lf 3375485)) (node (node (lf 98966046916740) (lf 7231862348601457147924) (lf 98966046916740) (lf 98966046916740)) (lf 99135754527527676485877828) (lf 1957999) (lf 9663905808)) (node (node (lf 8412526037914533249156) (lf 8707908134668730171440) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 44535523156041) (lf 1711436586065690716) (lf 12886310956))) (node (node (node (lf 11208417415) (lf 14161133582) (lf 11208417415) (lf 11208417415)) (lf 12819161231) (lf 6241755165) (lf 3227955)) (node (node (lf 10671480971) (lf 7231862344203410636812) (lf 10671480971) (lf 10671480971)) (lf 69823216705567) (lf 15638257863) (lf 900827137522073616)) (node (node (lf 12550627467) (lf 114360215797796) (lf 12550627467) (lf 12550627467)) (lf 1663051) (lf 7047094321) (lf 6862900443329807499280)) (node (node (lf 128104447385737) (lf 127556100358206) (lf 128104447385737) (lf 128104447385737)) (lf 114912724066449) (lf 1720444884832075870) (lf 112162668904506)))) (node (node (node (node (lf 1204357) (lf 1144001175226662940) (lf 1204357) (lf 1204357)) (node (lf 15771984011) (lf 134156257230956) (lf 15771984011) (lf 15771984011)) (lf 9003002017000365523092) (lf 3252619)) (node (node (lf 900812294115631238) (lf 14161674320) (lf 900812294115631238) (lf 900812294115631238)) (lf 864788446778294416) (lf 876647) (lf 3539279)) (node (node (lf 114908697059469) (lf 17181016076) (lf 114908697059469) (lf 114908697059469)) (lf 46734412161093) (lf 16040960235) (lf 112163272884252)) (node (node (lf 1302673) (lf 1153029267886997542) (lf 1302673) (lf 1302673)) (lf 112713566560397) (lf 1135041812513980596) (lf 11543085084))) (node (node (node (lf 4630585349) (lf 9298077834343338311710) (lf 4630585349) (lf 4630585349)) (node (lf 130304007577771) (lf 1153052362060709992) (lf 130304007577771) (lf 130304007577771)) (lf 729173) (lf 3473693)) (node (node (lf 24740152582155) (lf 1152998479547695112) (lf 24740152582155) (lf 24740152582155)) (lf 99517749035156) (lf 1990851) (lf 3375473)) (node (node (lf 1204243) (lf 7674647253467540111374) (lf 1204243) (lf 1204243)) (lf 1630279) (lf 139104127639725) (lf 109964250579016)) (node (node (lf 1315106069256880132) (lf 107763951239216) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 61028331806735) (lf 16980599019) (lf 116558836432926))) (node (node (node (lf 13221798021) (lf 954876383585796174) (lf 13221798021) (lf 13221798021)) (lf 16040468651) (lf 1810587) (lf 3227943)) (node (node (lf 918828891447050372) (lf 129751499767816) (lf 918828891447050372) (lf 918828891447050372)) (lf 138001528610987) (lf 15906676933) (lf 3506557)) (node (node (lf 116560313360516) (lf 8707655917696434176020) (lf 116560313360516) (lf 116560313360516)) (lf 114912455598217) (lf 16040911055) (lf 12080775184)) (node (node (lf 11342766215) (lf 8781713125362212110384) (lf 11342766215) (lf 11342766215)) (lf 44535523123217) (lf 141304224768237) (lf 116559775957036))) (node (node (node (lf 1188959098322862084) (lf 140751649538068) (lf 1188959098322862084) (lf 1188959098322862084)) (lf 1071961176731369638) (lf 2072797) (lf 3547567)) (node (node (lf 13892837519) (lf 93467883945996) (lf 13892837519) (lf 13892837519)) (lf 12953575583) (lf 16040911015) (lf 1597468)) (node (node (lf 1279072873654468628) (lf 134151425392676) (lf 1279072873654468628) (lf 1279072873654468628)) (lf 13758980235) (lf 7852679219) (lf 927833891879370768)) (node (node (lf 8560081976655523119240) (lf 17181425726) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 696403) (lf 141304358985967) (lf 13423345736)))) (node (node (node (node (lf 1204359) (lf 837764092583575580) (lf 1204359) (lf 1204359)) (node (lf 26941055131661) (lf 7674728344649111994430) (lf 26941055131661) (lf 26941055131661)) (lf 1777875) (lf 3178761)) (node (node (lf 2885804043) (lf 16376291444) (lf 2885804043) (lf 2885804043)) (lf 102816485367955) (lf 1892581) (lf 3490133)) (node (node (lf 114910844559503) (lf 8707800028486463782924) (lf 114910844559503) (lf 114910844559503)) (lf 117111747322053) (lf 16846282987) (lf 774708756708950046)) (node (node (lf 303139) (lf 97867943788586) (lf 303139) (lf 303139)) (lf 121510062301325) (lf 1135041811574325428) (lf 13690830876))) (node (node (node (lf 2483200005) (lf 954873083440300104) (lf 2483200005) (lf 2483200005)) (lf 97318390243469) (lf 1777865) (lf 3408159)) (node (node (lf 42334217805837) (lf 81372987424776) (lf 42334217805837) (lf 42334217805837)) (lf 134152566636692) (lf 1876069) (lf 3252619)) (node (node (lf 12013707411) (lf 127552879132686) (lf 12013707411) (lf 12013707411)) (lf 13490512007) (lf 130307497500845) (lf 138551552901244)) (node (node (lf 99517145063557) (lf 130853695766576) (lf 99517145063557) (lf 99517145063557)) (lf 100949364644900102929432590) (lf 17114816699) (lf 1474728))) (node (node (node (lf 2617368583) (lf 7600977402648716738632) (lf 2617368583) (lf 2617368583)) (lf 16040583345) (lf 2056395) (lf 3244331)) (node (node (lf 9961376916589078724614) (lf 6493893502061884063756) (lf 9961376916589078724614) (lf 9961376916589078724614)) (lf 1126004372998078634) (lf 15369543845) (lf 3408255)) (node (node (lf 86871553228934) (lf 129752305074196) (lf 86871553228934) (lf 86871553228934)) (lf 128107132035209) (lf 7449976913) (lf 112159850332176)) (node (node (lf 97318121824421) (lf 1153055656837546032) (lf 97318121824421) (lf 97318121824421)) (lf 5436416017) (lf 139104664527069) (lf 1573044))) (node (node (node (lf 1188989885118226438) (lf 950363985986175012) (lf 1188989885118226438) (lf 1188989885118226438)) (lf 1071961176328683662) (lf 778319) (lf 3260741)) (node (node (lf 26939175854093) (lf 8707655913298387664908) (lf 26939175854093) (lf 26939175854093)) (lf 140200551866527) (lf 860233) (lf 1597620)) (node (node (lf 1302559) (lf 93469628776486) (lf 1302559) (lf 1302559)) (lf 59928820162629) (lf 16577880243) (lf 7527109330774125920272)) (node (node (lf 10994520700901422022666) (lf 130855037943876) (lf 10994520700901422022666) (lf 10994520700901422022666)) (lf 1728659) (lf 1153061709118619886) (lf 16913006716)))) (node (node (node (node (lf 1597579) (lf 918836583665713180) (lf 1597579) (lf 1597579)) (node (lf 59926403964941) (lf 8707908152260916215888) (lf 59926403964941) (lf 59926403964941)) (lf 1728711) (lf 3326217)) (node (node (lf 13624254603) (lf 1099005866588143720) (lf 13624254603) (lf 13624254603)) (lf 1089973376486105250) (lf 1876131) (lf 3391835)) (node (node (lf 11879456909) (lf 90169483231246) (lf 11879456909) (lf 11879456909)) (lf 125908377247941) (lf 15772246187) (lf 837764099630121004)) (node (node (lf 1351843) (lf 127554758180906) (lf 1351843) (lf 1351843)) (lf 130305886822541) (lf 958569) (lf 11275583518))) (node (node (node (lf 10000343173) (lf 138551351476348) (lf 10000343173) (lf 10000343173)) (lf 792728653582860428) (lf 680011) (lf 3522847)) (node (node (lf 95117487743109) (lf 93467615510536) (lf 95117487743109) (lf 95117487743109)) (lf 4228276263) (lf 7315693605) (lf 3449251)) (node (node (lf 1220629) (lf 17181032462) (lf 1220629) (lf 1220629)) (lf 57729796874309) (lf 1067481769849749676) (lf 954875284275494988)) (node (node (lf 125906229436549) (lf 8707800048277673082928) (lf 125906229436549) (lf 125906229436549)) (lf 1071971074416656526) (lf 2072701) (lf 16912810108))) (node (node (node (lf 13355786375) (lf 14161084424) (lf 13355786375) (lf 13355786375)) (lf 16040419495) (lf 6241820749) (lf 3391789)) (node (node (lf 9731956871) (lf 6051198665889813790732) (lf 9731956871) (lf 9731956871)) (lf 9224227823600260169882) (lf 7047274535) (lf 3539327)) (node (node (lf 10671579283) (lf 96768029491236) (lf 10671579283) (lf 10671579283)) (lf 8560226109437932765320) (lf 7449747505) (lf 139647641436176)) (node (node (lf 128104984289447) (lf 129754318340146) (lf 128104984289447) (lf 128104984289447)) (lf 14027448521) (lf 1153060609606910172) (lf 14228553812))) (node (node (node (lf 110512261111943) (lf 950357389721616432) (lf 110512261111943) (lf 110512261111943)) (lf 11879686313) (lf 1810641) (lf 3375437)) (node (node (lf 44533509398543) (lf 1153019370537369612) (lf 44533509398543) (lf 44533509398543)) (lf 17248559295) (lf 128108541542568) (lf 13423370312)) (node (node (lf 10551960982613777367054) (lf 104464745218086) (lf 10551960982613777367054) (lf 10551960982613777367054)) (lf 100344237589254090412032012) (lf 8389566549) (lf 927847086018904080)) (node (node (lf 10994736881380117200906) (lf 130855843250256) (lf 10994736881380117200906) (lf 10994736881380117200906)) (lf 102762974726248130400632900) (lf 1148555360443678910) (lf 116561923440716))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 139652204838996) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 129205167038635) (lf 134155988795496) (lf 129205167038635) (lf 129205167038635)) (lf 8117540287063797563540) (lf 141304291885248)) (node (node (lf 900799099506311300) (lf 14161526846) (lf 900799099506311300) (lf 900799099506311300)) (lf 12953460881) (lf 140752254075088) (lf 3359055)) (node (node (lf 10035389090457605750796) (lf 129751768203276) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 1630403) (lf 1925227) (lf 17047249022)) (node (node (lf 12819095695) (lf 130853024677926) (lf 12819095695) (lf 12819095695)) (lf 130306155323595) (lf 139104664330421) (lf 9372080975723843518480))) (node (node (node (lf 872488965) (lf 954868684722700318) (lf 872488965) (lf 872488965)) (node (lf 11068532859376786243596) (lf 1153052360450097232) (lf 11068532859376786243596) (lf 11068532859376786243596)) (lf 2023575) (lf 3375389)) (node (node (lf 13624500363) (lf 6493884492663606050824) (lf 13624500363) (lf 13624500363)) (lf 134702322573477) (lf 1990891) (lf 3228003)) (node (node (lf 114910844559497) (lf 7674638246268285353998) (lf 114910844559497) (lf 114910844559497)) (lf 8412634141899923931268) (lf 7315497005) (lf 102266662314042)) (node (node (lf 1315075282931302404) (lf 97868346441776) (lf 1315075282931302404) (lf 1315075282931302404)) (lf 8707854109071898132620) (lf 8523833403) (lf 109961766567966))) (node (node (node (lf 13221601413) (lf 1135017070146060360) (lf 13221601413) (lf 13221601413)) (lf 11879669927) (lf 1810643) (lf 3326245)) (node (node (lf 918813498284261508) (lf 107761266884616) (lf 918813498284261508) (lf 918813498284261508)) (lf 105015911276715) (lf 15638241477) (lf 3391869)) (node (node (lf 116558232961156) (lf 91269397528596) (lf 116558232961156) (lf 116558232961156)) (lf 99135754527527676485877768) (lf 8523735119) (lf 86871082516496)) (node (node (lf 8412526040113556504708) (lf 8781695110963702595632) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465229) (lf 14020088513050675347548) (lf 109962706092076))) (node (node (node (lf 13356032135) (lf 950350790772703252) (lf 13356032135) (lf 13356032135)) (lf 16040583335) (lf 8389369885) (lf 3277107)) (node (node (lf 13892706443) (lf 6494001588452941152268) (lf 13892706443) (lf 13892706443)) (lf 8523341855) (lf 15638257831) (lf 918841536031588368)) (node (node (lf 837756402512576650) (lf 127554355527716) (lf 837756402512576650) (lf 837756402512576650)) (lf 5302231115) (lf 1657385143260479568) (lf 9297870661063897497616)) (node (node (lf 128104984289417) (lf 129755123646526) (lf 128104984289417) (lf 128104984289417)) (lf 14027432081) (lf 1720444884831944766) (lf 116560715481146)))) (node (node (node (node (lf 1335429) (lf 109962437656604) (lf 1335429) (lf 1335429)) (node (lf 8633913990596238000266) (lf 17181802604) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 680007) (lf 3285391)) (node (node (lf 900812294115631236) (lf 15570985064) (lf 900812294115631236) (lf 900812294115631236)) (lf 1466419) (lf 942187) (lf 3375445)) (node (node (lf 9731956873) (lf 8707718963693170966540) (lf 9731956873) (lf 9731956873)) (lf 97926681079912863791333380) (lf 16846266603) (lf 116559171977244)) (node (node (lf 1581215) (lf 96768432144426) (lf 1581215) (lf 1581215)) (lf 130305886871693) (lf 1135041812513849524) (lf 1474588))) (node (node (node (lf 1409392645) (lf 112163072311372) (lf 1409392645) (lf 1409392645)) (node (lf 95119232770189) (lf 1153055660595642472) (lf 95119232770189) (lf 95119232770189)) (lf 729161) (lf 3490077)) (node (node (lf 24740957921293) (lf 6493893499862860808200) (lf 24740957921293) (lf 24740957921293)) (lf 134152566751396) (lf 1990819) (lf 3408241)) (node (node (lf 3422724115) (lf 104463134605326) (lf 3422724115) (lf 3422724115)) (lf 5302198343) (lf 130307900154029) (lf 112163072270412)) (node (node (lf 99517413531813) (lf 114361021104176) (lf 99517413531813) (lf 99517413531813)) (lf 100949364644900102929465414) (lf 16980598971) (lf 138549069316126))) (node (node (node (lf 1105927) (lf 1135020368680943694) (lf 1105927) (lf 1105927)) (lf 11879637135) (lf 1728715) (lf 3309863)) (node (node (lf 918828891648401540) (lf 130851011411976) (lf 918828891648401540) (lf 918828891648401540)) (lf 102816351084699) (lf 15906676901) (lf 3539325)) (node (node (lf 253975) (lf 107762072190996) (lf 253975) (lf 253975)) (lf 128107668906181) (lf 17114718415) (lf 102264245534736)) (node (node (lf 15503532199) (lf 9003074054247129382960) (lf 15503532199) (lf 15503532199)) (lf 5436465169) (lf 139105067245805) (lf 138550008840236))) (node (node (node (lf 9740205138888510980100) (lf 950350791846445092) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1071953479747289230) (lf 14832804045) (lf 3178821)) (node (node (lf 7600770206283894702214) (lf 1153014972490792972) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 17114341567) (lf 15503777959) (lf 13087522846)) (node (node (lf 1279072873654468620) (lf 17181212708) (lf 1279072873654468620) (lf 1279072873654468620)) (lf 13893197963) (lf 16577896691) (lf 6862963493724590800912)) (node (node (lf 1044931881915957384) (lf 114362363281476) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 1745107) (lf 141304358953199) (lf 13691781196)))) (node (node (node (node (lf 1597575) (lf 12886376476) (lf 1597575) (lf 1597575)) (node (lf 59926672416811) (lf 1153055657777070142) (lf 59926672416811) (lf 59926672416811)) (lf 1777863) (lf 3211529)) (node (node (lf 9597722763) (lf 2097363) (lf 9597722763) (lf 9597722763)) (lf 133603213615283) (lf 1925349) (lf 3359063)) (node (node (lf 9731940489) (lf 8707908114877520871436) (lf 9731940489) (lf 9731940489)) (lf 112713432342661) (lf 16040943819) (lf 102265857007674)) (node (node (lf 319523) (lf 104465013653546) (lf 319523) (lf 319523)) (lf 130306155323533) (lf 17114783987) (lf 14227767324))) (node (node (node (lf 4630683653) (lf 7527109346167288709164) (lf 4630683653) (lf 4630683653)) (lf 130304007577765) (lf 761931) (lf 3440927)) (node (node (lf 95117487743115) (lf 90169080578056) (lf 95117487743115) (lf 95117487743115)) (lf 516147) (lf 7047258181) (lf 3375481)) (node (node (lf 10403111059) (lf 129751902421006) (lf 10403111059) (lf 10403111059)) (lf 13893165191) (lf 139104127393965) (lf 139650862964862)) (node (node (lf 125906229469349) (lf 134152230699056) (lf 125906229469349) (lf 125906229469349)) (lf 114912858300615) (lf 16846315707) (lf 1573032))) (node (node (node (lf 9597689991) (lf 950340894362599432) (lf 9597689991) (lf 9597689991)) (lf 16040468623) (lf 1663131) (lf 3260715)) (node (node (lf 9961593089371192508422) (lf 78074720927756) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 1126004372998078618) (lf 9003074085041038983332) (lf 3441023)) (node (node (lf 2080612379) (lf 1153049057888632852) (lf 2080612379) (lf 2080612379)) (lf 128107668906121) (lf 7449976881) (lf 113259361976336)) (node (node (lf 92919941079177) (lf 104465550524466) (lf 92919941079177) (lf 92919941079177)) (lf 114912858317001) (lf 9445872513900345131228) (lf 13423247432))) (node (node (node (lf 1188989885118226436) (lf 950356289538883622) (lf 1188989885118226436) (lf 1188989885118226436)) (lf 1450033) (lf 1040479) (lf 3293509)) (node (node (lf 44531361898509) (lf 1153018271025725452) (lf 44531361898509) (lf 44531361898509)) (lf 17114325151) (lf 128108608430249) (lf 13087752250)) (node (node (lf 10551960965571011592206) (lf 96768163708966) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 44535388872717) (lf 16846315699) (lf 9297996761853464100880)) (node (node (lf 10994736881380184383522) (lf 17181474884) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 1744981) (lf 1153061709118619838) (lf 17047224446)))) (node (node (node (node (lf 1335443) (lf 113262583201820) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 8781695128555888640080) (lf 26941055082509) (lf 26941055082509)) (lf 2023635) (lf 3162383)) (node (node (lf 10403045515) (lf 1099008065611399276) (lf 10403045515) (lf 10403045515)) (lf 1089970077883973778) (lf 1925351) (lf 3490139)) (node (node (lf 14026940557) (lf 91268994875406) (lf 14026940557) (lf 14026940557)) (lf 117111747289221) (lf 9224444023324234301610) (lf 900814494413422636)) (node (node (lf 1368227) (lf 129753781469226) (lf 1368227) (lf 1368227)) (lf 130306960629901) (lf 206715971502168) (lf 94568603549726))) (node (node (node (lf 11074084997) (lf 1135020367875637326) (lf 11074084997) (lf 11074084997)) (lf 1062946280693907620) (lf 1007691) (lf 3178789)) (node (node (lf 112709673787525) (lf 96766150443016) (lf 112709673787525) (lf 112709673787525)) (lf 1531963) (lf 7852564549) (lf 3473785)) (node (node (lf 1243039678521843716) (lf 7674701296663068655630) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 44535120437257) (lf 1135037413930401964) (lf 1135019269370642508)) (node (node (lf 6641602578041397330052) (lf 8781587024572645507120) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1071971074416623758) (lf 14020088513050675347548) (lf 17047027838))) (node (node (node (lf 10134610055) (lf 950356287794053132) (lf 10134610055) (lf 10134610055)) (lf 12819193999) (lf 8389369941) (lf 3178801)) (node (node (lf 113809185431687) (lf 81373255860236) (lf 113809185431687) (lf 113809185431687)) (lf 1564735) (lf 7449927719) (lf 13087408144)) (node (node (lf 10671579275) (lf 97867541135396) (lf 10671579275) (lf 10671579275)) (lf 8560262138234951729288) (lf 7315726417) (lf 98965710405648)) (node (node (lf 128104447402121) (lf 17181327410) (lf 128104447402121) (lf 128104447402121)) (lf 114912858284177) (lf 1139548161054703836) (lf 16912908412))) (node (node (node (lf 92918464454789) (lf 14161412144) (lf 92918464454789) (lf 92918464454789)) (lf 12953460909) (lf 2105565) (lf 3391821)) (node (node (lf 26939175837705) (lf 104463000387596) (lf 26939175837705) (lf 26939175837705)) (lf 17248559281) (lf 1049465172316979368) (lf 13691805772)) (node (node (lf 86441664369572064459407374) (lf 107763280150566) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 100344827885064449117683724) (lf 139104664576181) (lf 7527172381168909221904)) (node (node (lf 12550774955) (lf 134154378182736) (lf 12550774955) (lf 12550774955)) (lf 102762089264516544363790356) (lf 17249067261) (lf 138552156323916))))) (node (node (node (node (node (lf 1106053) (lf 139654889193596) (lf 1106053) (lf 1106053)) (node (lf 12550758539) (lf 17181769832) (lf 12550758539) (lf 12550758539)) (lf 9003002018649834406036) (lf 3195139)) (node (node (lf 7379454313395251101828) (lf 14161576004) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 106114751766697) (lf 843877) (lf 3440975)) (node (node (lf 79724190736521) (lf 130851279847436) (lf 79724190736521) (lf 79724190736521)) (lf 1663171) (lf 7315742763) (lf 94568939094044)) (node (node (lf 855771350710796430) (lf 134151559610406) (lf 855771350710796430) (lf 855771350710796430)) (lf 114912724082829) (lf 134705544077493) (lf 10603446300))) (node (node (node (lf 1409359877) (lf 1135012669817847838) (lf 1409359877) (lf 1409359877)) (node (lf 97318390292645) (lf 8781713156148537688168) (lf 97318390292645) (lf 97318390292645)) (lf 1108004269683425430) (lf 3391773)) (node (node (lf 7453250302387237781643) (lf 76974940848136) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 134702322573461) (lf 1925315) (lf 3342691)) (node (node (lf 14027202705) (lf 8707655914397899292686) (lf 14027202705) (lf 14027202705)) (lf 8412670170696942895236) (lf 68726792233005) (lf 107214867431482)) (node (node (lf 1315106069726666786) (lf 7010564485504485965872) (lf 1315106069726666786) (lf 1315106069726666786)) (lf 8707854107422429315212) (lf 17114833147) (lf 112160789856286))) (node (node (node (lf 11074183301) (lf 927853686309896268) (lf 11074183301) (lf 11074183301)) (lf 12819243179) (lf 1810635) (lf 3162407)) (node (node (lf 7527046280383705464964) (lf 114358336749576) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 105015911276699) (lf 15638241445) (lf 3416479)) (node (node (lf 116560313360530) (lf 93468420816916) (lf 116560313360530) (lf 116560313360530)) (lf 110514274869385) (lf 17114718443) (lf 11275468816)) (node (node (lf 1368103) (lf 9003056039848619868208) (lf 1368103) (lf 1368103)) (lf 44535523155985) (lf 1711436585663037532) (lf 112161729380396))) (node (node (node (lf 7305658333200028598407) (lf 14161182740) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 16040386703) (lf 1810645) (lf 3359035)) (node (node (lf 10671480967) (lf 91268860657676) (lf 10671480967) (lf 10671480967)) (lf 12953575611) (lf 16577847527) (lf 1135014318145765392)) (node (node (lf 1279038238836817932) (lf 129753378816036) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 13893214411) (lf 1657385143260282928) (lf 9371657637358869921808)) (node (node (lf 792726454291169416) (lf 130854635290686) (lf 792726454291169416) (lf 792726454291169416)) (lf 14027399313) (lf 1720444884026638398) (lf 138550948364346)))) (node (node (node (node (lf 1597573) (lf 113260972589084) (lf 1597573) (lf 1597573)) (node (lf 1417261) (lf 17181818990) (lf 1417261) (lf 1417261)) (lf 581655) (lf 3293443)) (node (node (lf 1006739467) (lf 15839420524) (lf 1006739467) (lf 1006739467)) (lf 63225878437907) (lf 942147) (lf 3391829)) (node (node (lf 11879456911) (lf 8707745985290935238668) (lf 11879456911) (lf 11879456911)) (lf 97926681115941660810297348) (lf 15906726091) (lf 116561319460892)) (node (node (lf 1581201) (lf 8560081977201117233194) (lf 1581201) (lf 1581201)) (lf 130306155323589) (lf 1103514964915290292) (lf 12482723868))) (node (node (node (lf 2483134469) (lf 116561118822484) (lf 2483134469) (lf 2483134469)) (node (lf 130303739125925) (lf 1153052362329145452) (lf 130303739125925) (lf 130303739125925)) (lf 1777877) (lf 3522845)) (node (node (lf 42333143965709) (lf 78074452492296) (lf 42333143965709) (lf 42333143965709)) (lf 134152566751380) (lf 1597603) (lf 3457393)) (node (node (lf 10134659219) (lf 107761669537806) (lf 10134659219) (lf 10134659219)) (lf 13893181639) (lf 139104127590605) (lf 112163273834572)) (node (node (lf 95119098552453) (lf 127555160834096) (lf 95119098552453) (lf 95119098552453)) (lf 100948774286038799349235726) (lf 17114816755) (lf 139648580960286))) (node (node (node (lf 1006706695) (lf 1144027567935701070) (lf 1006706695) (lf 1006706695)) (lf 16040468647) (lf 2056403) (lf 3162411)) (node (node (lf 1171471) (lf 134149546344456) (lf 1171471) (lf 1171471)) (lf 138001260109995) (lf 16443547845) (lf 3359103)) (node (node (lf 10671546515) (lf 114359142055956) (lf 10671546515) (lf 10671546515)) (lf 119310502109321) (lf 1144045712696983758) (lf 12886081552)) (node (node (lf 15503515783) (lf 1153051258790969392) (lf 15503515783) (lf 15503515783)) (lf 5436448841) (lf 141304224719085) (lf 139649520484396))) (node (node (node (lf 9740205138888510980100) (lf 950357388916310052) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 1071961176731369614) (lf 16980353237) (lf 3195205)) (node (node (lf 1187857) (lf 96766418878476) (lf 1187857) (lf 1187857)) (lf 12819325087) (lf 9076870068535266164902) (lf 1597608)) (node (node (lf 10478164980977407000588) (lf 7674728330355460833316) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 8634004080183119200394) (lf 16846332147) (lf 918833289694380048)) (node (node (lf 1044931881915941000) (lf 127556503011396) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 1728707) (lf 141304358887615) (lf 13825998926)))) (node (node (node (node (lf 1204363) (lf 112162266251292) (lf 1204363) (lf 1204363)) (node (lf 24741897609229) (lf 8707800059272789360708) (lf 24741897609229) (lf 24741897609229)) (lf 2023641) (lf 3227913)) (node (node (lf 10403029131) (lf 140751649931332) (lf 10403029131) (lf 10403029131)) (lf 133603213598867) (lf 1990885) (lf 3424599)) (node (node (lf 97316510998665) (lf 1153049057351761932) (lf 97316510998665) (lf 97316510998665)) (lf 125908377215173) (lf 16040943787) (lf 107214867333178)) (node (node (lf 352291) (lf 107763548586026) (lf 352291) (lf 352291)) (lf 130306960629957) (lf 17114783975) (lf 16912449564))) (node (node (node (lf 4630814725) (lf 113262584037454) (lf 4630814725) (lf 4630814725)) (lf 130304007577741) (lf 1007709) (lf 3473695)) (node (node (lf 112709673787531) (lf 7231862342004387381256) (lf 112709673787531) (lf 112709673787531)) (lf 417831) (lf 7047258149) (lf 3408249)) (node (node (lf 12013723795) (lf 130851414065166) (lf 12013723795) (lf 12013723795)) (lf 8486430125394151096454) (lf 1135037413930598604) (lf 918844288233209928)) (node (node (lf 99517413499013) (lf 17181311024) (lf 99517413499013) (lf 99517413499013)) (lf 1071971074416656582) (lf 16846250171) (lf 13423149128))) (node (node (node (lf 10134560903) (lf 950350789967396872) (lf 10134560903) (lf 10134560903)) (lf 12819194023) (lf 2056347) (lf 3309867)) (node (node (lf 9731956875) (lf 7674485122781442850828) (lf 9731956875) (lf 9731956875)) (lf 1126004372998013082) (lf 1892455) (lf 3473791)) (node (node (lf 3959660571) (lf 91270471270436) (lf 3959660571) (lf 3959660571)) (lf 8560262142083443769540) (lf 7449944145) (lf 116557896908816)) (node (node (lf 128104447402149) (lf 107764085456946) (lf 128104447402149) (lf 128104447402149)) (lf 14027448525) (lf 1153060609606975724) (lf 13691682892))) (node (node (node (lf 92918464454791) (lf 14161330214) (lf 92918464454791) (lf 92918464454791)) (lf 3288702993) (lf 778271) (lf 3342661)) (node (node (lf 26939175854089) (lf 97865930522636) (lf 26939175854089) (lf 26939175854089)) (lf 1144019871287689374) (lf 128108474212521) (lf 1573027)) (node (node (lf 10551960982613777399830) (lf 8707655927592038826022) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 59928551661581) (lf 9224480056519836713138) (lf 9371783738148436525072)) (node (node (lf 10994736873683535806474) (lf 127557308317776) (lf 10994736873683535806474) (lf 10994736873683535806474)) (lf 51132995510293) (lf 1153061709118554302) (lf 113263120072776)))) (node (node (node (node (lf 1597587) (lf 1135019264605519900) (lf 1597587) (lf 1597587)) (node (lf 59926672416805) (lf 9003056057440805912656) (lf 59926672416805) (lf 59926672416805)) (lf 1728663) (lf 3293455)) (node (node (lf 11476787339) (lf 140753327775852) (lf 11476787339) (lf 11476787339)) (lf 8929061900174174208146) (lf 1990887) (lf 3318163)) (node (node (lf 114910844559501) (lf 1153012773601722382) (lf 114910844559501) (lf 114910844559501)) (lf 125907840311429) (lf 1941613) (lf 918828892922937388)) (node (node (lf 1400995) (lf 130853293113386) (lf 1400995) (lf 1400995)) (lf 8707854109071898132676) (lf 2056315) (lf 12080889886))) (node (node (node (lf 13221568645) (lf 1144019870951653434) (lf 13221568645) (lf 13221568645)) (lf 1062946280693907596) (lf 614427) (lf 3195173)) (node (node (lf 112711552868493) (lf 1153018270757289992) (lf 112711552868493) (lf 112711552868493)) (lf 34638576115755) (lf 6778560549) (lf 3187075)) (node (node (lf 117110136283283) (lf 1153055654555844622) (lf 117110136283283) (lf 117110136283283)) (lf 57729259970569) (lf 9298226494919463764140) (lf 1135023667417153620)) (node (node (lf 8412526040113757855906) (lf 9002947953457562779696) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1071970524325265550) (lf 1711436586065756268) (lf 12081004588))) (node (node (node (lf 11208351879) (lf 14161117196) (lf 11208351879) (lf 11208351879)) (lf 16040583339) (lf 6241820701) (lf 3211569)) (node (node (lf 10671497359) (lf 7231790286609372577804) (lf 10671497359) (lf 10671497359)) (lf 4228341791) (lf 16040927463) (lf 774708755769425936)) (node (node (lf 12550660251) (lf 104464611000356) (lf 12550660251) (lf 12550660251)) (lf 8560262142083443769480) (lf 7315726385) (lf 837748699420655632)) (node (node (lf 97318121808009) (lf 107764890763326) (lf 97318121808009) (lf 97318121808009)) (lf 14027448465) (lf 1153060609204256988) (lf 17047126142))) (node (node (node (lf 110512261111941) (lf 1098994319367241776) (lf 110512261111941) (lf 110512261111941)) (lf 11879686289) (lf 1777873) (lf 3457357)) (node (node (lf 44531361882121) (lf 107761535320076) (lf 44531361882121) (lf 44531361882121)) (lf 140750441922736) (lf 1049465172316979368) (lf 13826023502)) (node (node (lf 10671579279) (lf 114360350015526) (lf 10671579279) (lf 10671579279)) (lf 100344827939109294114947084) (lf 134706483601589) (lf 7600959357463881646096)) (node (node (lf 11611234443) (lf 17181573200) (lf 11611234443) (lf 11611234443)) (lf 102762974726248130400632852) (lf 141304359002305) (lf 139651667968076))))))
set_option maxRecDepth 524288 in
private def p21820 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x6aa0d2c1930349110e35084428c5b1a8431640058d66001230bc6b30c2d124636084908c0f1b04303466f8d8219ba31fc6c10c7d19fe358867e8c431ac431044118d76104234bc6bb0d71182636386088cfb1b1c33e465b8d8e196a33bc6d10d2d199e36886668cd319a433b461f8d3e187a30cc69f0c31188e35486228c3b1afc30e44918d461242221c69d08851a5e34c84428c131a6c22144118d2e1042002c60900092c862d2815916412d4e0a6817788ee05da5a8c017053d100e218846d0805179e23a85e6952f00d454b4ac7832e2b1a3c0c4d10f011a9615286a495130a9454441c583360712190c30306410c9e18183268aef0fc42bb41bf833606fa0e0c19b038106f60cd81bc83a306740e8440b87da102a202c3ed080910261f6840886df0c1c1b7432386060c8a192c30306490cde1828336841b067c106429f83420a7a150c1a105410a760d0829c8533068414c429b83420a6a579c59515e52b2e0cf8aca94fb067c53e4a4d886629325a7c00901d92d360ba843f075d2d2e1b383a49693173c1d14b47893e13ea572c46515c92d160aa8afa96871b2c340c6a10d012d0634986ca95ab2b5433e4ad18b662b4259fc367167b11a41eb839e8d6f1adc2ce4afd83362bf259dc5ab0b5212c259cc3d9073d19ae22584570bb918be335862e966f055451c46638d66198a57fc5a515fd2cd605e8020966703ac52943fd87d60ff2598c50b161d0d1619683449637118c58d4b2f83360ab21a1c30b06852cb6023814496570ab459582ae8c1f001434f860e947311dc1728a389657011c0e046938d421a4a342c6d10d092ca626f854e964f00e4061440387da100a082c0af078e0412323c3ed0c8d1abe35886ae952b0fb4237858515292c9623885da96471694590c2e3148b11d45224b1f828204fc0104b1d88de177258dc0af02d12c661b38458962f18b435086ca948b29140bb4b078bfe2c1a58ac44908960b521ffc3eb0af60ffa0b5c13b02d52c4e2a38b0e96231b3c35a46958da21a542084b0f8b2a165c2584b0d88822b62585c43309091b5e36b86898d621a22584c54d149d2c1e2d385f4960b161423785d895f711dc1728afa95ff11d457f4b0389ca13f2580c5a90bb12bfe17085e495fb131c0df4afb8b422bec51c4ac187da2b0231dc66b0c7528c62908a3095f70b4c56c4af988d62bde2d685d895eb16c42d784b095e70fc42d7857695e316cc17985fa880f0fb4236840695df0fb420344038626100a576c3d906ce0e82575c4c10a712ba61f6840295cf142c5664ae582ae05aa571c151011b0ccc213408b8116001c0464ae188d6176256fc4c109f92b762a3854909612b6e2d185c095a71b2c350862d02d51a3e569868e8d9f1b443674ad988ea0b942f24ad7865e0d7a362c6c70d892b56363867895a71b1c3694ad185e217d231cc6a10c71189e3638626835300dc0d4464788da0c4c20244ed80de191c35f861280cb06742768064959f02640614acd898214ea565c511013208c410640cd81461162064c0c900120332540c1a115012b26267858a958f14245614ac580ba109a535c415082e29aa540c133054e2a02561c09303ed2b062338406957f138c1ac4abd86020ddc1884abb88b228dc1c580ca9573193c31e46758d3e19d255bc6a70c792ad624b84a50a752ace0658ab1871a0e7422c4aaf86620d7a556c04102852aae199802095530c041fc830e946b068451a4aa78862109a552c4c109f5019603281d09547142c29c4aa182c605840104a9f85ce0b4254ec0f304f12a6e0b082d48c0f181c0024a99899a14e2194c30307360ca254bc301097a0fe41884a958862101a549c397071211622efc4530749175e2eb84490bbd2a460308426951f0c0c19446a583361a92353c6bf0c8d070e0cd804b09a6070a325c4df09f5182e305864a8c23124430886a6951b14dc545c50d0a1e1162544c19b0ae213440e2800b0539199632486518d821942306c60d0cc92a1e181804b09a60c92542c3030096134c193464f8d7e193a541c5110a750ea602681d087470ea422383a28ce31acc3384a818ae20a7a53fc19b0096134c0e046418d66190253ec51b014a0832352c4d10ae20a7c00581c48a83182c35284908a7b14f424a854094f7065c02981c88c631b443184a7989be13e253bc4c509f129d626585d490a7104431a86bb0d2d1e062b8877f854a163a3bec77f07a60f3c3be477f8f021df41e2877e8f030f441e688528efb1e041e4877c94e7014426d81c894e307b40f384c709f129be052845894db15c4261858894d7120423f85f308a60eda281c4f30f49140628184930a0129a61f6842f084d299e1eb83670771299604c82290185298e28a854e94c316dc2da84b086c3290c0c3815d00410d6e1b0841506b5145628a851308b1297e363868e8d23057405346298d221aec3144a5d86ca0dea52dc32f06ce0f541dc4a598b5a295e0fe82d694ab0f6c529c32f0779294619783db0771293e2d985f6949b0f84525c469090929262d685dc948f098416b4a458bca0b4e31c86a10db10b46169845705a1290e0a7815b030d290626184f8947f14a429784b0947b14ac29884b09477155c2a98a00947305340bb4a37812e026c22c4a3582660a7245bc193035122a645b802f005222a245bc8e3004a22da519c0410189) (q (ReplayFast.packedGroup 6 0x2cc056877290372f7c27d475f8ebe02c440d4c5192c6240410e89ac989f083c15f88fd0436085c4f28c3b12bd313611189589897010c0de4b31960e105c2ff85a70bee2f2c2ed8a431661312658385ff0b4e17dc1688b15033e145c2ea8bca988f2c1c20e84170b4e17fc064847118822f2a622c18f0e9530ee28584cd02e207122eac4170b4e11bc52185d494eb28dc5b74a4388de160453a8ae88bab175400d8c3a8bab11bc2d38b0f0b02290c2ea4c4383be06f261dc41702e2007458780151875310651b8c270185290e20b8a4315d2132c00ec01d003e2c3a61fc4cd037d10e6020814882e300340078b0e82cf059c21c8170987b13842cc4c3b8286008418184049873011461bc095018930ce04c80c48e4b03244854635808e102a21dc047009610120fac64f03e910460d0819f05a21c921d7c6370d1218d423b80d1065a104421d83ae972318cc057846317211a061b2854506fe1a042f14c31885e119c6188571146a30ca61ac4c90b15290e5748a4315dd30ce2c584cf080930c65778ae90266290e02481428bcf112422582d686c30b942f38b3682a3290c0a8818706c2115419a83b882a3108c0a883b9185f0db40104c2d877a0eec2118455030d191e2188646985710c41af4c29893a13e2613c041008a1012612c4c103d5308e0e5826898432c3c2fc4c1f81ae036c0104c1d80fa01dc0104b5380862d4a60dc5f516272c4c2fb40dd866a03741dc4c1980160a7260bc261030d1916322830c982b07f411f4c1388e214d42ed4c1180720312607c1fd05a130362d682d49817114c2fb4c0988d62f2a603c2d102c20a725e5cb070b4e16542ec8bcb0bb530162ba829c829f05440a74c0387ce0204219835e97ff14845ff4c01815e118c0b64bff8b46170a5fec36f08b12fee17685f88887110c3654bf98b6217ea5f9cbf317f62fe44c64bfb842208744754bf9842e23ba5f9c95b17e625625fbc211043e26725fac21913612fce10988e097e304bc0a94bef808e2fb626881c497d701245474be989c613842134be389a2163a5efc4c317c52f660cb821103512d4e266823903890ff618583fc96470b9c52b491983fa08ea3e4c2870485081610284b08cbf194432f47c782ae11940b6414b97be0d5a0a3c14b0016051a3e2c57b0b811af634a87ca8d5f1afc36286328d37002404246958f861e2c0c686950f3a1a6c3e78155029a180c59187c105ce2efc3d8469b831a1a543ce818f08561efc2d381550e92180c23585d90bb615e42c1851f0d361f141e984f30b3a1ad435e86310d5e2d4c2b282dd0a8617da34dca4d17b214ea34ac18d031e1e740aa87490f9a2bec3e786010f8e29343e283d308ee05341f5842b0af613cc2ce86b50c621a1434a81750d360cac0678a670f911f1e3a487cd0a7a24643e34be78086030a5f2c07b00412f8e26085d69533144454c4be1824e0e825efc03f151d2f76183845897b70b9c17f45e785a6179a5ecc50b05da17da5ebc24f05fd2f56212818697a7010c0e24bd180f601fc0104bcf89ea13dc2584bcd8396079a5e5c4c90b1d2f2628584b0978f16cc16a4bc58a2e12c25e1c20905ad2f060688174977f0a0417f4bbd8ce20c325ddc4e5000e0742322c6690c892ee6265832482ef05540bb4b21866e109a36cc14d16411a0634086d8976f0fec52f86b697372e6c0ba4bb5866a03a45334b4f800e2d3a082c1050aaa0dfa5d9c09501852ec62d985fa975f10841af4bad89c629025d5c32f076d2ea620385790b3910f621e837e974f0d9433b4ba588aa0e925d1c32709960e925d0c18701c7038c07380208d370cb434d4b9f8d2e16725aac69716a92e762698a8e94db0aac53682b29737103c1d74b9985be05645a94b978a8a0ecc1d8840f087e05d25cac50b0a752e4e02c81e89723189c0b44b8f88420efa5c6c4530bb92e2e0228324875b0eb436b85e2971302540634b8788a60e9a5c2c03f01092e0e33f862a970311040b44b7f80aa02125bec5a116e91a6e068869a92330324290891896f716cc2fa4919815e2462046c05d01192de659d845896ef0e540634b758a8a178a5b9c39f008a0c9a5b8c4630c4e19f40b4843f06f52dbe02080c296db0eb45b5c43d0bc52c3610382d6947318c43678b0d14711a7e217869e96d30b3c22c4b6782be061a5b2c03b01092d8e00b814296c300e41d04b5f898629045aec49f0b112b662a683ba82f70b940bd8ad896b700440424b5986d60e825abc03f06452d562bd8b4d89e6167231cc4c90a7105ee36c863902f52d26201831316912b0e36785e2829f053c0104abd8b4217922c9c367076d16362c984970b191b4625b88b68d8f102c54382b28d83131419246bf88ca2b6a35dc09901951ae602584d303891ace2d385f28d632ba4577814106491aa602483248d4700ec01f84048d43016c213469f88ce121234ec379075a1a1433d469b88e62d321d4c19d075106a625f81a88d330654561429189722af20bcc47702f106660cc8290839306540e441f7832e07da0f9c19703e507e60cb81f883eb065c0fa41fb832e07ea186c30106190c3e180830e86230c0418841a78326069a1d7c473075d0fee1f583fa8bcb11d42f2417d88ee05f20bac47702e905ee23b817a8bc711d42f145e988ea17a21d9c47307650eb623983ac876311cc1d841ab8326) (ReplayFast.packedGroup 6 0x6b45c9cb930109334e1748b7a99a30bb417f4beb89962faa06cc32f01b1333e0ec8059010d2fe647d8bf90a6d33362d98a6f05ad332e13e82fe8d8f2bbc21886c6999306d41594cc788660f6c56b4cc58906278221ec5c3086f10dc21e4be588660f6c197835706be00fc5f24cc3936e120c4d6483b941a120c4fc4839907615ec41c4cc1860a0fbc2134cbf816a02ec0104949954a130463b470f892a127427f470d935626d41fc894880eb0d7c1ac84c5151d01ce386870f00410006039800100e932f615982ab0ae20a821d6c5a50a8a0eb265dcb4107f50ff622d83fc997313cc3db476d8ebe1db25ffc46117fd05ee0a6817a993f144464f41cf833a073a63ac12518e92c1e1098b0698a7130c3254bf584222fd2621c46918a52fc602b8bf08e27026438941a9807a310a0c9c19303510a4601882908b8f10bc2e34bef85522fba65bc5ad16092bce14a8af2985f0ef41dd8335185d2a9e1f68aa68d3b0d9434e4c97992e0aca65ac15f0b5a11c422c4cb385da0072391c7210e46149439e4cb18942126427d47218a42148c3904681878a1a0259ec303060e2cf2657c42f08ce2ba2656c307060a0f7c07083b899570c0c183846907ca0e7a654c303060a128424c843307ce0d5c1ac808109f5287650d89b90aaa2872653c1df0381329627986fa96272c4c4cc42c985921162651c5ad0bb532860f08c84993f08ac29d4c9d835a0a1c0f7436d8e5e0c2c39840d981b20db41dc45f391f614dc28685f28b8f119c202451389be144c25845bf8b7e10dc2e34c9b85ae0a8264cc2b30992325e15585710b1132561738aca86530114265832899270e3c543477785be1dda648c2a305a9323e12284ee8a3b14742584a73832a29ca646cab70355322e02c8082991304640614c87801a032a5e5c043179531e663c81aa990b131c641c04303812ae655c81a49903131c0f18c7f807a0702636c1dd18d931f612382d898f701bc63cc6190c8531de24e853a98eb07941454c7386a6021a0e7c4a1039e0082638c4e503a131be02c805504d9319627284fa907f319441f882898db139402c81d098d7141c0fb46618cc219040d24c698b9e1622633cab718b5319617282e11041318e0288c4c907f0b7c41f4c61812607da62fc50903ed317607780c498b7014c6264c5580a607220fac1f50c79313626e81c8989314b42584c47812a03b261bc05309b607225bcc05501d9197e32f8278834b00bc0d24401855a1004155465f8cbe07da598c6690c352c1e04881f693ab15c414e495d8072041c61b48fb8a1614da41ac47116f1206e1a884c5007e0c9a38fc131013a008238ec8ef12b6088c4d847198a221334117853a8e2708b402180ca8ddf13cc384401d8bfe311c235801c8dbf0a84158401d8bfe1b7c41a801d094e126429d8b310ddd00762d385ff0dbe20d41838b07083a116424c801d0bee14d43898719059a2772389c5350bfe1b7c41a800f09321c4c5df81c08e2714d42ff86df106a003c00d87130186046c17f47138dbe20d43898bf305021bba389c6df106a2c1c2d385ff003e16543898c5505391c4e00e85ff13b91c1e2378471151d1b7e0c78b070b2e17fc36f881b033e06840cd801d0e0e313c4ae871313a91c6e19c84f88e27067c0d082d10e360b7c0c687128dbf068400e8c490e0e1b7c4ec4707833e066c0068019050e313236fc19f0336003400c81a1003a17fc38e80c712ba1b7c38f8707015e23ea38ec19f0336068400e85ff189e25742798a4d0e39313e0068019018531260cf819b001a00640d0801d1892083c061895c9893067c0cd800d0032312413a87b1189b08f411d8535018931260d0801d0f6209f44d24c09936e25b410e890a97bf002c0624a439336259410889ae93272594481821d135d20d641a85ff0b4e313c2ff85a7160e105c5218c0892bb25744c9821711ed2f5e5ef896c9627258c10b890093130acc09982a0906b2c1c2ff85a716251c5e38b883511d6086447048358436313238bc90512ce085c4ce4715843627e200ec01d0bfe169c2fb85d584960bfa00ec28d05a22c1c2ff85a70bee312428588350baa007438b8715189e2c3a41ac5ff177d17562ff85a70bee17544c48b07057a316c38c8bd71069316e624801d051a160c26682ac98b3002400b814498af001c009814498ab2c1435e4c4f8b062b82624c5ff188f169c61dc46b0bb520d661d89728bab0aec2ea48138036003c0654719833e145c38c820c8edb1db440980af10692f2e26681c091bf00cc01b802f11bd262658385950b2e17fc2d3846b0bb62cc45e58989057627aa61dc2bf12f52f2e0ce81d1002a28f2598c28705fd1c6600d8b0e8bab17fc4f54411857e268a0b8c9e3057e266a00ec46b0bfe169c2fb8bcb0bb6142c00e819f160e17fc2ea401d960e17fc2d385f70bb6142c5e585d5031e2c1c2ff85a70bee176c28584171796290c0b8801d0032066c38c8535018a09f411d401d851a2c1c20e84170bfe169c2fb820f189211ac5e585db1486142c61d8171003a2cc42088285041e2fcc0c48a3702ca2aca208cb070bfe169c2fb8411041e11ac1468c49188e313c4d18b318bfe169c2fb85db0a16067c106801b166110461468c4908d61042629c3d709092f7e485821713451c9e2798a06882310443938b308ee713440df475f8ebe))) (q (ReplayFast.packedGroup 6 0x27aa31bc27b047505d631d86db0c6e1a24068854502e918d6025863490f7053c213487590f60adc43a4daf821209ba605c4710a6a328a5a1cb430b852da61668b688bf3302c2fc4a5d88c602bc52e4dad88de11624eac2d105ae05844ea4b9b9736189269ec1d704d92b166d4845508960f8c3238ac502620ec405b8d3d163d36ae21083589b53115422583e3062a02f41d04da7872230e26b3c4c71acd310625a8c408d33057c2d982f305ad000e26e85090005122e353864f14f6122c34c48a9805622a26d2ca7d0a2203341064da38b0a11bc301869f195e175c2ec84cb071e16ac29d4da183de07b40d981cb1619367e04b80c4875f06840cf82da82fb053416f842d01a205641d7817c957b124c55e4bf799da18e25fac7570af61dc25a0cb41147627dc2a889f8968327ec501855d141125664ac8bf717ea26324acc95b12ce08544ac43ff8af61afc5a083fe96fb002c1504afd9422166c5034a1783c22bf24b8c2e9003925be50b8971097225ba50bc4bf0976285a1d9c54507662df26cec2e7177d35b62328d6c9b37364416c4a5982be29626ccc5790c4129661778a589b2f0f5c6b84d95941a25b410c89a297ab2f542fd4d93817203040104d9185ce0832675cceb08162bbc1cd8431171514761f783f1089a113c28e4c618a0e31826c7c373067a0c32632c20f0a7501962638c6480c701940e88063084d319e63381aa9b1b08bc64040339b1a00cc01b894c9b1b250401a89609b17024c56380d50c3e195a001c1c9000607da616c2f50a9a03ac6164d8987ce2c2a5cdc6850c6205545cd4d8791a20cfc4fa4d8586620d7260bc01b001e031a51ac2a7146928be2ac855f145d2dee179815f16f6293c2128c169aff12d419f800114432cc418649d387e60fb40a449c19392166c4e946d78dae27242ab89c08daf156c2ac8a2087671b5c1d94d4d809e0094078806e99df12d45398af1861a19bc324471d963e2b02345c71d0d15291e0af85b3148e2bc25b5cc9103d1250e28c820c91c718943618ae50d7e04ec6aa48df8a22143416b408980b2075404448db91be250c46d803511c5250e016803112851c765b5871d043a24125b5c223043e23ba345c9671afe1c72310c5a708d617f42ec43c799de1ffa1d8c131028505d65b583b0820b0d941e380d108c602bc0aa81750d1618cc31b867d0c420412620c33f06190ff621483fc975310b45d44b5587da31021e5c42916a90ebe1e583ae971f35341d045f9971e17e2345c0d10d160ec26c1c54d17612c860a98b2097630bc45d84d8189a216426bfc22111c10c6e5f6831b038924962d085c291af235c07e89249afb0fcc1f8829c9af7131c0eb8b0294b7081c05343d594b609541ea4d7989ce166206cc3dd01b135de1b580a697bb0fbc5ee4d759416268410a89b49ae703841ec8d7186ce0eea339c5350bb9188e31186729adf0fcc1f882a09adb148c2e14d6b863a10125cbc0d1172d336e17e81ee81cb039466d4d698842019a1eac36707aa2eaa5cdc36501a22e6a6b3cbe909f515962788564961b2a8458680209acb28dc0654d6395de102c2188a869ac3132c5474d5f892e0a7a6aec029097606aa6adc0470291356651f85dc923309fc48c416b82d62bba6abc585158135562bc8ac09aa706840cf82d0963b161458e46c788de1b1a06ec0dd1541354626584c915d1353e02081448d171a2c31d81749a9b132c29c4d4b835a07f411e4abd893a14e2347cabd0d1e0ffa6a4c4a90a712b161f18313074101860308ac49a8f01540104d458af62eda5d1cba30741350e1788d3686370c6c2054d41815a05b2693cc27018916f61bc8d270b7934fe2908465015e0f440b6843d8c5618bc33f86cd08792e0e5c1837a87ff11741ff4d3d862610c4555807906b134ee18d8cae8eab1d543fbc3cd07a61fda3aac75107921d52564c40515922bba69ccb1702d934de0fe85e69a6b0c2c4944bb788b60c2c2798bb6925310ac22d83fa917f23d445f80f112512ede2168bb69a67160c2be84b09a630cbc1ed843302960d5c2678d290bb934be2158bb686870f3c1a14d2d88660f6c2424cbb8a360dba52ec3c714b916fe65d85be958310bc5604d2b88660cbc1ed835895570c145554cc78b5a0b5c52c82090a75052e1ed832f0866052c6634d29899613041ab440d881a1822693c3090af232ba692c21112d9348e26084f889db29cc02884ec9a43160c2be8adc9a3f183c32645818b0214c42ee4d1d81020d7a68dc4990956162a68cc499094213e268bcbe909f1345612b81e8973b012c5ce4d138992327a688c3530a01343e0238ce49a1b06b4159498993120ab2685c495092e16e2684c133053d341e24d84a90a7534165c9807b03dd1a8e1a586a3064910d6288820c8703066c0cf823a86fb0df421a83809a07036c0e5826c9a0306b411d46c78b0a1b1a67fc1ef03ce139452047c9835a1f22360c3490d8133f609982d487ff10ac1ff4cf9898233e45524cfb8a2214da67cc49d0a6d33de2b785b899eb0ccc03d835c99e7072c0f5477785ca1dda678c055010533be402830b0ff133b624a84a50b1133ae26484cb081533a624b84a50a6d339e199835e99cb13340e24ce38132031a670c4c90b11337e2d385da99bb07f41354cdb81d2008266cc2e9149d335e11e80c697272e4c0f74cd5993a) (q (ReplayFast.packedGroup 6 0x2cc3ab8be10ff50ea626381c1008e219a148c1f705221ec411a887c85230a4443380a9088a0c2422683a707da331444742918546223c25e803110f202441bb8507110215ac148865318d50a4618084c710f2065c27e41f7852207dc0548879042609d411f87b083ef21e40fb81ad04260fb426b8879098e216c25e830103360fc41f783a909be12c428280fd0426024432f429190f2084c0fb84bd0602066c1f68bc7052206b41d484d787f21f2a1d4c1d710f2084c04888910a12317c32c83a910aa215c15186110ad621621d4c21301220b2c43b429183ee066c5e388790426216c07e80310122224462f82cb0ca621dc30b84e507522b7c19c806e83ef21e40cd8c8103c6083c1488bc703ee135c1ba8d111115135e0488a970cda193c62f889083ef0a4425e830103ee0dd4640820f03c621e404881970ce2142462f865310ce222c151835311022b7c2b584d70a81329613180a68ce3066c5e3889083ef0a4464081e3006221e4048819b178e083c25e8301098e065c43388910546142444081f70ad6194c27ec6710a820c3426b833909f90a46640820f10f20a4443382a3110231b4650c2b710ed0a4644783f901220a44644c66d0c9e31aa630c2650a3930ae1f683f31ab52f7619c8a84979700fc6b04bc789be2f1a49fc33f127d2f262dd87be978f0fc41f784c117912f0602780f700dd2e7e22683ed088a2e8c1914b9b80720fbc1f980951a8d2e5e1f683f302892d1e1f683f31a9d2cf620984589553023c54cc053075629b662d864d0c3e03524c6c9b111de086c4c6466583720902165c50918c619940fb42c985960b22518c133028925560af8bc6861f0cfc187493f805633ba49ec02b1afd1b7601b86dc925712e46c74311897e0c4247dc21518c122a61178a98904f142c575482580d222a23a0c10b1b4d1cee25e8aa8811300f40444705995a0342381c23319411c0611c8bca8dff029465d46fd967a034237dc28719a91be62358d308deb0f345cb46ed800e341218dc46d06351bae0b18ccc862300dc18846af8d5e2e62374c03917651b8e01c809919111b7625f864503251a1e0228329073630ac5dc45d588da35aa2c5c1bf037a1254004820c881f22dc2438c5487ef209c2bd88248767125c5a342a784f6352a068c0d10df105d60d68a6c81a3063c25586f509321bec2c583030b12171c153813b07ee119c21785790dda1bac0b986ff0036005407685d502ea121417d83b301a20f3449e82b512550ece0aa86e715f61ba20bac6eb0dda055437a86ff07821b741f081750dc61ba421684f3173e1a1a0bac7050e0603441d98175081e2f0236ec3c10dd61bb437f81550dba2e6c37e46fb8dea1c0c37f86ed07ee1bd437586fb0e0200540b9801b195203b424c857b0e7618044aa8a4d11f624fc51886e48e771bb437d8173086612ac250859919811c061818caf0e7e32a43ab8155029a2bec08287410e76180452646fb8dea1bfc37d8303195e1c045ee4711894e12643884a1f89e6287a5eecd1909e62f72380c7010af61c0a5eec3c9143d25c62a283608deb1be430184a709420fdc4b8854f0e0a1bfc2a28a0e87ef0fdc37a46ed8dda2b6e0c686f88d0f1a1c36a8b6c880b2ba4154840495a70a8c152840a946b303c69b8a35080928b6181800f003e050c68d84088bab0ba430089550baa0b424aac60119b11c466558adb0e21244e05889128e230c0c18383e508d20e8222dc3f912a505e6171817887ef0fdc18187010dd6171c6578dcf02ae04ec2bc87030d7e119456943f78df21bfc00784ab003e12641f583f5028a0fdc22d85bb0b4615ec2c486eb02ae1afc20686c30dfa1b3c5ba87050c02293468c8dd088b71bac38181570df20af437f84a70942180c22d854f0e22255452686fc92ab34643828ca514591c4615e845b001e0fd400f814507ee0d941e283ad0e09116e235818d17b90fde181845b08be117438587110c06293468c86ef12aa0fdc50c4adb817e14e21d6c4730b4a0eb2366c46515ca18bc3668ada945b15145154a1f945a120c50f4dd1860632943808a2d12aa0fe450c4dcf8606003c00f85c7195e16140a1440d8b4611cc1b2840c9b9b120c4fb493f81a224fa5eec5a717b9372e4d189b7042a28326e4cc6d04e1371e2bd87308d6f171c5f78cae8b83170436286b699970bb46654dc583a209ca2f4c5a50a8a17a25c8c585195d05de0aa8b9102ed370e26484b097ff11ac2424b7b844e329a583c507160d2cae5978b2a8c23065426e86108f9b2dec34c47bf8f7e05cc3cec79d0f851efe3e687c3031e2ffc3df4dc186be0d6c18a8aaa96db0cb41e4854516d92ffe0c88da30d79291e5238b66875b15141d685e2881b110c5ff43ad875a10343694b9b97362c6a21dc43b17d936f659b8dbd0c6528d62b88a34988300ac6204cc1802a007c0a98cc09b7f0f8c1d24dbd8c4e30025eec01b003e05945ee44ff893e13fa6ddcc3f0ee6175a3cec18d0f3936e61c886c09577011455d4b8b898a2e2a013c02700e136de08f8391019136d615e82a09b670cfc015852519dd2aa601a8aa8827b2a5c01a83f902792c0e0ed8b029b6319a430d8070994f00f46534793807e2ee23a9c753016202cc3a147538ea602b43c94cc586ee0fe43fd46db841e14f2344c4a50a7d188e10780c8827b188c09e463b998a) (ReplayFast.packedGroup 6 0x115416a4805888e114c2ec480388a6115459147e58d7a1f94401815515f620123f2c6010f7336743dc46bd8d7a1f92643c557135d1af665586bd031e1d5c13b89eb05be32b24f5cc87136e0be44f54c8785f6321a58bc4651ada2c5c6a04cab997618041078caa997720140c686d90f55197e0f8865e995b06343d54cab99961af2652c44908a60e82643c2fd1351296e05b836b02c6035c52d4c77877e034259ac0b7166931c62118b6698d70e441214c6983fa1a62561ca0112ca088c48145e9848608ec6a88cfa8b7b15142d084610a420d94561867b0d8616f2171c2e30bd1317e2348b18953f067c0d08a9e984b171c610c3910d3d30164858a0d0436268a5fec96b136a08744844bc99792258a2b6c56d0b3113fe24b84fe97c3105420b84ee97bf04dc0a94bdd867e0092583c9b7160e268a5e4c999042226b25c7c9a31a4a26da1dbc305060e0edc0684a9b85262a6a5b9c09915962d8e4a185da94270c2c5094b5d813208325abc0991b212d4601b8b43897e319a00cc019190d2ce64da890904262682583c213121526364c68b071672084c4824b39933a2c1e110821511d52ae600b800b01952ace1f68dac86fb0f3c185837c953b1a9c6314a158d721ada4eec46f0815269e5e988731abd10ee21d8ae8902f02c440b495582720592441c00b02722aca439c0170016030a437c495092e2d44106486d89a22f4a434c275020603dc46b486589262d72430c65507622ff22a4c5490b2e2ec242cc01717bd215e1688c0505ad21562d6867388e219ca419c6cb0c5a059a3edc2950aed0dfe1e8852106fd1f2e1b38b388d53051c51882ac8c5332bc3548ac087fb18a41fe47b185e6255236fc4b900620c32338c2b9056e269a331c4cd046a329c1c78235150a29fc0f0835e8cb3085c43844fb892631da276c4710749009601284ec8883131c0f084fa887f11c41d0437f887e11045a1837e8c23055c69f45b18b0e2bba1f4c8c311760afc4604317995e34ec18b83e88a7b14f432c87db0af618442d3858d0fa60bb4300818d142a0b7c3cf45af8b5e16c456e8c208cb31f4c3c6853d0c22063447186310cb1197e33382c28cbb055c2328d390d7d10464f5841113b919665cc879e8cab00245b146118b661f42307c4c509862ba2043c00b010d14f62d387dc89d705c44ec43a9899a3092133c1b1047608f429980c4834b2e3c29e404d87ae0d9c5b98b4a805b120c44a4005800a21e4026802d112a0ea40d2826709260fc41f9860f05620a840e684ea8c1f0fc41f68c688c1b0acc2e78c9889d707f43d841a589d6069420d841d09de099e1d4800510f214440cf83ef07e212c42648cc904cd15062dd85310f7d099e002887901520134016827504ce1ec2275c3a9005a001443c84eb03fa01341d488950a82173c6b782b08a83130415984fd87e20fb42c444eb898214445e4853889af0ddc443448d86962d5a016c04d005907de0298d1e809b07dc0d2800510f2114422783ed08361074209848d09ae083c2478a7f10ce223426681f9110e07042778009007a10d442d8d8504ae0cfc16a883307f2013226bc48d000a21e43d8822f09ad123624684d783ee07ca247c221111d12360da83f107da12342c485cf112912360fb8489911a166c44941f783ee0ea60d2888f0523155444841f7912a001443c871906e222a40fc84e51b1a06941f685cf10ee216c4338891112603f40128c6300a21924326866f0c322a5c0fb426787e20fcc0fe86df033e0fc41f782011b86090a131c44d07da11145ce8a8506920e920fcc19f07e20fbc28884cd096107de0378bdd110d0696002887904b6001443c825f10ee0ae4442402d843a21c2002c0a9005a084c0f88275000a0acc11d8871034a18f43278895160e223c0ccc50b0992173c29c4005800a0a940cc81f1112607dc44382910b3622320fbc3ed173a2a141c7834903e7223c2af888c833306644458561111d06664458005034200b45e38563111900160028880805b00144408199005a0a94109809103e20fb443b88911126166c165888d10b607dc40d8886833321c40028199042602441f883f3034a07cc31e419984260244441819910dd07ce3278db503e500b60028881005a01341098091112221c40cccab918bd01361528892805b06740f883f107de0fb42cd802d111a13940eb84c703ee14742588887173a14b453f402d8af20aca002c00503460a34155400590e2001415f802d03323282016cca10122084c62f86570a86001415f81f9037206dc01684e509ad00b60cd809103e2065c0548451089a0fc41f783ed07e612c428e852d1ac2219c4428887005a04b4180860f009a329401041f983f2084c3d841f9835a084c1f686bc833322141328890800b084c04881f1032e02a4228844d07de0fcc13184890c7a069427e802d025a0ea40cc848f091a0adc15a81f90ca600140268877033a13ac13381d1014e099401081b310e513f613182b7056a219413288688913193c0f9426384c622421d4c60d0caa07ca131c2130122317c329864f0cba135c43386630c82084c0488197005a04b40cc82b7056a122424788b7000a013454e83a910c221b4131887289af156444643a98752075c43b43a998e221da148c1f70522078443e429183ee0a4443e820f061202a422683ed088a0ea41fc8795015a)))) (q (q (ReplayFast.packedGroup 6 0x189434686c307f617141bb87c690a70bc458446778b46055c33b40f381e622aa23bc477029a214c5cc481982b220625b0cb8516c1016e02d8a6694d311747104057810a015c02d8a689c570f941d146458c8a06aa1e5c3cb0d9124362d185c091c72bfc3f0482182aa2082357cb990d5e18c42bd88e30fe123e647c82b5121930a624a8c2898ef31dc3f84e298f0e1b643c7491387a214944894e2188c21fea451c0fb0202228a469c0ff11a51f1622e87c4846f0e5411b493d81e224f2700ce011c41032651e80c89c4f04fc54a4089811204a2490c921042e246a70fce1f114d0c3e015830e89d313a41af4e2590e60592711c997128e0fe44d04e2193ee231c19f89ec9c3f22ec10b88b49c3b084c4804d39860a0c1c69c469b80221a6a70dc2c904e13866438887d043a217a5bbc239012a2dda70bcddb10f9237646e88ff07f224226eacdd5117a23bc07f89ac8cb321e432c885e8193313c51f80c89c2b259448182171335179e4af8995042e23f2298c5e70bb114ae298852a9c27002c0a94de78446242a6b0cd611bce22f2708c0070022030a6b4c4251ad1383e49a82151241383604c822d17cd379e6f389ac8e2b266438a89009c17169c6094e0984a22792350c0570d41381e10780c28bbf11242ef4b8788922e1a5d2c44b1749381645d88cb0436229a6fac24b048e33646fa429b93120a6a701c9690432267a700ce0113de0d044624e0186760cf44644df99bf228026ffc8b51196086445d4def9bde27e26fec99512be08644f24dab882e36aa6fdc93511aa088c48d4ded9bda260a6fcc9650432266a6fbc91b043224826fac9430bed37ce4fc8963044624026f8c9610432265a6f7c9990432258a6f6c957043225ca6f5c00f0e0a03126f3c0f9124537566f38dd48c97131c3254de9829e061a6f3c10301fa24026f2c4e7084d35866b088c701f622ba344c68903dd322e01e8c8a9bc70ddc3f64de19a3610546214ddf8086012c1d34a9181da01745484ddd8af61af26edc00510bd37664c3897d07f225126ebcb9d06921a7a6eac8a70202231a02ec05d01d9374e449888707f2219a001c64f0005373610f8a0089b3136426e89809b870ce41924b8b86720cf45c589f09ac3040c07b893099fb067c530894298e724fc4fa4c4d897e00dc028833d15e231320eec04f01f2035202cc05903ba046211bc11f046e032208cc039023231ca678c4cd046a329a5c9ca070aa2283a5adc03919e10a2e107828a9093361c50347dd842e242a3ecc0ad01661e0a3ebc497094a14e22dcc5190b711f5623184651091178e1b285450bc505be2328521015e05ba2f1c4750c121b4c2f147d182362e3a0a1c143076233f2392c36914fa364457d46f580722d6c061468980722e4a342c20f0fad0f6624b868881bb0f641b380dd163105b63ef87d10fa6370c3ee87250c0611ac0aa820f031e29343a587d5015a242c6b086bd08be05b41e9862513fe18c434283d70dea1f626b0c42f1ac11f766e187dd0b4205540c78b170e9536f63fe89048e4b180c107818f0ea61c923fec5230a4a1ff2622c50f1755302e291852510911de605680b30ef12a0e4b48907042e267a3ebc68b17e6354454147d19b9a374c2dd87bf0fa61f5c3ef86d90fa11f5e301815518161f7c3eb8dbd1889363e1f68d8e9ba737343ef8b450fb92ea62798ba8875b118c1e283ac840b298410245bd878a16f26e8c60306ff09f45ed416f87a20dfc0b74dcd8fa6370e0c6879e9b8301141cf4a47883e10745234db98b3626ba5aac0c908da2d525dccbb904852db60048b6c880f101c5434db58af234325e8c45f08c61fea2b4c3c909e615a2458c27f11612db61b58ba28d9f120c1ac46ab979e0f845e88dc08ad315142b486ab0d0a1b3c5b64205840a0b5a617c3b7185d36b60848bb2861f12d418742db8b660b6a368c0290da11b7e1bb86de8fb716d43ed46e9820e1ba227ec4c309f924ae015892a9b5301146dc4da19a0a3682586cd531619369e233842f048608f404c8d269b1f28dc69347ad8db21eb2458cc0f03fa0a4c1fe826e81e703cc4584d8d9b9a281a6c2c3c913ed35fe2c286209adb0bd42d743af829e0eba69dc5871a7535ae30784f88bab05042ea4d61984e3094439814298ef04ec6ab4c1b860a0c1c63b45af8b5e306a6afca3d1639317e5da8aa118bd356e5798d4b95ba2ec26a3c3d706ce31c617780eb18e20ee21d7c15f05de0ebc5d04d4187da35445464d3f80960d6a69cc3b901a134de54585389a63034460f4ba788e62e9a1fec0db183e32fc0db891882cf02bc1fe81669a4b0e1c0644d1f89d2298a576c47115d90136234804c9a370f5c2c94d0184f6340231bc1ad03fa18da68cc0b90182053c5d04833815a20cc6b64d1181d635c252bc15f05de295a682c19d0336079a581c4c1160533be23a8b37029a214a624c533189133562be8af2999b0d8c1d04cc588d20f5c5a546b389960d6a295c6b30a562c3a660c2f504dd0b6e179815f05b532ee1c3839308b12b762a680d115b932b6445888d0aba223a655c3e514952be617885fd149e348457c4c3382fe11623f8c6bd0fe11f960b981908f7336a455047ab8c1a08f23cac1ad0f9210f6619823c82df10f40b746bd8f2a06343d586bd0c061ee23d5c7e50f550eb61b283ac964701045184afb88a6) (q (ReplayFast.packedGroup 6 0x13e41eb86a3060613cc299836d009a00ec30180ad122d14ce2418a188a071c141db8adb1a72098412a8191001e006c026803b0c06030c583448d9b2a0bf44ac447788ee11ba063c46b06e2003c253801b093201340c7853b018e176c651846f12860704140823e84ff09fc01d4477850207020bbc177048111be01d824102ee1a2a11fc98d047e00ea21dc2a1055d10de11886ba880f0e54525424184821c5c01d43af86d22a2c1cf43178a96346a01dc69500750ba661684830bf103ce10383ae8077101c01d87c3031e1d2201dc79d0f1600ec3df8b450f9d00ee01d878b0d1a1f0201dc7c30c020ba46698cd9085e03bc2d98b5508ce12143df85bb0b2a354c2d980ef10a62b7418b858713aa215c1258261007603ca203c6bd0f850a1e13a828705b9101610a899b0b362682201c9330b3624e21ffc46f0b010f1e406880f0ad220421d6c6d713a228ac2b18a2486ff0dfc4dc89c30aa627121bfc37f0aba155c4e5437f937a26ea16eca1d0ab6158451342878ab2158c511427d8246043469c8c1c84cf03f413742058d162b3c4ac4203854a101a0f4ca7f080906de2638a7882fb1ae421d41778496092460d4175941a379c4b641738b9e0ab20a6c2e105be202a082cc59197903f60708d30809b063c0264057889e2fa459d404d80ae180c0c6817501fa01343c387af0f3e1e8457f86d50d2e11ac08287a50a0610b42ce879b0af206b409bcb01131104160ab8a4d1a5a1e9c1d687a8809b015c659827d02ea015c30182ff05ba015c0db860308d605340b9804d1c521b6451c81550cf629142cf8c130bb61f8c28f8136809b180c235814d0fd21e645cc87df0c66297c02687ff02ee041409d88011aae34b435e83c7125236d43de404d8fbe14d452685d70ff216142c1817d009a20020dbc74d0db21d6a0bacdd100ad04de05783d1086d03f6659805681e722fc07980f701fa236202bc18d00ae33243d6878900ae07a40ba81370d3e06dc0a08789050e063434f842f07da06b403a8a4d1a76080c1bf8cae836f119c21781ad050e32f42e385b10016080c360848d193904de0c6805703d205d413385790f1210bc0d68287036e01d469d81370276180410286cd18450dfe0d682870df6345c5f88cfe84cf1e2414381b7035a32bc4c48795093e29dc37d413787da06b41558cbd0c8e04dc68b86fa840b38a43cc41758f120a1c1bf82ff03d2063435e8057199205d409d83ff040905d60d68cbd192e05d400b800b1a2a099a1bfc18d00ae1af4300837f0276100c1ffc3ff1845100e1bf80570276180435e82058f320814347437f80ae07a43c481ad0c0215b424086bd05560acc65e8c991ade15e409b87c9084e02a4195837f0cba308a1bfc3eb0f0e1e3c2158476840b1e1c16f878e83d333240a141b1928225841fc896a835f15744d7414382da1e3203ac467085e06bc0048c8a80af01d43c481ad050e050c0d8842f08ce06dc37d8d6b09c2139402b81e683631e240d6828703623274376868916ca32643e441b1835a05d45af87bb1a9e18da0a1c789035a0a1c2198143036e06bc526840306260bec51a41af88ce369c57985e882871e246ce81ad050e050c64e807f05ce07f46078a310f55050e0ba82e7181e2c8c31b40c19142225c1fc886a80eb1e24143807505ce0dfc40181fd181e050c240847d090635f461880c103d206c40d78205018a08fc5468ce9180d0816542839f04722e8a0f4c6890475030606081b11789030627c849f1afa0a7409b8d1680eb06343c482870fce10cc1738a9f06fe303c0a184831afa01d440380c1036206bc0f482050042073419881371bca33720f4c30506060d5a060c14303fa07a40f7823d047607346088533018101d66078c31028607f427a84f700ea08f411d80c118d60312060c52d01822ea45da86f304092ea6068854f040a072c66e407589ea303c6be814303fa10cc0d781e303ae30f403a8cdd04d20cbc5d44c3d89ee13d46078d7d028607f421981af03c6075c66e826917522ed4695830304092ea62a78a91094a30f2403c07b19cd08160a18a611542008416a829704091b26364813b0d2e2ea23cac789035a0a1c4c4840319d21e523ddc2b302660ab23c4c7bb031a1e243cd8cc9168a1ef23f3c2e90c020bfa3d6c7e70f5a201a664c601199506de0db8009085e119c6644c2398461e82664c5d519150ff607080d107f931ae6748c1884070e3c635414382c6005c101403b8076050a645cd270bd12bce6cf8d40880f0a8c20384088aff15fc5794c23968a1fa260fc2211359021e0098086978b130411e4bc388e235625dcc03d00760aca5c2c2e7050a0abc66482b3052a0a4c0d98b0d183e01dc0e58da104e209a426f8bc4965f0f8c2804ac983422cba21ec43d048526f62a889bc8adb2b242b685990ae60ab2564c49f10ca262242bc4170b2a2b22101c20310ad2dde5438bb8948f0bcc5234b5b9762092c34c467788ca19da392c0971c491a8e00d8dea88530dac392434388520d0a246c6a30919054669c81508d5f08a4357410b82162dda584cdd7150d274e0ea8c8a820f041c5ad486193a62182441c0171105198e3318b9c81c703ac06880e28b6f16dc5e147298506308a230c39915750b6e0d0819f05b61ca2206c46108191abe04c8df48d1b1abc3df45f985ea153407585f886ef) (ReplayFast.packedGroup 6 0x21ca3f3c20f11051f8e686803a8fbf083c6d247dd841e2baa3e7c20f1b591996332803a8333083c0cc41a5841e069221ac20f08691f2660a803a8dc7083c37147c3841e2b323e0c20f104d1efe1078b948f7b083c65347b9841e36da3dbc20f15751ae610786b88f5f083c6d147ad841e285a3d5c20f17ed1ea61078bd28f4f083c6c847a5841e250a18dc20f06351e861078bec8c73083c31c479f923200ea3cecc0f00751e6e6a1803a854f0a9c01d4799841e33923cac20f1a1d1e361078ab48f17083c6834789841e338a29bc53700751e1e10789488ee7083c640476d841e31d23a4c20f19091cfe1078bb28353083c0d4473d841e30fa39cc20f17dd1cde1078a7e8e67083c53e46a5841e1a92398c20f151111be237803a8a5b14b401d4239847200ea11ac2350075071610781c4845b08b401d4233846600ea118c231007508be117803a844f089c01d422b845600ea114c22900750806100803a83ff07fc01d40b9817200ea0d6c1ad007506fe10781be8383083c0e041bd841e06f229fc20f0a7d032e10780ca841b083c1064243848600ea0dcc1b9007508ee11d803a8a73083c29c4289851200ea05ac0b5007502ee05d803a8ce719cc01d45358a6a00ea2f4c6850bd200ea05fc0bf00751cbe15282a30e3d1cae14082848e3b296401d4409809a00ec204871c8187384406184b101320b5a385c87910fa0844438458b822e2c9a29dc46b0bb914c64bd88c313be278c6d989e488b71c34711821508b627c2208c20f1429060e0c18be8858b180c026803b01523024142c04d00760b143b985850f020a142e784110a6214ec11089db05f60ad44f2453b93d60ad44d24531858a01342688c830ee616143c088f7058a0a1402684d119060bec15a88fc88230bf4142c04d058a134463f8c830a761dcc29885850f0229fc02682850b16293417c82d1121610443b6458b8a02281c6c387b68a7714c402682c509a207040048c8318fe1dcc2c2878114fe0914235870b1946144412482e70a762bec2c58371087e0f0439088d11b1a31cc48f893d13151c86455891111d224fc48b470b886a2d8a298cbdb009a0b1426881c10012320c01d8531086a2c1a2c5c501149a2522298cbdb009a0b1426881c10012320c11f894318750b160268a7f0076162c39084cd0e0207045958009008e2774298860305fe1af438f82c5086914c60268721099a14c42c5870b0b520052385c2fd15c114c62d6870b05fa0be4298470b809a1c84266858b16560b341238cc708e20bf457b44058e1635d420287238b362802390c6030bad162e0268dbb187e312c390858b05fa08fa390c04d037a002c00481bf092e125461f866b053a16b40268d9b18191c7e59c870d11ba084c4a383f9132d1c7638286bc8e23293429d470b9b7235d2384c9910b36263a001c6a700050a6609c82cd197a0a62382c70d11ba08844a989f107f2282a37ec9f912c6087c4d646fb98f606aa379cc7900e103ce28b83ee801f003c0794057801e015a072c00f01c91bbe0078d928ddb003c5e146e7801e2e12064c00f01911b960078cfc81bb003c06e46e1801e21ea36bc00f1bd11b560078d6c8d83003c6af46bb801e22c2355c00f0d551a8e0078c5e8d2f003c6244695801e3462295c00f0a551a3e00787b88d1b003c57c4689801e2cd233dc00f174116be00785ae8c67003c56245f9801e36822f5c00f1a65053e007814e8b63003c5864581801e1c722b6c00f1a4115a60078be48a6f003c65f4513801e144a299c00f1069140e007871e8963003c55044af801e2f3a255c00f1675129e0078b1e8943003c587449b801e2bd224cc00f14c111de0078a3e88df003c51e43ef801e12c2010c00f00410f3e463855711910ede24d8d48870325946e689ae86db01345ab41fd83fa00ea183c24104961a2a182c00f084e21ec0c18690860711b461a840a855308cc53f427b8466074c641423d8fba25b20a5c523029505de29285231081052e292882a81a3105c210835d071e0d7a063c27b007501d60cf819b07022fcc01d4073847a256401d401f90aa00ea00dc04d160e00ea00ac98916562df40e0400f801e373c039801501a2129c25084990a6e006c65484f90e561ccc39783cf09e614841ef8a1a8037126403984a70a6e003c181801b085e171c6578a2d14660aa400f817700e901ce007846d002a034418383ef060a10bc68d8a6718861c4430281910bd630ca00ac015009a129c24c853f1026007e00783030d6e11ba00ac04d003d003e00a80d10606129c24c800f0e661cfc026803b00e614fc39e87230e0a1b9c60b80b11226243c1ed830b0e7101ce00a801f894e126429c86fc801f003c6ee8dc7001f01cc2558499002a162400784a70e0a007c39785370dca013401d82770e42305c23b89cc803f1c1400a80d1001e129c00f84af060a126437e8a670a720134071819080e70dc42558499002a16242538537018e01cc02687211415031e24c8015094e14dc0688303001e0c1c00d8ca91a560f6c528814b076e09541308cb1047e078c66b40738e623514395401581a20c0c007801f0036128424c80150a060f5c1ed84f9018e01cc38587090dde0c2c29940c786da034428183d70e0a1b8406386e486db034428183db07ae0db43958737018f180c063436d89321284068850307b6))) (q (ReplayFast.packedGroup 6 0x21f444384d70672219c6e9873b006a19a430d872b023a066c1f9841b08260d641ab87730d8d1cae389804304d60ce43958991112e13343df8863178209b44e9885a8e5717441f6804d035a20ba389c26b0e251c26277851c8d8f01e429b44d78ba2385c6e983ed0826106c363835906ba09ac3fd870909ae120c44f470983c21e1c11a46c78ba21b1c6788e168d8f09ac1f68dd30ff6223c26bc4d710bd17461f883ed17c630ac1f68dd30fe109ae1f0826a8523223c148887c8ab321e4162c85f042621f2135c44d08361114209839f07420d641ab8773047105c64cd8213135d006e02686db003601344ea8a6d05fa1cac5eb401b831e006c40f804d02e2205c3ae4171803601340c7881f015a02cc3b7401b8fb223b44ea8a6d103e0134363826b00360bec2e782d116722444162875f02e2166c4ec4171857e05c44cf85590e110b1602689d514da207c47680750476133427d84ab058a006c2e782fb0d8e0abc2e881b3146604c4133426b93aa29b440f82c5047623b40eb801b05f609aa363c23b009a0a8c36386bd173a1cbc11d48ed93aa29b411d84cd0f7e013240fc04d14da275440f82fb05f22c1a40fc04d0db623b440f82850f7e275453a8a7d050229e253ec9030ab2241a53cc04d13aa29b436d881f050a23b43df8c650336217458385d10b9e2a2c31a879904d609bc0e5817f129129d602688ed0f7e1b6c27d881f08820a140eb8a6d04d5207e53689d5009a207c4ea8a6d047523b62668a6d13aa08ec02684cd14da275440fc2fd11d91f6636d804c8ec31d843ec881e94db14444ea804d0e32319426084c914da14440268c650992130417e8afc94db01345fe859b1325295e52b85630ab227ea52bca571359299e4cc8e1d135918d611d804d0c6a012c023871f0d79298609c8131055d28ce02689d50f1a1e2c27d823b099a0fbc28786db15162acc1f986bd173a2cb438f494989620274281894902c923663cc88d88c8f28cc0d884c90b9e0bf4026870b04760edc36d8883148a191c5308a410c661eaa530c2fd047628cc0d885cf009a1b6c1ca8bc903322962323c2fd009a08ec51981b10b9e1b6c1ca8bc90c7214344418a3503321c2c40187ab0c8e290452cca3d1485295e2ab89b2948b28d4545882b18ca172c55841b19466063c02682fd047628d430186db073632bc3f48d4f036128fe1638ab0947b155c2b189b2946b17441ce86da836308ec675823b009a1af4194870d1c4608440d84a3385fa01ca516c35903ca0d5a513c55d0aae28224f4c33f188200ac6d84911922227a2512c2a31a1103a619a80e90771020e350808294471e9422c498b883e106c1f9898a943b105420c8066943737dc49a4a198c460132490c92111a9285e3118e07073a025c51b8a158b9620aa4eec4cd008e07024eac04d139b063c31147618fb202c43b048058db6143c40284c918c90f661ec8ce091db08f447649cb8db6188c3a98dbc938f220c69149c58a221e9a4e1c3950c4526fe04c887a902b05b440a49bd809a328c406824293772e3c3d48b069373096c03949a78a2231924a1c32b077924462cd89e28e531254488400f833e003a0f4c0db0e5105f60f4817c885310a402645b98aea16e20cec19d128503ce0cf80f28217010c08547af8f5e01323d3c7a7009908ee5f9823a93432b243784995834215c41f745f9953617e2355c4330d551f9e1f987e68d1712ac2ed42438d16090a4c8c87910fa0854447498f847e1ffc039405b86ce11a402d498d840e00824c5c0670041235e151879491a728dc3ff4717874a1ccc38b45b9859e16e2456c871111e087c43e48a594a6021c617486991a6231c45288691159234e46b88d292b3232c45e821f1169252609c82ae845f10d411749478a12024c0fd4943812a017c01048a389620b62434c869114503ce26f80f291e3014c536405b80b62d84042405b80aa016a452c0fb01ea229246bc0f911e1234e46b810311a525062508bb08a7f2a2c265853e91e321a446b80f111e124f626685388daf08340af86d692732794494c2b91305247e4e689bf0aba271a48cc3e508d20b7248bc4cd07fd244e14181c08f972bb438087ca86ff057c1778c0c85bb0e8c1d084cd06d214e2143c37f050e157c16e4911893a0da4299490f84be1b5a474c043007a04a246ec4ef07dd236635c839e917f26a447e8213132922c60cd80210d12012c1d0422b9aa214fa107c27104e61f7c11540c3841e030a2c5c20f0b151c4610787109157083c5ae4015841e00521ffc20f15450f6610783d8876f083c1db403b87fe00ea0f4c20f03d105f6107817c840b083c10246ef8dde00ea21ec43d00750136026803a91432ddc01d4461841e118244bc20f17111bd610786f49107083c55e487b841e2c9a439c20f189d21be1078e1090db083c63f486b841e320a392c20f0e49215e705803a8853083c2144855841e3492429c20f15cd1f5e10787d69083083c5b746e5841e1b9231bc63700751b06360803a8d771aec01d48359a0200ea34bc69700751a5634a803a9057083c69b482794ae00ea1fec3fd007514ae295803a902731a401d4811841e3592407c20f157100661078018901b083c5b9480b841e21ba27dc20f09f5200e1078a748d6f083c35b4801841e21b23ffc20f17cd1fe610789a68dd3083c37447e9841e) (q (ReplayFast.packedGroup 6 0xbb417f8281031e073c20b8597083a063402686af0c4621bc39284691496310c0e88387188e11642f8827283e707cc0e78595009a0bb417f8235131214f42fb824b1b2908d617682ff03e607e666c824b046907ce4d082ed047216ba0e7c1cf03e607e411a826389a208e62638afc846b365402641f383e633420fcc1cf098207de2648afc839f01340e7818f03ee32cc1db41f78336067c02688730481073e0e78cd083e7092c5fd41cf85f216ba0e1c11f0c45067623d8868830f26ac45e89af127e25d20c2c5170a1601ca0a4c74f02921d6c300812d0eb201344e58523149a28343a889c70e4d05263a7804d025a1d6429181490e9e1b0c318818d0e862cdc3a24149825a1d6449284650e8504b63a7812d19661d6a096c12d0e8a052436c874c82931d3c096874b0f5e1d5c215860308d61d146518af7003615e45268a390ea21ad45a6412d831a1d3a053c0550041019e03383ed0fe1019e0c380a7025a052411a81850d4a019a0c2c12d014e2d4c0c3814907e20fcc21d40a7825a052411a83ed000a2a142268445014e0e846e988950b9e1b6a053c19d029204b46788235099a0fb40028a8503360fc41f9812703220a2c0e981851ba6163c0d980e3014d06762228149025a0fb40028a85089a006c1d08127031a0f5c0ce8dd319e213340cd83f107da070c0e9858f0366061405341c3899a0fc41f682850b11067611a84cd05022d3c0e04187833a092c0c3419d825a001420d841d030e07e464781e10a01061e0a4812d099a0fb40028a8508a2113c1f882d90efe374a0a4cb47025a08d44ee81d3008e33c40cd8185014e09540cd812d19e2011c11a89dd03a606140538251083a04b411a89dd0336011c0a4844f0bf62214140845107e6107c33d883e814f114422680a6830b074c0f0841b083a07e412584ee829308d43ca82a308a2113c63e8c90825b0fb41f9812d02920612053c0a71315061609683ed000a2a140c282a51ba506161f983f1053a04b20a4c04705460522096c88f030a04b41228879058a113422283ed000a2a141d3885f009a0fb40028a851bc6221a0c2c2330e06019c39c848880cf0fb40028a851ba62204268827b19410016002804b172e00140f981c3039e0fb41ae800507da098c40d81f30e6e08e41168b9d03360fcc37780bf038601340fb85bb0096134c27e845107da0fcc20f814503220abc033819d09ca31840c3406788a2113c1f883f30836107c03381851935098e002823907da2e741c88cac847300141f68b9d089a111411c41cf800a1cdc02583ed173a134c0cd845107e6106c20986630552123c113826306960a44127824d0a3a35dc0e7429188a20a4412a8d7713150a4620d841d0e1107ce00283ed173a106c209829103c2077c0f942c5911e086c42f42918972001402583ed173a066c22683f3088a13b41a482c5052207b41a5807b074a02640104291800a0d2416284ed09a60fc4148434989da135c25c81f70b7600141f68b9d09a6066c1f881ad0b2217440f68349107221fc44e85611131174622683f3088a0d2c03d86ef074913b626b81f70b7600141f68b9d09a6066c1f8838f09da06b42968591095e20e443f889b0ac62262276c00503ee16ec45482c489af07dc2dd8005009a13b416288a9000a013435c84d709da0b1402583ed173a134c0cd83f107e6104c70b839101320084148880689db00141f68b9d05fa293226bc04d000a1ae425c82a3025912e61f68005173a106c20981d703aa07ca0fbc3ed000a134c1f881f709da12e426b8588897312e400244d7800a0d241f68b9d09a60fc429a848f0b1e06b426b44ed83ee00141f68b9d033611341f984130ba21c4c36f804d0a6a13b437788070f691b7e20d841306be00141f68b9d09a6113422287370f7a1b7c1628e0d074a173c525471383ee00141f684d307e216222e8c00507da0f845ce448f87da2e74226841b088a104c331823307490d761948e1683ef07dc1f68005173a113c6be835d000a123c25cc3f109a61cdc27a81e1058a07e4148c0f305210b161f6887913220ca4162448f83ee0fcc1f882a1091e174425c46df8836104c1f18d1c8d8f300c0c845d1833600141f68b9d00961cdc1f983f10542113c20d8445082617743318329071e0b14403898d10f112e63cb819b000a0fb45ce804b089e1fcc52682fd031e0bec3ac80c304ee02b442e448f83ee35f41f68005173a113c1aec04d0ce606b441841f783ee09ae02687b5009a06b43e9423987c20e920fbc0050d720abc0258b9683e70f841af412d99422202085c85f091e21f2002c005008e2e5a016c1d70e9100160028413083600b41ac4005800a042c678887c8217001413584d102161ef443e410b800a09ac2688339110e21f4447823316f6217c43c86df01223222002c5d104d60a9419c819b000a042c43c835d173604b40f9835310ce221c431888f111600d425c88fb06e62ef432941f383e604b60cd8b9b032e08e4380877303aa219c443888d1102218c43b8035060204b404981f7186d0d766ed85d08217174413a810a800b174413a800502171c4c70b40058ba209ac209841b06b20d74002827509a2066c42f86c7132221ac5e3810b1a791b1e002885f04ea06b411c84d798a60a42135c26b0d8e224a135c4d704d6106c209870304660d7408b86228d8f) (ReplayFast.packedGroup 6 0xbec039829d86d607a2060c04d039e063c0ba8623149a21bc24982c5098a2cfc19b8d950fd2130c65786bd087203042348497031a0a740a98429073e11fc2cc8426858b12540c7804d07620c943f48623155a11a461282c48763013426a8175031e0134022820514ca3652192c17500990b162c68ca30589018e0c8846707da2b04657853b0092132c0318a8b15263194192871d076226841f7898910c203ac2a58a548763064429d8caf09960fb4233806315162a4c6328ac100920c942178d8f15661f4c2568049085e0fb409f84010ae62b8c01080a5106a1ed2031cae1090632bc56080490a760644217846707da0ec40af817f030205742c9849f095a12940a884a70a9e083c0e580630ae610022c9cac1195e01240c883b1001e26222aec3e707ca0c9229fc4fd136d0da61b48dde88f70b24511446d892a1e9c05180a5059211641768d0a88c326d4110890886d72bec399430393b60adc4c141af860615840d7430393ee157c4d642cd8b96173c157894906d6129a0b8c171120506c615886f08313010c2668a1682c71ae438280430ffe188c04d88d882730b3409c803502c6010c0d080970042013422b801b0362235c5a9870110de06243738164859b058c0268035003606c446b839d19d60e6c26686bd1ba629120b1c60302c6013401a82cd00360e5c17e893d0fae22a428685590a7e04e416382a082c700d417e804d059a012c00d8397127a245c3eb8883115214342ac853f02720a840b1815f039e013417e8559034216640c786a309022a4413742cd806a006c16682cf054601340d882fd0d7a22a438f422f8542005c11742cf88da2b4a166c04d0fae00d40268c190f3106c639c8571054a173c6c086b9060500d617e804d036200d414cc23b048614442e7863881e715742b189b0806b01344e682fb036215c40d082fd009a0dc423d8073115a026414c82cf059a118465d85b9006a130c079899509c613942c98271021221bc0c680ec806b013417e86fd00e602641c0818f1082158c4d584b5006916e61b485b885330bf423d80730132013445681b10ae2068439988ab15021e9414c85b9892a1164394846d0b1111ee23d8acb0c8d11ee026847b0362173c17d804d11be18e22cbcacb059e2ac2244c5cb034911ee323829b88ae114422582cd0fbd06c62448603009a0a6c441801b08d2063c0e782fd090606c428885b90a721f7440582cd1afa2c6423d8a6314ae264a2cac09916b11226301804d0536220c3eb801b08d2073c17e82b30f76063424184810362144429c87dd1aa2132c3548c571a9e2ee470c83a106b60d9c2cc8b208817282c4b5821f13690a6e30182fd00e60a6c16682cf04860264026840b031e2102205c2fd009a22b412182b30b2a111c3db840b0d7a063c24186230dfa2cfc2448771079a20f22cac04d05fa22b423e845885370bf40398243009a22ac252829a8b2300f43cc458f88360fc446e453f952614fa1b5c36b156515fe03388d2839f18040e7454784c2243a29ec53d02ae208229ec8191011147602184c7038901960eb806489fb242c1108a0c801f057c1778a9b001e0b5a01ac33b050e1574130825b1296249c4bb803500a6136c57881c889df156c50444ed829e19ea26bc2831c0e031a267c0a314dd0df65568c2486870df456a83428973066c0cf8072891f0e5436d447b8c461edc55884d483330bc40dc8ad1176215242a38d530332356c4ca8d4b19aa1f5c168825b08f616cc2bf8579162a0fc4375826104961204241879105aa0b443f8848f1c1a2e94605877911f1123e22f8d53153623a43da827d14e217e455584f106b20c24697447b85e2354c0cc8d4b19aa2ec42a485471ab62654168824b03721f5c2bf85b31536090c6a782aa87531fbc1e287ec83d3090c1028dc10c4506663da83a903d22b4424182f11aa6125c5d885471b0606e42d98a9b036a066410286fd0486002431186ab0ea906660da81b9075207a45688483090211f41788d530d1a2ec42d986db0f8206642658d5108f608ec4c983a104b611545b587f1091e26b4250c2770291123e2b1870c88f7354c2d980c3007207ac0c8825b0d310ea60f48b5b032107a65688483176206e40f484d10992130c26783a907fb0a0c3da43a9848601cc1c0811504b60d6c0f58cb883d32b44241848108fa0bc46a9868d1762360c0dc85b315361ed40da828307fa04541d481e900e61a2436d43a9836a096c1d481eb0c1e13dc3f886fd08f61226291857b141511ee42683c910890ff6141823b0486096c103827d075106e61788d530b662a6c3cd81fd0f3a0b5c14a845108f62b740dc848904fe0ff43cf82690a6e04740e581fd05e209a424784170bda1212247c54915a2120403144898b66209c026819088f70bc42d98827009a354c35d8190888b0f341e98842883f293c2fa850b09410dde5d38376870f17f466f4373807a34fa1aec93506e624ba072c0e5185d0d262ed82d98b5a1e92162c8ab1b290aa6499891d115e36cc4974291833e08244a042398a222f5a11ac249048107e67018a0883ef1fa465e417792fe24c44b18c6713f5052e0bb82df029507ce6a782b083a30e5460441cf839e165c0e8801b149a348c02682ed19660edc0fb85ae83a307cc17682ff046a07e40f982ed046a01340e88174846b066c26885ae83a3))))) (q (q (q (ReplayFast.packedGroup 6 0x27c215dc9f1097e06aa0eec9350a8600044fc8d7101f20eac3bd40d3845226740498ac70ca6195c320861f0da228040c989f11b5227e41d581dc810f076c6d48983168627c2017c935120a090c1208445005e232c207804f01e2023c00082451306316c326861f0fca034a017c243005e0904000835303ca091404384ff081e260c3b681fd048e279415082ba890f0a2c207c2fd141900be50089050482090c2078967096e00bc633448598ce260a22ec8a50ed5111649a89f9120a03d404789f9126a2a64207c24513050da619e837514423532000c369126a103c22e8241000209144c1824b1412241404780ef1532111222ec001088a063c1e0840f120a000413f82830e6e27c41d183751059111609389f8881f046c000430398b6260a000c9b100022824116c55b107500060008983045a019450089b10002260c12d845d047d08b600089b913050006000811d047e097c2304001888a0da400081290486078c325400193f211141b4893501de04544658303017e2e2c2078967045a267424586130001103e029802900de184c30a86a70c7e103a181c9f90606121215dc2bb13b5121608a88cb12ce00a422284df06d224d402980ef090a01bc30986a718aa121c37d448586720cf453b89f0860706a422284df038e12e428e84c7141a121418182a50c0a12ac29d44858bde118615c89e4888b280423088cb1362048c222446193620da449a8c370c9a1864077806908ba241409482431a9a2f7419c89f107ca2a1a22ec11d088b158c4fc436982220da21b7c55b13610da60878109047e27e44d8826109dd0c7e2bd845d0b7d0bce5438b9d06922a9a0d4c04d141a0bf417d89e50352090c15a82b913b6260c39880650e46282a0d4ca0d05f60bf4179804d06d20c7c0d44369941a0bec4f282b513b600d4706831f8212013450682fb13ca0ad44ed803505e61cc450582fd04e2019439142f3941a0bec4f28929141a0bec4f282fd009a096c15a807313b601943988404835301cc0d4826e85d321bc25c8a630a9e1c94258836903090b6e08e84848377118450541998b6606440a482f302be1a643e6847d148e1bac22c851b0fa60ba41b787b1052a1f342408483057a0b6c34c815f05e616cc17485490332003c2db83ef084a107421081bb063e2d9c12484bd156200e437e8359088912f61d18c511a521112249c739085208ec28886390e7210a42e78c0888531ce42648041085217342e9849309f60fe440844ad8132025c3858ab0892710a42e685cf08720fcc0988ab088732ab45828d4e88531ce40a386db076e18e4247870b07360e7428683af100604c439c818f1a9e18cc08a8cff0f690fe61f8870b033e14441f742cf90e2221c431889116a221da14fce0f124506f650c8a4d0a0232e45034195837a26bc01580690612223402184bd032a047408489f71c0224cc5e086150cde0c344958371140213340658097148a281a0cac4bd037a26bc706899b042a2804311802b00d20c24021839506e2380418686690c362f040ca41bd823606f40e9828b05fa281a0dec12b13020a7c15181bc853f04ac4c0829f140a046c184895107f204ac1578623059e1fc214fc2a5037b0adc4ec41a980861cfa095c04316a620040de851d038a1ae45028497096610a40d481d31192046c09581958e7e24ca095c9ef02362604028802b060229944c081951402266c28380930872094c50184d918b6192432886070922251c095856b057a0a7c4ec44398572278a214c51d0d7227bc5a98a01135e10a44fb8439021204544998e01119200ac4958b31178110e65a9851d140226bc10a8e0d133510a628e8b53140226bc10a899b023a3832208c4c30dca265416a440b8eca1b643ba43b18542129410640a7807202540534117822e0a2a1bec37d145628a42aa89c886fb28bc4e785510abe27421b6c9ad190e26ca1a4c417175d0c96014893118ce25fa162c94d128a25446d9895284730e44022878883a3120c0ba40cd841a33dc39980cc837f32d40c841478992098a060c04d028e10440608603037e0b1460440c1809a051c20884670182058c0df823903a107a6056890483a3051c0608467009a10440b18175037f051c0c7804d0fd20df43114163831e013417e848305f607a20a3c0c1009a051c0b181d1037e0c9414089ba864b030402681bf038a0024192858d066e27145df433788d60d22192c0c1009a06fc0e280090f521ae435e8281009a0bfc4e28704847308e429c41d183a20b1614087b2840b11ac34541d182c6013460481d102c601345c78c9505fd07460e88163031e013412180730c4611a44de858c83a3058c0c6818f009a074410282430816175c0038039008a188c59f8c47058a35845fa42c5809a063c121862308d20814005800900e622b40c68855058a146422c820902c90b16121807306da0bfa0e8c1630182013400d81d100362934234804d171e006c02685110a722bdc5658b6d0869058e0a386bd0182063c02682fd0906180c23e82fb0b1a058c0f4c647006a0dac0f482638a2214e20b1c04d038a1ea40b188a90c6903060c7804d0182104426684d104c60bf4241847d0d7a051c0b1426384c60306060801b099213042658afd08d2063c0268483006a0bec323859506d60e8443d8cdb0f6503060c7804d01820bf4241803508fa) (q (ReplayFast.packedGroup 6 0x2140098165039a156411f8c6f0d422a2c273854e839b10d4085847a83530e14399823e82e7293423480c103660a04026869f17461ccc583414d814a0b9c06081b3036a0bec14082ed05d60134392873f0ffe21bc3f486230136054c2348a4d0dea04e46a78327029a292c1cf8413167a20ac2e685a90875053631184691c1a11fc1ca83d7132205340eb8be905d209b20a6c1ed04ca0df209ccc210d6d02960528bbe818711a462183d706ce10bc5d140a5809a0bf405280430186180c0c6847d0f9e38343ff8725039e0134134826f03ae245c4c88a370a2a33dc20240c3827206d4052804305fa066c02687cf1c1a030c24c814b839a09a209cc0a500860bf402686b916a6200470687ff0c4635d432a831b08b61af2052c1cf009a0634301848308fa029409c873311520e940b9804d029606a209cc0a5031a0bf4026823f117e04e40a682b511ed0536026814d015a1ddc3b382e10ec5029617e80a5047e04e416840a588fa1204241860305fa01344548235014a0e943a98220814b03040cd804d08a6146c1b580a515360a54152840915de2a143558b9c8443013417e8603115211f424183a5044209dc3fe88f28443180c02688a908fa120c1d282fd0412088447985230a4a1e0a110c04d05fa120c30188a903ba156c2b085630442245413084df036e29442a74235809a0bf424186031152077406081b3036a11f4240819b0e720a8c57d83a50ea609c416a8a9b09620514314880703ae13d411a855b04420824074854e84e30bf42da8499039a08d42ad85610ac60884289891483bb07744fc42358ce22392110c221141108ce2d9841e844301344d98221120d08b602686bd0f021c12113c2210001078e49e88a90a1a143c2ac845883bb307c48041b1809a148c0d44173809a06a44f5822111f9056e1388065050d05360a6878e822f11c425581170afa176208bc4ab08ee2c9207ac10101ea045c11d82fd17ad045e0808471003a045c0b9815b15ee16b407a81b103ba1c2c51f82fe83bb045c2978529020211c400e817302b62bdc07a81b1132a0e5408d8a4d080e105418b875513fd06c615582d105f2124a0b9c13902e5056e07a801d022e11c40ad87e9197a04dc2e688951005056e3e880f4822f045c080c06303ba04041cd815b0b96173c297801d01ea32bc08d870b148a06c46a7860c83bb08ec1fe8062836304c43f382b082b703d45c7806301ea046c5eb40638322018c080801d01ea056c34f8bff08262f5c1c687e91a9e32d465e415b80c604040d880f480c7120c11381e30202172c0c885fd0b9e077422a815b087e0124031814483bb040407a81e30cb2172c2388b19162607740a4422982be0bbc16b42278202173c159801c83c703d423881010b96173c00e82b3168e200a0ecc5571c29040600e80f5048201cc0ec810100062cfc5da804503c6089c39f8d96844f01cc1298dfd107e16b454d85b083c70f5c68880eb10e6094c0a841d983b203d403982410236120c0a48def03bb0f343f74101820201ca0eccd9501e906c61ca8bd6834f0f5421984e90a9d068670f80f9124104be0008ded127e37c208cc23b072a01ca00ec0c1003a205208bc48d01e900763e9801d05f21f4c2ff8b8f01e9041e2fe8caa8203046c12040fb834206c207ac53500e603ce02680c70f69034e0978144814f0a6c2cb408f833e11ec12e898a80b3239c10d8972800711ac1c340018002000c0a4405580860152001c059000626c44fc8101120a03ec49a8103119612e4053803900021fa44ae837101e60f4c5008b7f020e0d440f189f10dba259a02ac26100e5000e02a8983000628241298460810f172451b887a80ab000c1278a08800701644fc836f00aa0004243805913f2000c0f08a3a80ab01644fc8117120a023c02a810103b9015600180551196013400080d303be1da202ac05913f2021c4c1836f0006089c02a899c810f023c043824d1361021e047811704ea021a047c117120a01644fc80030a86000449a808f075603d447889830232232c0278d8b133a089c1b74119833600f40ea845c822f01644fc800304660dba043c259047d0156001823305960244482402f97760702001c087005e259c000800300e6090c02a88cb00721b8c3a0895d13e20dc436e833916fd015608c8983005e000c121808712ce00040148c63022e192402a863f05750466017800304b201ca08bc0030486021c4b38c63156e045a001c9670006232c0148087005e000412682491306090463186490c7e045c15d80558722011444b4003805e015404380031402079408c8234800700bc207800100060a2c12881d91271000e4b384b7005e069c31e824d0492260c001899c810f00bc04381dd936209344c182b91c1101ae631864d0c32014403883d300d5064e022873e822f1b440c98a011b5227c2017c02f01a708b44d840878ab627e202cc3c1107500be017893512ce000404388cb0072034c114899d158e194c320860b022e27e462d898300b2333c500834b096e27c401b88b6822f021c465802f01a608a44ce8935158e155c50086530c1631b4181893481a7150c04388cb081e00bc08b80d303ca2d02069c087119600bc49a896703521ee408b89f103b200dc25f8484810f00bc49a89670002013c014840f01a60a2c311837103ba021c3dc8a0113d2) (ReplayFast.packedGroup 6 0xb2c14e85e102f5022e045841f0896027c21a84c104c20a4407080db086a0ce4260851100ea1f74632847105b20e24280816d111631445498161116105b62ad83c9120e224416e821d152605b44b481b309610e864ff855b141d022e260851118ca0ce4225841f01be130406d825d08d20e84226836b09f2022c27084e309022f7c213444b883e1304288844587ca319221dc4830a7d10de0a482770ea623ba20fc1491baa0f040a48277198504be0778622804707ac08f81c306e208dc00087b9025e092c5328023082a23244c08a0312ca318c25d8c8c825f37e40978dfe882b154446689851b6627ca1d4c8bd075226ba207c933067e24ba1a8c24309920d42206c2b7134909a6134854d0469102e24086ce814b13840524409890605e21fec4c1134d0fde1fe856107ed101e2a9800087fb26b42aa89fa87ef154c4d943cb867a25821e3c1730a4204b21d4c33f13550e1e21b80cb146a1b6c38585cb146d0df646689f3067e280a1b7c8b912fa0cfc4c0435782e618440964355931216a429d435385ea09241258bd486a3090c67d823a86970cbc0a943458866054a19bcb0b02a50cc63df8c450f850c9e130825504750c6e29a8146862f10cc1ab430b8fe204b4534857b00c734bc1858172802f005c03141bf802e06fa181c0170a790bfe00b86c685fb005c1d442fb802e20a217cc017107d0bde00b88e285db005c3ea42eb802e0fda145c0170515064600b819085d3005c42342e7802e1cb216ec01710390b5e00b884a85ab005c41b42cb802e213a15dc0170fdd0a7600b88228533005c4284285802e1fd2140c0170fa509c600b873484af005c3d14235802e0bda119c8bd116a084445d41eb83d60332116c2951145082e0988d4e840b0a5416841f7917a156c46641ed839e2a4a0ebcbe1155d073e1f68005150906a62b78575055d05e6700835b02a505660ac81788307111c22985da82eb188400185fd099216ba0b7c40d078a22220b5cd5304fa0a0c2fc405b802e1e4400b81a90fe605d40a9805b0fe2168c1e587c480b7016c0ba85a302a6062c0a4801708ca1fb40b7842d09e604ec6aa85c080b705d40c1801703160524233842f08ca055c0a9842d09e60f4c02d87ef068a19e431386c50d7e15e40b5405b87ae016c4634183831605240a984f300d2073c0ba85a302ae054c1e98467085e0fb42418d8d162e03cc6b581831ac1073e00b8467085e054c37b84f3140e183c36a41cd89e636120dec4f302a506c63938152835317f4310800309921b540cec0170ded06660c58148831f005c3f04175802e1f840c5801702ea1a620c6c0170f2105d60cc81fc82e7005c3f641638a4200020adc5fd10ad054e00b87ea829b0bc42fe80030c4213241194147802e1812096c0170fe5045e24188d0820b10bc233869f05b6049c2f441018bfa2ffa066c0170f6903064d688bd067a26aa053c039007a090a047c44b02be1f7a045c9f511a20cf44ff405d80d625f2026c299181100d600b819b033e040200bc18f002d006e15c82b512f1005e00b8603009a017400b803505fa0bec060847d0906058c15684c9053a191a00bc01700ba01346ca801b0132030402e804d01160bfc42082e703ed022e14081bc8037023c00bc05d014e006c2348017011601341408bd7149a220c56f814715f9022e02682ff1c3208ec2368262802f006c060805d0f5e03d404582ff138a005c10381048117006c02e80f504ea14bc060819f022e029c52681cf06e20134140824b048a022c2808de117c20f1c5ff838f0e4202b43a340a78036017405380f5072a0134060869f19321fa46a740a78036017402680991082030420382ab0826029a052c3550105023e026817500bb0134047873700ba1c043ff8623013611a41cf848303790176026808f0e6e1adc35e828500ba033417e80a4819b1cdc11f89dd0f561c7a052c05d009a023c0c6828505f2301400d84cd122e220c6f081c1000e00240768dc480bb0634026808f0e6e1adc14288a900ba029403380cd098e110428084e109c607042198427000e384a066c08f009a1cdc35b828511520174052824b01872e4c00040a58d7a013439b80c30e0a011c62c81c1092a0292061c285009a134467681c10012029202ec08f050a013445487370d6e030417e82fb00ba114c22a873306d63244116405d811e013439b81cf031a0a1445482fd05f6120c240810b03ba11f416e805d01860984528808b10d21d1a061c2871756140202ec77d01860a1c0ad8d67013e0172061c64b0a2e0d5c198854e814b08fc3d382fe811f029417d8281029a023c00d823f04be0df4052814d0502023c00d823f009a03040d981b505f606c40618017066e1d8427e88f481870b9c176801b047e0974026877303620bec58486b70d7a042c17581450e0a05cc061820b08fe11e4434812d0199030e3b9823f04ba042c0cd81730022082c0a98be9040a030c0664173847e1ccc19b8165039a030e0ce840b0f09023e0a680a505ce03040d981b505f60a0417682eb009a11a452680c302e611fc0d481d7046a095c0f682710022004c0b2808e84e30b9c17d8a4d05d60134138810b0576005c614820c8577054c68b427181820bec0cd89c51152005c3d78117028a054c70b8be8846b0134052828105f60534583422188b2173441541d78d36))) (q (ReplayFast.packedGroup 6 0x327c02ac48317ad010e021808b019a02541cb84cb1616017c1c48b3d003200b414580551526067c28880468117010c1c483970032132c04580bd018205fc0c840c182922c2c02f80c104c6068458940c188a203d40df87de817b00b404ec2830199022e2658043072e2c2c02f8315005a07040e281e101a2022c48b8263013a00b412885fb028d027648b802d03a6025413981810321026e07c80f112010256141802c811700b40f080d103a6066c58585cf14c2022c0eb84770aee1f6c46b8095004202740ae8451041e08d42198100812b004440380ed01ce2872045c529005a10cc08081a680bf113c22b8a1480ab07b432c8a92808f106c1f884af06bd010e00c84cb005a1efc36d8c9f17d62e742358a8316262c2c2e785571c2a0d3408082b3028500b60238055005a0066022839b09960ca400c80cb012e026c36d84fb09562aca016c08b00aa011c016804302f2130404a86db04c614e41db80bd016e0e74385805f0a1a0ebc0a98633041610cc1ac8aab0fce1eac04fc2b1050102560218179005a022c02a804708d6025425184fb09be139405e80b7071a03d456581091316386a04ac04300aa11ac0bc84c1005a022c02383f91a4610cc6958d8906b2173c522833315d2082c07d809501ea1a3c565409580aa0ff417e8bc880870234045402d81160154023819b00861334016839507ce123c27d8c650196054c23584ab185205ec51b402d808e015438086b7099a2d4c021819b011605e40168095110613ec27a84df016e054c06083a10b9e12040c581091316345c52280d3026a0abc0b2829b058e052a04ac17900aa02542198d22812b011c0bc802d0d6e01542668b530086066c04580950212062c04f80b71316291410580ed11520ffc13640ed8b9e11dc157829512a9027e51a84cd00861b6c63280cb0b9630a40028a36812b32ac5ff86da80bf03041198bc900be0cf410889608117011c045817910de188c02a84c10292358404a84a1018221f40a98a4d1a5629140bf80ec811701544e1804680ab044402a8047020e03dc04f802d0752040c0a9405580aa022c02383910c45044604584a081ef041c04580471c1a264204fc047020e010c02a808b0c461ffc706873f072628dc000804700aa0e4404f808b02920a7c07b810706e2044428e8975098e12e40b681a90a2609b20b6c2a30819044613b8186820f022c0a4827700e6041c12d89b3000204442a8838082230154023808b0c46041c272895900e60964491804f013221041b8800112b612ec0148239135635743798643067219d41888a410e19041e0f380cc8207011c02a808b07c2188a02ac08b029200040238d61012a041c3ff873f131e25640228055020626ac4d9892b04b219b454e8974820f041c19c8047011605246b08095000226b44638215108226644a7826113f609644bf805118c6193430c8026820f011c04581491ac202540a981070ffe1bf2083c08b020e05240238d61012a040c3ff8958820f05246b0804703260302045c001011a041c1fb81af09be29dc000808d035e022c083c1110002148c046812d07ee150c219818b020e063412b83610509044600080a18a4a05ca04fc8bd042a22ea046c11d008d022e0a980010182022c2b088c6811700040a980c1043e022c1e586fc811700040db83f680bf265c19e8998808f017c023843a80bf011c11f8001083e04a413083f6808f022c11d80470142324c05081530116017c0b883a9013e0cfc04640a1808e0f9c20f405f808e107c1f38047083e0444045823b1af606dc13640478116107c094805f008e05b405089c701b6062c11d8a850d72012c03a842f04060b3434f40a180be022c11d816d0e6e011c1c483970096107c09484cd0ab201d427a8d89036614cc2e7817f01b602820d9c41f008e05b41cb808b04760c4c35c804b0252133403a87d703c616240bf80db129105b60458047083e08ec48c841f008e022c0b68153194a017c11d84cd00ea14a42388d890b9e2d240d983ef081610842bb88d70e3e1fc20d9c4e30815011e045823b099a1b6c023850d18c905b653380c1013e0cf4046c8a7042622ea023c05f10a6022c533808d008e054c06081f7067a027e47f8213132d011e04f808d083e022c094823b099a156403a8c650a1e11ac22c8d8902fe173c05080470e3e358c3f840a19292071204fc41f01b604a2046c08b083e04a411d807500961ae45438b9d1c4e03f202fc41f0252022c11d84cd0ab201d40bc804b0d72017c5438b9d069210c4557808d013e05b454a8503094e0284559416d80be1b6a04fc4490a1a12ac115405f82f2022c11d84cd0ab2107c1cb805f08ae20ac2e58d890d3e2a1202fc08b047605c4533805f122e158c1b6405f883e04a40bc808b047607b40bf86b9009601d404f805f1292173c583409f883e05c453380ef0ac613cc47788bd004a25d2045c41f0a22022c0b681790252132c12c809f01b63194131843505b206cc0e78e18836701d454981eb009612c20b6c48302d905ee42d8887067e22320b6c41f07ca037e38c8c088117144420f80750116054c06f8129013e10d412e80db07fa1a3c3ee8c0d00ea033425782950501037e26083e318c9022e2608511083e022c22281288117130420f80cf013e098421a825d01c20a4406f844b011626b44d989a90792) (q (ReplayFast.packedGroup 6 0xbc01680251be600041208553003900960178015005a00940938241029203c41248dfa804b0094016803107ce0a0c2804031805e0904000802d02220522012c02f1586005400c800100620cfc120802d048a0092018c8ff04462582017c019005a00bc018804302f100be0168053002a00bc4738051003223fc015828b03c2240c539833f0c9a18640384031878200b413a81a30062147c02982250cb61ab400a802f11ce014400c88ff005603bc08988d500ca240c19f806f0c261a9c62d856680a700b400c8015005e00c4029805903c2010c1454059803200b40bc806106de0164089840e80b300640168149015602b4058806d13de0164499899b04aa09441be850918c6192432881fb057a13ac46b86a512a204f4502406d803200b419f892f04a20ae44ef406180da052405880ab00c225f448e898104aa09241288c41130a25cc4bd866d0a12193c0fd82bd057e166c4bc86a5130d01860a480ab00a2018402c8933133609541288a030a12318c324864d0ca218640fd802709d6235c4a8406180a2052405880ab14e624fc324864d00c224bc3288619132e0954128802713e6277c4a6850911ae07ec15f89d680db03bc089892f12662f7448e4053802a006401680f10292014c0604065805a07845978786806300bc00a8019005a0004018805302f2019400a801900a600b4018817911fe049c030402580ca23fc4be89ef00c203bc0124065824e092c03289070aa2240a032c249029201640788db3123901860a480f1049224ba02cc14901e209244994053805a0784145801900870784280844107ce10cc55f4031800200bc00a8019005a01640288043005600c40f0828b01de014c38a892b067a19a430d806c80a70784030403180320004021802f00b200546d98030808723fc10d8996805f00b40e9828b024e00ba018c99b0436240a017c02d03a600640bc84c7005d005600c802d0086387c01880151172049c0328178802b005415b88c0802b00c40218e1f003200b400a82a50f5a030200ac0431c3e381446b88b3038e00c426688bb00322314453885b005a014c1b883750f7e231c08986db0f1a31942358a8b050609cc39e82c70029014e00c88c5119e03bc048802d152e19b430e8127021e05e446388af03c2014c06a83ab0c962332018c0431c3e00b414581d3117200c4045c8af04a2034a018c02d0086387c14581e11192074c45c84db0032231425a88a7029202c445d8091032e3814180803114f6014c32486070116233412980d38572230a045c66f0ca2065c00c88c5060214244a38491057a0a3c46088d70d4a22cc54b88ce8087006446288a7006200b412488af01a6092c12288cd1172010c14581e1168622d2021c02d0086092445780d30a221f7442d846b0496233412388c30f86130400c8d730116329446387df07560a4416582e503160a72069c8d100321022021c8a7003200b400082450086232412584148183049c0bc4061824e0a2a021c02d044622d40f0828b049623342a98127118d006601680190002010c0a4806101a63814125824901ee045c06040d380c200b4021801901fe04d40698107120104d607f8061005a010c0a4801900020446125824901ee0304083c483121503fe021814901fe03c40838061005a010c0a482490182120c49d41078086052407f801900c21c54081c4831809034e145824103c205241e080d304aa2d0207dc2a5003503de06985531199034e07c80ff11a90306463809b12610186060802d008601841c88045003229940a48dff1bde03e439f8a1a809312045578048818301841c88399005a010c0cd870309a603040698481155e15fc024c4ab0091034e0a980610722134c016827b00861c0c0a4801907a62d044bf825305722782060c061149a04e454240618086188a024c483028e2abc24d4043805a046c021401d84960072021c02d00c20064000802d060e00742a981271be50076483822312d1006606984cb0092319406080430032007418c81531852038e2798e14803b0074265804900320304069802d0f7e2a0c27d80e281cf049c58940e3899615745898283154a0762069c02d003a018614187368093012400e80c10086132c016831d122603d2024c01d0182010c00c84cb005a1b6c1ff8539071e0c4c18e806105060122068c4f30806240c6c68aa9130101860168e1f119a07040f083ce8093054c39b870f16260d0470a401d8086007436d831302a605241c7804907a6051c4ff4049803a1b6c021831300b6064200ec01d008635fc069801d88d6052406080430032007403080490d72039c70f40498f16132c2c281911aae10bc0244061871e0c4c068815280930fb427d878d18ca1ac42cc850f15c61a44253401d88d603040218019003a16146ab8049027e26840718190803b0fb426586b9003a13ec3c68c6517ae2a2c2e786b9003a1bc41f6842f0c522b0418c85030b320182076c4831625039e490809b01e223ac241823c81a7030400c86b90bfa2f5a060c0430032132c0168249193e0e3c1898153017a03440a440438032132c016804302a62a14190838f072e0e24060824901a202740a440d187a6231c04d83d3126103060a98b1301ea387c1a081a518523852035c973042e239a02fc06b12ad010e00c84cb00860e3c5ce805e8117049c016405f805a) (ReplayFast.packedGroup 6 0x9b411d811d179228f45218c6d0039004e014802500e614340c284a9093a125411d8013005a00bc68185370d120fe45e486db147a11ac5218d23004e36240c58a370b9e04240b2826f058e027a017c02d030a00bc0188a59179100c6017802d00e6061425284a9093a11bc0a383ac805f12745528072805b009408e823a802701cc254801300160fcc01884b1151608ec03984a90026002c286803111461f9c15e849d094a00b42828467028e08ec0398329005d00de11d803382120092018c23b004a06140c582351b5d00b62378477101d00a6039823b005204c428683f3093a12a42528ab1101e11bc02081310a1a0fcc2878459094a125423385890d5100ae23e85f31b56348c1d640298476010401281850952127424a807301fa099c01482f1198200ac05f839b02320e7405b83f902ca0eba015c49d095212940c280730a1a08ec020802501fa09b4016802b0a6e072c066402d84760104039846f08ee0e1c21c40298476010403984a509521274014846f08ee0e1c5c74029804a00a411d8041028e04140a2402b8db601ca014c23b008201cc05f839b085232bc0a24025847601cc286802900560ca401880c518b20092015c42f00550096039823b030a00a40c88025094a21642868229054200b2018c073047606140148191004a129442c850d04520a840208045005b171c0168142804b1294254849d0192125436a8cc105ea016c0128c3917f2120c6d5402f936e27d44d1896d03ea2f62016c23b0052216425484a500e612740648ce103e500ae2338d8e805301cc11d850d030a14b4256887b0039009e039850d0a1e127424a83f908b100964ae86e90a59008e0f780cc8037090c039801b12b2026408a887a803701a400a40198476090c3ef87330a22122200ac025003600b4011801500321c0c0bc84830185009600a802d0032008c3818179023e270a00dc019005a0054011870302f2006c26683950f7d006e01680150032008c3818179023e094c12a824b0516074c00082a9003622ec45c88c90a0e024c61b86490ca207ec15e83e90d4a166c467401b805a008c00a80190e0605e408f828b03a6094c2988027004a15d400d4025805a005401180190e0605e408f828b03a600a43d482530a6203ec00c802d002a008c3818179023e0a2c0e98001049600ac012802e804f047c2bf83930c45009600c8015004600b4381802b004a00b4011801500321c0c0bc811f0516074c12a824b00020aa4049850700521ea40278253057a0b440fd82a30ca60b1424186171092009a012c019005a0054011870302f2047c14581d3000200a43d482550552013c1298531056a0064016801500461c0c0bc811f0516074c012866d0cd21a9c30d8a7306de25e401382a312890096012802b93de065450240258002009415c897c805300b400a824b004600643818179023e0a2c0e9825500020aa41298531092e13440da812b005e00a4015402f932e36cc4b94029812600a2015c023002a00b400c870302f2047c14581b5025613440e9864914e6166c4c340298002141c09586510cde07ec15e82bf004a1fe44eb40259b660c3c4bc8a251bb1008e0168025049e00b400a8023023600b4012824b005237fc0a48255143603e46f784831b2900a626080428047005400c8022804b009401682450039009600a8019004a008e0118178804b007400c802d017a0a2c0ed8025118a22d446688b9006e12fc1248c67115d009601680bd0516076c00e80150032091c01289850572279a012c28b03b6091c01289570572257a012c28b03b609240128237000212ec014802b059e319c145824703b625ec14581db0c4621541c9801b0fd202645b483b0805700a44978051123900960a48099108200ac0008511098231941b8802f01f2246c0128936805f00cc4f6896312fe27ec5a189308057147c015896312de0c944fd402b81f2246c49b835d004b24bc626891c803b005400c802d003a00ac01288cd13e6046c25f80290c460dc41ca803113f50096015801d002a0064016802f004a00644628037097e00b405e828b03b622e4633808a805f007400a8019005a00bc0bc80bd00520a2c0ed862306e2014c4f6805112fd014e014805d005212fc018c33d0c8900be0158015046e00b2015c01d000207e410c89a30906000410c8553133100764b4801d080e37bc241896c803b00644b088b5002a00740164025846e05e200ec01d046e258a00ec02b003a246c126805e803b03e408d8148802b007400a8031005e014c48d80f10049014e066809500a600c400e8015005a05240788245048e247415c892c80a7007400a8031005e24840788149042e00644cb84bf104a00b41b480e68063007400a8019005e20940168249049a0c9c1288a830bce00c410b806b132e014663184bf191900c615c8956803b00b400e88d5049a005401788e111ce014400e88d5003223fc25f8825064e241c26e8c8d0391007600c88ff005e238425f801d002a2094016803102a60cfc48184c11606239c63389070496010e3df80f507fd00c6016802501de0a2c00a801911fe00bc47084bf003a209419c803103b6239c021830d06e2214c6338906808719d432181aa8063005400c88ff005e238425f8825035600b400a802f004a240c04d863d0d4e29cc473824500a9009605e8148803b)))) (q (q (ReplayFast.packedGroup 6 0x340a4819118a2264c11d8e19011e351c54983d302a60c5c68f8a56804316b42358005001608ec288802118ca132424185d880430064002800b13260f840de40198016001403a801508d613043b98e190476144400c8c65070a008410382c9196a0054006800b07ae05345bc8b291b91008600a800500161dcc11d8e1908d600b200cc005001600543b9804d0032001400580150ee608ec28884c118ca3144006814907a6054c010807f019900862d68005001600543b9823b040e386403a800d005e1bb4552807b0322008414b837e805f13d40524019800a002c00a87731c3211ac00c8c08800b005400689bf002a00e40068149001611ac017803501ea14bc1ca838d0ee600147038189012e088413b89c0800b106c0028b9b07721fdc445402f801a188a016c7df0b963022006c0cd001a010c01b800b181200b400684c1006e002c11d851118ca11ac70c85cb0b9e1f7c01781e7005a00dc005823b001a13042888c6504b20f94094402f94b6386403a8123010209f403e8c5102a61eec06e83c905a9003601b800c802f23fc4b0821d1355003601781530016005c006402f87ce00bc0058017047604a412c81ea805f02040664017805a13340178017002900be0d881bd005a172c0a9800b08d605c42418719005e00cc1c481ed00962e7c35c873701461f7c164803102d500ce016800b02e21c6424185cf0b96133403a80ef08d610fc2ca8733002a04342c8886d04fa2a6c12f80d1140500be12c8088805b00b401980cc805b002c01b8243005e054c5438051005a010c027402d867600b2019c081002900be01b846b005e17741f285de805f002c11f8243097200cc28d81831c560e0c01786b90e6e15f42f58081090212bc55740338016090c23583a71b7e00ba018c3f302c211ec54d4017810221b2006c4f31325002e00b800b001a011401880f5038637ba018c017006200cc4fb804103790116006800b00bd0106006800b00aa0a2c02081e101ea188c1204041801a002c020810300820f840e1404180aa0a2c006800b002e11ac38a8def00820dcc43986231c0e019c0ef81d309a60e2c51b80970a6616ac2d381a703ad0036005800d008a03d2006c00d008b33c400a400d801a002c00b809d0c4603b2006c00b002e2f5c11b89fe8017003401880451a262bf4241800a808b002c01883e102a613cc00b8d8c801700c402a800d0496002c64f828b0a2209241238245033e005c23589f709e6054c3888433100e172c032820700d60d6c02381d707120c54037400b833e091c0188055051600342888249048a092c005801708d614bc26586ff13ee13cc0a98061086633d4034807f17fe172c036403180aa016a006c031002e00340e88df2801b02642c5801480170274145804500160034004801700a6363402dc28b03ca0052029c4f10ad206f2022c05b002e011404e862300ba016c0228053013a188c0a984fb0062348c0714031813a00c202fc01700bb1c54019824080a7011402d801700a603841ee80d900be032c38a4053808a016c00b862300a60f6c589405380b60f6c02e404580b6091c022844d08a6014c1b58071002e11ac40885dd0116120c6f9408b854a1e82038c04500b6014c124824b00e2120c1de407180b6327c26584b3008a1c642358453089a2044123836b0e6609241258245002e0cd41da85b10266236c0bb40458492091c122824b033e016c23583bf08360cd41978153008a327c260806d0b961c9a036c06d08b101160228249049601c402d81c3077e0cbc04584830bad022e0a98bad09e62b0a038c0330089016e1eb805a80df00d429784ab0a6601b6258820e80b70d9c235804501ea016c14187370f95016e1b38045006203d200bc01702a601541e98148809315345358100808b092c12483ba805f2a142c286b8802f015402d8035002e005414581df01ea091c0ba401780b600d414583c108d60f542198a4d005e092c00b80670082077c0f084d306be01240d38d1f0afe142c5d2402f80b600d4145802f00b6293414580f5048a091c12480450a52172c0328207002a01ae03f86d703210196297852908d61ccc21a87df01461074032858e808b016c07a83c108d601ac3998717073e0114532406b80b603d4123828b078211ac5248207041201ac18a8a65144e2e9456184f5082101ae1d1839f0fd20dac2b886aa80d3104c20d8a2c80cb12bc27a83f10a65018663287c30d65017e1978a530f7e214c265831680bb0cbc145804103be0784179841915ad016e1e080550292188c02d83d100b20b9c0c880eb1666094c2a5830702a211041b9405b80aa0a2c0a483c1086601641978d290f7e0cc459982fe80b30f341e882e880ab048400a4053900a060a028c8ff044e26aa027c9af044e240a021c7730029010614581df03c20d6a01bc115002900ce00a812503be0a2a018c28b005f077c00a402d83ba048c046402b8a86250a014c4f30615009e0778190804b29440a9402387b6054a009c201002500761f784990459004e11d8025023a009411d8115030a01cc01280130952129424e801d08de1a5c24a823b004617cc20b810505b60ca40154023806e0094009818504de0bc4660823b003a02d425484a500e6127423786970052125423e802319f2340c29b83f3151a25541558280803b08ec0198025030a) (q (ReplayFast.packedGroup 6 0x840b9400b857601ec042842f08ce002c56c804908aa0d9c0968d4102c605ca005c2bb08ce0044044808500f6003c0ce801f001601ac0378467085e309c34f81470b0a355c6578581027e002419a80e901ca004c22980950a9600c41188687003a0ecc0e582688017022403d80850d3e005c0a38585001632ba00fc0850d3e119c045831b1695004604280150022019c03580371ae100762c280050b5a007c0fe803b0062003400e87db040a09946b4401b82e61fc405985270af6000402f8908803305bc0c7400f801e0662008c0a1011d003e00780110142014c09781e88023003c0b9801b005200441a2800f015e00940968611031e008c23380190199008e29084630532209c2d084530d02008c16b4025805231dc008801b07a200941848b9100521fc2012c0af16e21b4c2318055031e055c58d862b0cfe29741bd8025005900a6007802902e500b657f82ca805302bc22f8011001e006c142802900aa209c1e3859f08a61a0415d8023804631c2014c47508be0fac0c782f702ae169436985e30c120aec012c36301d6009200dc19d001e204c17a818f02ea0d5a008c0110af2006c00780290fe205cc0b380cd0276017200dc0110af2003c217846715de32bc0a0842f08ce370c079801a802300440c7800f005a003c5e884f300c61fc2016c3d3085e119c01685851aae32bc0a08dc30c1e287a016c157025a0bb42d183c70b8a1b2c3168c0102e50046007815f002210bc233802d1a820a9c066402d8b5a16146ab803b195e05046e1401982be01546a082a68023003c02a8028801f0064016812d006a1fc41f6842f0baa34ec01e8579158204ec09f804302be0bbc0078d5309da19ec2cf84530022081c211842510661bbc182404389e60f4c0c781570b462c5c6c6804b0e3606b424f8988807b00d43f8842f005a04b400c842d09e600f40c786bf0d921b3201ec42f0baa04b4232800f0b3e170201ac02d025a006427983f50af600d4021818f007a148c02c8000808704b42bd842d08ca243201ec2ef1aa6057c432882703fa1e742da84990526338434a8664806b00d42418a10806b00641e989fc803300b40968035007a1fc42bd8018807b01146574039808a171a01ac579003311a40488019005a04b40a3808d05ea00d40c781570b46197435f863b162e02a436180cd056a197c41a403582be204c34c85b304ee0d4c4d6402d80aa025c01e87f10856117c1f58019068a00b40278035000a11a40c78157050a0bdc23a85a50da6182452f8363073e0e940668309008602e426b81ad07f6053c04980130af200e43358065050d00f60228b90807300d401c8057007a17ac0284097805a0154142804f031e0b840c785a50bca2c4400284f3085a16740668579035a0d5200dcd5109a6006c039824303fe3172046c3cd07a60aec075808c812b111c5c6405b800a013c045808900b5024e039839b047500de1eb8367006e3312048c019066d02361b3808c811f014c000403388d617f4019862080e308d431d4041869601041de40378a1600da034c06900e2129a046c34b077101060208148807f00fc0a4408b817e0522044c27f0291021e1f28148810b0f7c0a44083823a0522040c121029101fe091814880fb01f40a4407b81c2052203cc289029101de03b814880e3036c0a4406f816a0522036c0bb029101ae08a814880d3035c0a44067821a0522032c19f0a8d0186215831e80bf00141ec405d800a1f8a02dc0050f91016600287aa803f001400f4055800a1c72029c0050db5014600286728077001401d404f800a14d2026c3390645012e19c8500808f0d7c0a940458626054a021c31502a501061ee8152807f02040a9403d89ea054a01cc4f702a500de00281a4806715b4002852b19bd00c600286c0805f054c1f38148805b00140ad40219a8a2edc6cc812c80330f840a9401782520522005c0cd0016002401f8005002e00fc0028081051204544504017818e10f2006c009007e00345478583055a28c4159400d8016002458e85850b5a16a44c4400b97961e4c140803f000a15043838009080200142c289a11c4e2a541f6800b0b96003403c8537094e133c090823a801b002c2e58e27001a0084150400d8862363c2c289a1152a0fb400285730d42020c25384cf1069002e2c28cb7026d0026135800580160054002800904861dcc02780170d7200345ce85850b3606ea006c017001600140048243002a1ae439b8773009e042c11f80a709720034235800309e612840a9859b07c20d3c1a3891f0bbe0a1c17f857d099e35e43704017800a002c004823f04860054053800d08d6005c5c383a70bba1ccc01087a0802f002c004800d086d00260048099002a003443d4009802a001400580730ee62644004800d08d6021c20240098016001423585db0b5a00244068dca80130014005853e800b006400b8511041a00240028015001a002c235802d0b961f7c1f88e19099a07040ea822f094221d2016c00d002a005c00c8511041a00b40048011001600145ff808507c2037a016c4330d350066002800b160e173c0058005003205c42cd8b38802f005400b8591007a00342d68021801e064200bc5ad0032002c002800d029208ec4c98511004231440168c650996132400b8caf0676054c37c8058805b11ac002800b00ea053401080190b5a) (ReplayFast.packedGroup 4 0x1e03c81ad000201d411d81ff0022001c0a085811aae0d4200ec51f035a01e4005800f003a01d411d863703e2007c09683c900660be4038401f801e0c0c0c7800117a2168c2e186c30d96199c316869305862b94146813b055e1fc42bc8d3502e5007628f800b065a000405487f109e60d0c0b94003819a06b403c80010016003c153824300e612e40c783030152020c037806d03e200440268003025a19742d187c70c4a199c16082df05d5000e00187f100270be411a81730792284a008c0111b86171c5e684a68023119c21785870c1e33cc2c04001800202240058011079200040458087135a24040e6804b035a09e433089628023000404580870016003c0098011003e063c0448017019e095c142801d05a6056200fc01108d2024402d81468023000404580870016003c0dc8345020204b4232846908e6063c18185a300220e8c1d2804506c61fc41f584430f890046027812d08ca147c239818f0b46170c365862d15ca04ec01c8010803b095c17182848023013c096851f08ca168c2e186c308d21fc403083eb0612333433b4001810e002c0028015025a02040358523000200441e48013807e0332008c00518a222a4533400b8576002c3f88011050a0fac03d8085001e095c2158cef00560d82008c07b010a2b642a683670082))) (q (ReplayFast.packedGroup 3 0xbec138808902aa004409685851aae32bc09d80690612003400b80a9170605a2008c003005e001c34f85bb028d001e005800f000e095c4b88284800f1fc41f5842b00022f440028003005e0d14005800f037204040c78303025a168c2bd837702e5001600183450002001400a812d010201ac01f801b08ce05f434240038002002c001801500d601fc0b980b307862402001c0cd035a01e4000800300d601fc03b807d00ea090c11d81ff000e2f2c03c81ad047607c4121851f0c6e01d4000800b001e1fc400f812d0066004a003c42f08ce35442538dc30b8d000e06681ad00f20004001801d000e01bc0368d050021) (q (ReplayFast.packedGroup 2 0x4c00885450b7a04b42c28d57195e04ec184800d0012005405480170a3e02241214017878a0d941bc869d0cfa0cac3568565008d00561e2836508c62dc41bd86d30d062dd43178b808027001400781b90606000c0178345020204b4002800b03720062008c00b078a0d942318007000a000c0178001001e) (ReplayFast.packedGroup 0 0x6341408001001e009a000c00102e6118c001802f000e00141a280010016))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21820 : (runProg 6 (evenMask 217) (s21820,get4 s21820 0) p21820).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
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
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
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
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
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
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2522 := (m.sepC 49 (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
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
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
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
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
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
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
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
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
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
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h27 h28 h30 h56 h60 h64 h76 h78 h80 h87 h91 h94 h112 h120 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u92 := (R u28 Z1413 28)
  have u26 := (R u60 (R u28 (R u27 Z1417 27) 28) 60)
  have u32 := (R u60 (R u28 (R u27 Z1420 27) 28) 60)
  have u20 := (R u60 (R u28 (R u27 Z1422 27) 28) 60)
  have u12 := (R u60 (R u28 (R u27 Z1423 27) 28) 60)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s21820 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R Z5041 u12 12) u76 76),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1072 87),(R (R Z7787 u30 30) u94 94),(R u87 Z1072 87),(R u87 Z1072 87)⟩,Z2201,(R u112 Z3300 112)⟩,⟨⟨Z186,(R (R Z6498 u30 30) u94 94),Z186,Z186⟩,(R u87 Z1232 87),(R u112 (R u80 Z2480 80) 112),Z3677⟩,⟨⟨Z369,(R (R Z7003 u30 30) u94 94),Z369,Z369⟩,(R u49 (R u1 Z1688 1) 49),(R (R Z2679 u120 120) u124 124),(R (R Z4100 u12 12) u76 76)⟩,⟨⟨(R u80 Z753 80),(R (R Z7534 u30 30) u94 94),(R u80 Z753 80),(R u80 Z753 80)⟩,Z1969,Z2989,Z4876⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5258 u32 32),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1111,(R Z7836 u64 64),Z1111,Z1111⟩,(R u107 Z2238 107),Z3395⟩,⟨⟨(R u65 Z233 65),(R Z6710 u64 64),(R u65 Z233 65),(R u65 Z233 65)⟩,(R Z1306 u91 91),(R u113 Z2513 113),Z3763⟩,⟨⟨(R u80 Z396 80),(R (R Z7098 u30 30) u94 94),(R u80 Z396 80),(R u80 Z396 80)⟩,Z1778,(R u56 Z2748 56),Z4340⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z7603 u30 30) u94 94),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1991,(R u45 Z3108 45),(R (R Z4926 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z5730,(R u65 Z66 65),(R u65 Z66 65)⟩,(R Z1146 u94 94),(R u45 Z2311 45),Z3491⟩,⟨⟨Z292,(R (R Z6830 u30 30) u94 94),Z292,Z292⟩,(R Z1490 u30 30),(R u113 Z2549 113),Z3868⟩,⟨⟨Z505,(R (R Z7193 u30 30) u94 94),Z505,Z505⟩,Z1856,(R Z2786 u120 120),Z4692⟩,⟨⟨Z932,(R Z7677 u64 64),Z932,Z932⟩,Z2049,(R (R Z3181 u30 30) u64 64),(R (R Z4955 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z6110,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u87 Z1190 87),(R u45 Z2337 45),Z3547⟩,⟨⟨(R u87 Z336 87),(R (R Z6937 u30 30) u94 94),(R u87 Z336 87),(R u87 Z336 87)⟩,(R u27 Z1585 27),(R u113 Z2603 113),(R Z4012 u32 32)⟩,⟨⟨(R u109 Z663 109),(R (R Z7454 u30 30) u94 94),(R u109 Z663 109),(R u109 Z663 109)⟩,Z1889,(R u56 Z2856 56),(R Z4766 u78 78)⟩,⟨⟨Z1028,(R (R Z7770 u30 30) u94 94),Z1028,Z1028⟩,(R u112 Z2086 112),Z3226,(R (R (R Z5002 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5063 u32 32) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1083 87),(R (R Z7791 u30 30) u94 94),(R u87 Z1083 87),(R u87 Z1083 87)⟩,Z2205,Z3321⟩,⟨⟨(R Z191 u76 76),(R (R Z6577 u30 30) u94 94),(R Z191 u76 76),(R Z191 u76 76)⟩,Z1239,(R u49 Z2492 49),Z3684⟩,⟨⟨(R u80 Z381 80),(R (R Z7007 u30 30) u94 94),(R u80 Z381 80),(R u80 Z381 80)⟩,Z1731,(R u49 Z2694 49),(R Z4156 u78 78)⟩,⟨⟨(R u80 Z811 80),(R (R (R Z7538 u30 30) u64 64) u94 94),(R u80 Z811 80),(R u80 Z811 80)⟩,Z1975,(R Z2993 u124 124),(R (R (R (R Z4905 u12 12) u20 20) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5276 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1124,(R Z7845 u64 64),Z1124,Z1124⟩,(R u43 Z2244 43),Z3454⟩,⟨⟨Z247,Z6724,Z247,Z247⟩,Z1353,(R u113 Z2517 113),Z3823⟩,⟨⟨Z402,(R Z7117 u64 64),Z402,Z402⟩,Z1782,Z2768,(R Z4514 u32 32)⟩,⟨⟨(R Z906 u20 20),(R (R Z7652 u30 30) u94 94),(R Z906 u20 20),(R Z906 u20 20)⟩,Z1995,(R u109 Z3137 109),(R (R Z4930 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z5766 u32 32),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u87 Z1177 87),(R u109 Z2316 109),Z3500⟩,⟨⟨(R Z297 u78 78),(R (R Z6851 u30 30) u94 94),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1506,(R u113 Z2553 113),Z3876⟩,⟨⟨(R Z510 u78 78),(R (R Z7229 u30 30) u94 94),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1875,(R u87 Z2831 87),(R (R Z4736 u12 12) u76 76)⟩,⟨⟨(R (R Z959 u20 20) u23 23),(R Z7681 u64 64),(R (R Z959 u20 20) u23 23),(R (R Z959 u20 20) u23 23)⟩,(R u56 Z2055 56),Z3185,(R (R Z4959 u12 12) u76 76)⟩⟩,⟨⟨⟨Z141,Z6202,Z141,Z141⟩,(R u87 Z1195 87),(R u112 (R u109 Z2357 109) 112),Z3613⟩,⟨⟨(R u87 Z345 87),(R Z6958 u64 64),(R u87 Z345 87),(R u87 Z345 87)⟩,Z1602,(R u113 Z2613 113),Z4048⟩,⟨⟨(R Z693 u16 16),(R (R Z7458 u30 30) u94 94),(R Z693 u16 16),(R Z693 u16 16)⟩,(R u109 Z1924 109),(R (R u56 Z2865 56) u64 64),(R (R Z4789 u20 20) u32 32)⟩,⟨⟨(R Z1037 u92 92),(R (R Z7774 u30 30) u94 94),(R Z1037 u92 92),(R Z1037 u92 92)⟩,(R Z2098 u120 120),(R Z3237 u59 59),(R (R Z5011 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z5087 u20 20) u78 78),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1096,(R (R (R Z7796 u30 30) u64 64) u94 94),Z1096,Z1096⟩,(R (R u43 Z2225 43) u59 59),Z3328⟩,⟨⟨(R u1 Z200 1),(R (R Z6590 u30 30) u94 94),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1279 u26 26),(R u49 Z2505 49),Z3710⟩,⟨⟨(R u80 Z388 80),(R Z7021 u64 64),(R u80 Z388 80),(R u80 Z388 80)⟩,Z1756,(R u113 Z2714 113),(R Z4184 u78 78)⟩,⟨⟨(R u80 (R (R Z824 u76 76) u78 78) 80),Z7576,(R u80 (R (R Z824 u76 76) u78 78) 80),(R u80 (R (R Z824 u76 76) u78 78) 80)⟩,Z1982,Z2997,(R (R (R (R Z4911 u12 12) u32 32) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R Z5380 u20 20) u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1131,(R Z7851 u64 64),Z1131,Z1131⟩,(R u107 Z2270 107),Z3460⟩,⟨⟨Z263,(R Z6747 u64 64),Z263,Z263⟩,(R Z1358 u94 94),(R u113 Z2521 113),Z3830⟩,⟨⟨(R u65 Z437 65),(R (R Z7139 u30 30) u94 94),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u107 Z1818 107),Z2778,(R Z4568 u32 32)⟩,⟨⟨Z922,(R (R Z7656 u30 30) u94 94),Z922,Z922⟩,Z2020,(R u109 Z3145 109),(R (R (R Z4937 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R Z5778 u32 32),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u87 Z1182 87),(R u109 Z2324 109),Z3519⟩,⟨⟨Z309,(R (R (R Z6855 u30 30) u64 64) u94 94),Z309,Z309⟩,(R Z1513 u94 94),(R u113 Z2557 113),Z3881⟩,⟨⟨(R u107 Z556 107),(R (R Z7260 u30 30) u94 94),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1879,(R u56 Z2841 56),(R (R Z4742 u12 12) u76 76)⟩,⟨⟨(R Z986 u91 91),(R Z7686 u64 64),(R Z986 u91 91),(R Z986 u91 91)⟩,(R u56 Z2065 56),Z3198,(R (R (R Z4980 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R (R Z165 u12 12) u20 20),(R (R Z6314 u30 30) u94 94),(R (R Z165 u12 12) u20 20),(R (R Z165 u12 12) u20 20)⟩,(R u87 Z1199 87),(R u109 Z2363 109),Z3635⟩,⟨⟨Z354,Z6976,Z354,Z354⟩,(R u87 Z1613 87),Z2628,(R (R (R Z4070 u12 12) u26 26) u76 76)⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z7475,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,Z1943,(R u113 Z2928 113),(R Z4836 u26 26)⟩,⟨⟨Z1042,(R (R Z7778 u30 30) u94 94),Z1042,Z1042⟩,(R u109 (R u107 Z2140 107) 109),Z3248,(R (R (R Z5015 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5138 u32 32) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1102,(R Z7826 u64 64),Z1102,Z1102⟩,(R u107 Z2230 107),Z3357⟩,⟨⟨(R u65 Z226 65),Z6666,(R u65 Z226 65),(R u65 Z226 65)⟩,(R Z1301 u91 91),(R u113 Z2509 113),Z3733⟩,⟨⟨Z392,(R Z7033 u64 64),Z392,Z392⟩,Z1772,(R u113 Z2725 113),(R Z4318 u26 26)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z7599 u30 30) u94 94),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1987,(R (R Z3047 u91 91) u124 124),(R (R (R Z4920 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5611 u26 26) u32 32),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1140,(R u45 Z2301 45),Z3465⟩,⟨⟨Z283,(R (R Z6797 u30 30) u94 94),Z283,Z283⟩,(R u28 (R u27 Z1365 27) 28),(R u49 Z2528 49),Z3860⟩,⟨⟨(R u65 Z449 65),(R (R Z7143 u30 30) u94 94),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1837,(R Z2782 u120 120),Z4616⟩,⟨⟨Z927,Z7673,Z927,Z927⟩,(R Z2044 u111 111),Z3153,(R (R (R Z4946 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z5986,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1186 87),(R (R u109 Z2328 109) u111 111),Z3525⟩,⟨⟨Z330,(R Z6900 u64 64),Z330,Z330⟩,(R Z1517 u94 94),(R u49 Z2576 49),Z3885⟩,⟨⟨(R u45 Z634 45),(R (R Z7414 u30 30) u94 94),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1885,(R u56 Z2847 56),(R (R Z4749 u12 12) u76 76)⟩,⟨⟨Z1021,(R (R Z7700 u30 30) u94 94),Z1021,Z1021⟩,Z2079,(R Z3207 u94 94),(R (R (R Z4984 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨Z174,(R (R Z6414 u30 30) u94 94),Z174,Z174⟩,(R (R (R Z1222 u20 20) u23 23) u32 32),(R u112 (R u80 Z2474 80) 112),Z3653⟩,⟨⟨Z360,Z6988,Z360,Z360⟩,(R u80 Z1659 80),(R (R Z2675 u120 120) u124 124),(R (R (R Z4084 u12 12) u32 32) u76 76)⟩,⟨⟨(R Z748 u16 16),(R (R Z7513 u30 30) u94 94),(R Z748 u16 16),(R Z748 u16 16)⟩,Z1964,Z2946,(R Z4860 u32 32)⟩,⟨⟨Z1067,(R (R Z7783 u30 30) u94 94),Z1067,Z1067⟩,Z2175,(R Z3262 u111 111),(R (R Z5028 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z5045 u12 12) u76 76),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z1076,(R (R Z7788 u30 30) u94 94),Z1076,Z1076⟩,Z2202,(R u112 Z3306 112)⟩,⟨⟨(R Z188 u76 76),Z6522,(R Z188 u76 76),(R Z188 u76 76)⟩,(R u87 Z1233 87),(R u112 (R u80 Z2481 80) 112),Z3679⟩,⟨⟨Z372,(R (R Z7004 u30 30) u94 94),Z372,Z372⟩,(R u113 (R u65 Z1714 65) 113),(R (R Z2680 u120 120) u124 124),(R (R Z4116 u12 12) u76 76)⟩,⟨⟨(R u80 Z755 80),(R (R Z7535 u30 30) u94 94),(R u80 Z755 80),(R u80 Z755 80)⟩,Z1970,Z2990,Z4881⟩⟩,⟨⟨⟨Z35,(R Z5270 u32 32),Z35,Z35⟩,⟨Z1114,Z7837,Z1114,Z1114⟩,(R u107 Z2239 107),Z3417⟩,⟨⟨(R u65 Z237 65),Z6713,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1341,(R u113 Z2514 113),Z3767⟩,⟨⟨(R u80 Z397 80),(R (R Z7109 u30 30) u94 94),(R u80 Z397 80),(R u80 Z397 80)⟩,Z1779,(R u56 Z2749 56),Z4364⟩,⟨⟨Z883,(R (R (R Z7604 u30 30) u64 64) u94 94),Z883,Z883⟩,Z1992,(R u45 Z3115 45),(R (R (R Z4927 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5754 u32 32),(R u65 Z67 65),(R u65 Z67 65)⟩,(R Z1147 u94 94),(R u45 Z2312 45),Z3495⟩,⟨⟨(R Z294 u78 78),(R (R Z6848 u30 30) u94 94),(R Z294 u78 78),(R Z294 u78 78)⟩,(R Z1491 u30 30),(R u113 Z2550 113),Z3873⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z7195,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1858,Z2787,(R (R (R Z4733 u12 12) u76 76) u78 78)⟩,⟨⟨Z933,Z7678,Z933,Z933⟩,Z2050,(R (R Z3182 u30 30) u64 64),(R (R (R Z4956 u12 12) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z6134 u30 30) u94 94),(R u65 Z128 65),(R u65 Z128 65)⟩,(R u87 Z1191 87),(R u45 Z2338 45),Z3557⟩,⟨⟨(R u87 Z340 87),Z6939,(R u87 Z340 87),(R u87 Z340 87)⟩,Z1588,(R u113 Z2604 113),Z4016⟩,⟨⟨(R u109 Z664 109),(R (R Z7455 u30 30) u94 94),(R u109 Z664 109),(R u109 Z664 109)⟩,Z1890,(R u56 Z2859 56),Z4773⟩,⟨⟨Z1031,(R (R Z7771 u30 30) u94 94),Z1031,Z1031⟩,Z2088,(R (R Z3232 u59 59) u64 64),(R (R Z5004 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5072 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u87 Z1084 87),(R (R Z7792 u30 30) u94 94),(R u87 Z1084 87),(R u87 Z1084 87)⟩,Z2206,Z3322⟩,⟨⟨(R Z192 u76 76),(R (R Z6578 u30 30) u94 94),(R Z192 u76 76),(R Z192 u76 76)⟩,(R Z1253 u120 120),(R u49 Z2495 49),Z3688⟩,⟨⟨Z383,(R (R (R Z7008 u30 30) u64 64) u94 94),Z383,Z383⟩,Z1742,(R u113 Z2708 113),(R Z4160 u78 78)⟩,⟨⟨(R u112 (R u80 Z812 80) 112),(R Z7551 u64 64),(R u112 (R u80 Z812 80) 112),(R u112 (R u80 Z812 80) 112)⟩,Z1976,(R Z2994 u124 124),(R (R (R Z4906 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z5290,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1125,(R Z7847 u64 64),Z1125,Z1125⟩,(R u60 (R u43 Z2245 43) 60),Z3455⟩,⟨⟨Z250,(R Z6730 u64 64),Z250,Z250⟩,(R (R Z1354 u92 92) u94 94),(R u113 Z2518 113),Z3826⟩,⟨⟨Z406,Z7122,Z406,Z406⟩,Z1784,Z2769,(R Z4556 u32 32)⟩,⟨⟨(R (R Z907 u20 20) u26 26),(R (R Z7653 u30 30) u94 94),(R (R Z907 u20 20) u26 26),(R (R Z907 u20 20) u26 26)⟩,Z2006,(R u109 Z3139 109),(R (R Z4931 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z5768 u32 32),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u87 Z1178 87),(R u109 Z2317 109),Z3501⟩,⟨⟨(R Z298 u78 78),(R (R Z6852 u30 30) u94 94),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1507,(R u113 Z2554 113),Z3878⟩,⟨⟨(R (R Z511 u76 76) u78 78),Z7234,(R (R Z511 u76 76) u78 78),(R (R Z511 u76 76) u78 78)⟩,Z1876,(R u87 Z2832 87),(R (R (R Z4738 u12 12) u26 26) u76 76)⟩,⟨⟨(R u87 Z968 87),Z7682,(R u87 Z968 87),(R u87 Z968 87)⟩,Z2056,Z3186,(R (R Z4960 u12 12) u76 76)⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),(R Z6230 u64 64),(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,(R u87 Z1196 87),(R u112 (R u109 Z2358 109) 112),Z3620⟩,⟨⟨(R u87 Z346 87),(R (R Z6962 u30 30) u94 94),(R u87 Z346 87),(R u87 Z346 87)⟩,(R u87 Z1606 87),(R u113 Z2614 113),(R (R (R Z4052 u12 12) u76 76) u78 78)⟩,⟨⟨(R (R Z694 u16 16) u30 30),(R (R Z7459 u30 30) u94 94),(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,(R u109 Z1925 109),(R u49 Z2902 49),(R Z4792 u20 20)⟩,⟨⟨Z1038,(R (R (R Z7775 u30 30) u64 64) u94 94),Z1038,Z1038⟩,(R u45 (R u43 Z2103 43) 45),Z3239,(R (R (R Z5012 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5091 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1098,Z7797,Z1098,Z1098⟩,(R u107 Z2226 107),Z3351⟩,⟨⟨(R u1 Z206 1),(R (R Z6594 u30 30) u94 94),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1286,(R u113 Z2506 113),Z3713⟩,⟨⟨Z389,Z7023,Z389,Z389⟩,Z1768,(R u113 Z2718 113),Z4194⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z7579 u30 30) u94 94),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1984,(R Z2998 u124 124),(R (R (R Z4913 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5384 u20 20),(R u1 Z43 1),(R u1 Z43 1)⟩,Z1133,(R u112 (R u107 Z2273 107) 112),Z3462⟩,⟨⟨Z267,(R (R Z6755 u30 30) u94 94),Z267,Z267⟩,(R (R Z1359 u92 92) u94 94),Z2522,Z3854⟩,⟨⟨(R u65 Z440 65),(R (R Z7140 u30 30) u94 94),(R u65 Z440 65),(R u65 Z440 65)⟩,(R u107 Z1819 107),Z2779,(R Z4584 u32 32)⟩,⟨⟨Z923,(R (R Z7657 u30 30) u94 94),Z923,Z923⟩,Z2021,(R u109 Z3147 109),(R (R (R (R Z4939 u12 12) u20 20) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z5789,(R u1 Z100 1),(R u1 Z100 1)⟩,(R u87 Z1183 87),(R u109 Z2325 109),Z3521⟩,⟨⟨(R Z321 u23 23),Z6889,(R Z321 u23 23),(R Z321 u23 23)⟩,(R Z1514 u94 94),(R u113 Z2558 113),Z3882⟩,⟨⟨(R (R Z559 u76 76) u91 91),(R (R Z7261 u30 30) u94 94),(R (R Z559 u76 76) u91 91),(R (R Z559 u76 76) u91 91)⟩,Z1882,(R u56 Z2843 56),(R (R Z4743 u12 12) u76 76)⟩,⟨⟨Z1016,(R Z7687 u64 64),Z1016,Z1016⟩,(R u56 Z2068 56),Z3201,(R (R (R (R Z4981 u12 12) u26 26) u32 32) u76 76)⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z6318,(R (R Z166 u12 12) u20 20),(R (R Z166 u12 12) u20 20)⟩,(R u87 Z1200 87),(R u45 (R u43 Z2393 43) 45),Z3637⟩,⟨⟨Z356,Z6978,Z356,Z356⟩,Z1614,(R u60 (R u56 Z2645 56) 60),(R (R (R Z4072 u12 12) u26 26) u76 76)⟩,⟨⟨Z724,(R (R Z7492 u30 30) u94 94),Z724,Z724⟩,Z1955,(R u113 Z2934 113),Z4851⟩,⟨⟨(R Z1063 u23 23),(R (R Z7779 u30 30) u94 94),(R Z1063 u23 23),(R Z1063 u23 23)⟩,(R u109 (R u107 Z2141 107) 109),(R Z3258 u111 111),(R (R (R Z5019 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5140 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1105,Z7833,Z1105,Z1105⟩,(R u107 Z2232 107),Z3359⟩,⟨⟨(R u65 Z227 65),Z6682,(R u65 Z227 65),(R u65 Z227 65)⟩,(R Z1302 u91 91),(R u113 Z2510 113),Z3735⟩,⟨⟨(R u80 Z393 80),(R (R Z7073 u30 30) u94 94),(R u80 Z393 80),(R u80 Z393 80)⟩,Z1774,(R u113 Z2726 113),Z4326⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z7600 u30 30) u94 94),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1988,(R u60 (R u28 Z3067 28) 60),(R (R (R Z4921 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5615 u26 26) u32 32),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1142 u94 94),(R u45 Z2306 45),Z3467⟩,⟨⟨Z285,(R (R Z6809 u30 30) u94 94),Z285,Z285⟩,(R u27 Z1371 27),(R u49 Z2529 49),Z3861⟩,⟨⟨Z459,(R (R (R Z7144 u30 30) u64 64) u94 94),Z459,Z459⟩,Z1849,(R Z2783 u120 120),Z4628⟩,⟨⟨Z929,Z7674,Z929,Z929⟩,(R Z2046 u111 111),Z3158,(R (R (R Z4950 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R (R Z5994 u30 30) u94 94),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u87 Z1187 87),(R u45 Z2334 45),Z3528⟩,⟨⟨(R u87 Z332 87),Z6902,(R u87 Z332 87),(R u87 Z332 87)⟩,Z1518,(R u49 Z2579 49),Z3886⟩,⟨⟨(R u109 Z657 109),(R (R Z7425 u30 30) u94 94),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1886,(R u56 Z2850 56),(R (R Z4750 u12 12) u76 76)⟩,⟨⟨Z1022,(R (R Z7701 u30 30) u94 94),Z1022,Z1022⟩,(R u112 Z2080 112),(R Z3208 u94 94),(R (R (R Z4985 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨Z177,Z6450,Z177,Z177⟩,(R u87 Z1228 87),(R u112 (R u80 Z2476 80) 112),Z3671⟩,⟨⟨Z363,(R Z6991 u64 64),Z363,Z363⟩,(R u80 Z1661 80),(R (R Z2676 u120 120) u124 124),(R (R Z4088 u12 12) u76 76)⟩,⟨⟨(R Z749 u16 16),(R (R Z7531 u30 30) u94 94),(R Z749 u16 16),(R Z749 u16 16)⟩,Z1965,(R u60 Z2958 60),(R Z4861 u32 32)⟩,⟨⟨(R Z1068 u23 23),(R (R Z7784 u30 30) u94 94),(R Z1068 u23 23),(R Z1068 u23 23)⟩,Z2176,(R Z3263 u111 111),(R (R Z5030 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5046 u12 12) u76 76),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1077,(R (R Z7789 u30 30) u94 94),Z1077,Z1077⟩,Z2203,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R Z189 u76 76),(R (R Z6570 u30 30) u94 94),(R Z189 u76 76),(R Z189 u76 76)⟩,(R u87 Z1235 87),(R u112 (R Z2482 u111 111) 112),Z3680⟩,⟨⟨(R Z377 u16 16),(R (R Z7005 u30 30) u94 94),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u113 (R u65 Z1720 65) 113),Z2681,(R (R Z4120 u12 12) u76 76)⟩,⟨⟨(R u80 Z758 80),(R (R Z7536 u30 30) u94 94),(R u80 Z758 80),(R u80 Z758 80)⟩,Z1972,Z2991,Z4903⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5271 u32 32),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1121 u30 30),(R Z7841 u64 64),(R Z1121 u30 30),(R Z1121 u30 30)⟩,(R u107 Z2240 107),Z3451⟩,⟨⟨(R u65 Z239 65),Z6719,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1342,(R u113 Z2515 113),Z3769⟩,⟨⟨Z398,Z7112,Z398,Z398⟩,Z1780,(R u56 Z2750 56),(R Z4426 u26 26)⟩,⟨⟨(R (R Z904 u20 20) u26 26),(R (R Z7634 u30 30) u94 94),(R (R Z904 u20 20) u26 26),(R (R Z904 u20 20) u26 26)⟩,Z1993,(R u45 Z3121 45),(R (R Z4928 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z5759 u32 32),(R u65 Z68 65),(R u65 Z68 65)⟩,(R u87 Z1175 87),(R u109 Z2314 109),Z3496⟩,⟨⟨(R Z295 u78 78),(R (R Z6849 u30 30) u94 94),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1503,(R u113 Z2551 113),Z3874⟩,⟨⟨(R (R Z507 u76 76) u78 78),(R (R Z7206 u30 30) u94 94),(R (R Z507 u76 76) u78 78),(R (R Z507 u76 76) u78 78)⟩,Z1862,(R u56 Z2795 56),(R (R Z4734 u12 12) u76 76)⟩,⟨⟨Z934,Z7679,Z934,Z934⟩,(R u56 Z2052 56),(R Z3183 u30 30),(R (R Z4957 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z6178,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u87 Z1192 87),(R u45 Z2339 45),Z3559⟩,⟨⟨(R u87 Z342 87),Z6947,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u27 Z1591 27),(R u113 Z2605 113),Z4020⟩,⟨⟨(R Z665 u78 78),(R (R Z7456 u30 30) u94 94),(R Z665 u78 78),(R Z665 u78 78)⟩,(R u45 Z1892 45),(R (R u56 Z2861 56) u64 64),Z4782⟩,⟨⟨Z1034,(R (R Z7772 u30 30) u94 94),Z1034,Z1034⟩,(R u112 Z2090 112),(R (R Z3234 u59 59) u64 64),(R (R Z5006 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5079 u20 20) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1093,(R (R (R Z7793 u30 30) u64 64) u94 94),Z1093,Z1093⟩,(R u43 Z2216 43),Z3324⟩,⟨⟨(R Z193 u76 76),(R (R Z6582 u30 30) u94 94),(R Z193 u76 76),(R Z193 u76 76)⟩,Z1254,(R u49 Z2499 49),Z3707⟩,⟨⟨(R u80 Z384 80),Z7012,(R u80 Z384 80),(R u80 Z384 80)⟩,Z1754,(R u113 Z2712 113),(R Z4166 u78 78)⟩,⟨⟨(R u112 (R u80 Z813 80) 112),(R (R Z7569 u30 30) u94 94),(R u112 (R u80 Z813 80) 112),(R u112 (R u80 Z813 80) 112)⟩,Z1979,(R Z2995 u124 124),(R (R (R (R Z4908 u12 12) u26 26) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5374 u20 20) u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1127,(R Z7848 u64 64),Z1127,Z1127⟩,(R u60 (R u43 Z2250 43) 60),Z3456⟩,⟨⟨Z261,Z6736,Z261,Z261⟩,(R (R Z1355 u92 92) u94 94),(R u113 Z2519 113),Z3827⟩,⟨⟨(R u1 Z414 1),(R (R Z7137 u30 30) u94 94),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u43 Z1789 43),Z2770,(R Z4558 u32 32)⟩,⟨⟨Z920,(R (R Z7654 u30 30) u94 94),Z920,Z920⟩,Z2017,(R u109 Z3141 109),(R (R Z4935 u12 12) u76 76)⟩⟩,⟨⟨⟨Z88,(R Z5772 u32 32),Z88,Z88⟩,(R u87 Z1180 87),(R u109 Z2322 109),Z3505⟩,⟨⟨(R Z299 u78 78),(R (R Z6853 u30 30) u94 94),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1509,(R u113 Z2555 113),Z3879⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z7258 u30 30) u94 94),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,Z1877,(R u87 Z2833 87),(R (R Z4740 u12 12) u76 76)⟩,⟨⟨(R u87 Z969 87),Z7683,(R u87 Z969 87),(R u87 Z969 87)⟩,(R u56 Z2059 56),Z3189,(R (R Z4964 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z163 u12 12),Z6294,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u87 Z1197 87),(R u109 Z2360 109),Z3632⟩,⟨⟨Z348,(R Z6970 u64 64),Z348,Z348⟩,(R u87 Z1607 87),(R u113 Z2617 113),(R (R Z4056 u12 12) u76 76)⟩,⟨⟨(R (R Z695 u16 16) u30 30),(R (R (R Z7460 u30 30) u64 64) u94 94),(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,(R u109 Z1931 109),(R u113 Z2921 113),Z4802⟩,⟨⟨(R Z1040 u92 92),(R (R Z7776 u30 30) u94 94),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u109 (R u107 Z2129 107) 109),Z3242,(R (R (R Z5013 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R (R (R Z5117 u26 26) u32 32) u78 78),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1099,(R Z7817 u64 64),Z1099,Z1099⟩,(R u107 Z2228 107),Z3352⟩,⟨⟨(R u65 Z221 65),(R (R (R Z6598 u30 30) u64 64) u94 94),(R u65 Z221 65),(R u65 Z221 65)⟩,Z1287,(R u113 Z2507 113),Z3716⟩,⟨⟨(R u80 Z390 80),Z7027,(R u80 Z390 80),(R u80 Z390 80)⟩,Z1770,(R u113 Z2719 113),(R Z4270 u20 20)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z7597 u30 30) u94 94),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1985,(R u107 Z3037 107),(R (R (R Z4915 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z5456,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1134,(R u45 Z2299 45),Z3463⟩,⟨⟨Z276,(R (R Z6784 u30 30) u94 94),Z276,Z276⟩,(R u28 (R u27 Z1361 27) 28),(R u49 Z2525 49),Z3858⟩,⟨⟨(R u65 Z443 65),(R (R Z7141 u30 30) u94 94),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u107 Z1828 107),Z2780,(R Z4586 u32 32)⟩,⟨⟨Z924,(R (R Z7658 u30 30) u94 94),Z924,Z924⟩,Z2023,(R u109 Z3150 109),(R (R (R (R Z4942 u12 12) u20 20) u32 32) u76 76)⟩⟩,⟨⟨⟨(R u65 Z115 65),Z5962,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u87 Z1184 87),(R u109 Z2326 109),Z3522⟩,⟨⟨(R Z323 u23 23),(R (R Z6892 u30 30) u94 94),(R Z323 u23 23),(R Z323 u23 23)⟩,(R Z1515 u94 94),Z2574,Z3883⟩,⟨⟨(R u45 Z622 45),(R Z7286 u64 64),(R u45 Z622 45),(R u45 Z622 45)⟩,Z1883,(R u56 Z2844 56),(R (R Z4744 u12 12) u76 76)⟩,⟨⟨Z1018,(R (R Z7697 u30 30) u94 94),Z1018,Z1018⟩,Z2076,Z3205,(R (R (R Z4982 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R (R Z167 u12 12) u20 20),Z6354,(R (R Z167 u12 12) u20 20),(R (R Z167 u12 12) u20 20)⟩,Z1201,(R u45 (R u43 Z2394 43) 45),Z3639⟩,⟨⟨Z357,(R Z6981 u64 64),Z357,Z357⟩,(R u87 Z1618 87),Z2664,(R (R Z4080 u12 12) u76 76)⟩,⟨⟨(R Z746 u16 16),(R (R Z7503 u30 30) u94 94),(R Z746 u16 16),(R Z746 u16 16)⟩,Z1956,(R u113 Z2937 113),Z4857⟩,⟨⟨(R Z1064 u23 23),(R (R (R Z7781 u30 30) u64 64) u94 94),(R Z1064 u23 23),(R Z1064 u23 23)⟩,Z2155,(R Z3260 u111 111),(R (R (R Z5020 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5150 u32 32) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1107,Z7834,Z1107,Z1107⟩,(R u107 Z2233 107),Z3382⟩,⟨⟨(R u65 Z231 65),Z6694,(R u65 Z231 65),(R u65 Z231 65)⟩,(R Z1304 u91 91),(R u113 Z2511 113),Z3739⟩,⟨⟨(R u80 Z394 80),(R (R Z7086 u30 30) u94 94),(R u80 Z394 80),(R u80 Z394 80)⟩,Z1775,Z2731,Z4334⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z7601 u30 30) u94 94),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1989,(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R Z4922 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5636 u26 26),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1143 u94 94),(R u45 Z2309 45),Z3488⟩,⟨⟨Z286,(R (R Z6820 u30 30) u94 94),Z286,Z286⟩,Z1466,(R u49 Z2530 49),Z3862⟩,⟨⟨(R (R Z485 u12 12) u26 26),Z7146,(R (R Z485 u12 12) u26 26),(R (R Z485 u12 12) u26 26)⟩,Z1850,(R Z2784 u120 120),Z4644⟩,⟨⟨Z930,Z7675,Z930,Z930⟩,(R Z2047 u111 111),(R Z3179 u64 64),(R (R (R Z4951 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z6054,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1188 87),(R u45 Z2335 45),Z3545⟩,⟨⟨Z333,(R (R Z6908 u30 30) u94 94),Z333,Z333⟩,Z1572,(R u49 Z2588 49),(R (R Z3976 u12 12) u76 76)⟩,⟨⟨(R u109 Z659 109),(R (R Z7435 u30 30) u94 94),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1887,(R u56 Z2852 56),(R (R Z4755 u26 26) u78 78)⟩,⟨⟨Z1025,(R (R (R Z7704 u30 30) u64 64) u94 94),Z1025,Z1025⟩,Z2082,(R Z3209 u94 94),(R (R (R Z4989 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨Z179,(R (R Z6458 u30 30) u94 94),Z179,Z179⟩,(R u87 Z1229 87),(R u112 (R u80 Z2477 80) 112),Z3672⟩,⟨⟨Z365,(R (R Z7001 u30 30) u94 94),Z365,Z365⟩,(R u80 Z1671 80),(R Z2677 u120 120),(R (R Z4092 u12 12) u76 76)⟩,⟨⟨Z750,(R (R Z7532 u30 30) u94 94),Z750,Z750⟩,Z1966,Z2979,Z4868⟩,⟨⟨(R u87 Z1070 87),(R (R Z7785 u30 30) u94 94),(R u87 Z1070 87),(R u87 Z1070 87)⟩,Z2177,(R u112 Z3293 112),(R (R Z5034 u12 12) u76 76)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5056 u12 12) u76 76),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1082 87),(R (R (R Z7790 u30 30) u64 64) u94 94),(R u87 Z1082 87),(R u87 Z1082 87)⟩,Z2204,Z3319⟩,⟨⟨Z190,(R (R Z6574 u30 30) u94 94),Z190,Z190⟩,Z1238,(R u49 Z2490 49),Z3683⟩,⟨⟨Z380,(R (R Z7006 u30 30) u94 94),Z380,Z380⟩,(R u113 (R u65 Z1723 65) 113),(R u49 Z2688 49),(R Z4130 u78 78)⟩,⟨⟨(R Z776 u111 111),(R (R Z7537 u30 30) u94 94),(R Z776 u111 111),(R Z776 u111 111)⟩,Z1973,Z2992,(R (R (R Z4904 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5275 u32 32),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1122,Z7843,Z1122,Z1122⟩,(R (R u107 Z2241 107) u111 111),Z3452⟩,⟨⟨Z244,(R (R Z6722 u30 30) u94 94),Z244,Z244⟩,Z1343,(R u113 Z2516 113),Z3774⟩,⟨⟨(R u80 Z399 80),Z7114,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1781,Z2754,(R Z4428 u26 26)⟩,⟨⟨(R (R Z905 u20 20) u26 26),Z7635,(R (R Z905 u20 20) u26 26),(R (R Z905 u20 20) u26 26)⟩,Z1994,(R u109 Z3134 109),(R (R Z4929 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5761 u32 32),(R u65 Z69 65),(R u65 Z69 65)⟩,(R u87 Z1176 87),(R u109 Z2315 109),Z3498⟩,⟨⟨Z296,(R (R Z6850 u30 30) u94 94),Z296,Z296⟩,Z1504,(R u113 Z2552 113),Z3875⟩,⟨⟨(R (R Z508 u76 76) u78 78),(R (R Z7218 u30 30) u94 94),(R (R Z508 u76 76) u78 78),(R (R Z508 u76 76) u78 78)⟩,Z1867,(R u87 Z2828 87),(R (R (R Z4735 u12 12) u20 20) u76 76)⟩,⟨⟨Z936,Z7680,Z936,Z936⟩,Z2053,(R (R Z3184 u30 30) u64 64),(R (R Z4958 u12 12) u76 76)⟩⟩,⟨⟨⟨Z139,(R (R Z6198 u30 30) u94 94),Z139,Z139⟩,(R u87 Z1193 87),(R u112 (R u109 Z2356 109) 112),Z3589⟩,⟨⟨(R u87 Z343 87),(R (R Z6950 u30 30) u94 94),(R u87 Z343 87),(R u87 Z343 87)⟩,(R u87 Z1600 87),(R u113 Z2612 113),Z4044⟩,⟨⟨(R (R Z692 u16 16) u30 30),(R (R Z7457 u30 30) u94 94),(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,(R u109 Z1918 109),(R (R u56 Z2864 56) u64 64),Z4783⟩,⟨⟨(R Z1036 u92 92),(R (R Z7773 u30 30) u94 94),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u112 Z2093 112),(R (R Z3236 u59 59) u64 64),(R (R Z5010 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5081 u20 20) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1095,(R (R (R Z7795 u30 30) u64 64) u94 94),Z1095,Z1095⟩,(R u43 Z2223 43),Z3325⟩,⟨⟨(R u1 Z195 1),(R (R Z6586 u30 30) u94 94),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1273,(R u49 Z2502 49),Z3708⟩,⟨⟨(R u80 Z387 80),Z7018,(R u80 Z387 80),(R u80 Z387 80)⟩,Z1755,(R u113 Z2713 113),(R Z4168 u78 78)⟩,⟨⟨(R u112 (R u80 Z823 80) 112),Z7573,(R u112 (R u80 Z823 80) 112),(R u112 (R u80 Z823 80) 112)⟩,Z1981,(R Z2996 u124 124),(R (R (R Z4910 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5376 u20 20) u32 32),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1128,(R Z7850 u64 64),Z1128,Z1128⟩,(R u112 (R u107 Z2269 107) 112),Z3458⟩,⟨⟨Z262,(R (R Z6739 u30 30) u94 94),Z262,Z262⟩,(R (R Z1356 u92 92) u94 94),(R u113 Z2520 113),Z3829⟩,⟨⟨(R u65 Z434 65),(R (R Z7138 u30 30) u94 94),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u107 Z1815 107),Z2777,(R Z4560 u32 32)⟩,⟨⟨Z921,(R (R Z7655 u30 30) u94 94),Z921,Z921⟩,Z2018,(R u109 Z3143 109),(R (R Z4936 u12 12) u76 76)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z5773 u32 32),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u87 Z1181 87),(R u109 Z2323 109),Z3517⟩,⟨⟨Z300,(R (R Z6854 u30 30) u94 94),Z300,Z300⟩,Z1510,(R u113 Z2556 113),Z3880⟩,⟨⟨(R u107 Z551 107),(R (R Z7259 u30 30) u94 94),(R u107 Z551 107),(R u107 Z551 107)⟩,Z1878,(R Z2834 u120 120),(R (R (R Z4741 u12 12) u32 32) u76 76)⟩,⟨⟨(R u87 Z981 87),(R Z7684 u64 64),(R u87 Z981 87),(R u87 Z981 87)⟩,(R u56 Z2061 56),Z3195,(R (R Z4965 u12 12) u76 76)⟩⟩,⟨⟨⟨(R Z164 u20 20),Z6306,(R Z164 u20 20),(R Z164 u20 20)⟩,(R u87 Z1198 87),(R u109 Z2361 109),Z3633⟩,⟨⟨Z353,(R (R Z6973 u30 30) u94 94),Z353,Z353⟩,(R u87 Z1612 87),Z2626,(R (R (R Z4060 u12 12) u20 20) u76 76)⟩,⟨⟨(R Z696 u30 30),Z7468,(R Z696 u30 30),(R Z696 u30 30)⟩,Z1939,(R u113 Z2924 113),(R Z4830 u26 26)⟩,⟨⟨(R Z1041 u92 92),(R (R Z7777 u30 30) u94 94),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u109 (R u107 Z2139 107) 109),Z3246,(R (R (R Z5014 u12 12) u32 32) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R (R Z5119 u26 26) u78 78),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1101,Z7819,Z1101,Z1101⟩,(R u107 Z2229 107),Z3353⟩,⟨⟨(R u65 Z225 65),(R Z6650 u64 64),(R u65 Z225 65),(R u65 Z225 65)⟩,Z1299,(R u113 Z2508 113),Z3719⟩,⟨⟨Z391,(R Z7030 u64 64),Z391,Z391⟩,Z1771,(R u113 Z2720 113),(R Z4272 u20 20)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R (R Z7598 u30 30) u94 94),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1986,(R u107 Z3042 107),(R (R (R Z4919 u12 12) u76 76) u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5610 u26 26) u32 32),(R u1 Z45 1),(R u1 Z45 1)⟩,Z1137,(R u45 Z2300 45),Z3464⟩,⟨⟨Z277,Z6786,Z277,Z277⟩,(R u28 (R u27 Z1362 27) 28),(R u49 Z2526 49),Z3859⟩,⟨⟨(R u65 Z446 65),(R (R Z7142 u30 30) u94 94),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1833,(R Z2781 u120 120),Z4592⟩,⟨⟨Z926,(R (R (R Z7659 u30 30) u64 64) u94 94),Z926,Z926⟩,(R Z2043 u111 111),(R u109 Z3151 109),(R (R (R Z4943 u12 12) u20 20) u76 76)⟩⟩,⟨⟨⟨(R u65 Z116 65),Z5974,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u87 Z1185 87),(R u109 Z2327 109),Z3524⟩,⟨⟨(R u87 Z329 87),Z6895,(R u87 Z329 87),(R u87 Z329 87)⟩,(R Z1516 u94 94),Z2575,Z3884⟩,⟨⟨(R u45 Z628 45),(R (R Z7402 u30 30) u94 94),(R u45 Z628 45),(R u45 Z628 45)⟩,Z1884,(R u56 Z2846 56),(R (R Z4745 u12 12) u76 76)⟩,⟨⟨Z1019,(R (R Z7698 u30 30) u94 94),Z1019,Z1019⟩,(R u112 Z2077 112),(R Z3206 u94 94),(R (R (R Z4983 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨Z173,(R (R Z6366 u30 30) u94 94),Z173,Z173⟩,(R u56 Z1217 56),(R u45 (R u43 Z2395 43) 45),Z3641⟩,⟨⟨Z359,(R (R Z6983 u30 30) u94 94),Z359,Z359⟩,(R Z1621 u91 91),Z2670,(R (R (R Z4082 u12 12) u32 32) u76 76)⟩,⟨⟨(R Z747 u16 16),Z7508,(R Z747 u16 16),(R Z747 u16 16)⟩,Z1962,Z2942,Z4858⟩,⟨⟨(R Z1065 u23 23),(R (R Z7782 u30 30) u94 94),(R Z1065 u23 23),(R Z1065 u23 23)⟩,Z2173,(R Z3261 u111 111),(R (R Z5022 u12 12) u76 76)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5170 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1108,Z7835,Z1108,Z1108⟩,(R u107 Z2234 107),Z3388⟩,⟨⟨(R u65 Z232 65),(R Z6698 u64 64),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1305,(R u113 Z2512 113),Z3756⟩,⟨⟨Z395,(R Z7094 u64 64),Z395,Z395⟩,Z1776,Z2734,Z4338⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z7602 u30 30) u94 94),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1990,Z3105,(R (R (R Z4924 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5716 u32 32),(R u65 Z65 65),(R u65 Z65 65)⟩,(R Z1145 u94 94),(R u45 Z2310 45),Z3489⟩,⟨⟨Z289,(R Z6828 u64 64),Z289,Z289⟩,Z1477,(R u49 Z2532 49),Z3866⟩,⟨⟨Z495,(R Z7172 u64 64),Z495,Z495⟩,Z1853,Z2785,Z4688⟩,⟨⟨Z931,Z7676,Z931,Z931⟩,(R Z2048 u111 111),(R (R Z3180 u30 30) u64 64),(R (R (R Z4953 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z6066 u30 30) u94 94),(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1189 87),(R u45 Z2336 45),Z3546⟩,⟨⟨(R u87 Z334 87),Z6910,(R u87 Z334 87),(R u87 Z334 87)⟩,(R u27 Z1584 27),(R u113 Z2602 113),Z3990⟩,⟨⟨(R u109 Z660 109),(R (R Z7453 u30 30) u94 94),(R u109 Z660 109),(R u109 Z660 109)⟩,Z1888,(R u56 Z2853 56),(R Z4757 u78 78)⟩,⟨⟨Z1027,(R (R Z7769 u30 30) u94 94),Z1027,Z1027⟩,(R u112 Z2084 112),(R Z3210 u94 94),(R (R (R Z4990 u12 12) u26 26) u76 76)⟩⟩,⟨⟨⟨Z183,Z6486,Z183,Z183⟩,(R u87 Z1230 87),(R u112 (R u80 Z2479 80) 112),Z3675⟩,⟨⟨Z366,(R (R Z7002 u30 30) u94 94),Z366,Z366⟩,(R (R Z1673 u92 92) u94 94),(R Z2678 u124 124),(R (R Z4096 u12 12) u76 76)⟩,⟨⟨(R u80 Z752 80),(R (R Z7533 u30 30) u94 94),(R u80 Z752 80),(R u80 Z752 80)⟩,Z1967,Z2982,Z4869⟩,⟨⟨(R u87 Z1071 87),(R (R (R Z7786 u30 30) u64 64) u94 94),(R u87 Z1071 87),(R u87 Z1071 87)⟩,Z2178,Z3294,(R (R Z5035 u12 12) u76 76)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21820 ok21820)
