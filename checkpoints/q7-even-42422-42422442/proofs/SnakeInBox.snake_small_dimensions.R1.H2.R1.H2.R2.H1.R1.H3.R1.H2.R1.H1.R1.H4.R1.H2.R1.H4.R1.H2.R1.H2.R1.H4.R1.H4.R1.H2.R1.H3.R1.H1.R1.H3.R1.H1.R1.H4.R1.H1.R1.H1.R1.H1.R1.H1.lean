import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s16959 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 1098966279136378888) (lf 57349) (lf 57349)) (node (lf 16040419471) (lf 9003074055346641010738) (lf 16040419471) (lf 16040419471)) (lf 1925351) (lf 3473749)) (node (node (lf 13624500363) (lf 747685508603494414) (lf 13624500363) (lf 13624500363)) (lf 3825639449) (lf 15772246187) (lf 105564391079976)) (node (node (lf 10671579283) (lf 1062940782262845478) (lf 10671579283) (lf 10671579283)) (lf 8560262142083443769480) (lf 13724936101522781798452) (lf 8855392002071987912728)) (node (node (lf 128104984289447) (lf 8707664933691781955620) (lf 128104984289447) (lf 128104984289447)) (lf 1728663) (lf 3293443) (lf 109964048269376))) (node (node (node (lf 1409392645) (lf 6567707499954620760076) (lf 1409392645) (lf 1409392645)) (node (lf 11216124835161333661736) (lf 13960183888) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 15638241445) (lf 3211625)) (node (node (lf 3422724115) (lf 738671706507608084) (lf 3422724115) (lf 3422724115)) (lf 8523358271) (lf 1135037413930598572) (lf 1835104)) (node (node (lf 8191210140077751713934) (lf 1044931881311469616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (lf 8781650092566125297806) (lf 2023543) (lf 116558836432926)) (node (node (lf 15772000427) (lf 11140530214) (lf 15772000427) (lf 15772000427)) (lf 1777877) (lf 3375389) (lf 138554572243056))) (node (node (node (lf 2617319431) (lf 10738565132) (lf 2617319431) (lf 2617319431)) (lf 133052988022930) (lf 16040911015) (lf 3219847)) (node (node (lf 117108257235077) (lf 9002812830075578630164) (lf 117108257235077) (lf 117108257235077)) (lf 106115691421857) (lf 62129856946281) (lf 131956428636256)) (node (node (lf 810742502202318980) (lf 129753110380600) (lf 810742502202318980) (lf 810742502202318980)) (lf 131955422773448) (lf 17114833147) (lf 98967321215016)) (node (node (lf 103915460059301) (lf 129753781469226) (lf 103915460059301) (lf 103915460059301)) (lf 2056415) (lf 3227943) (lf 122606285062156))) (node (node (node (lf 92919001325701) (lf 846773496364531724) (lf 92919001325701) (lf 92919001325701)) (lf 134702322573477) (lf 16175145161) (lf 123155503644696)) (node (node (lf 711652314142883974) (lf 747687708834709540) (lf 711652314142883974) (lf 711652314142883974)) (lf 6912811079) (lf 132507192074449) (lf 6641602569237720039448)) (node (node (lf 57728185999399) (lf 15839002732) (lf 57728185999399) (lf 57728185999399)) (lf 134704470204565) (lf 1139548161054703836) (lf 138550008840236)) (node (node (lf 8707709974640019669132) (lf 8707800048277673082928) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1826975) (lf 3440961) (lf 129757338239032)))) (node (node (node (node (lf 1106053) (lf 747672308692598792) (lf 1106053) (lf 1106053)) (node (lf 16040583311) (lf 1540152) (lf 16040583311) (lf 16040583311)) (lf 7315726437) (lf 3359067)) (node (node (lf 94567463469188) (lf 738678309751390228) (lf 94567463469188) (lf 94567463469188)) (lf 35737953542169) (lf 8389533805) (lf 1409068)) (node (node (lf 19059130388) (lf 801734202898137130) (lf 19059130388) (lf 19059130388)) (lf 15772246155) (lf 16980549875) (lf 9298239960631389061144)) (node (node (lf 128104447385737) (lf 1062939679261130788) (lf 128104447385737) (lf 128104447385737)) (lf 1630359) (lf 3227913) (lf 138551351017536))) (node (node (node (lf 4630814725) (lf 81373255860236) (lf 4630814725) (lf 4630814725)) (node (lf 12953460905) (lf 8707908152260916215888) (lf 12953460905) (lf 12953460905)) (lf 16443547845) (lf 3162479)) (node (node (lf 12013707411) (lf 6567806583544469602324) (lf 12013707411) (lf 12013707411)) (lf 17114341567) (lf 13503521126143666995278) (lf 109964048269376)) (node (node (lf 123708011454617) (lf 11812470832) (lf 123708011454617) (lf 123708011454617)) (lf 6510223439) (lf 2023655) (lf 139648580960286)) (node (node (lf 26941055131685) (lf 6567833617236861780010) (lf 26941055131685) (lf 26941055131685)) (lf 15101272217) (lf 3490077) (lf 8855392024062220468288))) (node (node (node (lf 11208302727) (lf 738667308461096972) (lf 11208302727) (lf 11208302727)) (lf 31339638579237) (lf 13282160193960349040712) (lf 3441021)) (node (node (lf 954846693886673028) (lf 1098959680723943444) (lf 954846693886673028) (lf 954846693886673028)) (lf 106115624206496) (lf 62129856913457) (lf 6198817661073102192664)) (node (node (lf 1026919682631049348) (lf 129754989854828) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 696403) (lf 17114816747) (lf 131952670539816)) (node (node (lf 130304812884139) (lf 8781451916583824146480) (lf 130304812884139) (lf 130304812884139)) (lf 2056347) (lf 3195179) (lf 122606553661476))) (node (node (node (lf 900812293645844612) (lf 97865930522636) (lf 900812293645844612) (lf 900812293645844612)) (lf 134702859460757) (lf 8855486620552901755048) (lf 94568603549726)) (node (node (lf 10330573028832560988180) (lf 90170691354660) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1646665) (lf 1085498367919587504) (lf 7379508360984463310872)) (node (node (lf 57727649128485) (lf 8560036937906308562980) (lf 57727649128485) (lf 57727649128485)) (lf 9002984002601856041108) (lf 2089087) (lf 109963242962996)) (node (node (lf 16040468651) (lf 127555160834096) (lf 16040468651) (lf 16040468651)) (lf 193520556818520) (lf 3178821) (lf 1827004)))) (node (node (node (node (lf 1204359) (lf 96766150443016) (lf 1204359) (lf 1204359)) (node (lf 62125695672361) (lf 1062977062656868408) (lf 62125695672361) (lf 62125695672361)) (lf 7852630117) (lf 3440993)) (node (node (lf 94567463469188) (lf 801728704534691860) (lf 94567463469188) (lf 94567463469188)) (lf 139100905971885) (lf 139104396091627) (lf 1474612)) (node (node (lf 10551960965571011592206) (lf 1044928582776586282) (lf 10551960965571011592206) (lf 10551960965571011592206)) (lf 1495254455284219972) (lf 16980549845) (lf 6641602572536254922782)) (node (node (lf 8560081976655523119240) (lf 114360215797796) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 6510288981) (lf 3211535) (lf 138551887888456))) (node (node (node (lf 13221568645) (lf 792721504743063564) (lf 13221568645) (lf 13221568645)) (node (lf 132503030833321) (lf 129757942218856) (lf 132503030833321) (lf 132503030833321)) (lf 7047274535) (lf 3457393)) (node (node (lf 3556974613) (lf 6567833605142233874452) (lf 3556974613) (lf 3556974613)) (lf 1581121) (lf 16175194343) (lf 113263120072776)) (node (node (lf 123158188531870) (lf 1044932980823097394) (lf 123158188531870) (lf 123158188531870)) (lf 6510223433) (lf 135256306680024) (lf 9298023791147809767454)) (node (node (lf 59926403964965) (lf 96768432144426) (lf 59926403964965) (lf 59926403964965)) (lf 679963) (lf 3522847) (lf 9298239982621621616704))) (node (node (node (lf 1122313) (lf 6494019602851450667020) (lf 1122313) (lf 1122313)) (lf 64324987412517) (lf 13282160193960348811304) (lf 3383707)) (node (node (lf 1237015) (lf 12617678868) (lf 1237015) (lf 1237015)) (lf 11953940565910847266820) (lf 62129722499121) (lf 8264852997332330070040)) (node (node (lf 1384489) (lf 12751994942) (lf 1384489) (lf 1384489)) (lf 1728659) (lf 208915598884972) (lf 8855301938875533361192)) (node (node (lf 130304007577741) (lf 1062946276330897456) (lf 130304007577741) (lf 130304007577741)) (lf 16980353237) (lf 3178801) (lf 129757338665068))) (node (node (node (lf 2885787659) (lf 936852085981970444) (lf 2885787659) (lf 2885787659)) (lf 1098981675319574676) (lf 16040960235) (lf 109961766567966)) (node (node (lf 972865490711134356) (lf 1071946882005975076) (lf 972865490711134356) (lf 972865490711134356)) (lf 57729796874249) (lf 7852679219) (lf 116558433779736)) (node (node (lf 31339370061833) (lf 93469494558756) (lf 31339370061833) (lf 31339370061833)) (lf 974919) (lf 1148555360443547838) (lf 138550545711156)) (node (node (lf 12819243151) (lf 134152230699056) (lf 12819243151) (lf 12819243151)) (lf 1013431976446263456) (lf 3293509) (lf 720657313366704136)))) (node (node (node (node (lf 872488965) (lf 104462731952136) (lf 872488965) (lf 872488965)) (node (lf 11216124835161333661736) (lf 15838576696) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 6778560549) (lf 3539297)) (node (node (lf 1216014781350232070) (lf 1098966279941685268) (lf 1216014781350232070) (lf 1216014781350232070)) (lf 138551150149804) (lf 1135039063399416036) (lf 139650057355316)) (node (node (lf 8191075032088930599054) (lf 801737501433020464) (lf 8191075032088930599054) (lf 8191075032088930599054)) (lf 61028331806735) (lf 16443416757) (lf 98966650126366)) (node (node (lf 163830185680906) (lf 792724797640802342) (lf 163830185680906) (lf 163830185680906)) (lf 6510288921) (lf 3375385) (lf 139652204838996))) (node (node (node (lf 11074183301) (lf 882793497290637324) (lf 11074183301) (lf 11074183301)) (lf 1378164161628233746) (lf 16040927463) (lf 3309941)) (node (node (lf 83418980840614172431630340) (lf 8781442893991406600212) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (lf 175926223028272) (lf 17114718439) (lf 139651399532616)) (node (node (lf 10773348927599102173188) (lf 12617777208) (lf 10773348927599102173188) (lf 10773348927599102173188)) (lf 123709085573321) (lf 16510681304) (lf 9371900839435329765406)) (node (node (lf 59926672416781) (lf 1062942977796014122) (lf 59926672416781) (lf 59926672416781)) (lf 12765696389844098957338) (lf 3309861) (lf 8855392031758801862734))) (node (node (node (lf 79791760605869319544422404) (lf 8707628891700623392780) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (lf 64325255864341) (lf 15638257833) (lf 86871619387416)) (node (node (lf 10268893331) (lf 8781713109969049321492) (lf 10268893331) (lf 10268893331)) (lf 1026937276696404100) (lf 13577312605488510795824) (lf 7379454317788934766616)) (node (node (lf 31339370061863) (lf 1071984265401319528) (lf 31339370061863) (lf 31339370061863)) (lf 12544182333624451366932) (lf 139105067180221) (lf 9298167911833444024360)) (node (node (lf 6936768500368374268044) (lf 936852088397889584) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 778271) (lf 3162419) (lf 1062972118612672548))) (node (node (node (lf 11476770955) (lf 114358605185036) (lf 11476770955) (lf 11476770955)) (lf 4228325415) (lf 16846282987) (lf 138549069316126)) (node (node (lf 1269787) (lf 792724804620124198) (lf 1269787) (lf 1269787)) (lf 128107132035209) (lf 2007157) (lf 7822284261949826400280)) (node (node (lf 97318121824421) (lf 8707655926492527198244) (lf 97318121824421) (lf 97318121824421)) (lf 1777863) (lf 3162371) (lf 8855301945472603127860)) (node (node (lf 11476983951) (lf 12617924658) (lf 11476983951) (lf 11476983951)) (lf 1594336947366314084) (lf 3457357) (lf 792721504474628104))))) (node (node (node (node (node (lf 90117) (lf 10738532360) (lf 90117) (lf 90117)) (node (lf 12819161231) (lf 129754318340146) (lf 12819161231) (lf 12819161231)) (lf 1990891) (lf 3490133)) (node (node (lf 1155085) (lf 765699907113009166) (lf 1155085) (lf 1155085)) (lf 4362543145) (lf 9224444023324234301610) (lf 123156577386536)) (node (node (lf 10671579275) (lf 1098969579281874982) (lf 10671579275) (lf 10671579275)) (lf 8560262142083443753096) (lf 13724904574675183108148) (lf 9371900836136794882072)) (node (node (lf 128104447402121) (lf 9002812838871671652388) (lf 128104447402121) (lf 128104447402121)) (lf 2023647) (lf 3318163) (lf 116561118134336))) (node (node (node (lf 2483134469) (lf 666609714423037964) (lf 2483134469) (lf 2483134469)) (node (lf 11879686313) (lf 15570796648) (lf 11879686313) (lf 11879686313)) (lf 16443613413) (lf 3228009)) (node (node (lf 82814444134824463330082835) (lf 9002749779680795328532) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 69823350956063) (lf 1135039063399366828) (lf 1966192)) (node (node (lf 106113677910169) (lf 1062946279820984368) (lf 106113677910169) (lf 106113677910169)) (lf 8781650092566125265038) (lf 1040503) (lf 123155906297886)) (node (node (lf 129204227498123) (lf 12617826342) (lf 129204227498123) (lf 129204227498123)) (lf 14564368537) (lf 3391773) (lf 139654083887216))) (node (node (node (lf 2617368583) (lf 6272631652368769122316) (lf 2617368583) (lf 2617368583)) (lf 133052988022930) (lf 16577781927) (lf 3375485)) (node (node (lf 117110136316053) (lf 97866467393556) (lf 117110136316053) (lf 117110136316053)) (lf 106115557105825) (lf 62129856946257) (lf 138554572243056)) (node (node (lf 1026919682631073957) (lf 134151156957240) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 131956429430990) (lf 16980599027) (lf 105564391079976)) (node (node (lf 95119232770189) (lf 801737494453698608) (lf 95119232770189) (lf 95119232770189)) (lf 2056403) (lf 3309863) (lf 950349690724188172))) (node (node (node (lf 110512261243017) (lf 8707655913298387664908) (lf 110512261243017) (lf 110512261243017)) (lf 134702322573461) (lf 16175145129) (lf 131951596797976)) (node (node (lf 1253401) (lf 765702107344224292) (lf 1253401) (lf 1253401)) (lf 4899528711) (lf 132507191877809) (lf 94568200896536)) (node (node (lf 57727112241161) (lf 16375873652) (lf 57727112241161) (lf 57727112241161)) (lf 9003002018649834406084) (lf 1139548161054703804) (lf 139649520484396)) (node (node (lf 8707709976289488437388) (lf 8781587024572645507120) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1843297) (lf 3506497) (lf 1540179)))) (node (node (node (node (lf 1138821) (lf 8560036922513145774088) (lf 1138821) (lf 1138821)) (node (lf 1071953479747289230) (lf 882809985133166648) (lf 1071953479747289230) (lf 1071953479747289230)) (lf 7852597349) (lf 3318163)) (node (node (lf 9463480452) (lf 747685509006147604) (lf 9463480452) (lf 9463480452)) (lf 106115557138605) (lf 68727060930605) (lf 109962706092076)) (node (node (lf 19059130380) (lf 93469226237994) (lf 19059130380) (lf 19059130380)) (lf 7315529797) (lf 16443662549) (lf 92369580261406)) (node (node (lf 128104984289417) (lf 1098968476816965668) (lf 128104984289417) (lf 128104984289417)) (lf 2023575) (lf 3293449) (lf 139650862661696))) (node (node (node (lf 9463472261) (lf 738678309214519308) (lf 9463472261) (lf 9463472261)) (node (lf 16174686377) (lf 8781695128555888640080) (lf 16174686377) (lf 16174686377)) (lf 16443547813) (lf 3244399)) (node (node (lf 12013723795) (lf 765693304271880212) (lf 12013723795) (lf 12013723795)) (lf 140200686117023) (lf 140203907735787) (lf 113262583201856)) (node (node (lf 105563922088088) (lf 97867272749106) (lf 105563922088088) (lf 105563922088088)) (lf 7583965263) (lf 17114783987) (lf 7822284265248361283614)) (node (node (lf 26941055131661) (lf 792726996664057898) (lf 26941055131661) (lf 26941055131661)) (lf 1777865) (lf 3359007) (lf 8855446067257749012544))) (node (node (node (lf 11208351879) (lf 8707601870102859120652) (lf 11208351879) (lf 11208351879)) (lf 31339638579221) (lf 13282160193960349040680) (lf 3506557)) (node (node (lf 954862087250813074) (lf 9932570644) (lf 954862087250813074) (lf 954862087250813074)) (lf 106115489988768) (lf 62129856716849) (lf 6346391613663047041048)) (node (node (lf 1324114368224616454) (lf 1540256) (lf 1324114368224616454) (lf 1324114368224616454)) (lf 679955) (lf 2072701) (lf 138549740404776)) (node (node (lf 130303739125901) (lf 9002812845468741419056) (lf 130303739125901) (lf 130303739125901)) (lf 9224371956932425629850) (lf 3244331) (lf 122607358967856))) (node (node (node (lf 900812294652502150) (lf 1062926485121597452) (lf 900812294652502150) (lf 900812294652502150)) (lf 134702322458773) (lf 7449976939) (lf 98966650126366)) (node (node (lf 88520954912905) (lf 855774099891798052) (lf 88520954912905) (lf 88520954912905)) (lf 57729796874309) (lf 1085498367919390896) (lf 7822230218754297856024)) (node (node (lf 31338833158153) (lf 91270471270436) (lf 31338833158153) (lf 31338833158153)) (lf 9003002017000365523092) (lf 14093884496544902529118) (lf 116560312827956)) (node (node (lf 12819243175) (lf 8781713125362212110384) (lf 12819243175) (lf 12819243175)) (lf 193520556818512) (lf 3195205) (lf 720652915320127496)))) (node (node (node (node (lf 1204363) (lf 1044909887320424456) (lf 1204363) (lf 1204363)) (node (lf 62126769446957) (lf 1071984262045827128) (lf 62126769446957) (lf 62126769446957)) (lf 7315693637) (lf 3473761)) (node (node (lf 11543879812) (lf 87970862792724) (lf 11543879812) (lf 11543879812)) (lf 105565801316524) (lf 139104127639725) (lf 105565196386356)) (node (node (lf 10551960982613777399830) (lf 1062942981286101034) (lf 10551960982613777399830) (lf 10551960982613777399830)) (lf 1495254455284219916) (lf 16980549813) (lf 94568603549726)) (node (node (lf 1044928033423917192) (lf 9003074047650059616292) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 5973385289) (lf 3293455) (lf 123159127523406))) (node (node (node (lf 10000375941) (lf 801728703997820940) (lf 10000375941) (lf 10000375941)) (node (lf 132504104607917) (lf 130857453863016) (lf 132504104607917) (lf 132504104607917)) (lf 7449927719) (lf 3482023)) (node (node (lf 5704458261) (lf 792714902036152340) (lf 5704458261) (lf 5704458261)) (lf 35738356228145) (lf 17114734831) (lf 123158724870216)) (node (node (lf 123158188531864) (lf 1062947379332612146) (lf 123158188531864) (lf 123158188531864)) (lf 7583965257) (lf 16510779624) (lf 9371810767442782191646)) (node (node (lf 59926403964941) (lf 801734195918815274) (lf 59926403964941) (lf 59926403964941)) (lf 1007691) (lf 3178789) (lf 9372026958916594040896))) (node (node (node (lf 9740061028098481635332) (lf 6567806579146423091212) (lf 9740061028098481635332) (lf 9740061028098481635332)) (lf 64324987412501) (lf 13282160193960214593576) (lf 3408255)) (node (node (lf 2080579607) (lf 114359142055956) (lf 2080579607) (lf 2080579607)) (lf 125358554284229) (lf 62129454063665) (lf 9297870665461944008728)) (node (node (lf 26940786663461) (lf 1062957274937262148) (lf 26940786663461) (lf 26940786663461)) (lf 1744981) (lf 1711436586065756268) (lf 8855337967672552390696)) (node (node (lf 103915460010125) (lf 1071953475719856176) (lf 103915460010125) (lf 103915460010125)) (lf 794719) (lf 3211569) (lf 950356289404665892))) (node (node (node (lf 2885804043) (lf 1062952875548573708) (lf 2885804043) (lf 2885804043)) (lf 1098981675319459988) (lf 16846266603) (lf 113260301500446)) (node (node (lf 972861642219094152) (lf 1098968479770247204) (lf 972861642219094152) (lf 972861642219094152)) (lf 128107132035269) (lf 16443662515) (lf 123155503644696)) (node (node (lf 57728186064937) (lf 6567833613938326896676) (lf 57728186064937) (lf 57728186064937)) (lf 974871) (lf 1148555359906676926) (lf 139650057355316)) (node (node (lf 16040583345) (lf 1062947375842525234) (lf 16040583345) (lf 16040583345)) (lf 843877) (lf 3342661) (lf 738678308946083848)))) (node (node (node (node (lf 1409359877) (lf 720657313635139596) (lf 1409359877) (lf 1409359877)) (node (lf 1369155862660481064) (lf 16375513144) (lf 1369155862660481064) (lf 1369155862660481064)) (lf 15906709733) (lf 3195235)) (node (node (lf 10671480971) (lf 10738630676) (lf 10671480971) (lf 10671480971)) (lf 1135012671898681516) (lf 9298240007368016167084) (lf 1572928)) (node (node (lf 8191210140627843104918) (lf 96767761121328) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 100949364644900102929465414) (lf 139104664330421) (lf 7084360459103108497438)) (node (node (lf 163834346438699) (lf 8560081975002093977638) (lf 163834346438699) (lf 163834346438699)) (lf 5973286937) (lf 3408153) (lf 131956428636256))) (node (node (node (lf 13221666949) (lf 1044923083876270092) (lf 13221666949) (lf 13221666949)) (lf 133602810945683) (lf 16577798375) (lf 3252619)) (node (node (lf 99516071190675) (lf 96766955749396) (lf 99516071190675) (lf 99516071190675)) (lf 1441187619047669808) (lf 17114718415) (lf 123159127523406)) (node (node (lf 10773348927599370608644) (lf 104464342564920) (lf 10773348927599370608644) (lf 10773348927599370608644)) (lf 132506252353743) (lf 16376463576) (lf 9298167906335885885470)) (node (node (lf 59926403915789) (lf 1098971775351849002) (lf 59926403915789) (lf 59926403915789)) (lf 1810635) (lf 3326245) (lf 8855446078252865290324))) (node (node (node (lf 9740205152083657170950) (lf 93467883945996) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 64324987297813) (lf 16175145189) (lf 94568200896536)) (node (node (lf 10671562903) (lf 9003074038853966594068) (lf 10671562903) (lf 10671562903)) (lf 125358554259588) (lf 132507192107241) (lf 7822176175558769311768)) (node (node (lf 26940786663433) (lf 1099005863165591656) (lf 26940786663433) (lf 26940786663433)) (lf 12544308436063486623764) (lf 139104664527037) (lf 9297969755648862617644)) (node (node (lf 8707709976289488486564) (lf 1062952877964492848) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1843423) (lf 3350935) (lf 1004400585250062384))) (node (node (node (lf 10403045515) (lf 129751768203276) (lf 10403045515) (lf 10403045515)) (lf 4228325399) (lf 16040943819) (lf 139648580960286)) (node (node (lf 253979) (lf 801732003874881574) (lf 253979) (lf 253979)) (lf 8560262142083443769540) (lf 68727329415221) (lf 8265006119719660945432)) (node (node (lf 92919941079177) (lf 9002803831672416895012) (lf 92919941079177) (lf 92919941079177)) (lf 2023641) (lf 3219847) (lf 9298023803242437673012)) (node (node (lf 16040419495) (lf 8707908135768241799218) (lf 16040419495) (lf 16040419495)) (lf 1892581) (lf 3359055) (lf 87970057486344))))) (node (node (node (node (node (lf 90119) (lf 90169080578056) (lf 90119) (lf 90119)) (node (lf 16040583335) (lf 134152364916786) (lf 16040583335) (lf 16040583335)) (lf 133056612319460) (lf 3359063)) (node (node (lf 106501) (lf 792721504877281294) (lf 106501) (lf 106501)) (lf 4362543129) (lf 1941613) (lf 131952670539816)) (node (node (lf 86871821664394) (lf 11141382182) (lf 86871821664394) (lf 86871821664394)) (lf 647243) (lf 112434676543674628493180980) (lf 9298167903037351002136)) (node (node (lf 97318121808009) (lf 97867541135396) (lf 97318121808009) (lf 97318121808009)) (lf 1826967) (lf 3547567) (lf 123158187999296))) (node (node (node (lf 2483200005) (lf 8707529812508821061644) (lf 2483200005) (lf 2483200005)) (node (lf 12953460909) (lf 15839232108) (lf 12953460909) (lf 12953460909)) (lf 15906676933) (lf 3309929)) (node (node (lf 10134659219) (lf 90169885884436) (lf 10134659219) (lf 10134659219)) (lf 8523341855) (lf 1957999) (lf 2064508)) (node (node (lf 123705863954585) (lf 1071953479075741744) (lf 123705863954585) (lf 123705863954585)) (lf 8781650092016033906830) (lf 2023667) (lf 131951999451166)) (node (node (lf 128654404575370) (lf 104464745218086) (lf 128654404575370) (lf 128654404575370)) (lf 15101272265) (lf 3440925) (lf 139654889193596))) (node (node (node (lf 4765048839) (lf 6493992581253686394892) (lf 4765048839) (lf 4765048839)) (lf 16241811602) (lf 15503777959) (lf 3391869)) (node (node (lf 117110136283269) (lf 103364025581588) (lf 117110136283269) (lf 117110136283269)) (lf 106115624304816) (lf 62129856946225) (lf 139654083887216)) (node (node (lf 1026915284316102788) (lf 1310776) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 1080987069898670280) (lf 16980599019) (lf 116559507521576)) (node (node (lf 130303739125925) (lf 8560090987698906873904) (lf 130303739125925) (lf 130303739125925)) (lf 2056395) (lf 3326247) (lf 1004392886252634124))) (node (node (node (lf 756688309476966532) (lf 96766418878476) (lf 756688309476966532) (lf 756688309476966532)) (lf 103915996881045) (lf 132506789159081) (lf 138548666662936)) (node (node (lf 31337759285257) (lf 792723705108496420) (lf 31337759285257) (lf 31337759285257)) (lf 13893181639) (lf 132507057856721) (lf 9371720692151699734552)) (node (node (lf 31339370061861) (lf 6494001601647080685604) (lf 31339370061861) (lf 31339370061861)) (lf 8117540287063797563540) (lf 1139548161054572732) (lf 8265096202707324796972)) (node (node (lf 11879669927) (lf 8707908134668730171440) (lf 11879669927) (lf 11879669927)) (lf 1585320401457315920) (lf 3522881) (lf 1728700)))) (node (node (node (node (lf 1204357) (lf 792708304966385672) (lf 1204357) (lf 1204357)) (node (lf 1450033) (lf 12751192120) (lf 1450033) (lf 1450033)) (lf 7047258181) (lf 3375457)) (node (node (lf 94567463469188) (lf 765699907515662356) (lf 94567463469188) (lf 94567463469188)) (lf 139101174472885) (lf 7584194605) (lf 131952938975276)) (node (node (lf 19059081228) (lf 103365502828586) (lf 19059081228) (lf 19059081228)) (lf 7315529741) (lf 16443662517) (lf 7822176178857304195102)) (node (node (lf 792726454291169416) (lf 11006312484) (lf 792726454291169416) (lf 792726454291169416)) (lf 9076798002143725928598) (lf 3326217) (lf 116561655005256))) (node (node (node (lf 10000343173) (lf 747685508469276684) (lf 10000343173) (lf 10000343173)) (node (lf 16174817457) (lf 8781713142954398154832) (lf 16174817457) (lf 16174817457)) (lf 15369543845) (lf 3285391)) (node (node (lf 7748434236364146507923) (lf 8707628896098669903892) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 17114325151) (lf 16175194347) (lf 131954281152576)) (node (node (lf 123156108132504) (lf 855781796473192498) (lf 123156108132504) (lf 123156108132504)) (lf 62127843434569) (lf 17114783975) (lf 8265006123018195828766)) (node (node (lf 59926672416811) (lf 846773498377797674) (lf 59926672416811) (lf 59926672416811)) (lf 14564270233) (lf 3408159) (lf 9298167925027583557696))) (node (node (node (lf 11208417415) (lf 9002749775282748817420) (lf 11208417415) (lf 11208417415)) (lf 64325255864371) (lf 108807456308923179341512744) (lf 3539325)) (node (node (lf 954862087049461892) (lf 882808890990297108) (lf 954862087049461892) (lf 954862087049461892)) (lf 1613893) (lf 62129722695761) (lf 86871619387416)) (node (node (lf 15503532199) (lf 1044939577892864062) (lf 15503532199) (lf 15503532199)) (lf 1745107) (lf 1711436586065756268) (lf 139649252048936)) (node (node (lf 103915728511141) (lf 97868346441776) (lf 103915728511141) (lf 103915728511141)) (lf 15101305045) (lf 3309867) (lf 116012436684880))) (node (node (node (lf 900812294652502148) (lf 1098955282677432332) (lf 900812294652502148) (lf 900812294652502148)) (lf 846776247694688404) (lf 7315742763) (lf 1294366)) (node (node (lf 720660063086346376) (lf 936838893184614436) (lf 720660063086346376) (lf 720660063086346376)) (lf 44535120437257) (lf 1085498367650955440) (lf 8264952076524132401176)) (node (node (lf 57728185999397) (lf 6494019616045590200356) (lf 57728185999397) (lf 57728185999397)) (lf 974937) (lf 14093884496544902398014) (lf 123157382692916)) (node (node (lf 11879637135) (lf 129754184122416) (lf 11879637135) (lf 11879637135)) (lf 1013431976714764496) (lf 3227973) (lf 76974940848136)))) (node (node (node (node (lf 80273610948740) (lf 9127264264) (lf 80273610948740) (lf 80273610948740)) (node (lf 62126769446953) (lf 1071986461069115448) (lf 62126769446953) (lf 62126769446953)) (lf 7315693605) (lf 3490145)) (node (node (lf 1171471) (lf 1044923084413141012) (lf 1171471) (lf 1171471)) (lf 138551351550132) (lf 139104396091565) (lf 131953475846196)) (node (node (lf 105014166282391) (lf 1098971778305130538) (lf 105014166282391) (lf 105014166282391)) (lf 1495254455284170764) (lf 16443547861) (lf 7822194193255813709854)) (node (node (lf 1044931881915957384) (lf 129753378816036) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 5973385241) (lf 3391763) (lf 123159530176596))) (node (node (node (lf 11074117765) (lf 87970325921804) (lf 11074117765) (lf 11074117765)) (node (lf 132504104607913) (lf 130857722298476) (lf 132504104607913) (lf 132504104607913)) (lf 7986798631) (lf 3195253)) (node (node (lf 46732801155093) (lf 8560081965106489327636) (lf 46732801155093) (lf 46732801155093)) (lf 1441187619047669808) (lf 16175194319) (lf 131954818023496)) (node (node (lf 10773348927599370633253) (lf 1098976176351641650) (lf 10773348927599370633253) (lf 10773348927599370633253)) (lf 7584096337) (lf 16510779608) (lf 8265096195010743402526)) (node (node (lf 26941055082509) (lf 8707664936990316838954) (lf 26941055082509) (lf 26941055082509)) (lf 614427) (lf 3195173) (lf 8855365006862502707272))) (node (node (node (lf 9740205143286557491204) (lf 765688906225369100) (lf 9740205143286557491204) (lf 9740205143286557491204)) (lf 31339638464533) (lf 16175145191) (lf 3506559)) (node (node (lf 204823) (lf 8707908119275567382548) (lf 204823) (lf 204823)) (lf 116561655931012) (lf 13577312605488510992464) (lf 6641584554839210524696)) (node (node (lf 31338833174565) (lf 13154648132) (lf 31338833174565) (lf 31338833174565)) (lf 64327135043605) (lf 208915598835820) (lf 8855364989270316662824)) (node (node (lf 130304812884133) (lf 1098975073886732336) (lf 130304812884133) (lf 130304812884133)) (lf 778319) (lf 3244337) (lf 1004399484933111844))) (node (node (node (lf 9597722763) (lf 12617613324) (lf 9597722763) (lf 9597722763)) (lf 4228325427) (lf 15906726091) (lf 123155906297886)) (node (node (lf 972865490711134344) (lf 11007164452) (lf 972865490711134344) (lf 972865490711134344)) (lf 114912455598217) (lf 16577880243) (lf 131951596797976)) (node (node (lf 57727649128457) (lf 792723698129174564) (lf 57727649128457) (lf 57727649128457)) (lf 103367511432038938879508502) (lf 1148553160883421374) (lf 7822284277342989189172)) (node (node (lf 16040468623) (lf 1098976173398360114) (lf 16040468623) (lf 16040468623)) (lf 876647) (lf 3375437) (lf 747685508200841224)))) (node (node (node (node (lf 2483101701) (lf 6272559594774731063308) (lf 2483101701) (lf 2483101701)) (node (lf 1369155863667154988) (lf 12752224318) (lf 1369155863667154988) (lf 1369155863667154988)) (lf 16443580645) (lf 3309923)) (node (node (lf 10671480967) (lf 6493992585651732906004) (lf 10671480967) (lf 10671480967)) (lf 1564735) (lf 1080994218402152620) (lf 1687630)) (node (node (lf 8191210140627843104910) (lf 103365905481776) (lf 8191210140627843104910) (lf 8191210140627843104910)) (lf 131405666967695) (lf 134705544077493) (lf 105563719991326)) (node (node (lf 1342130966025822218) (lf 96768163708966) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 15101272277) (lf 3424537) (lf 138553498501216))) (node (node (node (lf 13221798021) (lf 1062937482385784844) (lf 13221798021) (lf 13221798021)) (lf 12081062034) (lf 15638257863) (lf 3449251)) (node (node (lf 117108257235091) (lf 801722101290909716) (lf 117108257235091) (lf 117108257235091)) (lf 175926222979120) (lf 9372026984762366017742) (lf 131955220676686)) (node (node (lf 99517413531813) (lf 114359947362360) (lf 99517413531813) (lf 99517413531813)) (lf 132506252353737) (lf 2056315) (lf 9371954882630858309662)) (node (node (lf 97318390292621) (lf 1062952877561839658) (lf 97318390292621) (lf 97318390292621)) (lf 2056413) (lf 3162407) (lf 9372026969911710318676))) (node (node (node (lf 9740205152083657170948) (lf 6567833600744187363340) (lf 9740205152083657170948) (lf 9740205152083657170948)) (lf 103915996995749) (lf 15638241481) (lf 98966247473176)) (node (node (lf 10268893319) (lf 129752305074196) (lf 10268893319) (lf 10268893319)) (lf 1630279) (lf 132507192107217) (lf 8264898033328603856920)) (node (node (lf 57727649128487) (lf 15570567272) (lf 57727649128487) (lf 57727649128487)) (lf 134704738771141) (lf 139104664395965) (lf 105564659515436)) (node (node (lf 8707655931444491223180) (lf 12617908272) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1827023) (lf 3375425) (lf 122607358115888))) (node (node (node (lf 11476787339) (lf 134149814779916) (lf 11476787339) (lf 11476787339)) (lf 7986470969) (lf 16040943787) (lf 98967321215016)) (node (node (lf 221203) (lf 91270202982438) (lf 221203) (lf 221203)) (lf 8560226109437932765320) (lf 68727329300533) (lf 8855301930079440338968)) (node (node (lf 128104447402149) (lf 96768029491236) (lf 128104447402149) (lf 128104447402149)) (lf 1777815) (lf 3252619) (lf 9298167918430513791028)) (node (node (lf 12819193999) (lf 8781695112063214223410) (lf 12819193999) (lf 12819193999)) (lf 1925349) (lf 3391829) (lf 1044923083607834632))))) (node (node (node (node (node (lf 1161938600137375748) (lf 6494001586253917896712) (lf 1161938600137375748) (lf 1161938600137375748)) (node (lf 16040386703) (lf 114361826410552) (lf 16040386703) (lf 16040386703)) (lf 1876069) (lf 3408215)) (node (node (lf 368653) (lf 12617629710) (lf 368653) (lf 368653)) (lf 3825541145) (lf 8389501035) (lf 138549740404776)) (node (node (lf 156132396138508) (lf 792727003643379754) (lf 156132396138508) (lf 156132396138508)) (lf 15772278987) (lf 13724936101521842143284) (lf 9371954879332323426328)) (node (node (lf 128104984289445) (lf 1044925280483213348) (lf 128104984289445) (lf 128104984289445)) (lf 2023623) (lf 3178761) (lf 131954281152576))) (node (node (node (lf 4630683653) (lf 9002677717688710758412) (lf 4630683653) (lf 4630683653)) (node (lf 16174686381) (lf 15973449838) (lf 16174686381) (lf 16174686381)) (lf 15906676901) (lf 3342697)) (node (node (lf 10403094675) (lf 6494019607249497178132) (lf 10403094675) (lf 10403094675)) (lf 12953575583) (lf 69826572574799) (lf 2080894)) (node (node (lf 123708011454623) (lf 1098975076840013872) (lf 123708011454623) (lf 123708011454623)) (lf 1712209) (lf 2089207) (lf 138549069316126)) (node (node (lf 1417261) (lf 129753513033766) (lf 1417261) (lf 1417261)) (lf 1843417) (lf 3473693) (lf 8265096213702441074752))) (node (node (node (lf 9597689991) (lf 6567779557548658819084) (lf 9597689991) (lf 9597689991)) (lf 1482805) (lf 1908841) (lf 3416479)) (node (node (lf 810731505810817156) (lf 1062930883168108564) (lf 810731505810817156) (lf 810731505810817156)) (lf 106115624304800) (lf 62129856913489) (lf 139654889193596)) (node (node (lf 1026919682362613892) (lf 104466222415934) (lf 1026919682362613892) (lf 1026919682362613892)) (lf 131956429430984) (lf 17114816755) (lf 123156577386536)) (node (node (lf 103915460059277) (lf 8707664940288851722288) (lf 103915460059277) (lf 103915460059277)) (lf 1663131) (lf 3162411) (lf 116009483894820))) (node (node (node (lf 900803497552822404) (lf 8707664920497642422284) (lf 900803497552822404) (lf 900803497552822404)) (lf 134702859460773) (lf 15638012073) (lf 139648178307096)) (node (node (lf 48932092846089) (lf 801730904363253796) (lf 48932092846089) (lf 48932092846089)) (lf 1035941177416278150) (lf 132506789224625) (lf 98966247473176)) (node (node (lf 26940786647049) (lf 747687701855387684) (lf 26940786647049) (lf 26940786647049)) (lf 9003002018649834406036) (lf 1139544861982818492) (lf 105565196386356)) (node (node (lf 11879669903) (lf 8781695110963702595632) (lf 11879669903) (lf 11879669903)) (lf 1585320401457315920) (lf 3547567) (lf 1540191)))) (node (node (node (node (lf 1138823) (lf 8560081958509419560968) (lf 1138823) (lf 1138823)) (node (lf 35737416605737) (lf 13959299128) (lf 35737416605737) (lf 35737416605737)) (lf 7047258149) (lf 3408225)) (node (node (lf 11543879818) (lf 792721505279934484) (lf 11543879818) (lf 11543879818)) (lf 139101174472877) (lf 8389500973) (lf 138550008840236)) (node (node (lf 1302559) (lf 882798996190953514) (lf 1302559) (lf 1302559)) (lf 7315431437) (lf 16980549861) (lf 9297915704756752678942)) (node (node (lf 1044931881915957412) (lf 12617809956) (lf 1044931881915957412) (lf 1044931881915957412)) (lf 1777753) (lf 3162383) (lf 123158724870216))) (node (node (node (lf 11074084997) (lf 765699906978791436) (lf 11074084997) (lf 11074084997)) (node (lf 106114751766697) (lf 8781713156148537688168) (lf 106114751766697) (lf 106114751766697)) (lf 7449944167) (lf 3342703)) (node (node (lf 1220629) (lf 9002776801278559600660) (lf 1220629) (lf 1220629)) (lf 139650863194270) (lf 140203907735783) (lf 138551351017536)) (node (node (lf 1008911880453079192) (lf 936846589766008882) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 62128917192783) (lf 16577896681) (lf 8855301933377975222302)) (node (node (lf 24741897609229) (lf 8707655929791062081578) (lf 24741897609229) (lf 24741897609229)) (lf 1777817) (lf 3490079) (lf 9371954901322555981888))) (node (node (node (lf 13356032135) (lf 90169349013516) (lf 13356032135) (lf 13356032135)) (lf 29140480991253) (lf 13282128667113555558440) (lf 3359103)) (node (node (lf 954862087250813060) (lf 1044938477575929876) (lf 954862087250813060) (lf 954862087250813060)) (lf 5704851525) (lf 62129722695729) (lf 7822131139562495524888)) (node (node (lf 126455112851590) (lf 1098982773421408318) (lf 126455112851590) (lf 126455112851590)) (lf 1990867) (lf 208915598884980) (lf 8265006128515753967656)) (node (node (lf 97318390243469) (lf 1044931877552980016) (lf 97318390243469) (lf 97318390243469)) (lf 16980386013) (lf 3326251) (lf 122609506451536))) (node (node (node (lf 1006739467) (lf 9395699724) (lf 1006739467) (lf 1006739467)) (lf 1098981675319574692) (lf 7449960491) (lf 105563719991326)) (node (node (lf 7969714099905612644488) (lf 1062939682751217700) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 57729259970569) (lf 1085497268139327664) (lf 105563317338136)) (node (node (lf 57727112224777) (lf 8707628904894762926116) (lf 57727112224777) (lf 57727112224777)) (lf 729111) (lf 1148555360443678942) (lf 131953475846196)) (node (node (lf 16040468647) (lf 130853695766576) (lf 16040468647) (lf 16040468647)) (lf 1013431976714764448) (lf 3260741) (lf 720654014831771656)))) (node (node (node (node (lf 1089541) (lf 12617580552) (lf 1089541) (lf 1089541)) (node (lf 1369129474381414440) (lf 1099008059235991608) (lf 1369129474381414440) (lf 1369129474381414440)) (lf 7852564549) (lf 3514795)) (node (node (lf 1215988393071165446) (lf 1062937482922655764) (lf 1215988393071165446) (lf 1215988393071165446)) (lf 138551351550124) (lf 139104127590573) (lf 138550545711156)) (node (node (lf 105014166282383) (lf 11409817642) (lf 105014166282383) (lf 105014166282383)) (lf 1695823) (lf 16443547829) (lf 9371720695450234617886)) (node (node (lf 1044931881915941000) (lf 134151425392676) (lf 1044931881915941000) (lf 1044931881915941000)) (lf 6510288969) (lf 3293461) (lf 131955623329876))) (node (node (node (lf 13221601413) (lf 103364831576076) (lf 13221601413) (lf 13221601413)) (node (lf 1080969475564863656) (lf 134156257230956) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 6912794663) (lf 3277173)) (node (node (lf 5704687637) (lf 8707655917696434176020) (lf 5704687637) (lf 5704687637)) (lf 175926223028280) (lf 17114718443) (lf 138551887888456)) (node (node (lf 10773348923201055662084) (lf 11946688562) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 62128917192777) (lf 135256306680024) (lf 8855392005370522796062)) (node (node (lf 59926672416805) (lf 9002812842170206535722) (lf 59926672416805) (lf 59926672416805)) (lf 1007643) (lf 3227941) (lf 8855392028460266979400))) (node (node (node (lf 9740205152082650513412) (lf 846770197829599244) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 64325255864357) (lf 15638257865) (lf 3539327)) (node (node (lf 253975) (lf 8781695095570539806740) (lf 253975) (lf 253975)) (lf 125357748953220) (lf 13577312605488510992432) (lf 92369177608216)) (node (node (lf 57727112241189) (lf 1062977066146562152) (lf 57727112241189) (lf 57727112241189)) (lf 12544308436063486623812) (lf 139105067245757) (lf 8855446054063609479208)) (node (node (lf 130303739076749) (lf 11811618864) (lf 130303739076749) (lf 130303739076749)) (lf 1040479) (lf 3309873) (lf 1062965521542905892))) (node (node (node (lf 10403029131) (lf 107761535320076) (lf 10403029131) (lf 10403029131)) (lf 3825623079) (lf 15906726059) (lf 131951999451166)) (node (node (lf 972865490711117960) (lf 765703206855852070) (lf 972865490711117960) (lf 972865490711117960)) (lf 128106595131529) (lf 16846315699) (lf 138548666662936)) (node (node (lf 57728185999369) (lf 8560081973902582349860) (lf 57728185999369) (lf 57728185999369)) (lf 1777875) (lf 9408965512754617893054) (lf 8265006135112823734324)) (node (node (lf 12819194023) (lf 11945836594) (lf 12819194023) (lf 12819194023)) (lf 942183) (lf 3391821) (lf 765699906710355976)))) (node (node (node (node (lf 4630585349) (lf 6493920523659648335884) (lf 4630585349) (lf 4630585349)) (node (lf 1369155863667154984) (lf 13154877508) (lf 1369155863667154984) (lf 1369155863667154984)) (lf 15638241477) (lf 3178857)) (node (node (lf 13892837519) (lf 6567779561946705330196) (lf 13892837519) (lf 13892837519)) (lf 4362592287) (lf 1135039063399415980) (lf 1736788)) (node (node (lf 8191210140627843072142) (lf 882802294725836848) (lf 8191210140627843072142) (lf 8191210140627843072142)) (lf 8191291231262545068174) (lf 9298262528114529304756) (lf 109961766567966)) (node (node (lf 1342130966025822218) (lf 1044926379994841126) (lf 1342130966025822218) (lf 1342130966025822218)) (lf 14564368585) (lf 3522841) (lf 139653010145376))) (node (node (node (lf 1006706695) (lf 1098966279404814348) (lf 1006706695) (lf 1006706695)) (lf 16241819827) (lf 15638257831) (lf 3187075)) (node (node (lf 99516071190661) (lf 8707664924895688933396) (lf 99516071190661) (lf 99516071190661)) (lf 106115691421873) (lf 1974385) (lf 138552693194836)) (node (node (lf 95119098552453) (lf 127554087092280) (lf 95119098552453) (lf 95119098552453)) (lf 123159329751240) (lf 8523849851) (lf 94569274638376)) (node (node (lf 130304007577771) (lf 12617859114) (lf 130304007577771) (lf 130304007577771)) (lf 1810587) (lf 3211559) (lf 116009215295500))) (node (node (node (lf 92919001325703) (lf 792710503989641228) (lf 92919001325703) (lf 92919001325703)) (lf 103915996995733) (lf 15638241449) (lf 1245208)) (node (node (lf 10671546515) (lf 134150351650836) (lf 10671546515) (lf 10671546515)) (lf 5302198343) (lf 132507192107185) (lf 9371702677753190219800)) (node (node (lf 31338833174537) (lf 1071986464424575084) (lf 31338833174537) (lf 31338833174537)) (lf 121510330671253) (lf 139104127525053) (lf 123156845821996)) (node (node (lf 8707709976289488486540) (lf 8560226095687728234544) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 2089183) (lf 3408193) (lf 1062972119552196658))) (node (node (node (lf 11476885643) (lf 738678309348737038) (lf 11476885643) (lf 11476885643)) (lf 4362543157) (lf 16846250155) (lf 1376296)) (node (node (lf 221195) (lf 1044926383753330726) (lf 221195) (lf 221195)) (lf 8560262138234951729288) (lf 68727329169461) (lf 8265096191712208519192)) (node (node (lf 97318121824393) (lf 801730897383931940) (lf 97318121824393) (lf 97318121824393)) (lf 2023635) (lf 3285391) (lf 9371954894725486215220)) (node (node (lf 16040583339) (lf 8781713126461723738162) (lf 16040583339) (lf 16040583339)) (lf 1990885) (lf 3424597) (lf 1062937482117349384))))))
set_option maxRecDepth 524288 in
private def p16959 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x14cc58b8525160112be2a48547095e12ac56a853282430f84090464989fe19222d5c5ab0ca22c325a1c3db07560cf41f84b1581660f4c1438b148b0313fc2c04b4181f603da324c3490c912cfe27c8532967b03ec0844b3b884211a2551c3d3154519262a780b70c912ce629385350a7214342554abd87a62af21f4c3d307d1191632386450a9d2cde2898534966b02bc57645458a8a150c2024b3381f628f2327c65107ae193c2b64a9d87b62a72569c3df15a52cc61ef852715a52aae238849c948b0ebc29a436f95560dbc1b68a44965f144c299436787460d9a596c08306252cae1f083bf055a046a191c3e1013e0c8a1acc34906b12ca61f083cf075204941f74b2787b604ac1f74b25816617f2591c0af15bb0e8456e4b21853e146a15dc283042a0aea58ec539087a0e32552c5270a6916c605b810884e309bc58e82708b0302dc5524007800e182c2c0451b81f60f642d843678a360d9a58fcaef0c1928f61ec82a514792c7601c81448bf719442fd4b1b876e042258cc0e90b3a178256ec34d15b918c6319863095370df454d4b178a5211542984b1581aa2be256ec51115b90f961ca83e486cf0d341e88366900f266c0bb8806962702cc0844a9787b22a5a588c34d06cd2c3e0588aff15c603a2522c3d714892ae61eb8ab8872f0f4c29f8396961b16840854b0b8b52185c3254a45948a044a584c0af02112c1e1a482cf06ad181625b852a8a5b194430283748a5714ac2968404958f0edc55f45e787b60cf41d283ec8bcb179c2f243e5816603a207bc3d9054a03da1cbc56d158e0fa21b3c0c306cd0cde1cb833707c92c1621f8468960714fc55f4b0188b62bf42024aff8162042257ec4910a8a158257dc421028503de29f80f714792b761e883668c2b17742f186510c2e16ac30a8add022529e61a68a788b632af406986190226179c2d84af987322af4074863d8c22167631e859c95ef14a4292840481ef03dc55f4af58bc6185c30a83e8952f2a5c0894ab785422adc5604af387be0aac08d83c90ae12bc62a485470809165e1a6859695df19442d5849695db0d341b34363869a0d8a575c6170c292a0623884db15012ba6054823c95cf03540744ae582122b8e2d1859a951f03ec0698a8f022501b61ef82ad096615d2035c06b001201b2570c3cf0ac912ae22d84aa95bf16ac32885dd057114ee21c841b0a752b761b783e895b727e44c7824914112b66285851515af12dc25c840495ab143428b840495a712cc2b74aa586922a92568c3d3147e183432885ab14792b3e1d780f095570f5c1f4860d0ca216ac3278aaa95770f6c55d45fd872a0d242fe4acd856e2b2e30a86170bc52b261d584610a712b1e3068ac58ca2193a561c53f15830f5c29182a10ad92afe1eb8523054a15b2556c2a315592af61cc83e895770e841e683ee957315b455bc64f0ca2177415b4aaf8a460a845574aa787b62a9a55ac2e506012ace32386448c9319242ff835a8c07180c30b864b0a9d17fe31e85fe95630d241c8835b08a628fa557c3d70a7e2a4c2b686450c8e194a2fec35b01d217f4323859a955b0f5c29f8a930c8a191c2d686531557044c1b9856c955317f432385ac954f0e9c54e4aa586b617fc31e85a502112a8e2a783e9148f291c32244ab8a4e0f7c22a84050a9212ac2b74aa1869a145423d8404953f142428784048b5f185c2d745a38c8e168a54ec3cf07dd2a6e1c5853495330a7c24b8a97856e16ac32885dc952b0f7c2938570952714fc2a74a9181f6125c547c109151b16ac32885a09517149c544c519150f0e8429a45bd805204da222c0570b7a18fc2c34443888a110c1c6404f888a013a542c03301212a0e03c80889503106c24e41cb88ee01e40e581a494cb085c53285b494ff156c21184a08127108c2b2408f811e002c0494a7d871603ca53dc46f0339098e054826304850676039819c94f30f341b34a778756119c29b45f18c1617c253aca630b6529ce0548033018d29c61aa82d094df16d4532821894db1074234453b89b611a2027c04f029d14ce299837b0a75188e31d86228af315e40034a6b8b7a18fc31ac5d1042d15ee213849a8a0715ec31a85028c7318d432086208bb3297410f459f807209940a445858c7e17622c1c5850b3d159e2c186388ac7158c1de85668c6f013c1c6462d887211a22f7c5ef0c5a18da534c4f10aff17bc2bf86370a05299e01a81d30281299632085d294c718fc2de45c1807a10b40a3457d8afa1702530c49908e711cc23a83ca94bf086452ec5bd0c7e17422dfc5bf0b9319042e44a5b807a10b416b459787420da22c1c5830b2d171e31f85c68bdb18ec2f645b7807a10b40a2413b8c7616da012c415004a04ea040c4810102069252cc0a9048713cc12144a3885613cc121800d0291127e24f83fd0945295e021814a94ab19442d54a5380822946218814a949f0f6c1d383ee86f30f74191430380f206f404442fd86060de417e447b88f611e41e54a4d875a03d2229c60f08a3191c2fe43f388a60fcc2284a4b8bfe18f42d24a498b46291e323860e86470b941914807900e20340b0880e948b15b407bc5af0c2e1952076c0f706fa03b2521c07f03492906217846f0951125e1ec80fb1481124e24984970809290614f8a3c947f0f4c1c883e8947b035c0894a3b8152090251cc0330115) (ReplayFast.packedGroup 6 0x3c04644b1896212b42024c37830e051261ac205032929760218a5c97c700d45f14c3388421f4601a81448f971f243e881b70f9530c63ee81b90fc108e62788238985f10840c48c2d805e0512613c183184d1006200849c97ff06ac5ff4c2b85f201a260ecc1d0f1530a609d8024984f10fc612c049029d290618c8a40984700b40344c218ba6087260fc03f00a529d653a8c16983b0a9438e4c158082305260dc46f033d3066264842f0899305e0218c158866052a609c46f17f930462378c0694a3010c5284c0f87220f9a606c5890ba9302e2268c098c121712603c07317fb2ff410b43ed87520fb2602c3af0a71300e00e813697ff01c45ff4023804604da600c2f514b52ffe237821b17fb174c0cf4bfb808610c452ec21b14ba052a5fcc071033d2fde0158bd097eb09541258972941f283c12a824b1301283e4c4824f13e51ed619483310f692646238849891a7234c4c88255141d17e61d083d10bf10c561c9831480f7029c03d801497e7117c29b4bf18a6e03cc018c031083e0bdc16b495f88ee109c0e2849c92b3257c49284cf12b12fbe0e18b9497db18c43094beb93ba263c0da887497bb2f744c74be984e62f9e05482448193002c00980c897cb002400880c880cb03ac0324be3884e05125f0c22f05890fe61c883f897bf048c08d4bdd90ea06bc4df4bdb82522a724f8c42b0285273601a8140932727344eb824d049609244f888bb174625f2426c84d132606e44bd499592fa213c0dc89949487092447a49f594860f2a4c1c06100be005249dc93b049223aa460c185028122f600980cc913f22f4460898304b2227a460c25704aa230245ec9f5117a096c4bf4bd9884e050a5ebc03301992f5619a866297a70cd41f34bd180ea022a5e7c07901152f36277831d09d12f2e0478874979300e41b54bc7807200f41b24bc5971a0fa25e1c29d0a351d6e244848d0eb52f065768363015200ec0634bbf8b5e2cca5dec033006e0d92295c52b0ae92e7e01a8b9e8c0b2bc42b9c5710c0a15ca5ddc37d07120bfa5dcc523072d037e08080df02352ac627f8ab0815b04040564bb78b1618925dac0d501d12ece18e834296ab2d541f6837b06fa2bca5aac3bf077a0aac5aa8bb1855615c25d7c0b111352eb6059889a97570b3c4aa45fd816a17f25d4c4030939180e1548574862b0b3c18a435b8c060d6a5d3c1a5040215242bb4ba586fa0fb2070c0a501c12e8e01c8ba18856052221ec43d08760e325c9c41d17252e7e21381d702912e761678358973701cc0cc4b99845e078a587c3a507d9174e2e485d28c370a0458745ab8b562cca074c0b10c3501b6293806c819f02c407440cb819e003406545fd81aa13fc2fe44af8a4e15c42578574972f2e3c51f4b95806a02225c9c41b0ac52e4618e83448b2b1654227457b88ee15ea5c7c60f0b462cf22fec2810bf903a614080e8971b2b1c3064b8b80620b6a5c4c235058912ce2598574970f117c2994b85855212ec2ba4b8388722bc25c0c45915e12dfe2b88575154a14e42a48547087210742024b7d806a05225bdc2a90ae12de6233853896ef08a41624b75828a10fc004814e96e7059c4eb460185ce0e321abc0b711a10c561ab860106292dc621482d296df183c59cc5a315662ce21d9c3b306252db657583ea81bb017c06e8b6296d70e2c0784b6988c62cba5a3c3af08c614e204ecb4706b5026e04d809d00292d9e293856e8adb148c2b64b6588be10125b1c3af01e52d8621682da96bf0e2c07a4b5d81b603d25adc2e506852d6625c84b7153d2d5e024818e8c9b00dc16b45838b0619325aac38b02352d4e231853296a302d427f835a8bf314441b145a78bf2169a563ca55158a2b1c51e4b4f805a019a5a6c013018d2cd627c8b348b2b165431042d580620b52048c07501212d2e1e78b49874e0f725a3c4510c1e0fa2300c5f90c0115b629f856c878f0f1c1924b399636153a57cc2ad15292bd6223853695430e9c1f8445394de04da1fcc3e708a60d6a056c0df0159001e00383f8951f107c16b4a69873e2bb226ac48909a929662eb821694a700f421681488ca315042b7431b860a0c6a323c5a315fd190618883b30aa118fe20f82d28c770a7454a4629874218a2319c02d00620d92317c0af06d118a61e683dc8c4f142c550461d875e2ce230dc3d315f1185e1e98af487b30f64547461587a618522dec24d14d1106620c85bc84bf097c52c460b82c6294a1adc34906b50d5e1a4835687d70f4c1f5456d87ae15b2088c3d9022115ae1eb856a86370f5418d45a98c2e16a22c4c63b0b11165632085948bd719042f545b58c8216d22fcc6330bf1028e32380a28bef191c2fb43b98ca20ee22edc5db0c5d18262ed86268be7176c2f945938c16164a2c5c60b0b1515e631f85788c0f18fc314458f8c7e163a1fcc61d07f1165630d83f8877318241dc43758c0e0dd2051c59501450cde1e98336968b035c089c3d90225128e1cc83e787a60f9a1f7c0db0235098613084a2815b0d4405643ed87b60fba1eec3db07d90dae1a6836a86cb0d341b24369869a0da218fc3dd063d0fc61ed83f086430f74190432587ba0c922bbc3df0aed15be1ef856e8ae70f7c2b9411f87c2047a08cc3e10231046e1f0811a823b0f8408e457187be15c22bac3df0ae92a562a08a94961b111c2994b018a6a)) (q (ReplayFast.packedGroup 6 0xebc07a435981660d62670c2a30a35041e059810699bf0e9c09383f099bb149c53b4a9d824e2a721b7c0fb06dd0f761d483cf07ba14442fc8add0182312e54785328927124c6254cdb81da2dac17c8c0499b314a429284928f9f14643e74b2b81b604945954b7f85520ebc5bf430187560c02135c42b04d52c2e2938b0b149d2b9e219846f15cd067653185c714ae0fd40ce4389829630242254325855a027c2bb83c507920c941c4812099af036405d8ace93eb020423b89f4959b2b3455e4cd587322af4308859d019d334e057848680ef01dc0454cd184922802667c18b01d92a5e54b88e492db06cc4b64a97920e06bc4184599854603ec29f8ab906e62a5a1d8c0cf016216642cd852d0b460ec40844ccd9412263c0aa89a29997040c08c4cc9801a0912663c18715f53316602841d187d2de613f8a9891830ebc5bc45fb8036102c177835505a22d7c2274371839a2302011c4150376008a18dc5fb158a0c6c1b8856a99870a1c5044cb7874e0f3c1468c530a2632dc21d407b80f6047a660c2250595125624a8c4a8c2f185c15c4cbf827a2d940c74b2b96560fb265ec53f1979321614480b116b3148c1508c848ca3149c5ac86508877159429985350876151265ec285156d2bbe07d8c7115de168265dc399019d32e60fa8120996f145c53ac41b0a6515d610c85d50afa305a283c5270ae9105e20b85068bdf11b40ce457f834e1272283c35514e217bc283404f86aa15fc538404d809e053c026838c827329d409c40258362009265ac81b017220ca2e7c00f001601a22e2c5c50b9e2b9e0a58005033d25464a58951057e24a22b3c28515cd141609483ec83a7074c61940b981420d5427880b90ace1412461c8c304aa093c4fb48c3919609244614cb3913632be1278936822332bc08883469963205c1778a1e995f0eac1d38346946b13242678a34995b029c0824af38246036c2938af280f70ebc07a80f1008e00b403d4cab805e051e210814699530d441a680cc994f0a9c16440ef874603040774be989e608fa135c26b17d1329601f8ca38032015a588c40908620bc4266844c8f9f0e8c588447f88fe06923e6c7cd0f9e0f2a327c53f054603ec56f82b906e6193a647c5290a4a101454f8c8e86cb0d9428f4ca184ba070464c82410026315a64fc1690045261e4ba898702ba259a450c8a104a6262a221c4430c0112c625884e8993b02c41ec4c4b8522312a46fc8df143609544cb4c9b814e031a64cc00d001607040d28403048131760e28b568c930e4c324445d853a2b4204ac0d10712025222bc45d08ae2bc25cec29f18b9264e1c98b9c8c37091c4c943f981aa186a17ec52705f902d605a83f88c9f193c2ee4c978a7e09fc55b4c958a5214e21adc39106b5324e29f855099230e645e24c8f88b614ca646c427027a1272523ca470aa1322e245855096bf17ac310437b86f62d7a644c0b3167918ce1488632873f2bb41b5839f14b5321e00683ff0481321655c85df8bbe0ada641c03901990b6601d82d89903084c15c4c7f8376248a2edc5db0b8931f601c814096132c2457645df8bbe168c58d4c7b82b63052572c3e501662b92585c3bd0ae1012e025814e8b4f1094211836287672c2c63885a707652c2e2478c71161615424d5c48510aa06cc0dc89aa8c8b191432946bf8d7e0b3c35b4c7980c202fc0764c71810e042a5dec48f010e20f22a6cbbd01150c461888c710a992b7e56f811298ef0ac414a894a896b12d42744c75842a0af2541c1c315052cb61d2833907b929e60ed81d9090a2cb2243c39d14f1001e243800698e7088c3ae4c71859a13e46244c6f816a0d6a636c1a9131d11163058041088931ae01e8b6097d300e40a34633827a09ca137cbe904dd0b5e17a863305ad2ea61ff8ba898d311dc0d24c67827a0762183c30707952e6609e8b98951f0bcc5474c6588ee126250ac2a50d4d250650a894098c710ac0e787d0942b225c07287fe9423274450884c914292d6e12488be96af109c0a44b038856051a259c643158a2c0a17fc197027a2d5c03342fd855212ca088c2ff16b60bf204ac111012a0c92190c321064a0b941a34c61844a0b1235ac3310d6903be31980ee98bf08543434c5d85421ca262dcad70add3166246848f0f41315e0d283fd02912dae1bd8b6a8d77011c015806880bb0cd419586ba80b7016c000805c98ab09cc13684f304892e9608e811f077e2e925fdc15d17f52e9e03e8ba6819f035406741bf88ee06fa5f0c1ab17f11ed619a87b480cb00b4032434b85162f82051c34b01452ab607d8aac98a70a3462542d988520b625efc0db17bd2fbe03c8bee918300bc4604c51874e2a925a8c39516a130f61ce8c3c97b70ea45ed4b55824e2d525d1c26b17452e5e05b8b9686df14fc151836e989f04a455d4c4d85522a52625c5130ac50d6e27f835a98930e741e6836294570a2c1654a298a4e3012464ca2913be131451548a3913e232412488a2977706140a24a4d9776293242ac85f10d606b442a4c47830e30ca1b2c3a106c93116043810c837f06fc24e4197827a08bc0cb4c43816e2a42620c513187f0ebc55245538b462acc58d8552987b0f341b242d986c20b62070c0e1014a00240634b6588b22d9223cc43908f2101261dc3a70a4e2dfa26cc48b09b12e365c683ea97730a745dc4c398012) (ReplayFast.packedGroup 6 0x9741fd80a1184a112413a893504ee250a13ac413009e224444984f1086205842ca40a1880e252c1fb800914ce0974132824718c602843fd835d10010286203894b07ee00245338265048e318c0508417089102861fb84070012318c4a58a6704ba07ac050894f126a09d44a140a187ee101c0048c631296299c123826504ba113c209835d082224ac2f485850141113e44c835d112500260e9894b07ee101c20981b3090a069c227801702820dc40a1883f001200e43f583fb103610442f48a630c16053c416444f848e0994133881b009e20fa1aec04f0fe22244278835c8893222c0278902882f058c20b44078816074c0d98cef10550fde4a581d3036606b420581a7080e0fdc218844911ca20c447c803502f633ac48d87f9124e0d741238259049a2df4447844f12311126203843107ee252c0e981b30816069c2f8844902f223f4416803519d6240c1ae824704b209345be888b11f6113e1ff8a3a8893102c2038431085e17ca203c1511296104c0e981b3035a102c0d38407089223944188503006a140467589270bf6113c447862104ca16f2224c4070bd6074c0d981a70c4a05e441684491101189620584070bd621fc0f688e0880f054420381d30366102c0d38a5708ca18940bc8639811e20aa312c08f105917ce47081ef11e117c62f887f502f21fca2f8c17f030a2382203c413080d17ae0a8841703a606cc0d6840b034e14042818185105621fc2c6c02b0121140e0d388e51062221401780908a03069c3f987eb0fde112601a8090882f10c417784130c16101e2468c0a809f009c2098411082e013c2f8848b07ee1894224435d882605dc247848d0a0218e41f941d39216101c487841303a60ba420588e3090a069c281858d122a24341ae8141028600e40178421111a1fdc526891104b205dc07286d48b1b069c00b842b06ba051401a83648a0724340a88407121e104c0e982e90816238c24281a706ba119400b8cc706e205e448a89110fee23dc2188503089e17ec4178621111a00d42de4465890a33b2208c02714e10d761ae8265004e2232203c40b11c6069c216803d0b6e052448584110fee05ec20388f68823242c20588e3007a069c21685b702a2074c1748485082223dc0bc817d19d2241c4888ce7099e24341f9859f0c4a22342c5801b01ca1192208c40b11c600f40d3842d0292101e13b890904ba24320e9c40b11c617cc0e9840b11c610440c3891102f223dc218889708120544242890d0fee0bbc00f82cd034e0d7400b89150b1a00e4203844f105e18842dec5eb12010d761328267111a24541ae8a708823102c47181a70b6e243c20889111866220a208c40b11c6069c2088039028209944864411912e1fdc20588e3034e16dc48782ef003e074c44684111105163644687f7121603b407282590dd10d76133891506aa0d72208c5b7121e104c01a8c63028224541aa8a71121a0d7612e89090b7a242a0e9c8970fee102c4718485034e33a44838ce7006a24341ae81d30b6e0504488890f04ca0bbc0ba888d121603b407286d886bb069c20588e3090a33a46738035120e243467589150822225c3fb81510b1a167c1328421085a244448782ef099e0d74480c01f05de0b441a980cd00262a122c6c40b11c6225c3fb888d0b1a17ce52d890e8b1b006c0a881a70816238c2428ce919ce00d44868ceb122a10441aa89010be6163448580e50b7a119448482ef04ba24442108b7c9203006c0d3840b11c612146748ce7006a24346758915082229c4177848f122210840a4890b048e097407280b91211225e2428ced0816238c0d3802f123a0614216890f106e220e187882e906f173c04443898862010c1c447ff83022c1211cc43100820e22050c0a10471119602c803f0122220a205c1b1122d005e0d389f1174610ac5d08b7d02a2005c01e802f106e33a43ff8cc702f211944898897081625044808071008201642c3857901420984499483782a2069c40d8ce7107a20e43f58cc702f2104c41d882d106a0bbc218804101ca01642c68609091a11321b2c365106d254e1aa8954929310c41c44465836611923ffc7ff03661fda48ec02f1775101e0d3859f04ca101c213891c924b161c531860a923b069c6638019007205040a881790a0606cc4ab840b120210c4020844f0c4a162c02b450392261196187890e8817255c177895286cb25240d9890c85b70b6c41781a910550b6e0da81ab11c500866778ced034e241c41881af123a2394213859f111e008416d855f093e128425f8471124a0d944938a6914b616dc01e8b6105d211940a88b5706a62484123825d081610bc48c844d09e2140c3104a69834e24740d788e5084e167c44780210abe127c2508365124e247c1aa869f035e239448e81a7084e167c2cb4365880612fc13389f119d6147c0a8803d005e118c1a9891f0ff2248420682ef05a20d765af83f285b720c40d788e5084e24740d382db0ab60d7420184a085b7069c213859f111e0d945e482db14d2296a5e4c927111e247c1b58cf086cb249c5e4803d19e2247a1aec59f04ce33ac28f836506ba2f1a678c3550d3d33be0d3808e99db069c674808f19cd33ae1338ba099d333a40dc81b3120d33a648981ab1245339e418883d035a20ba2f0c2b70bc216742b340e9851203a2672c5b706d12f2601e8bc899c7))) (q (q (ReplayFast.packedGroup 6 0x1bcc1558507106617f441fc79515b211e2070c84306b60ef42828a4f107e02c414080e110970b0461d40e181c22312421c35b087a1c743c282ad18750d8e1b185150a610d6e21e869b06b620cc579884309fe13e423c869e9087159c32f435b86aa20cc29e86cd0162159c1ad84f908f21c8241fc6f316aa1b3223cc527150d10762a385071452200423c4363883e10741b1462787920ef41d08a870a7210e431348338a821a921f6c12507d910f64198690822b038408a435d8a4e0e9c628841d0a7104564fc8a0904962342070c5270a8e15241e183df01960e845438515080a14e421e835d022a038241dc0db024a046a41cc207134520de29e83bd0b462acc0848b350a9d20d62a3823e828f00e40a348338a8209fc158829514110d5e0658356822f045c09842d585ea0b52417c145001631a2416c15d14a120ae2ea86230895209e2c58a5886a30d341a88c8282af103c0ab84310899176e01f8056895310cc60b85db095120760d381ad10ae167c40e482393b621840d989ac904326ac42a81ab1371206e4d589d09027204c0da81b9035625ba409c80f109606a442c480f835a06dc42147d7836a06e43eb480d84ae3342405c393160d0eb61d68063156916fe2378c150b7e067a404ca4707cd0b6e16d8a9689c7138c5d948078032307a04ec39101390476155811c86b30e541ac48018a4e33123fec1b5193d1fee0d685ee8af707142bd41c184ba07022c2c5270b09028623880a084bb097464c47f9839e311a0ebc1d717c50bfe11782fe818f099401c80c68fef251449481710fee309c40147f7925225140ac89048feb2b7405787f381ae044a3f8c40719c91fbe0db81b9105512b64c481b910910d961b284ad100e05cc0b8880a895b0d94404899902ea267a1b2c365095a056c0ae8812895b0d944068163139d0d960ac816102be203a0b6c16d095a261c0ac816112ed05b63f7836502ca05b44cd47ef92ce25940b98968895b054c0ab84ac8fd711dc53f46bd86521af2330cbd50cc10ff60a1814107fa002c0d244bb9046209c1268820878f1054601438792b20e1c26284c912ad0e1e49184c112410c9625d80db055a027c1928121070e0f1a375c13d03190276059809c8dd3118c59f46d98732074a323c6470c1d1b561558bde8d1f26fc4ee81ad144917ce2f9889f049a0944450468b85523182301c5270c0518f609182728c730a9c5ef463789fe2aba312c4f918a1181e1ca8c6e8923146424845fb85162e62248c3a3092117ce44f88a30496093c4c545f1831232aa2f5c0b311a10f061e183c1071917a65e381468b7b0734203459787a20d8a2cac03904ca05022c2c3a70a61159e55e80b116dd07060e0825d18ad0f560fe82c4877311b45f0431387aa0c141dc8312848b09141384545941e231a281c16513391406253831a89e3005404d8cca89bf0e9c59344ad82aa273a24dca4902191246061836888e72c7c1f544658a32121a22ac93b12590c4e2fa8312889f1a2c587844f079e1a3c25f83cf093e12244b0444f96861a3219ec1f505910bee1d385e7067a118456483cd0a660e1c17d4301978e2e8217dc2fb060210a45c544438c6e110a224c2a9161510b63148487189200ec547411381f62cf45468112882f0be41a34411968e118c1158c8f092212b4274440b8a52115429c440784ce27c2139c22d194d02e61e8834d0bf2144456e8533150e107c01d83830a52149464d84050a8a02e2122cbe7048a09cc0068c3687ef0f441d0851116010f9657183e48717149c1d584570a710d964cf816913310d762938507170615c21aac52716fd047608f811d07160f245d842ef97b227c42b1427582562aea0e9c63d0acd02e623985608143106c26d849a80cf010c52b80970b26170a028c47109be1272010c41f0c99002620588f50012074c0d981ad00a2008448f8839034e00d46758c470a65008602881d3035a008401e81a7085a052412e85b7036605e40478835106609dc4164051890a069c0478364809f10c42268c0914ad002620588f500ce00244a581d3036606b40d3804f124220ec49f80510b3e09941ff8a6702f223fc51d8277126101460d3803519d6256c49f801f00a20b3444a80ed01ca09641aa80b91262097405040b9882602e2027c067003e252c20981d3036606b424281a70842167c13a8ce7106a206c66380e5048e099c12e804f107d09d60d384210b3e007c209803518662df46758187048e097448d888f124e246407280b9891e02e2033c00903a606cc0d681a7080e019c3fc87eb188e1ff2033c1a7185e33bc41d400f8c0e12a2004c94b03a606cc0d6840b034e0024177800f0c72019c047883080cf09941b8808f0fd5003e00482ef05d2252c0e981ad0816003c44487f11126223c0c2802f06e201a412e80491122005e13b888a801f102c0e980170012069c0d9882b05de1fcc1748447005602240078067004f2dac6024017890a009c00b8b0c8143165c375402780120bbc174894b03a606cc0d681a704ce009c4938801107e06140178836804f252c12e8247004e002417782e90826074c0d9846519de1fac0c2806b01c6013e2478cb48013252c0e981b3035a102c0d383f700122394418803514ce33ac1238265124e013c447400987ee252c0e9846d034e101c004803514ce318c0a2824704ca) (ReplayFast.packedGroup 6 0xcb43c94857850631d2376cb790dd9074e0e98abc8bc30a142f045838b06154242ac2851531214627c8af48f6f0cd419887b68bf704f42fd8bcf03b5213619a8b8c86530ca419587ba87e30ce41f84847824e0a9c04f8ba48f730c841a145f5854e0b122b2c3bb078a159208fc12d1295037e06f809b023d154e03185528bc71474164416d812a2d9a0a9c15302d90eb63dc84670759129e5b685e28623149c2838571097212dc2a3831086370a141508acc86232b5422941d983c607642d38c64860b129c29f8489060a0c6c2fa86430621211643a8a25036626fa421ca9f0ac520fe54f8b00906b02245eb480d906a20140db880c906b0924126884c8a3f147c4fb898504ae2812402c84712e606e44c0451f8a3e26341288a1a8a071764528416593ba055641a89be809710fc0254153900a0594613815513ae054c4d0415582aa140a402c98d12fa05c40ac8805184e25aa40ac165131a25f40b8880482cb20fc40a8165102120fe0b58b72907b02642c985d687cb26fc63689dc820f03ec06983e5020d20d60d588749047208c41a883d035621ca41ec9bd106b06e40d68856906709644794831875e102c54f8c8f148920960d480790dcd204e4e1897f036e27ca3f7c3a306011f2e3a08cac8ed71f2c1e541a980121dac0d489228ed7002448941a9835223ba373c6e70fde23bc0da883c8dcf239463f88308a57204c2954597851a165c38c876b0dce207e153807a8ed70a3428e80e3107e1dac31dc0cb1759165e14680fb0b2e16b42d18c708b2f03ec5998b450c761dca28ec28d0d22147440f81230b2e1a7c33680b70fe5147628e86a70a3a0a3440f8123104a2f6c2cb82a50e4220cc39148258ee60a9438c481f851a207c3484821805e30bc5d08532903f165c14680cb0cbe0a043edc0b11195165e147828d0fb6294c2fc430187a2294c180859686d70f441b5481b837226a2400c801115626ec12989b290032004457824b136d200612c824d11511f863f081ab036622da3f0c81f035a20923efc82110351f6e14688010d211f660d481b510b506be0d7897c8a5714ac3ec81bb12d91f6642281b110a11f163ec87db0f8915160db8a0f16b61512089c8c3022622923eec1b710ce092443547db8fb606dc3ef82490fc11f6e3ee82490fb51f6661888350fb206e43ea4835849206ec3ef48018a3a20d440088430d4d213e59e866c908719b43c6c78d167920fe14680b890032c8c400483781c602e241ac801051a048c05c4801851e1a2440080b70d3d200614688010196048c5ed869f0d4220ce5cb866c90030b0c45d8647114a156c0db88dc8f1b2b1c2d047818f021e34459824f13851e3612a824911611e064ba8bf511390226009800d011106be4d881af10c91da64f68745837621923a0c00b11791be603c8a848de3213c4be81ab12e11b5e2af855913e91b560dc89888c8f237c323825704b22292323c8cb04b62632258c5090a1e118c258462788562df2302c17d15f5100e11f823d0806004c0d245ff841a26540db81b510f517f64b082c313d917a607880d918a9167e476893d049224ba1f7c527012a15c203dc12301b601ec1f7445d8e16167c07d874701ee1d3429385e915161d142fe874908ba12ba2fec39101f603dc3a683e915a2183c14e8ab30ae214f4645873f05161a2a2f4c0fb01ee1d342e9c527012a2dea2cfc59f0e8e03ec07b87430e9a125c52a8b210c1a1b5c1f5861d0b4b0cd43a4459f8e822de43a144f5847e2fa427a8a4489ab0cd426a4581930603b22a9cb6301da150606d81308a57204c4bc89af035e218a28fc249049a265a28ec2c1152912ae6748ce688f311e425589cb049225ea255c257049a25ca23cc9d512ea09444e1445786fe11ec57b445396ca14ca222c33b154110f609280db159d10a65258992883b0ebc59b416f881e05bc09b440187f610021ecc01908890f0e004883d122606bc47743bd8842061c23443638c0a12f21adc42703aa167a10dc1ad0ff6174c10d433797ee205a175c51d15d904562a3854915ae14aa014c02908a5044e4c6824b1309034605b80b10df102d60058b4c812b10f40688547012a1e1c25585270ece150414a838b180a14e429987810dde0e841d384f90a3e02c43c180cb0f0a10a446788cd05d602d2068c2fd012a20cc08980d10f36045439283c90daa1bd40588cbb0bfa166c2ce87970b46184423c810d094613e41868552822b04541aa86f4822b149c07d83df073232742c0829d0f2e189c28340d1812a0bf408983bd16aa141439286f501a23272089c09505fa1dba04ac0950d21038619b8768812b10f434d80e101f620cc1de80950a0a0e9c0898c9d168a16b42d185b1106e1bc2089c09501a30a7461d409581c2149c25f85470a920f0c1ef835b022a025451483af1002107441a845716ca11a44a2829d126e2c7412580d10225025608a80e110662e5c07d8527097e151c2a483c507860ef41ef83d907420d8c41b84050b5a183c1c58627163a02543da83ea87b3032c5d786f0822b03845cb80fb07b20454283852707be0e2c313878d0de2191c19b41158a8e0b0411f811487b3151c2a48541077a30fc51483af1002107441a851f16ca17a41608ada86b70d5441980e101f61bcc05883d915fe0a742d285070bfe2d4441f40e190860d6c070872315e6)) (q (ReplayFast.packedGroup 6 0x1a5433e80af0c1a154c0704109818200ec15e866c81ef19ec33c8c970cd502fe05f80f7053e2de428d865c81ef0a8c05fc7230cb202fc33540c180760ac4098805f021203040cf821501ee0dbc670866481ef15a407b4215833e15a4144827f197a19620cfc2150d3e067c42a8666833f14641d0819e842b1c84545867a833f149c18d8b170599042601d82b10262017c08480c18d3e0ebc28c80c3092203b45b580c08213042410a829f0a36197a084c03b00be1a7c084819e864b2de43bf431b8742145422d853085a714641d0864d06d103a628c80e884ff0c6c36940f784fe03ec54c828501ee1c1a166caf115a50af65bc876c856f2de43be42898da20a2439e42a390aa1bb2084c7270d9a14641d08399157a18343078a550b4617dc55981090aa909fe42a8704842b2a6414286f281d32a6c074419f80761c8a036c33508e500ee02f806d033e1a7c5a58add0bf200ec2888c4a833f01b402f819f024a2aec34f411981f204620cfc06d017a08540cf87a50dee321413e82a30ee1085605e806d033e197c65e86a6833f0ab41f78519085a1612036c05f00da08540cf869f15ba02bc1b382b90d21067e0cf869f15ba02bc05d865e833f067c3ca8add015e0ae43b6419f85421e5456e8283015e067a10ac06d00be085413f86a5192e1a4213fc69f04fe0c6c32f421580be01b434f82150f3a325c3b64215842a09fe06d80e8842b0854379406d80be01b413f81350d4d09fe57c879880db02f403686a681d31464061849116c600c4299406d8d4203a429380db056e01b419282b1052a1a8c34e8691065e09fc1a18a0681d301b41d0865f0d461a9406a8399157a03a430786910b4617dc559851902110ade1d0851901862fc424840c1806214da05ec05f0d3d026e05e80c101350a8e28c8cd285070d9c37940f9877e03e4584427d8542067e142819e842b32f43ce419f8bbe2ae415b837306da2c62042c34d0b4e2982003c085000d04d61d085111549042619a84891012190458d82cd0c5d02ee36c8abc80cf02bc548405f8212017c0cf866c80bf019c02f810901760f4c09a82b104fa085417d8353055e0af41ae82a30a662dc414142a386a6116c169828385460a0c35f8a0a86bb0a8c556864f0b3213e40b881590a66206461389a4857b019c02f810901760f4c09a827d042a0af4343827d05f62d4c27c8791092e2aa440542bd87a6019c02f8109017604d413e8b41042909f61d7840b0a260af210ac2b1055e2e7410a872704fa1c2a09ac10900be019c09a835d07261254577868887272e7407d8ad10f390d765a083d2826b04240338b9d05620abc02f81350e4e2da438582158506283209ac10907a6152c10a82b10a96042403382af173a04c44a38297034e0f4c123805f097e0544231813d129a23ac20781350b7618241f9852307260e5c3914215842a1c3a15ec3cf15fa20fa144ccbd0e75083e05982888213019c02f80bb057a04243538b69092a1a2459482a10d420e4430b820f0cfd0af605d805f0782049463b80db024a0fb41df811916860ebc21e8b5d008e308c5a9826912950ace29f8648851310a4086427d8dd22aba10ac53f06b902fe1448bb480bf1a8c02f8067017602fc0848b29083a2e7429485250cda124c06b80fb0d12084c56f40bf80ce02fc084c691057a1a9a05fc05f0a26019c3508391147e18343078619158a168c2f286a7056602bc15086171902085434486330cfd02ee32f806704fa1a9a02fc05f0f42017c03383c107be1e8c31b8ac316821dbc3298725087a168c06d8125015e02fc05d8109013603e408c43df80be019c3d18cbd0de9017e35283df07a60f0431b82a115861a4432a86570b5e179424b82bb0cda19fc06d812518f2338c66b805f09e10f7e1e98cbd0cbd0f4e03386a68447088c633427d854209f21e0c0670d4a1a8451f860d158a2b0c3534395968219d21c6c1e7137d0d761418ab685cf2d0436642dd8a6a29b429c42bd816e0ae613f8b5885672c6c560427d81660e542f0427b85062a620f9ca1d056628220e9c02b0b9e022a033c06703a618740a6401180220364300414d812a2cc2033c6a303a6053413d8067033f310c348406780ce194462840678a4e0ac413d80950ade0fbc14a81ff041208140f989dd1346221c4df8213042a010c0398067012e0fd42c885c9033d09ee5958c4106ba314427c8527075e14e4286866d01f609ec56b87b516ce2e0462f427b8a4e125c2d68ab30a9e14f462d414d8d461a840a6839107d2183452a84970cd90536350814d15f21a4431286a4829b074c350839107d218642f28793029a036c1c883e90c2618c430c85e50c1e2acc30683d3075e0d2417382ad0a4e15dc1e082dd057a0ae413e827b0a590b9e62083af0a4e129435284d705ce0d3e111868885cf12941d7852709ae0b9a0a6c2150cfe0e3415683af0a4e0d3c0a68576871b084c344434f84260834173c2e70d1105362a4854702990b9e19280db075e149c1ef84b9096e2b540a68a77069e110c1c686eb00be0b9a0a6cb65044632fc29b814d15a9155624b872489af122c2aa885109ad1ed614f80d715bd1d6622e87588e1f11743874625816e2ac20e9c1d30cbe0354142862516491e4e42b867e83a7074c32f478f850a25120e9c0b3072a074c350432d8f6a1e6c3da878f0f6a) (ReplayFast.packedGroup 6 0xd1c19f8317057a221c25a84bf031201d42708049053d01d60158c2a801f2894511840913ba133c01a8075011a070c4df846d05ea268c1038a2709d2306421783430c3e0c5c00742f58862113430485c485c7263c1668816833317bc4434109931e205c1858a1f059a105440b801d078e16e42dd858b0c12066420f8a2305e21334084844d134610bc1704199902e19341748057007e01040cc42e183de289a16fc201144d0b360b58a08857b00bc0238bcd031201a215dc43903122cea15cc3350d690ade0d380c0856301c403782b0806300c450f402194422894277830b00410ad6212864c8043008450f42b3810628940f1830f05450ac61c6888683370c341878a2105ea287a0ccc88701d707b44d1402581d6282446882550049001653185c7173606640cd8887000a0fd4237814b1072289a151ca5b143d0a863058816853f289c4d1846b0951011621b804502950a6e0ac81711346309440b4291874a0fc2144c1f703fe268c513843302b2131452e4283899e10244a44007813609fc003409b800e069c04d82830b2e0a4a04dc09b0502026c071828901961f6a144c09b01c602e4141c007034e0a62092c829037222ea087c1b50da9026e3508007034e0494141810f0b2e026a087cbdb021d0a16246848f0e110a0e0d3808f010e0a6443a412b84922172092c12b000e049410ac0fb010e16aa092c007007608541418aa7024a19ba141c1a7053609fe0d3809b811e026a095c00702561e7a13dc3af0a220c0427a851e825709f4333869902522f6c0d3812b093e069c3638087011e084e247887a82572a841938abb0d3e2d0c36380870d7213fc2478314821f04ac07ec51d154d026e0438874800f1a24003809b021e09ec10980e3168209fc07e80b90ee109fe147877084f71dcc109c0070136285464e410f800e026c13e803b16821e3405780b101661dec56e87748137026c3af809b000e1bcc3cf810f141213d44fc876d04961e32087c0070136043c3cf828f16821e72087c09b000e00ec08787770f4e02dc109410f821e2b74057803b04271e343d7410f80761eb45a087ae8137001c04d8689021e2f6c147865d025702e4109410f84fa00ec087869301f62b1c1ee85a10b621a7a087caa7021e04aa04dc00701361a9c08c86a502522aec34f869109fe12cc549411996821bda04dc03b04fa2d0435740078136001c06a8689051e20dc07ec0e301f903fe28880ca81ab00ec34d40078136035400386a081df0a044a2400781de001c33540fd8d3e032c2f5400781de1c9c07787290a7e181c34f83cd01fa19dc0038671165a0a0c33940fd8a7e181c34f83cd0bce001c33840ef81c6049c55d863b0d3d035604d80ef01bd001e1cd80b10a7e0fe406780d501fa03fc2cd82e305c2168c5598b39021a154427d84fd000d03561eb80d50a460ec2077c03b01de1c6c3988733007614fc303872b079a038c26f40ef80761a4c01d80ef0d5e09f429f860700761e0a077c11904fa14fc1e6803b04f609d413f852309120a0c2a886ab0c860ce456280ef0ad509fe01d827f0d510a0e195830484ff14fc1cd80cf0912160a13dc3d700762d242f3833b0d52035429186ab07360b7c1d840ef894a0c8a04dc09b04f61bcc077809b01be09ee13f8bdb165209ea13fc3a7042a2a74366409b81361d7c04d876100761d7413f8c4f0a0a04a41df844f0c721c4438b82b30e2909fe01d875d0dca1b2c37081271576113c159869e8137026c06f86f301df207c39140df80761e1204dc09b044a037c0948abb05921a7c14e82a70e521c64393853f09fe19142b640df8d9a049c653409b842a09ec092827d0232026c06f829d10760efc52740df80761d9c01d856d0ca61e0c55984ff1525026e09280db079a026c077829d01bd046601d87888137049406d83a90ada194c2d18ab3152613e4243809b023109f601d878a84f700ec38e427580761e1a10ac03b0ddd084e1ab869e83931de427f87a8838f163403a8b950319067e29f8c8a82df145c5f9414d8372203a09ac5950fe104562638a408213058c58840f783fa2e9a070c1c70df1030600e816e817f07243f540bd881e1ff201bc037151d02ee5d48562812b0f341ce81e303b601e42a6405f822a15ca01dc05f017a00ec05d8095079a1f3c5bc8690812b02541ee83cd0f9e03da04acc510a4e0f343e7809515b215ba05dc0bd00be00ec158827480db146424380c51892312c314405f817e017c1fb80bc80cf092c49b405f807602fc02f806d0d3e019c09a8add015e1ca415c871880db030403680bb00cf019c56e40bb95ba02bc1b380bb0d9901b607080c1021205340368796829b1cdc39c870d066a0a8425382ba821303040708721053e146c084806d0f7a2e341938329075a1eda084c703109a1c02070c52715120ac4620812f152a0a7406080e1021203ec28d86150e020aec36d41098e6e1c34367833505762b2c25140e19882144c66e8aa50f6e0e3c1f3860d14aa125c3c786ce818303043ca80e110aa0a0a070c36715ba02bc39e827d0da103065458c410f761cd437f8497050a29542ee82b1188204bc54a829d056a084c3b28291127102fe01d80c1017e0424070814d16f21a641b786968213038415b814d072a0c92070c14d01ed02fe01d80c1017e19b408482b1092e2de413d8a9114aa)))) (q (q (q (ReplayFast.packedGroup 6 0xec007801b13ba00ac01888750372006451184cf06ae014a00cca2513ba21d402981b900761f8c3f38151008601bc10b85d50ba204ec2be85890b1e008c52b8045012e263c21a80fb01ae062440b8a090032201c13b857901ce039405183748063268c0188bef031d00c603c89dd144a054401884c509a2289c510847d00e201a44ee8037143e00ec09c898e80e3069c0d2403193ba00c4029c3d5110d00ae00d89dd007628940008151137e1a3c236802b10ea01c45fe402b80361a3c4ee803b1346289400081510056288c267805306ae205c5fb88868057006c01581db13462774347800f0076289400081510312205c162808d0542221c1048a268057006c000802b038e221a015c1510119006e00782290001003e4d18a250036288c01589dd099e003c43a81b917f6221c504894b022e07ca007c01b1446289401589dd099e268c000815102b2057400784ef144208cc5f78a2513ba133c20489bf0d1e11b419882f482bb006c015818f0001056600d8a23144a00ac4ee84cf0812268c00081510472205a029ca2513ba133c01d868f02c100ae0158875003600ec512800102b2057402989be82bb288c51284c103d2289a0acc22b04e9014e0d98c728057006c01d8a250002014c0c2802b0606263c4df81b118e5014e19d8192803700ec512800108ce006c4ee805310ea06e4159875c80a7289400d89dd00a6134451084c5144e0004233846302a205645f7808d1722221a046c9dd007628944df868f08da301a029c01b13ba000422f845908c600ec4d18a2502a208cc046887503721d740f181df027a06243bc8817008200641918221144e175419c847d0b121ec45b28af700a60cac0e48566811b27744d18a2502a200c404688870312282440b8bef13ba00ec34783230576289a0acc037143e277401d8a25000205444c781b70273299420c408d944a268c4ee8031110e00ec0a8898f036e1d740ed8337036e00ec15082de806300ec0a88031131e062440b8a09043626fc10f85d50afa31ec5138279057900c601d81b7082a08642ea813b180610640188816803700ec5128001030e263c00d8875037631ca00dc0011346006c02dc1f11411006e0c3898f0316205c00e8a25082a0544443801b137e07a40de8a27060204e200dc1b10035011e2ec8c7a8043067431a401b833a16cc1e34001811a28944d189dd0036288c2678159000200bc141802110ea2fec443819b008d00864ee8a2302ba1cfc0108a25099e056400087570812003c0e18a21137e016c23682e905e90a0e04689a30036288c0ac89dd144a000434781d383722fbc43a400193ba057451284cf0076263c0db873f03c6000410c82e90baa1aec2be882d110d05664ee881702ba01041418a24803702344d1802113ba289401d833f02b21cfc00d881703a60bdc3a88a09058a0c2c0ef83d50512221a185c73f03860a8c4df42f789a213145108109144d0a8e4ee803b000b086400285d083a7006c40b8a2513ba0cfc01081590e7e078c1518a2105f2074a151c4d10eae016c17b830b143d016e26883310ea5006e01089dd02b2289419f803b0546006c51082a1144e0c941798a1f00b60c36187887480b7006c510803b067e05641508a270e7e070c4df846d180e2ecc443401b8082056419f803b09a21d5c1918221144e17541928589062a0ba402b805b0036126c55e42a3944a277419f81590076263c53283c685431314191402193ba289425f8021144613bc2748431081205741c4844b110e187c53185c705420d74100800f137e0ee443a402193ba289401d846102b20a8c40b835309c22884010830d10e90a8e2308159067e12fc1918a2709c2288411085d502760f1c18582a3131d05660ac8a0886bb27740ae8a250076263c0db873f03b60804443835794be20b21a9ca2513ba0cfc39f84bf007613ac51382f90aea221c02386bb005e078a19fc1a7037206dc43a8c33131d073e0178b0282c3297c305408d811a073c43a8161044a0cfa0b0c0870e7d02360e789a3144a21d40ab881714120584511808d061a28821a6c91d185e08de2158532846700ec3d541cf8466073c112808e839f08dc0e78ccd067f00ec3404233846606f4047423384660cee0e7808e84670cec1198a25137e263c0d88ccd0e7d0cee1138a25137e263c01d81b10eb90c96210862c83ff1624315405f83fe017a0bdc17b06490ce623e8842865f0aa4162432b8a162a1a194cc330282051428b8532864b30d4162432394be31ea18dc1f705890c561748589194507c60f881f2860b309c40b430180f2282412a8a8511a107ce13c8a1c80d3070c0ff81f2808f011c034410985f2042215ec1ff143901d6024818300e907ce4ee81f3058a1d7215dc279041228720e8c1d1011d06661878a1f05e6296a0afc1771411055e0af8a088213138415d40eb811e073c4c781bd137e069c1f188170212288417183c70b66171c0cc808f034e073c4c783c70b66171c53181bd137e138c5138ae701d504de0b88a088003103c21881570c3e188453185b50296000409b40039836000c09b429f902e287c658801f081a176c5db8c18811b139c20b404f82e62822007c9dd005628946008a1f08262a0c4df868f011a0ba417c800f1446221c26787fb009e172c2e389a30c46174460c8219144e08140f9408d944a) (ReplayFast.packedGroup 6 0x1540eb849d08ee007a010c17d058a07dc00fc9dd007626fc1f28c108037007c116801f097e268c40b803b13ba056c00d8047144d006e4d18817003e27740108a230862056c25f80410076000428188870036014a010c15b0076000426d84e5144e00dc510401f9346205c0008021003e010c511804f144e014444381e7137e015c0e8887480af058c15880870b7d01460b18041182e01442e18a210b160bc4026404f83ea205c0b18041110e013c51082f1124a0132027c00103a221d4158881702c6010430583d90b860ba42c9804f0131010e00f89a300b6000420d801f1346205c4438043144e015c5108157063201040008c150b86164c04c8073037e26fa02bc15700a300040e888750562010460a85c30b16164c652809905d2013e18b83448087000420d801f044a014200fc0211346205c01d89dd02b6010c0278a2718f600dc2e18a210b16007c51184c900ae0c8a00fc9dd02b6010400f4057834e023c02ac00102ca257c5f5404f93460084021881713ba056c020803b0002013c511801b1766288426982f104423034026405394d6052a00dc20107ca006c0aa404f93ba056c020803b0002106c29d82e900a6209c026c0011946015c43a801d03ae263a021c81713ba056c01d8001110e0134511841b0086289c63d80370b86298c510858b0ba2009410b8469034e1002026c9dd102e056c01d8001105a170c531858b0ba2085c02481d703960f92024c1a7102e21d45f58ca50b6e32c2021c00108e2221c4ee8817083614ec21c804d009211c4172831f00862642026c15b00760004012858b0bae085c0d38a80804308a40108151102e268c01d89dd009a288401b804f144d014e00081a71555013e10482c4809b00044ee802102a2268c40b803b009a288c0c8801b009e289c63d84c90bb1013e4ee803b0402182c0b28a6a809b27740208001009a289c63d85c30b16054400fc343068e027c17482f3143e007c02c80e3023d0136238831d0872012619784bc804308a4010400f801e127a01bc4cb008d009617482f30bb6007c50f4021910e27740a889a3000206340ca8459006e082c0128020806f11dc0e280370af5008601d89bf02aa0082022c6bd0d81010e54f8564806f006454f8452806b11c42138362805302ac11e402588e206346468b9e8047071420d8463105d006e0ca81d6801f1ee400783bb078a024a00cc5090175003e24e84750f71000e2118a748003000400181fb0002000c0f2831b001e000400c817d1446289400181e509d2277426782748033000c00081f70002000c00781e5058a07ec00d81c310ea00ec51281e513ba289c26280190ea206840118a2302ea205c0cd82b280471fa43f2843f084211a41d58af70099006e01d8a2503ca27740e9875c803328940f289dd007613a4275833f0eba070c0cc8874801f006400780030636000200cc003000207ec0078a2513ba289c2628275144a003c4ee8a27098a00640a8898f036e00ec00084e90306205c53783c68033263c512800f13ba06dc001800100321cfc0f1801b13ba07ec51384c50e91006e51289dd082a06dc0fd8a27098a00ec00d40198032263a00dc4e909d600dc0148a1e8033008c4ee400f800607940004005837621d2001c03b144a00044df846d000612fc002800f13ba1a3c26884cf098a28845118a27021205f41928207102e0ba41798887007e287c03987fb180e104c00f85cb0b9a05c42f685890b260c3c1688055020e025a007c0050006289400082e1097e13042618a23144210fc3fc83bd10ea0bcc1878a1e800b000c4df803b144a00044c781b1000a27740ed84c5006a1d72002c001000a28940c08a23000613041704005937e28944c781b1000a006c00082e1000a26fc512898f00320002002c9bf144a263c0d88003007600043ae81e1000a1d3c17084c10986288c510807501d5001601d89bf144a263c0d8875d03c200041708a250006000426084c31446288403a82e280070004007800502a2000c0bc82c5011a080c4434003800a05440078a25137e00ec000898f0362105401289dd000600d60188a26800708642ea85d10276171c0014031840a0b12012c22f046a1a32002c025137e2774347803b0062288c002804f13b900c600089bf004a2774347843f05460a6c5044025944a003c01280310036089450485b7143e00d45118177069a205a01ac7f9061900c651289bf034e06cc43a802b806a0ca2012ca25137e00044c781b1004a27740ed873f0047059c0b48022804b26fc4c7800f00020b8451281b10002006400dc2250e7d006650481b102d607ac0f68817058e221c024806514f623442e582551851003e000800f02a200640bc817d0d1e02344438207144a288c20489dd02a200ec513842f1056086200cc00f144a26fc01d8001131e06c43ae81e103b605fc11880eb0f55003e4df803b144a000400c89dd0d1e003c103888718421fea007c00f003200ec347875d03be26fc504803b13ba000400d875102e605c4011c3051445006e01a89dd144a000427484eb00ea205c0b8821b17a2221a00cc00f00761ab400089bf00762894113875d036621d43e88c3907f6053a007c03b137e28944c781b10eba076c01d8a2503621d7400081ed044e221c3a88a090bde05ac2e5894b102e04ec0128132800300040a88a251346)) (q (ReplayFast.packedGroup 6 0xebc074805308161a7c1c88aa309f22d4c22e822d00a9010e0198041003e04b429f894505ce0e6455e8aa30c1e13e42d18b530a661184035880301ca213a019c01b0d4e00ec02180410d3614641458b530a66116c230868901d21464543852107420a2c09a8a9b0cbe0e6455e83970c1e0a742d18ab301f2324c08d8121090a0b0c028809100660b4a021c041008618f434d404380821a6c34f8391051614fc00f8a3f1546183c27c85a316a6012c021865e80ab054c612881480a7099c1328533153630bc5b1403d85920a7401e4051932a17fc3a285fc809f17fc3b48994809b06bc3ec86f0809300ec39640418082011e00f86a080830104352404381663112020c03b00361a6c14580410086011c5a08724808f0a2c02380e90d3e0e445e280490e25011e023819f0c86192c52a8aeb16662af4366404796821c4a021c7a30e521d8c07d804680831a9c351828b008203a434f8391008501260cf864b15d62f4a021cbb900f50106020819f0c962bac55e865e80831b8c007cabd0c1e2acc007401b8076006a01fc517170d006e06a83550035004618380108037010417e804115161a7c145803f003e01240258043003e1d1c379801b0e45010e30184a50a4e0aa42b88b85003e013c02686f700861bd2027c38b065901361c8801f07ce183c2d1804d00863224393404388ba0844021404d99121c92025c6e30ebe2c5439f404980820aac2838527176215241e4828b007e012425c868907160b741be812101ee2b541618603051614cc0508325011e14aa024c2a9067a0472020c01f00821e1200dc2870035011e2458087066a0eca021cc0f17da1362020c6ef007e2a2c3a18b150f0500fe020803f003e1e1201fc03f00830aa4188403f852e0a2c3c486ef157a183c30985a308a22acc3188043007e12bc3c385270a320e840b78537088e116457880410aed010e14e82ad0a361c72020c4a509a900fe3c18b1301660d641db810d061e154201ec94512a21fdc0b9895c806f21bc4eb81b91431007e06a801f08920354425801e8043069c14b401f8d4e0f8c04d801f00420354145806d007a1a7c1a48041006e2eac07d8aa1064e113c043803f093e023c10986b6807f111435b86b10a7e123c1894037807e03541458041003e1c7c3348087006d010606a806d0d3e007c145803f02521a2404382150ce2083c32c403781aa2aec34f82cf003e0a2c01e808f10ed008607e80d4803f03541d383e305f6007c0108aa1154e001c1458041006d008600f82fb01aa0f8c094851d004200da020ccdb04d214cc29a82f906f5007e00f8aa105220c9c021853f0082003c32185010d39010e00f8aa70d49007e06a851d07c60104352800f000e007c325828b0b523114344404185f61a8a01fc0d50086337c01f804080870f8c04d80d5024e2d0c17483a7153a0a2c047849f089e2ef406a83a7153a1a92020c847068100fe06a812704e500f65b8863f0a6500de24f808f0cb60a14043887a806b226c4a98962806300ec3984025973a3072010c28b0135007e05780b308ca1a7a00ecb410e5d006e06980fb15c9003e2448c9280030074116801d003607b400d801d03ca26fc00788170002057c5114001803e007400d88170002106c01082cd131d00861128b74801f205c00d801d003e221c0108a27004a288c01f800f14420bc408a81ff0099003e00e82250042003a012c00108361ffc0f289bf05d200040e88875194a161c2e3808714f5008600e81ef0035007e114801c801f003c000401d8036205c01d800113ba009425f8021003a059c0ba898f1446075c26d84e510ea289c510801f110e07e44df815508de30845fc401f83ae12fc01d803f00de0c6404c858f0ba208740118154803b0084012801b003a221c1038a27097e012c27681f90d060c9c1f5860f0bee168c4ee8001137e2ffc43a810b03ae023c1da8a78803b008401284bf13ba205c01d80010062289c00f821f0baa174409d85890b1e00d4511829f006e263c00e80c10bb600f40244037838a16da01ac03f0002106c2728a210632013404c82e905da01bc50f864d10e900c601f84bf0076000426e84db1442288c178804d0b16175c10f4021803600dc0a88025097e277400d8817007600044438021144600c4513829f043e013c2ea813b0b1200d44c7801d017a176c43a803d85d20ad201ac477084a00f40e28c6b05960b1462e84a106ce0a9c0964031910e0104010c1510002136c0108a26804b277400d8817004a288c0ba80470062081c51384c90d0900c602389dd102e00945118175003600ec00088870062289c264829f043e10942ea813b003e0144000401f93ba00044df801f17fe075c43a403193ba00fc0ba803b088207ec10289bf00e600c44ee803b0002075c01a8055062e010a023c01b006e277440b8025144605d44438047144e0a7c4ee81750076132410f85d502760004212804f00a311dc4af849d056e263a027c9dd007626fc0398c13034e023c0aa4047902e0094020801a808720f410b404193ba288c0ba803b03f605ec018c3e5131e2994060402593ba205c09b801b102e00c40128041006e006a020c9dd144e28842658001083610fc443831900421d541bc8468804b0094443803784060b12012c031144e000420d843f13ba00ec0108469004a162c2eb8217034e) (ReplayFast.packedGroup 6 0xda41d1828480bb003c02e400d8096003c20382290176012c0078ba319d6002c203800d0b021a2405080b5050a155c2ae801f017a02040d2847d05920a9c0fe81050f7219843e640bd8176003c34480090141010e05e80c10496010c45340c19036214a05ec7e1035a06cc125885c816b02ec02580a1001e101c00d8627174633ac017800f0d122514114812501ca1fb40dc881080d71d0403580b4811f1f7c05e824b011d01f603e80c113e6094c50b40c180fa09641258a00817b271c43381ab1369028605d80a112c102ee28e808a811f1f84456407d91b622fc12688c680ab0154007801b0d12165c3b7875b0096028403e80bb080e33ac01780bd10f628640d589c1011e28c40ca81fb146902f6007801b0d12165c3ad85fc81770284025801b0ede0154007801b0d12165c3ad807d13da21ec0d589c1143214cc047c01b084218140a489a704ba09dc501405580960154007801b0c4e2e1c5be408d900a271c0da88668097012c03fc00f0d12165c032407d841a17f2025c07d0096028400d800f00ca0224120824309ee15841e888350c8d01f6050803e809702840078689009601e4046852a80f3003c047404b801e1a24050804b018207a40f382c30102007c05d404b801e012c0f481e70586020403e404b8096003c2f180648097012c007808101421a2415f82c100ca15742ab80c1018601fc05e808900f20a9c08287c70ed502f600786890157201405e88a480ff003c34482bf0182020407087c5015601fa061c00f01021f4c3ea878100ff0f2c03f82a71959030606080e1018603140dd812b10bd03164e3824913a1030e0da87dc818315143c040bd849612b2055c7d30fae1f0a03ec01f06421ee402288ec8097003c04080a1003e019428e804b07a2158423f807d015607a405d404b8be60384050800f0d1202f423c804b1026043c4368251109102f600785f300361d0403281a508fa1474040801f03ce02ee19087b9008a167a055c00f104a1a22050c00f093e006c050869f01560d6c529851d0ab600d2055c01b001e2ea411f8689093e165c2ad851e8143003c24f855f0ab6028400d8ba9047e003c344851f0b2d02861ad839e80bb08a41fe404580ba011204cc01f15c1025e47a893704a2258a04ac3e10795024600781650d1101d604880751992051201fc00f0d120254161803e812b003c0288688811b0b0c1e1408b801e0192042c3af14fa301203dc82303be1a22037c20d00de01da00cc01913be279426189e68033006426684c713d5006600c89e080ef232426584d1145d01be26484d3145901a604b889280a71b9c37c81a8800b2894002898e807f23d44b081bb108100f612380a080270ae435983330d81003e007803f196e00fc0078513051e089416282a7007a004a01fc00f007e14446268093000d00fe007828f044a0b1415380130a662e4c01e83cf074e10ea01ec099025900b606c82428027003c1478cc0801f1a94055800f045e021409e8013005a18a401e80c500ee18a41e6813d003e08bc2f3809509ca0bfa01ec3cd073a04f40468c3d05d60034547807b032d00b61ce801f025200f2009c00f010a02ac00f822f14560b14094803f00262f940648069169e00b417d80531472126423b806e80d304f4117818d03ee28e40374013874e02cc01f813d00d2023411d8013001a10140d0808b00dd021605583e3000e02f40554077879a0e7400f807700160212059c459192901de1e6801f07b6025403b81d88157003c05980ab054e0d2a055c0b3003602aa059c09f0ba6001a01ec0c30bd1003e059874b001e00f405981270176030438540bb817a003e05d80e3016600f4096800f0e8d02ee059803d017604a409386c9017a2d0436f40bd803e1a2a05dc0b3007a02ec05980bc8177048c00786dc816700f405d801b05820fbc05940bb998602ec345803d024e04a432c81190ccd02ee05d800f0d4102ee04f879d0157027c34580ba807b089401e801f059500f60558225007903063a58b410e9902f604f875881771c8c5a0879e8167027c00340ab813e1d1a042c54d03b101de03b8084813f024c04f86a500da19b45a086a68147239c12588e8814301b43668cd50e31027e54585d2813b06e44ec4099948a33642b1409381320bf4049409b84d6073c07640998126026404983550136006c03683e3025a197c5e182c68137024c34f806d0d9a02cc3928a3f0c1e2acc2d1801b189a1c9c58d8c8b0d161c4a04cc3ef0552024a04bc2571111024e353869f00da28fc3068a55166619b2036c03b001e1a6a020ca43126d006626089e2801f207c32f8abd0c2216741cc800f019e1a42007c0d5001e08b4153806c801f197c00782ab0036149c28380410ae20b1454d83c91971003e3518019001d010e0dc80428123006c137408d8036315203dc2d705a901d600d827080e7006c04d406f8036088a036c01b058901ae1b387ee80d3006c136406580360a6202dc01b0525016600d829480af006c1b840558036299a029c01b0bf5012e106880c808f0e0c22b4043903a0532007c6a70cbe003c3524019854e006c2898b2f16ee0b145c9822500320912020c4f90a32027434f403386ce1ea200dc01b051a035200dc6a5008e00cc00d86a6806700ec019804116821c4c145871c8083010c0198041034e0a5c0d3853f003e))) (q (q (ReplayFast.packedGroup 6 0x6c106802d146e00cc0d589c101920ffc6508a03049a286200ec0330072097400e405f815606d40db886b0492023200cc0090041001e00c800680bb017c2b74053875e02ca026c06500dd01262a08b62808b002c060403d807a09fc05d40439406094c46e403d817608b402d400d801a09f2017c5f10a71003601780330ad200f432f80d5001a028404f403d805e00cc0718c91007900be2b48072804711f427440038046003c04180850046003c03c8003058601745ee4023810a008c001800f005e1474021402f8046000c03c800f016e012402680e7005a2d4a011c0790006006c048400380f2003c23b8003016e02d4045822d005e003a001c0850a3a008c15382c5010a147402985650006008c0938079045a079c022405388ee003c211857f045a02fc2fa8022800711dc0078003010a008c28e82a7014a2e241168052804711dc007809b0046023a001c0030169008e00f8079001e02241d38477084e008c57b8538811f11dc0428079001e023c28e82c3016a109c04c408f811e029423b800f084e02d404288310259023e04780a588ee003c04dc0030afd01160f487b9008a21e204cc06517d5023e03c800f011308b45f54085801e01e40438840810708b405b4045864e01141bc801280e31694341406781ea0f2a02cc477084e02d202ac47700610126007804387ca1a3c5cf8164805700ac007403b8a560262018c071001d00be2138bea805b0104010800900360394016803b006203e4017810501ee00cc231819501ae023c0be81fb010a13a404482810cc501062ad80f700b612c4004403b80761214018801b020a00cc072842b01ae010a01dc0f900160704018801b020a03940198041037200ea020c0e9006500ee434824b105100de42d81ad10f500c600d8105006e00b62ad8064804b005c00d80830136003c02c8be90066194401240178036020c02a8017005a010200bc03b0066006c00f800f002e012437d8c9d053a0fbc0394017806201543318017010601dc4ae8961099e0d3c4944031801e020c27c8033003602c401880ff113500c6019856701622af45c7803080ab02f403b800f09620162020c017010601dc00d800f008203142158055004e019c1c3816d000d019e00d800f00b214442ae87cb008e301202ac0550066019c44d40558036032c28880588083020c0208032802f020c007801700aa097c02c8033003602e40494055803600b6131802d159d005e00b8083003600cc052806f0a220152052c033003603b42f8811280ab0154020c0411289015606785f1019a0294671401788ce006c007801701960b642fc8058802f020c019805502fa005c033c0671289005e44880171125024e01d80d111350226044809313a2271c12588b68127024c057824b1172130445a40af939e13044e94093939213044e240898112131426788d713fa092c50940899422022412588d509922362044c9fb099227fa041c00f003e04c203fc1130065009601282af08a901de03780d30ab6006c019807715d2191a03bc51f006501be00780588067006c01d807f0ecd006600c806f099e01da00ec8691052094c43e4007800e01d40368725003a1b145a086c2803b001c03a801d15ba024a00ec0af003a1fcc15287a2803b001c03a806d0e49001e0198007007602243d8808300da0072044c03b00661de4041808900da1cbc07d8a3d054a16b42d187f50b621ea2044c007006700ec04181090e5e042c04480fb19220a9456880330df9042e01d81090e5e020c0858bbf0ca9042e041803b0f6214fc0848abf0e5d04260368088801f003c3444107834e30b2015c1a7005504160d3862681fb069c41040f9834e33aa07bc1a7080d03d60d3847e81df069c5d040eb834e30ca074c1a70c35039e0d38bd881cb069c5d140e1834e16da040c1a70101035e0d3826081a7075434440cf827e1a22064c1a7029103160e686888187068c34440c1834e051205ec2310d1102ee1138688816f069c24f40b5834e128204cc1dd0d1101960d3806480b7069c02d4089807601d43c3408380761eca03ac00f0d121e6c043800f003e2f2a02ec2290001014e0078689007e020c5f58001801e000428989f08003003c02e842700a600042a18074800300fc02e8427001e30b404c800080bb314c029c03f001e0bba01fc01b0a3a00fc02e803f0a3a006c00786890112014c3e487c700f21b9c36b82da8113003c3448403047a022416d4053807e147400786890b2e02d448c8251049e249c447855b00a502d600786890b2e00fc28e81b519661474007868900a615642af807905b61f043df89f480a7003c029868880bb003c3448bd9139a0ff4255403f816a017403c800f0d12165c01f851e816b017428e800f0d12165c00d807d09e62ba4025407d803608fa02ec0790036003c0a18141190e003c3448597003616dc2de805d17b231f41b5880100fa1a7c0d980b70975028e1168008807f156c01f40a186ce003c13d406b86ee0e0407a4069868e004c469404b809601a412a883280d3250c12d88e880ab015465780a280ab224444982491111012e0348898806b28ec28f400d812601ca004c08b0142003c34480bb0036012c006806b0072315c004400d801e006c0258a53001a015434f80bb0069015600680a101760154007801b0096294c34480ef06d6) (ReplayFast.packedGroup 5 0x112006c003003a006c0088019001e038400983e3074e14cc29c842b15ee11f40064013822201c4009401d8032003c11b810680372fbc008c003003200ac00840178062005a006c00d00e9006603c8229000600240074007800e006200bc00700f5005600382c48027004c003809d10e10046008800e8027001c5124005800e0012008c0071089002600a8007800e00240078010800f00240078006801b00345198a31098a27a2004c05b0146016c0018079001200b40284009807e2d4c004400d946a27b426084cf13dd001e00380330036007c097800d0196024a006c01d003e001c0978033001a008c56e889b0042005c4b182591289003600f8007025e00cc0068add0026012a006c01f000e04bc1d08033003600344aa85f9004201dc00b8961012e0c3c53988408047007c003812f0036031c01c80a9126e008c0778016804700cc4b1824d1289007600f8007025e01341d080070066006c28883d10bf22f042e080968033008c03d4015803a2772006c36106be2f0404b4007800e00fc008800d00b60092008c01f00da037a006c007075e006c0198a450a662a6c292800d028e00d2006c033003603cc2f8823f0be5001e1d78033000e00342998a9b01e60624323400d809a001c008800d0032009c00b807700c2037402983af0036157454f85570a1e142403e80ad002a040c18480c3090601fc023802e804f006c01080fd0ab633bc0274019801a001c019801b16c6036c06c8017048600b4089400d8022001c00f80190092001c006806300ae00cc00f80688023001c00882c30033333c0134011801e003400383af0066006c01680110ab614740148cef0085004600c800e801b10440264007800e08a4003805b069d001e008804d0a4e001c1bd851d0019001e02680110a4a006c51d80530066018c03080070a66062428f40078a4e0e0c1bf801b003e14bc288855d153e156c06680a708f613a41a380068023004402640138042005a008c8c1075e14d416c801b0bf21d0451c83af0a6a155c2ad805300362a7c2ae88c105b217e45a3801f0022018401783471952033401d80090026029c0548481012a00da008c01b11820ebc29a82d90bf2155c0298a9f0aba301422f80410a3a016c01283e100ba00e41a880cd0202004202ec3af0a6a155c2ad803b00ba0032020c01b0e82156c2ae83af19c601ac5ae8385002e010401d87cb0102019a01fc03f009900a601480f08087017c3c040378066007c098859e803b08342ff8043006e21d400d8033005a21f400e80c907fe3284434824d10dd010e10681b9035628944e08033005a28dc032803904ba010a032c1b9144a)) (q (ReplayFast.packedGroup 1 0x1640438c5910f5001e00c800f000e10840608011001601540758008800f0064008801d0036000c003800d06ca07dc00a4007801e001c29980170856) (ReplayFast.packedGroup 0 0xd5000600040078cef0009000600c80070056003c0088001007a)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16959 : (runProg 6 (evenMask 217) (s16959,get4 s16959 0) p16959).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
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
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1367 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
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
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2083 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2092 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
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
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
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
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2953 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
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
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [15, 33, 63] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h27 h29 h30 h64 h72 h78 h87 h91 h92 h93 h102 h124 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have u17 := (R (R (R (R Z4005 u8 8) u29 29) u72 72) u93 93)
  have u81 := (R (R (R (R Z4006 u8 8) u29 29) u72 72) u93 93)
  have u33 := (R (R (R (R Z4007 u8 8) u29 29) u72 72) u93 93)
  have u97 := (R (R (R (R Z4008 u8 8) u29 29) u72 72) u93 93)
  have u14 := (R (R (R (R (R Z4757 u8 8) u29 29) u72 72) u78 78) u93 93)
  have u38 := (R (R (R (R (R Z4851 u8 8) u29 29) u72 72) u93 93) u102 102)
  have u46 := (R u45 (R u38 (R u14 Z2338 14) 38) 45)
  have good : Claims4 f s16959 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R Z6777 u16 16),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u87 Z1190 87),Z7728,(R u87 Z1190 87),(R u87 Z1190 87)⟩,(R u113 Z2511 113),Z3712⟩,⟨⟨(R u65 Z239 65),(R Z7054 u16 16),(R u65 Z239 65),(R u65 Z239 65)⟩,(R u27 Z1416 27),(R u113 Z2726 113),(R (R Z4789 u8 8) u72 72)⟩,⟨⟨(R u109 Z657 109),(R Z7316 u16 16),(R u109 Z657 109),(R u109 Z657 109)⟩,Z1888,(R Z2968 u60 60),Z5043⟩,⟨⟨Z1022,Z7440,Z1022,Z1022⟩,(R u107 Z2234 107),Z3325,(R (R Z5708 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6906,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1227 u8 8),(R (R (R Z7786 u30 30) u64 64) u128 128),(R Z1227 u8 8),(R Z1227 u8 8)⟩,(R u113 Z2552 113),Z3794⟩,⟨⟨(R u1 Z414 1),(R Z7192 u92 92),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u27 Z1579 27),(R Z2785 u102 102),(R (R (R (R Z4854 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z776,(R Z7338 u16 16),Z776,Z776⟩,Z2046,Z2999,(R (R Z5262 u29 29) u93 93)⟩,⟨⟨(R u87 Z1072 87),(R (R (R Z7530 u64 64) u92 92) u128 128),(R u87 Z1072 87),(R u87 Z1072 87)⟩,(R u124 (R u107 Z2271 107) 124),Z3451,(R (R Z5748 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6931 u16 16) u64 64) u128 128),(R u1 Z91 1),(R u1 Z91 1)⟩,(R (R Z1304 u81 81) u91 91),(R u113 Z2614 113),Z3868⟩,⟨⟨Z500,Z7246,Z500,Z500⟩,Z1654,Z2841,(R (R Z4894 u8 8) u72 72)⟩,⟨⟨(R Z930 u81 81),(R (R Z7358 u16 16) u92 92),(R Z930 u81 81),(R Z930 u81 81)⟩,(R (R Z2098 u72 72) u102 102),(R u109 Z3134 109),(R (R Z5341 u29 29) u93 93)⟩,⟨⟨Z1126,(R (R Z7629 u64 64) u128 128),Z1126,Z1126⟩,(R u109 Z2320 109),Z3501,(R Z6040 u16 16)⟩⟩,⟨⟨⟨Z181,(R Z6973 u30 30),Z181,Z181⟩,Z1342,(R u124 Z2671 124),(R (R Z4746 u8 8) u72 72)⟩,⟨⟨(R Z559 u91 91),(R Z7293 u16 16),(R Z559 u91 91),(R Z559 u91 91)⟩,(R u43 Z1792 43),Z2872,Z4953⟩,⟨⟨Z998,(R (R (R Z7394 u16 16) u64 64) u128 128),Z998,Z998⟩,Z2201,(R Z3205 u128 128),(R (R Z5462 u29 29) u93 93)⟩,⟨⟨Z1146,Z7674,Z1146,Z1146⟩,(R u109 (R u107 Z2421 107) 109),Z3616,(R Z6556 u92 92)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z6796 u92 92),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u87 Z1194 87),(R (R (R (R Z7740 u30 30) u64 64) u92 92) u128 128),(R u87 Z1194 87),(R u87 Z1194 87)⟩,(R u49 Z2523 49),Z3733⟩,⟨⟨(R (R Z294 u72 72) u78 78),(R Z7173 u16 16),(R (R Z294 u72 72) u78 78),(R (R Z294 u72 72) u78 78)⟩,Z1425,(R u38 Z2748 38),(R (R (R (R Z4802 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R Z7321 u16 16),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z694 14) u16 16) u30 30) u46 46)⟩,(R u109 Z1936 109),(R u124 Z2973 124),Z5052⟩,⟨⟨Z1031,(R Z7449 u92 92),Z1031,Z1031⟩,(R u107 Z2239 107),Z3353,(R (R Z5715 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z6916 u64 64) u128 128),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z1232 87),Z7833,(R u87 Z1232 87),(R u87 Z1232 87)⟩,(R u113 Z2556 113),Z3818⟩,⟨⟨(R u65 Z440 65),Z7216,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u87 Z1607 87),(R Z2810 u23 23),(R (R Z4859 u8 8) u72 72)⟩,⟨⟨Z822,(R (R (R Z7342 u16 16) u64 64) u128 128),Z822,Z822⟩,(R u38 Z2051 38),(R u124 (R u107 Z3033 107) 124),(R (R Z5267 u29 29) u93 93)⟩,⟨⟨Z1096,Z7567,Z1096,Z1096⟩,(R u107 Z2275 107),Z3456,Z5775⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z6936 u92 92),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1309,(R Z2649 u60 60),Z3876⟩,⟨⟨(R Z507 u78 78),(R Z7255 u92 92),(R Z507 u78 78),(R Z507 u78 78)⟩,(R (R Z1676 u92 92) u128 128),Z2847,Z4921⟩,⟨⟨(R Z934 u81 81),(R (R Z7366 u16 16) u30 30),(R Z934 u81 81),(R Z934 u81 81)⟩,(R u45 (R u43 Z2103 43) 45),(R u109 Z3145 109),(R (R Z5369 u29 29) u93 93)⟩,⟨⟨Z1130,Z7640,Z1130,Z1130⟩,(R u109 Z2327 109),Z3519,(R Z6236 u16 16)⟩⟩,⟨⟨⟨(R Z190 u72 72),(R (R Z6991 u64 64) u128 128),(R Z190 u72 72),(R Z190 u72 72)⟩,Z1352,Z2677,(R (R Z4769 u8 8) u72 72)⟩,⟨⟨(R Z588 u16 16),(R (R Z7297 u16 16) u92 92),(R Z588 u16 16),(R Z588 u16 16)⟩,Z1837,(R Z2888 u128 128),Z4982⟩,⟨⟨Z1002,Z7406,Z1002,Z1002⟩,Z2205,Z3211,(R (R Z5599 u29 29) u93 93)⟩,⟨⟨(R u87 Z1178 87),(R (R Z7681 u64 64) u128 128),(R u87 Z1178 87),(R u87 Z1178 87)⟩,(R (R (R Z2458 u16 16) u46 46) u64 64),Z3632,(R (R (R Z6600 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z6828 u64 64) u128 128),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1214,(R Z7759 u92 92),Z1214,Z1214⟩,(R u49 Z2527 49),Z3760⟩,⟨⟨(R (R Z298 u78 78) u102 102),(R Z7177 u16 16),(R (R Z298 u78 78) u102 102),(R (R Z298 u78 78) u102 102)⟩,Z1563,Z2762,(R (R (R (R Z4827 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨(R Z746 u16 16),(R Z7327 u16 16),(R Z746 u16 16),(R Z746 u16 16)⟩,(R (R u38 Z1964 38) u46 46),(R u124 Z2984 124),Z5209⟩,⟨⟨Z1038,(R (R Z7478 u64 64) u128 128),Z1038,Z1038⟩,(R u43 Z2243 43),Z3384,(R (R Z5723 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z6920 u16 16),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1240,(R (R Z7845 u64 64) u128 128),Z1240,Z1240⟩,(R u49 Z2579 49),Z3829⟩,⟨⟨(R u14 Z471 14),Z7227,(R u14 Z471 14),(R u14 Z471 14)⟩,Z1625,(R u87 Z2820 87),(R (R Z4869 u8 8) u72 72)⟩,⟨⟨(R (R Z827 u72 72) u78 78),(R Z7348 u16 16),(R (R Z827 u72 72) u78 78),(R (R Z827 u72 72) u78 78)⟩,(R u38 Z2060 38),(R (R u124 Z3099 124) u128 128),Z5275⟩,⟨⟨Z1102,(R (R Z7577 u64 64) u128 128),Z1102,Z1102⟩,(R u45 Z2308 45),Z3467,Z5784⟩⟩,⟨⟨⟨Z141,Z6959,Z141,Z141⟩,Z1316,(R Z2653 u60 60),Z3881⟩,⟨⟨Z512,(R (R (R Z7264 u30 30) u64 64) u128 128),Z512,Z512⟩,(R Z1755 u33 33),Z2856,Z4932⟩,⟨⟨Z989,(R (R (R Z7376 u16 16) u64 64) u128 128),Z989,Z989⟩,(R u109 (R u107 Z2141 107) 109),(R (R (R Z3182 u30 30) u46 46) u64 64),Z5378⟩,⟨⟨Z1137,(R Z7648 u92 92),Z1137,Z1137⟩,(R u109 Z2361 109),Z3545,(R Z6280 u16 16)⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z7003 u30 30),(R u1 Z200 1),(R u1 Z200 1)⟩,(R Z1356 u92 92),(R u113 Z2708 113),(R (R Z4775 u8 8) u72 72)⟩,⟨⟨(R Z614 u92 92),(R Z7304 u16 16),(R Z614 u92 92),(R Z614 u92 92)⟩,Z1856,(R u49 Z2902 49),(R (R Z5006 u29 29) u93 93)⟩,⟨⟨Z1006,(R (R Z7422 u64 64) u128 128),Z1006,Z1006⟩,(R u43 Z2222 43),(R Z3260 u128 128),(R (R Z5606 u29 29) u93 93)⟩,⟨⟨(R u87 Z1182 87),(R (R Z7687 u64 64) u128 128),(R u87 Z1182 87),(R u87 Z1182 87)⟩,(R Z2486 u128 128),Z3639,(R Z6748 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R (R Z6862 u64 64) u128 128),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R Z1223 u23 23),(R (R (R Z7765 u64 64) u92 92) u128 128),(R Z1223 u23 23),(R Z1223 u23 23)⟩,(R u49 Z2532 49),Z3764⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R Z7186 u16 16),(R (R Z323 u8 8) u23 23),(R (R Z323 u8 8) u23 23)⟩,(R (R Z1570 u78 78) u93 93),(R Z2781 u102 102),(R (R Z4837 u8 8) u72 72)⟩,⟨⟨Z772,(R Z7332 u16 16),Z772,Z772⟩,Z2006,(R u124 Z2988 124),(R (R Z5236 u29 29) u93 93)⟩,⟨⟨(R (R (R Z1063 u17 17) u23 23) u29 29),(R Z7502 u92 92),(R (R (R Z1063 u17 17) u23 23) u29 29),(R (R (R Z1063 u17 17) u23 23) u29 29)⟩,(R u43 Z2249 43),Z3432,(R (R Z5742 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z6925 u16 16),(R u65 Z69 65),(R u65 Z69 65)⟩,(R (R Z1279 u17 17) u29 29),(R u113 Z2602 113),Z3848⟩,⟨⟨Z483,Z7235,Z483,Z483⟩,(R (R (R Z1649 u16 16) u30 30) u64 64),(R u87 Z2831 87),(R (R Z4875 u8 8) u72 72)⟩,⟨⟨(R Z907 u17 17),(R (R (R Z7353 u16 16) u30 30) u92 92),(R Z907 u17 17),(R Z907 u17 17)⟩,Z2080,(R (R u124 (R Z3103 u92 92) 124) u128 128),Z5302⟩,⟨⟨Z1111,(R Z7593 u92 92),Z1111,Z1111⟩,(R (R u45 Z2312 45) u46 46),Z3495,Z5839⟩⟩,⟨⟨⟨Z165,Z6967,Z165,Z165⟩,Z1323,(R u124 Z2663 124),(R (R Z4734 u8 8) u72 72)⟩,⟨⟨(R u107 Z542 107),Z7287,(R u107 Z542 107),(R u107 Z542 107)⟩,(R Z1781 u97 97),(R Z2864 u64 64),Z4943⟩,⟨⟨Z994,(R Z7389 u16 16),Z994,Z994⟩,(R Z2177 u46 46),Z3193,Z5410⟩,⟨⟨Z1142,(R Z7654 u30 30),Z1142,Z1142⟩,(R u45 (R u43 Z2395 43) 45),Z3553,Z6336⟩⟩,⟨⟨⟨(R u65 Z226 65),(R (R Z7026 u64 64) u128 128),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u27 Z1365 27),(R u113 Z2718 113),(R (R Z4782 u8 8) u72 72)⟩,⟨⟨Z618,(R Z7308 u16 16),Z618,Z618⟩,Z1882,Z2946,Z5015⟩,⟨⟨Z1016,Z7430,Z1016,Z1016⟩,(R u107 Z2228 107),Z3317,Z5613⟩,⟨⟨(R u87 Z1186 87),(R (R (R Z7704 u30 30) u64 64) u128 128),(R u87 Z1186 87),(R u87 Z1186 87)⟩,(R u49 (R (R Z2505 u17 17) u33 33) 49),Z3675,(R Z6767 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R (R Z6778 u16 16) u64 64) u128 128),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u87 Z1191 87),(R (R Z7729 u64 64) u128 128),(R u87 Z1191 87),(R u87 Z1191 87)⟩,(R u113 Z2515 113),Z3713⟩,⟨⟨Z247,(R Z7055 u16 16),Z247,Z247⟩,(R u27 Z1418 27),Z2731,(R (R Z4794 u8 8) u72 72)⟩,⟨⟨(R u109 Z659 109),(R Z7318 u16 16),(R u109 Z659 109),(R u109 Z659 109)⟩,Z1889,(R Z2970 u60 60),Z5046⟩,⟨⟨Z1025,Z7442,Z1025,Z1025⟩,(R u107 Z2236 107),Z3326,(R (R Z5711 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z6907 u92 92),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u87 Z1228 87),(R (R (R Z7790 u30 30) u64 64) u128 128),(R u87 Z1228 87),(R u87 Z1228 87)⟩,(R u113 Z2553 113),Z3795⟩,⟨⟨Z429,Z7200,Z429,Z429⟩,Z1582,(R Z2786 u102 102),(R (R (R (R Z4855 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z809,(R Z7339 u16 16),Z809,Z809⟩,Z2047,(R u43 (R u27 Z3018 27) 43),(R (R Z5263 u29 29) u93 93)⟩,⟨⟨Z1078,(R (R (R Z7538 u30 30) u64 64) u128 128),Z1078,Z1078⟩,(R u107 Z2272 107),Z3452,(R (R Z5749 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z100 1),Z6933,(R u1 Z100 1),(R u1 Z100 1)⟩,(R (R Z1305 u81 81) u93 93),(R u113 Z2616 113),Z3873⟩,⟨⟨Z501,(R (R Z7247 u64 64) u128 128),Z501,Z501⟩,Z1665,Z2843,(R (R Z4899 u8 8) u72 72)⟩,⟨⟨(R Z931 u81 81),(R (R Z7360 u16 16) u92 92),(R Z931 u81 81),(R Z931 u81 81)⟩,(R (R Z2099 u72 72) u102 102),(R u109 Z3137 109),(R (R Z5363 u29 29) u93 93)⟩,⟨⟨Z1127,(R Z7633 u92 92),Z1127,Z1127⟩,(R u109 Z2323 109),Z3505,Z6042⟩⟩,⟨⟨⟨Z187,Z6978,Z187,Z187⟩,Z1343,(R u124 Z2672 124),(R (R Z4747 u8 8) u72 72)⟩,⟨⟨Z565,(R Z7294 u16 16),Z565,Z565⟩,(R u43 Z1793 43),Z2876,(R (R Z4955 u29 29) u93 93)⟩,⟨⟨Z999,(R (R (R Z7397 u16 16) u64 64) u128 128),Z999,Z999⟩,Z2202,(R Z3206 u128 128),(R (R Z5463 u29 29) u93 93)⟩,⟨⟨Z1147,Z7675,Z1147,Z1147⟩,Z2435,Z3618,(R (R (R Z6597 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6801,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u87 Z1197 87),(R Z7741 u92 92),(R u87 Z1197 87),(R u87 Z1197 87)⟩,(R u49 Z2524 49),Z3756⟩,⟨⟨(R (R (R Z295 u72 72) u78 78) u102 102),(R Z7174 u16 16),(R (R (R Z295 u72 72) u78 78) u102 102),(R (R (R Z295 u72 72) u78 78) u102 102)⟩,Z1556,Z2749,(R (R Z4804 u8 8) u72 72)⟩,⟨⟨(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R Z7322 u16 16) u92 92),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z695 14) u16 16) u30 30) u46 46)⟩,(R u38 Z1955 38),(R u124 Z2975 124),(R (R Z5197 u29 29) u93 93)⟩,⟨⟨Z1034,(R Z7451 u92 92),Z1034,Z1034⟩,(R u107 Z2240 107),Z3357,(R (R Z5716 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z6917 u16 16),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u87 Z1234 87),Z7834,(R u87 Z1234 87),(R u87 Z1234 87)⟩,(R u113 Z2557 113),Z3821⟩,⟨⟨(R u65 Z446 65),(R Z7217 u92 92),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1608,Z2815,(R (R Z4861 u8 8) u72 72)⟩,⟨⟨(R (R Z824 u72 72) u78 78),(R (R Z7343 u16 16) u92 92),(R (R Z824 u72 72) u78 78),(R (R Z824 u72 72) u78 78)⟩,(R u38 Z2052 38),(R u107 Z3037 107),Z5271⟩,⟨⟨Z1098,(R Z7568 u92 92),Z1098,Z1098⟩,(R u124 (R u107 Z2276 107) 124),Z3460,Z5779⟩⟩,⟨⟨⟨(R u65 Z126 65),Z6942,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1310,(R Z2650 u60 60),Z3878⟩,⟨⟨(R Z508 u78 78),(R (R (R Z7256 u64 64) u92 92) u128 128),(R Z508 u78 78),(R Z508 u78 78)⟩,(R (R Z1677 u92 92) u128 128),Z2850,Z4922⟩,⟨⟨(R (R Z959 u17 17) u23 23),(R (R (R (R Z7369 u16 16) u30 30) u64 64) u128 128),(R (R Z959 u17 17) u23 23),(R (R Z959 u17 17) u23 23)⟩,(R u45 (R u43 Z2115 43) 45),Z3158,(R (R Z5371 u29 29) u93 93)⟩,⟨⟨Z1131,Z7641,Z1131,Z1131⟩,(R u109 Z2328 109),Z3521,(R Z6248 u16 16)⟩⟩,⟨⟨⟨(R Z192 u72 72),(R Z6997 u92 92),(R Z192 u72 72),(R Z192 u72 72)⟩,Z1353,(R u49 Z2682 49),(R (R Z4771 u8 8) u72 72)⟩,⟨⟨Z602,(R Z7299 u16 16),Z602,Z602⟩,Z1849,(R Z2890 u128 128),Z4985⟩,⟨⟨Z1003,(R (R Z7410 u64 64) u128 128),Z1003,Z1003⟩,Z2206,(R Z3232 u64 64),(R (R Z5602 u29 29) u93 93)⟩,⟨⟨(R u87 Z1179 87),Z7682,(R u87 Z1179 87),(R u87 Z1179 87)⟩,(R (R (R Z2459 u16 16) u46 46) u64 64),Z3633,(R Z6715 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6843 u92 92),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1216,(R Z7760 u92 92),Z1216,Z1216⟩,(R u49 Z2528 49),Z3761⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u102 102),(R (R Z7178 u16 16) u92 92),(R (R (R Z299 u72 72) u78 78) u102 102),(R (R (R Z299 u72 72) u78 78) u102 102)⟩,(R (R Z1566 u78 78) u93 93),Z2769,(R (R Z4828 u8 8) u72 72)⟩,⟨⟨(R Z747 u16 16),(R Z7328 u16 16),(R Z747 u16 16),(R Z747 u16 16)⟩,(R (R u38 Z1967 38) u46 46),(R u124 Z2985 124),(R (R Z5211 u29 29) u93 93)⟩,⟨⟨(R Z1039 u92 92),Z7484,(R Z1039 u92 92),(R Z1039 u92 92)⟩,(R u43 Z2244 43),Z3388,(R (R Z5733 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z6921 u16 16),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1242,(R (R Z7847 u64 64) u128 128),Z1242,Z1242⟩,(R u49 Z2588 49),Z3830⟩,⟨⟨(R u14 Z472 14),(R Z7228 u92 92),(R u14 Z472 14),(R u14 Z472 14)⟩,Z1630,(R u87 Z2822 87),(R (R Z4871 u8 8) u72 72)⟩,⟨⟨(R (R Z829 u72 72) u78 78),(R Z7349 u16 16),(R (R Z829 u72 72) u78 78),(R (R Z829 u72 72) u78 78)⟩,(R u38 Z2061 38),(R (R u124 (R Z3100 u92 92) 124) u128 128),Z5276⟩,⟨⟨Z1105,(R Z7578 u92 92),Z1105,Z1105⟩,(R u45 Z2309 45),Z3488,Z5785⟩⟩,⟨⟨⟨(R Z162 u8 8),Z6960,(R Z162 u8 8),(R Z162 u8 8)⟩,Z1317,(R Z2654 u60 60),Z3882⟩,⟨⟨(R u43 Z519 43),(R (R Z7282 u64 64) u128 128),(R u43 Z519 43),(R u43 Z519 43)⟩,(R (R Z1778 u97 97) u102 102),Z2859,Z4935⟩,⟨⟨Z990,(R Z7379 u16 16),Z990,Z990⟩,Z2155,(R (R Z3183 u30 30) u46 46),Z5386⟩,⟨⟨Z1138,(R Z7649 u92 92),Z1138,Z1138⟩,(R u45 (R u43 Z2383 43) 45),Z3546,Z6302⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z7005 u30 30),(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1359 u92 92),(R u113 Z2712 113),(R (R Z4777 u8 8) u72 72)⟩,⟨⟨(R Z615 u92 92),(R Z7305 u16 16),(R Z615 u92 92),(R Z615 u92 92)⟩,Z1875,(R u113 Z2928 113),(R (R Z5007 u29 29) u93 93)⟩,⟨⟨Z1007,Z7423,Z1007,Z1007⟩,(R u43 Z2224 43),(R Z3261 u128 128),(R (R Z5607 u29 29) u93 93)⟩,⟨⟨(R u87 Z1183 87),(R Z7693 u92 92),(R u87 Z1183 87),(R u87 Z1183 87)⟩,(R u49 Z2490 49),Z3641,(R Z6764 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),(R Z6901 u16 16),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R Z1224 u8 8) u23 23),(R (R (R Z7768 u64 64) u92 92) u128 128),(R (R Z1224 u8 8) u23 23),(R (R Z1224 u8 8) u23 23)⟩,(R u113 Z2549 113),Z3767⟩,⟨⟨(R u87 Z340 87),(R (R (R Z7187 u16 16) u64 64) u128 128),(R u87 Z340 87),(R u87 Z340 87)⟩,(R Z1571 u78 78),Z2782,(R (R (R (R Z4849 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z773,(R (R Z7333 u16 16) u92 92),Z773,Z773⟩,Z2017,Z2991,Z5237⟩,⟨⟨(R (R (R Z1064 u17 17) u23 23) u29 29),Z7507,(R (R (R Z1064 u17 17) u23 23) u29 29),(R (R (R Z1064 u17 17) u23 23) u29 29)⟩,(R u43 Z2251 43),Z3433,(R (R Z5743 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z6927 u16 16),(R u65 Z70 65),(R u65 Z70 65)⟩,Z1290,(R u113 Z2603 113),Z3854⟩,⟨⟨Z488,(R (R Z7237 u64 64) u128 128),Z488,Z488⟩,(R (R Z1650 u16 16) u64 64),(R u87 Z2833 87),(R (R Z4884 u8 8) u72 72)⟩,⟨⟨(R Z908 u17 17),(R (R Z7354 u16 16) u92 92),(R Z908 u17 17),(R Z908 u17 17)⟩,Z2083,(R (R u124 (R Z3104 u92 92) 124) u128 128),Z5305⟩,⟨⟨Z1114,(R Z7595 u92 92),Z1114,Z1114⟩,(R u109 Z2315 109),Z3496,Z5853⟩⟩,⟨⟨⟨(R Z166 u8 8),(R (R Z6970 u64 64) u128 128),(R Z166 u8 8),(R Z166 u8 8)⟩,Z1327,(R u124 Z2665 124),(R (R Z4736 u8 8) u72 72)⟩,⟨⟨(R u107 Z545 107),Z7288,(R u107 Z545 107),(R u107 Z545 107)⟩,(R (R Z1782 u97 97) u102 102),Z2867,Z4946⟩,⟨⟨Z995,(R Z7390 u16 16),Z995,Z995⟩,(R Z2178 u46 46),Z3202,Z5441⟩,⟨⟨Z1143,(R Z7656 u30 30),Z1143,Z1143⟩,(R u109 (R u107 Z2409 107) 109),Z3613,Z6452⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R Z7033 u64 64) u128 128),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u27 Z1366 27),(R u113 Z2719 113),(R (R Z4783 u8 8) u72 72)⟩,⟨⟨(R u45 (R u14 Z622 14) 45),(R Z7309 u16 16),(R u45 (R u14 Z622 14) 45),(R u45 (R u14 Z622 14) 45)⟩,Z1884,Z2953,Z5016⟩,⟨⟨Z1018,Z7432,Z1018,Z1018⟩,(R u107 Z2229 107),Z3320,Z5615⟩,⟨⟨(R u87 Z1187 87),Z7723,(R u87 Z1187 87),(R u87 Z1187 87)⟩,(R u113 Z2506 113),Z3680,(R (R Z6769 u16 16) u92 92)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R Z6792 u64 64) u128 128),(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u87 Z1192 87),(R (R Z7732 u64 64) u128 128),(R u87 Z1192 87),(R u87 Z1192 87)⟩,(R u113 (R (R Z2521 u81 81) u97 97) 113),Z3716⟩,⟨⟨(R u38 (R u14 Z265 14) 38),(R Z7056 u16 16),(R u38 (R u14 Z265 14) 38),(R u38 (R u14 Z265 14) 38)⟩,(R u27 Z1419 27),Z2734,(R (R Z4795 u8 8) u72 72)⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R Z7319 u16 16) u64 64) u128 128),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,(R u45 (R u38 Z1892 38) 45),Z2971,Z5049⟩,⟨⟨Z1027,(R (R Z7443 u64 64) u128 128),Z1027,Z1027⟩,(R u107 Z2237 107),Z3339,(R (R Z5712 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z43 1),Z6913,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z1229 87),(R (R (R Z7793 u30 30) u64 64) u128 128),(R u87 Z1229 87),(R u87 Z1229 87)⟩,(R u113 Z2554 113),Z3799⟩,⟨⟨(R u65 Z434 65),(R (R Z7201 u64 64) u128 128),(R u65 Z434 65),(R u65 Z434 65)⟩,(R u27 Z1591 27),Z2787,(R (R (R (R Z4857 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z810,(R Z7340 u16 16),Z810,Z810⟩,Z2048,(R u124 (R u107 Z3028 107) 124),(R (R Z5264 u29 29) u93 93)⟩,⟨⟨(R (R Z1093 u81 81) u93 93),(R (R Z7545 u64 64) u128 128),(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,(R u107 Z2273 107),Z3454,(R (R Z5752 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z6934,(R u1 Z104 1),(R u1 Z104 1)⟩,(R (R (R Z1306 u81 81) u91 91) u93 93),(R u113 Z2617 113),Z3874⟩,⟨⟨Z505,(R (R Z7248 u30 30) u92 92),Z505,Z505⟩,(R (R Z1673 u92 92) u128 128),Z2844,(R (R Z4900 u8 8) u72 72)⟩,⟨⟨(R Z932 u81 81),(R (R (R (R Z7361 u16 16) u64 64) u92 92) u128 128),(R Z932 u81 81),(R Z932 u81 81)⟩,(R Z2100 u72 72),(R u109 Z3139 109),(R (R Z5367 u29 29) u93 93)⟩,⟨⟨Z1128,Z7638,Z1128,Z1128⟩,(R u109 Z2325 109),Z3506,Z6044⟩⟩,⟨⟨⟨(R Z188 u72 72),(R (R Z6981 u64 64) u128 128),(R Z188 u72 72),(R Z188 u72 72)⟩,Z1350,Z2673,(R (R Z4749 u8 8) u72 72)⟩,⟨⟨Z579,(R Z7295 u16 16),Z579,Z579⟩,(R u107 Z1815 107),Z2878,Z4965⟩,⟨⟨Z1000,Z7399,Z1000,Z1000⟩,Z2203,(R Z3207 u128 128),Z5494⟩,⟨⟨(R u87 Z1175 87),Z7678,(R u87 Z1175 87),(R u87 Z1175 87)⟩,(R (R Z2456 u46 46) u64 64),Z3619,(R (R (R Z6598 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6819 u92 92),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1201,(R (R (R Z7747 u64 64) u92 92) u128 128),Z1201,Z1201⟩,(R u49 Z2525 49),Z3758⟩,⟨⟨(R (R Z296 u72 72) u102 102),(R Z7175 u16 16),(R (R Z296 u72 72) u102 102),(R (R Z296 u72 72) u102 102)⟩,Z1558,(R u38 Z2750 38),(R (R Z4809 u8 8) u72 72)⟩,⟨⟨(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R Z7323 u16 16) u30 30),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46),(R (R (R (R u14 Z697 14) u16 16) u30 30) u46 46)⟩,(R u38 Z1959 38),(R u124 Z2976 124),Z5202⟩,⟨⟨(R Z1036 u92 92),(R (R (R Z7452 u64 64) u92 92) u128 128),(R Z1036 u92 92),(R Z1036 u92 92)⟩,(R u107 Z2241 107),Z3359,(R (R Z5719 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z6918 u16 16),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u87 Z1236 87),Z7837,(R u87 Z1236 87),(R u87 Z1236 87)⟩,(R u113 Z2558 113),Z3823⟩,⟨⟨Z455,Z7223,Z455,Z455⟩,(R u87 Z1618 87),(R u87 Z2817 87),(R (R Z4864 u8 8) u72 72)⟩,⟨⟨(R (R Z825 u72 72) u78 78),(R Z7345 u16 16),(R (R Z825 u72 72) u78 78),(R (R Z825 u72 72) u78 78)⟩,Z2055,(R u107 Z3042 107),Z5272⟩,⟨⟨Z1099,(R Z7569 u30 30),Z1099,Z1099⟩,(R u107 Z2277 107),Z3462,Z5781⟩⟩,⟨⟨⟨(R u65 Z128 65),Z6944,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1311,Z2651,Z3879⟩,⟨⟨(R Z510 u78 78),(R Z7258 u30 30),(R Z510 u78 78),(R Z510 u78 78)⟩,Z1731,Z2852,(R (R Z4926 u29 29) u93 93)⟩,⟨⟨(R u87 Z969 87),(R Z7372 u16 16),(R u87 Z969 87),(R u87 Z969 87)⟩,(R u109 (R u107 Z2129 107) 109),(R (R Z3179 u46 46) u64 64),(R (R Z5372 u29 29) u93 93)⟩,⟨⟨Z1132,(R (R Z7642 u64 64) u128 128),Z1132,Z1132⟩,(R u109 Z2356 109),Z3524,(R Z6270 u16 16)⟩⟩,⟨⟨⟨(R Z193 u72 72),(R Z6999 u92 92),(R Z193 u72 72),(R Z193 u72 72)⟩,(R Z1354 u92 92),(R u49 Z2688 49),(R (R (R (R Z4773 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨(R Z612 u92 92),(R Z7301 u16 16),(R Z612 u92 92),(R Z612 u92 92)⟩,Z1850,(R Z2891 u128 128),Z4986⟩,⟨⟨Z1004,Z7411,Z1004,Z1004⟩,(R u43 Z2213 43),(R Z3234 u64 64),(R (R Z5603 u29 29) u93 93)⟩,⟨⟨(R u87 Z1180 87),(R (R Z7684 u64 64) u128 128),(R u87 Z1180 87),(R u87 Z1180 87)⟩,(R Z2482 u128 128),Z3635,(R (R Z6730 u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R Z6847 u64 64) u92 92) u128 128),(R (R (R u65 Z34 65) u81 81) u97 97),(R (R (R u65 Z34 65) u81 81) u97 97)⟩,⟨Z1219,(R Z7763 u92 92),Z1219,Z1219⟩,(R u49 Z2529 49),Z3762⟩,⟨⟨Z300,(R Z7183 u16 16),Z300,Z300⟩,(R (R Z1568 u78 78) u93 93),Z2775,(R (R Z4834 u8 8) u72 72)⟩,⟨⟨Z756,(R Z7330 u16 16),Z756,Z756⟩,(R (R u38 Z1969 38) u46 46),(R u124 Z2986 124),Z5216⟩,⟨⟨(R Z1040 u92 92),(R (R Z7485 u64 64) u128 128),(R Z1040 u92 92),(R Z1040 u92 92)⟩,(R u43 Z2246 43),Z3403,(R (R Z5738 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z6922 u16 16) u92 92),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1245,(R (R Z7850 u64 64) u128 128),Z1245,Z1245⟩,(R u49 Z2590 49),Z3843⟩,⟨⟨Z475,Z7233,Z475,Z475⟩,(R (R Z1646 u16 16) u30 30),(R u87 Z2823 87),(R (R Z4872 u8 8) u72 72)⟩,⟨⟨(R Z905 u17 17),(R Z7351 u16 16),(R Z905 u17 17),(R Z905 u17 17)⟩,(R u38 Z2063 38),(R (R u124 (R Z3101 u92 92) 124) u128 128),Z5298⟩,⟨⟨Z1107,Z7584,Z1107,Z1107⟩,(R u45 Z2310 45),Z3489,Z5798⟩⟩,⟨⟨⟨(R Z163 u8 8),(R Z6961 u92 92),(R Z163 u8 8),(R Z163 u8 8)⟩,Z1321,(R u124 Z2659 124),Z3885⟩,⟨⟨(R u43 (R u27 Z522 27) 43),Z7283,(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,(R (R Z1779 u97 97) u102 102),(R Z2861 u64 64),Z4939⟩,⟨⟨Z991,(R (R (R Z7382 u16 16) u64 64) u128 128),Z991,Z991⟩,Z2175,(R (R (R Z3184 u30 30) u46 46) u64 64),Z5399⟩,⟨⟨Z1139,(R Z7650 u92 92),Z1139,Z1139⟩,(R u45 (R u43 Z2393 43) 45),Z3547,Z6304⟩⟩,⟨⟨⟨(R u65 Z221 65),(R (R (R Z7008 u30 30) u64 64) u128 128),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u27 Z1361 27),(R u113 Z2713 113),(R (R Z4779 u8 8) u72 72)⟩,⟨⟨(R Z616 u92 92),(R (R (R Z7306 u16 16) u64 64) u128 128),(R Z616 u92 92),(R Z616 u92 92)⟩,Z1876,(R u113 Z2934 113),(R (R Z5008 u29 29) u93 93)⟩,⟨⟨Z1008,(R Z7424 u92 92),Z1008,Z1008⟩,(R u43 Z2225 43),(R Z3262 u128 128),Z5611⟩,⟨⟨(R u87 Z1184 87),(R Z7695 u92 92),(R u87 Z1184 87),(R u87 Z1184 87)⟩,(R u49 Z2495 49),Z3671,(R Z6765 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z6904,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R Z1225 u8 8) u23 23),(R (R (R Z7775 u30 30) u64 64) u128 128),(R (R Z1225 u8 8) u23 23),(R (R Z1225 u8 8) u23 23)⟩,(R u113 Z2550 113),Z3773⟩,⟨⟨(R u87 Z343 87),Z7190,(R u87 Z343 87),(R u87 Z343 87)⟩,Z1572,(R Z2783 u102 102),(R (R (R (R Z4852 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z774,(R (R Z7334 u16 16) u30 30),Z774,Z774⟩,Z2032,Z2992,(R (R Z5258 u29 29) u93 93)⟩,⟨⟨(R (R Z1065 u17 17) u23 23),(R (R Z7511 u64 64) u128 128),(R (R Z1065 u17 17) u23 23),(R (R Z1065 u17 17) u23 23)⟩,(R u107 Z2269 107),Z3434,(R (R Z5745 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z6928 u16 16),(R u65 Z71 65),(R u65 Z71 65)⟩,(R (R (R Z1301 u81 81) u91 91) u93 93),(R u113 Z2604 113),Z3861⟩,⟨⟨Z489,(R Z7238 u92 92),Z489,Z489⟩,(R (R (R Z1651 u16 16) u30 30) u64 64),Z2834,(R (R Z4885 u8 8) u72 72)⟩,⟨⟨Z920,(R (R Z7356 u16 16) u92 92),Z920,Z920⟩,Z2092,Z3105,Z5306⟩,⟨⟨Z1124,(R Z7601 u30 30),Z1124,Z1124⟩,(R u109 Z2316 109),Z3498,Z5859⟩⟩,⟨⟨⟨(R Z167 u8 8),Z6971,(R Z167 u8 8),(R Z167 u8 8)⟩,Z1338,(R u124 Z2668 124),(R (R Z4738 u8 8) u72 72)⟩,⟨⟨(R u107 Z547 107),(R (R Z7289 u64 64) u128 128),(R u107 Z547 107),(R u107 Z547 107)⟩,Z1784,Z2869,Z4947⟩,⟨⟨Z996,(R (R (R Z7391 u16 16) u64 64) u128 128),Z996,Z996⟩,Z2195,Z3203,(R (R Z5454 u29 29) u93 93)⟩,⟨⟨Z1144,(R (R (R Z7659 u30 30) u64 64) u128 128),Z1144,Z1144⟩,(R u109 (R u107 Z2419 107) 109),Z3614,(R Z6456 u92 92)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z7036 u64 64) u128 128),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u27 Z1367 27),(R u113 Z2720 113),(R (R Z4786 u8 8) u72 72)⟩,⟨⟨(R u45 (R u14 Z625 14) 45),(R (R Z7310 u16 16) u92 92),(R u45 (R u14 Z625 14) 45),(R u45 (R u14 Z625 14) 45)⟩,Z1886,Z2964,Z5017⟩,⟨⟨Z1019,(R (R Z7433 u64 64) u128 128),Z1019,Z1019⟩,(R u107 Z2230 107),Z3322,Z5645⟩,⟨⟨(R u87 Z1188 87),Z7724,(R u87 Z1188 87),(R u87 Z1188 87)⟩,(R u113 Z2507 113),Z3708,(R Z6774 u16 16)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),Z6794,(R (R (R u1 Z18 1) u17 17) u33 33),(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R u87 Z1193 87),(R (R Z7735 u30 30) u92 92),(R u87 Z1193 87),(R u87 Z1193 87)⟩,Z2522,Z3718⟩,⟨⟨(R u38 (R u14 Z267 14) 38),(R (R (R Z7144 u30 30) u64 64) u128 128),(R u38 (R u14 Z267 14) 38),(R u38 (R u14 Z267 14) 38)⟩,(R u27 Z1421 27),(R u38 Z2742 38),(R (R Z4797 u8 8) u72 72)⟩,⟨⟨(R (R (R u14 Z693 14) u16 16) u46 46),(R Z7320 u16 16),(R (R (R u14 Z693 14) u16 16) u46 46),(R (R (R u14 Z693 14) u16 16) u46 46)⟩,(R u109 Z1930 109),(R Z2972 u60 60),Z5050⟩,⟨⟨Z1028,(R Z7448 u92 92),Z1028,Z1028⟩,(R u107 Z2238 107),Z3351,(R (R Z5713 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6915,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z1231 87),(R (R (R Z7795 u30 30) u64 64) u128 128),(R u87 Z1231 87),(R u87 Z1231 87)⟩,(R u113 Z2555 113),Z3800⟩,⟨⟨(R u65 Z437 65),Z7215,(R u65 Z437 65),(R u65 Z437 65)⟩,(R u87 Z1606 87),Z2795,(R (R (R (R Z4858 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z813,(R Z7341 u16 16),Z813,Z813⟩,Z2049,(R u124 (R u107 Z3031 107) 124),(R (R Z5266 u29 29) u93 93)⟩,⟨⟨Z1095,(R (R Z7563 u64 64) u128 128),Z1095,Z1095⟩,(R u124 (R u107 Z2274 107) 124),Z3455,Z5774⟩⟩,⟨⟨⟨(R u65 Z115 65),Z6935,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1307,Z2628,Z3875⟩,⟨⟨(R Z506 u78 78),(R Z7253 u92 92),(R Z506 u78 78),(R Z506 u78 78)⟩,(R (R Z1674 u92 92) u128 128),Z2846,(R (R Z4903 u8 8) u72 72)⟩,⟨⟨(R Z933 u81 81),(R (R Z7362 u16 16) u30 30),(R Z933 u81 81),(R Z933 u81 81)⟩,(R (R Z2101 u72 72) u102 102),(R u109 Z3143 109),(R (R Z5368 u29 29) u93 93)⟩,⟨⟨Z1129,Z7639,Z1129,Z1129⟩,(R u109 Z2326 109),Z3517,(R Z6234 u16 16)⟩⟩,⟨⟨⟨(R Z189 u72 72),Z6988,(R Z189 u72 72),(R Z189 u72 72)⟩,Z1351,(R u124 Z2674 124),(R (R Z4750 u8 8) u72 72)⟩,⟨⟨Z585,(R Z7296 u16 16),Z585,Z585⟩,(R Z1833 u97 97),Z2885,(R (R Z4980 u29 29) u93 93)⟩,⟨⟨Z1001,(R Z7401 u92 92),Z1001,Z1001⟩,Z2204,(R Z3210 u128 128),(R (R Z5598 u29 29) u93 93)⟩,⟨⟨(R u87 Z1177 87),Z7679,(R u87 Z1177 87),(R u87 Z1177 87)⟩,(R (R Z2457 u16 16) u46 46),Z3620,(R (R (R Z6599 u30 30) u64 64) u128 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6824,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1212,(R (R (R Z7758 u64 64) u92 92) u128 128),Z1212,Z1212⟩,(R u49 Z2526 49),Z3759⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u102 102),(R Z7176 u16 16),(R (R (R Z297 u72 72) u78 78) u102 102),(R (R (R Z297 u72 72) u78 78) u102 102)⟩,Z1560,(R u38 Z2754 38),(R (R Z4811 u8 8) u72 72)⟩,⟨⟨Z724,(R Z7325 u16 16),Z724,Z724⟩,(R u38 Z1962 38),(R u124 Z2983 124),Z5206⟩,⟨⟨(R Z1037 u92 92),(R (R (R Z7460 u30 30) u64 64) u128 128),(R Z1037 u92 92),(R Z1037 u92 92)⟩,Z2242,Z3382,(R (R Z5720 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z6919 u16 16),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1238,Z7843,Z1238,Z1238⟩,(R u49 Z2576 49),Z3825⟩,⟨⟨Z459,Z7225,Z459,Z459⟩,(R (R Z1621 u91 91) u93 93),Z2818,(R (R Z4866 u8 8) u72 72)⟩,⟨⟨(R Z826 u78 78),(R Z7347 u16 16),(R Z826 u78 78),(R Z826 u78 78)⟩,Z2057,(R u124 Z3080 124),Z5273⟩,⟨⟨Z1101,Z7574,Z1101,Z1101⟩,(R u124 (R u107 Z2278 107) 124),Z3465,Z5782⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z6945 u64 64) u128 128),(R u65 Z130 65),(R u65 Z130 65)⟩,Z1315,(R Z2652 u60 60),Z3880⟩,⟨⟨(R Z511 u78 78),(R Z7260 u30 30),(R Z511 u78 78),(R Z511 u78 78)⟩,(R u38 Z1742 38),Z2853,Z4931⟩,⟨⟨(R (R Z986 u81 81) u91 91),(R Z7375 u16 16),(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,(R u109 (R u107 Z2140 107) 109),(R (R (R Z3181 u30 30) u46 46) u64 64),Z5377⟩,⟨⟨Z1133,(R Z7647 u92 92),Z1133,Z1133⟩,(R u109 Z2358 109),Z3525,(R Z6272 u16 16)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R (R (R Z7000 u64 64) u92 92) u128 128),(R u1 Z195 1),(R u1 Z195 1)⟩,(R Z1355 u92 92),(R u49 Z2694 49),(R (R Z4774 u8 8) u72 72)⟩,⟨⟨Z613,(R Z7303 u16 16),Z613,Z613⟩,Z1853,(R Z2892 u128 128),(R (R Z5002 u29 29) u93 93)⟩,⟨⟨Z1005,Z7419,Z1005,Z1005⟩,(R u43 Z2214 43),(R Z3258 u128 128),(R (R Z5604 u29 29) u93 93)⟩,⟨⟨(R u87 Z1181 87),(R (R Z7686 u64 64) u128 128),(R u87 Z1181 87),(R u87 Z1181 87)⟩,(R Z2484 u128 128),Z3637,(R Z6732 u16 16)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R (R Z6855 u30 30) u64 64) u128 128),Z35,Z35⟩,⟨(R (R Z1222 u8 8) u23 23),(R Z7764 u92 92),(R (R Z1222 u8 8) u23 23),(R (R Z1222 u8 8) u23 23)⟩,(R u49 Z2530 49),Z3763⟩,⟨⟨(R (R Z321 u8 8) u23 23),(R Z7184 u16 16),(R (R Z321 u8 8) u23 23),(R (R Z321 u8 8) u23 23)⟩,(R (R Z1569 u78 78) u93 93),Z2778,(R (R Z4836 u8 8) u72 72)⟩,⟨⟨Z758,(R (R (R Z7331 u16 16) u64 64) u128 128),Z758,Z758⟩,Z1996,(R u124 Z2987 124),Z5221⟩,⟨⟨(R Z1041 u92 92),(R (R Z7488 u64 64) u128 128),(R Z1041 u92 92),(R Z1041 u92 92)⟩,(R u43 Z2247 43),Z3418,(R (R Z5739 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z6923 u16 16) u30 30),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1253 u72 72),(R (R Z7851 u64 64) u128 128),(R Z1253 u72 72),(R Z1253 u72 72)⟩,(R u49 Z2591 49),Z3847⟩,⟨⟨(R u14 Z478 14),Z7234,(R u14 Z478 14),(R u14 Z478 14)⟩,(R (R (R Z1648 u16 16) u30 30) u64 64),(R u87 Z2828 87),(R (R Z4874 u8 8) u72 72)⟩,⟨⟨(R Z906 u17 17),(R (R (R Z7352 u16 16) u64 64) u128 128),(R Z906 u17 17),(R Z906 u17 17)⟩,Z2066,(R u124 (R Z3102 u92 92) 124),Z5299⟩,⟨⟨Z1108,Z7586,Z1108,Z1108⟩,(R u45 Z2311 45),Z3491,Z5803⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z6962 u30 30),(R Z164 u8 8),(R Z164 u8 8)⟩,Z1322,(R u124 Z2662 124),Z3886⟩,⟨⟨(R u43 (R u27 Z531 27) 43),Z7284,(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,(R (R Z1780 u97 97) u102 102),(R Z2862 u64 64),(R (R Z4941 u29 29) u93 93)⟩,⟨⟨Z993,(R Z7388 u16 16),Z993,Z993⟩,(R Z2176 u46 46),Z3191,Z5408⟩,⟨⟨Z1140,(R (R (R Z7651 u64 64) u92 92) u128 128),Z1140,Z1140⟩,(R u45 (R u43 Z2394 43) 45),Z3550,Z6334⟩⟩,⟨⟨⟨(R u65 Z225 65),(R (R Z7021 u64 64) u128 128),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u27 Z1362 27),(R u113 Z2714 113),(R (R Z4780 u8 8) u72 72)⟩,⟨⟨(R Z617 u92 92),(R Z7307 u16 16),(R Z617 u92 92),(R Z617 u92 92)⟩,Z1879,(R u113 Z2937 113),(R (R Z5010 u29 29) u93 93)⟩,⟨⟨Z1009,Z7429,Z1009,Z1009⟩,(R u107 Z2226 107),Z3263,Z5612⟩,⟨⟨(R u87 Z1185 87),(R (R (R Z7696 u64 64) u92 92) u128 128),(R u87 Z1185 87),(R u87 Z1185 87)⟩,(R u49 Z2496 49),Z3672,(R Z6766 u16 16)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6905,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1226 u8 8) u23 23),(R (R (R Z7781 u30 30) u64 64) u128 128),(R (R Z1226 u8 8) u23 23),(R (R Z1226 u8 8) u23 23)⟩,(R u113 Z2551 113),Z3793⟩,⟨⟨(R u87 Z346 87),Z7191,(R u87 Z346 87),(R u87 Z346 87)⟩,(R u27 Z1578 27),(R Z2784 u102 102),(R (R (R (R Z4853 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨Z775,(R Z7336 u16 16),Z775,Z775⟩,Z2044,Z2997,(R (R Z5259 u29 29) u93 93)⟩,⟨⟨(R (R Z1067 u17 17) u29 29),(R Z7526 u92 92),(R (R Z1067 u17 17) u29 29),(R (R Z1067 u17 17) u29 29)⟩,(R u107 Z2270 107),Z3439,(R (R Z5746 u29 29) u93 93)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R Z6930 u16 16),(R u1 Z89 1),(R u1 Z89 1)⟩,(R (R (R Z1302 u81 81) u91 91) u93 93),(R u113 Z2605 113),Z3866⟩,⟨⟨Z499,Z7244,Z499,Z499⟩,Z1653,Z2840,(R (R Z4892 u8 8) u72 72)⟩,⟨⟨Z921,(R (R Z7357 u16 16) u92 92),Z921,Z921⟩,(R (R Z2097 u72 72) u102 102),(R u45 Z3108 45),(R (R Z5316 u29 29) u93 93)⟩,⟨⟨Z1125,(R (R (R Z7604 u30 30) u64 64) u128 128),Z1125,Z1125⟩,(R u109 Z2317 109),Z3500,(R Z6038 u16 16)⟩⟩,⟨⟨⟨Z175,(R Z6972 u92 92),Z175,Z175⟩,Z1339,(R u124 Z2669 124),(R (R (R (R Z4740 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨(R u107 Z551 107),(R (R Z7292 u64 64) u128 128),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u43 Z1789 43),Z2870,Z4951⟩,⟨⟨Z997,(R Z7392 u16 16),Z997,Z997⟩,Z2199,Z3204,(R (R Z5459 u29 29) u93 93)⟩,⟨⟨Z1145,Z7673,Z1145,Z1145⟩,(R u109 (R u107 Z2420 107) 109),Z3615,Z6520⟩⟩,⟨⟨⟨(R u65 Z237 65),(R Z7053 u16 16),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u27 Z1414 27),(R u113 Z2725 113),(R (R (R (R Z4788 u8 8) u29 29) u72 72) u93 93)⟩,⟨⟨(R u45 (R u14 Z627 14) 45),(R Z7315 u16 16),(R u45 (R u14 Z627 14) 45),(R u45 (R u14 Z627 14) 45)⟩,Z1887,Z2965,Z5042⟩,⟨⟨Z1021,(R Z7434 u92 92),Z1021,Z1021⟩,(R u107 Z2233 107),Z3324,Z5646⟩,⟨⟨(R u87 Z1189 87),Z7727,(R u87 Z1189 87),(R u87 Z1189 87)⟩,(R u113 Z2508 113),Z3710,(R Z6775 u16 16)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16959 ok16959)
