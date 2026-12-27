import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s36608 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3309861) (lf 57349) (lf 57349)) (node (lf 87421577519247) (lf 954870335466537012) (lf 87421577519247) (lf 87421577519247)) (node (lf 175926223028272) (lf 918826688060915740) (lf 175926223028272) (lf 175926223028272)) (node (lf 876645) (lf 9371873840927309676616) (lf 876645) (lf 876645))) (node (node (lf 79791760605869319544422404) (lf 3375445) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 57727112241161) (lf 1008919579315667022) (lf 57727112241161) (lf 57727112241161)) (node (lf 114912455598217) (lf 7084324430306089467934) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 9961593097067841052682) (lf 3539325) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 104465014505614) (lf 810727101656629264) (lf 104465014505614) (lf 104465014505614)) (node (lf 14027448525) (lf 1008898681950650408) (lf 14027448525) (lf 14027448525)) (node (lf 7852679221) (lf 7674728318260832927758) (lf 7852679221) (lf 7852679221))) (node (node (lf 117110136283269) (lf 123156241842204) (lf 117110136283269) (lf 117110136283269)) (node (lf 1396149973103820838) (lf 7084306412609045069848) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 15101272277) (lf 9298023803242437673012) (lf 15101272277) (lf 15101272277)) (node (lf 9408965512754617893054) (lf 1099008062188847212) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 1204363) (lf 3162419) (lf 1204363) (lf 1204363)) (node (lf 1008894837821472912) (lf 113262784528442) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 1630403) (lf 954862082686615580) (lf 1630403) (lf 1630403)) (node (lf 1925315) (lf 9298167936022699835476) (lf 1925315) (lf 1925315))) (node (node (lf 6198790635083801870468) (lf 3375457) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168319113) (lf 1144037459110920259) (lf 101716168319113) (lf 101716168319113)) (node (lf 13758980235) (lf 900806791725006878) (lf 13758980235) (lf 13758980235)) (node (lf 13429720636300764741676) (lf 8707800026287440527368) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 9346855575561) (lf 878294295977984016) (lf 9346855575561) (lf 9346855575561)) (node (lf 3959857203) (lf 7379562399781945344016) (lf 3959857203) (lf 3959857203)) (node (lf 14027399313) (lf 9298167911833444024360) (lf 14027399313) (lf 14027399313)) (node (lf 1135041812513980596) (lf 9002839851673342902292) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 10268893319) (lf 927848736225869854) (lf 10268893319) (lf 10268893319)) (node (lf 3825639465) (lf 8264952076524132401176) (lf 3825639465) (lf 3825639465)) (node (lf 104576584825608356753915930) (lf 918839882200645690) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 3252619) (lf 8560118002699601379364) (lf 3252619) (lf 3252619)))) (node (node (node (lf 10000343173) (lf 3522875) (lf 10000343173) (lf 10000343173)) (node (lf 88255274414891845003001860) (lf 918839888039215168) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172896167502018) (lf 1008911876090232860) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 90165523906596) (lf 16443580645) (lf 16443580645))) (node (node (lf 13624500363) (lf 3178861) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 9371630615761105649680) (lf 15772000427) (lf 15772000427)) (node (lf 130306960629957) (lf 9298059819944828796958) (lf 130306960629957) (lf 130306960629957)) (node (lf 1648386740300103782) (lf 1062937482385784844) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 7674566190327676371080) (lf 107212584484888) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 64324987412517) (lf 9371873810140984098832) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002018649834406084) (lf 7527136367765052981292) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2056315) (lf 882796797167697958) (lf 2056315) (lf 2056315))) (node (node (lf 101715631349909) (lf 1008913530189774888) (lf 101715631349909) (lf 101715631349909)) (node (lf 11585104751532957843482) (lf 9371810764144247308312) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 8389369941) (lf 954876376337989690) (lf 8389369941) (lf 8389369941)) (node (lf 3293455) (lf 882806686598234160) (lf 3293455) (lf 3293455)))) (node (node (node (lf 10134560903) (lf 3342663) (lf 10134560903) (lf 10134560903)) (node (lf 6912548903) (lf 1144019869408149568) (lf 6912548903) (lf 6912548903)) (node (lf 13893165191) (lf 1008922871206674460) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 747685508200841224) (lf 16040911015) (lf 16040911015))) (node (node (lf 112711552835723) (lf 3252619) (lf 112711552835723) (lf 112711552835723)) (node (lf 130303739125901) (lf 9297870661063897497616) (lf 130303739125901) (lf 130303739125901)) (node (lf 8781650092566125297806) (lf 7379472340983537303592) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1958097) (lf 1062926485121531916) (lf 1958097) (lf 1958097))) (node (node (lf 15944596496389) (lf 1144021517937393688) (lf 15944596496389) (lf 15944596496389)) (node (lf 12416622757) (lf 954846689523630104) (lf 12416622757) (lf 12416622757)) (node (lf 1827015) (lf 9298167914032467279916) (lf 1827015) (lf 1827015)) (node (lf 14020088513050675347548) (lf 114359947362352) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10671579283) (lf 927848737165393964) (lf 10671579283) (lf 10671579283)) (node (lf 8523358271) (lf 9372080980121890029592) (lf 8523358271) (lf 8523358271)) (node (lf 1843423) (lf 7600977398250670227520) (lf 1843423) (lf 1843423)) (node (lf 3375389) (lf 9002947957855609290808) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 155659) (lf 3227943) (lf 155659) (lf 155659)) (node (lf 8191210140627843072142) (lf 1008913530995081268) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 12953575585) (lf 1144006672784883740) (lf 12953575585) (lf 12953575585)) (node (lf 942187) (lf 9372081006510169096264) (lf 942187) (lf 942187))) (node (node (lf 92918464454791) (lf 3490133) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 1008922875703066708) (lf 57728185999397) (lf 57728185999397)) (node (lf 8560262142083443769540) (lf 8264916051025648255006) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7181262891) (lf 801715503818473480) (lf 7181262891) (lf 7181262891))) (node (node (lf 9731956871) (lf 3441023) (lf 9731956871) (lf 9731956871)) (node (lf 130854635749518) (lf 7600869285471334072336) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858284177) (lf 7527136365566029725736) (lf 114912858284177) (lf 114912858284177)) (node (lf 8389566517) (lf 87970862727188) (lf 8389566517) (lf 8389566517))) (node (node (lf 954862087049461892) (lf 139646432731164) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 1515577) (lf 6641602569237720039448) (lf 1515577) (lf 1515577)) (node (lf 15101272217) (lf 7822338320538517733428) (lf 15101272217) (lf 15101272217)) (node (lf 2089185) (lf 765702099828031524) (lf 2089185) (lf 2089185)))) (node (node (node (lf 1597587) (lf 3309875) (lf 1597587) (lf 1597587)) (node (lf 303139) (lf 116561319460922) (lf 303139) (lf 303139)) (node (lf 55531042054213) (lf 105557411708956) (lf 55531042054213) (lf 55531042054213)) (node (lf 8929278100447367282850) (lf 936823494854443016) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1138699) (lf 3514795) (lf 1138699) (lf 1138699)) (node (lf 828755251310133384) (lf 1144052856904466556) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 59928551710733) (lf 1008893184392511518) (lf 59928551710733) (lf 59928551710733)) (node (lf 16980484325) (lf 7674485122781442850828) (lf 16980484325) (lf 16980484325))) (node (node (lf 26939175837705) (lf 79169333968912) (lf 26939175837705) (lf 26939175837705)) (node (lf 92487031319405306755432466) (lf 9298023783451228373008) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 942163) (lf 8264952087519248678956) (lf 942163) (lf 942163)) (node (lf 1135041811574325428) (lf 801730904363253796) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 13745439023113) (lf 1008893184392585246) (lf 13745439023113) (lf 13745439023113)) (node (lf 3825541145) (lf 900803493190123544) (lf 3825541145) (lf 3825541145)) (node (lf 1810587) (lf 1135012667535654970) (lf 1810587) (lf 1810587)) (node (lf 3318163) (lf 828753594659766310) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3408193) (lf 11074117765) (lf 11074117765)) (node (lf 99517145063557) (lf 954868679756480547) (lf 99517145063557) (lf 99517145063557)) (node (lf 8412670172895966150788) (lf 954873077803057180) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 104459175182384) (lf 15906676933) (lf 15906676933))) (node (node (lf 42333143932939) (lf 3342701) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941055131661) (lf 79168729743376) (lf 26941055131661) (lf 26941055131661)) (node (lf 8117504253868195217548) (lf 9371864810638310735902) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 17114718443) (lf 738667307924226060) (lf 17114718443) (lf 17114718443))) (node (node (lf 936836693155217544) (lf 89620398686232) (lf 936836693155217544) (lf 936836693155217544)) (node (lf 64325255864341) (lf 9298167898639304491024) (lf 64325255864341) (lf 64325255864341)) (node (lf 9003002017000365523092) (lf 9298023798844391161900) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8389615675) (lf 1098969579281874982) (lf 8389615675) (lf 8389615675))) (node (node (lf 7969822190145161576596) (lf 94561892663331) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 16980123821) (lf 9371846792941266337816) (lf 16980123821) (lf 16980123821)) (node (lf 8389369885) (lf 1008922871206674490) (lf 8389369885) (lf 8389369885)) (node (lf 3178773) (lf 1071957873766367280) (lf 3178773) (lf 3178773)))) (node (node (node (lf 13356032135) (lf 3457353) (lf 13356032135) (lf 13356032135)) (node (lf 15503532199) (lf 954873085252239432) (lf 15503532199) (lf 15503532199)) (node (lf 40136939708425) (lf 1144037459110920220) (lf 40136939708425) (lf 40136939708425)) (node (lf 7047274537) (lf 855771899257929736) (lf 7047274537) (lf 7047274537))) (node (node (lf 774698310208405636) (lf 3449251) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 15906218125) (lf 7084306408210998558736) (lf 15906218125) (lf 15906218125)) (node (lf 44535523156041) (lf 9297933724652820332584) (lf 44535523156041) (lf 44535523156041)) (node (lf 130857723298000) (lf 8707691942095406694412) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 46731190509573) (lf 107214463729692) (lf 46731190509573) (lf 46731190509573)) (node (lf 134702591025301) (lf 6198817661073102192664) (lf 134702591025301) (lf 134702591025301)) (node (lf 9076798002143725928598) (lf 900818886352912436) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 14020088513050675347548) (lf 828760198708920370) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 10478164980977407000588) (lf 1008900880973979692) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216705567) (lf 86865311154204) (lf 69823216705567) (lf 69823216705567)) (node (lf 1843297) (lf 9371864829330008408128) (lf 1843297) (lf 1843297)) (lf 3490077)))) (node (node (node (node (lf 1106053) (lf 3195179) (lf 1106053) (lf 1106053)) (node (lf 123705863954585) (lf 105557411708963) (lf 123705863954585) (lf 123705863954585)) (node (lf 1581241) (lf 1008900880973791260) (lf 1581241) (lf 1581241)) (node (lf 1925349) (lf 9371900864724097204300) (lf 1925349) (lf 1925349))) (node (node (lf 92918464454789) (lf 3424599) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128457) (lf 1144030862041055267) (lf 57727649128457) (lf 57727649128457)) (node (lf 8560262142083443769480) (lf 7084360459103108497438) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15772246187) (lf 1098953083654111240) (lf 15772246187) (lf 15772246187))) (node (node (lf 13892722831) (lf 13086703651) (lf 13892722831) (lf 13892722831)) (node (lf 35737416572945) (lf 9371756716550672252944) (lf 35737416572945) (lf 35737416572945)) (node (lf 123709085556937) (lf 9371810772940340330536) (lf 123709085556937) (lf 123709085556937)) (node (lf 68727329169461) (lf 1098966279941685268) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080579607) (lf 810737553727979550) (lf 2080579607) (lf 2080579607)) (node (lf 4362543145) (lf 8264916047727113371672) (lf 4362543145) (lf 4362543145)) (node (lf 1007709) (lf 8265069185507607035956) (lf 1007709) (lf 1007709)) (node (lf 2072769) (lf 855774093315014692) (lf 2072769) (lf 2072769)))) (node (node (node (lf 2483101701) (lf 3359031) (lf 2483101701) (lf 2483101701)) (node (lf 1351843) (lf 123158389325882) (lf 1351843) (lf 1351843)) (node (lf 117111747322053) (lf 116553870163996) (lf 117111747322053) (lf 117111747322053)) (node (lf 7047258181) (lf 87970326142988) (lf 7047258181) (lf 7047258181))) (node (node (lf 5033287691) (lf 3228003) (lf 5033287691) (lf 5033287691)) (node (lf 1044936279962452104) (lf 6641512492847125954576) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 51132458639373) (lf 7527136360068471586846) (lf 51132458639373) (lf 51132458639373)) (node (lf 16980484269) (lf 765699906978791436) (lf 16980484269) (lf 16980484269))) (node (node (lf 10035389073414974177288) (lf 900827137522073616) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 1089970077883973778) (lf 8265042144118633463824) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1990867) (lf 900814488306401324) (lf 1990867) (lf 1990867)) (node (lf 7852597337) (lf 936838893184614436) (lf 7852597337) (lf 7852597337))) (node (node (lf 10330428896601853558792) (lf 1144021518340046878) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 1134990677303050264) (lf 106115288604825) (lf 106115288604825)) (node (lf 2056347) (lf 1008916274136809530) (lf 2056347) (lf 2056347)) (node (lf 3547567) (lf 8560118003799113007142) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3522881) (lf 13221798021) (lf 13221798021)) (node (lf 125906229502117) (lf 1008911876090232867) (lf 125906229502117) (lf 125906229502117)) (node (lf 6912860231) (lf 954875276826345500) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 936856480203276356) (lf 15369543845) (lf 15369543845))) (node (node (lf 42333143965709) (lf 3285391) (lf 42333143965709) (lf 42333143965709)) (node (lf 59926403964941) (lf 1134986279256293392) (lf 59926403964941) (lf 59926403964941)) (node (lf 8707854109071898083468) (lf 8265096195010743402526) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16040911055) (lf 765688905688498188) (lf 16040911055) (lf 16040911055))) (node (node (lf 10403094675) (lf 900827138058944536) (lf 10403094675) (lf 10403094675)) (node (lf 12416622771) (lf 756688302966538264) (lf 12416622771) (lf 12416622771)) (node (lf 680007) (lf 9298059827641410191404) (lf 680007) (lf 680007)) (node (lf 8255266875) (lf 882798996190953514) (lf 8255266875) (lf 8255266875))) (node (node (lf 1269787) (lf 864785697394393132) (lf 1269787) (lf 1269787)) (node (lf 16913006764) (lf 9371864807339775852568) (lf 16913006764) (lf 16913006764)) (node (lf 14832804045) (lf 1144037459110920250) (lf 14832804045) (lf 14832804045)) (node (lf 3293461) (lf 8707691962986127622194) (lf 3293461) (lf 3293461)))) (node (node (node (lf 40133852209159) (lf 3440973) (lf 40133852209159) (lf 40133852209159)) (node (lf 31338833174565) (lf 927853686511222860) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874309) (lf 756691602709479454) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282128667113555558440) (lf 1071944681372106760) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 918828891447050372) (lf 3187075) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 16040419495) (lf 6641602564839673528336) (lf 16040419495) (lf 16040419495)) (node (lf 44535523123217) (lf 7527082322370501181480) (lf 44535523123217) (lf 44535523123217)) (node (lf 16846332147) (lf 720657313769357326) (lf 16846332147) (lf 16846332147))) (node (node (lf 83418980840616371454885892) (lf 105564055535644) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 134702322458773) (lf 7084261376612771282968) (lf 134702322458773) (lf 134702322458773)) (node (lf 729173) (lf 1008905279020417076) (lf 729173) (lf 729173)) (node (lf 2072813) (lf 1044936279357980728) (lf 2072813) (lf 2072813))) (node (node (lf 1279072873654419468) (lf 1135001672419401772) (lf 1279072873654419468) (lf 1279072873654419468)) (node (lf 140200686117023) (lf 954849988058529820) (lf 140200686117023) (lf 140200686117023)) (node (lf 1585320401457348688) (lf 9371873836529263165504) (lf 1585320401457348688) (lf 1585320401457348688)) (lf 3440927)))) (node (node (node (node (lf 1597573) (lf 3211569) (lf 1597573) (lf 1597573)) (node (lf 106113677861009) (lf 109964249595962) (lf 106113677861009) (lf 106113677861009)) (node (lf 565315) (lf 864790088797028380) (lf 565315) (lf 565315)) (node (lf 1925351) (lf 8265096221399022469198) (lf 1925351) (lf 1925351))) (node (node (lf 92919001391241) (lf 3391835) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 1135030262339436640) (lf 128104447402149) (lf 128104447402149)) (node (lf 5167996939) (lf 8264952079822667284510) (lf 5167996939) (lf 5167996939)) (node (lf 68726792429645) (lf 7674701293364533772296) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 113810124955783) (lf 107212047613968) (lf 113810124955783) (lf 113810124955783)) (node (lf 1369129474381414416) (lf 954842291477364752) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 123709085556881) (lf 9371864816135868874792) (lf 123709085556881) (lf 123709085556881)) (node (lf 139104664461525) (lf 747678905225494548) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 253975) (lf 107212987383838) (lf 253975) (lf 253975)) (node (lf 466985) (lf 7084360455804573614104) (lf 466985) (lf 466985)) (node (lf 679963) (lf 9298167918430513791028) (lf 679963) (lf 679963)) (node (lf 3162371) (lf 8707664933691781955620) (lf 3162371) (lf 3162371)))) (node (node (node (lf 2483200005) (lf 3522871) (lf 2483200005) (lf 2483200005)) (node (lf 29140078370853) (lf 139646432993338) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 900825483422728220) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315693605) (lf 101165807951928) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624254603) (lf 3178857) (lf 13624254603) (lf 13624254603)) (node (lf 10994736881380184383522) (lf 7526956208386795044880) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 100344827939109294114947084) (lf 9298023791147809767454) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9298226494919463764140) (lf 855771899526365196) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 114908697059465) (lf 1008895936393117712) (lf 114908697059465) (lf 114908697059465)) (node (lf 31339638579237) (lf 9371864802941729341456) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632900) (lf 1008900880973905964) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 206715971371064) (lf 765703206855852070) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 10330573028832560971784) (lf 918841537642201128) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532782744) (lf 7600923333064909127704) (lf 105565532782744) (lf 105565532782744)) (node (lf 6510321741) (lf 954875276826345530) (lf 6510321741) (lf 6510321741)) (node (lf 3178765) (lf 8560145027595900534826) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617319431) (lf 3227973) (lf 2617319431) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 1135012667535654947) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 13893181639) (lf 954876376337989660) (lf 13893181639) (lf 13893181639)) (node (lf 7047274535) (lf 720654014831771656) (lf 7047274535) (lf 7047274535))) (node (node (lf 81000834017446539126980612) (lf 3228021) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 59926403915789) (lf 711647909854298128) (lf 59926403915789) (lf 59926403915789)) (node (lf 100949364644900102929465358) (lf 9371954882630858309662) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1958095) (lf 828739301008605196) (lf 1958095) (lf 1958095))) (node (node (lf 7748434236364146507923) (lf 954870333587488792) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12148170917) (lf 864774695634042904) (lf 12148170917) (lf 12148170917)) (node (lf 1777863) (lf 9371864818334892130348) (lf 1777863) (lf 1777863)) (node (lf 17114816755) (lf 97867272699952) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080595987) (lf 918828887084204067) (lf 2080595987) (lf 2080595987)) (node (lf 4362592315) (lf 9298113859841822457880) (lf 4362592315) (lf 4362592315)) (node (lf 794719) (lf 7822320312737077985344) (lf 794719) (lf 794719)) (node (lf 3424537) (lf 7674728341350577111096) (lf 3424537) (lf 3424537)))) (node (node (node (lf 40133852274697) (lf 3408207) (lf 40133852274697) (lf 40133852274697)) (node (lf 26940786663433) (lf 1135019269370642508) (lf 26940786663433) (lf 26940786663433)) (node (lf 99135754527523827993837576) (lf 8264898036627138740254) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241449) (lf 6789140484234552836104) (lf 15638241449) (lf 15638241449))) (node (node (lf 43432789811215) (lf 3416479) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819161231) (lf 7527046280379342618640) (lf 12819161231) (lf 12819161231)) (node (lf 53331750395921) (lf 9371756729744811786280) (lf 53331750395921) (lf 53331750395921)) (node (lf 9224480056519836713138) (lf 828750301896310798) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136283283) (lf 112163272884252) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228325415) (lf 9371657641756916432920) (lf 4228325415) (lf 4228325415)) (node (lf 6510288921) (lf 7527136372163099492404) (lf 6510288921) (lf 6510288921)) (node (lf 1720444884832075870) (lf 1062953976402378814) (lf 1720444884832075870) (lf 1720444884832075870))) (node (node (lf 10551960982613777399822) (lf 864790095440904244) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 35738356228145) (lf 774711497837576220) (lf 35738356228145) (lf 35738356228145)) (node (lf 15101272225) (lf 9298167925027583557696) (lf 15101272225) (lf 15101272225)) (lf 3178789))))) (node (node (node (node (node (lf 155653) (lf 3326245) (lf 155653) (lf 155653)) (node (lf 8191075032088930599054) (lf 1008905279020367907) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1441187619047669808) (lf 954855485616750620) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 876647) (lf 8265096218100487585864) (lf 876647) (lf 876647))) (node (node (lf 79791760605869320014209030) (lf 3391829) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 31339370061861) (lf 1135020368882270286) (lf 31339370061861) (lf 31339370061861)) (node (lf 128107668906181) (lf 7379472335485979164702) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939))) (node (node (lf 87420906365067) (lf 3359103) (lf 87420906365067) (lf 87420906365067)) (node (lf 130854635782310) (lf 7084360451406527102992) (lf 130854635782310) (lf 130854635782310)) (node (lf 114912858316945) (lf 1134999473396072488) (lf 114912858316945) (lf 114912858316945)) (node (lf 68727329415253) (lf 738678309751390228) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 810731505810817156) (lf 123158389325852) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1396149973103820822) (lf 7379454317788934766616) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 14564368585) (lf 9371810779537410097204) (lf 14564368585) (lf 14564368585)) (node (lf 2089213) (lf 747687701318516772) (lf 2089213) (lf 2089213)))) (node (node (node (lf 1335435) (lf 3195187) (lf 1335435) (lf 1335435)) (node (lf 1008911880453079192) (lf 116553870164003) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1663171) (lf 1008905279020367900) (lf 1663171) (lf 1663171)) (node (lf 1990851) (lf 9371954912317672259668) (lf 1990851) (lf 1990851))) (node (node (lf 7379382255801213173892) (lf 3408225) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 128105521160357) (lf 1144037463741677664) (lf 128105521160357) (lf 128105521160357)) (node (lf 13893197963) (lf 918821190502924318) (lf 13893197963) (lf 13893197963)) (node (lf 15906726093) (lf 8781587002582412951560) (lf 15906726093) (lf 15906726093))) (node (node (lf 26939175854093) (lf 810727101253836816) (lf 26939175854093) (lf 26939175854093)) (node (lf 7717953587) (lf 7527136352371890192400) (lf 7717953587) (lf 7717953587)) (node (lf 15101206673) (lf 9371954888128416448552) (lf 15101206673) (lf 15101206673)) (node (lf 1135041812513849524) (lf 747687708834709540) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 10671546515) (lf 954870333990141982) (lf 10671546515) (lf 10671546515)) (node (lf 3825639449) (lf 9297969744653746339864) (lf 3825639449) (lf 3825639449)) (node (lf 1827037) (lf 927847081589604410) (lf 1827037) (lf 1827037)) (node (lf 3260675) (lf 8707691955289546227748) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3244351) (lf 11074084997) (lf 11074084997)) (node (lf 88255274414894044026257412) (lf 918841539252813888) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 7822338331541218279556) (lf 1135012667535654940) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 828752496960143396) (lf 15638241477) (lf 15638241477))) (node (node (lf 1155085) (lf 3195245) (lf 1155085) (lf 1155085)) (node (lf 1053936882281627786) (lf 711647907975233552) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 121509793800333) (lf 9371846796239801221150) (lf 121509793800333) (lf 121509793800333)) (node (lf 1648378493627318350) (lf 1071944681640542220) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 936828446616682632) (lf 756694357796782104) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 64324987412501) (lf 8265096187314162008080) (lf 64324987412501) (lf 64324987412501)) (node (lf 8117540287063797563540) (lf 7600923344060025405484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 8523849851) (lf 1044926383753330726) (lf 8523849851) (lf 8523849851))) (node (node (lf 101715094446217) (lf 1134999476013858856) (lf 101715094446217) (lf 101715094446217)) (node (lf 11585104749883086422042) (lf 7527172385566955733016) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 6241820701) (lf 1008919572671742010) (lf 6241820701) (lf 6241820701)) (node (lf 3440913) (lf 936849882931986480) (lf 3440913) (lf 3440913)))) (node (node (node (lf 11208302727) (lf 3375433) (lf 11208302727) (lf 11208302727)) (node (lf 6912532487) (lf 1144021520621748288) (lf 6912532487) (lf 6912532487)) (node (lf 1646665) (lf 1135023662652096540) (lf 1646665) (lf 1646665)) (node (lf 15503777959) (lf 765699906710355976) (lf 15503777959) (lf 15503777959))) (node (node (lf 95117487743109) (lf 3375481) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611185293) (lf 9371657637358869921808) (lf 11611185293) (lf 11611185293)) (node (lf 8781650092566125265038) (lf 7527046293573482151976) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1941737) (lf 7010591487311040937996) (lf 1941737) (lf 1941737))) (node (node (lf 29139004497941) (lf 107212987154460) (lf 29139004497941) (lf 29139004497941)) (node (lf 12416622741) (lf 1008889885857382424) (lf 12416622741) (lf 12416622741)) (node (lf 2023623) (lf 9371954890327439704108) (lf 2023623) (lf 2023623)) (node (lf 1711436586065756268) (lf 127554087092272) (lf 1711436586065756268) (lf 1711436586065756268))) (node (node (lf 10671579275) (lf 954870334929666092) (lf 10671579275) (lf 10671579275)) (node (lf 69823350956063) (lf 756691601501437980) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827023) (lf 7822338327135587500096) (lf 1827023) (lf 1827023)) (node (lf 3391773) (lf 8707908142365311565886) (lf 3391773) (lf 3391773))))) (node (node (node (node (lf 548875) (lf 3309863) (lf 548875) (lf 548875)) (node (lf 8191210140077751713934) (lf 1135014320561684532) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1581247) (lf 94561892663324) (lf 1581247) (lf 1581247)) (node (lf 876611) (lf 9371873843126332932172) (lf 876611) (lf 876611))) (node (node (lf 92919001325703) (lf 3539285) (lf 92919001325703) (lf 92919001325703)) (node (lf 57727112224777) (lf 1008922871206674499) (lf 57727112224777) (lf 57727112224777)) (node (lf 7969930299079227113608) (lf 9297933719155262193694) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15906726059) (lf 828737101985349640) (lf 15906726059) (lf 15906726059))) (node (node (lf 113809185431687) (lf 3473791) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605737) (lf 7822230214356251344912) (lf 35737416605737) (lf 35737416605737)) (node (lf 15101206735) (lf 7822284270745919422504) (lf 15101206735) (lf 15101206735)) (node (lf 7852564565) (lf 855771900063236116) (lf 7852564565) (lf 7852564565))) (node (node (lf 954862087250813060) (lf 139646432993308) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543157) (lf 774702702684110872) (lf 4362543157) (lf 4362543157)) (node (lf 14564270233) (lf 8265060178308352278580) (lf 14564270233) (lf 14564270233)) (node (lf 2089153) (lf 7010528450110397169700) (lf 2089153) (lf 2089153)))) (node (node (node (lf 7158066364012550996100) (lf 3326259) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 319523) (lf 123151745237027) (lf 319523) (lf 319523)) (node (lf 97926681079912863791333380) (lf 109955995090972) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876069) (lf 950373879711924232) (lf 1876069) (lf 1876069))) (node (node (lf 1006739467) (lf 3539297) (lf 1006739467) (lf 1006739467)) (node (lf 1044936279962468516) (lf 684626310076760080) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 59928820162629) (lf 1134993975837933598) (lf 59928820162629) (lf 59928820162629)) (node (lf 15906676941) (lf 720657313635139596) (lf 15906676941) (lf 15906676941))) (node (node (lf 44533509398541) (lf 107212047859728) (lf 44533509398541) (lf 44533509398541)) (node (lf 133602810945683) (lf 9371810759746200797200) (lf 133602810945683) (lf 133602810945683)) (node (lf 679955) (lf 9297969755648862617644) (lf 679955) (lf 679955)) (node (lf 17114783987) (lf 828752502127525924) (lf 17114783987) (lf 17114783987))) (node (node (lf 31337759301653) (lf 1008913529518686238) (lf 31337759301653) (lf 31337759301653)) (node (lf 106115288703145) (lf 918817891968040984) (lf 106115288703145) (lf 106115288703145)) (node (lf 1728667) (lf 1144019866924613690) (lf 1728667) (lf 1728667)) (node (lf 3326211) (lf 882796790993518630) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13221601413) (lf 3440961) (lf 13221601413) (lf 13221601413)) (node (lf 125906229469349) (lf 954868685058244672) (lf 125906229469349) (lf 125906229469349)) (node (lf 1630279) (lf 1008916274136809500) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 114354779979824) (lf 15906676901) (lf 15906676901))) (node (node (lf 15944059559941) (lf 3162479) (lf 15944059559941) (lf 15944059559941)) (node (lf 59926672416811) (lf 864770297587531792) (lf 59926672416811) (lf 59926672416811)) (node (lf 8707800064226900869260) (lf 8265069173412979130398) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16040943823) (lf 7010501415318493364236) (lf 16040943823) (lf 16040943823))) (node (node (lf 1204243) (lf 107212584730648) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 9371954874934276915216) (lf 64324987297813) (lf 64324987297813)) (node (lf 729171) (lf 9371810775139363586092) (lf 729171) (lf 729171)) (node (lf 8523833459) (lf 93469226172458) (lf 8523833459) (lf 8523833459))) (node (node (lf 7969822186296669536392) (lf 94562496757804) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 16980025517) (lf 7600977376260437671960) (lf 16980025517) (lf 16980025517)) (node (lf 15101305045) (lf 1135023662652096570) (lf 15101305045) (lf 15101305045)) (node (lf 3195157) (lf 1098979471933243440) (lf 3195157) (lf 3195157)))) (node (node (node (lf 7305658333200028598407) (lf 3490121) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1035920284480454790) (lf 1008916280780783688) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 57729796874311) (lf 1144052852273938460) (lf 57729796874311) (lf 57729796874311)) (node (lf 7047258185) (lf 936836692550746120) (lf 7047258185) (lf 7047258185))) (node (node (lf 918813498284261508) (lf 3473785) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1062944631225090188) (lf 7527028265980833103888) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 53331750412365) (lf 9371720700947792756776) (lf 53331750412365) (lf 53331750412365)) (node (lf 1990771) (lf 8560226075896518934540) (lf 1990771) (lf 1990771))) (node (node (lf 46732801187861) (lf 10939219996) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148056213) (lf 6346391613663047041048) (lf 12148056213) (lf 12148056213)) (node (lf 1777753) (lf 918833285130829876) (lf 1777753) (lf 1777753)) (node (lf 1711436585663037532) (lf 855785095008075832) (lf 1711436585663037532) (lf 1711436585663037532))) (node (node (lf 1279072873654468628) (lf 1008913530458210348) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 8523341855) (lf 864777994168942620) (lf 8523341855) (lf 8523341855)) (node (lf 12986944728738600517712) (lf 7822347334334842257472) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3522845)))) (node (node (node (node (lf 1138821) (lf 3244331) (lf 1138821) (lf 1138821)) (node (lf 106113677910161) (lf 105564055535674) (lf 106113677910161) (lf 106113677910161)) (node (lf 1581217) (lf 1135001672419213340) (lf 1581217) (lf 1581217)) (node (lf 1990885) (lf 9298167931624653324364) (lf 1990885) (lf 1990885))) (node (node (lf 92919001325701) (lf 3473751) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 1144030864524427348) (lf 57728185999369) (lf 57728185999369)) (node (lf 8560262142083443753096) (lf 7379508364282998194206) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1941613) (lf 7674647250169005228040) (lf 1941613) (lf 1941613))) (node (node (lf 10671480971) (lf 107215269134371) (lf 10671480971) (lf 10671480971)) (node (lf 11215908654132547092496) (lf 864770297587777552) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027432137) (lf 7600977385056530694184) (lf 14027432137) (lf 14027432137)) (node (lf 112434676543674628493180980) (lf 6567779561946705330196) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 204823) (lf 86865311195166) (lf 204823) (lf 204823)) (node (lf 4362543129) (lf 9297933715856727310360) (lf 4362543129) (lf 4362543129)) (node (lf 761883) (lf 9371873829932193398836) (lf 761883) (lf 761883)) (node (lf 16980385985) (lf 1044925280483147812) (lf 16980385985) (lf 16980385985)))) (node (node (node (lf 4630585349) (lf 3408183) (lf 4630585349) (lf 4630585349)) (node (lf 1368227) (lf 138549404860474) (lf 1368227) (lf 1368227)) (node (lf 125907840344261) (lf 123151745237020) (lf 125907840344261) (lf 125907840344261)) (node (lf 7047258149) (lf 936825693877698572) (lf 7047258149) (lf 7047258149))) (node (node (lf 9597722763) (lf 3260771) (lf 9597722763) (lf 9597722763)) (node (lf 1400875) (lf 684626312090026000) (lf 1400875) (lf 1400875)) (node (lf 59928551661581) (lf 7600923336363444011038) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906480301) (lf 87970325856268) (lf 15906480301) (lf 15906480301))) (node (node (lf 10035389090457605750796) (lf 918841536031588368) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 1089970077883973778) (lf 9371846788543219826704) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1728659) (lf 918828887084318764) (lf 1728659) (lf 1728659)) (node (lf 7852597305) (lf 1044925284241702948) (lf 7852597305) (lf 7852597305))) (node (node (lf 10330573011789929414664) (lf 810740302842593320) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845361676440) (lf 1143997876692008984) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 9224371956932425629850) (lf 1135017065582231610) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3383707) (lf 828755793683021866) (lf 3383707) (lf 3383707)))) (node (node (node (lf 7231862348606289805445) (lf 3547567) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 1008911880586788928) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 5302181895) (lf 1008918473160097820) (lf 5302181895) (lf 5302181895)) (node (lf 1892455) (lf 1062963868517163088) (lf 1892455) (lf 1892455))) (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 26941055082509) (lf 1143993478645252112) (lf 26941055082509) (lf 26941055082509)) (node (lf 1695823) (lf 9298113863140357341214) (lf 1695823) (lf 1695823)) (node (lf 1958119) (lf 6789167508031340363788) (lf 1958119) (lf 1958119))) (node (node (lf 12013707411) (lf 918817891967852568) (lf 12013707411) (lf 12013707411)) (node (lf 101716973740197) (lf 774702701744455704) (lf 101716973740197) (lf 101716973740197)) (node (lf 679959) (lf 9371846803936382615596) (lf 679959) (lf 679959)) (node (lf 17114833147) (lf 1044928582776586282) (lf 17114833147) (lf 17114833147))) (node (node (lf 2080612379) (lf 864785690951942188) (lf 2080612379) (lf 2080612379)) (node (lf 16912908460) (lf 8265069170114444247064) (lf 16912908460) (lf 16912908460)) (node (lf 16980353237) (lf 1144052852273938490) (lf 16980353237) (lf 16980353237)) (node (lf 3326229) (lf 9002839868166017318962) (lf 3326229) (lf 3326229)))) (node (node (node (lf 13745036271621) (lf 3457357) (lf 13745036271621) (lf 13745036271621)) (node (lf 22542605918217) (lf 954875282128011340) (lf 22542605918217) (lf 22542605918217)) (node (lf 57729259970569) (lf 7084306415907579953182) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257865) (lf 1098966279136378888) (lf 15638257865) (lf 15638257865))) (node (node (lf 918828891648401540) (lf 3219847) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12819193999) (lf 774698304637599760) (lf 12819193999) (lf 12819193999)) (node (lf 53331750412305) (lf 7822230227550390878248) (lf 53331750412305) (lf 53331750412305)) (node (lf 16443662515) (lf 747685508603494414) (lf 16443662515) (lf 16443662515))) (node (node (lf 83418980840616371656237060) (lf 105557613084700) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 9002839869819446395028) (lf 7822131139562495524888) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 5973385241) (lf 1135006070465839156) (lf 5973385241) (lf 5973385241)) (node (lf 16980549869) (lf 1062950677867495480) (lf 16980549869) (lf 16980549869))) (node (node (lf 1302559) (lf 1135014320024813612) (lf 1302559) (lf 1302559)) (node (lf 17114325151) (lf 1008893184392282140) (lf 17114325151) (lf 17114325151)) (node (lf 1585320401457315920) (lf 8265096213702441074752) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3473695)))) (node (node (node (node (lf 1138823) (lf 3244337) (lf 1138823) (lf 1138823)) (node (lf 123705863905425) (lf 112155286781987) (lf 123705863905425) (lf 123705863905425)) (node (lf 581699) (lf 900818886352863260) (lf 581699) (lf 581699)) (node (lf 1990887) (lf 9298167932724164952142) (lf 1990887) (lf 1990887))) (node (node (lf 110511187435657) (lf 3490139) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716168335497) (lf 1135030264486920288) (lf 101716168335497) (lf 101716168335497)) (node (lf 7181295691) (lf 9297969747952281223198) (lf 7181295691) (lf 7181295691)) (node (lf 68726792233005) (lf 7674728314962298044424) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 13892837519) (lf 711647908310794256) (lf 13892837519) (lf 13892837519)) (node (lf 1369129474381381648) (lf 1008885487811117072) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027432081) (lf 8265069178910537269288) (lf 14027432081) (lf 14027432081)) (node (lf 139104664330421) (lf 6789203541226405904404) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 188423) (lf 878307491057238046) (lf 188423) (lf 188423)) (node (lf 466969) (lf 7379508360984463310872) (lf 466969) (lf 466969)) (node (lf 1007691) (lf 9371954894725486215220) (lf 1007691) (lf 1007691)) (node (lf 3187075) (lf 9002812838871671652388) (lf 3187075) (lf 3187075)))) (node (node (node (lf 4630683653) (lf 3359035) (lf 4630683653) (lf 4630683653)) (node (lf 88253503491431971867082756) (lf 139651063988282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 125908377247941) (lf 918839882200645660) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852564549) (lf 107762877620292) (lf 7852564549) (lf 7852564549))) (node (node (lf 10403045515) (lf 3211625) (lf 10403045515) (lf 10403045515)) (node (lf 10994736873683535806474) (lf 7822104113566684741648) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 130305886871749) (lf 9371810767442782191646) (lf 130305886871749) (lf 130305886871749)) (node (lf 1957999) (lf 882793497290637324) (lf 1957999) (lf 1957999))) (node (node (lf 88520417976457) (lf 1008913528579162128) (lf 88520417976457) (lf 88520417976457)) (node (lf 31339638579221) (lf 7822347307946563190800) (lf 31339638579221) (lf 31339638579221)) (node (lf 102762089264516544363790356) (lf 1135001672419328044) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1693417238545760312) (lf 91270202916902) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 84122774184073) (lf 1008898681950502947) (lf 84122774184073) (lf 84122774184073)) (node (lf 864792845361676440) (lf 7822284261949826400280) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 8389402717) (lf 1008918473160097850) (lf 8389402717) (lf 8389402717)) (node (lf 3293453) (lf 8707718980185845383210) (lf 3293453) (lf 3293453)))) (node (node (node (lf 2617368583) (lf 3260741) (lf 2617368583) (lf 2617368583)) (node (lf 8412526040113556504708) (lf 1135012670153392192) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15503794375) (lf 1008919572671741980) (lf 15503794375) (lf 15503794375)) (node (lf 7449927719) (lf 7674485120582419595272) (lf 7449927719) (lf 7449927719))) (node (node (lf 81000834017453136196747268) (lf 3277173) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 11611234469) (lf 7084261372214724771856) (lf 11611234469) (lf 11611234469)) (node (lf 100949364644900102929432590) (lf 9372080983420424912926) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 17114718415) (lf 855760899175481356) (lf 17114718415) (lf 17114718415))) (node (node (lf 1220629) (lf 1008895936929988632) (lf 1220629) (lf 1220629)) (node (lf 12148170901) (lf 900803493189877784) (lf 12148170901) (lf 12148170901)) (node (lf 2023641) (lf 8265096202707324796972) (lf 2023641) (lf 2023641)) (node (lf 17114816747) (lf 101165807632432) (lf 17114816747) (lf 17114816747))) (node (node (lf 2080595979) (lf 918828892922937388) (lf 2080595979) (lf 2080595979)) (node (lf 35738356244511) (lf 9371900836136794882072) (lf 35738356244511) (lf 35738356244511)) (node (lf 778319) (lf 8265042170506912530496) (lf 778319) (lf 778319)) (node (lf 3473689) (lf 8560172056890246201400) (lf 3473689) (lf 3473689)))) (node (node (node (lf 40134926016521) (lf 3440975) (lf 40134926016521) (lf 40134926016521)) (node (lf 57727649128487) (lf 1144026466477916236) (lf 57727649128487) (lf 57727649128487)) (node (lf 99135754527527676485877768) (lf 9297915704756752678942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 128108474212521) (lf 7674584199774221926408) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 43432789794827) (lf 3441021) (lf 43432789794827) (lf 43432789794827)) (node (lf 16040583335) (lf 8264916043329066860560) (lf 16040583335) (lf 16040583335)) (node (lf 53331750363153) (lf 864783491727310888) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007157) (lf 855771899660582926) (lf 2007157) (lf 2007157))) (node (node (lf 99516071190661) (lf 113262784528412) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228276263) (lf 6346436649659320827928) (lf 4228276263) (lf 4228276263)) (node (lf 729161) (lf 7600923348458071916596) (lf 729161) (lf 729161)) (node (lf 1720444884831944766) (lf 936856485370658884) (lf 1720444884831944766) (lf 1720444884831944766))) (node (node (lf 10551960982613777367054) (lf 878307492533633076) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 1441187619047669808) (lf 810740295393411100) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 15101206689) (lf 9371954901322555981888) (lf 15101206689) (lf 15101206689)) (lf 3195173))))) (node (node (node (node (node (lf 90119) (lf 3162407) (lf 90119) (lf 90119)) (node (lf 8191210140627843104918) (lf 1008905283517022260) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 175926222979120) (lf 1008898681950502940) (lf 175926222979120) (lf 175926222979120)) (node (lf 942183) (lf 9298167929425630068808) (lf 942183) (lf 942183))) (node (node (lf 79791760605869320014209028) (lf 3424597) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 26940786647049) (lf 1144027568137027662) (lf 26940786647049) (lf 26940786647049)) (node (lf 128106595131529) (lf 7527046288075924013086) (lf 128106595131529) (lf 128106595131529)) (node (lf 7315742763) (lf 8560036922513145774088) (lf 7315742763) (lf 7315742763))) (node (node (lf 9731956875) (lf 3383707) (lf 9731956875) (lf 9731956875)) (node (lf 130853293572238) (lf 7379508356586416799760) (lf 130853293572238) (lf 130853293572238)) (node (lf 123709085573321) (lf 1144006672785031208) (lf 123709085573321) (lf 123709085573321)) (node (lf 8389566565) (lf 747685509006147604) (lf 8389566565) (lf 8389566565))) (node (node (lf 954846693886673028) (lf 138549404860444) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 1396146674166186006) (lf 7822176175558769311768) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 14564368537) (lf 8265042163909842763828) (lf 14564368537) (lf 14564368537)) (node (lf 17114833121) (lf 6789149506826970382372) (lf 17114833121) (lf 17114833121)))) (node (node (node (lf 1597579) (lf 3227955) (lf 1597579) (lf 1597579)) (node (lf 1008911880453079184) (lf 116559171977274) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 1613893) (lf 1135006070465789980) (lf 1613893) (lf 1613893)) (node (lf 1990819) (lf 9372081013107238862932) (lf 1990819) (lf 1990819))) (node (node (lf 7379454317793767399558) (lf 3440993) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128104447385737) (lf 1144052852273938467) (lf 128104447385737) (lf 128104447385737)) (node (lf 1679437) (lf 927828389891883038) (lf 1679437) (lf 1679437)) (node (lf 15906726061) (lf 9002947931467330224136) (lf 15906726061) (lf 15906726061))) (node (node (lf 26939175854089) (lf 810727102260609040) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840787) (lf 7822284257551779889168) (lf 3959840787) (lf 3959840787)) (node (lf 8265082710607389065360) (lf 7084360466799689891884) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 1103514964915290292) (lf 765702107344224292) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 10671546503) (lf 1008893184392323102) (lf 10671546503) (lf 10671546503)) (node (lf 4362543145) (lf 9371756720948718764056) (lf 4362543145) (lf 4362543145)) (node (lf 1810635) (lf 954868679756480570) (lf 1810635) (lf 1810635)) (node (lf 3285391) (lf 9002839860469435924516) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221568645) (lf 3350935) (lf 13221568645) (lf 13221568645)) (node (lf 99517413531813) (lf 927847087293972544) (lf 99517413531813) (lf 99517413531813)) (node (lf 8412634141899923931268) (lf 1144019866924613660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 93464058789930) (lf 15638241445) (lf 15638241445))) (node (node (lf 15944059559947) (lf 3244397) (lf 15944059559947) (lf 15944059559947)) (node (lf 1417261) (lf 756683904920027152) (lf 1417261) (lf 1417261)) (node (lf 130305886822541) (lf 8265060166213724373022) (lf 130305886822541) (lf 130305886822541)) (node (lf 1648386740300103758) (lf 1098966279404814348) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 936836693155233932) (lf 810737553325326360) (lf 936836693155233932) (lf 936836693155233932)) (node (lf 31339638464533) (lf 9298113855443775946768) (lf 31339638464533) (lf 31339638464533)) (node (lf 9003002018649834406036) (lf 7822284272944942678060) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8389615731) (lf 1062940782262845478) (lf 8389615731) (lf 8389615731))) (node (node (lf 6789122479188201341064) (lf 1144006675268616232) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 12953493677) (lf 7822320290746845429784) (lf 12953493677) (lf 12953493677)) (node (lf 8389369933) (lf 1135020364117164090) (lf 8389369933) (lf 8389369933)) (node (lf 3457297) (lf 1044936275599491120) (lf 3457297) (lf 3457297)))) (node (node (node (lf 11208351879) (lf 3408201) (lf 11208351879) (lf 11208351879)) (node (lf 10847144904496058220550) (lf 918844288233209928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 44535120453701) (lf 1144030862041055260) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 87970057420808) (lf 1908841) (lf 1908841))) (node (node (lf 112709673787525) (lf 3408249) (lf 112709673787525) (lf 112709673787525)) (node (lf 15906218149) (lf 6346436645261274316816) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092016033906830) (lf 7822194198753371848744) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1941713) (lf 7231952416195958210572) (lf 1941713) (lf 1941713))) (node (node (lf 46731190542357) (lf 107213658325020) (lf 46731190542357) (lf 46731190542357)) (node (lf 16443187381) (lf 1134990677302804504) (lf 16443187381) (lf 16443187381)) (node (lf 1630359) (lf 9372080991117006307372) (lf 1630359) (lf 1630359)) (node (lf 1711436586065756252) (lf 129753110380592) (lf 1711436586065756252) (lf 1711436586065756252))) (node (node (lf 86871821664394) (lf 1008900880973791267) (lf 86871821664394) (lf 86871821664394)) (node (lf 4228341791) (lf 774706000279355420) (lf 4228341791) (lf 4228341791)) (node (lf 2089183) (lf 8265060184905422045248) (lf 2089183) (lf 2089183)) (node (lf 3440925) (lf 9002947964452679057476) (lf 3440925) (lf 3440925))))) (node (node (node (node (lf 548883) (lf 3326247) (lf 548883) (lf 548883)) (node (lf 88521357598865) (lf 1144013272338382900) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953575609) (lf 864785690750451740) (lf 12953575609) (lf 12953575609)) (node (lf 106994141370981130044981282) (lf 8265096220299510841420) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 110511187370119) (lf 3359063) (lf 110511187370119) (lf 110511187370119)) (node (lf 31339370061833) (lf 1008922877850550356) (lf 31339370061833) (lf 31339370061833)) (node (lf 8560226109437932765320) (lf 9371720695450234617886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040943787) (lf 936823494652854280) (lf 16040943787) (lf 16040943787))) (node (node (lf 10671497359) (lf 3506559) (lf 10671497359) (lf 10671497359)) (node (lf 26941055115281) (lf 8264952072126085890064) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085573265) (lf 8265006128515753967656) (lf 123709085573265) (lf 123709085573265)) (node (lf 7852564533) (lf 936836693356052500) (lf 7852564533) (lf 7852564533))) (node (node (lf 1237015) (lf 139651063988252) (lf 1237015) (lf 1237015)) (node (lf 3825639449) (lf 7084324427007554584600) (lf 3825639449) (lf 3825639449)) (node (lf 761939) (lf 9298077846437966217268) (lf 761939) (lf 761939)) (node (lf 17114603713) (lf 8707628904894762926116) (lf 17114603713) (lf 17114603713)))) (node (node (node (lf 1089541) (lf 3506485) (lf 1089541) (lf 1089541)) (node (lf 352291) (lf 123156241842234) (lf 352291) (lf 352291)) (node (lf 97926681115941660810297348) (lf 112155286781980) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7315726437) (lf 936823495659749384) (lf 7315726437) (lf 7315726437))) (node (node (lf 2885787659) (lf 3162467) (lf 2885787659) (lf 2885787659)) (node (lf 1044928033423917192) (lf 5829855753602429288464) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 44535388872717) (lf 1144001175226892318) (lf 44535388872717) (lf 44535388872717)) (node (lf 15906676909) (lf 738678309214519308) (lf 15906676909) (lf 15906676909))) (node (node (lf 44533509398537) (lf 864780748316999696) (lf 44533509398537) (lf 44533509398537)) (node (lf 98968060313746) (lf 7527172381168909221904) (lf 98968060313746) (lf 98968060313746)) (node (lf 1745107) (lf 9371756731943835041836) (lf 1745107) (lf 1745107)) (node (lf 17114783975) (lf 855774099891798052) (lf 17114783975) (lf 17114783975))) (node (node (lf 31337759301641) (lf 1134996726899245086) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 954846689523875864) (lf 106115288703129) (lf 106115288703129)) (node (lf 2056395) (lf 918844280247222330) (lf 2056395) (lf 2056395)) (node (lf 3350935) (lf 1044926379994775590) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3473729) (lf 11074183301) (lf 11074183301)) (node (lf 125905424130181) (lf 954868679756505152) (lf 125905424130181) (lf 125905424130181)) (node (lf 5302198343) (lf 1135017065582231580) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 130849266360368) (lf 16443547845) (lf 16443547845))) (node (node (lf 42332338626565) (lf 3211631) (lf 42332338626565) (lf 42332338626565)) (node (lf 24741897609229) (lf 954842291477118992) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854109071898132620) (lf 9298086841542593069086) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1958123) (lf 7674584201973245181964) (lf 1958123) (lf 1958123))) (node (node (lf 3422724115) (lf 864780748853870616) (lf 3422724115) (lf 3422724115)) (node (lf 11363716797751741530132) (lf 9372080975723843518480) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 729159) (lf 7527172396562072010796) (lf 729159) (lf 729159)) (node (lf 8523833451) (lf 801734202898137130) (lf 8523833451) (lf 8523833451))) (node (node (lf 7969822190145161576584) (lf 107213926907948) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12886376620) (lf 8265060162915189489688) (lf 12886376620) (lf 12886376620)) (node (lf 15101305037) (lf 1144030862041055290) (lf 15101305037) (lf 15101305037)) (node (lf 3227925) (lf 1044939574134423600) (lf 3227925) (lf 3227925)))) (node (node (node (lf 1122313) (lf 3375437) (lf 1122313) (lf 1122313)) (node (lf 1384489) (lf 1135017070347386952) (lf 1384489) (lf 1384489)) (node (lf 44535120453641) (lf 6346436652957855711262) (lf 44535120453641) (lf 44535120453641)) (node (lf 7047258153) (lf 1044923083607834632) (lf 7047258153) (lf 7047258153))) (node (node (lf 7527046280383705464964) (lf 3506553) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 12819194023) (lf 9297915697060171284496) (lf 12819194023) (lf 12819194023)) (node (lf 44535523155985) (lf 810740295796162600) (lf 44535523155985) (lf 44535523155985)) (node (lf 7852679219) (lf 8707800028486463782924) (lf 7852679219) (lf 7852679219))) (node (node (lf 83417800140907063963435012) (lf 13086703644) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16443154597) (lf 6641539518842936737816) (lf 16443154597) (lf 16443154597)) (node (lf 6510288981) (lf 927840484519788596) (lf 6510288981) (lf 6510288981)) (node (lf 16980599021) (lf 882806692772347960) (lf 16980599021) (lf 16980599021))) (node (node (lf 1279072873654468620) (lf 1135001672419213347) (lf 1279072873654468620) (lf 1279072873654468620)) (node (lf 11732696719620923932702) (lf 900806791724777500) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 12986944728738600517712) (lf 8265069192104676802624) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3359007)))) (node (node (node (node (lf 1204357) (lf 3326251) (lf 1204357) (lf 1204357)) (node (lf 123705863954577) (lf 105557613084730) (lf 123705863954577) (lf 123705863954577)) (node (lf 12953526433) (lf 1144008871808172060) (lf 12953526433) (lf 12953526433)) (node (lf 1876163) (lf 9371954907919625748556) (lf 1876163) (lf 1876163))) (node (node (lf 110511187370117) (lf 3490135) (lf 110511187370117) (lf 110511187370117)) (node (lf 101716168335525) (lf 1144030862041055299) (lf 101716168335525) (lf 101716168335525)) (node (lf 1663051) (lf 7600869293167915466782) (lf 1663051) (lf 1663051)) (node (lf 68726792478797) (lf 7674674271766769500168) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 113810124955787) (lf 113262784528419) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369129474381414440) (lf 918813493921529872) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 114912724066449) (lf 8265060171711282511912) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576213) (lf 6789140490831622602772) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 2080563219) (lf 89620801339422) (lf 2080563219) (lf 2080563219)) (node (lf 532537) (lf 9371720692151699734552) (lf 532537) (lf 532537)) (node (lf 680011) (lf 8265096207105371308084) (lf 680011) (lf 680011)) (node (lf 1843393) (lf 1062939679261065252) (lf 1843393) (lf 1843393)))) (node (node (node (lf 1409392645) (lf 3424567) (lf 1409392645) (lf 1409392645)) (node (lf 1400995) (lf 138551552344122) (lf 1400995) (lf 1400995)) (node (lf 112713432342661) (lf 138546787074076) (lf 112713432342661) (lf 112713432342661)) (node (lf 7852630117) (lf 10738098224) (lf 7852630117) (lf 7852630117))) (node (node (lf 10403029131) (lf 3309923) (lf 10403029131) (lf 10403029131)) (node (lf 58827831861259) (lf 7084234350616960499728) (lf 58827831861259) (lf 58827831861259)) (node (lf 100344827939109294114947140) (lf 7822284265248361283614) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 130307497500845) (lf 801728703997820940) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 79724190736521) (lf 954852740864573456) (lf 79724190736521) (lf 79724190736521)) (node (lf 133052920774802) (lf 8265060158517142978576) (lf 133052920774802) (lf 133052920774802)) (node (lf 1744981) (lf 927836086473277484) (lf 1744981) (lf 1744981)) (node (lf 206715971502168) (lf 1062939682751217700) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 10330573028832560988180) (lf 864783498371137576) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532881064) (lf 7379562404179991855128) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810525) (lf 1144024264971190330) (lf 1810525) (lf 1810525)) (node (lf 3293449) (lf 855777391849898026) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1105927) (lf 3178821) (lf 1105927) (lf 1105927)) (node (lf 8412526040113757855906) (lf 1008911876090257472) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 6912794631) (lf 1135019264605519900) (lf 6912794631) (lf 6912794631)) (node (lf 7449944167) (lf 720652915320127496) (lf 7449944167) (lf 7449944167))) (node (node (lf 42333143932933) (lf 3424627) (lf 42333143932933) (lf 42333143932933)) (node (lf 59926672416805) (lf 6346391609265000529936) (lf 59926672416805) (lf 59926672416805)) (node (lf 100949364644900102929465414) (lf 9371900839435329765406) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 17114718415) (lf 7010528436916257636364) (lf 17114718415) (lf 17114718415))) (node (node (lf 12013723795) (lf 918841536568459288) (lf 12013723795) (lf 12013723795)) (node (lf 101716973740181) (lf 810731499300290584) (lf 101716973740181) (lf 101716973740181)) (node (lf 581655) (lf 8265060173910305767468) (lf 581655) (lf 581655)) (node (lf 16980599027) (lf 1062942981286101034) (lf 16980599027) (lf 16980599027))) (node (node (lf 1946378251) (lf 878307491996762156) (lf 1946378251) (lf 1946378251)) (node (lf 138551351476396) (lf 9371873814539030609944) (lf 138551351476396) (lf 138551351476396)) (node (lf 16980353229) (lf 7527172407557188288576) (lf 16980353229) (lf 16980353229)) (node (lf 3375385) (lf 8707718987882426777656) (lf 3375385) (lf 3375385)))) (node (node (node (lf 40133852209157) (lf 3490125) (lf 40133852209157) (lf 40133852209157)) (node (lf 57727112241189) (lf 954875284275494988) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877828) (lf 7527028273677414498334) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15638257833) (lf 6125057697579801018376) (lf 15638257833) (lf 15638257833))) (node (node (lf 1171471) (lf 3375485) (lf 1171471) (lf 1171471)) (node (lf 16040583339) (lf 7084324422609508073488) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395977) (lf 8264952085320225423400) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846348531) (lf 765699907113009166) (lf 16846348531) (lf 16846348531))) (node (node (lf 99516071190675) (lf 107215269134364) (lf 99516071190675) (lf 99516071190675)) (node (lf 4228325427) (lf 8264852997332330070040) (lf 4228325427) (lf 4228325427)) (node (lf 6510288969) (lf 1144013269854797876) (lf 6510288969) (lf 6510288969)) (node (lf 16980484317) (lf 1071957877122252856) (lf 16980484317) (lf 16980484317))) (node (node (lf 10551960965571011592206) (lf 98966985719860) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 139650863194270) (lf 1134993975837704220) (lf 139650863194270) (lf 139650863194270)) (node (lf 15101305041) (lf 9298113881832055013440) (lf 15101305041) (lf 15101305041)) (lf 3490079)))) (node (node (node (node (lf 1204359) (lf 3260721) (lf 1204359) (lf 1204359)) (node (lf 123708011454617) (lf 112155286855738) (lf 123708011454617) (lf 123708011454617)) (node (lf 614467) (lf 918833285130780700) (lf 614467) (lf 614467)) (node (lf 1892547) (lf 9371954909019137376334) (lf 1892547) (lf 1892547))) (node (node (lf 110512261177481) (lf 3539291) (lf 110512261177481) (lf 110512261177481)) (node (lf 128105521160359) (lf 1144037459110920227) (lf 128105521160359) (lf 128105521160359)) (node (lf 13893214411) (lf 9371756724247253647390) (lf 13893214411) (lf 13893214411)) (node (lf 13429788191944845590604) (lf 9002893888271801679880) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 7600770206283894702214) (lf 711647910458277904) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11215908654132547092496) (lf 1134986279256539152) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 15101206729) (lf 8265096200508301541416) (lf 15101206729) (lf 15101206729)) (node (lf 134705544077493) (lf 9002812830075578630164) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 10268893331) (lf 900827138461597726) (lf 10268893331) (lf 10268893331)) (node (lf 35737953542169) (lf 7527082313574408159256) (lf 35737953542169) (lf 35737953542169)) (node (lf 614427) (lf 9372080995515052818484) (lf 614427) (lf 614427)) (node (lf 3219847) (lf 7010591500505180471332) (lf 3219847) (lf 3219847)))) (node (node (node (lf 4630814725) (lf 3391803) (lf 4630814725) (lf 4630814725)) (node (lf 88255274414894044227608610) (lf 900825489529700416) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 117111747289221) (lf 927847081589604380) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852564517) (lf 114359947386960) (lf 7852564517) (lf 7852564517))) (node (node (lf 11476787339) (lf 3309929) (lf 11476787339) (lf 11476787339)) (node (lf 90068884532266470469812234) (lf 8264825971336519286800) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 112713566560397) (lf 7822320294045380313118) (lf 112713566560397) (lf 112713566560397)) (node (lf 69826438324303) (lf 936836692819181580) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 114908697043081) (lf 1135014318145765392) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325255864371) (lf 8265069165716397735952) (lf 64325255864371) (lf 64325255864371)) (node (lf 102762974726248130400632852) (lf 1144008871808286764) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 206715166064696) (lf 801732003874881574) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 101715094462613) (lf 1008898686447255592) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 8265006119719660945432) (lf 34638576115755) (lf 34638576115755)) (node (lf 6510321693) (lf 1135019264605519930) (lf 6510321693) (lf 6510321693)) (node (lf 3162383) (lf 828760191729549360) (lf 3162383) (lf 3162383)))) (node (node (node (lf 4764852231) (lf 3293509) (lf 4764852231) (lf 4764852231)) (node (lf 1368103) (lf 1135012667535679552) (lf 1368103) (lf 1368103)) (node (lf 13490512007) (lf 1135020364117164060) (lf 13490512007) (lf 13490512007)) (node (lf 6912794663) (lf 7674512142180183867400) (lf 6912794663) (lf 6912794663))) (node (node (lf 95117487743115) (lf 3309941) (lf 95117487743115) (lf 95117487743115)) (node (lf 11611234445) (lf 7822131135164449013776) (lf 11611234445) (lf 11611234445)) (node (lf 8781650092566125297862) (lf 774711498777133096) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1958125) (lf 936825693676109836) (lf 1958125) (lf 1958125))) (node (node (lf 15944596496403) (lf 1008913529116033048) (lf 15944596496403) (lf 15944596496403)) (node (lf 16443154611) (lf 918817891967795224) (lf 16443154611) (lf 16443154611)) (node (lf 1777815) (lf 9298113870836938735660) (lf 1777815) (lf 1777815)) (node (lf 1144052860663513322) (lf 104464342564912) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 3959676955) (lf 918828887084392492) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956091) (lf 9298167903037351002136) (lf 69823350956091) (lf 69823350956091)) (node (lf 1040479) (lf 9298059838636526469184) (lf 1040479) (lf 1040479)) (node (lf 3490073) (lf 8707746009480191049784) (lf 3490073) (lf 3490073)))) (node (node (node (lf 40134926082057) (lf 3457359) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 1144026468625399884) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 9371702681051725103134) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638012073) (lf 8560027915313891016712) (lf 15638012073) (lf 15638012073))) (node (node (lf 43432789794823) (lf 3473789) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040386703) (lf 9297933711458680799248) (lf 16040386703) (lf 16040386703)) (node (lf 114912858317001) (lf 918826688061063208) (lf 114912858317001) (lf 114912858317001)) (node (lf 8389566579) (lf 936836692953399310) (lf 8389566579) (lf 8389566579))) (node (node (lf 117108257235077) (lf 116559171977244) (lf 117108257235077) (lf 117108257235077)) (node (lf 4228276247) (lf 6641584554839210524696) (lf 4228276247) (lf 4228276247)) (node (lf 5973286937) (lf 7822284277342989189172) (lf 5973286937) (lf 5973286937)) (node (lf 1720444884026638398) (lf 1044949473497514064) (lf 1720444884026638398) (lf 1720444884026638398))) (node (node (lf 86441664369572064459407374) (lf 918841538447507508) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1441187619047669808) (lf 92362869375004) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 8302034753247350751392) (lf 9372081002112122585152) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3227941))))) (node (node (node (node (node (lf 548871) (lf 3211559) (lf 548871) (lf 548871)) (node (lf 8191210140627843104910) (lf 1008905279020490804) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 12953575609) (lf 1134999473395925020) (lf 12953575609) (lf 12953575609)) (node (lf 843843) (lf 9371954905720602493000) (lf 843843) (lf 843843))) (node (node (lf 84122371432583) (lf 3473749) (lf 84122371432583) (lf 84122371432583)) (node (lf 57727649128485) (lf 1008922871206674467) (lf 57727649128485) (lf 57727649128485)) (node (lf 128107132035209) (lf 7822194193255813709854) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449960491) (lf 7674611221371986198536) (lf 7449960491) (lf 7449960491))) (node (node (lf 87420906365063) (lf 3408255) (lf 87420906365063) (lf 87420906365063)) (node (lf 130854635782286) (lf 7527082309176361648144) (lf 130854635782286) (lf 130854635782286)) (node (lf 14027448521) (lf 7379562412976084877352) (lf 14027448521) (lf 14027448521)) (node (lf 8389566549) (lf 765699907515662356) (lf 8389566549) (lf 8389566549))) (node (node (lf 954862087250813074) (lf 138551552344092) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1396149973103722518) (lf 8264898033328603856920) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 15101272265) (lf 9371846808334429126708) (lf 15101272265) (lf 15101272265)) (node (lf 17114833089) (lf 8560036937906308562980) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 1335443) (lf 3277107) (lf 1335443) (lf 1335443)) (node (lf 1008911880453030032) (lf 116553870237754) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 46734412161093) (lf 1144013269854748700) (lf 46734412161093) (lf 46734412161093)) (node (lf 1597603) (lf 9372081019704308629600) (lf 1597603) (lf 1597603))) (node (node (lf 7379454317793767399556) (lf 3490145) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128105521160329) (lf 1144052852273938499) (lf 128105521160329) (lf 128105521160329)) (node (lf 59928551710789) (lf 954849988058759198) (lf 59928551710789) (lf 59928551710789)) (node (lf 130307900154029) (lf 720654015100207116) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 44533509398543) (lf 79168729800720) (lf 44533509398543) (lf 44533509398543)) (node (lf 7718002739) (lf 8265006115321614434320) (lf 7718002739) (lf 7718002739)) (node (lf 696403) (lf 7527082324569524437036) (lf 696403) (lf 696403)) (node (lf 9298262528114529304756) (lf 90170691289124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1253401) (lf 1008895937332641822) (lf 1253401) (lf 1253401)) (node (lf 4362543129) (lf 864774695634288664) (lf 4362543129) (lf 4362543129)) (node (lf 2056413) (lf 1008911876090232890) (lf 2056413) (lf 2056413)) (node (lf 3293443) (lf 8707718976887310499876) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3375425) (lf 10000375941) (lf 10000375941)) (node (lf 125905692598437) (lf 927848738507571264) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670170696942895236) (lf 927851479636181020) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 101160640249904) (lf 16443613413) (lf 16443613413))) (node (node (lf 42332338626571) (lf 3309933) (lf 42332338626571) (lf 42332338626571)) (node (lf 26941055131685) (lf 810727101253779472) (lf 26941055131685) (lf 26941055131685)) (node (lf 8707854109071898132676) (lf 9298077834343338311710) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1648386740300070990) (lf 6272631652368769122316) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 936836693155233928) (lf 878300893584719896) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 64325255864357) (lf 9371900831738748370960) (lf 64325255864357) (lf 64325255864357)) (node (lf 9002984002601856041108) (lf 8265006130714777223212) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8389615723) (lf 1071947981517602854) (lf 8389615723) (lf 8389615723))) (node (node (lf 7969714099905612644488) (lf 1144021519011135528) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 16980123829) (lf 8265042148516679974936) (lf 16980123829) (lf 16980123829)) (node (lf 6241755165) (lf 1144027563506122810) (lf 6241755165) (lf 6241755165)) (node (lf 3522833) (lf 1062950674377408560) (lf 3522833) (lf 3522833)))) (node (node (node (lf 11208417415) (lf 3424585) (lf 11208417415) (lf 11208417415)) (node (lf 11342766215) (lf 927851487487967304) (lf 11342766215) (lf 11342766215)) (node (lf 57729259987013) (lf 1135030259721961500) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274569) (lf 828750301493657608) (lf 7047274569) (lf 7047274569))) (node (node (lf 112711552868493) (lf 3424633) (lf 112711552868493) (lf 112711552868493)) (node (lf 130303739076749) (lf 756683906128085008) (lf 130303739076749) (lf 130303739076749)) (node (lf 1712209) (lf 8264916056523206393896) (lf 1712209) (lf 1712209)) (node (lf 1908945) (lf 7674674273965792755724) (lf 1908945) (lf 1908945))) (node (node (lf 46732801155093) (lf 98966985670684) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702591025317) (lf 1143997876691763224) (lf 134702591025317) (lf 134702591025317)) (node (lf 2023575) (lf 864790088797077556) (lf 2023575) (lf 2023575)) (node (lf 1711436586065690716) (lf 134151156957232) (lf 1711436586065690716) (lf 1711436586065690716))) (node (node (lf 1279038238836817932) (lf 1008900885470511148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 8523341883) (lf 810734797835190300) (lf 8523341883) (lf 8523341883)) (node (lf 1826975) (lf 9298077853035035983936) (lf 1826975) (lf 1826975)) (lf 3473693)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 106113677910169) (lf 1144021519816441908) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953526433) (lf 900814488306286620) (lf 12953526433) (lf 12953526433)) (node (lf 1892581) (lf 9298113888429124780108) (lf 1892581) (lf 1892581))) (node (node (lf 84122371432581) (lf 3408215) (lf 84122371432581) (lf 84122371432581)) (node (lf 57728186064937) (lf 1135023667417153620) (lf 57728186064937) (lf 57728186064937)) (node (lf 8560262138234951729288) (lf 810734798238023710) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846250155) (lf 1044909887320358920) (lf 16846250155) (lf 16846250155))) (node (node (lf 113810124972175) (lf 3539327) (lf 113810124972175) (lf 113810124972175)) (node (lf 35737416605713) (lf 9297969740255699828752) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448465) (lf 9298023796645367906344) (lf 14027448465) (lf 14027448465)) (node (lf 7852433461) (lf 1062937482922655764) (lf 7852433461) (lf 7852433461))) (node (node (lf 1677910035) (lf 756694358199435294) (lf 1677910035) (lf 1677910035)) (node (lf 466997) (lf 7527046284777389129752) (lf 466997) (lf 466997)) (node (lf 761931) (lf 9371864822732938641460) (lf 761931) (lf 761931)) (node (lf 2072801) (lf 828752495148138532) (lf 2072801) (lf 2072801)))) (node (node (node (lf 1409359877) (lf 3522869) (lf 1409359877) (lf 1409359877)) (node (lf 417827) (lf 123151745310778) (lf 417827) (lf 417827)) (node (lf 97926681115943859833552900) (lf 113254932627484) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7852597349) (lf 1004417075240370184) (lf 7852597349) (lf 7852597349))) (node (node (lf 2885804043) (lf 3195235) (lf 2885804043) (lf 2885804043)) (node (lf 1044936279962468488) (lf 6346364587667236257808) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928820162573) (lf 7379562407478526738462) (lf 59928820162573) (lf 59928820162573)) (node (lf 16980484301) (lf 747685508469276684) (lf 16980484301) (lf 16980484301))) (node (node (lf 10035244958226898321416) (lf 878307490117713936) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 133052988022946) (lf 7822320286348798918672) (lf 133052988022946) (lf 133052988022946)) (node (lf 1728707) (lf 864785690750566444) (lf 1728707) (lf 1728707)) (node (lf 139654554599654) (lf 882795697656070180) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 31337759285257) (lf 1135014319085289502) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 1008889885857628184) (lf 101716973658265) (lf 101716973658265)) (node (lf 1663131) (lf 954873077803057210) (lf 1663131) (lf 1663131)) (node (lf 3449251) (lf 1098969576328527910) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221666949) (lf 3506497) (lf 13221666949) (lf 13221666949)) (node (lf 99517413499013) (lf 954870336271843392) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 1144024264971190300) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 936849883133509688) (lf 16443547813) (lf 16443547813))) (node (node (lf 24740957921293) (lf 3244399) (lf 24740957921293) (lf 24740957921293)) (node (lf 59926403964965) (lf 1008885487810871312) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854107422429315212) (lf 9371873817837565493278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 17114718439) (lf 8707601870102859120652) (lf 17114718439) (lf 17114718439))) (node (node (lf 3422740499) (lf 878307490654584856) (lf 3422740499) (lf 3422740499)) (node (lf 11363716797751741415444) (lf 711652306021744664) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 729111) (lf 8265042159511796252716) (lf 729111) (lf 729111)) (node (lf 8523833403) (lf 828755800662409258) (lf 8523833403) (lf 8523833403))) (node (node (lf 7969822190145161560200) (lf 864785690750451747) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 16913006772) (lf 9298077831044803428376) (lf 16913006772) (lf 16913006772)) (node (lf 16980386013) (lf 1135030259721961530) (lf 16980386013) (lf 16980386013)) (node (lf 3277077) (lf 1062953972912341040) (lf 3277077) (lf 3277077)))) (node (node (node (lf 13745036271623) (lf 3391821) (lf 13745036271623) (lf 13745036271623)) (node (lf 26940786663461) (lf 1144024269602144328) (lf 26940786663461) (lf 26940786663461)) (node (lf 57729259986953) (lf 6641584558137745408030) (lf 57729259986953) (lf 57729259986953)) (node (lf 7047028777) (lf 1062937482117349384) (lf 7047028777) (lf 7047028777))) (node (node (lf 918828891648401546) (lf 3539321) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11476983951) (lf 9371702673355143708688) (lf 11476983951) (lf 11476983951)) (node (lf 53331750412361) (lf 7084360464600666636328) (lf 53331750412361) (lf 53331750412361)) (node (lf 13651140117478999998514) (lf 9002947933666353479692) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 83418980840614172431630340) (lf 105557411520540) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16443154581) (lf 711652307900809240) (lf 16443154581) (lf 16443154581)) (node (lf 5973385289) (lf 954862082686664756) (lf 5973385289) (lf 5973385289)) (node (lf 2072821) (lf 936849888300892216) (lf 2072821) (lf 2072821))) (node (node (lf 10478164980977407000588) (lf 1135001675037114412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 12953575583) (lf 918821190502694940) (lf 12953575583) (lf 12953575583)) (node (lf 1585320401457348696) (lf 9298086860234290741312) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3408159)))) (node (node (node (node (lf 1335429) (lf 3178801) (lf 1335429) (lf 1335429)) (node (lf 123708011454623) (lf 107215269134394) (lf 123708011454623) (lf 123708011454623)) (node (lf 1597507) (lf 98959939239964) (lf 1597507) (lf 1597507)) (node (lf 1876131) (lf 9372081008709192351820) (lf 1876131) (lf 1876131))) (node (node (lf 110512261111941) (lf 3359067) (lf 110512261111941) (lf 110512261111941)) (node (lf 92919941079177) (lf 1144030866671910996) (lf 92919941079177) (lf 92919941079177)) (node (lf 5302231115) (lf 7822230222052832739358) (lf 5302231115) (lf 5302231115)) (node (lf 68726792478765) (lf 8560117987306438590472) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 10671480967) (lf 123158389325859) (lf 10671480967) (lf 10671480967)) (node (lf 1369121227708629008) (lf 927820693310488592) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 15101206733) (lf 9298077839840896450600) (lf 15101206733) (lf 15101206733)) (node (lf 134706483601589) (lf 9002749779680795328532) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 2080563207) (lf 86865915363358) (lf 2080563207) (lf 2080563207)) (node (lf 3825541145) (lf 810731499703140376) (lf 3825541145) (lf 3825541145)) (node (lf 1007699) (lf 9371900851529957670964) (lf 1007699) (lf 1007699)) (node (lf 139654889996480) (lf 6789203550022498926628) (lf 139654889996480) (lf 139654889996480)))) (node (node (node (lf 2483134469) (lf 3506487) (lf 2483134469) (lf 2483134469)) (node (lf 1466531) (lf 139648916504634) (lf 1466531) (lf 1466531)) (node (lf 125908377215173) (lf 139646432919580) (lf 125908377215173) (lf 125908377215173)) (node (lf 7315693637) (lf 101165807853624) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476770955) (lf 3342691) (lf 11476770955) (lf 11476770955)) (node (lf 10994520700901422022666) (lf 7379382255796850196496) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 100344237589254090412032012) (lf 8265006123018195828766) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 139104127393965) (lf 828750301762093068) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 88520417992845) (lf 954870333050617872) (lf 88520417992845) (lf 88520417992845)) (node (lf 1482805) (lf 9298077826646756917264) (lf 1482805) (lf 1482805)) (node (lf 64327135043605) (lf 954857684640153644) (lf 64327135043605) (lf 64327135043605)) (node (lf 206715971502136) (lf 1098968479770247204) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 10330573028832560988168) (lf 878307491728326696) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 105565532881048) (lf 7527136356769936703512) (lf 105565532881048) (lf 105565532881048)) (node (lf 6510321749) (lf 927853678659469370) (lf 6510321749) (lf 6510321749)) (node (lf 3326217) (lf 1062942977795948586) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1006706695) (lf 3195205) (lf 1006706695) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 1008913531800387648) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 98531217785703672605851654) (lf 1144026463994478620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7047274567) (lf 7674476113383164837896) (lf 7047274567) (lf 7047274567))) (node (node (lf 42334217805837) (lf 3178869) (lf 42334217805837) (lf 42334217805837)) (node (lf 59926672416781) (lf 6641539514444890226704) (lf 59926672416781) (lf 59926672416781)) (node (lf 100948774286038799349235726) (lf 9298167906335885885470) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 2089199) (lf 8707628891700623392780) (lf 2089199) (lf 2089199))) (node (node (lf 12013756563) (lf 927848735823216664) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025331) (lf 83566776254488) (lf 134702591025331) (lf 134702591025331)) (node (lf 12617996333166321254422) (lf 9298077842039919706156) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 16980599019) (lf 1098971778305130538) (lf 16980599019) (lf 16980599019))) (node (node (lf 3959660571) (lf 900827139401121836) (lf 3959660571) (lf 3959660571)) (node (lf 1564735) (lf 8265096191712208519192) (lf 1564735) (lf 1564735)) (node (lf 1135030266232471756) (lf 7600959383852160712768) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3408153) (lf 8781505964177399201848) (lf 3408153) (lf 3408153)))) (node (node (node (lf 22541666230281) (lf 3359055) (lf 22541666230281) (lf 22541666230281)) (node (lf 31339370061863) (lf 1008918479804039244) (lf 31339370061863) (lf 31339370061863)) (node (lf 99135164195684672269221896) (lf 7822176178857304195102) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15638241481) (lf 738665108900970504) (lf 15638241481) (lf 15638241481))) (node (node (lf 17043571204103) (lf 3391869) (lf 17043571204103) (lf 17043571204103)) (node (lf 16040419471) (lf 7379472327789397770256) (lf 16040419471) (lf 16040419471)) (node (lf 44535388905489) (lf 9297969753449839362088) (lf 44535388905489) (lf 44535388905489)) (node (lf 16577880243) (lf 87970460073998) (lf 16577880243) (lf 16577880243))) (node (node (lf 117108257235091) (lf 109964249595932) (lf 117108257235091) (lf 117108257235091)) (node (lf 3825623079) (lf 9297870665461944008728) (lf 3825623079) (lf 3825623079)) (node (lf 794713) (lf 7379562419573154644020) (lf 794713) (lf 794713)) (node (lf 2089087) (lf 1098979474886524984) (lf 2089087) (lf 2089087))) (node (node (lf 10551960982613777399830) (lf 107214463778868) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1581121) (lf 1144001175226662940) (lf 1581121) (lf 1581121)) (node (lf 15101304993) (lf 9371900858127027437632) (lf 15101304993) (lf 15101304993)) (lf 3522847)))) (node (node (node (node (lf 1597575) (lf 3326257) (lf 1597575) (lf 1597575)) (node (lf 864779649745617040) (lf 112163272884282) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1614019) (lf 927840484519739420) (lf 1614019) (lf 1614019)) (node (lf 1990891) (lf 9372081009808703979598) (lf 1990891) (lf 1990891))) (node (node (lf 110512261243017) (lf 3318163) (lf 110512261243017) (lf 110512261243017)) (node (lf 128104447402121) (lf 1144037461594194016) (lf 128104447402121) (lf 128104447402121)) (node (lf 15772262603) (lf 864777994169171998) (lf 15772262603) (lf 15772262603)) (node (lf 13429788191944845590572) (lf 8560226073697495678984) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 1187857) (lf 878288798419763216) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 1143993478645497872) (lf 1466419) (lf 1466419)) (node (lf 123709085524113) (lf 9371900844932887904296) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135041812513980628) (lf 7010591491709087449108) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 10671562903) (lf 918841536971112478) (lf 10671562903) (lf 10671562903)) (node (lf 4362543157) (lf 7822230218754297856024) (lf 4362543157) (lf 4362543157)) (node (lf 1007643) (lf 900825483422728250) (lf 1007643) (lf 1007643)) (node (lf 3227907) (lf 7674674287159932289060) (lf 3227907) (lf 3227907)))) (node (node (node (lf 9463472261) (lf 3440955) (lf 9463472261) (lf 9463472261)) (node (lf 88255274378863047984037892) (lf 900827140743299136) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 125908377182341) (lf 954868679756480540) (lf 125908377182341) (lf 125908377182341)) (node (lf 6778560549) (lf 127554087092307) (lf 6778560549) (lf 6778560549))) (node (node (lf 11476885643) (lf 3342697) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 9297843639466133225488) (lf 11611234443) (lf 11611234443)) (node (lf 114912724033677) (lf 8265042151815214858270) (lf 114912724033677) (lf 114912724033677)) (node (lf 69826438291535) (lf 1044923083876270092) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 720655664502898824) (lf 1144021517400522768) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 29140480991253) (lf 9298086833846011674640) (lf 29140480991253) (lf 29140480991253)) (node (lf 134704470204565) (lf 7379562415175108132908) (lf 134704470204565) (lf 134704470204565)) (node (lf 1693417238545760312) (lf 828753601639153702) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 88520954912905) (lf 1008898681950724136) (lf 88520954912905) (lf 88520954912905)) (node (lf 11585104751532957909018) (lf 9298023787849274884120) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 6241820749) (lf 1144026463994478650) (lf 6241820749) (lf 6241820749)) (node (lf 3244303) (lf 855785088431358000) (lf 3244303) (lf 3244303)))) (node (node (node (lf 9597689991) (lf 3342661) (lf 9597689991) (lf 9597689991)) (node (lf 2751782919) (lf 1135014321366990912) (lf 2751782919) (lf 2751782919)) (node (lf 15503843527) (lf 1144027563506122780) (lf 15503843527) (lf 15503843527)) (node (lf 15638257831) (lf 738678308946083848) (lf 15638257831) (lf 15638257831))) (node (node (lf 112709673787531) (lf 3342709) (lf 112709673787531) (lf 112709673787531)) (node (lf 15906218155) (lf 8264852992934283558928) (lf 15906218155) (lf 15906218155)) (node (lf 8191291231262545068174) (lf 7084324435803647606824) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1958121) (lf 1044912086343614476) (lf 1958121) (lf 1958121))) (node (node (lf 46731190509587) (lf 1135014318682636312) (lf 46731190509587) (lf 46731190509587)) (node (lf 134702322573461) (lf 927825091356753944) (lf 134702322573461) (lf 134702322573461)) (node (lf 1728711) (lf 9371900847131911159852) (lf 1728711) (lf 1728711)) (node (lf 2072701) (lf 107762877497392) (lf 2072701) (lf 2072701))) (node (node (lf 3959644179) (lf 918841537910636588) (lf 3959644179) (lf 3959644179)) (node (lf 4362592287) (lf 9371954879332323426328) (lf 4362592287) (lf 4362592287)) (node (lf 778271) (lf 9371846814931498893376) (lf 778271) (lf 778271)) (node (lf 3522841) (lf 8707800052675719594040) (lf 3522841) (lf 3522841)))) (node (node (node (lf 79791760605864921497911300) (lf 3539279) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 57728185999399) (lf 954876383787122766) (lf 57728185999399) (lf 57728185999399)) (node (lf 128106595147973) (lf 774706001218994206) (lf 128106595147973) (lf 128106595147973)) (node (lf 1049465172316979368) (lf 747672308155727880) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 9961376916589078724614) (lf 3506557) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583311) (lf 9371720687753653223440) (lf 16040583311) (lf 16040583311)) (node (lf 123709085573325) (lf 954855485616898088) (lf 123709085573325) (lf 123709085573325)) (node (lf 7852679253) (lf 9002866869972572291086) (lf 7852679253) (lf 7852679253))) (node (node (lf 117110136316053) (lf 116561319460892) (lf 117110136316053) (lf 117110136316053)) (node (lf 3422871575) (lf 756688304174596120) (lf 3422871575) (lf 3422871575)) (node (lf 729113) (lf 8265006135112823734324) (lf 729113) (lf 729113)) (node (lf 14093884496544365527102) (lf 1098992669026058320) (lf 14093884496544365527102) (lf 14093884496544365527102))) (node (node (lf 105014166282383) (lf 927848737702264884) (lf 105014166282383) (lf 105014166282383)) (node (lf 175926223028280) (lf 864783491727163420) (lf 175926223028280) (lf 175926223028280)) (node (lf 843877) (lf 9371864833728054919240) (lf 843877) (lf 843877)) (lf 3260709))))))
set_option maxRecDepth 524288 in
private def p36608 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3a1c0038e9320a23a541518e9f05c60b9472b8ea1015a1a1431682bb101e0cbc3cd86f311823a943849002a0af0b947505051800e3a4c19b90511d4a0d248468e5ca0a3001c749833704621bcc197400786660c8400348b18d4223043cd880f0575216675187bb85fe396a3d7c7ad11911ea64788804866708b474382db045e3a4c11683331d0d0af616d824c800f0cdc7468231000e0af4162825504a6192c0248ea10e630b5c72b42bd866e001c11882bd0c960b9412a42bd800e036c752824d05b63a1c0768ea10c6a0cdc1b38e9b057a1a461718e56857b02b4259905705790d9e11880510ca20962126cea1066e3a341188e2d04aa094c74d864500923a7c72b84cb096641441b382fd0dd103b675083371d1a08c434186851d463a1c16d8e2d04a63a6c0248e5709960bdc259905081b73a8419b82310c9e095412c802d009201440268e571d36397406d868501d9036e75086370966106435088c5118e1e843d488590f7610bc0b580db015a03b616d8e86800f3a3413680ed1d26001c74a909521263a1c1629087101e1e6c40b838b0629001e12682db000d0c8e46086a0800f09343d782a31d3e0a54741865901da3a4c1368e87210e0c8c408879d100e099400386911d4218b484c469185ca09363d782a31d3e0a54741865901da3a4c19b8e8d046242740098015005a0124028824d009a395c74d8e5d083218c41a18ea50d223a1c84087310646204c25284b30f423a8445887730c1a1a0435c4691a0da3a6c72b8ea1099612cc348509d8f5e0a8c74f82951d0619640768e93066e08c412d86110c56192c328864f1d423a6c75284190dda426474389d9213702dc16149d98462096c3288e9b0c963a847468e57099612cc4ec9050a1334244342881520b318343d688b68f5f0cdc7468231058a41643d78e86a0b30b1419b8231212e416412d86110585416619b9097058a3a34118804920b2395a84bc2c51d1a08c400980b704b6395c32582d71d41424e19b823106760cf472e90931d49425619b823106760cf472e8ea505b6424e026864f04b5424634282b8a11f39ac0e083b6a10f0b148438e8c81db03b472e8153066e422a846c153211708c41965089900a23c440b40ed81da3a1c16d8333866e08c484486110c260ccc01082c2a1130cdc118825b00260054199861f0585416616b8247a0da3a82076c3371d1a08c412380ed0f5f0b241658e571d420124325825a81db0cdc12389dd1d4a0d2474a82a31d3e09b474682310f5e184c3258651049a41641988ea11d361294010868509660ae472b880f01da1e6c08f9085902e0c5a3d7c33713ba3a94317823104b60054016804900a20cc472b8e9b0c3e106439884a509661ebc7504247866e0b1412390851d2a0a8c74f82e51d421a1431682b9101e1e6c46090030ebe1c2475286f30e41421e84082b91cae1a141738ea0a10b091c19b83491d4a1bcc841c76f0e41420605682c9056d277611889dca0ff23cc408507d877a41e283dce9506ea41e61ac8e92a0ef0db412a507586f23a62413c7a5104d1ee683487b8a0e708c41ac9052a0e3107c0288651088941be20f80510ca2111a836c68b058541ae1ac825a8fa31ea43e8506991e2203a833c3771d294196403882391e6208a831c5d1098d13461bb8e92899713442d284caa0c3227c3dd505f8de60cca716c23100a2194412b4e29918a2e3e47087fc93b718e401c82428d23349c4ed833b067e3a5473d825b04aa3a34151829506ce3a7a060c69101820b0a4eec64f0de60ccc00a825a93b319944ed825b0c961ece17b86e886cf3a0c332827b19c60abc1b38d2713b2276c4ee8015005a0124028824d009a395c8288e9b1cba18c43988e8705ee1ba434587af8ee21ae2398c0ad06fe1e6c40782b706420cb4749437f8f72215406d816b085d0d9e1c4827b19c619944ef8e2d1c520d9c1a983af0492092c7528e93171e1cc41bf81b71cd61f543ec87b30f5e223445285570be6112c6aa85f90922353422284671d3541763d088b10c19416e32586e8a0b318ac3258ea10d0a0ae482bc6a120ab203c47888c0a0a70cb419780150c26096a828ce571cb6050c0918af8a09f172c2c085fca09b08b402d8264a09724143f650498aae1fc44748890a08f016432c8264a08b100c821c8e711d2212a820c8eb207f234c434503d8bc2161c28f85fc9cfb09ec1378e7ca077178c8095039890611fc2b45037846e0cd237ac5690b661bd4314875b0e5d40d6800820b2067078c0154493892615642465031883e14fc3268448a05f162c0e5502d8b160732815c8a3205323e444150278b8614ec0f49025910a23a43f250238b7a07a42f690218fc6407e47c88a2a03b125c25b501b87e6341280cc3f31b99405e1d7817f039540562f18459093a13f426f501388b2138a808c49d098d403e73f8e8b04fe3a3a806c1b720171fb448287d4a013177c0ee874f03f2401e3bd90058fea22a448641cf83ae0efa0e2c1cf0aba071205fc0bf0585400e342869ea003068c0f0820a9fff0e7c1ff4ffd8bbe074c7f94ffb87160f647fcc32107053fde04f848e869b0c841a64ff58afe0e6c39c4ff387be3fb27f8c1c7039202641da4fef8bb215b42db85ee9fdb06640fb4feb8b7213e425b4fe98b72176427c85eb8af217aa05cc0b5017216ca7f3c229047d) (ReplayFast.packedGroup 6 0x7fc26842b586ce3a1c348908883ff3a54741907503fe41ca131c22d100a203c1328005057507fe13183671d063a1c116824701b609b415a8ea30d0e0d4c132904d000a396c15d880f10221e6c3ce8817119a181c1fb8e6b03fe0fd43bb86c08c0f036c123826d062a3a321a9c3671d0e3a8c343822d048e201c3ce88110d220aea15ac3671d0e08b430390870f420ad41a947a186ce3a1c11690570c0f036c13183671d063a1c13688110f3a201c82687ba84c73a541b38e831d0e08b430186070cb63a8c693837704c60de47498e9906a6204c3d0879f05c641e472b814b02a602b400780351cb90d4e1b38e87045a091c1a94691815a1a42833c2ff1d31349e741865b1d46036c74a8d27009209244ee82ff20e9349e11880db055e191412d8d271d050d4e15d80af0f7502a683380a91d2641ec010801304620d4c12d86130661419e0548e93002608c483d80db055e191483540a9a0f602a400983671d063a1c11682470462422c403879d10220aec3428ea10c96096c1b09066a11702a484683671d063a1c116824701b609b4746904d06f6396c74c811305fe3a8c34382bb101e20443cd879d102e2334845508d9d06424c06d507b9d06036c83d8e93211a424e32c8e9f0546419a846c367015241ec749908910221e744668807101e1e6c40b8e831d0e091c06d826d1d1a41341bd8e5b1d32044c17f8ea30d0e422e36083150eee0fdc1fa508986ce3a1c1169057848e0aec3429056a0f7008483cc0db048a422a578c6871d451e962098e6a86eb1e64007436795e23a641b383750f4a349e74a837720f12bc61ba87a520f52766091831286eb0b6c11883750c8a096c02489dd05e6276474c49dd9cae091c0038e8d1cb6050c0918af093b3036c1ba82991d061e941bc8e9486eb0b6c3d28e9501b63a7c15782ed1d320dd474989dd0e663a9234ec37900b63a6434e82648f4b0b6c3d2868d06c2036c1518e9f048e08c41618013016e27623d2c36101b60a8c11882db0dd2192c34587a504b523660ff8e6a8f9708ac132837b00b63a641798e5a848f3a3411882c5048e18443258ea105ae0b2c72b909b1d0d1a7632d8d26848f0b14746823109763974123802d006a096c72b90891d420b2c74383591d260d8474a837506ee3a641b3c2ed1d05091e16284bb1cba3a3411882471d420b5c1658e571d0e012405b825b01d203c408f84a506b23a4c1b68ea51d4218d41b08e95016e036c1368e8d04620d9c1618681072a0c6c40c879d11861c1c34e4367894a1bb47508635016e036c13680071d1a08c4161868106ce0c6c1fb83d10ebe1c4c34e88d911c223121b3c14d10321e743e58366848f0b141238e5721130124118908904b51db63ba876d017142261b68ea506c23a543718730a103422418d507d898a112283bc4190c7614dc2174247858a12ec72e8e8d04620b24743868b048e3a941b690970585414e1bd8e82a0a30dd474a44bb846201341b5825a848f1bec1628e8d05923a1c118868b017e001c7158e2f02b6091c12d835906c23a4c74a90511d3641dc25d90531cd541de20f84490d7241c42e984c18b06151225dc4c1097616ca829c76d07a210241ba8e98a0a3053437682c5083218ec29b837f085e129406b86b90ebe2372123ce8d05923a1c16282310f49036e746823101b60b1482882570026012472b82c905ae091c743505181b60b147168e9b0832001c746862b0c96193c7508ea505ae0b2c72b8e8700920af405b836b06b20d8472e8e931d2a03c429b803b094a0dfc21750038f921f7e47888208f631ec43ef4d2785ea3a8a46ec71302e222c63e888dc90ab1a0c32a869f0c1a230447888ac86670be472d424d883e112206dc0db1d4a08c412683611d2a0ccc02482e304ae1914398c7331d3d0cce12683611d2a0d64749836b1cba036c75280070462395c01a83331c5a3a6c20c863b0a6e0dfc217873109663a84325868b04ae1e9600982c28e63395c1998e2d1d36036c752863b049a0dac72e8035083214dc00383591d260d8474a837f085e05347468e870e621e6c3e4881702de05c406883a9074e0c4a398c0ad049a0d64749822f06c23a54746880f21020aec83e868706ee3a6475182fb1d050dfe0a6885b0f4a1f3c1b34333849a0dac72e803506b23a4c0a680db1d4a08bc1b08e95000e0b6c172824f04a23a1c7508685015a18d415d880f0f361f244608333094a12cc74d841f089214d41b3c39b02dd0cce3508ea0849b036c752800706ce3a6c31d824d0c963a8415e8e57099612cc69382db04b23a1a15ec23100920b8c12942598d0a08b4398424d81b63a941b38e9b0c761064118825504b20b6c17182e5005a01347438e571d42397411680ad0d0a12cc29b82bb085e203c478885481b708c432780db06da0b6c12a40ed91e6206206dc64f046241dc74382e51d421a14116836d05c60d9c72b8e9b015a12cc31b88b0800f001c12682c501da3a9417280da81db0cdc0038231057a09640268e5d0092395c016824d058a0d9c74d8419066618ec16d82e51d0e3a8407680ad09660aec834837e857b0934348824d058a001c32582bd1d0e3a84076862b066e0d9c74d83330e6302b425988b0849b001c19b8e8d04620954129864b00923a84398824c800f001c7499003066e08c4829500386660cdc11882c505b6)) (q (ReplayFast.packedGroup 6 0x1c73d82291c5638bc0de8ea50682090c01e8039006e3a6c72e8e57098a101c1b182e9066906f60038e7b045211241218337080e0ed2057c0a904da001c73d863d1d4a3a341418e95080e0d941da40a980163a4c0038e7b045202a474182ed05f60be47468e871d46396c1638687015e204c40a88e1108a1ff446480f3066e0cfc1a08e5d1d4a0554315863f0c723a6c750853f048d05560058e93000e39ec07983411d4a0cfc72e8229047e00b401e84491d363a841b390308153002c74980071cf602a474381551d420b3c1318337067e0d0419c8e5d1d4a3a5419080071cf60b3c31c82291c5638bc84882b7102623c447087f9101208fc0168001007a00dc1328e9b1cae194c32c841f0c9a14fc81884c31d3e111c0c584bd0312120c23f81bd004e054437a415580163a4c0038e7b02aa098c19b834106723a9474a8773080e0f3a131c0a91d0e001c73d80f306661fe472d88f105fe0fd20aac0a91d0e001c73d8153858e3a32054c00b1d26001c73d823505ea3a34751865b0f96201447888c10ff202a416982d51cae0b8475040a99d46002c74980071cf608a4079833706820ce47528e95080e054c75086390d061a8411f84a5007a02a20a9c2df02a903ce0038e7b045208ec11e802d007a00e401b86390c7a3a6c72e8e571d423a9426290308017001c73d822900163a54746828302a60d7407987f911e220142688e8306b63a641318e8705e61a7472d426386b63a642688e8302a60d7407987f911e2002c74a80071cf63a34141826306662162268c35b1d32054c1ae80f30ff223c440780071cf608a417682fb05f20d7c743435b86b60d763488e8c86b73a340058e9507f2054c0038e7b05061b0c07942e18d1602dc17082c284830c4c076c0ed0ff503ce0058e95000e39ec746828304820d6a077c0ef002603ca1adc0071cf608a411e823b0c7a13447524241800e39ec114835d06b63a9472e863d007209020a9c00b1d2a001c73d8345068e3974752823702a517fe326872086bf3a8c72d80af8d0e02ba199c05b04520d7c13285ff0c0608f419980ae86bf08a4402880711e223cc3fc8811047a1804057415382a60d7c82f40af815e0aea303c7cf11a21ffa1aac5cb0a890cd602380f10eda0f52199d0690ff10cbe11b835720bd0ad644f885c82af08fc13683b482ab1dcc1ea414b83820eea00ec45d0055002e11b80071cf608a47158e2f1d1a002c136826f050e3a0c74f865f04d6006c00e8067065a0cd419b835506ae184c30f86f71cba3a9419980390c7a090c400867f113e118c81c885d1d3603de20c85370859002e11b80f70016007430340f7846e186c1a8832e80173a3415a8237000e39ec1148e2f04d60a7474f86330d4a3a1c1638351065e0cb437586f30296055c0aa81531d4a397401c834b04761fe43fd88f111e61e6440788ad1032002c75182fb05fa3a641058e5b015e0aec172860b001e0f6418980f708223242005c6870caa002a352c2b50d4a0bc411b8351065e187c16182df0dd11b0e3fd80ed06291a9611b80210c0f0d4419642b59d1a08dc0038e7b04520ad447887f906a21a44303823f007239740a9832c8c0f0d440038e7b0c7a3a9437986068d2308dc0038e7b058a0b4c16382d51cae3a1c75080b720d9181e0038e7b0c5618e475087730e4113460038e7b005a00f401c8e9b1cba14fc0a981888893191c0038e7b005a00f401c80371d36397472b841f0a7e41f215ac35105690fd675182638cb61a1c13143538d061a7a15ac237056a0cb215bc80f100a0ae415b8603000a099215ace831d1a08dc0038e7b0452008400a802902a6397401c82b5065e184c30f86eb0de63a9431e834b04821ff43ff88e111a2231446d833306a60b0c16f8ea107ea1c4c3af8411079d0fd60038e7b0c7a14d429b8e9b08920d9e25286a086a7001c73d8229101e3a34743826305720aec32d80af1d46396c0038e7b007208a41a5863d04821fec4798819062a0f648334333800e39ec16282c705863a1a15ac0071cf6201474182290c06099402d82b51cb50b9611482c7056d0ad615a8ea108221dc41e742b58d0a1a0c74382f71d4509663528628848f1dcc39440a981523a6a06dc06904d502a60038e7b067e0d0472e8ea5009e40c2003c0db000e02a414a8e9506ce3a1c116824704da3a3417282e31d42395c34280ad0576203c3cd8817062a0c5c1fc812306663a620ffc7ad11bd001e0ff80db01520a5474a8e8d04b23a641fc8247000e1e9469242598152036c14c823103fe0be417d89dd0092416c12d41ff86da07fc752400b8576002c30641ff81b602a414a8e9505321cc2054c0a901b609b412383671d0e3a0c0ff82a31d3e196415a82630f36230445c82e505c63a8472b862d04b219c43508e9b08c6129483840a9a0e602a215ac3671d0e1a143438ea10dba3a8a054ce8301b607fc1518e9f0cb20d9c743826d1d260ad4408879d100e41341bd8e5b1d320fd47498e8301b609b41b38e87045a07fc1518e9f0cb20ad4408879d100e0dec74c904d1cb6099402a88cd101e1e6c40b80a9048e3a3417f8ea3062e1b0c08f84d311b2047215ace8301b607fc1518e9f0cb20d9c743824704da001c15a8353077a3a641b0840707990fd617f8af086a708b415c82b70c120014004826520ca0ca20ffce831d2a) (q (ReplayFast.packedGroup 6 0x213c48288a90fda229c0fb85930bdd349e17081f6971f0f8431ec63d0d390a7614e890290430f842ee85bd10412bc636a84dc8f431e843f646f98eb61d6431445318a621d6437c49dd91b6339246fc10f09bd236e29685d10a8923662968544919b10c42a048c983321822460c0c303d9221607a886583da2176061813e90b314b42a048399152229a410c57910231bdc2f7480f832606d2404c1d703d520160f587fd85f21f5a0aac1d3032205540fb40a7a01606d2052c0a50022029a3fac7ed120a1f2e42384008f7f05941afc52706bd1eee1f28cdc8d9f1d243b246c98d921b3c31447ad8bb23fbc45089050fda3fb23d2c5dd0f391e8648288a08f3717743cd479d8bde2284482879b92061dea315c5c90c55198e2e486628f33078c08182028ee30c840e743f58ae6149c1fa476d90a620e2398cfef0def0ffc37ac8a71152213a1fcc3f911051bce45086eb920a240a352c7430d3b17741f0877a8d2317741f5877a8cc70f8c1b344c5898a1fa231fc5790bdd18f64818905108e0ffa319c1dd0e92177c0cc832107ca0efc41e88f90fde07da315c3e106cd182e47c88f68c13177c1ed81dd03ed181647d847f0a7918064518fee89a32224262c8a911fe1d92241c8f910c911fe47488848893149c2b6853d20563fba206c8f707f323e448343f58a7a06d41dec88311f21f5a1b3c5dd0e86098c47b88f9120e1dea1afc53d06bb221447487e503d50d6e3b285ef066b407c47b43338b3e1d92189c6fb0ec90bfe45487f485f740840f542f991f21f8a17ac73905d3229c45488ec85cb0f7c7fe82e187fe0ae63f6829d920a211a131c7430ec905560f5814b8fda03ce48287e081b7178482740af83c60812054c5d10862150a02ac3a70afe06da006c2330cc6036a001c0071cf63a3400182c705aa0b4c7438ea11cae002e11a82e08013011c078400380aa3a340058e93000e39ec1148003023e052c0578e8302aa3a7c143863301e61fe4478880f104222b40548329001a00240a682e51cba3a1c17882ef1d46396c32a81230c1a395c34180b7008e3a8416f80e88153052c74680071cf6055474f828701e61fec47988190ff223c4465880f015e3a0c02a80a91d3208a4304860505723a1c1788ea30d820f8418a423f858218a20dec8ed02af22a43ee415581523a640058e9320a2052c02a800b1d26001c73d822902ae3a9431e86ed02aa0d8c72e8039029a08fa0aac0af1d060a740aa4157815e3a0c14e836502ab10441da414b800e39ec0058e9306723a5419f8e5d066e1044847400382aa02a474c8e8d1cd60fe474a83f700163a4c0038e7b029623840018337067e055c1db414b82aa052c746881b062d052e0548e991d1a39ac1fc8e9507ee01540058e93000e39ec114826d037a052c72e8039029a0ed41b28ea50c7a1bb411fc24306521f7c3fc414b86c6052a0dec00b1d26001c73d8337067e0eec0abc1c11cb905560aa823f1d2a002c74980071cf608a40de88e10ffa000c19b833f06823974752876f04c63a6c31f803d02ad098e326853f0e5106f6746881b0631000e02a8e8d00163a4c0038e7b04521ff441280f3050e3a7c00180f304da1b8c0de8ea0847f3a340058e93000e39ec19c8283062603b407940039d4a18f4376824300060ca20aace8d000e39ec11f8263103623843fe80f305060552131c3191d1908fe0058e93000e39ec19c815588223a5202ace8d000e39ec11f82831d2a10440548e9900163a4c1de8e8704c60bc475182ef02aa3a340038e7b1cae0b4c72d8123047e09b41438e9f0cbe0ba475086830c7200dc11480550632206c40c88e111e61ff446182430d3e0cdc3af83ce80ab001c73d80a904c63a640058e93077a3a1c17781551d1a395c1698e5b024608fc13682831d2a0a1c74f865f05d23a8431c80ab006e08d411483db04d60ed402a833701fe090c5c787be85d33a640058e93077a3a1c11a868b05be0b0c00d826a847f3a340548e9900163a4c1de8e8704c60bbc72d81551cae048c0038e7b006e0b4c0a1822905d208fc07986390c660ce47508e9f1d2a0b7c14e8ae485d33a340548e9900163a4c1de8e8704c60bbc72d81551cae048c0038e7b05a61fec4798819062d05560548e9900163a4c1de8e8704c60bbc11a8e8d000e39ec17082dd048e3a84340863905aa05543fd87fd11e6238440c88c50d3e1a843af84a505d20c54176c3f707a10ba674680071cf60b741418e9507a20bb407741559d1a001c73d80a91d32002c74983bd1d0e08d41708ea105aa18e4123861f0c220b7405b826305de08a40aa82831d2a0ba44ed82431cba00b41b183cd01d20bb6207814685d3001c73d800b1d260cdc1a090831d49055674680071cf602a474c800b1d260ef4743823505c23a8416a8639048e1a0416e822902aa08f4461833711e6206418a82b787ee0f32131c0a91d32002c8298e92848f08d405b82dd0585054e46786c0815f02a474c800b06f63a4a054c0071cf602a47438153015d02a605480071cf60bb4746826f1d0502be05480071cf608a405788e110263a341378e8305f60be41af41bd800e39ec1148262815f02bc3fe80a904da001c73d82291d1a0a0c74a81bd1d42091c752840d04c70ed419b836913b63972123c00b1d26001c73d82290682276c72e840d06c60ed20dec00b1d26) (ReplayFast.packedGroup 6 0x67c2f3810d028e080c043808f03c240ca895c20d2253067c2f385a9021a080a835d06b114d449e2bb874f07d21e92891d1230f06352a46fc5e708b2142446f5125914e22a447690ec8cd3161433451239a5e1e3c88f8d46a027179c809512181ca00aa88fc5770b7a41e2809c11b20254476293853a90fb21f4473511b833e083488cc5e707ae04341045087a10e1f6284cc5df2131445e17c8848a22b41ac3ee51138b86433a888c5890a5a15140ad88cd221e350457a90b18b8e42c2887c21b20790d7e2e1835ea21b05ac0f5510b82d60d7a884c6fb17f11e9e007889f0f4d441e2de81d31d3f177c74f46698e3619a2882c19103692fe629685d317f1440e04d91018a42051a87fc0c3028543f603b81b6a1f7177c1f58feca1f3404c6a150f787321ce287acd4101de034427c8ebca1e7228c878c8f90fc607b2877c66f21db0e6439e50eb876a0712874c0c303d12bc622c8af0a1cf162c04d8149028e02cc078804b008e439624590e38aca071a870c73d11ce421e4749086911322a444447c790a61f1a43bc90510ed06e601f80e8836306e42a781b0a1bf167c2c881eaa1bb0d0c0f550db8a9e0e1a86cc5270ae205ac38785c30a79233629688cca1af03442768132815314b4054407b8cde15ec03d844d09e211ea86ac3e107fd15062ec8cdd0dea3ffa21bc4370a81421e4258404898314b42e9871b098141ae45488ed0e79403e0ad81d103d522de2b990868cd314b42e9906a85273eb4149900e829f19a41d283e10d3a3ffc201874b0e9a053a415c3110809053e13d860d029e22dc422882aa077141c81d50d38236350a868c7492181433e0b281ea9a4f177c69350cd8a5a41aa865c12103d9432613190a78e72182685388f685730f6c0c883ff05721822863cfff2146182c42450578b92058c82b90c58ffa06d2861c74f21830fa4803c5dd200d42ae2bf90aaa17f15fc2e4852702ca1c1c29e90bda11e1ce285dc7432169426e2938165213542e638b871d0c5142de0c08179005542d63849074a167075c82b50b181a207a2857c49d0b6542b62bb8fef0e1e0bd23cec5d90b761d0c3ce50ab836a06f439c50a982d6170c387835ea14f23e447250a58fd222a447f50a38e9242863848764a00f401c0fb509f8b0a072284ec52721371c1c29e47bf8b9215fc38387bea13307dc15c8402a12f0a7420050958dae1e02849c15b03d5217607a885ca123026c816508fa0522392846c08f010e00aa844c70f0e7141f60ee8832a0eb17642bb85bb06b520ce1c183bf106620f647c883c99cf24144184ce58dd6238a671c44d111b241444685568e5b1cac396862899c30f7c170c2e1119131b62cf869097f316142a24b7b8df61ce243ec8e9114a17ba428c85310a1204648587bb91a621f21aac6af0a36133210bcbf910220d5410b8c6d03a61eec83e4ae582ca1c1c1fa42178426085c1078ae519ce2dec2ec85770b7a17bc0c9839b1146229c4528e9311f222a4474815b02ca1f8c43788ed0fb2339439c81b70a5a1bec03c8ce10b0602a42a38ce3084a0344675cfeb19d316740f64cdf80f206da1aac81106aa41d466f85f919cd337e5fc8cdf0ad60e542ec85e9070233741138ceb114e16144548ce511da1ce4383878319d141d6408835517f2337c8448c6d042a339c1c08ceb1d471e0c1e8435599be0e545fc8ea319be0e544088bf920ea339c1088b7b03261e3c674835511d2212c1ff83e10f1233aa1aac57f11ce1f6439c81b50df61c1c1aa852d19c941d666f839520ea2fe2845c5d919ba229c454884f072a0ffa844c56b0332177c1ca8ffd0fda24143ea88a119ba339c2c4858116f63394843c165036941f6673879319d239743c68cea9cbb177c1f58e5c8f77074c2ef85770b7a17bc45089050fda1eec7f6507b875a0712839c7090e7140e6296871b20713fe61c78ff89c730e541724cdd8aee16f42f7481197f220442b58cdd19ce161c2c4858119c22dec67281930736149c2e18165036a0fd43eb870711f233a4441853b0f2638e27bdc5dd1ef538e65bd8193073606d43ee88a911da1f54482888d077238e42ab84670e7933762b585bd20e6337483d90798bb21d3c1f3879ca0e716f42ec8cdf072a41ca408cbf920f2204483dc78b19d541e65fc881119d641e4673878507a141e666f839520eb17642bb85bd20e717bc45388a9109e33744eec3d907fd2046408907919ce1e4c8398ce915ca1d0c83a879319d217243f088f519ba075c0f681eb0eca03440ad86fb0e0e277283cc5dd0aee16f42f788a120eb2414481907507ce337283ac5dd0ef61d3c66e481199be0e547178cdc87030e541f085dd0aee16f4408414f87020e1c0a78328a0e71e4c67485c90e86177466e83e70ef6240c48288f50eca1c1c672906d8a46036a835c17f0a89419e28784e2a0b71d0c348435582b605941aa8ce4a0af058c0f5505380f206ca7bdc3e70ef51e6e2138f7a81e703cc3cd505183c200aa72ec7431cba3fb2827c57509f617b281cc5d30a8940c648289030d39407e2de863e9d4b04341134ea385ca31b2750c52d06a93a7e31f8191115607dc3fbc8530fed3a662e685190bf920d647488349d2716f42bc863f1d1b06d4743c8a51d0723a43ec4e7b920a1e6a72ed0050d21396e47c88f70ecd38be3a78b8e93bb27746714e2b908e)))) (q (q (ReplayFast.packedGroup 6 0x183244bc8af0c19168644e85a0912b226c2d04893912e1682448c8990b41155e4498556911f22442ab4861912a155a3d5c88f0aad115e4308456801f1eac00747a38f46003a3cfc79f001d43063a781dd2181420e3209082a2eb06640fbc5df03ed45ce2bc85ed8bb217b2466c5830ba223328a9c19f04091df62ee877c9fe7177c7f944378ba610da74cc5e11d3141de2c59152a027141c80940af8bce02ba82fc03b20ed14ce11b905e84b708c412d4441883e1102223c41f088d02fe11a80be82b314cc0ac42558462095212bc23104ad094e118825284d708cc13545fd8bc217f22a4c52d0a91150e29685428a8f14b42a34443883e110a222c41f0889137e2f184de858708d416144e18bc6138226ec5e309b9138e2f184e289cb178c27247818bca1e02198c23706610cb611b832c8413179c10442038bce080a102c5e70409081e2f382068a23161c28845318e5614c2060c235018140062f39000a2e306740e3516f808a1322105c5e7041545b60fa859d09ad45ae22c8509092145a624b84b4a2cf064c2f5c5790bb206dc74385eaa2cb339439c514389ce144c28391431a81458e2dd8743222145860c98386886f14b438c8436a2bf1e64640515d8e86352a8adc83d0fdd45660e481cd02ee42323ccc5e70f31455e03684250915454672e8d4aa29b1a4c26546058e221812892c665091114462f085cd0a2217f2885cf7b1a5d426e2e488a6a12b172440447ed8e221fb2835c1d31cb921d647f88a910e9181629385c90c09407e44488fe8907113480e8477090621ba453c1d303d51d5e3a185c90ec90d6e2ec835a8c0b1d940b586048c7f176431f88a7115223b43ab4fed8bb2407a3eec07d0fb91cee2bf87070fc6423c39d41038206041c015487d829e0f423f1c57f0b92426a3abc57f07521d5a2a2c14f1a92172410b85450ad616242c58d471a7e19bc3f145458a8a1e2443e47ed8b92442a2a2c5451a8d1f8e89285ef8bb217ba2a2c217029e352443e906b1a8a14b42bb85d90b9217bc45088a3114e241447c88a90fda1f8c4768d2f03ae23dc0f581ed0df6056c2a288db0b4e350487680d10cca19bc57a8d3f226e179410685210136320424881d31fda158c1eb9094a28740746a151378a42026c0e38565092144462bb9142a0d715dc2ec85c90e0e17bc45388a911da43da47bc74920e921f60a78d49042e352c2ee887d171a0ea42bf90bf1a8a23dc2c085831a8e34fc835901e91ef352c0a78d4910fa2e3410b83a9217e3514296857f0e86172447b85cb222234bc0eb88eb1902085457a807721a2056c8a850d1900a06c2475c19121a121a647c87e303e11f76296857f075219bc88a873d0aaa23ac47688d3115221a43ee8479036210940ad8542a22b15fc1d4807d0cde44540db511181b6148c28b851d0dce2bd46a080ef1a7e03443378ebe91ef053c3cb487d9a96053c6a485dd0b92085c47b856b0b1216142c58d471a8a34fc383866f10fa1cd247bcd4b226e23dc6a3510f8422072287cc5cd09fe131a47bc2170732053c6a485e10e8617248a68d450b96455c2a7857b1a7e147488785fd15ea084464081d321f223e43f188f70626444287cc5dd0fde241c0fa877901ea03e435d90f8a2af172c296814f1a921d0c2e4914f1a4a05fc8a8c5450df6450a8a7c7430b921c248a1514d8e8617248a2c5710e0e450e39c913f91ca44f647c88f70ec944ee4728734a26f053c2f48796a26b15fc39e51238bbe06440fb50398b8605944044d31914e22a442783a50809220e0ad88d8853b0a741fe47578cde1cf23aac7570eaa18a2433c8e910cd14ee29381651012409429d48319d0e06c2246c84b07fd053e8918217029e1e0c246466da22e0fea246c56b0ab219b42c3858b0b060e94246914f0bb216f489d8b951abe33740b287eb915620243ecc8530fd512361d28b8b1a7234dc2de852702ca3fbc45188a7114a23e445488e9110623b43ec853b0e7a06c4212866500da01dc246852115e519b6336913d1062450c2c083a51c5e2e546a98d5f00fa240e2e1816503621ff44044831a27a0e942b58b8b1a6234e403e866f0b021cf469b88ed02ca22a43ee81b08cdb15ac2c491450bb244dc89d91351aa5053e8918217227e1e0c3c783a522a20e942ec90391392272c69e857719ba22844538905115220c4481884f11da1cf4336814ea0730e942de85d919ba38bc4518b9511f21f8c40490b302b6059469690391abd45168a28d4ea287450c6a75137a26e34c289fd123227e1e0c8a65153833e083404d81c6a29b085c3c783a5229a454410b83a50bb215dc66e88a1114e241445487ed109e454c69e8c7f22ab074c87d514d874a1e3c8a650138db2404a8a9d13b07fe0f6c646514da29a454669c914f9c5e358a8a6c3a50bb215dc66e88a71152213c202831122962bfc89d8af2a297083404d91498a42451e0868146a27f1e0c10b9123227e451c6a98d31074a38ba8a3d123042e1e3c8a2cd392287358c337857b074a1d3c1ee91418e7a39ec471513f8f0644f689b8d531a6215dc89dc5bd227317643a785ef20622282412c8e1104944de2ba85d9226b0e9466e906b8cde41aa899c5d9203e2284898c90512063dee3a78f7aa25f16f43a787a583ae0fa43d2854f200d44b63a783e70ee143d687a8af49d7b034475e4087841a) (ReplayFast.packedGroup 6 0x6cc80581f4a347052c0fa518b89c21aec36a8d4b0e8617bc45086eb0ef145de88e9167a052228c2f7488790e6221a828cce71ff13db688e8353a05206a645185ec827306a42918b8d032604e45c68d4722ee15e44528e8303ff0e6c0da4139835207fc8118b8d13a227541a9806d0112024404e813920a2351c2bc9177114a219c69f8e83114217640db83a31a4a30348b38d490a1e350c226847b0e6622342cb907486a72e340c98c0d171a05840ae83530352146c7b643539a8e16f45c681a922ee22947418893114621bc45085790bb20e240db8353231635227b8c1a300553db65c681ff1eda0e6c7334f6d835207fc8118b8d035e14843738d3f1ee20ac423990711ed946863a1877aa0a306340c88c810f324144101519f8b5e13928ced0df0ec9466e4478469223906a65c6839b035145f638d85489e1b19342224e6ba11e14e2394c49d09b906a673581ff0352036c7b78f0d0f1e35146a487071efe0da4391c7290c261c8a8bdc5731efb1c1c2e08f31a17a14f2735c1ff0352036c6a28b8d054f059460642418ae6149c38385c11fea238c472888d205211a429c41a99a8e09040d48b8d22f606c2120c1a903fe408c08f826d1ede39ac15382a1013a3df47988f611a7e19ac01c82411fcd06a60ff8d47035245f4640806d171a15e460691371142229443b8e83036a05240a38555018603d408788e11a8646662ce84d6a2fb2e342bc819122fa06d20d4c06d03fe06a48a38c80835307fc5c681a900da351c606913703a6465e450904b028e465607a81f4a31f068c0ac41ff971a0e6c0ff51678afe056c0b28d450ba61c6c8c885490b06109469f8477089a143c6a141ffa31e07fc6068523171a351c2de9166a31f2e341cd918ea3270f5c105518f83fe148c8c7519182b6058c46c871b1a4940d62e38165116e109c81a518f83fe30345c68d47231e064c1a948c781920dd21a9c75f226e22947418867114621bc45088770b7a15fc4e989cf116e06d46a2815b02c605840ae85d31a4a1c6c290850f0a36152469f8d431a821094038844d203a125c0648475096a13543d388c706a5463e5c68193171a30346a48d47226e22947418893114621bc45085bd0bb207fc2bf81b502c205748c5c8770afe274c4e78ff50e7a1c1437e85211a7e01c423784730cce2234287851b0b2a350c6a084b7096a1354064868307eb1e9c44c41ff83fe1e3c1fa41ff971a351c1cd8b8d181a16f48b383f50f1e07fa813c39b116d07fe5c6839b171a064c81183f5231635145c68c0d1a8e44dc4528e83112622842de85d900da1d7c2bf811f04da06d40ad8163204e07fc69f431d88de22320ffc57f1fea1cf4317846f111a14a47258713063a07fc40f518d8b0623628c5cb8d181a351c89b88a51d06228c81488a10b7a1764036857f2046149c0b2911d084a462c0d6888d08d234fc33e8492a3172e340c988b6a3130e6c89ac89322690fd65c6839b07e9461e2e486cea2d715fc0b287e3077a06ca1facd49181a45ac1fa8c0d1a9217245c691671a8d0fd65c6839b1a9230341fa916b842a32048a8c1d3209f1e248a843f5971a064c8118c0d1a9217240368b8d07ea35146a39137114a3a0c111857f036a056c8138d3f209e030c89b88a51126228c17c88a10bb217242bf873d08de22342cc81eca04f228c43788a110ee160c33e916b015212442498d431a82112c212849709ae409c25b43f58b9205943f1870720520fd44518191226e320410a8d46a30b1bec7fa518386ea1f228c0c68d058545fe3838ff4a2d31a4c8b4517d971a45ee2bf8e83114a0ca28bcd04b11420ca28bbc57f065145b624b84d4a2b3199415851378b7a45ca888c4b50b361d9a87fc04f0889435612d82b0a0cf127426f504f821a050a823c4950d26133281ac3bd2239409e07a90fe8497092c124824ca04721f4606501788b21222804c15b10d13a4e0ad88da9cfb0e5c8b34e2b889611343bc8d430d76138a66ec041008a150a578c6fb02b6151a4edc6fb0d261d82482c5db22d923e62c2915891e716ec88848f18bb23a4a475c5d91c5505562ef815486ff0cf41bf48e98bce40d2473c527204d23862ec902291ab162c89b48d383ba23aa224c5b7089123461ca90d4919715dc83c48c387d2402245fc50715e122d62f190669167176482748af8bb233721a9c62d06a522a613c8e7c90a70a0482342298452276a2f9c585202d07e62ef81f8865317642f942bb845e0ca2132c22b04c908b611682ba88571064215442d883210b2217c419085d08f6114823c848708a412144d78bb6135a29ec5270a7914e629385388be317642f8477b8bba1dea0fec5df03f907d62ef81f483f7177c0fd47798bba1de23bfc5dd0efd136e2ed84da89ab176c26a44d98bb6136211dc229047521064298840905f214c417489591522252430c8a910c11fa645487e890d722a4435479f91c21e7a3e6c8e10f99225e479889690af23cc42b47fb91e61fea456c8f3118521ce46988728f8b234c3e246ef91d21bba447c8e9111d224e47488e6912323e4448486f91f221ba422c905112520ee482883a88af211422b489f908a22fa42fc84510bd1f0644f87c08f6b227c3da47cf91a21f3a44dc8f111350dd64788374913b23c446547bd91e21ef2377c8d50ddd1836459860c913722b43064899916a)) (q (ReplayFast.packedGroup 6 0x17b457a80ef1146034475f90290a7a43643998d25075e3ada5c6cc0d235a43d21a9c67d0272027c2c585b70ada07140e383af0aca349424890d909ce0d4a434cc0d10fa19f409c809f1a8e35142db856d1d862e340ad81c122ee35040278af501a213e42f688691145013e33e852109260ac40278651049945de33e8139013e16dc2b68513092610948bb4b8d8272027c5c6902e9d87162c2b2819f092214841124b8d82720e241d790ad1a491f6e0cf81cc8d47155426b436987ca07748ba41399d86462c7618b8d02722bd460686a3204617243ed8d4501b616042e584e70a3a145c2858d3f1a8203bc6a187890dce01e42be80d11a96120c72a903f084a337469288590a86028c1b483712323018c15547db9d8630343c487db1a95461621286fb10b1405e17c81e89d8704e457a8d4723c2351476184fb202e160c69f4ec3981a351c5c6857902722bd489b88a51d0646148c88b8d181a04e457a8d47226e229444988a323c2351476185d30af2160c8048d41238e478a804c5830ba61abc28980a9086240228c8cb8d181a04e457a8d47226e229474191e11a8a3b0c2e985792322160c8c24ec3971a351c2bc813915ea30348ec9137114a3a0c76191859a7e450e03c915e9d87351c6a48b8d181a04e457a91d9226e228c43785bd0d46408c13684630cfa46146a090f501de03448a18ebf0c621b9437087971d823b0c3bb86950caa19c445c889d0d81478e06891c2a30b2e346068d47226e229444991e11a8a461446651e19a8e3034351813915ea47848f184e709f613cc87a8d3f1a861abc2ea9015093a133426380b3086a03a28f1cc0d171a44dc4528e83204f064c81351e1981a2e340b28d470b7a15e46a491d9226e228c8efd0292139405e09c8af52046139c27d84f909e634fc6a08d430cfa10c480b51dd81f2230a8edc3e922454766273813915ea13ec27c84f31a7e35046a18459093a1b6426e481189aa20443bc51d799ba0ac243dce8310f546c628391b0a373219c23b447d8afa1bec2a4842508fa46e423b46a38d4604e42fd8226a3ab030c26751d381ea082a8e3c42510b21bec38d91c6a3a32dec46c51cf8972473643987e6a3971eec3f951c98eaa16ca8e3cd2523770e8c39c46a3a3761e3c35151c5808a00fc26551c38b8e0be443781e921f7167425b467b8cf60932804c4c709961284715c04701d1127e24f862898db412c37588ad98da43ea351cc0d237635243c48d4b0d46172c3ed8d448d4735248dd8c0d0272087c3518d4101de1e246a5874315ea03445c690091a7e01e427b88ad1c6635142fc857f1c56220c8de51c18df62362804cd410f12352c2ee90230b0e19f43ed8d45171a15fc09c8af501a217240c991c100da46f48af86fb0fae402446c51c18922124c2258459084a350c2768e33203a21cc2ab47db915a2e32351c5cd181a2e3435187891a9622b46a28581171a34fc09c8af500f21d0c3ed84f11a8612742bf915f0faa1bac3bc86bb0236138285bc9070c16461a81fc57f216d1f6e5c6857f02722bd469f8079181a22b46a291bd0e862e3409c8af500f215fc37d8859084a457c3ea87db0dd640fc3bc84770d76112c22687291a8522b63a185c90e0e13443f146a3971a17342bf84a5204609b44e889d508c6161c33e87891a9622b46a280a9119a10c4244845d08b61a8c69290b78746453a351c71d0e2e42dc31484a10d46131a456c7430afe172438387e3110240a423f86eb11ca23ec3bc87350ec21954341862d0ce21a8445688baa37f1d0c3bc517b88ce1cd2348c69119ca3fd2869c5270922124c22584250f5640a429c41bda2be06f48d94e2b8bba15f40c981b30faa1bac446844d21a638aa482c165073645ea43dc7f110f624128ded15f037a3fd28ddc139044d46e62aa8733036d46de3a7877aa36b109426548838df6220a8d9c39b0e79442e07a910aa363116426f510ba216082a8d2c427235145ae25084c8a2bf064c1cd81b6a2a3113426b4007800e0ac244bc8971175442e1f9910b1a950a9e1f9820a82730a9c3c791a51a8204e481184e722a22e3415380db1a8a35248d68d3f09d2350c60687e31102412c8d88147028a01b4048916b01e206340c8915ea35b027433e8149028e124c02580b301e14696153813909ce2e348a880db1d3235142b5878f0f1235246a585c10e0e46943a18881205211fc37588e511f61de439a87610d76199434986e8a34b1f8c6065151854e08546408c0d22a2462e3c78d48a2a3454415346cb82221382153c13909ce408c6a382a71a8213d42758d3f1a86027436590b98222051a365c1391a8e0a9c6a084f51a7e139c811809d0cfa124c2758d430446237c08784a30286012c07842a79a8e04e42738b8d054e34fc2778d43093a46b460691a500da1b2c6a486af0baa133409a91aa8d9716f424e857913a227548c585ef02b605940b188a11a8a349482591b109be13842ac845f0d9642e446d51b181ea043c64091af8322074c0fa51a58b7a15e40a380f5021e32040c891a4a35b04e46a382a71a7e13bc6a1849d09ce088c08791ab8db21382153d0231a8e04e42738b8d013a19f42498425086235142db85791fde228c81482a7223946a62db87071fde40ae8158538a34f16f48d2c5ef03a6228482581f4a31716ec2bc918b01ea043c640819103a6) (q (ReplayFast.packedGroup 6 0x409a90dd0272016455290cc1632431352e6a587e0a4330e34478521782ca0e6c478521582361392909cfef114640a43f152118e861812907d0211fd948360b285c31fda482e45182f9114d0bee17d8feca41313e438a520784ba0aba902c38d036943f61d490fca4071bec6a0520198da22828ffcce70fa947f628084e09a9b13e427d8d4ca3f3108c2d951f78e0e41d28f8c7070d21476e6a285eea35b14e421284c8a2bb16dc2f651598daa1372878c7a11fdd413e802877c9dfb43d41b44e7d8e0e46f26a5d04b06d135262b3820a9a8b0f940ee88a1209645d26a1c837106a0bfc456c9091159115e024825a801f115c0074d4191263fd269fc2e91fe9349644c82b50855320607c81f4981b182c2e0876495eb07748ed49d19fde2294449917e90fb1c247fa471580ee39f22a2c85f1005120e03b85bb1cf90d4e0f18115040504e61a9878f0272120c38a854490f34674472454586a61e3c2a2464d83a607da2a2c3d51dfa120c1a985cb027216242a188d90c9a21e46068545075e071466e809f08891c6628b80da89070d4c3c784828cf7066486044839dfa35046a288790272352433d8c81033e3034692871910fa04e40cf8d450b7e0d4c2c483af13a207343cc81e300da027c57a82031a7e034427b81150ade109c2418d429a4b303443e813906a616240e483af07a919ee6a48d45181a19ec38ccd250ae20d4c87886048cf7351477e8d49209e303443e815b06a604e40bd83af0e32350c33d8d3f0ade35042df8427223a22043758d4906a61e2482d8d4a8cf71624282809f08b2122c33d84908e3330340e98d41092e15c42ef85bf0a4e0d4c38c8d3f084e4474440884521e31e248ae471990f204e41a98589013e40b42b28718a1d323d43b050b581f24542827d04f07a9221e2df901d110e14e2827cefd10f2413a6a3cd470a71413e6a08d450272303443e83af038a026404f809315ea03bc69f844301a2109c75d50238e92211277ec87902720d4c2c489d58b9a145c2fe49d182720d4c2c489d113aa05d40bd8c0d005621f404583af0399351e814913a90c321844764d2f911e2422674c7e1209621dc351c6a303e921e61a9878f02720d4c60682111902074c8278d48908343c443c47198cfa14742484437877e2104480435382720d4c21b866907991bc63fb88ee886f10dc09c83530b0a351c6a485bb20461c6469f8575181a1bc42f788a11146412c17c91f9216a072244dd0210bdd1c668118d49086e04e41a98d47013e1bc40e2871582fe0f52378c5bb02720ebc69285770e1246b436fc8ed0ceb20e42f7453f8de21c8224fc0f91df910de1a98d47027227444ea8ce90cd2174c606814f23e205f40df81c1086e34fc36f87150e3214fc12d867509f613d457a8d410d5e127a33ad1f1181a351c2de84371a7e15d42f788a305f2056c33a91f71a8119d609c835319d219a48f8817d0dbe1c6412d853f0e2a351c60685bd086e34fc2ba85ef11421bac43b81c1037e056c0a785d313a2275435784291a86113424f82251136133c06188e103ae34ba24fc51b0562131c33a849e8dbf351c60685bd086e34fc2ba85ef11460be409c835323e205f40ad8ce90ba6161442c86a90dbe139c27d84ef09ea2bd46a18d41041a127464084cd03a643a236fc13906a6161467485d310b2303421b91f1038206fc0be814f0dbe111483890d58c860ac236fcce902720d4c8f8817d086e16142e98859084a30340a78d470b7a34fc2ba85ef114a219c0e081bf0cd210ec12d90d522b2199423a844d1a861b7c3738728a2b304e41a98ce90cd247c40be85850ba6216421d825b181a07040df82b1029d43566a38d3f0aea112c8ac84748d531abc3548444886f04e48f881c1037e0d4c0be8ce9181a053c3348585086e19f486a51f19a8e30342de8ce902720d4c3348d250ba6161446c86fb0aee47c42f751fb816603a2761c8930e7133a61a98d47027235242dd8ec31a7e15d42f788a11146412c17c8c0d23f233a485ac15b02fe349486f90b4a3f304e40c6819f1902074c0fb83e51a5d33a66a490231d8634fc6a385750b7617bc452889323f23034451860b10de0be409c83530b0a072c04c8af509f633a48c38d2e99d304e42c286fb11b6151c6a0842501a233a425b51f982720ebc8d687091a493b0e8118d470b7604e41a985850cfa027c2bb85ef1146229417c8893181a3b0c2f98d250e1242d48d690df02b6072a8fbc139114e07c464080d1041a2bd28fac45909b947ce3cc88f8a3e3229444991ef871e1ce28cec2f90c1646728f6c6fb0e6947ae2cd84b8a3d320e42f851e7892e21128f2c04b0885478e2d784cca2db11348b651ab81320ac27b6c5b70ada13d42138f6ca2cf459c29e4649888e1924266510b8416404608981170055274e07a89cf8a0212748d5489b8272067c24a85af2216135a1a9cd451a8e16dc1a98d2f0f06232c6a544298a0240421a9cd4706a634fc6a28fef114a224c451860b0b6e15b44e989cf1a921c1c8d291a908521cd433390750ed61d143a3832391360c8a8f0c8a523b3224c39a51c78cde1cd28d6c3890e71462e36c88b4800f11c43328473000d45de133806aa1eb1e842f64eb7813207125c6c1d1041521a60c681f486a7351c6a285b70ada04e4606887d0cfa21a41a9815b22ee35045c684e70a42) (ReplayFast.packedGroup 6 0x4c4e65a8427195d197e98993111975018e32f806304d54c66342822ca62f1a0c350407f80ae01fa802d0050efd03b607689d8a62b15d46ec531387d60f9c64f47a58b921d243d2530b80b24c2a988c3e51b554c3e32a8670a61b016c985c65b04c91a9e3538628a613016c32c8264a2bb074c2de81e8a0ff15b48ae4fe7a1e617c244fc671113e2032018c0311fcd01a6034806509bd1a1e0568686806f00dc7f346878d0e0c5c83f822c9fa30fbc7e853078e920f942e481d322ea1fbc17c883d0c1607b41e082d10ed14bc62c4821b1d3145e607c84f322f207e294fc44d09de135a539ca7514e600aa10ec589043a07227e8c213253d3e8e01f813525e13e667d1834506763e627d1cfa3067e3f42368c6d108be1372355c5d1093a1404355843b098d47262ea91c8a60b12143218045088d4c0e04d88d5038e19dc2b2824d091505462ba84ef0bd902ee0a880bb00554b762ba92dca60315d419448558c5a2152960c585011e05f40e34f1b8b7a1bdc2f74e7f808a190c24284449cef19bc10b4023802e008c0744e7589ea4b02145c28b050e09ec1488e74851739dc14582751cfd39de78d8e76a4bb1f1c45550c5841e08127cdc64f04a90d3e387834e905f43d40fa41a985f206a21a7d0d902d6222c417834e817f030434680bf0b653e5e92e873c9e3b024c045802a9e370a047c14f138aee43121a4c0b9008e03a21a3cf1b068e3e6c1a48f12868f0d1c1a28f1c9e373f4c78d834b1f2d4bfe00b80190e594bf62e380d703dd07c669c80cf1635079e0f3859303e14bee2dd92f98aee17ba970cba50b7a4b842f752f78cfa492297ac5b90bd904661f88102822b046408a802aa5e7012c978c0b301d54bbe07a818d040533ae451886f05f216f467552ed8af213ec03c83291d0e457a975c23304620ab2974c04d0a9149562d492550a8d4b9e02680510a854b9637d92b8a5c710c493d525b833215dc1f5925b23054b8645086eb1ef62e5a8c1d2010bdd106e017912303f616640e981db03b2015c44781710836460a6c6c5bb0b723632969c8931d064b4a054c583119a02a437d815b24b108be115822f07094b7e33387d0910b22140fa52dd8b7617b296dc7f30f761fc42ef80f9089a223c96cc59509ad4b5e2bf81b4a5a715fc9698ff4a5ab08242d7856509c94b4e44181b4a5a3049426b52cf8ba215228e8c57f06d207743f880a71126056c8e8504f87d6413c8aa52cd8a4219f424852cb8cf635c2251c4a300554b2627184e10aca16bc10552c78b0602a2962c583092111ae235888c808f011c025854282074ab40819033a55a082410381a52065492e082810900550226048808900550b9e02482e6913315e42f747d189ea16ec2bc85d90bd606d4017846f00e211cc44685950a5612dc25a869511321f4492552c3813a051a94bc213252d43c60cc81d307d643c40fb52c1884e16dc80e886f03514afe3a79232a57b15742b2848ea577145424952b99fea0ba47f652b7832248b295ac4610216137a959c2d51f1549ee04e927a801f195c00752b18332495e7bd876d24ad4abe7bd8cd4a55b07840d18204a5571c4422451678b6e459a2a2c54508554aa62908148a31f07848c752a787ca066494081dd106e0bfc0fe52a58e7218243b550c5832643121a6d0d902d60d32951c193248143160b185bd218a42ca26cc49709b142ae37d90aaa15315c48545285a5024a141b44f71834a3dc2950c07903614a7e0868206a53b074c053529b82d6170c94cc70f1e6144b6896883d120e3dea798c5711e612f162b8857b17894a5e1f79295821a0822949c8610e794a462c3851f09212d062ee85db1681490e2bf9242a51f0fbc1044ce38bb6338a85ec70721794a360e99122a51703442e381eca5131d243b351438afe450a943c11b040d42f685e8538a5030664940528585fe20da941c70911ed4a061f28ff8a4ff16ec92744d18b821c1c268853ca4fb1a6c3b3482d892e22521a6c82d069949ee33e85210925493e384924ea2c71c248b152798b76232a93bc7090e0e365293ac04d24e7193c12d526f8aee49ba053c191014e448a938c5910bdd49be2b8857f17ad48ce91985ec85cf192c173825aa4db064c7fc4e8d9d1a3fa2935c5bf0e1e3cc2934c4272239499e80f8262a4cb182413152638e861c2434852618e1245963a191650ef5497e39c925d85d217b2922c57f2489221e2138886a4b7164c2c890068edb1db44874f7d8ae23df292cc193215520b6444882ca4af0f9c7fc52558aba0812929cff519cb33947bd5251a26223d2927d0a7214541fe83f8818a49b1c1c2b88738a49705c406487a69d4f075c2e481ec9cb33a9c72c81291ded492622c8507092123862bb88e0a48f15dc44d48a78b7a229a475c3df033223ac1ff52458b761c2469f85eea4873a0c8af524182c623c282ac6850c6a1a8482a822ca47f075c0f6523d87d6441a902c163240910a63578428a4771d0c1f49187081a1dea91cc6d50e51430e0c881d3218548de40281b2a46b412c1b48d3aa46739ec4505231875201dc0d8460185f218020c5c5d50d5e131a0c3c18b002a061a917c06d056148b60b288f0a457064c478520b8b86482c7f752298e0e1d92913c51b028507560ea87a6a44b402c1b45223a30e182c3f752218026028a90fc8450fc148760b285c3100a))))) (q (q (q (ReplayFast.packedGroup 6 0x1414245401d88420072430c70927c9055e293857f02ae1ce422588608e7f01e48de41578afe1ce447288ed2052055c29c9157036d11d644988670e7e461423a487b80f203e4226887b00a9500e1d382b9036a4f6c3838a22a7b70e9c2bf83e327b54e369c688e4a717177c24b80f909da4e2c0fa855111221fbaa00c6fb268d4ffe33e86e8a7fb359c8608d8283b71d0c3a48daa82db01740ec81db0f461f3c0b653fb872a1ce29fcc49726e94eae2e293aa90470e9c4498e83106a46cc7fa932900aa0e0c1c386ed029a0aec8328852900f201c41182baa7ef1b5c3c0441b8f4e202a0dac3a7032215fc2ef83e30e861dec9c38909121a238c3ea82ff0e7201540da870708354fd62bf88471096339c4498e8307063fd41a181b4a7e743046fd53f1a7e2369c1f18dd0a7e30f6c1f48dfa8cbb1b5432e53ef8c4a1c829f6c07d036d4fae1d382b8886f10dc36753e98c2a188c39053e78c3a188c3978fdaa66f188c3108423266d4f963838d96a7c7139437084dea7c3177c0ee8749094d4aa604d92a8a1ab1bac3be444188861104838804521a94f7e33793dd8e9e0fa48a04d439a860fac1c153db8e72238c9c3d04b0dd64e1a222d0370c2611129ecc5811d423c343b544818902337422253d78d160b0a9eac3e507d63742378c6f106d12e161cd8b84a7a715c484e53d1832244525c2c39917094f3e308861f0e414f3607c84d6a797184430f871ea7931d243a18d04a78f064464050e98e92408c87453c58ab61e02811c5df20454ee69dc905aa78718cc68053a58e124e929e0c06d028d4efe27592f4809f027402753bd871e49829ddc64b04b54ee625389069a83350447d465d8a1e1382042c383070e0aec32e8084915b1fc44565225a44a4d42365c50f0db21b2a9dbc66f1a014ed633785bf084e39aa9d9c65108ad2ade27a84f9156d4ec647a86eb20b546468c882b0a75f15dc2dc870f20554eb619a86cea7474e8c47a4feb8b3a3faa9d5c74924f946468c880a2a7530fa48db53a78d36034c25c536f8a0e4dba746c1931d194e962bb85ef114a224c8dd44a78c1640a42e285710e0e14e42539374a05713d4213902b0bd94e8e37591a08ec301e423e41678746059a253c4a70ec14e8627a9232a73f13e497a539d871e42b204bc09704920aa29cdc57f036e1cf40368665055d4e662dc8898a72f0fa495f539599ba071a9c9c6090e6d4e460c890c0a71f0f841ec8caca71b182c850538b892e03e40fa91cb09ad4e2618784049cf706441d383e31cf64684484890d1d060bfc02a812503f547ae1f18d270b3e18f284cc59123d539ee1f184032132211c2cf8e7aa70f1dec2cf9122a0170f6c0c88e75201601529c2c57f074e1cf29c1d3830e121c1c6be53839b021c3c6fa4fdb884214bc2b44c479fb613ac623517181ba038c0154fdd8b0a05dc8b8424b84960ac27edc4e909ea316a735c5711cd53f667728fd91fb612bc3718fdca7033b642568fc2a6ff184430c867ea6fb06740ac537b834201aa8bbc10908ba45da173c6e305ce0ac285cc50f21714d360a286e1060d438e2ac90e2a67f026c9a6933e8c8712442458643049942262b89088a6f3482c3a7832126ef241c41e83bea6eb149c2df8890a6e725f44bf802aa6e305fc9b4460d8e161bfc15d8085904e1832041c083000202129b7c6d923e94db62e2936b8e120d9a735ce6b0e7d408e0ee9022a6d30ebc75b5367834202340e35365813e0ebc0e2536387ba16fc9b0c70706cd4d7e2e284272179059e2bf816724d54d7610482070aba16a42fe535b8ab217f2961c52125854d662ee86eb111a165c3bd53578a1a17f42ac855d09be16bc10153558b7e49a29a9c5bd230548160c99204a6a315fc87e51bd8afe46f28d2c575234906f62bf81bca65f0eac99751a98ada46a28d9c57f2365457e2bf915e8ddf14a437750c5833e43125e2c57f178922fe2f288be8ed716043b5527586e249d2905c74f07ba1dea572c31f07860acc1ac82ea8fdb172457244e382d6482a251c4e309c2118425144d589de113426a46058fda167c302534f841a067c0e6879921194d2e24b929e94034d2c500870714154d3630e8615115219fa9a5c70f0e122a3a9a4c51b099113462b684d0a1f3107c21190f8a68f16042e58858a68b044426f5343883e108c2e68519098d4d0620f86230c2a16142a1885902fe1c8299bc75d0b653c5e1a38f2106723c5a999c0f500da04fa454c521266d0a2e145933311523e1c1428e84a67f107c210858b091d4cf628d818a9fef162c20f84210cfa3fda99dc50103154ce699c84eb09ea299a99cca7109de29920c5c41f0846062a99bc41f0842026c2c5848aa2b3143c8ac5335883e108c2ea86af099d4c0e2c593029da73b6477482cb1da54566211842122b14cce1458e8f1f2609cc7d65331a26e4084859532f848a0ac2996ca43084e293a995ca7d14de109c54b5329874e4b5a3b5c5cb0a851d8e3b185910ed547461f2839b23a1480690085f099cb16442cf8e9e8da715fc67291b28d9b1b4c366862890a708ac4295327846a0b0c310802a84af19140248256a64b1f7c15d53238dda0aea3e6c7cd102539d60ee9122854b15ec73a429f8c8a0a94021825680c70a7c031468785921a1a990cbf518ce496c635531f98620f9c632531d8cc209aa98dc1d70f7d) (ReplayFast.packedGroup 6 0x229474188a1209616ec934486582ae2d6492285bb02ae2d6444c88a51d06224c0c8829b0aee177c4328c39073645fc8af91b31c6e30fc0368665111e160c22584918a421242432c15716b230ec8d2839b28950a6e432829b0aee50bc45182f91142412c0e985bb077202748cac199232a4cce29088c102814ade37d8546836b228c17c81d30bbe1d240da8ea6a4d32304999486582ae30a40ab944885370e242bb815710ca0a6ca27942f1142228c452886f11263a0c95b9451032248b46f18a49149a49a495c5451976e46945dd52b7976a4adc6ec544f9876513661f91a51871219619b83b6853714d41c4857702ae21941dc944b289a50bc4528e831142412c0e98389266606649a9917503ea2f041eb80f50dae04fc14d8308a89b15dca1788a305f2074c2dd88c0a89716ec61d897312de2d6427a81911132228445188a524be21bc4498e8324d14cce0e98191036e4ccc0fa4865871216ec2bb8c39176a074c0c88fed1142228c452904b05f23a0c0fa81b701ea01b4432544983ba2d6474fc3e51d3d511e67d863f174d483e9078ea6a1cb3ecc4764f7d8b1616ec2bb8f7d217a497c0ad842509ce4392a21c5270e1216ec2bb85df2885511604c8148a86f0e84a1b5443871e06648f7925f217a238c232888c87f346841fc93d29f6720e497d4ed38d263b4c16882d71f6540360c8900d03e9510638388f6a87f145421884c8a87b024409f424b813a19f4125927aa27b416c89e89069d3f16ec74f53b586d2367a934d1b30dfa1c1496f515b832236848608de88c1b456c1e0444f8b7e15c429381990bbe19bc9da942327ba4a4c47188e5089e339c375902907061dec934874d0c1950ee2b885c10e0e4fec30486cea8670d940e254298a42122aa11c57b21dd508628d8148a8071c7c1b944ff8d7613fa96dc401222f445c0f652718fc207a2473c42711cd425e84b920aa30b38bc5d85157a4e21dea0abc72902ad0b861ca82e08c9319242644157872a055a84dc09302f607120abc2e502ad146628c80daa0cb171c06b81ec82af055c61a4e7b8b821c1c36741579c72055a323c51b0995055e0ab86471cd71ca46194647a84a0cdc0ecc7290aee50bc4558851114a224c4508ce720960e541ef81990c8e50cc7f983870e7a100c0fd86fd03b2016c32c827b057641941324e0b8cce0fd25e2c1f5036e03d49e049538b920be430581ed0ece12a42578e3d112121ee21d85488e33146c0a24663893a140c26641b59142228c305942882af50840ab416d90a223420abc157034e509419b8e3902da38e40da872909ce148c285851d185e2b2496d8c2a836b036c3c4942282db1c1c2e085710a4e177c1ca83df03324fec85e8f7d11c6106401d904b19ce22347f981fb045e05b20cac4251cd5055ea12833702ae06544699403036a39ec8368926832b055c8c289070c1606542e087070cc61b3c5ab4195832a1c64705419582ae461448682ff120e1d0c1f19425066e06545b080db20da142c5ab8aab16ba455c5af441d861e10021bac0c3032f03d40a241958c160be42ef81d30b9207b484d81f703f21d9c05580350aa606540cb889102de107425487c912a60dd2120c70727f5055e0ab85170a22036c5e287890bbe21ec1d3819128461fb41208c4ea84738e4632487b8f1221ea8a6c2f90c1607b43b180c32299382e3948bac8fd323fc3f48ea69083033c0f641578f12055c5e883a70322210406d906d09ce142c28e8e0a908338443f68c5682af1e242ef85c5108221ec1d381911c72319438394230b0e14740ab5423a846319243dce3916cd21063c480db20da139c285851d108238e45698c5f10f6313a420c5c516ce2b045ea8bc903a62102a1cc8230fe1400e8018170a5cf10e466e804725ce014a3fac7f503ed45b6274916ca39b125c8e684b6a8430e54a1053d38b824f4aa1bc66f0e6d4aee218809b2575382e59c8dff10f6382a8d6c889092a46b2a1ac5c10d9d197624e865ca6b7039c0a44729872a338227fc5cd09fe4d6c39451b98a3e036a41bd1b91149191e0cc8383106e20e417f8646a8674fec47188ed209620e4323cff30b2617ba29fc7230b5a169c29f843b0c8d50c62d685a7119a10c429f86478c8e131aa17c5bb0bdd497e2bb925ea5b703e42bd83df03324b6c0fd487b832221eaa16c54f0e7150ae4809186a853171442284a90ecd17fe2a185ff11b1509e1ca8404a22317148884ec3a14a07b2674c0f9092e33a40f64e7d8a9e3b0a420c0d1108239f2a12c3f7079d508e2b8935f189d4ca606891cf251520164029328a8430f8c3a1863ca83f026ca0ed1710291506e1d28311080550661da9090a82f15dc1ca88eaa82b0bbc17553e18bbe07743a7877b120e4f849ba84971bdd18360a6860ca827109ca045411871e360285ac497216950262b885bf0a7149dea0492771b31503e71186691b354f9607c849727c9190e1c3873704f60ff2284c4590a12190aa06c5c524f9502e2e286cea8130cdc93b870f1c41351e2b88d46a80f07741f4874f27ba1dec4838909107a224c39a833d077d50161cf8e2ea3db19948f653e583f6472c85a5045a08a1ce29c5c4ed203946161f191a0a2af03e424b85c50bbe07741ed874903f24e2c3f78553112142d627684d69cfb13dc24b90b48483090473e4ea18b023a82282c58708b2)) (q (ReplayFast.packedGroup 6 0x228c212914c8173055c059829b25e202e461f81d31be616ec2bb942f11460be446088a511262284825851b1d3237640cc942303ea342c07a8099028102e605992f102ae177c28d80b905ce17240cb857b05fa0dd46bf8709071e453c0cc91ef1bf6238c472860b0eca165c446844b089a110691c8dec86eb0bf40ab80b325e2146c05c82e7032e15ec2e481d3285e217445183b505f20264460814885fb055c05992f10a3602e417381970af617442c2937102fe236437d82fd1a1a1c64472860b230e369a17ec6fb0af6055ca1788f7114a0bf43378cfa85fb224c2bd8734832f17240e9851b1bb606642bb942f1142228c82582f903ea23040cb42e78166146c05c92f102ae419c61c82e7183218cc61442e78b7615dc1ba88e311da1bac41c84a702a230f4088865c81734b1c0be817f119a4aec05c864127dd02e62c285d10a5a4b1c218809b286205dc2458561003a02e4250943e853702cc0b38157177614640ab816716b2074c5de85bb01660a6c5da857b285e228c17c88c11142412c28d819927310a6e05985d102ce055c963903d02b62ef45ac8577285e06d645182f9114d02ce0ab81b501661e246f4906b1875065687181c509160e240ca424b8136147c2b885270b12177c0cc90d3217a199471f40b3836a3a742e2824b02ae148c3c4917b0e0e15c42209195084e4d7c29c8d4707122204332866f0dd6129c0e9829b01320abc0a38149056202cc17e87f305ce1ba23f9d09b0fe50a6e14d8d10894f416c62244418ae21c1c2c485c50bbe026c8cd81d3217a239481484a7213a1d0c0ad844126d243646c150bd81361ce439a83890cca42442b29290888315c438385270bbe344487b83990332238c22090bca33715c438385df188a066482d90d3121219948ec51959872377c0e9829aa2f730fc6fb81d320b60fac0cc8909121a224c17f81fd01ea448c6ec94231a1602640a3512381ea440a7bec44d09d211da74ec1b50496059c0ab8bbb02ae059c5ac81d305361e245e0429b8bbe1d0c9dc424ba0da06d60da8157049637cc2b887070a4e419c2e48167177a177c0cc829b0a42026c2c590d30cca1cd471fcd4711c61106212888d0896122a14dcdf30ae21c1c2938de51bb6109c9af85391a8e0e241c78399110219946bf8d0d111a4da404c846f056211041b88e9c849715dc0da81570bbe092c14d8c3b1bc606642938707235250bc45088a51d322234449917b1ba90a6e2bb8e3f285e0a6c74cc8a305f2228482581d30b76026c8ca429b8aee50bc450904b06d20a6a71fc5bb0aee177c61f944d0e0e148404d858b0c0b06648698f7d0cfa0e645ff429b9b4a46946cf424b8aee06d40b38157176e2d6414d8bbb0e0e46943028fef176a2e64452824b112643dc5c0495380ca09aa442cfdd005521a6290809b26ce50748734719a84643b46ed866511a906d638c8157036a22141c4885d071e35fa42ec1d302ce055c2bb942f1142228c452904b05f2224c4a988690b0a026475b81cd02b606348ae885d03e935de0ad88a6910b06d438c8157110a35fc9428da6910b059c0ab8577285e229444989530b0a2212434c5c903a60ed46bb809b212221a49994d778d0e239e6bb942319dd22162bb942f11460be4450904b0b92074c45388e702b602647f8818d1109254e3438b98836b059c0ab81b512a62ef49b883991a19254e38c81b50aee50bc450904b02ce055c4a9937106d20e6467d4953976e2e9c2bb942f1146074c2ef8e3e90d303d443441b58e32074c0ab85df036a4dc44738de51b4e34343a483690fde1fc44a988930a42508c6ed48e783a615dca1788a1114a412c449819906d207d439e8cfb01ea19bc88193b4836b059c0ab8bb7177a2e9c2bb829b285e38dc0da471982ce055c8338b590aee50bc45288930aee0dd460c86878e1247ba1bad37102fe2ffc87694230cca235461c416782ae1a1c38c8df90f121a1c0ab8dfd0d0e055c38c8df902ce3a642c08df50a4e14446ee857f0322177c62181d30b8605941f5938722461f5444087f1233606ca0b3c68702ae1c646fc8de71886074c2bf81910a46036c6fa816502ce36041ba88b703660e241d4806d1a1e092c0a48ddd0186239a1bac5c703a61f543eb904b05f207d41ba81e88d0f055c8f881d30d0e146c92280db0f124f02922c6870a3647c40e987190afe06440ab839b248a0da46d352458b921fbc3f882f91d06230493481b68d0f47c40ab86870a46036c3c4944a8d0f47c438c81570d0e37925e2c5c924891fce12280f08d0f0e6c2e481d30afe047c2ef8da70e922f141b483e50a42143c3f787f10fe61fdc6ed8ded05f220f444987bb2846125c8b68ea7078216843438e34a3e3055c38c90670f12148c06d8c450e8647c461f544b83a64f063df8da511a637da934c06d0291491634d9065214b42943b34bc58e92074c0c885df12a61fbc3eb8bc4a0cf055c620471982ae1c648338de7248a074c0c88fed1142412c0fa80f5114a3a0c28d93c122bd419e38c815724d236a2432c50320cd1c6692281d30b7a3fb445182f90e322192a24c2c507a11c6646081911142412c0fa80f50e3121960d38864a48b055c9228c42a733065c0fa52699a8a4e62922c157034e5124614486590ca0e6c9224e3f8e9223dc0da89530e661b9c71f52458aee50bc45182f903a6) (q (ReplayFast.packedGroup 6 0x3a745288a551bca37cc6fd8881013234341f58399089d22061738e9d1882074c6068dfb09fe01943348df30a4e3794284857b03320fac8c58d0d26d2056c9aa8881232f412c375935903fa1df4225844d01ea1aec45a8dec9d3b3034284857b05ce3a748cacde926a630ea79bc74f22813a762bd84ff00ca19a417384f50b7217b44528893284646549b4815b1d3a3db479b51959a224d4c5ff518b833215ec17385df0cde0e64949844d217237b28add42317fd3a760ad8c3b1eda30fa284c4ff00ca19a41738e9d0a12026c2c58a5314ae1aa4084450980ca0b9c27f86690a12303474e809b0b161aa42bb935314c2298c084514d8aee16f42f788a120964d4c882c3691b553a76606850905ce376c6ef857726a51aa60ce8175038d142603282e709fe14242b88c0d0d523112456c66509d6492461e46a98a12177c61c8c3b188230a42df81dd0e9e4e5c7bd84eb120e30f49ba8111092a46c2284c669187d13fe03286a90baa0b9c8a685091d3a2eec293857122b62f04882903d176a0fac0cc85df22aa22b444787f7089a243c5dc84ff0ef9456e0328785220b0b9c2848ba7229a0b9c2848e9d177615c42e191db17793a7628486a9229a0b9c0328519177a1e0c5e0912f174d14262848e9ca1a7059429e4e9d981a0644173918b181a45341738e9d220d42f616b81eca13b05944534441818611027c0c017004e060a354c0650f1e1aa2786d1d11b55351e1cd92d311591aa68a682e70d522ef45db85770b8e17bc450904b06d22e9a354d14d05ce06442bf8d47181a1aa47868f811bca37cc1cd90349f0315fc8a682e71fda229474190271e6f4d4c6fb46a983220b9c8c5857f03220b9c90c90bd00ca1c6c0e981911fda228482581f501ea2294741886711460be484e84630ba60b9c8ad88a709ea056c2a4842520e2434c036809108fa1aa47b38f371f020b541e58138a1a713d47f688a310de16f4173813f028e030c287901d21a644bc6f8509d83220b9c8c5857f03220b9c90c909d217b4d4c6c1509d83223fb445182f905ce019485e909c9e1b45341738f0d220a37946f985c702ca4652882cfed220e228c17c88a702ca0f946d24f0d85ce44140328f0d1bca376c6bf85c70982056c8cac15507ca369a786c2e700ca3fb4450904b276a0e6c78650bd8b7a074c84984c09e1b160c7f688a50ba606449694d47a29a0b9c6068d4708c63c342e38191217a462e9f98da6a17b511c31f912f1a21351e03282e7229a30342bf81911a8e441484e93fd2316056c0b284c12179462e0c881d311e24fc405351058afe06441d18163248244146f28da70fae171c17c90b2a313027405c517ba31222928abc88f114945361738c0d188a142492d8c40a24723642a4858320e1434e92d8daaa17b37dc8608da4a13b377c8608d9ea0cf10f42a4501588a60fd2786cdd51a124f445db4e9d87d64c4274cce9917020e845cc4e9987460ea46774e3f96b231140c890c11851351e0c883a91a22430467d4c0d8f060192476c63d05fa0ffa434d171027d217616c8f648fe7194422347299ba24a146cd471982b6202236fc5431e1a236233ac675109d198e8a0873d0b221b7a32ec3db07c630da320c5d501ce1adc331460588ca0ffa28fc39f074a0e9c5be42e785ce14263c780648213026c29091010a12052408281092242439a284c09b2202042429081490172507c0718175260511962bb8464894f162c0be92e688d7424c46c4465908e213c375883922ad110609f814901ea139c26b42e7a82e1ca417342fd90920be486f42e79c7230ca14dc71b1d41092e37d8ea0832b0e7c2bb88ea82cf03d480a40b98a2a4d6a032c15700ca066405c8df50ae2149c0b38bbf032a37e497885230f12379c6fe85bf07d6310c0e9824b1bba0a6c2138d0f0132051c07a81fd0fde40a486c911d08823602125c15700ca059c5df81951bf216243c48dfd07d602e46fa92f11bce16fc52d8a5f0136092c9c182e702f614249f08da885cf026c0e3819d10d106560ab8065033202e46fa85710a4e059c5df85df0b6e06546ee829b1a1e0b9c6c09383282247bc232925f08d6238a173c09926d2056c7b68c431bce074c7f7851b232d0a6e0cc85df073219bc949844b089a37bc0cbc111231506560ab8065017237d40b38bbf188606640e98fef1142412c89181f4817341b40ab80651bf2310c2de85770bde228482583691b5102ce06192a880cb019405982e725e202e42b887070b82149c0ab851b032a065c14d82fd11c62204a1191ef213a34346bf844182b64da217ec1990bbe1bac446905b089611342208dfa8537146c0e987070b820a6c7f741958166146c17380b90ae21c1c2e085df0136162c0cc90d30cca1cd40ca88e502b6477a0cbc06501660b9c9788157032d019605982e725e2419c05c815705fa30e403294431831019628d897512e21c1c2e085df03321194332866f17fe02641d793690292051c157909b02ea037c032802a88cb15c429387351a8e238c476888d107211942f643758e92303217ec0b30a360b9c978906702ae02e404d858b0ae21c1c2e085df0c090b9e05c80b302ce055c2ef851b16b2074c17385cd0f122f043a182fd120e416a17ec5710e0e170429382f92052224429c8495084a230426442e783a6146c2b887070b822ef4a17829ba352) (ReplayFast.packedGroup 6 0x67c107928ea58716140be9394a57b067c94b52bb820642340728148a527067c3cc8203028e0784846529183ba06641f281fc8353171406881a91d4d4a0686c816b11161f640f3527f86c20ab20d6c57d0aaa06b423d50cd8b0a4332938c58325cd1a3e34782c2a4d74924379920aa49315dc19452458afe0e9c39c52398b920be4305909504961b3a7d0c7e111ea42548c3824b82b6092a7c7cf8f1f4209ec7c24f159e2a0d0c7d251fd82c605528fcc19f041e40b20ddc877209606ea8f8c5b909f217c28f4c5db0b72479a8d2c10f234a08542d285a909be47962b2820291ab1b6446a51df91421bac90588a503260f8441151d988e610aa3fac3df0332074c3fa51cb8aee49fa3d0c3690f424bea8e3c5bd0bdd46ee0778ec0a36305940aa517789e607e60fd88a103f1027604e9176a3530f7c9c751a5842a4d5a41bc56d106d15be2b79354a3330e6c96943498a5a0d228cbc57b238d462e2bf91ba81530e6c05450358ae640d28a6c5bb275a50ba803c6eb275115360cc900683f303e4279914d0652164c2c7854d03f2472c9e6515b8d66133a8abc4fb2601453627985f103f62282371c6e70dc6132a875c74307162e3a43dd27310f6096a86ac423083e133a857c7430ecd42ae2bc839311d5120e279848299cb15e40c883eb230633942c99006a137492c0a1508fa3d224320fdc877209603e40fd81f90aaa4662839c39b071e2e6237ac6f5065115861d785609f3f03ec35f83f48cef0ebc04f867d1f3d19ce33b86729f3f162c95e81ca9d3b16ec85146738ce618a274dc69b09711ade35b89cc9c8714bc8fc446d8daa11b26bdd0d511411c9630a86230e4935de2dd826291cf1abc28984c691ab0444281849d09c122fe19a8766915b1f3c42d48378b6e14e20ecc26726f506560ca81d88d470e7c83945e3893a14042664561813e40ba2afc47709fb01b40e544bd8a261ba223cc3a322c511be33e848888db12748fe445d8bc642ba21ec43d0a85116616b8762889f4b1c466815b21550d3e38283f485cf127427e91f4847319bc23d41bb81f21a8a085c49d117d042622c819680cb019417384ff089e4bc42ea8109021611b4036809908de295c5298d7f1a1a19bc1d08239069e06ec0e18c4108ba23e42508354869f4bc468683a10cde31041a7845d9be61c3c86c908f0e6d0d3e9788d0d0cde17542c288db0a861bec2128479089a37b424e8354847302649788d0d074219bc5298a5700da039c06f813d026a310409c908d04720d3c6f9858502ee236c2a186fb084a12f423c844b089a1172237c4ff08de11b21aac5d506a91426277883702a111e62bd8737208211e2236c44f05ce13fc978810b08da239c6bf41b58b7a06d42f642e98e1e41fc174943688db04242bd844f09fe146c236944501861424173844f0a36051c07a810b18324a9c614446d889e146c085810909fe0b9c1da81c502b605241da857b0bbe030c07380e508b630648ad8bff0272094c11c83a111c6066473c8f9f1c8611b4446410b821215ec27f844f25e20b9c03285df0cd2042c04c855f1be634340cc85270cde0e64949844b089a37b4281849d2689157e27f810b08df019408482e708de1e0c8a6450983a616f487985ee88df02648ad88e30dd630a47bd87831889042e173806509fe113c978810b1882074c3348df30b86149c0cc81090a361e0c8c58dfb1a1a0faca229369115a030c0ad92708217113c28d814905ce01943c1914d089e039406f82e700ca13fc28d818b0cd204242bd85df187e25c40cc85270b6e11bc0ba802b028e042c61e844d22ae0542237c2e709fe01943c18c45021215ec9b481c517fe0e2433793dd1851117626f8dec88b716f444d915c8213142422784ff00ca146c0c5846f0136162c0848d7724f64b0c33e92cd288a4bac21a8433097a23542af856108b6117405d91c89aef162c04d83b521d642442b2819d091610d40c4410989fe11bc2c5809b00ca113c28d818b0a124bc417386a91aee1e0c6bd8a53021135ee173914c9aef13fc237858b01361aa4032844f0a36062c28482e712e20422440c3af2135142627f858500ca19a4227851b08de026c218848b0aca4b8ca0c446f80ca0b9c27f844f0f064bc46ed8ddf0aee2202227c2e700ca11bc6bb80650f1e11bc28482e7089e35fc74e8c409aef1e3c6f24c0d8d760c12284c46f00ca0b9c27f85090f1e239e0cc8c0d1aee37ea456c57b232d1426334878f1afd11be173850908de22b49ce8de2915b11bc28485e9115a0b9c27a85b9275e15dc2f688a119ce4a046d2446f8a1217a44568463089e15dc27f82e70bbe35e46be84f50b72149c7b68427033217b40ad88a1114a2234449844d11ce35ec04c8eb707121cf4237850f1d3647940a451958cde0e8439e45098aee0b9c032850918761e0c9a98de88a1317a4456857705ce13d42dc85ed1146229417c8893232a30348d2806509fe16142bb919b0a1146962bb91831889466e37d91eea32b0b9c2f4844f1142412c1b48d669d3b37cc2b8816b071e49aa456c2e7115a30346fd844f1afe06646bbd2571b4d22b66068d770aee0b9c8ca844f115914262e98508915b0b9c8a684ff0136162c1738c45183230a42dc8577272e22b4a034d778aee0b9c6ef8881a6a630e2284cd7711b1113e27f82e700ca0cdc3348509181a)))) (q (q (ReplayFast.packedGroup 6 0x185e17a8e15115e22ac42888a305f216f40cf8a7d14f608343f68d8f0c2e34641d2911907fd1fb610682f51c2a22bc4519029033e07d470b8a7d14f6150486c83d71c22040c2e992c28c2f067c106879911024da40ad817503d600ac0e8861685eb07d43c78e1683eb315c0fa87ed17a107d63af83f70f2e0e540fa82f48fdb3e2470a83a703261fb470885810b96466442592a71b7d3e268f48dbe83eb1bec38381f51c2137fe7168546999337a44558851074e27746df4643a0864fea17ac64305ea3462321cdbf230e0f6447a88fb1202339c4498851285a190a17acdbf0ebe0bd40ab8cc9033e461c1ec88fb107e224c6c787391f1215ec6ff42f585ea084443cce3919910bd670a857705ea22ba0fac5cb27e63a840ad8c570b9221e40fa87951bd107d62e593f3285a43346c78c571d4207d4664821101b614746ff857b23dd07d62e4815b0ebe055c0e9821b038207ac59c87e105f217ec82588491fc207d40938404a7e71bec38490cd1b1d4fc60bf8ea0853738440ad81630536363a9f7c19323313f9e2de81d7019e3f9a974c05125d11f2e1f190070f9511062268497088240729f0c099027d136e22684f109b54e9e24b93a68b1f15dc277858f253e21dc3dd88a1121617b42c8877aa4d713cc935458f8aee166c2c79232a2cb1c1c8b24d3f9a7e4be293ec5c924f917c62de80cf061e17c288ec165223913fe11184fe9af735ec7f64047821a040c0238cdd027d4f76832859f28194e962e493a49c1701c470553d18b623492869c5c321a54f062cf81eca773074c94553b582b6079a0f4c5c302ca07a29d6c4f122a14e762e3847d81a24e2a0d8c1650b7a15e43f585ec835b11f40ad81b103661ccc0d6539983ae4a2a443c57b0e0e221a22dc15b0186116a9cac093039534c669888aea71f40dc1b945f1826617c29bdc7490a4e1c1c44a88ff286933a60e980d109da33a29b0c09903954a66449924c8a2b16bc2d48515086a039426451d98c624762886c5d10862131a2b2c3f302361e042d685b109ca15941055051873e4a62816c5c126c13e261d78e7d813e40b2179d01105e64ab2418c8310bdd2d1e24b85c709711bde37b8fec968715e47f688a51d06481259dc15b1d412c9659d8b24907f1d24384839f064220fc2c990a1249e23d42a79050907f0efc4198e7d107d2c965928c9a96771c243878cd2965f3acc0908e64964b1c1c64b4b0b96163c9a58cc2d11f112c2e7a582cd1d652b763839187203e4f4a566c1e304052aee1c582e4926f170c88649358c720b6401b456b8af21e720b6c56b168605b43ca8b248ad715ac5a3816d0f162c922b5cb191ef6243441c8b0b02da2c942b583ad26f62aea2b5cb191ef6243441c83e70e9e05b45928937126a2b3489785bd1fda2b7455d83ef041e067c862820900be046c2b5858b167648cc2778b2ea70f15d427a93ab066a4bd29bdcfed15990bee0b182faa66719bc5a2c4ef1f2d2c2e5858b1902da2c9456681d726f62d0c3c9878d168a2d1c3a49332a6f70e3c0b68b2523962d143c38b4726ef1d3c999c3e706424ddc7bd51db8b7a476a0e7c749039d4c0e208840b1f7d05b69998acd168622bc9818b4702da22aa981c78326054d9e2bb879ca6bf19d4200535b8e864d5e1ca8b8e82a741740a95303a6662d149818b18a6ab461c0ad831f0df60dca999c78926662c629a2c74323990e761ce816307c223b2999c3951c5e2d1a988c851254d4c0e5a18fb39f664a9e1ca89dca5270914943c2b305d547a62dd85790cea337a7d9cfb3109d10de3a48436a27315dc89c408d8342023481641ff832607fa8e6c393171d46e61d3863c9a9335243c051a5874e38ba8b8c2f920c945ae2bc92048a1315d42268508a2bb337436f4fdd8b9633749ec4ea589d64bd48f488a09a4b0814752820a8833106469245698d66132a033c00d04d6019c2b448159c52090a05ac0e9016a080a0acc1e102b109960a6816e800b203440a8265000a08b266fc39313b9203e1c9880e932b086402790e6932315f466f401d8b160074015808d0915263e1f7928692d7043c28792929163078410148ad8b8e3a849a3815b084a47340f3450d8a1a469230bc1a1041a041c10144a78136162c2e88431258e1454253848b02ee007406f916a85c7071424080da84af0b8c12b442f829a14dc376816f11621c4a05cc16f115a10ba027c96b0432026c05c86170822013c0e246178432185c99f898f034206748b892a8931f086420890908c2f25ac10c809b0172162c30b8017004e09344c883ad131e06240e3498f8136162c4c749918136162c816898f8aca50a24b5c21901363f7497592a92206030c07a91b9082240b40e291f9031a056c0bf89910792263c8ae92a712d5263e4c789ad132a0e648e54991932245744b351b98432440c07a809b1fba46e498883ad140a4c0c95e89a6a62307148fc817f134e2814981d2a714594bae118823307620aa27eec8a91fb94b9e5188a9b141218cc4d551a38b8e17247094f978aee3e5a8aec1d3234645727eec09b04323f7497380e30432492c88152e784324aa2417c1d30aee16f441741b58aee06d2969c577234d41ee10c809b20f540f610a903ca4bb47c4099d25d02650c4e1898ea0a02b408484a40bb88a2405202fc1cd0392017c02080baa59b3d741bd8f58a51f) (q (ReplayFast.packedGroup 6 0x215e3c783d08fe7067c08682028f6f1d3c9ab47b587ba425a3d4c6fb27e11c861d390be8ca3157494b464f9efa01b422046458afa414a31dc0d1110d141e8eb9190897700a400c818327b107de6a68af909ea2bda0a5c1d3114e052c0fb4457a0424a2a151d15505461fba214c5d5085102060cc808088770db47cd442f9d163a041378e78885b339c7fd442b871a3c4a1a6c70f071e0d321bfc39306ef064c81c87fd116d0af67d882871f510a8e17c928a854315e414cc19321f90a5e2908994852b16142f3819f251e4b0c9f3901084b7009401481e51c85095e28391f4849b01dc0ee900c826b170c8d840b98b8e33a2040c32120f900560e9819120ad002642d800905960054793403388761be200ac01500120b2c7af803300120b2c162865100a238b412d8f6506b23d6c7b38f590e663d8c14c83771e7501fe3998f628067005400482d10596216c1628f2706c23d7c9d98eb2802b002416882cb10b60b1400a80331e4e0d847598f891ec500ce004885b0102005400482cb1ec601fc00482d105961a4c43c82c50c8a12ec01986370092115c7b2833706b23d6c7848f671eb206bc29b814d085e1a6c05c407f802a002416581351cca0b1414f8f62802b002416882cb10b60b1400a847300fe3c9c1b0824d057a094c0218e54849b0a8473241718b0a216203fc07f026b216c004808185963c9a03fc00905961a4c03f864f026901fe00482cb06da3d9c00482cb0c75005600482d10596216c16280151e4e3acc02482bd1eca0d8409a40158012216c00a802d00660b2c1628f271cca3d941508134802b002416882cb10b60b1400a86590499005600482d10596216c162807f002a093203fc26d010218dc004904d04ae22ec45e88570f6a10ac252826d00120b2c42d8f271e7605c414b811f00fe399212bc26d0c6e19c2126cf271d663cec02482951eca04d67ad87331ecd020631b889e802b09b4008800905a20b2c42d8e65058a3c9c7598ef7008604d2008c65908e618dc44f8852801309347a787211ea218dc12b885b1e4a1a4c16283610c9e004415082a31cc633247a9808110f2002477a40119eae0d8412982bd04aa004400a804d00863ac430786130c8a3c1c73184b31ea614dc216837f050209ac79c437f99e22334679400991763c1c0248008849b216c79287211ea218dc12b846306fe1a4c1628cc910f201247b28f5708ae191412640f7807603da1bfc37f06d600ec78347218f523d3c42d8f2500a20b143908f651ead1ea642d8f2500a20b14328836104b51c8642d8f25058a38b43db885b1e4a0144162865104b60ddc1ac8f4c89871ea446b400990ae00221bfc36b06da3c1c7ab837f01ed10b61a183311e990dfe1b68f570a6e0d641b08f4d06fe3d3a12bcab91cc6216c7928693058a33247a58879009210b412b8e2d04a63d4c7a8836b06c211cc1488f071e9e07140d78b82885b0b1442d8f250d26332443c80491eca3d5c31a8ab91cc6130c25d836b0c8a19447a98f5100120ad445e8ef50e4100260198473085a476429a84a50312008400444c3858a216c7928693199221e40248f651eae2ae47318f0701023d4483887f3098621ec1ac83611e9a3d3c1bb87b79e720a641264081805e09b4162885b1e4a1a4c664887900923d947ab86350a6e362415a885f117a1edc77a8f4f035e0dfc0408f4d08e60d647a98f898c8a115a77ac26d052a0a8c79c8f530cb211cc3384d89805e0b1442d8f250d26332443c80491eca3d5c31a80f720be11cc34d8f530c8a0a8c12d8f4f066e0d640d7842f1e992ae642d8f25058a010c14f8f531eca3d5c55c82a10e4104d609a91fa95730b140218f651eae0a7c7a9825306c21c8242dc2d5059e3d2a041c14d26450206040808300ae047c8fd8ef48c9f0b143278457199221e2393c61f0e4d1dd63d488528ee71dcc06980d715551dce55c80cf16b91c863998f4e8c97192c75882c71d59192e16982c91e4909363998f5282e33f847c482c51e963acc1668f270c9609343ba86b90e423d9c0b890711c5a014433e93bb1ec60d8431dc7331eb505c616282cd1e4e192c25d8f09006a1dd435c87211ece187c30c8f5f0a6e18ec0b680cf01a6417c42d87cf02e2096c6c4801506860cc47ac4171866e0d640b8814d1eb118ee7b38f5f059a3c9c162864b09763c2429b8775006a151c2c1863b27760d641b08f591eb60dfc82f84ad0dca3d8231dc63b0c9612ec7848537008639941e9835906c209247ac8f5b0cfe0dfc7b1847301ed1c861b693ce849b3acc1668f270c960b1412687730e42187c35c424d858a192c25d8f0924e64eec1ac83611eb23d6c88c824d231a41c288ccf671e1200d47af8549223149ce7b392e900a23d7c29b816d019e034c628472186da1c8288cc53706fe05b4069905e9fc30b140774f89858a332407788789ecb0db49394d19829a1bb41a188dc9993332416b82d11e9533267aa82c91ec921e67598ec105963ac230bc61710451fb662b81f510f10bd610d8064853722bc4528e830afe203a0fac7ed18ae0bd45e883f703ea385466488ae83eb0bd45e88c570afe0e9c0fa8e1705362ce61ff8a7b90963a0c407429b82ca0a6a30bc19327e90bd662b8a7b1b1e185c59c82f51c2a22bc455885103ea385ca13830f0796356253dc2f51c2a15043f6c3d91b7d) (ReplayFast.packedGroup 6 0x4b74451860b214627ec4ba841f230e510437d8af7149d2a06541821d09e6107c210894f22e62a04452806d00f2224c51f867d091e160c527878322fe297a541c5bd12e92a064a7821d09e645cc3a9d243114917963a985e50baa096a53fc1d70b7a44dc53dc0cf21e529c62b6902a868f34ec1a3833d06823c52533c547149d291e0d88974944322849df41b18362293a4ffcc8b1f223e2c1648eca93c30f941f389b09343423c7bd41f989e60f940fc497ba1ea19324abc1dd03ae258a48acd45277d23ce1f790c48f7325e4978891881b31d242e48ea7212a1d9c01a80ad01b21ee498c47f7823e176c25284970b8e4a2c06880eb0fc238c4422476d8e9e1d24554470f83261db210ec97b14421fdc3878957043a291c67988378afe29ec95347f795021c3c4ab883712f6064c3fb483794421c3c4ab8a810af208745238a83285e22ac4288cde8fef1c3c4ab821d148e0e9c20f922d243223c453f89ff02b6174c8be418b8a2e062a392c5170b9a1acc263470f92f620dc4d08725150a1c3c540821d148e45543fb890f0d4a1e3c54148378e1e2a042f08589033e4f9c392c70f15020874523878514422a0c238839514fe0dd6926870706ea2392387c21d148e25ec45788ab10a24a9c51044718b964d0210eca210e1e27fc6a68a8312f6172410e89a107ca1e84540847112ae20dc0ad817f0e4920de5108d4d150625ec10e89a10f422a0438789ff083e1dac53f83c50e0e4c1c4f0447199e6055210ec97b1a9a2a0c38789ff144223cc4ab83ad033e083c4f98a7f0ae21c1c56e918702b623fc47d821d039220e444488931502162c83f88370e6a11c453348f39a9a2a0c510897b0e921c3c4ff841f0736064c85f8a7f11e623c4540876b06de4d1a479d0bf14fe15fc48a841f082e056c6798a8111e63fb437d87050dfa228445188a50a92151c43788931d0617442c1873d14e24b7c5334d4d9a9a1e4c5404d4d94421e1c54288cb0b7a25ea695c6fb15ef161457b472595ba29fa387ca210e1e29fc19b872527d20e3c20f93471502472c54187258f0e34ac542470f8052188c19b8331144214d43878725071e0c842088fd29a770d1c78b833b067e3e92697d1310fc134ae896897a99e7107c0ad81650ed629fa34fc2f9277100c634186390d3e38a40184c8b99160b4c1668fb499173b6c1638ed4826704cc2f646c783da04c4362c1d123a5180e36286030d8d00562bf83a300291f062e988588d5b45c445142598d5a0962000d0610f82036400080fe982701341b5825281ef18bc23980f6972705fc9634afd8246395257cc3ad13e52b368d08707216d27ce0bf909e93e316f4379c74f0ef61bcc97c47ab85f23a9a327c29f1ccd155e274844d0a4e16fc21387ab111a155c43788630f76193a4f7c56d246519861f780678bce04347e8929713da16ac0f1855d0ace019c30c866105860c1a4f6c10d1fa20c0418481e32301237e11a8233021a0fbc18048bd87323e5a039c3e700e63dea43cc2030b5e237a42fc175005640445664857832646941f085eb11a11db66978f7a8c2f0f840c9899126b21f522f5c84b072a185a2cac11b139d12661388fc4801f116c5c98af91ac2003c6458d3b07ca217a007c59508b62e4c0078d2b071a064c43c4119a3322292039c76d24d9003e609845b1726003c039821302720e4c10a84991ac101ce609800f08b62e4c08c88571ac23fb445088ab0dd621440398139072633ca08cc1190b2b215c6b0411988b62e4c08c81390726304c24ccfed1156214467941198232304c22d8b930f2a35847f688a10302116c5c98fed114a224c74184991aa2160c21c92e50a8d126622d8b930af217641cd831d082238da18ec19323660c748af41199826116c5c981931aba215c90b8d6080e727cc4f781191179003e22d8b931a9a35842bc85d915fa064c4f889ed07364bb46a88d891aba02a42c18d570b723fa427c8e8d1142228c7cb85eb24be056c437807300de1bec2a38425182603449ce815d096e165424c800f1119362622d8b931a9a35841cd8193245a304a6a6cafd0f2a04e422d8b930736304c6a6884b19e53596212939c9a9b116c5c9839b03263a0c4c888b71aa235742c385cb2331116e6a681391a762be46b0845b1fde22843758f7b0f1635926a6cd3b08b62be46b08fef1a8f4c4445544a78d26475222dcaf91ac2116c57e8d5d182634ec0eb84a71aae33c622b91f0894f2be46b085bd094e3544963815b0fd62be44578d60917703448f8902103cd129e22d8afd15f235848ab88a305f2304c2538c8b113e085c67888bb027133ce4ee8d3a99e3067c57c8d610b7a161410783b11a761c640e44af782fe151a45ecd3b1ef63592253d2351141116e6098cf11916066457c8d61094e35442ba88bd02722bdc8e391a7114a03d44499423042e0ec475b845b27c1129e6788c8b117a04e457c8d61094e34ac83d8c1302fe074c6ae87ad07ca34ea253c8bd027227bc6098cf31aba129c14b4cf399e2322c57c84e31ac133c645e92bd02712bde10c8af699d30e5439e4b838b1208444ea4af98f2a2bde09c88bd917a304a55cc5810b9626560c88d46917b34ec45e87b71ac922f645e87891ac122f645788bb915621449538d3a913f229443dc893284521e69208c1290bf441c60948578f2a215a42dc3e126f1))) (q (ReplayFast.packedGroup 6 0x96c23d83d0881b07d43c485230e2a15f420691a527d6036c10a89b08e2b1e243c785230b8e125c3b681d70bb614ec10d858905ea11c42fe85a90e2a2a5c9bd8aa88e2b125c2ed920b120e4dd43f989a28a77107c4b0895f07ba2b341b3940112b110368d2840d152d096e12d8a7c881b171c213853a83eb1e2400c80250de203ac0eb81f5081a24cc53e874f07ba482ca028e2f212e241c4fe83a5061e20f44dc89df25260f02206c6f1081a1edc49f440d8b8e075c20f928b0fc21f9c375887324164e74995876b02b610344b0878f08e110361d3807921a107d637286f10c4218540fa878f0d71096e8d2895483eb1a4c00c80250de203ac0eb85e10c42188c014801f0d621d743b681f504b6172c2068715133e1fb453c8a7307b62b32206c93f127a05b41ee8acc83eb1db400c802501d6075c0fa85c70e2a24fc49e840d24151c562e384970bb613c494580d10fc238cc42241f583ea29e490585c9081b103485746f1883e00642118025150915a602d81b1083e108c4bb81d70ad224c43c48a6f07ba482c84b8907061e0be44eb928b0e4a29922b4c5690f1229ba2b4c3dd0ad2086c8d289508ad3148c3c780db14da2b34534405b8362016c4bb841b14d5131620f893d11ee510437d92cf02d9016e10e81b100b613bc2ba8d470651106e6a388ae80b706c42bd805b14ee106c28d933d1536260c2b488fb1126107c2e48423098a030c26485d104822a322b4c5c90e92107c21191870ece1c1c3499063151913160eb8ec289770fcc086830688f7146c0738568883729dc0d8893b08364a9c423884b0dd6224c9058aa3072a1e0c54d8063249a2a3220dc95d00f2106c921884a8837337c4ae40638ba24d0202dc21d0362016c10e84a50a4a018c332893b097613a424b916d0d76260c0eb85c701a21ba49458693239d018e49d84e9092e15ec226841b098a11ec43188770dd645b426b93cd24161aec07a89ab15460fcc001806306111316274844d1276125c2528019004a260c07581d701a24a2c3f0887725a23b7220dc93b094a0064012898301d60344775405b80b6270495390432845016e4c1805b1c7226aa02dc98304da1314106895d097613a424b8917089a105c8b684d7074e171c0eb83d9254e064c41b8847109205740b08ce705f20e1c0f6805b261a032420d44c589d2125c22684bb09ae131407a855d031a067c4ae8395206a46944ee8a8d1546212c8cc83f30b52081a262c4e9092e113426b80f504120fcc3db8aa289774c4443f424d8142122a0fcc5130d6644320d8c1f914ae0874378892f09e606c44db8a83049a1c544a7424d8de224bc0d889b7043a07e452b857709e62a0c2f688a510ce01ec51f88931146107c210858b21da43dc33284890a26290c4ba86fb10de0be420f81d721624e740ad853714cd07e60fc894f12ea13146ae41f98de224bc0fc821d0032188c0128615042216244ea878f12ea290c0758a5f08e213b40688a4f0e3e12ec383851d1ddd07e6378892f036226dc10e899b01f209344a781f914ae1e144618a628f0b1e1452f847125220e6452792990fe109362bf83a904991bc63788a570f121bc452b8a630fd2178444f8913833e16249f3489f8de2295c53187e9036226dc4a783a912ea0854291878f01b6297c85f8a4e8fd3266c17a9391129d1bc610e86f1113e2a0c3f4489f89de13ac51f8a43267a297c47b94410df6233452747e99342298a39dc3e724651bc60d8821d136e1bc451f933f0a42253c1d48783147e15dc20f842114be16eca208a4f0b06122c03688f715e220c2378c9b709de1e0c52f889f25b906c610e8a81125e06c44a786f114ae107c93d8a3f09de15dc3f488a10e761bac7bd8a628fd32a0c2f6473b883e49ec51f84ef0e76266c0cf80991146182c64585bb12ea428c8c389fb0e0e17cc527473b8aee351419446f18bc2162417a899b033e1e249f341b1950224bc10e841f084649ec51f86f10362295c291873b14864cf42e6934312ea297c26486930b921d2406187e90ecd1cee291841f0c46185425284e90e76266c3c7821514be036c527932d0e3e1c1c7f2473b832243043c48a628363107c93d8a3f09de06c4521841f24f628fc2778a470b72107c93d8a3f09de1cec2e9897503ae44dc99888a313f60be438d90930a911cee29a8913082e297c4ba85b909de4b74451860b21462294741886f11421d2433586670afe075c47b8ea50e661bf42a987d08363107c211933d0a3625d452f91370362228c2e882f90992030c75346f1950224bc20f927b147e0874378839b1aa2290c99e897514be1cec2e48a4f0a322d1452b4519842a14626a8cd510b72171452b8d5d8f1e297a6a8c4e9073635441f38a6312ea1e0c6ae4d5189d20e6c2bf89751aa2357652f873b149e3e5c52b8d578a46085406d4d518f063542378c99b0de246ca6a8cf3714c535362f482229a771bec8de44c58e92107c0eb85c90f7e293c3b5934702b61bec262909499e71d94305913a950308745408a6312ea33cc88f8a5699e7047c20f801908460094237878f09762a162e68517098e2a14264446f883e10842374a8195021e2452b446f8b0e147423744bb92ea290c06884ed14be107c51f8887149e11c43b5934706de12ea542c6b301d12a0610e84f315062a047fb8a3f150a322e3c18a5e950b) (q (ReplayFast.packedGroup 6 0x93608e80a100b6087422b8471049a25844ac944108b509362de857709e617b4451902905f2107c2118a7f049a1e4423787e303523a9c4f18a750186456a126c5bd0aee17b445182f903ae09342ea878714fa2a5c06881e8849b16f42bb85ed114640a41bb878b049911c62de857709e617b445182f9083e1e4423788f70352425437d815b0a9217443c58a7c88df1e2c554445b8f0e257a22bd11f02390dde2bb90d311ee2a3a152c58304b7174c20f80190052096c2a1411d80b604742dd8791130d047602d88cb0f162632050c05b043a0284454811d0aee0a944bb84ef0f1626341bb9397257a258a1bbc5b90b7625e499e8986854b0474050805b043a1e2c15285bd0aee22a41bb89b114de0da427790f486ef16f42bb874f225e267427789e124650a9602d92bd014107963a7873a823b016c050840d043a260c08e81bb8f162a8a08ed2bd135606641f288a914d615ec10c85db023a29dc2ab8a8d03764a143348a08837726ac20f8a9b25ce34ac91d411da67a018c54d8acd1519028602d811d081a0284107878b07de43142d48aa3130600a4313829507ce2a34566818b8f222a6a08ec40d0142062c53b893b00b60874012801f023a26ac07c81bb11862a8a0ddc9ab0c4618541f285e500c62a6c546871f0e0e0792050c18b00b608740dd80a106ee115c3c383e50549115e4f0837789e615dc1bb85bd0bda22840fd899f054a179495f89b086ef255c2bb917912c50a964cf89af00c651044d140a1843a06ec279805b0032188c0148615041e1e2c05090c50b521e449a0871f054a3f9c1bb83c50312280447b8f11151e05ac505437788b651044f142a5a6821db42bb897f131a16dc39d41bb80b61e2c49f911f1231062e206821d031606ec2bb89148377260c05c893a831706ec2c5840d00b608741528919123e24ec0eb85e708e215dc0c5893d0b521d249a08ea50a4e05b2152c2a50376162c00c8025094a03ac206805b0c4618541bb8983135603442f3818b0b5211c49a0871f15362a343838ec486ef06ec2c58019004a087424b805b0bb600a400f8577277e228c17c939912c6179c1bb818b0b5207449ba937308de4d020c5c18b07e243121bbc74f0e9226343c38986854b0874206805b041e255c4b189ab0aee115c9df41bb894a103402d821d004a007c2928377041e255c08e81bb12c6247c4ce89ab01a213b42bd81a9054a26bc23789a28377006401284a501d6125c20f853b09da03e40dd8ea91e02228425880d112ee22cc4c14377894a1034292821d083e009400f848906ee07cc08e849f127624c4275879a86ef1224206805b043a15c429387910f161db41bb89191276075c75243778eda14d425285d70b7e15c429384970bb614bc27683770bce4cdc0e885a11d4a1f644c18a9b01a23a9a244c4a5081a149402d821d0032009424485850b0e1e443c593410eda168c0c5895712c61fdc48f4587843a009400f81f3023a127c29dc919127616f42bb84eb1df9127e276849e8913006401284a501d62a344bf816d09d63af2237c40d043a107c2c285d30a86056c238891f09da11ba238c05b0bce067c3c393e688df255c4b189ab01a22382206c79500b50dde4b1891f133a18ec4d7424d952e1c1c55441e588163bfa0d8c5a70f0102861f7805b80b606c410e83770142106c2bb839507b207944a091e9049a1e0c4c341e59fee22a44b2891909e61bd4a0d40a186ee107c00c80290842009400f81e51306028428e878f08e212244c393730cca170429d41e5883e075c237840d0b8607944ae839507b23fdc45489c112760c441fd884905f24a2c0f68a770186033c28984cb0d6627aa29dc5710e92122e3838cf2881b122c0f2c40d0f120792206c7890819122e0eb841f08462574546839507b23fdc45489c112760c441fd884905f24a2c53b85d111ce018a237c377083e069c0f2837f10fe1e2454643778b16161c2c1846f01420e544ae8377151911be00c8029004a007c20d894126e60e9c1ec8730849b15dc20f8421131a227c1ee86630a4244920f2c41f0032108400f848b0b0e11bc28e81e50499122e55191a512b90796290841f0842161c3c7848b0a7601b41d391a51206402c54b89b10b9640f2050c41f0032108400f89831282161c237851d074e122c05082b912c640f42e681e4881b3fdc454891703ae1034905890705f2075c71783a51382248494586f1137110367fb88a9122e176c551878f0de211c455487ed081a2a5a48bc89f0b7a44e449f89c712270c44698489f923249ac4c6487f906e4a9c0ad884b2406151a2b4c20d033e15a2431c20d0fd3067c84846438c8610123dcc3d925b51e1642492a68ebb075c20f8583258e151c37d9187127a4a2c53c47258b9242543ec89010d9d096e12d88588ad30fcc94a4519841a4a5212dc71b030507d62f089128317067c9f3405b8362087402d856903ea062c12d440d8b7e125c9bd425b8de207964bc878903c9062e3c4818b03cb26340f2878f130d079690589070c16107c00c8029004a007c9b185c504c650049b9418b823e178400c852f0052009400f87b9128215f44bc898d0b9a062c1d383dd266e261c8b281e50a324dca0fac0190052009400f81f50f121e3c206825b0a764bc42388a7914fa29cc38ac3dd205914ee4af85c90a75096e3c7841f034e) (ReplayFast.packedGroup 6 0x6076804d078a0b7c16d82dd058a3cec79182f7046a3abc7a2840b1de6048c05581f3255a0cb479e833f04521fe440087bd0002040407f84b309a6015c7a080291cc2011481940ed809a0b7c16d82dd058a3c1417b8f0907ee3aac7878f031de200de31c826f01da00da0c1c039047624d47cc404d878a0b7c16d82dd058a01341f792ad03060cbc14283f704de0a1c1f792ad067e0d2c1a284111ed214cc7bb432f9e123c9c19f834b068a3d647b3832f1eb5060e0c18f5d06f210447ad418387ee0a141378183050f3aac78786c312690a16796837b065a3ca20c1c26f00721b0c11d404d87ee3d1c79d8f05009a3abc7918f4504521a0c31c88030ff61ebc40c86a1062a12942598287050a3d047a18e7f1cc101361f792ad066e01341968f3c809b0fbc19d8f05066e4ab419c8f4906820cf47918f3f05b601340c18c128673107c791841106723cfa20fc2db24e9060e1d8818286770fbc956841f1e7a0cec2088f3e883f0cdc196441799721c1c65a440d8db6159210ec6db033e0fcc08d85650416158c8cf41f586420f940ee8199071a47f42c8883282e30c2c6984119875e4d8203ac6fb0e0e2bdc0b6405b82ba1e7a02ac6ad277d00a6014807500b6015451d925b0f2a28c203ac78b00b700a402a8a171c7225b202ac02900aa28c43c7802900b60154518896d129628d403a8a290e421e5450b40758052016c02a8a310f1228ec4b6894b0afe107c9a386fb081a00a402d839b1295016e22d8055005228c43c481f480ab116c2f380290c46187402a8075033e016c50c858b1fb61e2c397405b80ea15dc014821d257a4a3c1f7892b01ea43144b685a903a216f42f788a1114621dc17c934b253e287c2cd81ed00b6030c0678a350d6e435203ac029043a01d44a58a1909de05c40c992ed12563f4494b896d0b52157408c913682e300a40b8894a86e3064c446418f90b20dc42a1418b82ca459a03ac029129601d40b8ca29031600a45148fef114a3a0c4a5857703fd01d64a58577083e160c4b68fed114a224c741846e80ab15dc014821d083e108450b817112960e9c03a805500da063c2f788a5082e28a42c1848f0cca44d220bc029129615dc0c785ef114a3a0c813896c831f16f44b6405592da0e9c2bb841f0b7a22bc41888a502b605944498e83145201542c192b7285901d650c8a17129612c42779301114a224c2bb93fb12da16f4277894b2602228c8148577093e11cc88e8a29114a3a0c20f86fb00ea15240ad81fe80eb16f42779301114640a42bb8473223a28a403880750cd6199c4528e831126182c43788a110ee0e9c48884170ba6174451a8a1f0d461bf48888497269612dc3e886950156063c1fa44b189de45ec980449f89de1d4c980417188b600a450b896d115e22ac4288171139a127c50c8395080a0c3c454892a893f00a44b68a1702e2273410e849f147622bc45182f90b7a067c27783f3094e24ac2f880cf01ea2e340f644a7833e14620b8c029142e0e540148a1712da22bc45288930aee4fec014896d0df6107c25389f70e1242b451a8a290ba605c2253c8af114a224c20f8af7145249341e58a34893f0e044b644898aba3492238c74323ed11be7fa8af103fd116e014899888af0e541f08604881b429c3ab437787d640148aa42a58726421c407425b813640ba126c06d0a1107a62ba916d10ee28820ddc26b060506ae0ad84fc831705944b641858e8622fa08ec5bd219d03ae2bb91da8143056c37d872480b7172420f842305f2182c0f684a70ecd00a6050840d023a260c02d8019004a00a40758a77030a03a40c58185018624ec4ae81d708461efc7538a8d0fca07e4741914314d506160eb895d083e108c99a8a9b0f7e2a342e884c90dca4352075c11d081a00a449d898303ae02844ae805b043a176c00c8025094a125c2e380d109da03ac0d5818515361e1c1528aa3151a1d3c293921f03d106160c281ba835724ec4ae8019003e028c2928a6b00f2395a0c2c74f03ae40fc5e2824d141100a6206811d1306075c050895d00b608740148a9b0f7e2a340c289ab002a28241f28e750fde0be475380c3035629dc832824d878a27aa0d5c41f0846115a0c2c1d7153617243a485db083e084c0c2878b1546468448382f90c16116c753876714ee12cc24b8e3b112106161f381ba8053016c050840d023a1e1c55181ab13560f9c109895d13060064014824d030a2a340b283ef1e150936328825a83570474206805b014225743c38aa32186260a08ec0a100b6087408e824d0f2206ac4af85bd03ae15dc20f944111ee4bec4ac86fb11460be41bb81eb12aa056c96741ab83563fb222bc5d1269106ae45185bd08b6115c0d5445b85f2075c20f84230a3607b4061864709921a4c2e8860b05f2075c0f5816525122a3a0d5c5bd11460be4859860b114215dc2ed841f0c42009453c89fd0e9223dca208ea7212a1bec3b38a750186056c2a3858314ca113420883c50586277c16b8ed305a239140d5888c88af16f445182f903ae07b42de88a305f242cc20f857706ee282c06b83c5001d0dde30582f90b7a075c3a48ea71d4a1d9c25984131c75093608e85bd03ae15dc206805b043a107c1268377127a1d24a2092fb02da228c17c860b1d4e42543b3815b098a1d744998525267212cc7288ea486ef16f43c388cb127d)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x17c40e880f5232514ce2e48804859b0cbc7ca8fb7059a3b82297c15b03fd0fee88b83fa8a3f19b442045198b7a1fac7f744f7872a4382269cc0319fe106c68e44ab872212aa262c3af272912c62e4919c89570e6c1ca8b80893f00247608f55059a3cd224cc71d11b1123e3ec942a890f13ec3b0447588263daa239c1d70b923b0c8c34463846608d4181443da12a10f43f2445b81864a1a21ece8303fd10ee9c99186886b15dc38490e523dd10ce82c8004885f077474f441f87464b5a20cc5bd11650dee2bc839307b23c6a1bcc17d02ee442a1acc3d907be323a1a5d08d038d0d1638490a111f6224c8c543438b0a17fa1a0c5c90e82169c17c860b03d6220c3b2433f9076211a19ec639102a1a8219dc1d9005504f609e82ea867319540a9425984b20baa197c32f05a60b5c1648f8c865f0b5476782c71dad0b5616582d51d8d0cb62598fde85ef1fb46f442df9dce0b7c77442f3a506379a16fc4ab1dc90b0e3258b0a857b1c1ca0941a989f206a20c5c56d031507fe2bf81fe8453171411442af83e63532149c5b92411076604581d8851f15cc88e428d8b023f72144c5b914e1020e1a18082850716f48d141578ebe055a13fd159005109f687c802884ef4cec01440858aaa021213ac6bd1f3d09ce2bd847484e3171474d426f8af6465212ac1991a85094e28f8e98845719cc28986e9098e10cc3664201a4460da20c1c5bd12f5040627c925c81db171c076859d0b36429494540ed8b8e034425c932910e6167c47e876681d303442e282f90c164a2c0f3859f017b056c18940b783a62102028c19f2582040a026c199029500de01f91fa805b0d540608cc8804310ec6ff401185aa0b5c756400b8ba210f2000c4110002002c1f789ec801700dc00880490016008413680010816009400f82c30c22186434580ed01de00b47918f3b05063cfa016c02d1e4e09dc795402d805a0124136827304de09c42178fc71db20114052863905b23f04231848704864e042a24037801600441368001087638b401b83ef13da009400f82c3005a010c345868d009a4954974404d812e0714340826d1c5a10ec373937f08c601340288f3f051a3982028cfa91f563c647d7853717090136077835904da38b421d822b016e02f407486ed009a3f0c7e38ed91f923f0431a84af0cb61062026c27d1cc9002e0088001001617542e8804d07de4ab4012801f0586184430f90372806014402182df012d03a67e5827d1d2102f67de827d1d1102de13b82790c9d025e04b80b705260a3c1468e84816f025c7408fa905223ec204bc097016e09e413d8e96816f025c74582811f89025e13b827f04fa3a3a024c09700923e3c13b827f1f25025e04b82bd05060a247d640979f0a3e0c1478f86809309bc13a84988017000400583ef003f08d49568025264e007c08b90328017002c008826d0002030400982c30d16133c2668e2d008a025a005c0010022030405b800b07de27b4074804b007e012426380978dce0a2a026c5d507a50086000801104da0cdc01b80c1046a179c026852d0042101c012868f058627b4310868d06120f4c17985d30b6649c49bf820105164b0c052402180020cdc010801104da00dc1a3876f07a50136000833700420044136803708220d1c205876f004a0b0c3088726804b08d40098025017a40ca010c02105860fbc30f92ad06610086010832c806f0954129861100260b0a008c01107de4ab401b80bd0002045c9938411009a0aac02182ae809b00041f78037017a4ab4161861f206e00041f780370236043405e92ad022e4c9c161861f0d1600443ca87910cca03d4208810107a60924440809703060aa437d878b0dce00fc8e2804d065e315c3698c2c809b0bdc19c8acf1822316c06984ed00990ce6623857923c24bd217bcb6516c62d4c5ab938716b50a165ce8d8f0da635aa0c1c24906e504061e9824905560aa4022803f00da025c440878b0dce1b8c17b86fb237a0cbc0808285030615dc5c8432f97862f2c5e68bab17a20f9c2c742f7a55a4e3a142c1010306003c5c88b8b03522aba0c1c7730099040655b8abd09ee2f1a07fcb5d175644b45e840118f2a000401b80bd05861a2c30c861107de4ab408b9327021a046c06080ff08221e2c3c8810100221994373867f03060a1421a82f705bf01243714285842e0a145768c071a06348468b84f91fcd0a1610b93c9050a2b9c5628aeb03ae2f12142c217050a0b7a17bc61f255a44349e5938e85bf300467e8d131a2a0a1e2798fe6850b1294069869b237508a627693a683072df467c86d319d9040630f8611066e0cc412a93cf068d00462088217020200447ae8f3b06f23d6a008c2d505ae004479980491d7d004616b82d503063c8c756804b007e397c0088f2e8307014402180491d763abc0088e5482033de47a283791ee503fe0008037017a0b0c34586190c220fbc9568117264e046c08682f70182067c86280ed0b5202fc20881c5007e011426785250dd103b60cf867f017f162c04a81c6809b3b7476682d51dd900de1f780010bce081c2d485ab0b6202fc1844001800200dc1e282db07de4ab41424037800203b402682f7078a0b7c16d82dd058a0fbc956832d006e3ad41bd8eb8806f4ab419683f7082200dc13881830ff6206407f83791df503fe4ec92cc806f3d6c7b980371df1) (ReplayFast.packedGroup 6 0x184e1f784e48a2b1d3c3a48e248a1f447c5ed450d88362eea085c10b1b2e10ac5ed44e58b7a17bc450904b0dd60da4957410ba26644b45cf40579862015c085828488af1afc191410b945228942de84571b9a15dc2728da5115e0e5445088a3114a22ac82582f9112621443e38ffd0e7a329c332819f095a40643c1816d1b96042c29d84351a6e10146b786b3062233fc12283af05560ac4133806d01261b1c47480c32829139622b878b1b99115e92d8ca70946115c6d2446588ca2342256c51b010d128e2de92bd11e605b40e892f911460be43c88dcb086a21046b783c51a6d042e27d84f31b5e042c6e0445f861e509a1ddccd526ce334a1d9c4e500510b9628993fe845723041aa405b82c2016a02bc5e9050a0eec1d98bad0af2015c6e58c311b4a16ec0c98fed07264d1445188a511560b9437b8dcd05f2182c7418851194e0f5c0db840500da30c41158d2503a207b4061812902da107e086922684571b5c5148a250ace06940d18781083e169c3a085ad0eb61d640b6876713221a4c1158dae883f043491380ab81be448202bcbad066e0fdc6e58c3103263fb445088a519ce224c7418057194e0fbc0558cff0822107c95c839b03fe1bf49cd815d04ba117c23a441f9fda22947418057194e02ac67f8fed11421bac3a1877908220fbc4528e83112628a451291b322be107c332806d02da0ac4109810d049240ca055c3ef032628a45128579072e0a840db816d00fa084c7e8810d1b5e145481940579fda2294741889311460be44508ce7032616ec5138a230af2074c8d381ff02c2015c05581ec88bf0e141f682bb085b2094421441f9fda229474182a122d6064c44988a119ce4ae41cd91b303fe4bb437e870527361954338815d04ba22e4992838487771e441dd423787c20e4c2bc823687772eb46d283310f063732198c393066109e63a58279100e4c2a198c3e10af20ffc19891cc876730c45d68b431add0e2e06781e6868f372c6188bad274a35ba15cc4fb14fd0a161428e1105723834628911f1b7108de11b84030663164433a432d9d0e0a8216fc8e323dd0a163c58de3057238341428c5085731e2415c878f1c1e4d6c70842b98f2a378a14ec16303260f647fc91ff083d0a2e1c583d91e3627742a7842d108d0a1620d8db884a70ae4a1c42378d3a0e4c14e41c783ae1d245e2418fa0e2063a0c4c5890422067c0e3403f828e00fc0a2413b831202240a340e38c9e19441e683cf041a1b6432086b10ca208dc09d810f0312143c251903b116a1ba4071845f0ede19940a1809100860104022867f0776184c198834704a60a1416f8fd9095a0cb211bc783079d04ee328864f027608d411883cd079e1ac4175413b841a08c4119813b046e0edc15442378a1a08dc145839113660e344a1428b93f20e344a6423787663e043128231046608dc33183470ede420c14586568cc727e45028a0d128a20844b34657938a26d44e190eb13651946109864f8db21386087850f09c222d42d791e48c9716140e1915c8c774c74180463984320ec475b462184f6420498441898846062226ec42108461374014418988420624014461f8db200a4366461d8e9e2112306c5db27f117962d686d10ea9062628784de804f15fc94e4017802e009c0c445bf8a42439a197d02525f90b4e808903280cf019c086943c858f16fc7e640b5858e1792008c0b500223cd41698ec0816b3c9c42e8eb2806f00fc01b80b4859b0cbc16646058ba6152209ac3e902690b3616682d98c0a0b6458c46059d920b3c76845e58bca3e422ffd0070fc117c692381ec8bcb3f3c1678fb48baf077430683688607254c18142c78bae3e9c1638fba8baf0b2c95945bf9fc60b2c7dc45b388220ac22d1c3e7159915560c88579030510de0bf81c4811f086404781c4864718d41914155871e453a02ec05d18f231c45f181d70b761d243af815516d21554a20841b25f623dc63b8c731142228c37d858502fe20ec17c860b0162236c753876718ea030c06b869315ca085a19fc3d90ee20cfc7ff4155a3d231cc2dd88cb0f1631f202ec05d17fa074c72e8d051c721e2c67d4057a5720e6c8d9815d22be015c3d187a7104e202c0418853070901763af81f30f4230142aa8e391a1a17244dd89bf07ca017468e843702aa2e1c0bf82010df60da405887ef0b1f0c7c2c3c83d039d10de4df89bb00ba347471c8d0d0b920f940ee87490332056c10086fb0dfa1c1421b88e30faa1f8447a876706d21fbc3f8883d106a073c1e0831f064a1a140588b870736457c8d981611d4e0e1c05680590acb19641fa4437a09620ec73a81cf170e0c7c058c3ad0b0a159202ec5c907ca07743a481990bbe149c2b8870715ba461c679843702d2057c47a88ff064e412c41d9023111a222494883c10d1202c402e86570a7218c41fa456586e60f1401045578d421ebc3e945558aca155c2aa45658aca2fec67b8c6f19da07742c38e5d19f1161e6378e390f1a33ba2b2c5650b0e31c45fe8e3919f61724384878d279244f468245878c662f8c31987090642075c2e4912d086e31f41ec878d18e515562aa8cf48aaf155c21a85659a064a1463d455798de33dc3d08cec8aab34849e18c788283146c10c819f07de4ab405792ba81cb16bc2d480e50a06043c2648045028115161d88f1d038914ee2de8841083a)) (q (ReplayFast.packedGroup 6 0x42c4498e8310a234dc9c2915f080a1994036829109a60914156825d070a0aec41487df056a205c07b8317251603447f544c3950e2a2c6e480591c4112ce0c98057149229346f98df51b4a0e6c02085bd257206a43a492fb11e21bf4382816d114622940b0815d021a0be430588931d063a9c3b391b322be030c064869500da050c2908e0b1bb1019e03380570946094c25944a397ae14345d6406780ce05b402b8bbb1be632d402084a31fd1019e0338057044601945b984b399a20dec65343df83ae1ee2132d3190f9a0992056c3270c5e02b2129c1d304a50b1e261871284a70e4c0c98abb1fe60f7c12941419b92469471140ad8e261dd446b406780ae13fc65a4059832617241d381d70e9227741ec88371066211c424884b02c205741938ce710760be430588931d060e1c1e08ea7230e1d9c8d9915f00b202b438286850ac9015e0a082c70282019c2598bf11862083c02b82850b8a1d243ca8c610aee4a0c61083ad0f16319498f923309f213d40b687e9189112ce0a08c31028212cc3c98c6100ae0a142dc91270ca112ce0a08c310282318c339878b18c90a4614890ec89471a7c45141418966019c0a0879509463722259c7910966019c0a0878b00ae0a1428792bd02d9023e0bd808e8a1f03448f8911f11461eac71244b380ae0a1403385c70282075c3c58515257a4a3c08d816d01ea1e547108e231c3217741f384972342241c48588910f76154485a42978b0e241a0a0c791096605046538dcb0f1639746e641418f2a143c3bb8057050a0a5c0a0816d01a23a9c3f082f9200e228c8f88cd08283143c3bb8141052f19b4710414180ce015c1428141225e0a5c65e938709ea4b7464388a30c160f1474e8c96828333449d4923b120e49dc30593ab0281143e3ca878b0cae388a272c5ff1d4d138607a904b235d019e3ca80668967074c0eb8ca6895f044406083068203034408044439d060a62085c60b05f24f72033c10b00ce1e446e5410b80ce042c163c79118c5042e08580670f161e445ec91331c490a4e7bd8c64838f075c832410b80ce1e44710406780ce071c937878b263e1e746324067838e1d7c03383470f16042a033c1c700ae0a142e28067175a3fb445188a50c16224c741878b1b9a1d0c93e8d372366457c91e866500da329c9978cff052618fc0b68daf04264522033c1c700ae0a1493781a902da1e2c272850f04261d240eb85d9050a17147f688a305f2182c7538767018612bc25984a9112238f471d840b078a1484033844285431b5427041c780ae0a146308bd71b921e2c711903f1b2a071c0a0c3c51ab5015e3ca8057094a01046e440b5a762098a02bc795094a0104630878b1c46015c6ad83c50c81015e252804100ae31843c58e230f22102c05a8cd1033e2a342b591530cfe2a24104805f0b16380c16283d302820a840b6817b1102033c0e28d1d006e0114186866f0dc63b7a05ace210b9215ac33f874f03ae0fa49d4923b120e49dc41e860b078a0f043b38d5b05661a4c16580b526060dac39981c5053e0b1a2b5c20f0ad519fe1d68641a25a36522b5c67b19a1015e252804117ae1e2c7118c610f22102c71080570b9240fc6ca83c51ab619040b6845b9a5e193a02bcbd727223342020c28500ae056402043538d26116a020c041187e0d4c3c18fb318c50d4e1a98b61008230fc632874f0d3a243441c82ff11922fc42b5816d249213cc2ca8c588ad725f44bf84ac86a7010461f91e918c646943c18c64808315ac3c88c630e9216ec33f8bf10aee4a0c610878b075a083c0cf8c65263e48cc344816d09e613ec62c8c4906a6162c8fc808d039201040ba93728d1325f44bf81408cff1e443d08c628ce7077472e456b96c21e2c3c88c6318ca4c7c2b546518f0e319223dd2fb2042193a1ddc51b01ce08343398149038611ea150d2ad20220822143c5970ea20fd40cd84531119056602b83bb0cfe0a841428159083604e45278a4b050d056602b841b050a015c150868b077619fc35982c50d12067c0d381d70b7a292c5278df50e924a0c6be88af11ee228445186fb0e0a20ec17c860b212a07b43b3815b006a030c23d816d0aae0f5c2ca86d71bd62b94279865106e6093c16d830702b24042328c389075e3e5c68586650cde1ba42898dd88aaf0f041df86850aae099223dc6b30a3611ec10690770ca11a2e02b83bb08361a2a339c6b3033e146c23d80e7041a19ca345c5bd119637da344c41b0d110a1e256859502da0a1c6f546898b7a232c3c18df68d0337dc8968d7c8cff015c1dd841b01d632d2339d0910ca319cc3284675a25e37da339c149028a4c143d9467187ce0f646fb466d9c4a44bc66946638012396a1ddc78b00ae0eec0b6911f0b7a22bc45182f90c9e357c3c885151c4a41d41e288608caf447c0758cd487771e4402b82a1257a0eec66a87a11c490eee89783e70775194683782ea8c2744cc1bd8df685431944309805705420a1220fc0790a110a867f688a51d06228c30582f91142412c0eb85bd22660dec1b48df7196a1b5c3c18df522be07b43a4876700da030c349841f02da0a849768d0b05ca3762328c6130a1a015a309c78b0c25193e0eb88408c2717a49378057050a075c2de810b0a1e3fb430988a305f21394320816d226621041e28d5e8c83146c46a802911be084c081810d007d) (q (ReplayFast.packedGroup 6 0x43340bf828d2865028e03080a302ae1e249ad8cad0f362de2051d42500c2036c2c089d50a161e249ad811f00161fb45ea8773176501861ca80610146029a030c0610152029c10887b7195502a69ad80a780c21e2410880a71c72336a053c78900c21dd410880a902fe172c86686fb072a03a48d480a707fd02a61ca80a881d32c7c26f8ae2815301841088789235217243b68c9d218e32b2053ce391092212c07488930fda4fec963857b1985018603084b70152100c1d380a7234a32aa201cbb10cf62dda054c061042a12dc3cf91a5163a0e9c2e5858107c24fbc0c985eb0fca242443884030d3a167c2c8859b015212c46de40a98afe0e9c2ca80a90c2f371430b8db2896f01843c48dd30f362f821b7d2c706de2332258c0d12162056c3b58ea1084a1bec25b812d2379028e1f191eb11da1e8c1ff4061a84a1e243c28061268a1e6c71c8cac80c308549a2800b874e12c41ff83d70ee20fdc00582f70f361a246e380e901a213b4472871f2489002e1d384b107fe0f5c3b885810a2e002c3cd83a709620ffc1eb84050b92172c2c086891b8e02a49f78db50fca1f0c03c82b509e2000c09180a300c21b1a258c3a71092212c91c88931d062c7c07487ed09621bec75088cd02b64a846da44b1874e12c4a16815b13224b1c6da4785a6b61e243c28bb28ee703443b9476d83a617241ff8d271092212c2a782f911261db439c47aba30a2f82053c57f03a64f6c1f186fb1676029a3d3cabf0f362c723d1c15b1096153c750889316f5098e2e48263230e32b23cfc7b717611a263448b1e8f37172c2c0879b19bd1e767fe8caa8f0b48e43c244dfa4720f6c26f4617889a185a3cdd3ef109505061d387090282058c2cf84b10a662394a16478d9ef61bac7d04047821a0c040234775843641b2005c18100151dce23984ed0e3d1dc608d86d90a164b223b6c6fb167607aa3b0c5c905f2182c9da83128ebb1abc3a9c513003a44321abc3f70f2d07361ff838903990d2e106819f0f3223e42c2817f219a0d2c1ab918e8457125411544a18186489a00ec4a1258e10c4289817700391cbe24b872e8697067c10687990695188e3a78ce710761bac1c383c10ea61dfa30fc59f222d185630a86230c3d12ee36b84ba8df300ac029843f0e5a1be43c043178ebe17243a490951d4e073c1e883c102b6030c18f824505660c5a3adc1d70b921d24753835387820d4c3b343b38842108c1d94759833e08347f844898b4e16c424488d88eab156c2b3846b1a491d4e12e82b318191d461b682ea8e671ccc0b6473b8df63a4a399ccf102b11cbe274915082fb05f40054727a0d6366a392c5b122151c7e37d88ac8d1748e4345433385f2182c199928a8ce719cc6e7433f872649040db42fd87b20cfc17e8ffe8deb47c445d8cf10de2228c0ad859f084a182c95b87648de3034467591f08ddf1bec46d46e382ee05f480842798872151a11bcbaf225a2e820dbcfed114a3a0c45086eb19ce15e41f08393032608dc14d83870d3a35ec1c181b702ba09e2235c5a903a211aa36dc20d0fe5137e42483fe86f7137c01440a1a58e0284466428b85160a6c0b1837a85172ecc1458ba4860308cc11a830086f70dec6ba435d8b860d7235bc4250d6d15462a885fc8357162436d412f835604ba36dc523225217f236ad36902ea0ebc04c8881055242e40a3802924951b361d780990fb51b2616590ae8d87176c8f346b7892a131a1fdc8b101c50e466918dd107b20e441fd461f8c3e108c90a80288d4b035c59a468b920e1a9226dc2c105d5133e0cf815b02ea06fc3454045808a1b94267445789e211348a884db216a126c22b46b58a6e142233fc3e125b619fc20046ad872220aa1fdc1d707f51a9e061864688ab1e7c82e819b08aa223a350c6bd0d7e416234fcd630616348a347cb0d225a2c6a346cf7b16211a2e0f5901103a2080a269c4d3157d1a269a28ab28cff211c2cf90308ae70f842b94673a25a3662338d06b16dd15be6e9837f17c10aa6119823105510d761ae856e8a7b499c29e466d8bba45540cc90488ae705942b983448caf02ac26646518d6a1a9a08cc55b0ace0462320c2c903d913160bd84c4877b170c45b83bd051d184e1f9840d255a00a4169440d87e6103408d856704110c261f983088b0f3cec7b182811cc90d1e1a38b768ad71b6c01486c88acb0c9c37745518b52080a28ac05d1a41143e02e8c7a8a1b05ac95544d386fe2c72261cffd15590aee1ec82ba89670dfc6e744a3821e21921a3c37f19550d161c98b38862f0bac4ed83728577073c9aa9094856b176c2bf914309e211343ea887725b20dc2033c0d102d90106020878900cd03de91f82f90f09019e020878f01ee019a0a0c5c9068903de07b8bdb26b62f6207bc0f715222a546e680591c4903de8d293451b95019e02b8bbb00821e241cd819300ae37dc6d28f7b0ce2494c3a786d3120e2424741883507060e1c193878f0cb2182c41e862f00ae36940eb8a4d149237d42e4876707821a1482c880d10a6457a020c067008203dc45788ab10a205044688bda8283019c02080f7115e229474180570c2645ac8ef8dcc81ef05045eb40678082015c5dd8df30c263692020c05700ce1e0c251926f09660e4c0c984c3008222bc20d92b9243223c445088a3114a22ac1a38dcb0dfa057467382f910de) (ReplayFast.packedGroup 6 0x358c0cf819b169608343cc86db021a0784846813f0186039c3f685c701ed066e0028d630066066c6cd83cb006600140cd81d7254e212417c928b0c16211c41d83d9072a09fc713419b83ae4a9c42482f925161fb43058005033642a47138e230baa161417e412f819e04bc0f34617800a28b41a586171b9118ae96088848c3f033c352434981de17441a446178ae200146e787070c2d15ce1a8918e8adf106c69e455788362c7a28fc41b1ae9130e2e890cc89132c6c6e190d71b750e962c2817f258e236c70286fb232d0d1e2bd8db084ff075c2e4874906ea0d1a10ac5850ba60bf20cdc5c9214500ce0cd83f7000a00cc111821500ca155a10ac00507ee00cc111819b00ca2dd2019c033070200145d787b700670e94244821507e6066c0869001115e229444988a305f205c42de857704fe00141fb839508364fec4a58b7f12921bec3c186d709762ec418480c1249a042c133826900822eac3aa851b015617443c080330991122613f800507ee3a8c5ef43a584fe00145c8841b1715066e0cd8381000a09fc5c88abd019e0c3c1ca8b8f0b2219fa0cdc3a5033622bc45088ab20962144261827f072a3ff49c48b6a833709fc0028b91157a066c5ba43a5800a0fdc11383a50aee16f445788a3114a0be4449821507e61e0c36b94250a3e422a1d2c00504fe2f7c5c88abd0f060c3c0678bdd0b920f7c5d7427f874a22bc455885111a209fa1d2c27f000a2ebca02920b07ba38bc5d08907074a0be441e860b170e09143ad83cb17b909fe71c848904fd155e20d8b6e89131e0c10a439f81ce508213fc215284a0e7c2ab88af115621442b7908b115e229444988a305f216f42bb827f07ae00141fb83d927f62ec44a486fb0e0e043436b84bb0082400424482bf0eaa3dc439287808aaf0e7c0028b7517ba2ebc0eb8749254e0f64423883b07820acc25d439fa84a0cdc162839f115e22ac42885570adf4a9c5b745578b7a22bc1f9908b114a224c45182f90aee00141fb82270dae147e23184890c25141e0c084b18ba2419a244c3f3000a0fdc1ec93fb17621bec383804103021d542448780873f001455e8bdd175e0e542e481d70e924a9c1ec884710920dd441d82f90c164a2c1a3d0951d4e461c3b380350e0a155a10ac0051766106c5ef419b861e1fd2054c30f0a3d00163c78e39072a0d1c00282151c5e32aa042c3951c5e0f842e1857111a24d5c47688471092212c2cf874d0e9605a40af8ce70dd60be4449877d03da1ce439e8655018a1c2c1fa808503364d62002c395000a08541a3839f0962170c5c180a9000a08541a3839f035612c45c18211033e162458e8b3703ae1d3c90589070c1a2cfc269c11b040616a428585fc815338bc6de88d101524d5a258c7b71b950e7e1ca800500820d1c10a87770ae61eaa1a3d35b0429098e2b887070a79085671c82150a0e098c1a387890356336a1a3c7891699085671c8507073e0d1c269856f0a0e098c10a83f3021a12c49ae44d38a0e098c269839e8a0f38e43c4839f04c6141c30f81ab287632b230fc39506ea2c7a283c507073d185e1ca904484c738e43c482628c2b034423945eb872a190a131c56f0b12098c66d82110bd603444ea87ec8bd70e7c2e180f71ba5098e2b7839f0e0e170c2b88615195a098c23988ff0186033c06888890bd6323230ac589042227543f6833311ca4fea2f5c7ed0a72145c35991b48adf0e7c2b785078e4250ec5d9439f800a0fdc020839f02da1e2429182f51526021c66a439f9c721e240028041073e0a1466a80d1000a141c0ad81e705f221249538dcc8a0f00140208211033e141c6cb80d10b8e16240e483af1a3e0c441ef8dcc8a0f1e3c19b9424873f16244ea87890422335217ed2a7108e212c6738893073e0f6417e8ff902b64704a1644df87c223440c985ea800b1e3c00244b787fe410c92244b18a461e2455f8b1d234a2d32028c20d00a102061f28080810f11bc04344ab841a1b320d5c20d03550b66316931685ab0b6416b82d4826f04dc8fd402198260082237c4210c29023e1d6808e851f170c147444180ae30fa0bec58502f9100e0c98822852b083c14a431d8afe0c721b8c4e9088106b62bd81ac84eb03f413a418f8afe11ba040c749010102de2bf8370814713a444340618b9202da002c06101b6148c00280a300c238e45708ad91236247402c818f0805001603080db0a460e54002400b87b220fa002c0a300c2172c005819f2586036c273858113aa147428587890dbe056c0bf8005163a2d3458781d710b500160028b33160a12c459640058b922d042bd84ab096e075c3a483d9249e248c4928b0916221a3422684970c564504483890910221bf4382866f0cce0be441e8891106a1af482c92fd000a0f0225bcb1f160212c61f0936c89572c549278b068017018483680a30f4e028c3c4868900165092002c553000a0e1a005c68b00162b02201cabf02ae2ab20c7c06102ae028c06d85cb0a461e24571862b0df61c248668ad6814f3964597812515f9028e03080db0b9616044ea851d284a029c05140e9a19a0d944f940a38b9601842c089d501b61474a12818f0dce047c1fb80a30712141c25540a3814601843c480db0a3a142c3d5857f01d2469430b40e981461e243cd8dd28153034430f40a38146018406d85cb0b02275428e9425014f)))) (q (q (ReplayFast.packedGroup 6 0xfdc08f8225010a00cc6548c99069a085466840858016055c6e792851b31002e66b8ca900163262018c031070200c40198395013a0b14042812f028e0434106819f0f320ebc04c84ab11020aa409f855905ca03c42518028828f04bc04286db03a216a425383d7041a02742ee8005028e19a40a7874f24162434487885107fa0c2c4e089bd1a3a12b44b585270b8634544168d1a829f1b6c0f084a707ae0434106819f0f3200145188a2d1a02423418583fd1096440444994231b61051e7178005146234041858616825f00141ca80850db6074425383d7021a083404e82c504b2026409f81470186139c097874f241644b4483890f140a282441e886f10a20f041fe82cb095a25ac6c58b471b2104be086820d013204fc0cf8799000a28c45168d712536372496084ad01e10276042809d029e0e54097414f8db616a425383d7000a0fdc4f389eb05ca0d2c0a78d5b205a003a097c0051c5e1b6c2d484a707ae28c4516834b1b9240b41e58dce813b0214106810d094e0f5c36d85a903a2001403a812f0ebe0e540f0819f04b2026409f80c301ce0274905912d120e28145048d8b05f221a42e381ef03b2056c871409d8132051c273813f01ce030c0028a31145a28ac5178d711b7621a494d85c7013a07646e48db10ab2112c871846102b6370c0f784970fc21f943f388770dd609cc439916d0ef612e43a5885484b300141ca820d033e1e641fb83b510c60964905912d121233d443d8d8484b300145188a2d1ae223e494d8dc8825f1ddc0cd4085872a04bc19b800507c238bc31e8b1b145628bc3a180851b9e19a46e4412f800a0f841ca868f1c5e0ffc31e88ed1ae22124425859f0e86056c339929b05f2224c6e4928b0b0a174c46c85431b761bec21883470e7101d669493771a7100c6019803100ea04bc3c182fd04b215a445788a51126228c2bb841b27f62c7437d810b0e0e2c54261816c85fb1e0c1994259915e22ac428845e825f22bc45182f902e216f4097825905fa155c10686db201e4da217ecaef094e106c80d42598aae147c88d8540825f22bc45587c710a2228c17c85bd033e14ec1878841083a13cc27d840503a20f5c1c4820b01ea046c097858b1c0101d6019803100ea1e0c12c42ed8e0e11ca12cc2c505d901d61628005153e2a8c03a8b4b056e0964172c6db03c20434106819f0f3212ac440855906750966002807516962a7c36d85a915460b1415b834b1c46170c34f839101ae12b43f6407580ea0cdc002839504b2503c2e18dd103ae0f640544259800a0c3c0678e270b920f7c6e84075800a033c6cd92811c46161403a85d305fa374203ac0051b36389c0058dd0806300cc01882e50f060b9419983f3043a15a445788a51126228c305886f05f2228443b85bd0aee067c1ca841b27f61cf437d862f04b22c5c4948927163a1c1c03a86fd02da10942c2817f08d6236c1058b1501ea13ac88884d90d2a0ce212cc21d07e60cf445788a5112615dc1ca873d0cca4fec37d841b005222ac3e388a305f216f40cf891306ae49340078a331b8a340c2798245075e0aac158826904ce01b404984cf11d21b1c808837305de030c195825886af16f40cf8dc11a6e056467f84f301a209141d7922f0d8d0cf645788a5112615dc9fd86fb083616f40cf858502fe2bdc46d842512261bc46db8cfd0be6158403685091b590cce1f9821d0ad222bc4528893114640a443782f90aee106c9fd86fb067a0ccc580868716390cf619e8d730e0e35ba19ed0d90d0e372a199c0290b7a067c2c2846b04160ccc21a89f51ada1b8c2a388db084a4e746b543338b0a00a45198dc50dc6151c46d8425273a36f2172c8af114640a42b7819b05ca0ccc86c83cb0a3d0cce20d8dcc85cb066c0cf85e70b0a19a42e993e70a3e15041eb8585115e229444988a305f216f42bb819f08364fec51b86fb08d60de446c419b800a0d5a01ec4250de100c60cd8033043a00a41f98569000a18b40188b1b167a00f43c18b48807b0f641ca837502da00f495342bb8b524b0a01ec17f0b0a17240028939033e211c424883b10ee182c0e786cf063e1bec03a918f219a236c2d48b350416442c07a84390e5e2cc2018c78307ee0f44019862d00624a9c01e41239aca2bda01ec00507e608742b4819f145a370c6e783950d5a17242028d010dae00f46dd80d109da048c6e4924d0e0e0ccc4724123875e00a40cf858502fe17cc2628561011614944748fa31dcd00f62e48395000a1acc1728db109e2113401e8dc9249a1c1c47188e510ee0be430587650b3e166c0f6812309ad00f62bd858502fe17cc2e888db00da150c37d842527f6410423b4031806618b41f9821d0ad2211c424884b10760be4305889310ce12240eb928b072a0e941d7824504da0cdc00283d905763e7470d8e130dae1acc7eb82e51faa00c470286830af613c4226833d007a11da1d2c1d7251600141d285711cf63484709942321da381433286d7097b1acc25e43a583ae4a2c19b8033000a19fc1d28e208cff0f640eb928b04fd0e9669083a51c2512264258867112600140cf8dc31b9e0e549268dc902fe122468085f30ac201b46d8857b09e2113439c84770df6190e2128af6891321343e2884b1126212417c80050622508c6d892c71b761224362928a8c5b1e0ca12419b806600146e88aa3153e) (q (ReplayFast.packedGroup 6 0x16606a814100b2326466c912d1951016602c88f30b5207840a3829500ae053c33981530b4635c20a9c5c902d6098a0a7cdd1069a366a0a3ca2d153e44b45024141800a35fc09ecdfb225a369a06ac795079d02b61f7898f02364b52042c0051b5244b46c0406fa25a32ea02cc23717bd00ce2e4836680630e3c94d400b8b924daa002ce3900161e0c002400b87ee00c41e84005800a002c1d386f7006646a2002c005001600cc42b8cd8806701bc019878300b222bc4558851114a3a0c44988a305f222842de85d900660cdc018800b074e069c20d829b036e409c8af8d3d02b6010403684c1080a36d4187831d163e1664086906503da12843f6405980661e0c002875f066e002c1d381a7032602b48d2837f07b24a9c41b8041096e211c425815b19ce224c74184c107060e1c9c2915f1c0e0c9c429866b058d00ce01980d5033500ce02c80330016069c09e8085008104f600580050e4212ca042c6d700160e9c0d3800507ee04f41ec8837096e056c37d8084827b0fdc002800b034e1b5c0a0813d1b9d05061f9855b0aba4f443c0413d8b9200145188a2d0dae0fdc00581a707e604bc1d3813d1a4a159c0d287810b4e1d042d693ef10961f9447d938927ba1d9c58d8dbb0d26146c32b413d8b920fcc00583a7034e00141fb85a903a216c49f7878110961f9447d8755080a07b437d845880b300c400580051a7227944f48059001d00ce0058005006602b626f8dd080df0adc018c031083602b4037412f83460784692406f80de00c2056c75f0062002c2bf83a7053a064c1bf92a707b212dc423884b19ce224c7418383070e33a4056915e80df002c2bf83a7053a064c95383d9108e212c67388931d060e1c1178ce922be0974140866500da01bc07b800b000a26fc02c8d2081ef0914156406f801600146cc8a0700b100ce00591a5000a389c54e8aa100b100c6019878300660b14005857f074e069c002819304a601bc457829b2572486491688a1114a22ac0ad815d02c21bec0208ce711263a0c2018851045e33a48af866500da03dc06a8997080a0a44018850e81ab002c0d383a7032648b402092b90df60a6c0ad800507ee035207bc00b034e00141fb835901ab1b5c042406f8016094c0c980051b9e28b45188ca902820fcc6b8806f0016069c390804107e600141fb86d7010a056c0c081790a6640440e8830704160afc7b8408587e60214692855d0ace06c446c40858b5216c49e288d880df002c0d38721008217242bf83a70df61c5c38e93fb254a15ac472869305f2182c3b2859f0e8207b43c080c30e5a0b043a840338066002c0c9806f24320cfc1e58d7480df002c0028dd1073a0f2c6b84033858a002c2bf83a7034e064c01988af05364ae419f88a1114a22ac0ae816119ce224c7418851045e4e148af866500da0a2c51c840505223414018c245055a09741c2808310521f7c01890848067002c0028dcf268a3742018c8af11460be42de800b025201bc0ea81ec8017002c20d80310f0603da018c00b115e228482580310f3a3ff40978033010a002c45788a51126228c30582f90aee00c463f839527f64f7406a86fb0986328a097c033027a002c2bb88af114a224c0978085075e09148d5866519d104f600588af1142412c7fe812f01ee002c45788a51126228c43785bd006200cc638817118fe15dca1190ed1942199436b8109097a148404d8493194a328c374842509d645a2097c00b0836002c45788a120963ff4097800b115e22ac428803115b2117c63f412f801622bc450904b1ffa0b14018800507ee089407b8777010a0cdc00588af114a224c2de857700662b640978c71075e09141ca93fb0e7a3cac37d86650c5e0ac411e806d013e1fe436b8783194222747ba8cab0c0649342848643194d04be489800a81ef0e54018800b115e22ac42891a907fd035645788a51126228c30582f927ba49340ac4085801622bc450904b1ffa00c400588af115621441ca83ff23520d643c18084815315ac1834085801600c420d84351955002e71c800b006200143db8ca8801738e4002803100161e0c66c400b9c72002c0428031006600141fb8cd915be335c1ca812f1952075c1ec80a918f20ebc4ee8847109220ec17c860b062d02a60028031072a0dd466889ab134e26a44d280330616322436b813d028e06340ce80a9198a1d241ca83d903ae20cc19283270b9203dc4ee80c901aa211c4248ce71076182c1c383c1230e1d9c130825f0d0a0d3a09ec033000a00c41ca837519a205fc2c283d90e92075c2e4809b197e508c33788e311ca10ec41d860b0df60f043b388db15ee0acc34990711cfe04f4374414780660014018839506ea33440bf83d913ba211c424884b10760be430588930eb6508c1b0825b197d04be0188005072a335c2e4808515be33644d489a5001600cc65481d70e920f641ba83fd19a2211c424858502fe339c41d860b039e0f048c38767064e1a1437d870511b6433466285a50dae1b2c66586c30aa639341c3865b02a5002e71c800a81e3026c248400b800a00c400540a981ce146c0be909a810b38e4042409d8d660baa042c0850062001465481d7066e00c40028033072a0f6404e8cd70cd233442e180a90796322204ec3d9072a075c2e492a7015203dc423884901a220ec17c860b04fd021671c80050062) (ReplayFast.packedGroup 6 0x39c7d084e102850a760fd822f06660a742c085cd028e327a14ec1fb045e0ccc2c085cd132909f628b827d0dba1372117c2290e861c1c09281650d222faa114cc43243632e20fdcb5917822efc0e6d06b16e106265e083eb06750356032822f195e32d4658874301a904b69d588750451049e41e860b0d920f02001c0050f121e543c78127025a000c0ab818903f62fda0c4c78f0f2a1e24093812d000616244ea81890a3a17d40fd8157000a2fbc0e68bed0b8a15ec14e8be702fe50cc866429d8e864e3435141898b12001406d85fd0b52073419c818922a6056c1eb8125069e30820e6c157000a0dac5f840038b1227540028c6b18aa000c273851d0a46142c6268c5d089a07345fa81fb86720f3a0e6c00515a20f8c0fd93e5108e06340e64003800a0a745fa82f500050a762c485fd0b6a001406d8c6306720624612815b20a1000e002800318d504b609380050f121e543c7835706b226244c58b67053a0bdc2e2812d0a3a148c37086e50dce313c56980791cde39c473686990d2a199c36088cf20ba1bf43a2913f248904b61ab800516ce0e9c0ab8bf701b63194383812d228e2b4a096c34d0e460d947ad8e67025a3dba14ec00502ae2fdc28b851101b631943839147000a2d9c1d38ad3053a0d341e783651ccd0d663c787950f12049c1ab835906f21474291850b0bea0d8442b800516be00145ae85c516b62aac1e78b5704b60f74905836712121bec4338ea1268e01ec1b18181036e2d421bcc0db06c3215c1b0436b87c240b21acc3570a2e036c1ac8361800a2d8438a8b5686af0014635885716c90d3e816936d05090d367bf8f67025a39ca170c70910fa171493240d581aa0caa093c0050f121e3c2fd834d043608440018bf7186e19741704003a6b6000a092c5710e0e170429e4003800a2fd45688c350f96230c092812700050d362fb85f9000a1e243ca834d06ae0d6461b83a7000a0f641a7848c86b300143a1828b23710d5e1a683a70f1e1e240028c6b1c5e137a1a6c78f0f120d321a9c74321121824195434f912649349f78c64869b00145b2935b16cd0d1e61d82bd18710cfe2498ddc83eb05940fa433da3421d0c483890d0c160bfc195844122aa32d219dcbc1177e40b45dd43398b1206241b187da86670104220432b8b8248a2193c66f064e0ea45da43279bb2377c6ee83178b821c1c2b890c8861715c412942fd8c1e186435c42b7856e13d42758dd685bf0b7c4c042e387362ef216fc00514a50b1e210842306f5006e00d9220856f376c2748dec855316a48f1429d96ce01e4627429b87362f0214bc05d180d0a566f28df3084e376a145c28b07b20f8461b428b98520f9c622427f87ba46e2139c07317cd098e56580f918790986383844084bf097c6f483db1b7d097e1f183e91b41096e1b6836b224509667bd8caa848f030426384cd0096111c308824684ab033c27242538e86122a012c02527ad08f60328c9e846f00142e385c91bcd08be0328cb8844b4c4c6584215842a0e6463942158e86451465a41f58b864f4c445847f0fb223ec0f7859f245107660eb85c91ef60f9c48382f9107a182c1a981ee83ab149c14786b70b4106de87f8679232106c67bd83e7052d037e2c480de834336943838da88337001465c8c9f24a21d5a0c3c0051972327c2d18cb482f300146fe8b2b1b5618546f441718ed616042e582e281bf067c887405f800a2b6c0688cb08017017c3c8800b058a0f4a02fc05f0015035680f82bc80fb001406780d71645017e16283cc80b3037c47c819d034202aa013c17d0ea5005602f820880170164005807d002a009c965906b0f264e446b9402780b2002c06a801580fa016400580151b36009c3c98d9c804f074c3df80570b02172c8e88d74802b0164005807d002a058c1d193d5004d005600a879303ea374a0a7c7431d420c4c37d90a680fb0164005807d032200149fe80d582c6053a03ec00b00b200146c181f51b5501d615f863b060d002e03e807501aa01f402c83c927aa1ca40b8800b0ce505c63938d98829f074c0a98c6d0fc2437a06ac07d000a35fc02c81d301aa016403e80051bf62ef40b88d7f0b0a0e3c2e9875f000a294452a813903a6054c636904f04aa16442cd874b11c61f8443686bb21be43740ad814f0e6e150c2bd866510aa10946ed92c71bca12d427386b10dd105c60028df920d637ea03ec78f00f9054e1f5854c829f31b416f4141a096441203ec0590f2a01f40028d8120d6360a042c66f087501f60a0807d010905060028dfd0c6636aa09ec2a31bcd01f61f5800a80b305043c8814100b2001403e8d7f000a360c09e8d7d000a409c3ea86eb02a504f62c080050b9e053a03ec1410f1e001409e407780ee2ba403e8b2080ef01e403b8d06828301640a0879502e236646cd87430b92280c5038d7103ae0f9c7bd8907107a182c0e783c10eae1d9c19386350d0a3dec484883507ce064c1cd86d3070e4c0c32c827b086505c602c81410f2a05c43398e2682e340fc2e4857f0746493c6e841539ef6359a0a0c059000a05046fc8d7f207e37ea0a0c1a7000a0edc0a08041030e4e0c391816507363c820a0c0050b9616040a08085207e053e6b381479ef64fbc4844141800a360c6fe838d02c61c2492c405980b21e4402c878f028103568548df280eb358c69c81d700e9))) (q (ReplayFast.packedGroup 6 0x463c1d78d0b2846376428e80952022154205ac32b11fe23ec444889327a6056c06f8389249901063ca804117d61e2462280b50ebe2d6411780e6816b1e543af83cf00821e543c48c4517d60a742e590cd0df6035405a8c3a81ab1e540208beb0f12311417a8c29118603d44e78262808317a40208789001501063c480db0f2a03540d3875f197608bc02085cb04fa172c2c0879506de0cfc3ee8c730f2a1d7c1e8824503b1036e06a800300da069c0e987bf008215fc2e4819106b1035606d875f0f2a000c0a08b711976026c978821b02e203520a0c0db0f2a0bd40bc40db8f2a1d7c0018141034e087c0c38cbb045e01042c085cb19ba036c4ea851d0dce096c14680a503370d8c8c841878afe069c2e4806d03a606443df92370082056c2c085cb01b61dac24c89d5090105063ca875f02822dc465d81870f52066a0a0c7950282074c8358b2b1b560d4c6f441418f2a000c2e685170b92197c0ed833b01b6087c0df90cd06261bec47a803302810cee32f85cd0a2e0cec19e8df686771c1c019833b1b550d6691b815b1a763a821a9cd4b251503a60cf82110b9603a219dc5710a4e17248c3847311ea030c8119047067505c610d92f10136172c325817080eb0c0403a802a869f32d40028bf0869b2c4c0028ac8868f2b6c0028ac2867f32bc0028bec82e316242e5817f093205c219dc7490a4e1704383832b21d246b447f43398bba1c3a03fc07f1ecd01960328b70864f3dec5d342f7835e3992170c38f17cd0b4e1c78c24857b0f9c5d342a397620fa45bb429b96b2311460c8073185108de0398b64844b352c32742158bfe193a0e6d2ad05a506de2e180b882f307345e040b98172433a05bc00507ee0bdc7178c2c804f313c7178c2a800f00145698e2f1591000e00187890f2a1e3c2f48027016e001c622800b046e2f0410a83331aae37a459580d11782172c2f4800b04b616046fe8dab03b605e43b987610df637c43eb8ea1268e056c1b181812462344497b81b6842b1e3c3c48795120a37f2003c0270f2a1e3c0038237079d001e14d878f0f2a1e2400180b7042a0894003802704a7172c2c08d570546051c2bf85cb0b02172458980d107364fbc12942a3828e368214dc78f0f2a1e2400180b7042a08940038027176e355c55a80d10e861d8448391a1174e0f5c6ab8ab50ee61dc45dc40078e8601040038125065614740b288ff176e2ed444482bc844b000c3ca878f0f1202dc10a82251852172c2c0814716b108963a1800706661474195901f068d085601380030f121e543c785e91886002c11b8bbf044a0ccc2e58214846f084419c4225816e1e3c3ca8003188608dc6f380271b52310c5df81650257075c3a7852706ba07ac6ee87e10d86404c6f740b7804e000c3c487950f1e2e0c05b8dfd188a2f044828333178217342f48c4500160dbc6ef8d57165601e46fe80bd9b56075c0ed85810b922f0414d93ef21a223ec05e40b7804e1e3c3c487951706145c00185e9016e001c112812b0015094e0a787e5276904ae1b785c90a2e16046ab85cd049615fc1cd93ef028e053c3f28b131b3e056c1b1807903ce3a540958e8a84971e345d3422580061e543c787890a2e009c5c180b7000e16045ac85cd028e30a2003c743066615c438385c1024a0cac12988ff11f6199444488930a724934212838909260c9c1128165176a001c5c042258cca10942498c39000e2ffa05bcb830b9a2efc05b8333042b16040eac1471b5102de2ee80b68313310c2e181650bba0f446d486b30e9e075c0f580b98fca1f6423f81d4816f310c5df851703260e6c2939027077a1f543d88425016e23bc8d9866508ce0cfa013c0030f121e543c785e9004e062410a8dfd188a32ec6f4800b0b92074c17a8b2b01724a2c6f887e50fb211fc48082251bee05fc0ed8312844b1c1ca049413084a14146ef4215831217a412582150b9608945f5800b04fb096c0ec42258b96162411290cd02fe1bec1b281cb031a09f2112c5e90016306461d8709016b171405a4215849617a41a9834f17d632c420b8cb50b921d5c09288ff02b62224a048215084a19dc112429d8e860d34220424b988632e46f381d305ea0a8c5944189831237f46228cbb1782241419985810b963c320c4c5e9045206242e5829d04b60b840eccbeb0e860f4464f819b04960762170c229031217a414e8e3f0b96096c3a183d107d64684019890d0df60bfc750928d02b607645d3429d801630645ac82e118750626199822f03122dc2114cbbf197208a4073cab90665009e00187890f2a1e3c2f485cd01ce009c6fe8c451976002c19d8df7219a1bec14e433b8e0e0a761008daa804f1e3c3ca87890006039c2c492f10b9a0cec14e8743004e43340bf836f0df60d941b681cb031a09f45f58caf0b9215ec67986650cde0ac4639427da1820fac0198c28804f17a43c787950f12000c13e80e725e20cec14e800b07aa30644b88beb0d66009c61c857b06af0fac9de433b81ce145c2f4833b06a60d3c5f58417196a17243ab8571024a094c47f88fb02b622244498539249a085421283890cee001c657435380163064220838f06a50d3e1a7906b08810d3e3a1834d865631b447a433ba5e20a7665c8b2903f736a48ee88c313a637ba073c51703f60a746fe8c451976241419980db043e31146fe83d11b56) (q (ReplayFast.packedGroup 6 0x61c6cf4077a5f6228c30585bb0e921b3c19586fb066601dc4b88b591596184c9768181030e30e203bc5bb0e9205b434992fb1146182c36786fb114a3a0c44982f9114220ec2bb81d703d607b40ad80c301b2184c03b8ab5035212c45db4077a366457c332807681b308c411a82ea80ef01b420680290c26093c0c3805300ee10fc1568ae505d609a4298823e80eb1e2c00182110272369c62081d70b9200d45de8a5714a60fcc09787bf1be603a437d80d9021a10f40ad8075048a1b5c25d830905ba0b0415f826704d2022437c40f187e6160c46c85a70b521b5c6a44075977a064c52b812f1a1a44546ed8583030e236403a85a9034a349206cc003177a310452983f3164e089c309840d030203646f640e99a82461a06cc003030e376c8a182b50fae03d417c805f840e08242ae846a806b036401a800517d23ecc02f40d9806a505c02f40c9855e055a02fc00500be000c735405f80062fca01ac12b034e03642dd85d904221e2c09c805f023e0cdc97d88a111460be40788beb193e23dca208ea7212a1d2438281fb006a05b46588695019212a4074852b02de1f243e790690ffe207411682430632391416d8e4081e3036497d88a51126228c17c88a1209604ac2bb85bb0bb2017c3c580030f4230a40e981eb033245d40ad83d70232165c3a0888d27ee112c2ad80f082331e2c02f80d902561e8461481d325f62284825917507ae228c17c85bb03d6056c45288930aee000c83a81a10b0a0d049fb856301e3046402e942321da03c46cf412b81b208443c5813900be000c0ec822317d62dc464f92fb1142228c452887705f23a0c75380c322be01b40a4813f01ea0444659839f0a4232c43978cae81b3017c08f82110f160cdc0018cb71b4e31040ec87490b92069c100836907ca1c1c3f785d705f220f430580d91d4e42540e78767019200d4132405f8f16094c97d88a11146412c17c826100be327c5898c290332074c9698c81251603d4095846d1b41017e97d88a30c160be4450904b0b761b3c1b48beb03f6017c75342618f16094c97d88a51d06228c17c88a1209616ec1308ba7193e2c4c61491af22be074c8654261a5f6229474188a30c160be43a4832b06661e845f58adb16e23a9c8a1805f06de0cfa129c0030f1632dc6d38c41164e074c129820106d21bec38387ef1be60be40bf85852516236c6f242538f1608440018c410b92369c3a481d3164e294452a8bbd05c608041f283690bae1bf43f787f105f2182c449883525161d9c8d991610d0a1964191424b8b2616441d3840510963a0c423883b000a0f6415284f70bd6457c1df802f0c5e3462117c5131bb908a63a4836907ca175c3f782b30cc5087e03c86b50c89086e29092c481a74bec451886f0b761a6c06984f9213205b2108c78b289107ee37d84c3082d03c633280f083b307cc27f41d5a0ea06ae37d87070355070e0ad817f15ba015a0dfcb1d019e17c204dc58b2552026c04686a9015506f60ad817f114e180402b41b182b605fc26880568357130c02b419b8b9229ec97d41898df61c1c283805682f301e40bc41878b0609e20bcc4fb035905d6a20805682e3074c1f287ac82db22fc97d414f83ae48720a3d2fb1146182c17c88a1107617241e281d711ee1d2475390950df61d9c03fc2d102b60b5c1e18411063e0dcc20884131eb60bdc14f807e828340840e3413d85062f345d5847b179d04de97d88f709f601e445288671d0606b2000c2ef000104ae1b48da281d31d240eb884481cf0e5c9f640df8e861d3c61a40db884e0594197828e81ab31740028dee817b32e40028bf4816b46a432f40a58c66309a04ac1370c9101866a58060804f001401340679ef637a2020c74f0781000e02080050f121e3c0018c35000a1edc6354003800601040028789072a019c5b38c3706ea1e6c6324067a6b60102001c067008200143c4879505161e3c1e780030bc21624074819f27ce06ac0028395012a30dc1ba8c64812b067c1088005234240b4487897d02da2144a0d8c03075e024c045885f01bd019e0208789000a0e549ad8bf719c230da020c79500821e3c3c48dfd00ce02543ca85cb0b0207545df4095812a1e54020878f00ce1e246fe8333014a379c6d48bbf188605942e1812a814b1e54020806706661e243c78dfd0a2e17340c48bbe812b01043c7879500ce1e241148dfc80cf1e5402087890f1e17a4621800b00ce03a45c18de71bea36a40eb8dfd1b521d3c0cf82110b123dec483860d09a637ba033c79500821e3c65c82f51652019c3ca80410f1e310c65c82f51652074c3c4813d1bf9019e3c487950f1e07ec6fe40418f2a019c3c4804116b202542e585811852051c622409598523114130925280831e543af83cf00ce1e543c48c450e86010407480b50881019e02080670f121e54001806d012a172c05e879500821e24033875f07a202546ab80a504a6092a052c5e90f12002c2e580030f2a01b41b780a5048a02f41b780030b96160466e80a50b921e54036824b0afe0e6c0de814f0cca066a04ac1db06660cac47a88ff0dd622243f183271781019e2f4878900161e5400180e90bd2002c0ed80b51b4a075c5c18285149e292c6fb85890b923dec0d88907063e0be404a815b038605d40f7934f00cd02566fb8da51ef624244498a4f1496067c108858901be) (ReplayFast.packedGroup 6 0x228c17c860b275601fc3278c5713a24bb402b836f189d01fe2dd87490af250bc451860b0ece228441d80710df60b1456981d7241e01fc05d414d8e922d9c56081d7178a3f9c5e884f30b2a2f520a1c3dd057904be0eb819a8123084c46f810d0cc211bc819803f0122092437385b282571b6425786ca801316ec7f68009030903562b680d482470014634412196c6234c5f9411d9722234c64441199bfa03de0028c6a81e30cc45b240e9a0f6382206cc4e7246503560b280ba819b0f146d540cb9ab206ac47b40c7800a06545fb40bba02a50ba054c7a1191900be2bb80710df600bc0d0409d833e2be2049c19f13e5020e0028be921562d5a03dd14d001d01d62b6931480e316ec1ad40478b521574023405382b2075c08e403b98c631541b78c4c806b41dc1b18862805f05fc2c28af711b610943788da080331e2c0018019006a00bc01ccdf9000a319a017c019006a1e2c05e94170aee006401a878b017a310c8ed8da88033000c00c8005005e319c00c8005005e00e40018c3280730064002802f00060fcc1088c110076129c567821d18b6260c4c083d9072a27741ba884910963184305886702fe00e4602831100f6312c9638c5328161bec0c380f11f7e15cc8084039834e0cdc1368245075e3e7478f803902e6181c11d403b800a2d8c1d3857f07b22774423884b19ce224c741916119d2457c12e82810cca01b407b8c04805f0064002878b066e00ec61a800507e600bc10e84a701aa2b442798d47249100be2bb800516ca0e9c1ec81930e620d1425b83ff108e212c67388931d060e0c674915f0dda0c94317802f11b900ee00c8577000a1e2c97d88a1114a22ac43b889310a200ec0298071048230c2038c21d07e6129c0028c2f069a05fc2c2819f0aee00149fd83950df6101486688db062216a46168bfd0416125c2b080f5275a30aa01dd2fb1156214400c8005042200ec605801925f622ac428803b114a3a0c44988a119ce0014038917f16ad01c600c8577000a0cdc5ab839323663fd4407819322be1014332806d005e0a445fe8245055a09741c28083029a400a029d2fb1156214401dd2a700331e2c00c80031bf2369c620803b1be61c1c247878b0032000c01d8df3042231042b88da703ae37e4383835f02be05a41f98075094e2c9c10e8ded0b92294452a81ed018a15c438385270bb61d249148cf311ea23fc47d88890a7218c42b2807080771e2c00c800307e637e403a84a7164e08746f6819f1b4e1d2462081d70b9200ec6f2928b01a21f9c23988730df6048a01dc17f0b0a000c2e892c711b6150c6ed86fb06ca10942bd84f1089a1d940e588ff00da21ac23b40198f16084409c83f30bb215dc00c8c431b5216f40eb803b033e087425380d5165213cc2f688a11146229417c889310ce07ac0f6928b02b6030c6f380531bea02a40cf8a5b14be15dc39a90f70e7219946878389048a0aac1588267012623a4177809c8153310c0af85270a6e1bfc3858c4301960314061886710ee075c52c8a5b14ba297c09c83f300e2166c3a0828727ee194c228872b0ca2135c07a8121041611dc11782a880e320ec422849b08aa204c11683c307820df405d888e80a716142e892c711b6150c6ee8365084a11342af403b8f1600646d48c4303ae296c0018bbf0736064c029833300764ae4478822716521bec0ad861325da061c6ee4053916e1ff408e403b8f16043400c8bbf03260e6c6218da903ae16f452c8a5d0bb20cdc29a8fed257223c445088a3114a1bec0ad815d02c20be44498e8301e207b48d9915f1bba030c317806d00e20c740a185290e26146c46b88c71bcd006600c821d00520fcc253819f0b7615dc2ec878b042204e4a1788a11146229443b82f910de40a4305889300a6284450a8c29069a368c0548da50342149c29c93d324521d8c31b803b02b6057c2cf859b0e8a1d1c94581ed018a43dc39a845519f623142b082d909aa367a054c78b142630a403b86fb06da1c743b187650d26167c3a081ed27ee030c26d872c80ef05fc2c28af711b610949ce8da080a715dca1788a30c1621bc450887710760fcc00c84a7043a067c2dd878b042204e43a486cf245205b437d86fd0e0a1a4c03b897308822b2c4b78c3d0b0a05fc8668af709e6236c2d385a9084a30ec9fb820b27161a5425480f525e6033406384d700a6114422981df07e901de2dd860b0d9e1bec3a482f907e6129c0eb90951d4e1ccc0ad80c30b0a2bdc1a0846b27ee014e06c821d0052067c1f98ae526fa442c127843f05d60b0497f40198f16084409c85bb0aee50bc03b88a1114622940868ce710760be430588931d0603a43a486cf245205b437d83330d261e2c108813907e604341808003025e014c5ac819322be46cc0ff806d0cca056c0788c39222a2ffc12282b109760d4416e85310031014e3a4830103ae4254753815b01862b9429880a905d60dcc15f838907721cf4332801900da02248af894e8033006402940a98602094416d80a880a7091415682eb04ce0bc415f83b30055006600c824f00a60bac1b9843f05820ee43148269055903a60f98777174e3fd41cd819322be46cc0ff86fb034201b4332815b01e2367c88a8cfb01ee09741c3838507da10b40414077a5f622944498003044e01dc5d38a13162630a44828ff50c264bb419986fb0302))))) (q (q (q (ReplayFast.packedGroup 6 0x4bc3a18019000600846198ca927aa468401989070356182c93e8dba80430004038812f04320eb41e28743000602344c0898317e607741f493a9120e20f4305804127560cac1598c5300ae06ac2c2937100b21d8c01082d4811b0f9c0e18acd234200cc31c8057120e1bec2c780b080e30f140008003025e01c408e8d3880e304bc000800300e2020e619906b195101c608f83f700060f9c0388b6317e64ea40c881dd0da60e6c484890d260620d417f83870c4207f2038c67b00bf075c2e4800307ce1d0c5ba91a10736241c09393028093075c2e483e70e863dec48382f9107a182c9458ea700821d5c3b380c520a900560cf801522a500264c1800514ad000600c80010012031c00c8049001203346d58019009200040048cad00be34f461b81d325f6066c0de88a5163e224c83d86391b6a508c682405f801200040248019176632b402f83f70191017e00480190002012465692fb11460be40c885bb019a36ac0468d3d163e30dc0e992d3021607b407a8dbf0186146c09e400980020124004800517d20f8c9b3400980020124004805f20d6032a02fcc7f078a327a004c00900020124162805f07a21d0c2dd906b02da41d434d81ab1859017e3a18c9f0b7605b483a869b0356328a004c0490002020c00480010092006402f8071193e2e9c58981910af230a48d381d3220e03d407c8cf104be273c6d14071878a02745798c7f1716074c0c8857919e2469c69980f501f2273c69a405f8092000400482c507a2017c3a1847100ae034c2bc8fed00e2228c452810b10ce3a0c6728ad919460dbc2e881791941034e5598b6f03a6066a004c0490012032c024800100120b141e887430b762fa45ab8191113215e48fb816d1142015c34d8c2d11aa146c1b78c2f185613bc67184131c7900260008049000600240698145844608f2069c7430b760f1463f8b8b139627249b392fb02da41d437e870503220f5c45088a325a604ac37582f91a6a46fc45380fd01f61afc341815d02c20fd2004c04900021d0c2dd82c507a219c42bc8fed00e22284451904b0dd60be4305810b215e18d40048ca3143a286c88391af114e1bf48df83d702ba058413a812b1b6d00267f688a302160be481485bb0c1642bc349800900ae1a5c3a1857900e218d445086eb2096047c28d836f11aa034c0e991af03da03d4061813d88260512069c7430af201c42dd89971326328465286fd237e18fc27786bf20ba104c40d831b1ec1032e614809d878a302a02fcbe919ca2d5a004d09d00fe328a000c0010092006402f80010032012404e8bb300122c7c0668dab1a7a083c1d68c37012637340cd87070b3e41d204ec049003200040048b1f00be02360248019019a36ac69e8c37019e07d497d80d30336015c4528dbf0b3e219c74185d106de41d40bc8db48013000402480190012017e0028c368013000400c8049019a02446d54001a6b601ec0468001041e0272000c3c5011a1d0c02485bb025e00046058b5715924bec83a816d0d36229461688671d060dbc2e8817918550006024812f078a02343a185bb019615e47f680711142228c45286eb0c16224c74190af0c6a00044e589c915e61bf48df829925da46cc341930f0caa225a000cfed11421bac1f791bf0d76118c23784131fda228c17c87430af201c437d83ef0b76017c00481cd03020002065c049078a04bc1f7874300062acc4a4894b1716034c09e90750153062420981cc811b02a43a1804901960234614802f1625032e238805681531d0c024812f034241d2047c68314222854252859506461afc6d1408d8006089c2dd8ba7142a28446d28c2907a22c4c0c581651fda0b1438188bb1142228c4528da110ee0be4814860b1d061acc88981e7051e42bc0e880c3084a132c28085131b46367c10f92ef08ad01fe0b2828f03ce10943534049809201ee00c80030f2d012603f8019078a012403d8219011a305457f81d719e2032a046c20f04320f143a485bb224e2f9456a81d719e20754642404980fe0f1400c807b028e02a41d683c50e9216ec0478577036207147bd8907121a182c41c8d77065617b437d81ab00ae07dc4f98af726ca0234242819d1c5a085c05890370c3609ac024408f875a0f143a485bb011e15dc0d8863920f6085c0ab866f19e60c2c37d81ab00ae02c44f98af7033a11120abcc0f0f4a320a0a3c07b075a024c0ba407b80fe0f1400c807b028e2e542178c8c828f16ec8938b6b22662f9203dc07f078a006493c8c15172a075c2bc80d51fda01ec05d8057114a056c4338e83025e2bfc6788d5906de17442438d52825f0f14048c3ef012101fe16283d100fe006493c81470432083c3d0812e80230b1416193d70021051e93c85bb0032051c0ab8229025d055e0a3840b00fe0eb4162819f015e43141048037023600a400f817b110201140e2800100860b3436e82fd0605051e205927900fe0b143a485bb0032000c95e81b10c7241ec02e812b0452330c0a3866f117904be5fb812f15c5007e16281cd003e08c423186dd059901162d785a902f6055c02281c4806f067c01b8e2b0389055e2d785a9033e05ec0e2803722dd01fe162807f07a1051e66184ef199d01fe93c801900fe055c0a3842f17ed055e00c927900fe1e845bc414d849a37c203fd44924f2006416283ef012216ec0a68579285e) (ReplayFast.packedGroup 6 0x7c1e2802318ce003c5a480cf1b9e2a6c54c80191c4e0fbc0e6801307ce3d7475c830d1c5606e46908f0b1cd20eac0d78f6a8047000c00f800118ce373c0eb83c5001e0064713809119ae0fa40118409043204ac5ee8e1b026a2bd402b87ef05f220f40e380411c260dbc702857d089a19b42c686411c91008e00f80010006373c00c8e27078a024466b83e918ce075c3a7800f0bba2a6c54c804317ba0eb401d8e050af6008c0cc91550bae386c3f787f1089a0be401e888e8087007c00080031b9e006471383c50122335c1f48c6703ae003c09a8af500ae1fbc17c883d038e010470988d506de386c702844d0afa19b401ec58d0c8238d201dc09b0b7d007e0008019003e03dc00c801f000200ec66d8dfd078a374c0078c6b0b7a00f41128b4c807b006400f80010076336c6fe8c6b1ba60f142bb803d17c20864011819907ca387c0a5818302b613bc074403d8002006400f8dfd0aee047c01d8cdb18d616f46e981d7078a003c5538aa50322483402b803d008610240958e1f00aa385c1b78e0909de45cc0da882f114a03ec07e8e8300b6011440d831a808716f46e981d706d20f943f787f10aaa0be474184e703da457c0619268807b104c00c801f000200ec66d8dd307360f947ad84071eb900ee00f80010032046400f800100320f146e9800f18d616f40978b4d0c9e0be445185770bda4e7c2798e170b2a387a00fc01f000a0fdc00080df186a00ec05e81dd02a500ee00f8005000230d401e920b12122434449883900862b447f7915723e200ea021c001130e261401a82e5189a508c603401f8002007c021925b1971010e00f8001078a003c0218049186a2b445fa83e9224e45dc46185b918ba03d44e78c54809316f402481d3225e06fa024c5bd19560084570404380020f1400f803d000608640218c3517ea15dc9d48909121a224c41c82ff0046317494893bf01ea3154881851b189a1b54a1182968087007c2de925b007a08641d683c5000226b44d78cab0e9e15dc0118ccd07ce48cc27784eb1982026c663401f8002012401e819f00020f14947820f075a0fbc94b808d001e044c0148037003e05ec008c1c50086004202cc8a111461bac17c93c10ef500f601e8005000203c201ec001007a012662185bd119636a201ec001009200f461a819307ce43041cd8bf507de104423a403d8092000401e911f247a32aa01ec5bd00020f140489133163a064c1cd92f925da48b44528db300ae224c741858306de063c01e8dbc809300045d8911f16c900ce5d882a313e22d92010c5771136193a000c0190006000401081230042000400c80031bf60f146e88d6318d21d240eb8033178a3852019c001000600640108dfb078a358c63480331696374402480cf035611ca019c021000600640008dfb00920eb463483c51ac608640118e1d006638542df80d7092e381c051857b089a13a402b827126e210dc4388d2300da219c11c40338032000c00080211bf60f140248219004638740198cd903324f541d685df18d217246e881d70e92358c54f8aa30356146c04d86d51c0e348c2bd844d232e0e6447188e51076223430583c11c8e0b2c3b440498042000c00c8001006633646fd8c691ba20f146b1804900c22d2a024c021000600640008bdf1bf637443a4803319b20f146b18c6903ae4f541cd83690bae1fbc3f882f91d063a9c832915f01860b2470a806d0a36052420784091f7d01162bf80e68067008400c8003000237ec63483c51ac637440978b4b019e00cc1d6820f01260bb471140338042006400180011bf60004001801900420f146b18c690b9237440978b4b17be193c3f28e8310ce4c6c02b80cf03ae1d242398bc51c2a0dbc2e885951c0e387403c84f1035900969ab8c408043008403d4023a1721b2c0cb81110db20264060800d060900861e280010006008401180251a722bec6448c11023a13941f480d1006606ac6aa4025804600040018083004600843a18001000600940228bf303ba0fa49d48907107a182c02093ab0656314c02b81ab0b0a05fc3b188db05960b3c1b6840b1f21011600181d70e862f1402280cf09ca11cc0d58cc4808b2cd456f81ab2475009600180010042008c0908003004a4e4402f4025957a09545ba402380420f14000800300460eb4107819f0126015c2e08045004a279c4f58c1103860c2c56681c907ae162c95680af1a9e151473b40458b82067c1078003145a28c461981250e0e0c2c0ad803303920f5c2c592ad015e36c42a293b6804b00040108023075a083c04980570b82067c1e2874300064a3c1f7808d11e6044c08b8029006e007c0bd8881017e0114292832b061623d433286eb237e1aec374802505fa06ea011c3c50006008c69c8afb00923042011c3c50006008c5d78c3303e22c6c0fa805708260fbc0018c33146228b404681cd1b8601646dd869b09da03b202cc00306de062439f8db08047000c0118b631302260c1f792531ef6241c30593ab0152314a011c413082202341f783c50006008c077861f00b202761cd83e71dc5023636c80ac80470fbc1e28595005202349298189039a008c00f408d87de000c4ad81cd07ce0624019407184b6004202ccabd17a604b45e64021878a00040018071025e008469c8c8918224ea40e1890920f618e44498d4f2846085a010c00100e2)) (q (ReplayFast.packedGroup 6 0x1c00083c7000a2ef46ed8b2700f20f2c09c80cf044e369c0eb8de501de036c72a8df30036174c038402d8006001c00083c7000a2ef403c857d0bba369c1e581390b2a37b4226819322be1f543eb888d05f216343274027800a00041e38007000637ec01381d9196d009e001800700020f1c0028bbd1b4e075c1e58139021a009c6f281c70fc20f9c0c982e30c45009e0868001078e001c00180051b4e1d3c5de81d705be002417183e70326188c41988e30faa0c7c8af81ff008a01b40ad8d0d244e463c0558267006d008615b901c800f00043c18021000a00041e3828b000e119461b40078042001400080070cd200b4953400780020f1c010800505161d7c0138d47000d009e2bb8005007200b429a87b526be092c5b340078aee008400280010796000c01d83290bde16442dc803d074e46e405b8c1506de0c3c013800709de235462f403d8aee17bc2dc832900060004010803b000a0f2c5a98b5d061e0dbc5558b5b11aa13bc5af403ba4de00147f785ef18ca2d842c8827e80730014200840507ba0e9c5b3402d908e213c37588391fde0a4a010c001004200b433484410b6e15b41e38c290f0600e2016c0010f0600041e38021185231145ac802d15960f2c46592ed0b6e16e461c8441201230ea01cd079188900b60008783005900de8af806d0736064c8d9939b0cca49fa016c001078e00846148c45006e30ec2dc802c806f00043c18001078e00846228c2911aa30f401b836f187213bc98088a10dd60a2c8db4037988a30a422085b7005b0a2c379402180020f1c1e581390b7a00dc0108c9f03a600b41a680cf03da1f8417c904b114600e45d386691fde369201cc4191b3e074c7f493c7235e36840b38da2805b00043c18001078e00840208daa804300043c18001004219a401681d7006e16f41e383cb02721ccc7f788a305f2193c1a3912f165500860008783005a075c01b85bd00020f1c1e58139004201f40f687e105f2412c451836919622b6c7f48b70804300dc00083c7005a0f2c09c803900764024897802116560ae46ef403b894a04e40ac920d004100e635785d5094a075c2de81390bb22b6c5b88cbb14fe1d3c27384fb01720cfc8048158805b00dc00083c7079604e401680390cd203ac658803d069d00e6016803700020f1c1e5813900060764658803916e100b60eb80370b7a00041e385d9094a00b433481590a4e3fbc45088a320960be40f680c306aa1254422874f0f060da465d402d80021abc0eb80370b7a0f1c1e581390006088c01d88a305f207b4061802c808300dc64f80410cd243c46d24041806e00041e38003028900f630081c680773fb4032403982823fb201bc001078e0f2c09c8039007a0d3406780370cd236942b6819f0b7a3fbc45188a505f2224c0f681e703a216742cf815b0076368437884270a6e367c2b090f719f500ee00083c7069a00ec00086af0baa19a41e38da51fde22843758877033e0f2c3bd877907ae1aec8a9820b01ea01046d18501085212742f1825700960252020c0010cd20f1c6d2856d079604e427993ad0266367c186856119f500f60008039078e00dc3348da5079604e401a8d9f0b7a3fbc45182f910de00f46d080d720ca13d421390fa807b285c50984ac807300e40eb8001006e19a42de83c7079604e43998fef11460be4327803d007200042de81d7006e19a4399856d20f100e600083c7006e19a401a8075041a075c2de83cb027217bc45188a505f2224c0e381ed03d6030c0ad9369007237548778d0880731754357851b0c8e091c716849e806f00041e38037007200ee3c18daa807300041e38037174e3fb445182f90b7a0f2c09c80030072089c1a680cf03da079c02c81d102b605941eb8da50076081201cc001078e00dc5d38fed11460be42de83cb0272000c01c8da101ae41940f3805903a2056c0b283d71b4a349401dc71b0ba6157446c403980020f1c01b8ba71fda22947418893114640a417c88a10b7a0f2c09c85d90d5e146c46a807f1b4636941b78d9f09de0c742cc8e4b217a394a01bc5bd00020f1c1e5813903ae00dc01c8fed11460be432781c703da07ac02980c302b600ec01ec783165500ee000871b0c0a10942e988d90ab213041e38783021a065c6f48ddf029a489a01cc03700020f1c3c18bc0804316f40108ab4806f00041e39133003d008e2e9858327dd007e2de81430de500662938165051e223423481b2802715e483c401189ce13bc5228086801f129c1eb8a3d1b3e377c043874f01b100060018001003e00e400080030032007c71383c51b9e003c633874f00462d2400884090026083c66b83e9042a175c1bb85b50b860a0c15986bb00ae0c1c866817d23f60db44ff40138022102420780030002007c1e2802318ce003c5a480cf1b9e00647138bdd0026015c04e80ef06de3814001801f00022f74011857d0032389c00882211b9e165470d844d006e163419c40378006007c0008bdd00462d2403c83c518ce373c007864f24861f92009c003003e00045ee8dcf029e319a008c0030002007c1e280230032389c6e7800f15362a640098bdd002219ec66b4011875a0fbc0cf81cd015e05ec01b80108027000c000801f078a008c633800f1692373c00c8e270026335c09a8af500ae1fbc3f882f91d06071c709836f22863812009c0030002) (q (ReplayFast.packedGroup 6 0x8c0ad8017148a00dc52093bf11460be405981ee806f41dc0bf886325c60ed200bc521010d00460048577041a007c002801100b2005c01b8233046a28f45208a45277e228443b872f22da03d460640378012083400880590052003c2c28577033e1e640eb801f0b7a23e41da87590132056c0bb862b020e04ec09f84e7018617b480b88a2802f0024106801100b2007c2de800500e227e451e8a4502a22294449826f136a02641cf8036802300240cf820d001e4b042c2801f02fe004489586de80230834049838902fe19a49b88585000a174403188db06961bec51e89b5010a296a007c009001e148483b8007002d003e00f8009001e0eec01b400f801215a4003801f000a1a04004820d00b215dc00f85bd000a129c007801100f20f5c9d792bf1b0501ee68483991baa34249998de080f337546f08de909de079200bc017010d01c6012800880cb056c030d19b11b5017e0ad910923dd015617c8719258d014e2d8801a807b075c2de8005007a1ccc2b6816b0089012e0eb85bd000a01d402280530e65011683c8d82807b16f40f586010e65008e0878878803f1e2c3c880550012012c1d88389000e007c0118577115e228c45288ab2052224c3e3803d21b2015c0248739229e1cf437d8d030cde36cc4668dbd008a03d4947403d841e067c4fb8d7313ea493402b803d057623ca02ac79103ae0024003820f033e16f445788a305f207ac0ad802d11e616a402a805300ae0d0c96186250079015601688af114a224c2bb80070012012c0eb8389003e083c2de80610e7233c483c8d9d141a363c430817d0079012e3c880070012083c0cf85bd009623cc0e888af11460be430581eb02b607242c2805702d635cc6ba87430655012e0048007041e067c2de81d7223e22bc45182f903d6056c0e4858500ae05aca208d9c809310d46e94023963a008c580403d87de0732011c05b163d007e95e80098012007c0b18007004600f4915401f8046007c0048005086a1e0c5df401f800e008c01e800925460014011801e8013001c011800500122c0c5cc8fed114a3a0c02485e9044e359c01e83b722be3d6c0948783241e3602024c023000e012a011c78b009215e47f688a51d0648142de8007001201242bc80611fda229474180550046019402f40239fda229474192ed204e008c6c340658b7a004c024405fa5da409c6b480238046015a02ac049000e01547f688a51d0615e490285790b7a35cc83c8d9c80ab01247f688a51d0615e4902805500923fb44528e83000e017c909805703fe16f40038fed114621bc0ad913303264bb41cd8d3f1ad21bec2c19013089e151c6b68d6b084a11f202ac055009215e400480070b7a018658090791621017e9d28fed1146182c17c85790b7a35d490981a90176193c753918700ae363c0ad8d2d01861bec2e880a10a921acc2f18d87084a107c6c94055968601263c580551766012402d8791176101563c88049250644b45f0405382d61462024c78b00a6015c004800715622e5c5d283e70e9e075c2de85d91ef641e44d080f3121a152c2ba84f90c9e22540248b9d171212540fc4053800e2e5c029856d25c1014e3c394411745002602980090f0600d2029c78b0013001c004804b168600145e0912d174d012e0028b991b0644cc6b340198b7a0152004c04b1686001c0258fed114a3a0c4519029114215e4109805900521e442ec83ef021a237c94b804300a600240c680570a4244cc00c8d688097001c10980590052012c1f7810d11be010c00480570a42146c0b580491eda03fa02dc57702a9016602c81a301c5016608783fa8097001c2de804b174901560f590df03a2464c3bf40539b3a35d4507804301aa015a025c21311be0fbc086800909ce251c5cb804307ce1d3c4f7805680932e6c5e4912d1751007e5d3801f1781011e3c58be08083457c03691b30cca010404b84150b0d011606884f90aee040414881308087084c1f79297008e3f42020c29122bd00fe2dd816c803b108c00e402784ee009a01ec39520e500ee003800a8073001c1e94037800e0f3201ac007079d00b6313846e803b05f400e402782fa1d72012c46f095900860bf80b080130b1c01f8102800f00043c180030002001c0048c3318d21d3c1e380248037127428192b508ba078c0f080e5005500260038001078e000c00280090f0637ea004c007000a00041e380030012006c6d386691be60f2c09c85c308b62c9a004c001078e00140038003003619a46f985c30a4e369c0eb83cb027200246f280d7038e1f843f3904b10e6009c010803506d232da013cda70f061b2c6fd84950bba1872010cded1bca0a54010400980020f1c00280070006006c3348df30b86149c6d381d705be00242568783196e37ec2ef874f2752401c48387e10456224200dc0010f0600041e38007000600146d381d7079604e46fd85dd0e9e006c0168b27044e033c0138de501de171c0e38e310fc22114361849526de37b2013c01b0a26009a016c01b00020f1c0038003000a369c6fd874f0bba2ef40eb83cb027214840848ded004e37942e381c7092e1f843f288451d06149c6f9852f0981009e00d8001078e001c00180051b4e37ec3a785dd177a075c2ea86af06de06dc6f9401b800a00041e38007000637ec5de8da71bb6009c593801b005a4e4465b401b8006) (ReplayFast.packedGroup 6 0x4bec45188a50216224c63f800d16de16140bf801d004e2b6200ed07b0c723284a11805c801b4bec4528e83112615dc2f481932366457c332806d265e017431f93510082328456c800d0435006e3d0800725f6228421a802a8023041406e82bf2699003e3c580110036003a008c01b003a42ec024400f9ba6004400785bd26a64804827857509e61aec6d982e71b89007600d8011000e41ac6ba401b8f16006c0088007225e4a146ce401b8f4200460038009002232ac00bc435191d004600380090022326c02285bd002e16142bb88af1146229417c889300ca2022008c01100360112008c007001e01142e8800901424a0c649813716d9003e2bb800f002200dc008800f0aee471c45288931142001c343802a8023003c0048cab000e323c02d801c801f15dc8ed8009001e001c3c58010801f0114007801b8b0a15dc025400f8aee0024007801b006e32aa00dc025001e22bc45093a50036001c015cc6d0079006e9d2800900350096004800f0aee2dbc3c5802a801f00cc7f688a120960da400780331fda228437580090049003e3d08045006617443a4803f0d26483c06185e30bb23fb445080a1114a3a0c449842b0012011c2088007001e325428d839b063a13bc7274047800e324a019c00900a600cc02340538f4215dc00485bd20f21e2c5bc404ba29a1cec05d40458f220002015d3531765006664790791939000602b800900020cdc0b584e3164a1122000c0570ada00242de85ef1142412c00080191ae60da464d40198002015c2b685bd0bde228482580190056455401ec78b1ae900ae01580198002015c2b685bd0bde228c305800900322c948c34037a6a600be3c58dd2805705c402b402584b2007e3c58cda803b1e2c656401b800e323a008c01119b500660048c8f0a1a32aa00bc00916ee10ac64d4011a25a326a007c00915ae10ac5564009801e007c00280111b56002400b87831b51005e007801f000a10d46b34009801e001400f8037001219a400c8017043a368a00bc00f003e001401b80090cd236a42de8019002e4bec4528893114621bc45088770aee05fc2c2819f00ee1bec87b8cfb0be615840368d9f0a1210942a185a90ba2368439780f5054d005e50b8a130b0a067c00b8b131b3e08343cc82a111f212ac6d18389266633ea00cc011003e0014530802e802f284c00b8b1280231ddc007801f0012179c2de8005142600442bb801b023e4be445188a5112600640128da50cd2359c00e8da109f200f2012c00f003e00142de92f9114640a40124019801e007c00285bd00364be445288931146047c2bb8a130eee004450b80091b3e13ec01b86691ace09bc67d80190056368401ec0d1233616145fc87c102b610948e1402b8b0a174c296819f0bce05f424e86ab0d5e140436884cd0bca47241a480e103c200ac08a808b08c201a40354019801e007c00285bd0012006c97c88a5112600dc50987770022367c2c284fb114621bc08f85770bd2368c00c8da10a4a4e74068849703d2109425c86bb0f821a4c8f686e88033003c00f80050b7a002400d92f9114a224c01b8a130eee00442e986691ace367c1378da30b0a13ec45182f911421bac2bb8a17142a28440cf86af007a056c371838b071e47bc39e86fb0e1a1c0433287c10032109435d86a1011e1424374881f00da12fc18a80a703823f1a01ec58511b6150c37d84250096497a01bc00f003e00142de92f9114640a46d28025a1b2001c6b3401b801e007c0028a130eee004400485bd1626006c00b8a17033e0834509879911f20e242c285d30cd2367c02c8da302a213bc01288a11146497c6d0864b10ee21bc37d8371084a1f0200dc01b001e007c0028da50062359a00dc00f003e00240cf85bd000a285c1a68da5041a1e648a58d9f006e043c10185a90b5616bc2d881e1003642346d08f6d02b6438c9f140379b46285c6cf815105ca229443d8cfa805f007c0028011001e36aa008c011003e003c00480051b52076c85d802f1acd0046007801f000a36ac008800f003e00240028a171b520d3436d85a90696016c6b3401d97260072008c01f001e00146d5800f003e002400880051b520d346d284a720ee0f5c0ad83f88023003c00f80050022285c01b40118052007c0028075001e00242de81a1069a36946cf8011004a0b94144807a806f003c00f8009033e00140d0834d1b4a367c106810f0512080c6d085a90b56014a013c5bd0de9008e27a92dc802300146d492111acd003e0eb801f0b7a00140078011006e008c49688af19e2228c02a8a408047001c01b8011001e007c00485e7003a018c45788a10dd6008c3c181d7000a33c4033402383ae001467882f3004500762c580270a26174421888cd003a132429f81f9069100de003800f003e00d43c1803c804700146c080a11af10046003801f0012018c011858500221e0c45788a51126228c17c857703ae16f40028cf103d6056c01b928300c2379a008c0090046001400f85bd115e228c17c88a5112615dc00380452506202402f801080970e2427e85088047001400f8007001e012c0118d7d28821e0c6c04063800e003c00f8005160644b49418b2b0f062ca201bc1d7000a360467888f70dde35e2011c8af114640a40eb90d90e650046002911f1bf9003e0eb801f0012067c2de8005041a15dc007801120ee)))) (q (q (ReplayFast.packedGroup 5 0x366a000c791000e1e54007878b00561e2c000800f0822014c2c28985130e4c8410780148003003c02b80010062319c16990ac805700ac0068033807e30d2015c00b18cd000661280011b31003e3ca800e804f0fe42e08c27071e1c44798400f800e0154003878b001e31a46118019871e011c6194013a7463a72007c78b001e006420880270026083c01540138b76004c019402b803e16ec0cf8e7d2176305c60d857707ce13ec95f401780d20102007c78b003210440158bf318d2308c82d83eb06ae003c1c789090af620d462590db0cfa005a015c78b00550076170801c805716ec21a8577184e460c5f34027959e2b249418ac68033104c00c4013a506004a00dd28317d100663ca801b0f16006401d8c04803300343c5801b00322d446038c090af216ec83c8bfc804b00345fe8c0725062fea00dc0190f16104400d803b16c630cc567804518d1006e00680250732012400d83ef1ed5006e00683e7011a009a00ac3ef002900663ca801b0056143c01b800d082200641f8803a803326f44e08015000e161400c8056806f30146038bfd2506001c5fd402b805600341e280608057006c208802b130a2fd4633898715a24a3c1f7811b078a005462e8c250b0a162c279805705d23132015c39900560f143c5803d00cd00ae61983c5006d006e00d81f30f2a008628a800d052d006e3ca801b001a10443c593d5001a06641cc864d1eb61fc4449883500160e0c1c3831f04f643b439b85710df6008402b401b83e61e2c02d801b000e00aa00dcd450035017e4c1896d2506261a02ac78b00a70034005404b807e0154025805f1845012e02a804b0b76449c02940698b764a0c613912717cd019e611804718d10196015857700ca472c63592b117e901966138be727be306a031c791001901863c5800a80bf01cc634405d8012002a02dcc371866496c5f44055969e02045aa4053814a2fda025c27317ed01260248bf7158601145a740498cf62b4c5b381992449011e1f392570a9e4982022cf7b0afe110c484404196ae30dc23c8c16807b16ec941803c807f31ac11b8c2480272d540098c26804b2d5c5648025186900f64658c26806f0034019cc35086a305a017cc35186e458c60b402b97e6319c61986331845009e5b38c6b18122b4c2418c5e804b0cb497d401f886a309a00ec57724c1006e2bb85ef25f6164c2c8815318d5006667a80311809003e6348b6324c6319a006c00f001a002400c85bd1196007a00cc0eb001d005e04f9206801f00340048cab24b600ba006c007001a006c00485bd250615dc3c58018801b006c0068009002d0036004801b001e328c02285bd0bd2) (q (ReplayFast.packedGroup 4 0x840008ce517ce084c02c8c1f182e0f9c91984ef09d60052008c791001a00443c5801d00650046000801d0f2200343c580170036084c02c80290042007c00983d7255a237c94b810d002202240d28868802715dc009926107462d5a00bc791001a1e2c00e81f3002d00760008219004202641cf8791003a363402792eb0c72056c3c5800d182e008c60d8c2512d230740128f6d07ae0fa402b805117cd009660d8c27183a15dc3a193a0803b00043c8800d004208642088099009e4bac1cf878b0046007461a8c4d18aa261c2bb85b9275e13d402b9397004a2fd200ec0010f22008410c8099073e013c00687950f16008c02f802b003a0f5c25383e717d1007600087910042086420880990f164bac31c815b003a009c01280568057008c958838f005d00860158061004100ae0318020804b067c8f9402180421e5400087911306319c6028c2300561e2c1d0870918d21ce447186eb18660c5c9d4805700862fca010c0010f221e2c010802d257a010c0198057004a007c1cc8316804300043c887950f1600841cc85770062012c0278064806330d460b8c3706ae2fa2015c0010afe15ec5b1804f189500663c88c670f160064634401d97ea2f9c00e8bf6804731ac6138c37189e315c2dd90a3066a008a00acc1b23123072007cc270012) (ReplayFast.packedGroup 3 0x3c0eb8019196a3fbc81089368033003c2718674802f00ec620401383a616f417d800e801b0034007c00f0006001c0008012801f000400b8007001e359c0758c18802f001c007801900123062007c3f7006a0e541fb80070006006c3c1800f1c5e005a00dc3950aee23ac00cc001000e32440028be6802f305c0028d66802b369c0028c3280031e4400040139afe00146114011806a00060008038801b15dc1ec92a70642211c427883b107217bc2c98591077d00061e280010f2a1e440068055184500363c5800100161e5400c40018f220044000800d184900063c8800d0b7600443c58c270e86004400e8b550af2))) (q (ReplayFast.packedGroup 2 0xa6c007800700ba10ac0094005978236ac2158c4480031e0c0008005186e003400a4001802a00143db8000802b1e44002800318d21edc00a400b800e002c02e800f016a01340378c9e8027004c64f4019800e000c2208da51be6017400c4001800230a461b828b08c900265ac80091779006e3c180108033) (q (ReplayFast.packedGroup 1 0x1e0c3c88c29000631040078c4505164ddc2c986f2800b006c00087910006005c0008791001e000c002800700122d645d3912f16e1001e3c88001000e) (ReplayFast.packedGroup 0 0x88001000a000c3c8876f001e1e0c005815b02d62fe400c40038002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36608 : (runProg 6 (evenMask 217) (s36608,get4 s36608 0) p36608).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1.H4 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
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
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1804 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1987 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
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
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2643 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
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
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3333 := (m.conC 8 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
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
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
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
  have Z3930 := (m.poolC true [28] [16, 32] 0 1 (by decide))
  have Z3934 := (m.poolC true [31] [16, 32] 0 1 (by decide))
  have Z3946 := (m.poolC true [38] [16, 32] 0 1 (by decide))
  have Z3954 := (m.poolC true [47] [16, 32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4089 := (m.poolC true [11, 37] [16] 0 0 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4185 := (m.poolC true [13, 62] [16] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4521 := (m.poolC true [28, 37] [16] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4529 := (m.poolC true [28, 41] [16] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4531 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4533 := (m.poolC true [28, 47] [16] 0 0 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 47] [32] 0 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4673 := (m.poolC true [41, 47] [16] 0 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4705 := (m.poolC true [47, 62] [16] 0 0 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [47, 62] [32] 0 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6077 := (m.poolC false [5, 39] [40] 0 0 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6255 := (m.poolC false [15, 27] [46] 0 0 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6273 := (m.poolC false [15, 51] [40] 0 0 (by decide))
  have Z6301 := (m.poolC false [17, 23] [40] 0 0 (by decide))
  have Z6309 := (m.poolC false [17, 27] [40] 0 0 (by decide))
  have Z6401 := (m.poolC false [20, 23] [40] 0 0 (by decide))
  have Z6453 := (m.poolC false [23, 27] [40] 0 0 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6481 := (m.poolC false [23, 54] [40] 0 0 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6629 := (m.poolC false [33, 39] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 30, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h78 h87 h88 h91 h93 h94 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s36608 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3495,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z761,Z4448,Z761,Z761⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5080 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2491 49),Z5801,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z165,Z3707,Z165,Z165⟩,⟨Z999,Z4656,Z999,Z999⟩,⟨Z1876,Z5212,Z1876,Z1876⟩,⟨Z2681,Z6796,Z2681,Z2681⟩⟩,⟨⟨(R Z324 u23 23),Z3879,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4827 u93 93),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨(R u120 Z2078 120),(R Z5368 u93 93),(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u60 Z2950 60),Z7152,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨Z505,(R Z4170 u78 78),Z505,Z505⟩,⟨(R (R u27 Z1382 27) u59 59),Z4942,(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u107 Z2269 107),Z5615,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3263,(R Z7393 u16 16),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3553,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R Z825 u78 78),(R Z4528 u93 93),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5121 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2516 113),Z5855,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z188,Z3758,Z188,Z188⟩,⟨Z1029,Z4707,Z1029,Z1029⟩,⟨(R u109 Z1925 109),(R Z5259 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2757 u56 56),Z6870,(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z354,Z3988,Z354,Z354⟩,⟨(R u27 Z1255 27),Z4859,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u120 Z2094 120),Z5410,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R Z2994 u124 124),Z7255,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u107 Z547 107),Z4228,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u60 Z1428 60),Z4986,(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2312 45),(R Z5709 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3322,Z7448,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3596,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z907,Z4558,Z907,Z907⟩,⟨Z1778,(R Z5152 u78 78),Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R Z6301 u88 88),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3810,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),Z4750,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1986,Z5283,Z1986,Z1986⟩,⟨(R (R Z2809 u23 23) u56 56),(R Z6928 u16 16),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z401,(R Z4052 u78 78),Z401,Z401⟩,⟨Z1316,Z4888,Z1316,Z1316⟩,⟨Z2202,Z5465,Z2202,Z2202⟩,⟨Z3105,(R Z7313 u16 16),Z3105,Z3105⟩⟩,⟨⟨Z603,Z4296,Z603,Z603⟩,⟨(R Z1490 u30 30),Z5020,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u45 Z2335 45),(R Z5732 u93 93),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3388,(R Z7645 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3651,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u27 Z945 27),Z4586,(R u27 Z945 27),(R u27 Z945 27)⟩,⟨(R u107 Z1828 107),(R Z5178 u78 78),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z6765 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z283,Z3854,Z283,Z283⟩,⟨Z1131,Z4782,Z1131,Z1131⟩,⟨Z2046,Z5318,Z2046,Z2046⟩,⟨(R u128 (R u120 Z2874 120) 128),(R Z6978 u88 88),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨Z470,Z4120,Z470,Z470⟩,⟨(R u94 Z1344 94),(R Z4915 u78 78),(R u94 Z1344 94),(R u94 Z1344 94)⟩,⟨(R u107 Z2235 107),Z5501,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3179 u64 64),(R (R Z7337 u16 16) u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4344,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1579 27),Z5056,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5761,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3451,Z7757,Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3501,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z775,Z4452,Z775,Z775⟩,⟨(R u94 Z1654 94),(R Z5087 u78 78),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u49 Z2499 49),Z5816,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z173,Z3713,Z173,Z173⟩,⟨Z1004,Z4674,Z1004,Z1004⟩,⟨Z1884,Z5217,Z1884,Z1884⟩,⟨(R u49 Z2700 49),(R Z6818 u88 88),(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z332 87),Z3883,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R (R u87 Z1199 87) u88 88),Z4831,(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2082,Z5374,Z2082,Z2082⟩,⟨(R u60 Z2959 60),(R (R Z7176 u16 16) u88 88),(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4185 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1413,Z4953,Z1413,Z1413⟩,⟨(R u107 Z2275 107),Z5626,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u128 (R u120 Z3298 120) 128),(R Z7411 u88 88),(R u128 (R u120 Z3298 120) 128),(R u128 (R u120 Z3298 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3560,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4532 u93 93),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1745,(R (R Z5138 u78 78) u93 93),Z1745,Z1745⟩,⟨(R u113 Z2521 113),Z6005,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z194,Z3763,Z194,Z194⟩,⟨(R Z1036 u88 88),Z4732,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1953,(R Z5263 u93 93),Z1953,Z1953⟩,⟨(R u120 Z2771 120),Z6895,(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨Z365,(R Z4007 u93 93),Z365,Z365⟩,⟨Z1279,Z4866,Z1279,Z1279⟩,⟨(R u45 (R u43 Z2114 43) 45),Z5438,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2998 u124 124),(R Z7296 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z567,Z4235,Z567,Z567⟩,⟨(R u60 Z1433 60),(R Z5003 u93 93),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u109 Z2317 109),(R Z5715 u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3326,(R Z7502 u88 88),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3615,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z923,Z4565,Z923,Z923⟩,⟨Z1782,(R Z5159 u78 78),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z6461 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z256,Z3817,Z256,Z256⟩,⟨Z1098,(R (R Z4757 u78 78) u93 93),Z1098,Z1098⟩,⟨Z1991,Z5291,Z1991,Z1991⟩,⟨(R u120 Z2815 120),(R Z6934 u88 88),(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨(R Z405 u88 88),(R Z4078 u93 93),(R Z405 u88 88),(R Z405 u88 88)⟩,⟨Z1323,Z4896,Z1323,Z1323⟩,⟨Z2206,Z5471,Z2206,Z2206⟩,⟨(R u45 Z3115 45),(R Z7318 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z614,(R Z4325 u93 93),Z614,Z614⟩,⟨(R u94 Z1560 94),Z5028,(R u94 Z1560 94),(R u94 Z1560 94)⟩,⟨(R u45 Z2339 45),(R Z5738 u93 93),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3412,(R Z7649 u88 88),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3656,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u87 Z969 87),Z4600,(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1841,(R Z5186 u78 78),Z1841,Z1841⟩,⟨(R u60 Z2637 60),(R Z6771 u16 16),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z294 u78 78),Z3861,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u94 Z1141 94),Z4789,(R u94 Z1141 94),(R u94 Z1141 94)⟩,⟨Z2050,Z5325,Z2050,Z2050⟩,⟨(R u120 (R Z2889 u88 88) 120),Z6997,(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z477,(R Z4140 u78 78),Z477,Z477⟩,⟨Z1349,Z4921,Z1349,Z1349⟩,⟨(R u107 Z2241 107),(R Z5599 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R Z3183 u30 30),(R Z7343 u16 16),(R Z3183 u30 30),(R Z3183 u30 30)⟩⟩,⟨⟨(R Z693 u16 16),Z4351,(R Z693 u16 16),(R Z693 u16 16)⟩,⟨Z1588,(R (R Z5062 u78 78) u93 93),Z1588,Z1588⟩,⟨Z2435,Z5767,Z2435,Z2435⟩,Z3456⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3519,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z810,(R Z4513 u93 93),Z810,Z810⟩,⟨(R u128 (R u94 Z1664 94) 128),(R Z5097 u78 78),(R u128 (R u94 Z1664 94) 128),(R u128 (R u94 Z1664 94) 128)⟩,⟨(R u113 Z2507 113),Z5827,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z179,Z3719,Z179,Z179⟩,⟨Z1008,Z4689,Z1008,Z1008⟩,⟨Z1888,Z5237,Z1888,Z1888⟩,⟨(R u113 Z2726 113),(R Z6827 u88 88),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u87 Z336 87),(R Z3930 u93 93),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1218,Z4837,Z1218,Z1218⟩,⟨Z2086,Z5381,Z2086,Z2086⟩,⟨Z2965,(R Z7186 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u43 Z519 43),Z4202,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1418 27),Z4961,(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u45 Z2300 45),Z5633,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R Z7426 u88 88),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3572,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4536 u93 93),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1768,(R (R Z5142 u78 78) u93 93),Z1768,Z1768⟩,⟨(R u49 Z2525 49),(R Z6037 u16 16),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3769,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1041 u88 88),Z4738,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1961,Z5269,Z1961,Z1961⟩,⟨(R u120 Z2775 120),(R Z6919 u16 16),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R Z375 u16 16),Z4016,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R Z1304 u91 91),Z4871,(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5455 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u60 Z3066 60),(R Z7301 u16 16),(R u60 Z3066 60),(R u60 Z3066 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4252,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1456,(R Z5010 u93 93),Z1456,Z1456⟩,⟨(R u109 Z2327 109),(R Z5720 u93 93),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3339,Z7526,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3619,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z927,Z4569,Z927,Z927⟩,⟨(R u43 Z1801 43),(R Z5166 u78 78),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),Z6629,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z262,Z3823,Z262,Z262⟩,⟨Z1105,(R Z4766 u78 78),Z1105,Z1105⟩,⟨Z1995,Z5298,Z1995,Z1995⟩,⟨(R u120 Z2819 120),(R Z6959 u88 88),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨(R u65 Z437 65),Z4088,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u94 Z1334 94),(R Z4905 u78 78),(R u94 Z1334 94),(R u94 Z1334 94)⟩,⟨(R u43 Z2216 43),Z5479,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u45 Z3125 45),(R Z7325 u16 16),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨Z618,Z4330,Z618,Z618⟩,⟨(R u94 (R (R Z1569 u78 78) u93 93) 94),Z5035,(R u94 (R (R Z1569 u78 78) u93 93) 94),(R u94 (R (R Z1569 u78 78) u93 93) 94)⟩,⟨(R u109 Z2360 109),(R Z5746 u93 93),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3418,Z7693,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z150,Z3674,Z150,Z150⟩,⟨Z991,Z4624,Z991,Z991⟩,⟨Z1849,(R Z5197 u93 93),Z1849,Z1849⟩,⟨(R Z2651 u56 56),(R Z6776 u16 16),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R Z298 u78 78),Z3866,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1187 87),Z4800,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2056,Z5344,Z2056,Z2056⟩,⟨(R u113 Z2924 113),(R Z7037 u16 16),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z484,(R Z4150 u78 78),Z484,Z484⟩,⟨Z1353,Z4927,Z1353,Z1353⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5603 u93 93),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u128 (R u94 Z3199 94) 128),(R Z7357 u16 16),(R u128 (R u94 Z3199 94) 128),(R u128 (R u94 Z3199 94) 128)⟩⟩,⟨⟨(R (R Z697 u16 16) u30 30),Z4363,(R (R Z697 u16 16) u30 30),(R (R Z697 u16 16) u30 30)⟩,⟨Z1608,(R Z5067 u78 78),Z1608,Z1608⟩,⟨(R (R Z2459 u16 16) u64 64),Z5773,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,Z3463⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3546,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z820,(R Z4520 u93 93),Z820,Z820⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5117 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2511 113),Z5838,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z184,Z3735,Z184,Z184⟩,⟨Z1019,Z4702,Z1019,Z1019⟩,⟨(R u45 Z1899 45),Z5242,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2751,Z6857,Z2751,Z2751⟩⟩,⟨⟨Z344,(R Z3980 u78 78),Z344,Z344⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4853 u93 93),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨Z2090,Z5396,Z2090,Z2090⟩,⟨Z2989,(R Z7203 u88 88),Z2989,Z2989⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R Z4212 u93 93),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R u60 (R u27 Z1422 27) 60),Z4981,(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u45 Z2308 45),Z5645,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨Z3317,Z7440,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3579,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z894,(R Z4551 u93 93),Z894,Z894⟩,⟨Z1772,(R Z5148 u78 78),Z1772,Z1772⟩,⟨(R u49 Z2529 49),(R Z6255 u16 16),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3793,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R Z1064 u23 23),Z4743,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1967,Z5275,Z1967,Z1967⟩,⟨Z2785,(R Z6924 u16 16),Z2785,Z2785⟩⟩,⟨⟨Z386,Z4030,Z386,Z386⟩,⟨Z1309,Z4882,Z1309,Z1309⟩,⟨Z2176,(R Z5459 u93 93),Z2176,Z2176⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R Z7307 u16 16),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z591 u16 16),Z4284,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),Z5014,(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u45 Z2331 45),(R Z5726 u93 93),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3372,Z7607,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3635,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z933,Z4581,Z933,Z933⟩,⟨(R u107 Z1815 107),(R Z5172 u78 78),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2579 49),(R Z6732 u16 16),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z270,Z3845,Z270,Z270⟩,⟨Z1114,(R Z4773 u93 93),Z1114,Z1114⟩,⟨Z2020,Z5306,Z2020,Z2020⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z6972 u88 88),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z455,Z4100,Z455,Z455⟩,⟨(R u94 Z1338 94),(R Z4911 u78 78),(R u94 Z1338 94),(R u94 Z1338 94)⟩,⟨(R u107 Z2228 107),Z5487,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3143 109),(R (R Z7332 u16 16) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u45 Z631 45),Z4337,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R u27 Z1573 27),Z5045,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5755,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3434,Z7748,Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z159,Z3682,Z159,Z159⟩,⟨Z995,Z4644,Z995,Z995⟩,⟨Z1861,Z5203,Z1861,Z1861⟩,⟨(R u120 Z2667 120),Z6783,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z309,Z3875,Z309,Z309⟩,⟨(R u87 Z1191 87),Z4805,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2064,Z5351,Z2064,Z2064⟩,⟨Z2942,(R Z7058 u16 16),Z2942,Z2942⟩⟩,⟨⟨Z495,(R Z4160 u78 78),Z495,Z495⟩,⟨(R u27 Z1365 27),Z4936,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2249 43),Z5609,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R (R Z3232 u59 59) u64 64),(R Z7373 u16 16),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩,⟨⟨(R Z748 u16 16),Z4430,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1630,(R Z5073 u78 78),Z1630,Z1630⟩,⟨(R u128 Z2480 128),Z5781,(R u128 Z2480 128),(R u128 Z2480 128)⟩,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3496,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z772,Z4449,Z772,Z772⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5082 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u49 Z2495 49),Z5802,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z166,Z3708,Z166,Z166⟩,⟨Z1000,Z4668,Z1000,Z1000⟩,⟨Z1877,Z5213,Z1877,Z1877⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z328,Z3880,Z328,Z328⟩,⟨(R (R u87 Z1196 87) u88 88),Z4828,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨Z2079,(R Z5371 u93 93),Z2079,Z2079⟩,⟨Z2952,(R Z7173 u16 16),Z2952,Z2952⟩⟩,⟨⟨(R Z506 u78 78),(R Z4172 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R u27 Z1383 27) u59 59),Z4943,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2270 107),Z5616,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u128 (R u120 Z3292 120) 128),(R Z7399 u88 88),(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3555,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z826 u78 78),(R Z4529 u93 93),(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5122 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2518 113),Z5856,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z189,Z3759,Z189,Z189⟩,⟨Z1030,Z4708,Z1030,Z1030⟩,⟨(R u109 Z1931 109),(R Z5260 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u120 Z2763 120),Z6871,(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨Z356,Z3997,Z356,Z356⟩,⟨(R u27 Z1258 27),Z4860,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u120 Z2095 120),Z5411,(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨(R Z2995 u124 124),(R Z7293 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u107 Z551 107),Z4232,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1429 60),Z4989,(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u109 Z2313 109),(R Z5710 u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3323,Z7449,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3609,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z908,Z4560,Z908,Z908⟩,⟨Z1779,(R Z5155 u78 78),Z1779,Z1779⟩,⟨(R u113 Z2551 113),Z6309,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z247,Z3811,Z247,Z247⟩,⟨(R Z1093 u93 93),(R Z4751 u78 78),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1987,Z5284,Z1987,Z1987⟩,⟨(R (R Z2810 u23 23) u56 56),(R Z6929 u16 16),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨(R Z402 u88 88),Z4058,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1317,Z4889,Z1317,Z1317⟩,⟨Z2203,Z5466,Z2203,Z2203⟩,⟨(R u45 Z3108 45),(R Z7315 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z605,Z4306,Z605,Z605⟩,⟨(R Z1491 u30 30),Z5021,(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u45 Z2336 45),(R Z5733 u93 93),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3394,(R Z7646 u88 88),Z3394,Z3394⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3652,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u27 Z956 27),Z4588,(R u27 Z956 27),(R u27 Z956 27)⟩,⟨Z1837,(R Z5181 u78 78),Z1837,Z1837⟩,⟨(R u113 Z2617 113),(R Z6766 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z285,Z3858,Z285,Z285⟩,⟨(R u94 Z1138 94),Z4783,(R u94 Z1138 94),(R u94 Z1138 94)⟩,⟨Z2047,Z5319,Z2047,Z2047⟩,⟨(R u128 (R u120 Z2877 120) 128),Z6993,(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨Z471,(R Z4124 u78 78),Z471,Z471⟩,⟨(R u94 Z1345 94),(R Z4916 u78 78),(R u94 Z1345 94),(R u94 Z1345 94)⟩,⟨(R u107 Z2238 107),Z5502,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3180 u30 30) u64 64),(R (R Z7338 u16 16) u88 88),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩,⟨⟨(R u109 Z659 109),Z4348,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1582,(R Z5057 u78 78),Z1582,Z1582⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5762,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3452,Z7808,Z3452,Z3452⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3505,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z776,Z4464,Z776,Z776⟩,⟨(R u128 (R u94 Z1655 94) 128),(R (R Z5091 u78 78) u93 93),(R u128 (R u94 Z1655 94) 128),(R u128 (R u94 Z1655 94) 128)⟩,⟨(R u49 Z2500 49),Z5822,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z175,Z3715,Z175,Z175⟩,⟨Z1005,Z4675,Z1005,Z1005⟩,⟨Z1885,Z5220,Z1885,Z1885⟩,⟨(R u113 Z2714 113),(R Z6819 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z333,Z3884,Z333,Z333⟩,⟨Z1212,Z4832,Z1212,Z1212⟩,⟨(R u120 Z2083 120),Z5376,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u60 Z2960 60),(R Z7180 u16 16),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4187 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1414 27),(R Z4955 u93 93),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2277 107),Z5627,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 (R u120 Z3299 120) 128),Z7415,(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3561,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4533 u93 93),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1754,(R (R Z5139 u78 78) u93 93),Z1754,Z1754⟩,⟨Z2522,Z6006,Z2522,Z2522⟩⟩,⟨⟨(R u1 Z195 1),Z3764,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1037 u88 88),(R Z4733 u78 78),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1955,(R Z5266 u93 93),Z1955,Z1955⟩,⟨(R u120 Z2772 120),(R Z6901 u16 16),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨Z369,(R Z4008 u93 93),Z369,Z369⟩,⟨Z1290,Z4867,Z1290,Z1290⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5441,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u107 Z3037 107),(R Z7297 u16 16),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z568,Z4236,Z568,Z568⟩,⟨Z1450,(R Z5004 u93 93),Z1450,Z1450⟩,⟨(R u109 Z2324 109),(R Z5716 u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3327,(R Z7505 u88 88),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3616,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z924,Z4566,Z924,Z924⟩,⟨Z1784,(R Z5160 u78 78),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z6469 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z258,Z3818,Z258,Z258⟩,⟨Z1099,(R Z4758 u78 78),Z1099,Z1099⟩,⟨Z1992,Z5293,Z1992,Z1992⟩,⟨(R u120 Z2816 120),Z6938,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨Z406,(R Z4080 u93 93),Z406,Z406⟩,⟨Z1327,Z4897,Z1327,Z1327⟩,⟨(R u43 Z2210 43),Z5472,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u45 Z3117 45),(R (R Z7320 u16 16) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z615,(R Z4327 u93 93),Z615,Z615⟩,⟨(R u94 Z1563 94),Z5029,(R u94 Z1563 94),(R u94 Z1563 94)⟩,⟨(R u109 Z2356 109),(R Z5741 u93 93),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨Z3413,(R Z7650 u88 88),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z139,Z3658,Z139,Z139⟩,⟨(R Z986 u91 91),Z4604,(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1843,(R Z5192 u78 78),Z1843,Z1843⟩,⟨(R u60 Z2642 60),(R Z6773 u16 16),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨(R Z295 u78 78),Z3862,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R Z1144 u88 88),Z4791,(R Z1144 u88 88),(R Z1144 u88 88)⟩,⟨Z2051,Z5326,Z2051,Z2051⟩,⟨Z2893,Z7022,Z2893,Z2893⟩⟩,⟨⟨Z478,(R (R Z4146 u78 78) u93 93),Z478,Z478⟩,⟨(R u94 Z1350 94),Z4922,(R u94 Z1350 94),(R u94 Z1350 94)⟩,⟨Z2242,(R Z5600 u93 93),Z2242,Z2242⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7354 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4352,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R u27 Z1591 27),(R Z5063 u78 78),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R Z2456 u64 64),Z5768,(R Z2456 u64 64),(R Z2456 u64 64)⟩,Z3458⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3521,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z811,(R Z4514 u93 93),Z811,Z811⟩,⟨(R u128 (R u94 Z1667 94) 128),(R Z5100 u78 78),(R u128 (R u94 Z1667 94) 128),(R u128 (R u94 Z1667 94) 128)⟩,⟨(R u113 Z2508 113),Z5830,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z181,Z3721,Z181,Z181⟩,⟨Z1009,Z4690,Z1009,Z1009⟩,⟨Z1889,Z5238,Z1889,Z1889⟩,⟨Z2734,Z6833,Z2734,Z2734⟩⟩,⟨⟨(R u87 Z340 87),Z3934,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R Z1222 u23 23),(R Z4849 u93 93),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2087 120),Z5390,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨Z2971,Z7191,Z2971,Z2971⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4209 u93 93),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u27 Z1419 27),Z4964,(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u45 Z2301 45),Z5637,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u128 Z3306 128),(R Z7429 u88 88),(R u128 Z3306 128),(R u128 Z3306 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3574,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4546 u93 93),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1769,(R (R Z5143 u78 78) u93 93),Z1769,Z1769⟩,⟨(R u49 Z2526 49),Z6077,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3771,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1042,(R Z4740 u93 93),Z1042,Z1042⟩,⟨Z1962,Z5270,Z1962,Z1962⟩,⟨(R u120 Z2776 120),(R (R Z6920 u16 16) u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R Z377 u16 16),Z4020,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R Z1305 u93 93),Z4875,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5456 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u60 Z3067 60),(R Z7302 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4262,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1460 u91 91),(R Z5011 u93 93),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2328 109),(R Z5723 u93 93),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3341,(R Z7568 u88 88),Z3341,Z3341⟩⟩⟩,⟨⟨⟨Z87,Z3620,Z87,Z87⟩,⟨Z930,Z4570,Z930,Z930⟩,⟨(R u43 Z1802 43),(R Z5167 u78 78),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨Z2575,Z6657,Z2575,Z2575⟩⟩,⟨⟨Z263,Z3830,Z263,Z263⟩,⟨Z1107,(R Z4767 u78 78),Z1107,Z1107⟩,⟨Z1996,Z5301,Z1996,Z1996⟩,⟨(R u120 (R u87 Z2820 87) 120),Z6961,(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨(R u65 Z440 65),Z4089,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1335,(R Z4906 u78 78),Z1335,Z1335⟩,⟨(R u43 Z2218 43),Z5480,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u109 Z3134 109),(R Z7327 u16 16),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R u45 Z622 45),Z4331,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u94 (R (R Z1570 u78 78) u93 93) 94),Z5037,(R u94 (R (R Z1570 u78 78) u93 93) 94),(R u94 (R (R Z1570 u78 78) u93 93) 94)⟩,⟨(R u109 Z2361 109),(R Z5752 u93 93),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3420,Z7695,Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z152,Z3675,Z152,Z152⟩,⟨Z992,Z4626,Z992,Z992⟩,⟨Z1853,Z5198,Z1853,Z1853⟩,⟨(R u120 Z2660 120),(R Z6777 u16 16),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z299 u78 78),Z3868,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1188 87),(R Z4802 u93 93),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2058,Z5346,Z2058,Z2058⟩,⟨(R u113 Z2928 113),(R Z7054 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z485,(R Z4151 u78 78),Z485,Z485⟩,⟨Z1357,Z4931,Z1357,Z1357⟩,⟨(R u43 Z2246 43),(R Z5606 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u94 Z3202 94),(R Z7358 u16 16),(R u94 Z3202 94),(R u94 Z3202 94)⟩⟩,⟨⟨Z724,Z4364,Z724,Z724⟩,⟨(R u87 Z1618 87),(R Z5068 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R (R Z2460 u16 16) u64 64),Z5774,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,Z3464⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3547,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z821,(R Z4521 u93 93),Z821,Z821⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5118 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2512 113),Z5845,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z185,Z3739,Z185,Z185⟩,⟨Z1023,Z4704,Z1023,Z1023⟩,⟨(R u45 Z1904 45),Z5245,(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2754,Z6863,Z2754,Z2754⟩⟩,⟨⟨(R u87 Z346 87),Z3981,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z4854 u93 93),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),Z5398,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨Z2991,Z7238,Z2991,Z2991⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),Z4216,(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 (R u27 Z1423 27) 60),Z4982,(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u45 Z2309 45),Z5646,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨Z3318,Z7442,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3589,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z904,(R Z4552 u93 93),Z904,Z904⟩,⟨Z1774,(R Z5149 u78 78),Z1774,Z1774⟩,⟨(R u49 Z2530 49),(R Z6265 u16 16),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3794,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R Z1065 u23 23),Z4745,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1975,Z5276,Z1975,Z1975⟩,⟨Z2787,(R Z6925 u16 16),Z2787,Z2787⟩⟩,⟨⟨Z390,Z4032,Z390,Z390⟩,⟨Z1310,Z4883,Z1310,Z1310⟩,⟨Z2177,(R Z5462 u93 93),Z2177,Z2177⟩,⟨(R u60 (R Z3076 u59 59) 60),(R (R Z7308 u16 16) u88 88),(R u60 (R Z3076 u59 59) 60),(R u60 (R Z3076 u59 59) 60)⟩⟩,⟨⟨Z593,Z4293,Z593,Z593⟩,⟨(R Z1465 u124 124),Z5015,(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u45 Z2332 45),(R Z5727 u93 93),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3378,Z7608,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3637,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z934,Z4582,Z934,Z934⟩,⟨(R u107 Z1818 107),(R Z5173 u78 78),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u49 Z2588 49),Z6742,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z272,Z3847,Z272,Z272⟩,⟨(R u94 Z1126 94),Z4774,(R u94 Z1126 94),(R u94 Z1126 94)⟩,⟨Z2021,Z5312,Z2021,Z2021⟩,⟨(R u87 Z2833 87),(R Z6974 u88 88),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z459,Z4102,Z459,Z459⟩,⟨(R u94 Z1339 94),(R Z4912 u78 78),(R u94 Z1339 94),(R u94 Z1339 94)⟩,⟨(R u107 Z2229 107),Z5494,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3145 109),(R (R Z7333 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u45 Z633 45),Z4338,(R u45 Z633 45),(R u45 Z633 45)⟩,⟨Z1575,Z5046,Z1575,Z1575⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5756,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3436,Z7749,Z3436,Z3436⟩⟩⟩,⟨⟨⟨Z160,Z3683,Z160,Z160⟩,⟨Z996,Z4646,Z996,Z996⟩,⟨Z1862,Z5206,Z1862,Z1862⟩,⟨Z2670,Z6787,Z2670,Z2670⟩⟩,⟨⟨Z315,Z3876,Z315,Z315⟩,⟨(R u87 Z1192 87),Z4808,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2067,(R Z5363 u93 93),Z2067,Z2067⟩,⟨Z2946,(R Z7060 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z499,(R Z4164 u78 78),Z499,Z499⟩,⟨(R u27 Z1371 27),Z4937,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),Z5610,(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7377 u16 16),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩,⟨⟨(R Z749 u16 16),Z4432,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5075 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u128 Z2481 128),Z5782,(R u128 Z2481 128),(R u128 Z2481 128)⟩,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3498,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z773,Z4450,Z773,Z773⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5083 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2496 49),Z5809,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z167,Z3710,Z167,Z167⟩,⟨Z1001,Z4672,Z1001,Z1001⟩,⟨Z1879,Z5214,Z1879,Z1879⟩,⟨(R u49 Z2688 49),Z6801,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z329 87),Z3881,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4829,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨Z2080,(R Z5372 u93 93),Z2080,Z2080⟩,⟨(R u60 Z2957 60),(R Z7174 u16 16),(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4182 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R u27 Z1384 27) u59 59),Z4946,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨(R u107 Z2272 107),Z5620,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3293 128),Z7401,(R u128 Z3293 128),(R u128 Z3293 128)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3557,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z827 u78 78),(R Z4530 u93 93),(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1731,(R Z5125 u78 78),Z1731,Z1731⟩,⟨(R u113 Z2519 113),Z5862,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z192,Z3760,Z192,Z192⟩,⟨Z1031,Z4729,Z1031,Z1031⟩,⟨Z1943,(R Z5261 u93 93),Z1943,Z1943⟩,⟨(R u120 Z2764 120),Z6872,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z359,Z3999,Z359,Z359⟩,⟨(R u27 Z1266 27),Z4862,(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2097,Z5433,Z2097,Z2097⟩,⟨(R Z2996 u124 124),(R Z7294 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨(R u107 Z556 107),Z4233,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1431 60),Z4990,(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u109 Z2315 109),(R Z5711 u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3324,Z7451,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3613,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z920,Z4562,Z920,Z920⟩,⟨Z1780,(R Z5156 u78 78),Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R Z6401 u88 88),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z249,Z3813,Z249,Z249⟩,⟨Z1095,(R Z4752 u78 78),Z1095,Z1095⟩,⟨Z1988,Z5287,Z1988,Z1988⟩,⟨(R (R Z2811 u23 23) u56 56),(R Z6930 u16 16),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨(R Z403 u88 88),Z4070,(R Z403 u88 88),(R Z403 u88 88)⟩,⟨Z1321,Z4892,Z1321,Z1321⟩,⟨Z2204,Z5467,Z2204,Z2204⟩,⟨(R u45 Z3111 45),(R Z7316 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z612,Z4310,Z612,Z612⟩,⟨(R u94 Z1556 94),Z5023,(R u94 Z1556 94),(R u94 Z1556 94)⟩,⟨(R u45 Z2337 45),(R Z5736 u93 93),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3395,(R Z7647 u88 88),Z3395,Z3395⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3653,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R Z959 u23 23),Z4592,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1838,(R Z5182 u78 78),Z1838,Z1838⟩,⟨Z2628,(R (R Z6767 u16 16) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z286,Z3859,Z286,Z286⟩,⟨(R u94 Z1139 94),Z4784,(R u94 Z1139 94),(R u94 Z1139 94)⟩,⟨Z2048,Z5321,Z2048,Z2048⟩,⟨(R u128 (R u120 Z2880 120) 128),Z6994,(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨Z472,(R Z4128 u78 78),Z472,Z472⟩,⟨(R u94 Z1346 94),(R Z4919 u78 78),(R u94 Z1346 94),(R u94 Z1346 94)⟩,⟨(R u107 Z2239 107),Z5508,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R Z7339 u16 16) u88 88),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4349,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u27 Z1584 27),(R Z5058 u78 78),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5763,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3454,Z7821,Z3454,Z3454⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3506,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z808,Z4466,Z808,Z808⟩,⟨(R u128 Z1658 128),(R Z5092 u78 78),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u49 Z2505 49),Z5823,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z176,Z3716,Z176,Z176⟩,⟨Z1006,Z4676,Z1006,Z1006⟩,⟨Z1886,Z5221,Z1886,Z1886⟩,⟨(R u113 Z2720 113),(R Z6823 u88 88),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u87 Z334 87),Z3885,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1213,Z4833,Z1213,Z1213⟩,⟨Z2084,Z5377,Z2084,Z2084⟩,⟨(R u60 Z2961 60),(R Z7182 u16 16),(R u60 Z2961 60),(R u60 Z2961 60)⟩⟩,⟨⟨Z512,(R Z4188 u78 78),Z512,Z512⟩,⟨(R u27 Z1416 27),Z4956,(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u45 Z2298 45),Z5630,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3300 128),Z7419,(R u128 Z3300 128),(R u128 Z3300 128)⟩⟩⟩,⟨⟨⟨Z35,Z3569,Z35,Z35⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4534 u93 93),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1755,(R (R Z5140 u78 78) u93 93),Z1755,Z1755⟩,⟨(R u49 Z2523 49),Z6007,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3765,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1038 u88 88),Z4734,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1956,(R Z5267 u93 93),Z1956,Z1956⟩,⟨(R u120 Z2773 120),(R Z6917 u16 16),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨Z372,Z4010,Z372,Z372⟩,⟨(R (R Z1301 u91 91) u93 93),Z4868,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5442,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3042 107),(R Z7299 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z573,Z4246,Z573,Z573⟩,⟨Z1451,(R Z5006 u93 93),Z1451,Z1451⟩,⟨(R u109 Z2325 109),(R Z5717 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3328,(R Z7507 u88 88),Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3617,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z925,Z4567,Z925,Z925⟩,⟨(R u43 Z1789 43),(R Z5163 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R Z6481 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z260,Z3820,Z260,Z260⟩,⟨Z1101,(R Z4762 u78 78),Z1101,Z1101⟩,⟨Z1993,Z5296,Z1993,Z1993⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6940,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4082,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1330 u30 30),Z4903,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨(R u43 Z2212 43),Z5473,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u45 Z3119 45),(R Z7321 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z616,(R Z4328 u93 93),Z616,Z616⟩,⟨(R u94 (R (R Z1566 u78 78) u93 93) 94),Z5031,(R u94 (R (R Z1566 u78 78) u93 93) 94),(R u94 (R (R Z1566 u78 78) u93 93) 94)⟩,⟨(R u109 Z2357 109),(R Z5742 u93 93),(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨Z3415,(R Z7662 u88 88),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z141,Z3671,Z141,Z141⟩,⟨Z989,Z4616,Z989,Z989⟩,⟨Z1844,Z5193,Z1844,Z1844⟩,⟨(R u60 Z2643 60),(R Z6774 u16 16),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨Z296,Z3863,Z296,Z296⟩,⟨(R u87 Z1185 87),Z4797,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2053,(R Z5341 u93 93),Z2053,Z2053⟩,⟨(R u49 Z2902 49),Z7023,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z480,(R (R Z4148 u78 78) u93 93),Z480,Z480⟩,⟨(R u94 Z1351 94),Z4924,(R u94 Z1351 94),(R u94 Z1351 94)⟩,⟨(R u43 Z2243 43),(R Z5601 u93 93),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u94 Z3193 94),(R Z7355 u16 16),(R u94 Z3193 94),(R u94 Z3193 94)⟩⟩,⟨⟨(R (R Z695 u16 16) u30 30),Z4361,(R (R Z695 u16 16) u30 30),(R (R Z695 u16 16) u30 30)⟩,⟨(R Z1596 u23 23),(R Z5064 u78 78),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R Z2457 u16 16),Z5769,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3460⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3525,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z812,(R Z4515 u93 93),Z812,Z812⟩,⟨(R u128 Z1670 128),(R Z5101 u78 78),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u113 Z2509 113),Z5831,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z182,Z3722,Z182,Z182⟩,⟨Z1017,Z4691,Z1017,Z1017⟩,⟨Z1890,Z5240,Z1890,Z1890⟩,⟨Z2742,Z6842,Z2742,Z2742⟩⟩,⟨⟨Z341,Z3946,Z341,Z341⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z4851 u93 93),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨Z2088,Z5392,Z2088,Z2088⟩,⟨Z2978,Z7192,Z2978,Z2978⟩⟩,⟨⟨(R u43 Z525 43),(R Z4210 u93 93),(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R u60 (R u27 Z1420 27) 60),Z4965,(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u45 Z2306 45),Z5638,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u128 (R u120 Z3310 120) 128),(R Z7430 u88 88),(R u128 (R u120 Z3310 120) 128),(R u128 (R u120 Z3310 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3575,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4548 u93 93),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1770,(R (R Z5146 u78 78) u93 93),Z1770,Z1770⟩,⟨(R u49 Z2527 49),(R (R Z6245 u16 16) u88 88),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3773,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1062,Z4741,Z1062,Z1062⟩,⟨Z1964,Z5271,Z1964,Z1964⟩,⟨Z2779,(R Z6921 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z380,Z4026,Z380,Z380⟩,⟨(R (R Z1306 u91 91) u93 93),Z4878,(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨Z2155,(R Z5457 u93 93),Z2155,Z2155⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7303 u16 16),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z588 u16 16),Z4274,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1461 u91 91) u124 124),Z5012,(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨Z2329,(R Z5724 u93 93),Z2329,Z2329⟩,⟨Z3357,(R Z7570 u88 88),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z88,Z3632,Z88,Z88⟩,⟨Z931,Z4571,Z931,Z931⟩,⟨(R u43 Z1804 43),(R Z5170 u78 78),(R u43 Z1804 43),(R u43 Z1804 43)⟩,⟨(R u49 Z2576 49),(R Z6715 u16 16),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z265,Z3837,Z265,Z265⟩,⟨Z1108,Z4769,Z1108,Z1108⟩,⟨Z2017,Z5302,Z2017,Z2017⟩,⟨(R u120 Z2821 120),Z6963,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u65 Z446 65),Z4092,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1336,(R Z4908 u78 78),Z1336,Z1336⟩,⟨(R u43 Z2223 43),Z5483,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u109 Z3137 109),(R Z7328 u16 16),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R u45 Z627 45),Z4332,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z5041,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,⟨(R u109 Z2363 109),Z5753,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3432,Z7744,Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z156,Z3677,Z156,Z156⟩,⟨Z993,Z4628,Z993,Z993⟩,⟨Z1858,Z5200,Z1858,Z1858⟩,⟨(R u120 Z2661 120),Z6779,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z300,Z3873,Z300,Z300⟩,⟨(R u87 Z1189 87),Z4803,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2060,Z5347,Z2060,Z2060⟩,⟨(R u113 Z2930 113),(R Z7055 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z488,(R Z4152 u78 78),Z488,Z488⟩,⟨(R u27 Z1361 27),Z4932,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2247 43),(R Z5607 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u94 Z3204 94),(R Z7359 u16 16),(R u94 Z3204 94),(R u94 Z3204 94)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4426 u93 93),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5071 u78 78),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u128 Z2475 128),Z5777,(R u128 Z2475 128),(R u128 Z2475 128)⟩,Z3465⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3548,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z822,(R Z4523 u93 93),Z822,Z822⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5119 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2513 113),Z5846,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z186,Z3741,Z186,Z186⟩,⟨Z1024,Z4705,Z1024,Z1024⟩,⟨(R u109 Z1918 109),Z5246,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2755 u56 56),Z6867,(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z348,Z3983,Z348,Z348⟩,⟨(R Z1227 u56 56),(R Z4857 u93 93),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u120 Z2092 120),Z5403,(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨Z2992,Z7246,Z2992,Z2992⟩⟩,⟨⟨(R u107 Z542 107),Z4220,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1425,Z4983,Z1425,Z1425⟩,⟨(R u45 Z2310 45),Z5652,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨Z3320,Z7445,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3591,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z905,Z4554,Z905,Z905⟩,⟨Z1775,(R Z5150 u78 78),Z1775,Z1775⟩,⟨(R u49 Z2531 49),(R Z6269 u16 16),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3799,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1067,Z4746,Z1067,Z1067⟩,⟨Z1976,Z5279,Z1976,Z1976⟩,⟨Z2801,(R Z6926 u16 16),Z2801,Z2801⟩⟩,⟨⟨Z392,Z4044,Z392,Z392⟩,⟨Z1311,Z4884,Z1311,Z1311⟩,⟨Z2178,(R Z5463 u93 93),Z2178,Z2178⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R Z7309 u16 16),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨Z594,Z4294,Z594,Z594⟩,⟨Z1477,Z5016,Z1477,Z1477⟩,⟨(R u45 Z2333 45),(R Z5730 u93 93),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3382,(R Z7633 u88 88),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3639,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨Z936,Z4583,Z936,Z936⟩,⟨(R u107 Z1819 107),(R Z5176 u78 78),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2591 49),Z6758,(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z276,Z3848,Z276,Z276⟩,⟨(R u94 Z1129 94),Z4778,(R u94 Z1129 94),(R u94 Z1129 94)⟩,⟨Z2043,(R Z5316 u93 93),Z2043,Z2043⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z6976 u88 88),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z460,Z4104,Z460,Z460⟩,⟨(R u94 Z1340 94),(R Z4913 u78 78),(R u94 Z1340 94),(R u94 Z1340 94)⟩,⟨(R u107 Z2230 107),Z5497,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R Z3153 u93 93),(R (R Z7335 u16 16) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R u45 Z634 45),Z4339,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1576,Z5049,Z1576,Z1576⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5759,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3437,Z7750,Z3437,Z3437⟩⟩⟩,⟨⟨⟨Z161,Z3684,Z161,Z161⟩,⟨Z997,Z4648,Z997,Z997⟩,⟨Z1863,Z5207,Z1863,Z1863⟩,⟨(R u120 Z2673 120),Z6788,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨Z318,Z3877,Z318,Z318⟩,⟨(R u87 Z1193 87),Z4811,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2076,(R Z5365 u93 93),Z2076,Z2076⟩,⟨(R u60 Z2947 60),(R Z7062 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z500,(R Z4166 u78 78),Z500,Z500⟩,⟨(R u27 Z1372 27),Z4939,(R u27 Z1372 27),(R u27 Z1372 27)⟩,⟨(R u43 Z2251 43),Z5611,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7383 u16 16),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩,⟨⟨Z750,Z4440,Z750,Z750⟩,⟨(R (R Z1647 u30 30) u64 64),(R (R Z5077 u78 78) u93 93),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2483,Z5788,Z2483,Z2483⟩,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3500,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z774,Z4451,Z774,Z774⟩,⟨(R u94 Z1652 94),(R Z5086 u78 78),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u49 Z2497 49),Z5810,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z172,Z3712,Z172,Z172⟩,⟨Z1002,Z4673,Z1002,Z1002⟩,⟨Z1882,Z5216,Z1882,Z1882⟩,⟨(R u49 Z2694 49),Z6812,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z331,Z3882,Z331,Z331⟩,⟨(R (R u87 Z1198 87) u88 88),Z4830,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u120 Z2081 120),Z5373,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u60 Z2958 60),(R Z7175 u16 16),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4184 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R (R u27 Z1385 27) u59 59),Z4947,(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u107 Z2273 107),Z5624,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u128 Z3294 128),Z7406,(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3559,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z829 u78 78),(R Z4531 u93 93),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1742,(R Z5126 u78 78),Z1742,Z1742⟩,⟨(R u113 Z2520 113),Z5868,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z193,Z3762,Z193,Z193⟩,⟨Z1035,Z4731,Z1035,Z1035⟩,⟨Z1949,(R Z5262 u93 93),Z1949,Z1949⟩,⟨Z2770,(R Z6885 u16 16),Z2770,Z2770⟩⟩,⟨⟨Z363,(R Z4005 u93 93),Z363,Z363⟩,⟨(R u27 Z1267 27),Z4863,(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5435,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2997,(R (R Z7295 u16 16) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z565,Z4234,Z565,Z565⟩,⟨(R u60 Z1432 60),(R Z5002 u93 93),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u109 Z2316 109),(R Z5712 u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3325,Z7464,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3614,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z922,Z4564,Z922,Z922⟩,⟨Z1781,(R Z5158 u78 78),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z6453 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z251,Z3816,Z251,Z251⟩,⟨Z1096,(R Z4755 u78 78),Z1096,Z1096⟩,⟨Z1990,Z5290,Z1990,Z1990⟩,⟨(R (R Z2812 u23 23) u56 56),Z6933,(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨(R Z404 u88 88),Z4072,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨Z1322,Z4893,Z1322,Z1322⟩,⟨Z2205,Z5468,Z2205,Z2205⟩,⟨(R u45 Z3113 45),(R Z7317 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z613,Z4312,Z613,Z613⟩,⟨(R u94 Z1558 94),Z5024,(R u94 Z1558 94),(R u94 Z1558 94)⟩,⟨(R u45 Z2338 45),(R Z5737 u93 93),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3399,(R Z7648 u88 88),Z3399,Z3399⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3654,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z968 87),Z4596,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1840,(R Z5185 u78 78),Z1840,Z1840⟩,⟨(R u60 Z2636 60),(R Z6769 u16 16),(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨Z289,Z3860,Z289,Z289⟩,⟨Z1140,(R Z4788 u93 93),Z1140,Z1140⟩,⟨Z2049,Z5322,Z2049,Z2049⟩,⟨(R u128 (R u120 Z2883 120) 128),Z6995,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨Z475,(R Z4138 u78 78),Z475,Z475⟩,⟨Z1348,(R Z4920 u78 78),Z1348,Z1348⟩,⟨(R u107 Z2240 107),(R Z5598 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R (R Z3182 u30 30) u64 64),(R (R Z7341 u16 16) u88 88),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩,⟨⟨(R (R Z692 u16 16) u30 30),Z4350,(R (R Z692 u16 16) u30 30),(R (R Z692 u16 16) u30 30)⟩,⟨(R u27 Z1585 27),(R Z5060 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5766,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3455⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z809,Z4468,Z809,Z809⟩,⟨(R u94 Z1663 94),(R Z5093 u78 78),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u113 Z2506 113),Z5826,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z178,Z3718,Z178,Z178⟩,⟨Z1007,Z4688,Z1007,Z1007⟩,⟨Z1887,(R Z5236 u93 93),Z1887,Z1887⟩,⟨(R u113 Z2725 113),(R Z6824 u88 88),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z335,Z3886,Z335,Z335⟩,⟨Z1215,Z4836,Z1215,Z1215⟩,⟨(R u120 Z2085 120),Z5380,(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u60 Z2962 60),(R Z7184 u16 16),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨(R u43 Z516 43),Z4190,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨(R u60 (R u27 Z1417 27) 60),Z4958,(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u45 Z2299 45),Z5631,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 (R u120 Z3304 120) 128),(R Z7424 u88 88),(R u128 (R u120 Z3304 120) 128),(R u128 (R u120 Z3304 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3570,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4535 u93 93),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1756,(R (R Z5141 u78 78) u93 93),Z1756,Z1756⟩,⟨(R u49 Z2524 49),Z6008,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3767,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R Z1040 u88 88),Z4736,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1959,Z5268,Z1959,Z1959⟩,⟨(R u120 Z2774 120),(R Z6918 u16 16),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R Z374 u16 16),Z4012,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨(R (R Z1302 u91 91) u93 93),Z4870,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5454 u93 93),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7300 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z579,Z4248,Z579,Z579⟩,⟨Z1453,(R Z5007 u93 93),Z1453,Z1453⟩,⟨(R u109 Z2326 109),(R Z5719 u93 93),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3333,(R Z7510 u88 88),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3618,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z926,Z4568,Z926,Z926⟩,⟨(R u43 Z1792 43),(R Z5164 u78 78),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),Z6545,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z261,Z3821,Z261,Z261⟩,⟨Z1102,(R Z4763 u78 78),Z1102,Z1102⟩,⟨Z1994,Z5297,Z1994,Z1994⟩,⟨(R u120 Z2818 120),Z6942,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4084,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨(R Z1333 u30 30),(R Z4904 u78 78),(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨(R u43 Z2214 43),Z5476,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u45 Z3121 45),(R Z7322 u16 16),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z617,Z4329,Z617,Z617⟩,⟨(R u94 (R (R Z1568 u78 78) u93 93) 94),Z5034,(R u94 (R (R Z1568 u78 78) u93 93) 94),(R u94 (R (R Z1568 u78 78) u93 93) 94)⟩,⟨(R u109 Z2358 109),(R Z5745 u93 93),(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3417,(R Z7663 u88 88),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z146,Z3672,Z146,Z146⟩,⟨Z990,Z4620,Z990,Z990⟩,⟨Z1847,Z5195,Z1847,Z1847⟩,⟨(R u60 Z2648 60),(R Z6775 u16 16),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨(R Z297 u78 78),Z3864,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1186 87),Z4798,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2054,Z5342,Z2054,Z2054⟩,⟨(R Z2916 u59 59),Z7025,(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨Z483,(R Z4149 u78 78),Z483,Z483⟩,⟨(R u94 Z1352 94),(R Z4926 u93 93),(R u94 Z1352 94),(R u94 Z1352 94)⟩,⟨(R u43 Z2244 43),(R Z5602 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u128 (R u94 Z3197 94) 128),(R Z7356 u16 16),(R u128 (R u94 Z3197 94) 128),(R u128 (R u94 Z3197 94) 128)⟩⟩,⟨⟨(R Z696 u30 30),Z4362,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨(R u87 Z1606 87),(R Z5065 u78 78),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R (R Z2458 u16 16) u64 64),Z5772,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,Z3462⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3545,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z813,(R Z4516 u93 93),Z813,Z813⟩,⟨Z1678,(R (R Z5116 u78 78) u93 93),Z1678,Z1678⟩,⟨(R u113 Z2510 113),Z5837,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z183,Z3733,Z183,Z183⟩,⟨Z1018,Z4692,Z1018,Z1018⟩,⟨(R u45 Z1892 45),Z5241,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2743,Z6843,Z2743,Z2743⟩⟩,⟨⟨(R u87 Z343 87),Z3954,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4852 u93 93),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R u120 Z2089 120),Z5395,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨Z2982,Z7200,Z2982,Z2982⟩⟩,⟨⟨(R u43 Z530 43),(R Z4211 u93 93),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨(R u27 Z1421 27),(R Z4980 u93 93),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u45 Z2307 45),Z5642,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u128 (R Z3313 u124 124) 128),Z7434,(R u128 (R Z3313 u124 124) 128),(R u128 (R Z3313 u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3578,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4550 u93 93),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1771,(R (R Z5147 u78 78) u93 93),Z1771,Z1771⟩,⟨(R u49 Z2528 49),(R Z6253 u16 16),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3774,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R Z1063 u23 23),Z4742,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1965,Z5272,Z1965,Z1965⟩,⟨Z2780,(R Z6922 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z381,Z4028,Z381,Z381⟩,⟨Z1307,Z4881,Z1307,Z1307⟩,⟨Z2175,(R Z5458 u93 93),Z2175,Z2175⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7305 u16 16),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨(R Z590 u16 16),Z4276,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1462 u91 91) u124 124),Z5013,(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u45 Z2330 45),(R Z5725 u93 93),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3359,(R Z7574 u88 88),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3633,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z932,Z4572,Z932,Z932⟩,⟨Z1807,(R Z5171 u78 78),Z1807,Z1807⟩,⟨(R u49 Z2578 49),Z6725,(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨Z267,Z3842,Z267,Z267⟩,⟨Z1111,Z4771,Z1111,Z1111⟩,⟨Z2018,Z5305,Z2018,Z2018⟩,⟨(R u120 (R u87 Z2822 87) 120),Z6967,(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨(R u65 Z449 65),Z4096,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1337,(R (R Z4910 u78 78) u93 93),Z1337,Z1337⟩,⟨(R (R u43 Z2225 43) u59 59),Z5486,(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u109 Z3139 109),(R Z7330 u16 16),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R u45 Z628 45),Z4336,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1572,Z5042,Z1572,Z1572⟩,⟨(R Z2381 u78 78),Z5754,(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3433,Z7745,Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z158,Z3680,Z158,Z158⟩,⟨Z994,Z4632,Z994,Z994⟩,⟨Z1859,Z5202,Z1859,Z1859⟩,⟨(R u120 Z2666 120),(R Z6781 u88 88),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨Z305,Z3874,Z305,Z305⟩,⟨(R u87 Z1190 87),Z4804,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2062,Z5350,Z2062,Z2062⟩,⟨(R u113 Z2934 113),(R (R Z7056 u16 16) u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z489,(R Z4156 u78 78),Z489,Z489⟩,⟨(R u27 Z1362 27),Z4935,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u60 (R u43 Z2248 43) 60),Z5608,(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3211,(R Z7360 u16 16),Z3211,Z3211⟩⟩,⟨⟨(R Z747 u16 16),(R Z4428 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1625,(R Z5072 u78 78),Z1625,Z1625⟩,⟨(R u128 Z2477 128),Z5778,(R u128 Z2477 128),(R u128 Z2477 128)⟩,Z3467⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3551,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z824 u78 78),(R Z4524 u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5120 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2515 113),Z5852,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z187,Z3756,Z187,Z187⟩,⟨Z1025,Z4706,Z1025,Z1025⟩,⟨(R u109 Z1924 109),(R Z5258 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2756 u56 56),Z6869,(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z353,Z3984,Z353,Z353⟩,⟨Z1254,(R Z4858 u93 93),Z1254,Z1254⟩,⟨Z2093,Z5407,Z2093,Z2093⟩,⟨(R Z2993 u124 124),Z7249,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u107 Z545 107),Z4224,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1426 60),Z4985,(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2311 45),(R Z5708 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3321,Z7447,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3593,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z906,Z4556,Z906,Z906⟩,⟨Z1777,(R Z5151 u78 78),Z1777,Z1777⟩,⟨(R u49 Z2532 49),(R Z6273 u16 16),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3800,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1071 87),Z4749,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1982,Z5280,Z1982,Z1982⟩,⟨Z2804,(R Z6927 u16 16),Z2804,Z2804⟩⟩,⟨⟨(R Z400 u88 88),Z4048,(R Z400 u88 88),(R Z400 u88 88)⟩,⟨Z1315,Z4887,Z1315,Z1315⟩,⟨Z2201,Z5464,Z2201,Z2201⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7310 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨Z602,Z4295,Z602,Z602⟩,⟨(R Z1489 u30 30),Z5019,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u45 Z2334 45),(R Z5731 u93 93),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3385,(R Z7644 u88 88),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3641,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u27 Z944 27),Z4584,(R u27 Z944 27),(R u27 Z944 27)⟩,⟨(R u107 Z1827 107),(R Z5177 u78 78),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2605 113),(R Z6764 u16 16),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z277,Z3849,Z277,Z277⟩,⟨(R u94 Z1130 94),Z4779,(R u94 Z1130 94),(R u94 Z1130 94)⟩,⟨Z2044,Z5317,Z2044,Z2044⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z6977 u88 88),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨Z466,Z4116,Z466,Z466⟩,⟨Z1343,(R Z4914 u78 78),Z1343,Z1343⟩,⟨(R u107 Z2232 107),Z5498,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3158,(R (R Z7336 u16 16) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R u45 Z637 45),Z4340,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u27 Z1578 27),Z5050,(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5760,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3439,Z7755,Z3439,Z3439⟩⟩⟩,⟨⟨⟨Z164,Z3688,Z164,Z164⟩,⟨Z998,Z4652,Z998,Z998⟩,⟨Z1866,(R Z5211 u93 93),Z1866,Z1866⟩,⟨(R Z2678 u124 124),(R Z6794 u88 88),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R Z321 u23 23),Z3878,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1194 87),Z4812,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2077,(R Z5367 u93 93),Z2077,Z2077⟩,⟨(R u60 Z2949 60),Z7150,(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨Z501,(R Z4168 u78 78),Z501,Z501⟩,⟨(R u27 Z1374 27),(R Z4941 u93 93),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5612,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R Z3237 u59 59),(R Z7386 u16 16),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩,⟨⟨Z758,Z4444,Z758,Z758⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5078 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u49 Z2490 49),Z5795,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3493⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36608 ok36608)
