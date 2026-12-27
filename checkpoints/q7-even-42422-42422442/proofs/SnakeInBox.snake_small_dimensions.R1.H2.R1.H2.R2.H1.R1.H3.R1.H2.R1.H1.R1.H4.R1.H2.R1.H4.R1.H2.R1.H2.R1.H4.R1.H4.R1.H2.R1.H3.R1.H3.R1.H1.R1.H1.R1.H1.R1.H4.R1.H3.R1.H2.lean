import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s37494 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3408159) (lf 8781713142954398154832) (lf 57349)) (node (lf 4093943821) (lf 14227767354) (lf 4093943821) (lf 4093943821)) (node (lf 1679437) (lf 950362886877184042) (lf 1679437) (lf 1679437)) (node (lf 16846266603) (lf 8560036937906308562980) (lf 16846266603) (lf 16846266603))) (node (node (lf 1646729) (lf 3359063) (lf 1646729) (lf 1646729)) (node (lf 29140480991253) (lf 8855301933377975222302) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 7674476113383164837896) (lf 132505178595533) (lf 132505178595533)) (node (lf 62129722499121) (lf 855775192826642470) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 10182981059645083369476) (lf 13087522846) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 35738222026805) (lf 9150666023434607001652) (lf 35738222026805) (lf 35738222026805)) (node (lf 16711885001) (lf 6936642381429482881036) (lf 16711885001) (lf 16711885001)) (node (lf 1040503) (lf 9003056036550084984874) (lf 1040503) (lf 1040503))) (node (node (lf 96218610196615) (lf 1135023667417153620) (lf 96218610196615) (lf 96218610196615)) (node (lf 565315) (lf 1004392886252634124) (lf 565315) (lf 565315)) (node (lf 7047258181) (lf 1153035863212032012) (lf 7047258181) (lf 7047258181)) (node (lf 9445872513899808129212) (lf 8707908135768241799218) (lf 9445872513899808129212) (lf 9445872513899808129212)))) (node (node (node (lf 2483101701) (lf 3506479) (lf 2483101701) (lf 2483101701)) (node (lf 61026049810447) (lf 113263120072776) (lf 61026049810447) (lf 61026049810447)) (node (lf 130305886871693) (lf 116011630624816) (lf 130305886871693) (lf 130305886871693)) (node (lf 139104396091627) (lf 855774093315014692) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 1155085) (lf 3162467) (lf 1155085) (lf 1155085)) (node (lf 134702859460787) (lf 8855301938875533361192) (lf 134702859460787) (lf 134702859460787)) (node (lf 1744981) (lf 6936723444023752441864) (lf 1744981) (lf 1744981)) (node (lf 9445818464107210014928) (lf 8560136018197622521894) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671546515) (lf 17047249022) (lf 10671546515) (lf 10671546515)) (node (lf 16912982196) (lf 7600959383852160712768) (lf 16912982196) (lf 16912982196)) (node (lf 1810635) (lf 747674507178983436) (lf 1810635) (lf 1810635)) (node (lf 141303956300009) (lf 114354578456624) (lf 141303956300009) (lf 141303956300009))) (node (node (lf 57727649128487) (lf 112160789856286) (lf 57727649128487) (lf 57727649128487)) (node (lf 8412634141899923931268) (lf 1062965520066510862) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449944167) (lf 7010609502809062080526) (lf 7449944167) (lf 7449944167)) (node (lf 140204310388927) (lf 1062953972912341048) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 13221798021) (lf 13221798021)) (node (lf 1071961176664260774) (lf 131955220676686) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 1695823) (lf 116011093688376) (lf 1695823) (lf 1695823)) (node (lf 62129856700463) (lf 936838887815708708) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 13892706439) (lf 3457393) (lf 13892706439) (lf 13892706439)) (node (lf 3825623063) (lf 9372026945722454507560) (lf 3825623063) (lf 3825623063)) (node (lf 974937) (lf 1062924286098276360) (lf 974937) (lf 974937)) (node (lf 68727597867061) (lf 1062942977795948586) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 918844281589432392) (lf 34638576082975) (lf 34638576082975)) (node (lf 8389402717) (lf 76969572433932) (lf 8389402717) (lf 8389402717)) (node (lf 17114833147) (lf 1062953972912341040) (lf 17114833147) (lf 17114833147))) (node (node (lf 128104447402121) (lf 11275075624) (lf 128104447402121) (lf 128104447402121)) (node (lf 44535120437257) (lf 122606552809508) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129453998121) (lf 765693304271880212) (lf 62129453998121) (lf 62129453998121)) (node (lf 1157564759124410608) (lf 9002866895261339729980) (lf 1157564759124410608) (lf 1157564759124410608)))) (node (node (node (lf 1122313) (lf 3408201) (lf 1122313) (lf 1122313)) (node (lf 3959857203) (lf 138555109113976) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125265038) (lf 1071972722408276028) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 140203773255855) (lf 8707745998485074772004) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 9530605704) (lf 3539321) (lf 9530605704) (lf 9530605704)) (node (lf 66524816023605) (lf 9371810776238875213870) (lf 66524816023605) (lf 66524816023605)) (node (lf 2023647) (lf 7674728314962298044424) (lf 2023647) (lf 2023647)) (node (lf 136905641205973) (lf 7231970447087142141994) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 319523) (lf 927851487487967304) (lf 319523) (lf 319523)) (node (lf 139650795946142) (lf 9372063014101892137072) (lf 139650795946142) (lf 139650795946142)) (node (lf 843877) (lf 1062926485121597452) (lf 843877) (lf 843877)) (node (lf 139105067245805) (lf 140753326932016) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 3288686629) (lf 139649654702126) (lf 3288686629) (lf 3288686629)) (node (lf 128107668971721) (lf 116009617195046) (lf 128107668971721) (lf 128107668971721)) (node (lf 136904835899561) (lf 846758097833099284) (lf 136904835899561) (lf 136904835899561)) (node (lf 3260681) (lf 1153051259596275772) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 1204357) (lf 3522847) (lf 9003074085033454960744) (lf 1204357)) (node (lf 1433647) (lf 16912449594) (lf 1433647) (lf 1433647)) (node (lf 44535388872717) (lf 1044951123436044330) (lf 44535388872717) (lf 44535388872717)) (node (lf 16040943819) (lf 765702100364902436) (lf 16040943819) (lf 16040943819))) (node (node (lf 1006739467) (lf 3490135) (lf 1006739467) (lf 1006739467)) (node (lf 33538930286613) (lf 783718700582027304) (lf 33538930286613) (lf 33538930286613)) (node (lf 16174948559) (lf 6125057697579801018376) (lf 16174948559) (lf 16174948559)) (node (lf 13577312605488242360368) (lf 140748628820006) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 117110136283283) (lf 1597498) (lf 117110136283283) (lf 117110136283283)) (node (lf 68723570860085) (lf 1144019866924613690) (lf 68723570860085) (lf 68723570860085)) (node (lf 761931) (lf 6272631652368769122316) (lf 761931) (lf 761931)) (node (lf 17114783987) (lf 1153052357899960362) (lf 17114783987) (lf 17114783987))) (node (node (lf 95668787273862) (lf 139651063988320) (lf 95668787273862) (lf 95668787273862)) (node (lf 1613893) (lf 122604942131212) (lf 1613893) (lf 1613893)) (node (lf 7852564549) (lf 9003074034455920082956) (lf 7852564549) (lf 7852564549)) (node (lf 14093884496544902529118) (lf 9003074055346641010738) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 4630618117) (lf 3309873) (lf 4630618117) (lf 4630618117)) (node (lf 91277957943850287122169894) (lf 136352864600136) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 121510062301325) (lf 129749620613168) (lf 121510062301325) (lf 121510062301325)) (node (lf 132507057823949) (lf 1062939679261065252) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 13758472325) (lf 3211625) (lf 13758472325) (lf 13758472325)) (node (lf 103915996881045) (lf 7527172394363048755240) (lf 103915996881045) (lf 103915996881045)) (node (lf 102762974726248130400632852) (lf 765686707202113544) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1153054011731804368) (lf 8560145025396877279270) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 10067542152) (lf 1080971123556745246) (lf 10067542152) (lf 10067542152)) (node (lf 35738356244527) (lf 918839883542921280) (lf 35738356244527) (lf 35738356244527)) (node (lf 2056415) (lf 6567806579146423091212) (lf 2056415) (lf 2056415)) (node (lf 9445854497302812360920) (lf 134148203675696) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 31339370061861) (lf 131951999451166) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302198343) (lf 950352989795991572) (lf 5302198343) (lf 5302198343)) (node (lf 16577798375) (lf 8781496933888400261134) (lf 16577798375) (lf 16577798375)) (node (lf 9445881518900173848766) (lf 1044949469739221048) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 2617319431) (lf 3375425) (lf 2617319431) (lf 2617319431)) (node (lf 3288719401) (lf 14227865684) (lf 3288719401) (lf 3288719401)) (node (lf 61028197556239) (lf 127550328823864) (lf 61028197556239) (lf 61028197556239)) (node (lf 140203907735787) (lf 140748494667812) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96217938911371) (lf 3195253) (lf 96217938911371) (lf 96217938911371)) (node (lf 11437260579666500304918) (lf 864786790262194222) (lf 11437260579666500304918) (lf 11437260579666500304918)) (node (lf 581655) (lf 936823494652919816) (lf 581655) (lf 581655)) (node (lf 112434676557187077582389300) (lf 801734195918815274) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 86441664369572064459407374) (lf 1135014320561684532) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 8523341871) (lf 954873078608461896) (lf 8523341871) (lf 8523341871)) (node (lf 14832804045) (lf 936825693676109836) (lf 14832804045) (lf 14832804045)) (node (lf 17114816747) (lf 1062957271447273520) (lf 17114816747) (lf 17114816747))) (node (node (lf 1044928033423917192) (lf 139649252048936) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135754527527676485877828) (lf 1004407181514620964) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 108807751488355205487591464) (lf 801722100888240148) (lf 108807751488355205487591464) (lf 108807751488355205487591464)) (node (lf 1157563659344281792) (lf 8707746011679214305340) (lf 1157563659344281792) (lf 1157563659344281792)))) (node (node (node (lf 1188989886728839172) (lf 3391821) (lf 1188989886728839172) (lf 1188989886728839172)) (node (lf 16241819827) (lf 7600815249972386922526) (lf 16241819827) (lf 16241819827)) (node (lf 53331750412365) (lf 1044957721847988286) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762365821102) (lf 1153035864822644772) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 13959807112) (lf 3391869) (lf 13959807112) (lf 13959807112)) (node (lf 33539064487979) (lf 1116988373153349678) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023575) (lf 8781587002582412951560) (lf 2023575) (lf 2023575)) (node (lf 139104664461493) (lf 8781496949281563050026) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 3557105701) (lf 1135017070347386952) (lf 3557105701) (lf 3557105701)) (node (lf 4362592313) (lf 1004392885984198664) (lf 4362592313) (lf 4362592313)) (node (lf 1990885) (lf 7231970430594467725324) (lf 1990885) (lf 1990885)) (node (lf 141304224719069) (lf 855781789896474674) (lf 141304224719069) (lf 141304224719069))) (node (node (lf 4093992997) (lf 112162266251316) (lf 4093992997) (lf 4093992997)) (node (lf 8560226109437932765320) (lf 122606687027238) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132506789159081) (lf 8707709960891962720276) (lf 132506789159081) (lf 132506789159081)) (node (lf 3195149) (lf 8707908142365311565886) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 1597575) (lf 3260709) (lf 1153052362329145452) (lf 1597575)) (node (lf 26941189316623) (lf 113262583201856) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 116010422517808) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 9224444023324234301610) (lf 8560054952304818077732) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 11476770955) (lf 3318163) (lf 11476770955) (lf 11476770955)) (node (lf 64325255864341) (lf 810740298346299432) (lf 64325255864341) (lf 64325255864341)) (node (lf 16174948553) (lf 6936714436824497684488) (lf 16174948553) (lf 16174948553)) (node (lf 132507192107217) (lf 936839987327336486) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 117110136283269) (lf 13423370312) (lf 117110136283269) (lf 117110136283269)) (node (lf 8389140541) (lf 1135020364117164090) (lf 8389140541) (lf 8389140541)) (node (lf 1007699) (lf 6936714439023520940044) (lf 1007699) (lf 1007699)) (node (lf 66528306077753) (lf 855781789896425520) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 126455515504774) (lf 1135043458626453624) (lf 126455515504774) (lf 126455515504774)) (node (lf 97926681115943859833552900) (lf 1004406080392364044) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241477) (lf 738668407435853838) (lf 15638241477) (lf 15638241477)) (node (lf 115457101795695841518534718) (lf 882808885621522488) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 10000343173) (lf 3424567) (lf 10000343173) (lf 10000343173)) (node (lf 131403384971431) (lf 116561923440716) (lf 131403384971431) (lf 131403384971431)) (node (lf 130305886822541) (lf 17181597744) (lf 130305886822541) (lf 130305886822541)) (node (lf 1135039063399416036) (lf 801730897383931940) (lf 1135039063399416036) (lf 1135039063399416036))) (node (node (lf 9961448981879698046982) (lf 3195245) (lf 9961448981879698046982) (lf 9961448981879698046982)) (node (lf 846776247694688404) (lf 918826689403387944) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134704470204565) (lf 8560054936911655288840) (lf 134704470204565) (lf 134704470204565)) (node (lf 16846332147) (lf 1153049059096592422) (lf 16846332147) (lf 16846332147))) (node (node (lf 14496743560) (lf 1135014319756378152) (lf 14496743560) (lf 14496743560)) (node (lf 4362592287) (lf 927847082797678656) (lf 4362592287) (lf 4362592287)) (node (lf 1728667) (lf 7231889365801174908940) (lf 1728667) (lf 1728667)) (node (lf 1153058410315186392) (lf 936852081955274800) (lf 1153058410315186392) (lf 1153058410315186392))) (node (node (lf 57728185999397) (lf 95668786282536) (lf 57728185999397) (lf 57728185999397)) (node (lf 15503843527) (lf 950350791846445092) (lf 15503843527) (lf 15503843527)) (node (lf 16040911047) (lf 6567779561946705330196) (lf 16040911047) (lf 16040911047)) (node (lf 141304359002305) (lf 1071986461069115448) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 11208302727) (lf 3506497) (lf 11208302727) (lf 11208302727)) (node (lf 62125695688745) (lf 139652204838996) (lf 62125695688745) (lf 62125695688745)) (node (lf 100949364644900102929465358) (lf 129757338239032) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 140203907735759) (lf 8560136017098110894116) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955783) (lf 3342709) (lf 113810124955783) (lf 113810124955783)) (node (lf 11437512784544167936022) (lf 954858784151781422) (lf 11437512784544167936022) (lf 11437512784544167936022)) (node (lf 1827033) (lf 7231970428395444469768) (lf 1827033) (lf 1827033)) (node (lf 136905641320661) (lf 1153019372550635562) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 999903581552459926) (lf 131954482479162) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 140200686117039) (lf 927853679867445324) (lf 140200686117039) (lf 140200686117039)) (node (lf 794719) (lf 1098955282677366796) (lf 794719) (lf 794719)) (node (lf 14020088513050675347548) (lf 1071971067906097200) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 1400875) (lf 109962840309806) (lf 1400875) (lf 1400875)) (node (lf 99135754527527676485861384) (lf 1044957720103157796) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 132506789404841) (lf 1062930883168043028) (lf 132506789404841) (lf 132506789404841)) (node (lf 3285391) (lf 8707800054874742849596) (lf 3285391) (lf 3285391)))) (node (node (node (lf 11342520455) (lf 3457359) (lf 11342520455) (lf 11342520455)) (node (lf 1482805) (lf 864777994169171998) (lf 1482805) (lf 1482805)) (node (lf 62128917192783) (lf 140753059438696) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946281) (lf 1153052357497307172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 10403094675) (lf 3539325) (lf 10403094675) (lf 10403094675)) (node (lf 67623924949035) (lf 7822284277342989189172) (lf 67623924949035) (lf 67623924949035)) (node (lf 5973385289) (lf 1153052355618258952) (lf 5973385289) (lf 5973385289)) (node (lf 9298276040563618513076) (lf 8707718980185845383210) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 98967322140804) (lf 112163273048140) (lf 98967322140804) (lf 98967322140804)) (node (lf 4362575921) (lf 122604673761288) (lf 4362575921) (lf 4362575921)) (node (lf 1892547) (lf 8781496932788888633356) (lf 1892547) (lf 1892547)) (node (lf 141304224522429) (lf 140749434191922) (lf 141304224522429) (lf 141304224522429))) (node (node (lf 7315365931) (lf 131953475846196) (lf 7315365931) (lf 7315365931)) (node (lf 1663051) (lf 1062965521677123622) (lf 1663051) (lf 1663051)) (node (lf 8855486620552901755048) (lf 8781713109969049321492) (lf 8855486620552901755048) (lf 8855486620552901755048)) (node (lf 3260687) (lf 1153049061109858372) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 873778601320824964) (lf 3309863) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 34637770743847) (lf 136352327729216) (lf 34637770743847) (lf 34637770743847)) (node (lf 130306155323595) (lf 103359663538224) (lf 130306155323595) (lf 130306155323595)) (node (lf 8389533805) (lf 1153014974101405732) (lf 8389533805) (lf 8389533805))) (node (node (lf 13624270987) (lf 3473761) (lf 13624270987) (lf 13624270987)) (node (lf 64324987297813) (lf 864783491727310888) (lf 64324987297813) (lf 64324987297813)) (node (lf 1745107) (lf 8707601867903835865096) (lf 1745107) (lf 1745107)) (node (lf 141303419347177) (lf 140748628885542) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 253975) (lf 1597536) (lf 253975) (lf 253975)) (node (lf 12886450356) (lf 1135043453861691450) (lf 12886450356) (lf 12886450356)) (node (lf 1007643) (lf 8560027917512914272268) (lf 1007643) (lf 1007643)) (node (lf 13872496543862660726840) (lf 1098976173398310960) (lf 13872496543862660726840) (lf 13872496543862660726840))) (node (node (lf 22542605918217) (lf 98966650126366) (lf 22542605918217) (lf 22542605918217)) (node (lf 117111478853765) (lf 140751649472524) (lf 117111478853765) (lf 117111478853765)) (node (lf 15906676901) (lf 846754799298150414) (lf 15906676901) (lf 15906676901)) (node (lf 141304358953199) (lf 1071960072789655608) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11074117765) (lf 3326265) (lf 11074117765) (lf 11074117765)) (node (lf 105015105872015) (lf 138552156323916) (lf 105015105872015) (lf 105015105872015)) (node (lf 8707800064226900869260) (lf 855781791305809970) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 1135039063399366860) (lf 9002812838871671652388) (lf 1135039063399366860) (lf 1135039063399366860))) (node (node (lf 11745222795) (lf 3342703) (lf 11745222795) (lf 11745222795)) (node (lf 9002857884217955877012) (lf 9371873823335123632168) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 9002984002601856041108) (lf 846751500763267080) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 9224480056519836713138) (lf 855777391849898026) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 3959644179) (lf 900827139535339566) (lf 3959644179) (lf 3959644179)) (node (lf 69823350956063) (lf 1144019866924875840) (lf 69823350956063) (lf 69823350956063)) (node (lf 9224371956932425629850) (lf 8781415867995595816972) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 8389615675) (lf 1098981670956531760) (lf 8389615675) (lf 8389615675))) (node (node (lf 57727649128457) (lf 109962437656616) (lf 57727649128457) (lf 57727649128457)) (node (lf 1646665) (lf 116009482977316) (lf 1646665) (lf 1646665)) (node (lf 9076870068535266164902) (lf 9002749779680795328532) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 141304224751857) (lf 7231979464182001549372) (lf 141304224751857) (lf 141304224751857)))) (node (node (node (lf 13355835527) (lf 3227973) (lf 13355835527) (lf 13355835527)) (node (lf 7583834161) (lf 17046683744) (lf 7583834161) (lf 7583834161)) (node (lf 131405532684431) (lf 936852082156765244) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203773485231) (lf 8707718976887310499876) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 9597722761) (lf 3424633) (lf 9597722761) (lf 9597722761)) (node (lf 4362543145) (lf 1135002771930955822) (lf 4362543145) (lf 4362543145)) (node (lf 1728711) (lf 8781496930589865377800) (lf 1728711) (lf 1728711)) (node (lf 134706483601589) (lf 1062942977796014122) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 6510092319) (lf 105559559241763) (lf 6510092319) (lf 6510092319)) (node (lf 139650863194286) (lf 9372081008709192351820) (lf 139650863194286) (lf 139650863194286)) (node (lf 1827023) (lf 9002812825677532119052) (lf 1827023) (lf 1827023)) (node (lf 14020088509751603462204) (lf 1099005860212703280) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 15704899755) (lf 11677728814) (lf 15704899755) (lf 15704899755)) (node (lf 128107132035269) (lf 1098994318561935396) (lf 128107132035269) (lf 128107132035269)) (node (lf 136905372803301) (lf 801722101290909716) (lf 136905372803301) (lf 136905372803301)) (node (lf 3514795) (lf 8781695117560772362300) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13490004101) (lf 3342673) (lf 13490004101) (lf 13490004101)) (node (lf 64325255864371) (lf 7527136360068471586846) (lf 64325255864371) (lf 64325255864371)) (node (lf 62128917192777) (lf 140753864745076) (lf 62128917192777) (lf 62128917192777)) (node (lf 62129856913457) (lf 7010528451209908797478) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 12013756563) (lf 3441023) (lf 12013756563) (lf 12013756563)) (node (lf 94905178124558541550600218) (lf 9150485879449511854132) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 8120901705) (lf 6272559594774731063308) (lf 8120901705) (lf 8120901705)) (node (lf 9298276040562678857908) (lf 8560226092389193351210) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 125356406513796) (lf 113262784675918) (lf 125356406513796) (lf 125356406513796)) (node (lf 12953567420) (lf 1044951121154342920) (lf 12953567420) (lf 12953567420)) (node (lf 1089999768121016514) (lf 9002866868873060663308) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 139104127525053) (lf 1153024870645727282) (lf 139104127525053) (lf 139104127525053))) (node (node (lf 7315267621) (lf 12885426234) (lf 7315267621) (lf 7315267621)) (node (lf 15772262603) (lf 116009885630506) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 747687701318516772) (lf 1925227) (lf 1925227)) (node (lf 3227925) (lf 1153055658179723332) (lf 3227925) (lf 3227925)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440927) (lf 1153051260938453072) (lf 77978150488493595035746308)) (node (lf 7315365925) (lf 786490) (lf 7315365925) (lf 7315365925)) (node (lf 59928551710789) (lf 1004406082405629994) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906726091) (lf 1153012775078117412) (lf 15906726091) (lf 15906726091))) (node (node (lf 13490266249) (lf 3408215) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412517) (lf 9371810767442782191646) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027448525) (lf 8707493781512778776584) (lf 14027448525) (lf 14027448525)) (node (lf 62129454063665) (lf 936839987327270950) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10182981059645083369476) (lf 13087604776) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 4362575931) (lf 9298276004821570879540) (lf 4362575931) (lf 4362575931)) (node (lf 1777865) (lf 8707529812508821061644) (lf 1777865) (lf 1777865)) (node (lf 16712130803) (lf 1153049059365027882) (lf 16712130803) (lf 16712130803))) (node (node (lf 127005338443943) (lf 131954482479200) (lf 127005338443943) (lf 127005338443943)) (node (lf 1614019) (lf 950352989259120652) (lf 1614019) (lf 1614019)) (node (lf 7047258149) (lf 8707908114877520871436) (lf 7047258149) (lf 7047258149)) (node (lf 9335178535360133824700) (lf 8781695112063214223410) (lf 9335178535360133824700) (lf 9335178535360133824700)))) (node (node (node (lf 4630585349) (lf 3178801) (lf 4630585349) (lf 4630585349)) (node (lf 34637770711055) (lf 116561655005256) (lf 34637770711055) (lf 34637770711055)) (node (lf 130306155323589) (lf 127558314950704) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057873101) (lf 882795691481890852) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 5167489029) (lf 3195235) (lf 5167489029) (lf 5167489029)) (node (lf 99517816152213) (lf 9150449844055423057960) (lf 99517816152213) (lf 99517816152213)) (node (lf 64327135043605) (lf 7674593206973476683784) (lf 64327135043605) (lf 64327135043605)) (node (lf 1153054011731837160) (lf 8707709970787567370278) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10671546503) (lf 900827138461597726) (lf 10671546503) (lf 10671546503)) (node (lf 138551351550132) (lf 7822320312737077985344) (lf 138551351550132) (lf 138551351550132)) (node (lf 2056413) (lf 8560036924712169029644) (lf 2056413) (lf 2056413)) (node (lf 141303956283625) (lf 127550328602672) (lf 141303956283625) (lf 141303956283625))) (node (node (lf 31338833174537) (lf 113260301500446) (lf 31338833174537) (lf 31338833174537)) (node (lf 8412670170696942895236) (lf 950349691261059092) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047274535) (lf 7231970431693979353102) (lf 7047274535) (lf 7047274535)) (node (lf 9445881521099734106334) (lf 1098982770468175928) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 1071952929991475342) (lf 136353267253326) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 44535523106831) (lf 122608163455032) (lf 44535523106831) (lf 44535523106831)) (node (lf 69826438094895) (lf 1044925280483213348) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 11745353871) (lf 3482023) (lf 11745353871) (lf 11745353871)) (node (lf 7986421811) (lf 9372062974519473537064) (lf 7986421811) (lf 7986421811)) (node (lf 729111) (lf 140746615554056) (lf 729111) (lf 729111)) (node (lf 66528306044981) (lf 1071950177184907306) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 2080595983) (lf 107214464090164) (lf 2080595983) (lf 2080595983)) (node (lf 69823216705583) (lf 8855355999663247949896) (lf 69823216705583) (lf 69823216705583)) (node (lf 6241820749) (lf 846753699786522636) (lf 6241820749) (lf 6241820749)) (node (lf 16980599027) (lf 1098982770468175920) (lf 16980599027) (lf 16980599027))) (node (node (lf 128104447385737) (lf 131952670539816) (lf 128104447385737) (lf 128104447385737)) (node (lf 48933166948361) (lf 950362886474530852) (lf 48933166948361) (lf 48933166948361)) (node (lf 66527500509225) (lf 6936741465019331723284) (lf 66527500509225) (lf 66527500509225)) (node (lf 1157564759124410560) (lf 1153025970828460092) (lf 1157564759124410560) (lf 1157564759124410560)))) (node (node (node (lf 1188972292462395396) (lf 3424585) (lf 1188972292462395396) (lf 1188972292462395396)) (node (lf 3959840787) (lf 139654620758136) (lf 3959840787) (lf 3959840787)) (node (lf 8781650092016033906830) (lf 1098994320172548156) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 9372026984762366017742) (lf 9002893903664964468772) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 114358739894408) (lf 3187075) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524279119913) (lf 9371846805035894243374) (lf 66524279119913) (lf 66524279119913)) (node (lf 1826967) (lf 8707745983091911983112) (lf 1826967) (lf 1826967)) (node (lf 136905641205941) (lf 7674692304856976687146) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 352291) (lf 109964249792584) (lf 352291) (lf 352291)) (node (lf 1581121) (lf 9372081028500401651824) (lf 1581121) (lf 1581121)) (node (lf 106994141370981130044981282) (lf 1098955282677432332) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 139105067245757) (lf 140753461166128) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 4094042155) (lf 12080070708) (lf 4094042155) (lf 4094042155)) (node (lf 128107132035209) (lf 122606686961702) (lf 128107132035209) (lf 128107132035209)) (node (lf 128108474212521) (lf 1062930883168108564) (lf 128108474212521) (lf 128108474212521)) (node (lf 3293449) (lf 1153052359107919932) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1597573) (lf 3244321) (lf 1153051262549065832) (lf 1597573)) (node (lf 26941189349415) (lf 17046683706) (lf 26941189349415) (lf 26941189349415)) (node (lf 59928820162573) (lf 1062965521945559082) (lf 59928820162573) (lf 59928820162573)) (node (lf 16040943787) (lf 6936741473815424745508) (lf 16040943787) (lf 16040943787))) (node (node (lf 2885804043) (lf 3359067) (lf 2885804043) (lf 2885804043)) (node (lf 64325524332597) (lf 8855220874082240544808) (lf 64325524332597) (lf 64325524332597)) (node (lf 132505178579145) (lf 6272631650169745866760) (lf 132505178579145) (lf 132505178579145)) (node (lf 13577312604388730732592) (lf 801731996895559718) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 12147925125) (lf 12885426211) (lf 12147925125) (lf 12147925125)) (node (lf 8389107771) (lf 1135017065582231610) (lf 8389107771) (lf 8389107771)) (node (lf 1007709) (lf 738667307924226060) (lf 1007709) (lf 1007709)) (node (lf 17114783975) (lf 1153055656434892842) (lf 17114783975) (lf 17114783975))) (node (node (lf 126455515512999) (lf 1117024662070427760) (lf 126455515512999) (lf 126455515512999)) (node (lf 46734412161093) (lf 116007872430092) (lf 46734412161093) (lf 46734412161093)) (node (lf 6778560549) (lf 1153051256375050252) (lf 6778560549) (lf 6778560549)) (node (lf 14093884496544902398014) (lf 1153051258925187122) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3391797) (lf 4630683653) (lf 4630683653)) (node (lf 91277957943850287122169870) (lf 138551887888456) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 130306155323533) (lf 129757338239024) (lf 130306155323533) (lf 130306155323533)) (node (lf 139104396091597) (lf 1071946878650023972) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 112159649513604) (lf 3228009) (lf 112159649513604) (lf 112159649513604)) (node (lf 134702859460773) (lf 8855337967672552390696) (lf 134702859460773) (lf 134702859460773)) (node (lf 134704738771141) (lf 6936741458422261956616) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153054011597586640) (lf 1153025969352065062) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 118757323341960) (lf 1116999920575774750) (lf 118757323341960) (lf 118757323341960)) (node (lf 35738356244511) (lf 8855355995265201438784) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 765688906225369100) (lf 1826971) (lf 1826971)) (node (lf 1153058410315284712) (lf 17180327984) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 26940786647049) (lf 136350046027806) (lf 26940786647049) (lf 26940786647049)) (node (lf 13893181639) (lf 116008409235476) (lf 13893181639) (lf 13893181639)) (node (lf 15638257863) (lf 1153024868229808142) (lf 15638257863) (lf 15638257863)) (node (lf 9408965512754617893054) (lf 1062977062656868408) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3408193) (lf 2617368583) (lf 2617368583)) (node (lf 4362477615) (lf 131955623329876) (lf 4362477615) (lf 4362477615)) (node (lf 61028197523471) (lf 127557509644344) (lf 61028197523471) (lf 61028197523471)) (node (lf 132507192090799) (lf 7010609514903689986084) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 113810124955787) (lf 3228021) (lf 113810124955787) (lf 113810124955787)) (node (lf 11437512784544570687526) (lf 900815587818029102) (lf 11437512784544570687526) (lf 11437512784544570687526)) (node (lf 974871) (lf 1044909887320424456) (lf 974871) (lf 974871)) (node (lf 112434528969722038816768052) (lf 6936777505910978658346) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 87421577519247) (lf 1144021519816441908) (lf 87421577519247) (lf 87421577519247)) (node (lf 8523341855) (lf 1080973869248675912) (lf 8523341855) (lf 8523341855)) (node (lf 16980353237) (lf 1044912086343614476) (lf 16980353237) (lf 16980353237)) (node (lf 1144052860663513322) (lf 140750642249776) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 1044928033423917192) (lf 98967723868206) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 99135164195684672269221896) (lf 950367284521107492) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807751488355205353373736) (lf 81367618945044) (lf 108807751488355205353373736) (lf 108807751488355205353373736)) (node (lf 3162371) (lf 8781532987974186729532) (lf 3162371) (lf 3162371)))) (node (node (node (lf 1122439) (lf 3359055) (lf 1122439) (lf 1122439)) (node (lf 133052988022930) (lf 756691605259616286) (lf 133052988022930) (lf 133052988022930)) (node (lf 62127843434573) (lf 1062965523690389572) (lf 62127843434573) (lf 62127843434573)) (node (lf 9372026984762097385646) (lf 8707908128071660404772) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 13959790728) (lf 3416479) (lf 13959790728) (lf 13959790728)) (node (lf 33539064487963) (lf 9372062977818008420398) (lf 33539064487963) (lf 33539064487963)) (node (lf 9076798002143725928598) (lf 9002947931467330224136) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 139104664330421) (lf 9002857878166480322602) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 88255274414891845003001860) (lf 1144024269602144328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 4362592305) (lf 950352988990685192) (lf 4362592305) (lf 4362592305)) (node (lf 1876163) (lf 7674692288364302270476) (lf 1876163) (lf 1876163)) (node (lf 141304224719037) (lf 936846584397103154) (lf 141304224719037) (lf 141304224719037))) (node (node (lf 2885984269) (lf 113261777895476) (lf 2885984269) (lf 2885984269)) (node (lf 8560262138234951729288) (lf 950362886608748582) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 136904835670185) (lf 9002857866071852417044) (lf 136904835670185) (lf 136904835670185)) (node (lf 3244301) (lf 9003074061943710777406) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1153055660864077932) (lf 1204363)) (node (lf 61026184060967) (lf 116561118134336) (lf 61026184060967) (lf 61026184060967)) (node (lf 100344827885064449117683724) (lf 122607492284464) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 1941613) (lf 8707628904894762926116) (lf 1941613) (lf 1941613))) (node (node (lf 13624254603) (lf 3375457) (lf 13624254603) (lf 13624254603)) (node (lf 33538661720085) (lf 8855247895680004816936) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118984) (lf 7231862342004387381256) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 141303419363561) (lf 1044926379994841126) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 954862087049461892) (lf 13691805772) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 8389107765) (lf 1144030862041055290) (lf 8389107765) (lf 8389107765)) (node (lf 679963) (lf 7010501415318493364236) (lf 679963) (lf 679963)) (node (lf 13872496543863466164312) (lf 1044932977064558640) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 1384489) (lf 1144052856904466556) (lf 1384489) (lf 1384489)) (node (lf 117111747322053) (lf 950367282910494732) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638241445) (lf 6936723447322287325198) (lf 15638241445) (lf 15638241445)) (node (lf 141304358985975) (lf 936852081955274808) (lf 141304358985975) (lf 141304358985975)))) (node (node (node (lf 11074084997) (lf 3506487) (lf 11074084997) (lf 11074084997)) (node (lf 105015105904783) (lf 13690994764) (lf 105015105904783) (lf 105015105904783)) (node (lf 130306960629901) (lf 17181696048) (lf 130306960629901) (lf 130306960629901)) (node (lf 1080994218402152652) (lf 6936777502612443775012) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 9961593105863866925062) (lf 3244397) (lf 9961593105863866925062) (lf 9961593105863866925062)) (node (lf 1098981675319574692) (lf 8855355982071061905448) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 9003002018649834406084) (lf 8707628889501600137224) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16443662515) (lf 801734195516145706) (lf 16443662515) (lf 16443662515))) (node (node (lf 14496727176) (lf 1144021519011135528) (lf 14496727176) (lf 14496727176)) (node (lf 8523358271) (lf 8855365002464456196160) (lf 8523358271) (lf 8523358271)) (node (lf 2056395) (lf 7674611223571009454092) (lf 2056395) (lf 2056395)) (node (lf 1153058410180968664) (lf 1044938474622779440) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 57727112224777) (lf 98967321215016) (lf 57727112224777) (lf 57727112224777)) (node (lf 13893165191) (lf 1004393987374891044) (lf 13893165191) (lf 13893165191)) (node (lf 16040911015) (lf 738671706507608084) (lf 16040911015) (lf 16040911015)) (node (lf 141304358969585) (lf 1099008059235991608) (lf 141304358969585) (lf 141304358969585)))) (node (node (node (lf 13355786375) (lf 3522881) (lf 13355786375) (lf 13355786375)) (node (lf 62126769446959) (lf 16107044960) (lf 62126769446959) (lf 62126769446959)) (node (lf 100949364644900102929432590) (lf 17181696056) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 140203907735727) (lf 8707709969688055742500) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 113811198697607) (lf 3252619) (lf 113811198697607) (lf 113811198697607)) (node (lf 4362543157) (lf 95663954542638) (lf 4362543157) (lf 4362543157)) (node (lf 1777863) (lf 7674692286165279014920) (lf 1777863) (lf 1777863)) (node (lf 136905641320629) (lf 846770192461004842) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 999903581552459918) (lf 136352529055802) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 140200686117023) (lf 8855365009061525962828) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 140746883989516) (lf 778319) (lf 778319)) (node (lf 14020088513050675347516) (lf 140751447654448) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 3959808043) (lf 112161863598126) (lf 3959808043) (lf 3959808043)) (node (lf 128106595147973) (lf 1062965521542905892) (lf 128106595147973) (lf 128106595147973)) (node (lf 136904835915977) (lf 1071938082557001748) (lf 136904835915977) (lf 136904835915977)) (node (lf 3293443) (lf 8781587031169715273788) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13490004103) (lf 3490127) (lf 13490004103) (lf 13490004103)) (node (lf 33538930286643) (lf 1080950779504181278) (lf 33538930286643) (lf 33538930286643)) (node (lf 53331750395977) (lf 1071986467847127148) (lf 53331750395977) (lf 53331750395977)) (node (lf 62129856946257) (lf 1153055656032239652) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 12013707411) (lf 3359103) (lf 12013707411) (lf 12013707411)) (node (lf 94902964506261946789871642) (lf 864790090944610356) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 8120901717) (lf 1153055654153191432) (lf 8120901717) (lf 8120901717)) (node (lf 9298276040563618382004) (lf 7674728333653995716650) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 125356406538405) (lf 1080976073842098252) (lf 125356406538405) (lf 125356406538405)) (node (lf 4362543153) (lf 950362884595482632) (lf 4362543153) (lf 4362543153)) (node (lf 1990891) (lf 9002857861673805905932) (lf 1990891) (lf 1990891)) (node (lf 139104664527069) (lf 7010609522600271380530) (lf 139104664527069) (lf 139104664527069))) (node (node (lf 7315218445) (lf 136351522422836) (lf 7315218445) (lf 7315218445)) (node (lf 5302231115) (lf 1098994318696153126) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 9003074038853966594068) (lf 9150634525732254580904) (lf 9150634525732254580904)) (node (lf 3293455) (lf 9003074065242245660740) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 1089541) (lf 3326247) (lf 1089541) (lf 1089541)) (node (lf 25841409253391) (lf 138551351017536) (lf 25841409253391) (lf 25841409253391)) (node (lf 114912724082829) (lf 116011093688368) (lf 114912724082829) (lf 114912724082829)) (node (lf 7584194637) (lf 801730896981262372) (lf 7584194637) (lf 7584194637))) (node (node (lf 11476885643) (lf 3490145) (lf 11476885643) (lf 11476885643)) (node (lf 93091568025198314593337364) (lf 92365419659304) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728707) (lf 1153011673687425032) (lf 1728707) (lf 1728707)) (node (lf 132507057856721) (lf 7010609516003201613862) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1237139) (lf 16107724912) (lf 1237139) (lf 1237139)) (node (lf 138551351550132) (lf 1144050653250650170) (lf 138551351550132) (lf 138551351550132)) (node (lf 104576584825608356753915930) (lf 8707601870102859120652) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 13872496542763149099064) (lf 140749434142768) (lf 13872496542763149099064) (lf 13872496542763149099064))) (node (node (lf 57727112241189) (lf 10603675678) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377247941) (lf 950349690858405902) (lf 125908377247941) (lf 125908377247941)) (node (lf 16443547845) (lf 1044913185855242254) (lf 16443547845) (lf 16443547845)) (node (lf 141304358953151) (lf 1098981670956531768) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 13221601413) (lf 13221601413)) (node (lf 131404458746023) (lf 139651667968076) (lf 131404458746023) (lf 131404458746023)) (node (lf 8707854109071898132620) (lf 950363986925699122) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1957999) (lf 1153019372147982372) (lf 1957999) (lf 1957999))) (node (node (lf 13892706443) (lf 3375473) (lf 13892706443) (lf 13892706443)) (node (lf 1098981675319459988) (lf 8855392010868080934952) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002017000365523092) (lf 882780298319101960) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007157) (lf 882798990016774186) (lf 2007157) (lf 2007157))) (node (node (lf 10671579283) (lf 107214061436974) (lf 10671579283) (lf 10671579283)) (node (lf 4228341807) (lf 9298239982621621616704) (lf 4228341807) (lf 4228341807)) (node (lf 1810525) (lf 9002776796880513089548) (lf 1810525) (lf 1810525)) (node (lf 8523833459) (lf 140750105313328) (lf 8523833459) (lf 8523833459))) (node (node (lf 57728185999369) (lf 112161460944936) (lf 57728185999369) (lf 57728185999369)) (node (lf 44535120453701) (lf 122606552743972) (lf 44535120453701) (lf 44535120453701)) (node (lf 1908841) (lf 1153011674492731412) (lf 1908841) (lf 1908841)) (node (lf 141304224751809) (lf 7674701321951836094524) (lf 141304224751809) (lf 141304224751809)))) (node (node (node (lf 11208417415) (lf 3260741) (lf 11208417415) (lf 11208417415)) (node (lf 62126769446953) (lf 136355548954736) (lf 62126769446953) (lf 62126769446953)) (node (lf 8781650092566125297862) (lf 1044951124644003900) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 131407411798191) (lf 9002866882067200196644) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 14026924173) (lf 3449251) (lf 14026924173) (lf 14026924173)) (node (lf 8120705081) (lf 1144009971319914542) (lf 8120705081) (lf 8120705081)) (node (lf 2023635) (lf 9002857859474782650376) (lf 2023635) (lf 2023635)) (node (lf 139104933028069) (lf 1098971775351849002) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 19327877150) (lf 1080971125838446656) (lf 19327877150) (lf 19327877150)) (node (lf 139650863194270) (lf 1080977167783559246) (lf 139650863194270) (lf 139650863194270)) (node (lf 2089183) (lf 1153019370537369612) (lf 2089183) (lf 2089183)) (node (lf 141304224768245) (lf 140753058463792) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 128654538793098) (lf 131953073193006) (lf 128654538793098) (lf 128654538793098)) (node (lf 114912455598217) (lf 140751649669156) (lf 114912455598217) (lf 114912455598217)) (node (lf 132506789388489) (lf 6936777493816350752788) (lf 132506789388489) (lf 132506789388489)) (node (lf 3178761) (lf 1153049060572987452) (lf 3178761) (lf 3178761)))) (node (node (node (lf 11342520453) (lf 3391829) (lf 11342520453) (lf 11342520453)) (node (lf 33538661834789) (lf 7600923336363444011038) (lf 33538661834789) (lf 33538661834789)) (node (lf 12396716465226540220488) (lf 6272523563778688778248) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129856716849) (lf 1153014974235623462) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 7748434236364146507923) (lf 3473791) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 94905178115550791936065562) (lf 9150512901047276126260) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 14564368585) (lf 666609713886167052) (lf 14564368585) (lf 14564368585)) (node (lf 2023543) (lf 8707800044979138199594) (lf 2023543) (lf 2023543))) (node (node (lf 1368103) (lf 116561319559252) (lf 1368103) (lf 1368103)) (node (lf 140750441922748) (lf 1062965519663857672) (lf 140750441922748) (lf 140750441922748)) (node (lf 1876069) (lf 8707745985290935238668) (lf 1876069) (lf 1876069)) (node (lf 9445872513900345131228) (lf 8707718984583891894322) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 4094042125) (lf 13422362682) (lf 4094042125) (lf 4094042125)) (node (lf 13758980235) (lf 122606955397162) (lf 13758980235) (lf 13758980235)) (node (lf 7449976939) (lf 747687701855387684) (lf 7449976939) (lf 7449976939)) (node (lf 3277077) (lf 8707908152260916215888) (lf 3277077) (lf 3277077)))))) (node (node (node (node (node (lf 1106053) (lf 3473695) (lf 1153052360450097232) (lf 1106053)) (node (lf 7315169293) (lf 16107044922) (lf 7315169293) (lf 7315169293)) (node (lf 42336231399437) (lf 950367284923760682) (lf 42336231399437) (lf 42336231399437)) (node (lf 15906726059) (lf 765702099828031524) (lf 15906726059) (lf 15906726059))) (node (node (lf 13490266249) (lf 3424599) (lf 13490266249) (lf 13490266249)) (node (lf 64324987412501) (lf 783718698031890472) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595529) (lf 6936615357632695353352) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577312605488510992464) (lf 1044926379994775590) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 12147925139) (lf 13087653934) (lf 12147925139) (lf 12147925139)) (node (lf 68723839311931) (lf 105559559241786) (lf 68723839311931) (lf 68723839311931)) (node (lf 2040025) (lf 9002677717688710758412) (lf 2040025) (lf 2040025)) (node (lf 17114800375) (lf 9003074050948594499626) (lf 17114800375) (lf 17114800375))) (node (node (lf 127004935774343) (lf 136352529055840) (lf 127004935774343) (lf 127004935774343)) (node (lf 1630403) (lf 1004396184787566604) (lf 1630403) (lf 1630403)) (node (lf 7852630117) (lf 1153049057351761932) (lf 7852630117) (lf 7852630117)) (node (lf 9445872510601273245884) (lf 1153049059901898802) (lf 9445872510601273245884) (lf 9445872510601273245884)))) (node (node (node (lf 1409392645) (lf 3211569) (lf 1409392645) (lf 1409392645)) (node (lf 61026049777679) (lf 13422559304) (lf 61026049777679) (lf 61026049777679)) (node (lf 114912724033677) (lf 129749620514864) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104127639757) (lf 936838887815643172) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 1207006482449645572) (lf 3342691) (lf 1207006482449645572) (lf 1207006482449645572)) (node (lf 134702322573477) (lf 9298023796645367906344) (lf 134702322573477) (lf 134702322573477)) (node (lf 102762974726248130400632900) (lf 8560036922513145774088) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1085498367919587536) (lf 8781496947082539794470) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 10134659209) (lf 918841536971112478) (lf 10134659209) (lf 10134659209)) (node (lf 1564735) (lf 900825485033406528) (lf 1564735) (lf 1564735)) (node (lf 1810587) (lf 8707610877302113878028) (lf 1810587) (lf 1810587)) (node (lf 141303956283609) (lf 129749620293680) (lf 141303956283609) (lf 141303956283609))) (node (node (lf 57728185999399) (lf 116558836432926) (lf 57728185999399) (lf 57728185999399)) (node (lf 8412670172895966150788) (lf 1004392886789505044) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7449927719) (lf 7674692289463813898254) (lf 7449927719) (lf 7449927719)) (node (lf 9445881521099733975230) (lf 936856480001851448) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 1105927) (lf 3326269) (lf 1105927) (lf 1105927)) (node (lf 1071961176664260750) (lf 138552290541646) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 61028331806735) (lf 116011227922488) (lf 61028331806735) (lf 61028331806735)) (node (lf 110621361578709332567834670) (lf 1062939679261130788) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 13892837519) (lf 3506545) (lf 13892837519) (lf 13892837519)) (node (lf 4228325415) (lf 9372080988917983051816) (lf 4228325415) (lf 4228325415)) (node (lf 680007) (lf 7674647250169005228040) (lf 680007) (lf 680007)) (node (lf 66528305913909) (lf 1098971775351783466) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 2080563215) (lf 1080971125033140276) (lf 2080563215) (lf 2080563215)) (node (lf 69823216705567) (lf 927851480844189768) (lf 69823216705567) (lf 69823216705567)) (node (lf 8389369941) (lf 855760899175481356) (lf 8389369941) (lf 8389369941)) (node (lf 16980599019) (lf 936856480001851440) (lf 16980599019) (lf 16980599019))) (node (node (lf 92919873962120) (lf 136350717116456) (lf 92919873962120) (lf 92919873962120)) (node (lf 57729259970569) (lf 1004406082002976804) (lf 57729259970569) (lf 57729259970569)) (node (lf 108807751488355205487820840) (lf 8707628896098669903892) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 1157564759124345024) (lf 7674728343549600366652) (lf 1157564759124345024) (lf 1157564759124345024)))) (node (node (node (lf 9740205152082650513412) (lf 3457353) (lf 9740205152082650513412) (lf 9740205152082650513412)) (node (lf 133602810945683) (lf 139654889193596) (lf 133602810945683) (lf 133602810945683)) (node (lf 1712209) (lf 140751649865788) (lf 1712209) (lf 1712209)) (node (lf 9372026984762366017710) (lf 8560226089090658467876) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114358739894408) (lf 3219847) (lf 114358739894408) (lf 114358739894408)) (node (lf 66524816023593) (lf 918829987938271278) (lf 66524816023593) (lf 66524816023593)) (node (lf 2023623) (lf 8560226073697495678984) (lf 2023623) (lf 2023623)) (node (lf 136905641074869) (lf 8560136020396645777450) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 417827) (lf 1080973874818842696) (lf 417827) (lf 417827)) (node (lf 4362592317) (lf 9372081032898448162936) (lf 4362592317) (lf 4362592317)) (node (lf 1892581) (lf 140746884055052) (lf 1892581) (lf 1892581)) (node (lf 139105067180221) (lf 140753863868464) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 3288686605) (lf 105565196386356) (lf 3288686605) (lf 3288686605)) (node (lf 8560262142083443769540) (lf 950357389050527782) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 136905372803273) (lf 1098959680723943444) (lf 136905372803273) (lf 136905372803273)) (node (lf 3326217) (lf 1153055657642852412) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 1138823) (lf 3277089) (lf 1153052362060709992) (lf 1138823)) (node (lf 26941189349391) (lf 109964048269376) (lf 26941189349391) (lf 26941189349391)) (node (lf 59928551661581) (lf 1071972721200316458) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846250155) (lf 7010528450110397169700) (lf 16846250155) (lf 16846250155))) (node (node (lf 9597722763) (lf 3391835) (lf 9597722763) (lf 9597722763)) (node (lf 31339638464533) (lf 9371729708147047514152) (lf 31339638464533) (lf 31339638464533)) (node (lf 14027432137) (lf 738665108900970504) (lf 14027432137) (lf 14027432137)) (node (lf 132507192107241) (lf 6936777503711955402790) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 14295408773) (lf 12885450816) (lf 14295408773) (lf 14295408773)) (node (lf 4362575925) (lf 1144024264971190330) (lf 4362575925) (lf 4362575925)) (node (lf 761883) (lf 6567779557548658819084) (lf 761883) (lf 761883)) (node (lf 1144050661371822310) (lf 97860293378096) (lf 1144050661371822310) (lf 1144050661371822310))) (node (node (lf 1035923583082487942) (lf 1135039060579942512) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 97926681079912863791333380) (lf 122604942196748) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15906709733) (lf 1153052355886694412) (lf 15906709733) (lf 15906709733)) (node (lf 14093884496544365527102) (lf 1153055656971763762) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3359031) (lf 4630814725) (lf 4630814725)) (node (lf 105015105904807) (lf 139651399532616) (lf 105015105904807) (lf 105015105904807)) (node (lf 130306960629957) (lf 134154579509296) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104127590605) (lf 1098968476816900132) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1171471) (lf 3309929) (lf 1171471) (lf 1171471)) (node (lf 134702859460757) (lf 9371846801737359360040) (lf 134702859460757) (lf 134702859460757)) (node (lf 134704738771093) (lf 7231889363602151653384) (lf 134704738771093) (lf 134704738771093)) (node (lf 7852679219) (lf 8560226090190170095654) (lf 7852679219) (lf 7852679219))) (node (node (lf 14496743572) (lf 1135014319085289502) (lf 14496743572) (lf 14496743572)) (node (lf 69823350956091) (lf 9298077853035035983936) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 6936741460621285212172) (lf 1728715) (lf 1728715)) (node (lf 1153058410315284696) (lf 855787287454646320) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 57727649128485) (lf 138549069316126) (lf 57727649128485) (lf 57727649128485)) (node (lf 15503794375) (lf 950362885400789012) (lf 15503794375) (lf 15503794375)) (node (lf 15638257831) (lf 6272631656766815633428) (lf 15638257831) (lf 15638257831)) (node (lf 141304359002361) (lf 1071984262045827128) (lf 141304359002361) (lf 141304359002361)))) (node (node (node (lf 4765048839) (lf 3440961) (lf 4765048839) (lf 4765048839)) (node (lf 7583703087) (lf 136353669906516) (lf 7583703087) (lf 7583703087)) (node (lf 100949364644900102929465414) (lf 127558314950712) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 140203907735783) (lf 7231970443788607258660) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113811198697611) (lf 3277173) (lf 113811198697611) (lf 113811198697611)) (node (lf 11437512784544570687510) (lf 918829986595946542) (lf 11437512784544570687510) (lf 11437512784544570687510)) (node (lf 103367511432038938879508502) (lf 140746615619592) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 112434676543674628493180980) (lf 8707664936990316838954) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 105014032031887) (lf 107215269134394) (lf 105014032031887) (lf 105014032031887)) (node (lf 69823216607263) (lf 9372062992111659581512) (lf 69823216607263) (lf 69823216607263)) (node (lf 16980353229) (lf 1062926485121531916) (lf 16980353229) (lf 16980353229)) (node (lf 2072701) (lf 1044949469739221040) (lf 2072701) (lf 2072701))) (node (node (lf 127554691580040) (lf 11677417518) (lf 127554691580040) (lf 127554691580040)) (node (lf 99135754491495030974873608) (lf 950373881590972452) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 136905372803303) (lf 846758097833033748) (lf 136905372803303) (lf 136905372803303)) (node (lf 3219847) (lf 1153029269363392572) (lf 3219847) (lf 3219847)))) (node (node (node (lf 11342520455) (lf 3408207) (lf 11342520455) (lf 11342520455)) (node (lf 133052988022930) (lf 783713200473751582) (lf 133052988022930) (lf 133052988022930)) (node (lf 53331750412361) (lf 1062965524495695952) (lf 53331750412361) (lf 53331750412361)) (node (lf 9372022478413690945710) (lf 9003074047650059616292) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 3422724115) (lf 3441021) (lf 3422724115) (lf 3422724115)) (node (lf 67624059232307) (lf 9372080992216517935150) (lf 67624059232307) (lf 67624059232307)) (node (lf 1777753) (lf 1153035862943596552) (lf 1777753) (lf 1777753)) (node (lf 134705544077493) (lf 1153024870108856362) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 99517145063557) (lf 927853686511222860) (lf 99517145063557) (lf 99517145063557)) (node (lf 35738222010417) (lf 122604673695752) (lf 35738222010417) (lf 35738222010417)) (node (lf 1925351) (lf 8560136003903971360780) (lf 1925351) (lf 1925351)) (node (lf 141304224653533) (lf 1062947375842525234) (lf 141304224653533) (lf 141304224653533))) (node (node (lf 7315218469) (lf 116560312827956) (lf 7315218469) (lf 7315218469)) (node (lf 8560262142083443769480) (lf 950367284655325222) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 9150666052579048063176) (lf 8707908119275567382548) (lf 9150666052579048063176) (lf 9150666052579048063176)) (node (lf 3162383) (lf 1153052359242137662) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1597579) (lf 3211559) (lf 1153055660998295662) (lf 1597579)) (node (lf 34637904994319) (lf 12885688384) (lf 34637904994319) (lf 34637904994319)) (node (lf 100344827939109294114947084) (lf 14160429104) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7584194661) (lf 8781415881189735350308) (lf 7584194661) (lf 7584194661))) (node (node (lf 10403045515) (lf 3408225) (lf 10403045515) (lf 10403045515)) (node (lf 64325524299813) (lf 9150395800859894513704) (lf 64325524299813) (lf 64325524299813)) (node (lf 696403) (lf 7674584199774221926408) (lf 696403) (lf 696403)) (node (lf 132507192074449) (lf 1062940778772758566) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1237015) (lf 13826023502) (lf 1237015) (lf 1237015)) (node (lf 11658900736126696767540) (lf 131948912312378) (lf 11658900736126696767540) (lf 11658900736126696767540)) (node (lf 1007691) (lf 7231862344203410636812) (lf 1007691) (lf 1007691)) (node (lf 13872496543863466164280) (lf 1062947375842476080) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 26940786663461) (lf 92369580261406) (lf 26940786663461) (lf 26940786663461)) (node (lf 125907840344261) (lf 1062965519932293132) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443613413) (lf 6936741461720796839950) (lf 16443613413) (lf 16443613413)) (node (lf 141304358985967) (lf 1044938474622779448) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221568645) (lf 3522871) (lf 13221568645) (lf 13221568645)) (node (lf 131404458746027) (lf 131955086458956) (lf 131404458746027) (lf 131404458746027)) (node (lf 8707854109071898132676) (lf 116010422566962) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135039063399416012) (lf 7010564478907416199204) (lf 1135039063399416012) (lf 1135039063399416012))) (node (node (lf 9961593105864873598982) (lf 3211631) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 1098981675319574676) (lf 7822347321140702724136) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 8117540287063797563540) (lf 1153014972222357512) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880243) (lf 93462246850602) (lf 16577880243) (lf 16577880243))) (node (node (lf 1269787) (lf 878300895061114926) (lf 1269787) (lf 1269787)) (node (lf 35738356146207) (lf 9150512907644345892928) (lf 35738356146207) (lf 35738356146207)) (node (lf 1663131) (lf 8560054939110678544396) (lf 1663131) (lf 1663131)) (node (lf 2056315) (lf 1062952873400696880) (lf 2056315) (lf 2056315))) (node (node (lf 31339370061833) (lf 11274764328) (lf 31339370061833) (lf 31339370061833)) (node (lf 15503777927) (lf 950352990869733412) (lf 15503777927) (lf 15503777927)) (node (lf 16577781927) (lf 6936714443421567451156) (lf 16577781927) (lf 16577781927)) (node (lf 141304358969537) (lf 140753326932024) (lf 141304358969537) (lf 141304358969537)))) (node (node (node (lf 10134610055) (lf 3547567) (lf 10134610055) (lf 10134610055)) (node (lf 4362477609) (lf 16643981408) (lf 4362477609) (lf 4362477609)) (node (lf 131405666967695) (lf 950363987596787772) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507191861423) (lf 9002857874867945439268) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198828687) (lf 3375481) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639465) (lf 1080959575597203502) (lf 3825639465) (lf 3825639465)) (node (lf 2023641) (lf 8560136001704948105224) (lf 2023641) (lf 2023641)) (node (lf 139104664576213) (lf 855777391849963562) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 999903581552427150) (lf 138551552344122) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551768223) (lf 1080976068271931468) (lf 140200551768223) (lf 140200551768223)) (node (lf 1040479) (lf 801717703244398604) (lf 1040479) (lf 1040479)) (node (lf 14020088513050675216444) (lf 1062977062656868400) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 129204361715851) (lf 113261375242286) (lf 129204361715851) (lf 129204361715851)) (node (lf 114912455614601) (lf 1062972118612672548) (lf 114912455614601) (lf 114912455614601)) (node (lf 136904835915945) (lf 1098959680723877908) (lf 136904835915945) (lf 136904835915945)) (node (lf 3318163) (lf 1153035866433257532) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122437) (lf 3539279) (lf 1122437) (lf 1122437)) (node (lf 31339638579237) (lf 1144001175226892318) (lf 31339638579237) (lf 31339638579237)) (node (lf 62127843418185) (lf 1099008065611399276) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856946225) (lf 765703199339659302) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 10403111059) (lf 3383707) (lf 10403111059) (lf 10403111059)) (node (lf 94905178124558541550665770) (lf 7600959377255090946100) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 6510288969) (lf 639588116121894924) (lf 6510288969) (lf 6510288969)) (node (lf 9150688575524852891828) (lf 8560172049193664806954) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 125355601207428) (lf 1117004870861127756) (lf 125355601207428) (lf 125355601207428)) (node (lf 11806208975238779568176) (lf 950373879711924232) (lf 11806208975238779568176) (lf 11806208975238779568176)) (node (lf 1925315) (lf 1153024868095590412) (lf 1925315) (lf 1925315)) (node (lf 139104664527037) (lf 8707709977384637136946) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 4094042149) (lf 138550545711156) (lf 4094042149) (lf 4094042149)) (node (lf 5302214667) (lf 140748629106726) (lf 5302214667) (lf 5302214667)) (node (lf 9150666052579047833768) (lf 1153051256911921172) (lf 9150666052579047833768) (lf 9150666052579047833768)) (node (lf 3424531) (lf 1153051260133146692) (lf 3424531) (lf 3424531))))) (node (node (node (node (lf 872488965) (lf 3359023) (lf 872488965) (lf 872488965)) (node (lf 61026049810471) (lf 139650862661696) (lf 61026049810471) (lf 61026049810471)) (node (lf 130305886871749) (lf 122608163455024) (lf 130305886871749) (lf 130305886871749)) (node (lf 8389501005) (lf 90163711967268) (lf 8389501005) (lf 8389501005))) (node (node (lf 13624500363) (lf 3514795) (lf 13624500363) (lf 13624500363)) (node (lf 103915996995749) (lf 1144006672785031208) (lf 103915996995749) (lf 103915996995749)) (node (lf 1990867) (lf 747672308155727880) (lf 1990867) (lf 1990867)) (node (lf 141303419347153) (lf 7231970444888118886438) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1302679) (lf 16644595832) (lf 1302679) (lf 1302679)) (node (lf 138551351550132) (lf 1144052852273938490) (lf 138551351550132) (lf 138551351550132)) (node (lf 1827037) (lf 9002749775282748817420) (lf 1827037) (lf 1827037)) (node (lf 141303956300021) (lf 103358120001584) (lf 141303956300021) (lf 141303956300021))) (node (node (lf 31339370061863) (lf 105563719991326) (lf 31339370061863) (lf 31339370061863)) (node (lf 8412670172896167502018) (lf 950352989393338382) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443547813) (lf 1062927584633159694) (lf 16443547813) (lf 16443547813)) (node (lf 141304358887615) (lf 140750105313336) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 11074183301) (lf 11074183301)) (node (lf 131403384938639) (lf 116562057658446) (lf 131403384938639) (lf 131403384938639)) (node (lf 8707854107422429315212) (lf 1062965522482430002) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 69826572574799) (lf 846766893926121508) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10671480967) (lf 3408241) (lf 10671480967) (lf 10671480967)) (node (lf 4228325427) (lf 9150539916047970631720) (lf 4228325427) (lf 4228325427)) (node (lf 729171) (lf 936823494652854280) (lf 729171) (lf 729171)) (node (lf 68727329415253) (lf 936842186350526506) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671579275) (lf 1080971124630487086) (lf 10671579275) (lf 10671579275)) (node (lf 4228341791) (lf 9372062987713613070400) (lf 4228341791) (lf 4228341791)) (node (lf 6510321749) (lf 1153014972490792972) (lf 6510321749) (lf 6510321749)) (node (lf 8523833451) (lf 936853181466918960) (lf 8523833451) (lf 8523833451))) (node (node (lf 92919941079177) (lf 113260972589096) (lf 92919941079177) (lf 92919941079177)) (node (lf 57729796874311) (lf 950357388916310052) (lf 57729796874311) (lf 57729796874311)) (node (lf 66528037642313) (lf 765693303735009300) (lf 66528037642313) (lf 66528037642313)) (node (lf 141304224686273) (lf 8560145037491505184828) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 13356032135) (lf 3342661) (lf 13356032135) (lf 13356032135)) (node (lf 11216124835161333678120) (lf 138554572243056) (lf 11216124835161333678120) (lf 11216124835161333678120)) (node (lf 8191291231262545068174) (lf 1062965523153518652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452495) (lf 7674728330355460833316) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 14026924169) (lf 3473785) (lf 14026924169) (lf 14026924169)) (node (lf 8120639529) (lf 864786792409727022) (lf 8120639529) (lf 8120639529)) (node (lf 1728663) (lf 1153024867827154952) (lf 1728663) (lf 1728663)) (node (lf 139104933028053) (lf 140748897321002) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 19328139328) (lf 1144021520621748288) (lf 19328139328) (lf 19328139328)) (node (lf 1144019871287591070) (lf 9372062998708729348180) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 1826975) (lf 846753699786588172) (lf 1826975) (lf 1826975)) (node (lf 141304224768237) (lf 1071986461069115440) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15704875146) (lf 136351119769646) (lf 15704875146) (lf 15704875146)) (node (lf 128107668906181) (lf 140752454975524) (lf 128107668906181) (lf 128107668906181)) (node (lf 132506789388457) (lf 8707664924895688933396) (lf 132506789388457) (lf 132506789388457)) (node (lf 3211529) (lf 8781713131959281877052) (lf 3211529) (lf 3211529)))) (node (node (node (lf 13490004101) (lf 3424597) (lf 13490004101) (lf 13490004101)) (node (lf 33538661834773) (lf 7822284265248361283614) (lf 33538661834773) (lf 33538661834773)) (node (lf 12396716473473078771784) (lf 630578717843881992) (lf 12396716473473078771784) (lf 12396716473473078771784)) (node (lf 62129722695761) (lf 91263223595046) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 1220629) (lf 3506559) (lf 1220629) (lf 1220629)) (node (lf 94905178124557991190806554) (lf 9150539922645040398388) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 16711885013) (lf 6567707499954620760076) (lf 16711885013) (lf 16711885013)) (node (lf 8523817079) (lf 1153035865225297962) (lf 8523817079) (lf 8523817079))) (node (node (lf 3154452519) (lf 1080980471888609364) (lf 3154452519) (lf 3154452519)) (node (lf 17181450430) (lf 950340894631034892) (lf 17181450430) (lf 17181450430)) (node (lf 7315726437) (lf 1153029266142167052) (lf 7315726437) (lf 7315726437)) (node (lf 9445872513900345131196) (lf 8781505960878864318514) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 7315365937) (lf 13690830906) (lf 7315365937) (lf 7315365937)) (node (lf 13893197963) (lf 950357389318963242) (lf 13893197963) (lf 13893197963)) (node (lf 7449960491) (lf 6936723459416915230756) (lf 7449960491) (lf 7449960491)) (node (lf 3293461) (lf 8781695128555888640080) (lf 3293461) (lf 3293461)))))) (node (node (node (node (node (lf 1138821) (lf 3490079) (lf 8781713156148537688168) (lf 1138821)) (node (lf 7315365901) (lf 16643981370) (lf 7315365901) (lf 7315365901)) (node (lf 59928820162629) (lf 950373881993625642) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846282987) (lf 6567806592340562624548) (lf 16846282987) (lf 16846282987))) (node (node (lf 1138699) (lf 3473751) (lf 1138699) (lf 1138699)) (node (lf 33538930286629) (lf 7600842277067709333544) (lf 33538930286629) (lf 33538930286629)) (node (lf 14027448521) (lf 7674512142180183867400) (lf 14027448521) (lf 14027448521)) (node (lf 13577312605488510795824) (lf 1062940778772693030) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 14295408787) (lf 13087703092) (lf 14295408787) (lf 14295408787)) (node (lf 4094124085) (lf 1116998268757737530) (lf 4094124085) (lf 4094124085)) (node (lf 761939) (lf 1153002877862707212) (lf 761939) (lf 761939)) (node (lf 16712130791) (lf 1153051258388316202) (lf 16712130791) (lf 16712130791))) (node (node (lf 127005338427527) (lf 138551552344160) (lf 127005338427527) (lf 127005338427527)) (node (lf 1663171) (lf 116007872364556) (lf 1663171) (lf 1663171)) (node (lf 7315693637) (lf 8781713105571002810380) (lf 7315693637) (lf 7315693637)) (node (lf 2089087) (lf 8781713126461723738162) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3244337) (lf 2483134469) (lf 2483134469)) (node (lf 91276186993368266130636814) (lf 131954818023496) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 130306960662733) (lf 129756532932656) (lf 130306960662733) (lf 130306960662733)) (node (lf 139104396091621) (lf 1044925280483147812) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13758472331) (lf 3178857) (lf 13758472331) (lf 13758472331)) (node (lf 134702322573461) (lf 9371810772940340330536) (lf 134702322573461) (lf 134702322573461)) (node (lf 102762089264516544363790356) (lf 765686706665242632) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 1153054011731837136) (lf 1153024869840420902) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 14563844233) (lf 954870333990141982) (lf 14563844233) (lf 14563844233)) (node (lf 4362592315) (lf 8855337980866691924032) (lf 4362592315) (lf 4362592315)) (node (lf 1827019) (lf 765688905688498188) (lf 1827019) (lf 1827019)) (node (lf 141303956185305) (lf 130849266139184) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 57727112241161) (lf 10603986974) (lf 57727112241161) (lf 57727112241161)) (node (lf 1630279) (lf 950350790772703252) (lf 1630279) (lf 1630279)) (node (lf 16040927463) (lf 8707709957593427836942) (lf 16040927463) (lf 16040927463)) (node (lf 9445881521099197104318) (lf 140750642249784) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 1006706695) (lf 3350935) (lf 1006706695) (lf 1006706695)) (node (lf 1071961176664227982) (lf 139651802185806) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 43435743043599) (lf 122608297689144) (lf 43435743043599) (lf 43435743043599)) (node (lf 110620845065368920025317422) (lf 1098968476816965668) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 13892968591) (lf 3178869) (lf 13892968591) (lf 13892968591)) (node (lf 4228276263) (lf 810743594331045934) (lf 4228276263) (lf 4228276263)) (node (lf 974919) (lf 846751500763332616) (lf 974919) (lf 974919)) (node (lf 68727329169461) (lf 140748897255466) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 4228112399) (lf 1116999922052169780) (lf 4228112399) (lf 4228112399)) (node (lf 4228243487) (lf 8855365006862502707272) (lf 4228243487) (lf 4228243487)) (node (lf 8389369933) (lf 882782497342357516) (lf 8389369933) (lf 8389369933)) (node (lf 17114816755) (lf 1044942872669356080) (lf 17114816755) (lf 17114816755))) (node (node (lf 127554691580068) (lf 138549740404776) (lf 127554691580068) (lf 127554691580068)) (node (lf 57729796874249) (lf 950363985986175012) (lf 57729796874249) (lf 57729796874249)) (node (lf 108807456308923179341512744) (lf 9002776801278559600660) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 1157564758855909568) (lf 8560172059089269456956) (lf 1157564758855909568) (lf 1157564758855909568)))) (node (node (node (lf 1188989886728839174) (lf 3375437) (lf 1188989886728839174) (lf 1188989886728839174)) (node (lf 12081062034) (lf 7084306415907579953182) (lf 12081062034) (lf 12081062034)) (node (lf 44535523156041) (lf 140752455172156) (lf 44535523156041) (lf 44535523156041)) (node (lf 8855513644349823500462) (lf 8707800041680603316260) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 13959807116) (lf 3375485) (lf 13959807116) (lf 13959807116)) (node (lf 11511308769138242388008) (lf 1080959575597514798) (lf 11511308769138242388008) (lf 11511308769138242388008)) (node (lf 1630359) (lf 8707800026287440527368) (lf 1630359) (lf 1630359)) (node (lf 139104664461525) (lf 8707709972986590625834) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 1351717) (lf 1117002671837872200) (lf 1351717) (lf 1351717)) (node (lf 35738356228145) (lf 950349690455752712) (lf 35738356228145) (lf 35738356228145)) (node (lf 1925349) (lf 7010609501709550452748) (lf 1925349) (lf 1925349)) (node (lf 141304224719085) (lf 846774590507515954) (lf 141304224719085) (lf 141304224719085))) (node (node (lf 7315267627) (lf 109963242962996) (lf 7315267627) (lf 7315267627)) (node (lf 7969930299079227113608) (lf 116009617260582) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 136905372803241) (lf 140747420925972) (lf 136905372803241) (lf 136905372803241)) (node (lf 3178765) (lf 1153035866567475262) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1153055660595642472) (lf 1204359)) (node (lf 61026184060971) (lf 112163071557696) (lf 61026184060971) (lf 61026184060971)) (node (lf 100344827939109294114947140) (lf 1098994318964588586) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 7674611236765148987428) (lf 15772246187) (lf 15772246187))) (node (node (lf 10403029131) (lf 3490139) (lf 10403029131) (lf 10403029131)) (node (lf 64325255864357) (lf 7379508369780556333096) (lf 64325255864357) (lf 64325255864357)) (node (lf 16174948557) (lf 738665109437841416) (lf 16174948557) (lf 16174948557)) (node (lf 141303419363565) (lf 846767993437749286) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 14295670933) (lf 13087801408) (lf 14295670933) (lf 14295670933)) (node (lf 68723839311925) (lf 1144026463994478650) (lf 68723839311925) (lf 68723839311925)) (node (lf 680011) (lf 738667308461096972) (lf 680011) (lf 680011)) (node (lf 2039929) (lf 846774590507466800) (lf 2039929) (lf 2039929))) (node (node (lf 126455112851590) (lf 1144046259834699888) (lf 126455112851590) (lf 126455112851590)) (node (lf 97926681115941660810297348) (lf 950362884863918092) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 16443580645) (lf 1153055654421626892) (lf 16443580645) (lf 16443580645)) (node (lf 14093884494345342271550) (lf 855787287454646328) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 9463472261) (lf 3408183) (lf 9463472261) (lf 9463472261)) (node (lf 96218744414351) (lf 113263388508236) (lf 96218744414351) (lf 96218744414351)) (node (lf 121509793800333) (lf 17180549168) (lf 121509793800333) (lf 121509793800333)) (node (lf 9298240007368016167116) (lf 140748494602276) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 43433863667727) (lf 3342697) (lf 43433863667727) (lf 43433863667727)) (node (lf 134702322458773) (lf 7600977385056530694184) (lf 134702322458773) (lf 134702322458773)) (node (lf 134705007206549) (lf 7674611221371986198536) (lf 134705007206549) (lf 134705007206549)) (node (lf 16577896691) (lf 8707908129171172032550) (lf 16577896691) (lf 16577896691))) (node (node (lf 118757323341960) (lf 1080971124227833896) (lf 118757323341960) (lf 118757323341960)) (node (lf 4362592303) (lf 7822347334334842257472) (lf 4362592303) (lf 4362592303)) (node (lf 2056403) (lf 7010528436916257636364) (lf 2056403) (lf 2056403)) (node (lf 1121531563521933528) (lf 882808885621522480) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 31338833158153) (lf 139648580960286) (lf 31338833158153) (lf 31338833158153)) (node (lf 13490512007) (lf 1062965520469164052) (lf 13490512007) (lf 13490512007)) (node (lf 16577847527) (lf 738671705970737172) (lf 16577847527) (lf 16577847527)) (node (lf 141304359002353) (lf 140753058463800) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 9597689991) (lf 3473729) (lf 9597689991) (lf 9597689991)) (node (lf 35737416622121) (lf 138552693194836) (lf 35737416622121) (lf 35737416622121)) (node (lf 100948774286038799349235726) (lf 129756532932664) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132507192058031) (lf 7674692301558441803812) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911367) (lf 3309941) (lf 96217938911367) (lf 96217938911367)) (node (lf 11437512784544570589206) (lf 927837185984905262) (lf 11437512784544570589206) (lf 11437512784544570589206)) (node (lf 1777875) (lf 7010609499510527197192) (lf 1777875) (lf 1777875)) (node (lf 139104933028083) (lf 9002812842170206535722) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 999886538786652302) (lf 13087014970) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 106115691307167) (lf 9372081006510169096264) (lf 106115691307167) (lf 106115691307167)) (node (lf 138553297895628) (lf 1071933684510490636) (lf 138553297895628) (lf 138553297895628)) (node (lf 68727329366077) (lf 1062963868517138480) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 127554691563656) (lf 105564793733166) (lf 127554691563656) (lf 127554691563656)) (node (lf 99135754527527676485877768) (lf 1044951123033391140) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132506789404873) (lf 1044916484390125588) (lf 132506789404873) (lf 132506789404873)) (node (lf 3252619) (lf 8560226102284798001212) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13490004103) (lf 3440975) (lf 13490004103) (lf 13490004103)) (node (lf 16241811602) (lf 7084333437505344225310) (lf 16241811602) (lf 16241811602)) (node (lf 62127843434569) (lf 1062977069569114216) (lf 62127843434569) (lf 62127843434569)) (node (lf 1974385) (lf 1153051257985663012) (lf 1974385) (lf 1974385))) (node (node (lf 82814444134824463330082835) (lf 3506557) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 34638576050203) (lf 954862082686664756) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510288981) (lf 1153051256106614792) (lf 6510288981) (lf 6510288981)) (node (lf 9298276040563618513108) (lf 8560145027595900534826) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 125906229469349) (lf 954875284275494988) (lf 125906229469349) (lf 125906229469349)) (node (lf 4362575929) (lf 116007603994632) (lf 4362575929) (lf 4362575929)) (node (lf 1990887) (lf 8707709956493916209164) (lf 1990887) (lf 1990887)) (node (lf 141304224653501) (lf 1098976173398360114) (lf 141304224653501) (lf 141304224653501))) (node (node (lf 4093992973) (lf 12080382004) (lf 4093992973) (lf 4093992973)) (node (lf 8560262142083443753096) (lf 1044957720237375526) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 9150666052579048063144) (lf 8781695095570539806740) (lf 9150666052579048063144) (lf 9150666052579048063144)) (node (lf 3244303) (lf 8560226106682844512324) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 1597587) (lf 3227943) (lf 1597587) (lf 1597587)) (node (lf 61026184060943) (lf 131954281152576) (lf 61026184060943) (lf 61026184060943)) (node (lf 100344827939109294114897932) (lf 14965735472) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 68727060930637) (lf 9002776810074652622884) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 11476787339) (lf 3440993) (lf 11476787339) (lf 11476787339)) (node (lf 64325524299797) (lf 9371756729744811786280) (lf 64325524299797) (lf 64325524299797)) (node (lf 679955) (lf 8560027915313891016712) (lf 679955) (lf 679955)) (node (lf 141303419363537) (lf 1098969576328593446) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 188435) (lf 14228676692) (lf 188435) (lf 188435)) (node (lf 139101174472885) (lf 138546787385402) (lf 139101174472885) (lf 139101174472885)) (node (lf 614427) (lf 7674584201973245181964) (lf 614427) (lf 614427)) (node (lf 13872496543863466033208) (lf 1071954575231434800) (lf 13872496543863466033208) (lf 13872496543863466033208))) (node (node (lf 31338833174565) (lf 95668115193886) (lf 31338833174565) (lf 31338833174565)) (node (lf 112713432342661) (lf 1098994316951322636) (lf 112713432342661) (lf 112713432342661)) (node (lf 15906676933) (lf 1153014972625010702) (lf 15906676933) (lf 15906676933)) (node (lf 141304358985919) (lf 1062952873400696888) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10000375941) (lf 3277113) (lf 10000375941) (lf 10000375941)) (node (lf 131403384971407) (lf 136353133035596) (lf 131403384971407) (lf 131403384971407)) (node (lf 8117504253868195217548) (lf 950362887414054962) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135037413930598604) (lf 8707664933691781955620) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10671480971) (lf 3285391) (lf 10671480971) (lf 10671480971)) (node (lf 1098977826827436180) (lf 8855364989270316662824) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 9003002018649834406036) (lf 74770549178376) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 16846315699) (lf 846770192460939306) (lf 16846315699) (lf 16846315699))) (node (node (lf 3959676955) (lf 107214061125678) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 954868680561950784) (lf 69823350956079) (lf 69823350956079)) (node (lf 2056347) (lf 8707628891700623392780) (lf 2056347) (lf 2056347)) (node (lf 8523849851) (lf 1071960072789655600) (lf 8523849851) (lf 8523849851))) (node (node (lf 57728186064937) (lf 105564391079976) (lf 57728186064937) (lf 57728186064937)) (node (lf 8486430125394151096454) (lf 1004396186398179364) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15503777959) (lf 8707601874500905631764) (lf 15503777959) (lf 15503777959)) (node (lf 141304358904001) (lf 140753863868472) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 11208351879) (lf 3195205) (lf 11208351879) (lf 11208351879)) (node (lf 7583703081) (lf 16912449632) (lf 7583703081) (lf 7583703081)) (node (lf 131405532717199) (lf 950367286131720252) (lf 131405532717199) (lf 131405532717199)) (node (lf 140203773485263) (lf 1153024869706203172) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7600842271574514024582) (lf 3408249) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 8120639541) (lf 1116988373153038382) (lf 8120639541) (lf 8120639541)) (node (lf 1777815) (lf 8707709954294892953608) (lf 1777815) (lf 1777815)) (node (lf 139104664576181) (lf 936842186350592042) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 8191210140077751713934) (lf 139651063988282) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 105565935485086) (lf 9372062994310682837068) (lf 105565935485086) (lf 105565935485086)) (node (lf 778271) (lf 8707664920497642422284) (lf 778271) (lf 778271)) (node (lf 14020088513050138345532) (lf 1071984262045827120) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 11678343306) (lf 116559910174766) (lf 11678343306) (lf 11678343306)) (node (lf 128106595147913) (lf 1071972720797663268) (lf 128106595147913) (lf 128106595147913)) (node (lf 128108608430249) (lf 140747420860436) (lf 128108608430249) (lf 128108608430249)) (node (lf 3350935) (lf 8707908141265799938108) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11342520453) (lf 3293521) (lf 11342520453) (lf 11342520453)) (node (lf 31339638579221) (lf 7379562407478526738462) (lf 31339638579221) (lf 31339638579221)) (node (lf 62128917192781) (lf 140753327874156) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856913489) (lf 6936741474914936373286) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013723795) (lf 3408255) (lf 12013723795) (lf 12013723795)) (node (lf 94905178124558541550665754) (lf 8855337974269622157364) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 8120967257) (lf 6051198665889813790732) (lf 8120967257) (lf 8120967257)) (node (lf 9298262528114529304756) (lf 1153029268155433002) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 1026919682362613892) (lf 1135019269370642508) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 141300197744829) (lf 1004417075240370184) (lf 141300197744829) (lf 141300197744829)) (node (lf 1990851) (lf 8707718963693170966540) (lf 1990851) (lf 1990851)) (node (lf 139104664395965) (lf 9002857882564526833714) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 3288637453) (lf 139650057355316) (lf 3288637453) (lf 3288637453)) (node (lf 13893214411) (lf 140751649685542) (lf 13893214411) (lf 13893214411)) (node (lf 9150666052578913616040) (lf 1153055654958497812) (lf 9150666052578913616040) (lf 9150666052578913616040)) (node (lf 3195157) (lf 1153052359644790852) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1409359877) (lf 3457327) (lf 1409359877) (lf 1409359877)) (node (lf 34637770743823) (lf 112163608428616) (lf 34637770743823) (lf 34637770743823)) (node (lf 112713566560397) (lf 122608297689136) (lf 112713566560397) (lf 112713566560397)) (node (lf 110016824881924623630630988) (lf 846766893926055972) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 7453250302387237781643) (lf 3539297) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 103915996995733) (lf 864783493874843688) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728659) (lf 747672308692598792) (lf 1728659) (lf 1728659)) (node (lf 141303419314385) (lf 7674692302657953431590) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 1237127) (lf 16913031292) (lf 1237127) (lf 1237127)) (node (lf 16913006781) (lf 7527172407557188288576) (lf 16913006781) (lf 16913006781)) (node (lf 1810643) (lf 1153011673955860492) (lf 1810643) (lf 1810643)) (node (lf 136905775554793) (lf 104457765847088) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 26940786663433) (lf 109961766567966) (lf 26940786663433) (lf 26940786663433)) (node (lf 7822338331541218279556) (lf 950362884998135822) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15369543845) (lf 936826793187803150) (lf 15369543845) (lf 15369543845)) (node (lf 140204578824383) (lf 882809985133166648) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 13221666949) (lf 13221666949)) (node (lf 855780147877691534) (lf 13825212494) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8707854109071898083468) (lf 1062972119552196658) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 69826572574767) (lf 855774093315080228) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 11745222791) (lf 3441009) (lf 11745222791) (lf 11745222791)) (node (lf 3825623079) (lf 1134999473396383784) (lf 3825623079) (lf 3825623079)) (node (lf 729159) (lf 1044909887320358920) (lf 729159) (lf 729159)) (node (lf 68727597867093) (lf 1044928579018031146) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 86871821664394) (lf 1144021519413788718) (lf 86871821664394) (lf 86871821664394)) (node (lf 8523341883) (lf 7600977402648716738632) (lf 8523341883) (lf 8523341883)) (node (lf 6510321741) (lf 801717702841729036) (lf 6510321741) (lf 6510321741)) (node (lf 8523833403) (lf 1044939574134423600) (lf 8523833403) (lf 8523833403))) (node (node (lf 128104447402149) (lf 116559507521576) (lf 128104447402149) (lf 128104447402149)) (node (lf 57729796874309) (lf 116009483042852) (lf 57729796874309) (lf 57729796874309)) (node (lf 66528037642281) (lf 6567806583544469602324) (lf 66528037642281) (lf 66528037642281)) (node (lf 141303956250817) (lf 8707718990081450033212) (lf 141303956250817) (lf 141303956250817)))) (node (node (node (lf 7305658333200028598407) (lf 3375433) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1466419) (lf 139654083887216) (lf 1466419) (lf 1466419)) (node (lf 8781650092566125297806) (lf 1062972120223285308) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452463) (lf 8560172045895129923620) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 14026907785) (lf 3506553) (lf 14026907785) (lf 14026907785)) (node (lf 35737953542185) (lf 8855301942174068244526) (lf 35737953542185) (lf 35737953542185)) (node (lf 1827015) (lf 7674701293364533772296) (lf 1827015) (lf 1827015)) (node (lf 139104933028021) (lf 7010609518202224869418) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 1144019871287591070) (lf 9372081013107238862932) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 12986944728738600517712) (lf 855760899175546892) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224768189) (lf 1099008059235991600) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 128654538793098) (lf 138550143057966) (lf 128654538793098) (lf 128654538793098)) (node (lf 128106595131529) (lf 950352991003951142) (lf 128106595131529) (lf 128106595131529)) (node (lf 136904835899593) (lf 9002812830075578630164) (lf 136904835899593) (lf 136904835899593)) (node (lf 3227913) (lf 9003074060844199149628) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1384585) (lf 3490133) (lf 1384585) (lf 1384585)) (node (lf 64325524299827) (lf 864777996316704798) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858317001) (lf 6936606350433440595976) (lf 114912858317001) (lf 114912858317001)) (node (lf 62129722695729) (lf 846767993437683750) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 1243022085866012676) (lf 3539327) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 1548349) (lf 1116991671688233012) (lf 1548349) (lf 1548349)) (node (lf 1777877) (lf 666609714423037964) (lf 1777877) (lf 1777877)) (node (lf 991351) (lf 8707908131370195288106) (lf 991351) (lf 991351))) (node (node (lf 88859811084653856798556166) (lf 1117009268907638868) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17181450428) (lf 950349690724188172) (lf 17181450428) (lf 17181450428)) (node (lf 7852597349) (lf 8707800028486463782924) (lf 7852597349) (lf 7852597349)) (node (lf 9445872513900345000124) (lf 9002866889763781591090) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 7315267597) (lf 13825065018) (lf 7315267597) (lf 7315267597)) (node (lf 8634004080183119200394) (lf 116009885696042) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040960235) (lf 7674593222366639472676) (lf 16040960235) (lf 16040960235)) (node (lf 3359007) (lf 1153049061915164752) (lf 3359007) (lf 3359007)))))))
set_option maxRecDepth 524288 in
private def p37494 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23ac47b50bb823a04b285cc5a70f4540ee81d88e8a16f1c142ad85cd0af21d2432487a2a16b1b3c36d8578900f227440350b39136227446f50b191ea2122857c7370ea942b638290ab8dca13f439650a9827a0542853c549072612d2845c091102708c433545b780ca204c47187da8b6b16dc2da84eaa0ff182c3324b758b6e2dd2839c0510319418e01b80aaa0b7139c1f350458b1a17ba815c58f0bdd407e2c686328037006c65e4ce78b5a339a676c7750b2a18da675c09b0a7133a6282812e99cf015c0c84ce589d204ba02ac05509d50a9e07982a720c9338628085eb0e5d337e29c901d083e02aa664c0ab198b10842198538992b0eb41f6438f875e006215ec38109460e3a00dc01b192a07dc0f081f90579328e27d84ea990f163c2f84c81807e12c40894b778d1a17c25bac05d031d234601f9044919f1acc13447d784760642399c7d711a11cae39584d50e6522ae46988aa919717fc31848b38b66015c81547e991ca1fa2412c57304d91f4647a88d48f971f2c00147cf8c1607623e6c22f00ae076c2b681908d9b18143fd46398b3218c200dccbd0036166467381e7195e159c0ff8c810b0b02440ee401b997a006c66981fb03c607f415ecc81195e339c081c0910ff9040633c85c4803732f43ea8c870202006c012802b02f2320467082bd19ce079c0818cae857b10c431c4103853a3314664809103ae0af415f8cdf045a328a080c7d5190e32f40818ce703fe079c6408caf007202440bc8101015515ee30685388203100414e8cc5055633ac6738585199202442bd819320c632f408081dd0bf2182c674901f03ae08243e888b304ba209441387cd0f9e22c4455861f057e1afc36648b38d5a16141b1831f0e9a0b6c36447d1853a3314664857b032632f446487cd104a22a412e82bf05b61b3682d8ca2820310043568ce70b0a02442bd819320c632f40ee85f90c16407c0eb8209020209741b1831f0e9a1b3430f88cb11a622ca080c0ed104a1f343fb810082071f5464390630206320401c817905560a746758cc520e618e4200843119c21f4446746398faa321c01c8179055633ac8398b7516ee02ac31c87790eca407231cc2ab19d60a7466286ad199215ec0c99063197a18e431b85ff19d233b467281cd0afe1c44365905b119223944544ced8d3233b283ed07f04b941ce25084a319c20e961c184310749233e1c0858909460e42081c7d5190e32f40f28caf0c0a040c67582ab211607723eac03d055205e2081c6bb197a07946578605205e15ec0c9906316ea2ddc07e87d502f20a746628cc901da1e1467088cf080210740ee8765010e18c433780a502061fa483987cd077217a44548ce50e221582081c103014a1fe446987ea919f0e0c1d2863720ee152c27d84b6883b10b420e85388f0b03b435683810b12128c3e88391080218dc3a687848fab32f40f287fb195d15ee65e857b02ea001c01c8c8103ca07fc83e8cae8af741a4670838120c632f42bd85990b3a339c67581ff03ce07f46408caf19a600e484e809105520a746438cc50156128c01584010fa20e423c2c6cd02061f54467477d8efa148c3c250a587060e92851c05d09d523362d385f090b7216c45b88cca143166484fc60502ea1fee00381dc8fa303b442d87d10ff6040284ec03902e1426e02b818ca0f306240c5800d20f14266006818ea12f003c08950958ac6205447288a2a127238c40950918082167c0bb508f8b4e1c8c2f748178f9e205a452c5630fae2292846c03902f1422e65e8007012205e4640859903fe339a831d063198a422c664480d916e2032845c27104ee09e46438ceb211300f4843c59d02f111661c2805908b216c41db50858c02180c29c50838bfe1992831d063190e09c4840c0f304cd41fe40988e31045418e1389062a0fb1ff4673507b800a001c0c690798ada076a83bc3830082167c1d050758f3a1f1a839c4a109463384838c3830082167c1d147fd8c0a07723eac7d50ff910fe00681da887310fc2908438a0df0fec21d506d8a060fb2835c7eb10b3234c42c50698082167c0ba50678c1e02740ee50658d6609b2831ccc904ee0a446628ceb20c31674359826d20bf00240bc505d84ce09a4004856902f1416e0df82ab19ca33ac33c857f0b42171231ac6350ace18e23ffc8f50ffd41662d385eca0af16442f650558b2e1dea679ccf3078a3fe280ad015201d414e02485a302fd40568098671202941460e681c50b2617b2827c6b30b1e1bba679cccd0e2233ca826c097209718140ef504991b2236c4264865918621922fbc69f0beb17dc2b285f4a06f156481b43dd8462411a1e9c3dd07a613aa823c60b0ccd0fbe09e801887d30fbc26983e8a08b0e0c258859b0749410e30486070a714106281812ea07f140c09845cb912a1726475887a8ac3172c2b085c8a07b04f404f503b91d6225281cc3f3082121ce1fe84628fb31f64439447f8ab20eac1fb847f08b940de1d58460a06b0fdc21a5033993a32dc0d28cbe8cd7182c0ef46698cd615b433450318a0a04c2099c807113a23f2094c13309ae04a2817c09b03b940b6090813b02ad40ae11e8190a053163c2f650278c4a18b42bc50258606280a811c2d3064e408613082cc85370984180829aa03f33a467386751979407604780930a71406e2b39019807a05e280bc0f304d5) (ReplayFast.packedGroup 6 0x1f7e46987de9117239444548a191ca232242bc8e510ad1fde47287f6901f2394407489191ca22c2442c8db110903be46d80ee911f236c46c488791d6221a434c8eb10d120ae475882a911323d4444483b91ea20ea40ec8f51039211e42388b8911b211c4574879908e21e242ec84710b921de44888768fe722443f947e391221f8a41bc8b7106d158e47185628f97238c3e547ed91c61fb22b1c8a10ac5222e45185628a37223c28d48899116146a443c88d0a35133644384cc910b22142664883911213323fac883099903be3fa80eea2471544891521183b215cc0eb920f802609b2259c4fb0a9212ca906c11d02a11e3e2aa878ea173156c85c51bd8a0646f2854c55d21514186152906087bb16cc1ee48738ab221ca1cec38307390e8e1c183a28d73127435c40fb893e03ea25dc499097512d624c84b48973126425c43ff870e0ffa1cfc383073d0e861c183a088bb156422e43b7870a0eda22fc55908bd116e2ac845a88c3156423044638ab2118a3d5c55b0f551e8e2ad87a28f4f156c3d341558aba05520a7c55d029d05462ae81508f4b156c3d247a98ab61ea28bec74122f943fe38490fea05b1574816517f823604aa88ac72d0e5645fc3819114a4171d243a3864d216e439c39541578aba055a904c38b0795481e23b8617200548161d5848707d9480e28087b90bca1ca2900d0d90031054e2ae8152a3ff44dc38b51fd891a0f9a8fdc56f0bdd47e62a087370dfa474a85cc70b217147de37386d521bd47d63109132a3e716a42f951f189d204b28f7c291053238f28f6c12d0262041c8a750d98aba43628f5c38907cd30b62518c2ca3d302048f3c11d207d479643f88eea3c7164c2f851e182fa3a9a8efc7050e5a1cc436990b690c321841e451dd816e02f400c51db87d20f9c2c785ab0bdd476624880810256475e27383eca3a713dc8e951d585ba1bfc38b51d3a2c61d528e8c8d70e25473e23691a2a39b41241ba51cb88f21a228e4c85306e9471e8588374a38b1d143a18578a387120c21a51c18a4a14dc3c151bf909a218e46d8862a37b0474040812a91871d041aa88c2a37705f473e51b98dae1ba486f51b78e322354479c8f50aaa23cc3c551b5a1661c628d9c6df0e5942f639f8555067e1c043c5483da17a20f28d8c6df0e5546be08e855d018603a40a7806b00ea04ec1f751ad8ab619443d187a709ca0d5c0639118a1f315741d5848721f146ae16e86ff0e3144a627f9128a353157432880c50f46139488c51a781520062253c495094d46961f98414a3470ea41e7511189fa44428d0c7ad233f1c14396519d87160f228cdc2b323260ad23e9c08101d1000e00188910fa544a63759128a33316342bc44b78932152c25b51978102465624880e8a32700f40ba51918a06020407580e9011a02ac01d8037231f0f9c8c6c4e7025521fe44e887e90d723d443551898aaa1bf48c4518b869245da8c4c63f0d121e3c86988ba9187156c4615187905a2122888c4992221461626184c1059d12ce24c84b2a14f126485348c38f5e194c3d348c1918623028c1c4d709d21cb28c0c54d0c561dea8bfc7070b9a1ca28bec55b0f5a1c143d251118dba4442894c4990a9644a28bcc11d0aba053c098812d016e45e2819ce85037640ca8bdc54d0f0145e6082914ea2ef05f41675175890a40da8b9c8fb103f230c40f51718c5615343c1516f893244a28b1c71711d3458c474516d861e3c728b5d1510e2d04460888109003145a62a58782a2cf0fdc29c51658daa15e28b1c8eb11ad458639c86c122bf0c243aa515da22e1c4a8adc4ff0259456624a86bf0951455e2de8688a2ab02fc0745153810240fa8a8c5c911ad453e03a806b003145363de837ea2970b848a4c6c50e2d451e37e90c0a28b0b348a1c2f7228320bc89fc8eb107944f639b90cc905b23d4416513b8cb244ca89cc7170fa31f444165137a1a6235289ac3a9110323d444084cca2671c243858578896f13fc25b485390aa214a898c8fb10e3230c438512f8c56123c21d512d8dd6152c3bf50218dfe0b5c810512b862e0dfa894c10f096d449e27c91258b7a1c6286dc555069a436a891c4f508f2157a890c0c508fd447e2d685f0a23b407400c511b8e861dfa88cc48908c1445e26383cea22b17642bc86210e8a1dea889c59302e544462a584b6a21f031c23f480990aa2022886c0810be1442e29b877ea2130b34418c8db1061441e38387030af1441647588e90ead42c685888f2a207156c1a987a50a6e0542880c7490e8e15e287fc49d0e8e1ae287ec58d0be143ee1108f36a1f3031422e50f78932152425b50f5893212da259c393096543ce24183f7086d43c62c68630a1df1264259489b913a226a876c5ff0d1a407a875c55b06aa194c3d450b78bb242da5bbc5a70b1a2dda874c6590cbe15e2873c6d30dc615e2870c7b30e0a156c36786db0e824382872c739060a1d52871c2611ee543863d190df8c9219342bc50dd8a0a04b286dc63f0f19436609e80b7029d20d642a8834a1af14042f2873090f742f443d50d59126434e47a88f2a1a315343158780a19f155438083330f1543362aa870106961e2a865c70106664302864c8eb11d121f643e875511b623b2863c3d110c321ec4758860a18b098417b50bb8a0a42ea861c8db10f943062aa8737215e1e2c85fc8e9217b)) (q (ReplayFast.packedGroup 6 0x4e160fc8e0ca70715cc37a535181064d4298ec119106b42f441a931ca70304ec0908150a6ff1244075537d8032486609d9218a6f704dc184873922854de619e8119204204dc419880702914dde38b88e90eb14dd62e3937380ca4dc63f188aca4831244920536f827614e29b6c3f302d548be091922ea6d7030c0a9514384c20cf48a19020a62f1bfc98b5369869e4d9e0618154a58f4b1c38c5365869e055289ac55322694d8e32986a2a6c31ce430b8756a0430464810535f8ae618ca9aec261067a0c247b94805900a0522810c33d20414d6e2a09318a6b31d243d553579aa207ac7625355846e075a9a9c61d0ead4d462f4849107d14c663609318a6974d2c9a993511d6e0804693535383c207dc0fa8d2ca6a307a40f58d42a6974d2c70f8d0b03de38129a5d34b1a1207ec705534f83c207e40fa8ee6a69b07a40f68f34a69707940f18d10a69307840fb8d3aa68f3ce46a881ef1d894d0e9a1833f069629b29a2c5bd23114d0e1a3833b069229d29a0c03f21494cfe06380e8a67b1c0499dc78f267343542af53378b5616a427553358a7a12a28a8d15109514c062c79300a66707a40fa8ec6a6631c04479c8f30abd4cbe2cc8178a65b03140a7532b8aba156c1b04c798a7a49d263bcc770e9e31e2994c38b094d47968f290aea64f1b048ffc73723fe1e2a992c717264742cc2af5321800e076a41ac83511fd4c7e27986bf0a8a49d298ec33f20414c6e86990bca633458c8b051098e02442447c5317a3fe42f298ac3ab090a0fb2989c6e90ef94c4632987a8a06b18ac81a48f391e6224a987c5cd0e554c362a6862b08694c2e9408450a6131afc38b520b8e0a1e9490587a8a60f16b40c85305891e0392981c63f0f1d1f3604b87cca60316343be52ff81aa118a31cc6050c7120164028450a5fb1cfc1a1878aa5f702440ed52f9870e14e297bc65108b54bd6363915ea5e7169c88052f18686499a977d1010f454bb604b81daa5d71bf438b52e98bae178c2bc52e783020712972c59525c717fc2bc52e186a21e9296fc7b5233d457e39c915e872b178c1ca83e4a5bb06ac79552db9e96128c6eb52d9a1ea43bc3bd810d25af165c1d052d5827a032c0a752d3815a053a968c3b709d54b3e3208686a59b239c3a852cb894a4b268a88712a56f1ce444443cf90c622141e78115256d4b1e44188dea58b046489e8701110a23e2961c56f0de14b062cd839c91e30bdc421c84311e14afe35886f0a57b18ac31383a0a5770b5c38b52b989ca0fb295bc06102614ad61d5845aa567436446951df8a9243dc25a86bb0712477a823c237208d4ac60408128a55f19443d151f58c4e47d2956c3f31111339626a8ce4a55718ac24786aaa55300ec1cf52a78a6a10ea952c5e723614a8e01d92a18b360e8a94fc3a923594a7628285e70e6148de29e84ef08e60e2c91b529b81d603a405392998182006294bc5e70e5544563dc9114819303240678018a52b170c8d55035890240d28aec5c322b94a4e3d987050e614a4603f8128a51f1eb43a0928d8e0a1e8a922d24501fa0184094528b80fe04c28c6c4d323194a26380922aa50f17842bc524590c6223c92252858b3e4292827c2b1209e0aea941c4e902614a064388898a4ff047409852038bca0fb41f484e511a2480a93ec3e70712129a93dc5ff0c6549e61c486bb21dd10461c48410a4ef21c447d878ea18f0e2c2a190c7094d49d68b584a8a4e700ec1d05271a3ca1d42937c44d22621e22936c485249949ae299843ca4c31bf4930480590e22012934d1c50a71499e31f878ca4cb1cdc3c4526389961c5a930c63d0f11497e01a802f0871497681383f90869496e28a8788a4b31cdc92bc6fd0f11495624a83ed07d20e9c1c487f50b921292929c56f0ddd494639f924f8dfa1e2a22bd04308ae0ffa926c3ab08b9492e1fd8436a4930ea42275247806a0e7a922c6bf0b7a4572921c5950c61490604185e901d603a41f4803b247f0234055523d807602aa2e5c5cb094948ee0a984e90a6e1eaa91cc82d2041486e29e86c5243545f61aa917ca46f129c2e49235912a157a430c543071621842535233889a1a14918c7d9118948be0908018a45b1bf4915c7370f1548a60a792278a6a118a912c35902a9446628085eb22320faa911d151094948861d484508df3190422846f38df215a4379521f87e6113a90ec53d0d7e486e2af85cb0951486609080faa42f16cc0c85215815a113a176c2ed1111484e2c883a0a3ef024405551dfa3be1c4a8f7c60b03b947b6020859f02f1477e26383c8a3b31d043d151d3a3ee1e8a8d6c3f3089946a62dd81cea31717ac1f6911989ca1cba85bc3f708b9414e31f83490f1d23d620c853891d717ac1f448e582de05b485248e3806200d425a48db80a613aa1cdc39b21dd236601e84b890cf103c226886b10cd1e1613c878491a713fc8f648c98a0a477a45cc54123a522de8d491ac9163140c8ec48af8e02462a451c7b3216d0a6e169829a913b0a5c8f748558ab244623c8c1a720a505fe0b0817e871b0e041c6439187020e42227c553089d12a624a84a8894b1254252455f8aa2157a3c5c5550f1505262ab81488f1b15543c647898aaa1e22229c5550f2111462a98452889b154c226416b8aa611420afc15f02d5210e42a88428a37227428d4883913a220a3fcc8d30ff1) (q (ReplayFast.packedGroup 6 0x2a96211907694fb522453e84e309a22a94a468174954b14a428e85990b3a164ca2b877f18ee30cc552548d807a04b2a45c005000e035aa44c4e309a24a2a5f4c1d703b2001c5f454878122412aa42c0df0d491e460b08790a90707742ba8018a8cb07845e24bc998be30740fc8bc494fb2f2453e546380724fd25f4c56702e92f26a318be90552520c5e484e309a204c403f9464a9070d8c2ad855d06b5307e04881d697932f2460f54818b2651fe01c8174a8fb305c0ff8c50a8f716b40c554798c0a08cc0ec5477a8ee2e245c881f5170151dea3b8bbb03f62f12a3bc1f704023072623c2ad0e5930ce6238c32993b13e464e54758b26070ca3954578a5213842ad851d09a21e0ca2b5473806605d20e0c1c128e551663f18062a89715b43194c718b5a3132634ca01067e2942629c5b3031d313634c9044988f314c0db8c7097d3138c268812c96e32fa45b84bc9988e06a45e44bef98d2307a5f4cbef17d206846264bef833a06dc5f74c69988e06dc6344c438ae2061c00c4be38b5a063a53eca7d06e2512a53ecc1d06e6310a53bca7d071629da5e0d45915052ece5d98c171776065c5f14bb397822ecc0d48be8978306740ca8bc0a8e716b4a37c051031d51862d9818a9847015c0c44b7197c6308c0d28c1696130d345844b6d8b5a51825b4c2cb16d22dc45b68c1696d30b2c0c98bbb178206740da8bb328de2da25b8c193032a06a40d58be928de2dc25b6c197035e064c1658be328de2db2a38c051031151be028946d8b5a063263bcc7718cd51ae4d880af137951a60238062a8cf240c8a742ed8772124a175c2eb05d92c8e27a8b22a8cb1574a2f8994a8c70ccc2ad855d064e0cc453a5461831a00442bc545f82b22702a2ec34b067e29c2a2dc0492891516619e8b08a8af1cbc3e154558b660632a29c67928a316842e3544f80ae08e406b544d80960894a24544b86de305aa24c5a502fd511e398872d0b9a439aa22c7df104d510e446881aa88316cc84d42cb8596313460b81ad178150fe03f81cf25221f541bc543d8a0a1cc25e8c289051a3952165c2cb184606c45dd42cb835206dc5e842c98596132c164543b835a06cc65b5439812e08bc0ed506b80520e3483580a487b70f6c83b543790ba1f926ecd4371bb20a4c718543784fa09ec6d9536b869e4daaa1ac7bb236550ce321878ca76f0ea4236844ea5c31904238816a92df25bc00c4b5389d21e8c3d287d78b661f5a5a3c575276e4b843314b43968e2d0c2368b52a8630a3413b8e1aa85f50bc14682771c6d50be72282811ed92cfe23b8b3e968311ac2378b40967f11c423c8b3e968f11a42398b46a85b17fc317542b89fa152c36e90ee8197032c81e52698a9a49a2a14c3df0b2200d41d154278b1a1654394542589ea11b42af542381e2025400c542189ea507e2a0855ea5e31cfc9784acfa17a2b3aa0ec4710c7a506c3c484c1098e157c940844ca83723ec47e88711136113425f855ea83313fc03a810d0255505e27a847911e550566a18e1f040a3cd2a09c0350b220f7c1d054118c0a503e2cc8632a81b00e4055540b923616f44885409a812390c70081a3192d5026a048197035e3292a04cccb03323a4aa03c8c1113150162a5854d21494f7e2cb859b0ef948d651385bf1371327623992349527270c2de89b8951f2a4c2de8a8e991332740d681a10372322264ed3df0366066c64e53dfa7be3232a01ce2f0402354aa00ce111dca39440f08f329c2350040f181f51c21500671381e91d7d4bee30592fa9a3334647288d6d03ee3cca68cd4011a9607d468c5401840207ec71353ff8a9a18b43c053fd857603cc13753fb8336068470f53f9802a002c0554963930a16f44b153f780664fd62cc817492f325e49fa896508ee257a9fac47908e625ca4bcc98312c611bc4bc53f38b3a05ca9f8ce4f1ad607dc79853ef8c1616129f6cfa1272e357a9f5c2310f9d375e78d8f2b04f209dc13a8f651bae422471750558a961b9c82a90eea7bb074c9ee53e99c2e39b40f38e2ca7cf347473681ff1c594f967178d1f03fe39ba9f1d02f0a714f861268eb8a6474c8c38c53df834e37e29eec2491c094f3609b9021067a4f32703ce0727ba3c540f08e36a7bb079c0f68e1aa7b7004c0894e079d9a3acc0fc8e06a7b31ec41be53d7a7ae4f6471c82911b614f66147828d1bbd4f5e7b78dd9053238c29ead3d51a1a078469f53d583d6079470d53d39a523acc0fb8e06a7a316640b953cf806e044a9e6c82f227e0bca9e5c5a90e194f2601f8018a78f152c31386e70ef54f163d387a90e1644029e1c53f0abd4f061a9939ea77f14fc23b855ea77b14fc239855e8a1f143c44244bb807a12ea9ddc5bb27154ee601e804109694ede2b885750ccd474e3c091d30efd4ed62e8864f0d514ece28a844ca76312442f483eca75f124483b412389ce048c22e93ad87fa0062853c4fb214d4eae30183fea75313ec1f653a78ada17b29d2c037007612d29d1c88f0e314e7e9c0939ea3a71d048fa91d2a743060411f539fa3ba0fbe9c0815502a6048c1f7539da2661ea29cdc0b9017e00629ccc07700da00629cbc039265d4e5639c8754a727440489dc7a522761e9a9c8c08301d148d61c5853d207221a491a538f8e7e23ca9c6c53308694e2e26b84e707d54e2621a853323014e1e1d980c108b9) (ReplayFast.packedGroup 6 0x17ca07dc11b01f554467978e2304063d22a87c4cf09ba04b28f8c4d523e1543608f805eaa17122499f5509a7a205cc2ce877a9b9b3cbc79c84a31b99541ea83836f06e63ceaa83cf2b06e23e72a82d50506de0da41b98f2caa0b541478f83711f1d54161b583651e39540e7db8de709463e9aa80c3ed07ce164485254ff8e82194c3d787a2a29313cc8a454fda9ae1cfc180826129f723dc89f82f6a9f312542a18886a9ef245c00c41458dfa21ac0a294e080d3043c948406780ce000403447158e2a130438d54f591aa434ca6b5223a4461c6a95bc137256d44e637f913920414eee27986bf094a1c6c1c493ba991313cc64454f385760ac4359826e925b24b400c54f1823e01cc095516b89f2150c1c586c522d553be06f8128a9db1d041aa87a4a49b031c243924ca9d71bf439f863d24dd05160a2844ea9d30c0c12c8374a9cf151c1c594cca9cb031c3308460a72312449c854e386060dd2a70c55521a62204288c511249d537e29a814ea9bb150c99454db8ede3d029e6c26127994d862a39360a28704dc8a1512589ea449290dc4f72435431e27890c690c313c443048c98f662322a2ec33328b92d0e59f8b42968311c45a0508f8b1e423aa1dc1b12875414e3809052a69b04840a74bd185222f429a1c1e126994a963c39342892f1ee495240ef892e03baa64c55b299152f618b94bca4e314f493842f58b360bd2a6cc737219d2d4e02d8b5281970ff4065540d81225032844c2af2111535e39f832d249d535631e93b30f194eb6230845f07664eb2a69d12308f2534644c88c10d15533e38587092202437c3d34ca38932328aa66c6bf22d745ac252445788da0ea422640998a72026422b51638dfa458c857486787e6219aa65c11d026243648a754c989360e1428294c78e0a13aaa62c73f2839530e1829360a9833eec1b38f92a97f118c24954ad87060e142b8856b09f652b2a5ec7bb0dbe1df2a5dcefb1e9e078c7e854b98f7e0dfa736ce6d29720a2c14a8e44a9733e5c7ef828f1ca552cea5989770c362632736cfb31cda0a1c7ef4941a972250435f8948a9731b143608980a96f01fc2f8487d8d8e21f2a5ac4ef0a8a1afc43ec87d095152ce30e861912e552c647b94afa1921d42a56c3e507ce020c2f754ab8d7e403aa54c7050f6a50f2a53c7b529470d441be54a1891a5242756cfa91e9a0674756549f870615dc2b584ff096a43bc08786f0a9371d2c29c4c898d7e32224c4c5710e0a1ed44c4543f8a0a4b7a86dc53d28493ff6042949e9ff73fec7a686751ff9398e37e938e9b3f4f5c6f282751b712d1e332846293132d1c3d1493b9232526c49d808113121ef4a5787b100fe240c030891b123a244449086fd1b3e0b8c483831722520de448b83250a7a528ca0b4d9f8dfa11e427b912711aa237446f90d310ca226c8d1855f122a142c29f878b21b6244c0a389050906031c6cf498986fe002c49d807f0ad644ac0bb8903293615c404085f3002e00540a0813f1312398ca5785770ad61bd448e8907122e1b148074e63a93615dc2b5912b127601fc2b880810be6240c0058177002a005c0a0813f13121bd41c192ab123a2444483891712261b140b4838b1cc526261c183870936152c27f90ef0ec60b2c29c493b8706002c1c3849b002e00540a094a1252224ec895837f0226152c27f90ef027e04c43b184e30a7124ee49d94a12522526c00a85710ad600440a087b10f7a17b4281949108ca121c24693f901c2035c4c4831722520de419289192956528c49049898706002c00b856b02f2044c0e2854b21de08e43b583789277526ca4f856b29424a440e794a7295e52a43d885750ae250fc19294ad0cca52c44c1893b131218fc1268f56a963241448d891d1222248423c824d231152bea05891c92c7258c4c154ada94215aca1f83250016073c0bc9489225252a43d881cd29360e1c24d8017002a050411c813f01c203a405584650a9a14e439a89192957247448b892109ee1bfc29e88f2a953002c2b5912b02f1529e3ea914ca943526c00585710ad6004448194a10f7a44ac0bb94a50be6063c25854a589225242a50c0110ae2526c0c7856b0bde527c48d891d2816240ca5082571205528e39f8908a9433c8c65f81a31d09527e1c183850a060faaa4ed38b207d526e0a087bb06fe14143dd83832856002c00b8015027e526c18b81130259526e1c3849b09c613a439687630eee14e2a4cc00b002a02aca4bc48f2619525613a949392da3b640fc8eb492db07840f68f2492c313fc25a495f92be11a4239896092bf25b4236895ea61b0e0c1c3930ca9230e0c1c280810a060f9aa46c4892919523e6a08d6103ce34aaa46c387070a4bdaa32c4fd0969515e36f8505234150261268ec0a6ab02ec1fe845ca50f1ecc946527189de157a644c54524e212a2258cc8928110bd625883a285e70bd428c82f28bab175494347598b4e181c2bc47538ea6142c3ac521d89ee487286ac09726a931de2af90d50f1930aea3b8bc502062f265e48c2b180607d45db4c2b83c651925e4cc1d177607a45fd4bc597922f140fa820318552f165dd81fd17a92ece1168bb2874b00ec2cb83a494fb29f4a3b8bc5183a2eec0f4820317f6040c6154bc594fa51dc63b8bc503c607f45db810317a931de53e947703ea07845e48103180530ce327864b0af1)))) (q (q (ReplayFast.packedGroup 6 0x40ba43dd22d10f64562aeec89b284920161a0864110095706309948f03e607fc75a46f987521be2a73c30b0ead4eee2468393086d016617f837880ab016402a5377ab82129a430c47510c14d4e0278018a653100caee530989e64c22201c403265223dc2e481592bc24d4c08795fea6a74ca447c888f11ee43242e4929113820b9494a8a250a06020409593531466429c524854527754d4e39b93528ddb01d4094440382b229642018a4909e6151435f95bb11ae4324b04440382b2100c519811906620b6c37f81412a2a578403484ff021e429c4e090f7144a1bb436c929511aa20b4167817d13b243a450183050e72582a201c15926ee292427986bf2b76235c2018a02a6ef4ddc19882db02b2539c1ba960d860a280aa73c1592bc201a44e0854702320cc4424884b109a1ffc864888f252a289450181372986052452980ad232d4dde2a382db0dfe05641b8960d149213cc35f94e7263e53349bb8a2501fa0e2430b85030102294c8c6849107cd58360ac95e100d209544e0529589f24a52b05c13702321ffc416883b02920b3c17c80ad02f607441215609a1ca280ab03ca4f14560e2c51c560580f6042c0945603884a4aa2b00c07f01d157fe07e9159149157f635f90e4abf7123c21c55f981d2122451f55f787ee120c21d55f589ce04c21ccc08301d5010e1cc88e3274a4ee402155f3849e270a94fc467253d45662a29158abdf170c38a55e1abc20564af78a56abe311bc34455ef82b24dec50155eda39a1c52af5c54521c957a61fb9560abcf412489355e5811a03aa95fc5330a4612cc1c992bf0b2a10d2af1c541264b13dc99252318d1248c422855e182b227baaefc4e922a540de2488651206e0eac05d80c107ce0e6400c52638986498aaeec15914ad576e2de84f9111e1c6c2639126ab830e241f4521f88d2487aaa0c2e32b8146fe8df83c89f3f0e2c7cf52b78ffe046409b833d256e05241f89540abb309541ba55d78f5e22daaeac7410f5e53fc1ab87a4a29320b48a454e38656538aa80c3ab090e5402ae9d4d7216253a2ae8d14f0251573e0429040a6a7151c1889352ab9b1ba436b8578a2e745cc11555cb87163e9a8a4c8d52291572685c85eca59713cc96555c78dfa04dc1a2873f2b2a493c47b88f9227e223c389828b04f20bdaae2c8170fd5467623a919cab87195422f55c18b7e1c521ffc60f07fd4ca619c922ca4c7223c931438f870a0e3a430c5430b7a4ca443085c9098e235c89352798fd21f7238dc88f10c61c6c93c83c8898b131444355bf8bd21a92adec1e11cad56ee37f82db0e2d56e62c685ecaa8b151caa255b78f2201242db55b58d7e1d52544c24b151156ce37486d721d1552639c85472a91000e0018818ab630c341ba55af876a16e2ad6c2491e5556ae2439036aac31944ab0445581d6115407052c38aca4b0aad4cf9b0526391a6eccdd91c7a3d9c1408de091e323c48af55a7a71604aaad2c5b30399568e2da818eaa3b15c42bb870d2a39526e2bb8575070e526aad0c56b0ae217b2acfd3370bd956760e28ce7039d2d1e2b883850aea0e1c5a3559b89e649d2201c557026e1ce4201537f81024dfa942c0412509566634887a2ab2f4f7c1ce55958dfa1cfc1a291b6ab27159c2b685eeab23121c99f558f807a4cba9fed3fd056556362b385690e95562e1378569074156260c4818b00b616d2ac3c09d03bd4d7e2b4935eab0b419c29c52e783ea39ba20bc06d25cd104e2098509082d40a60e781c50b5a40a2ac1c66f0b7e2a3a909c3d9242545662799158ab031ac43a5557f8ace15cc37854b18e6e52c2abec5670ae61bba7d8cf251f5619e47d8557b84ae3d52abcc03b214955de13a8ddca59b1ce495b92cca96352c4916557589a214e2ab9c55b20ce024429c874903b950b6359942ca56f155c95b4b4989e613e45a45571a6f62a6aab7c3f308d2190ca0d878eaadb1194074556b8c0a0762ab4c4692785559e05d9298aacb1edc1be55638b3a05da993c6fd264d5586244845eaabf1654377555d9dda3b1c0fa8e18aab70ecc23155598e821e02aabc655018e117a911c5c30a860e2c9115555812e091a069c0d30031554e0e98ec6aaa3239c869913caa9f13dc29f86c50b954abe3db92ae916b22d43235549aa8a0c2c0e99548aa9b0d0c47955458e725512aa5c6bf0b955486a908efeaa93210c17c5547868a4942aa2c30b26a5550e7ea8efd03e2400aaa0c0ad08c554fe39b88f2aa7b0eac9aa52bb8dfe4aea201d0c90b92151c27986bf094a100ca7c45cb88e60e2c2e5855ea85b16743785359a85a4d64317440388061d42a9dc73f08e623ca89cc2d722714e0e2b39382aa731b1425455378b760fb2a9ac35127b154ce0e982f8aa6316743c1552f868a4e3aa96c8e30255213e12983290c820dd434488c1109d54ae199832714e954a618786c10ea94db6320936d24621a1a9b6c64126d9549e1d494eaaa4b17442ee9100aa4738a49a18ec0aa433b643888f04aa3f07742b38178aa3b0e1424d84eaaa37186c3435235a7d211a45104a93a46a170c54955198a7e448aa8bc55b0932152c3a0901caa2b24040ac8918a2ff13fc083917ea7d3119c2398a3ea44713cc9115009899e13740954f59a7d23d640fc81e11e093d667af81ed1d893c067ac900903ce3c026a8cd51094633eaa89c5670ada) (ReplayFast.packedGroup 6 0x13cc24a8557141a02042818a0f142a27e42a18477026e046437f833d2786224c44a889711321ffc44085c9111e23040a483a7089616ecb0c83eb25220e2407e84a68897072c0408503141e13cc1919129235626dcb0295011422112c30d8684a3bf0c8c0e594e309e64d0450e86fd23bd49b62dd8469262a28428efd4e30aae28345078a1513f2150c09b873f2a5e046485e846911ee23f450894f9100e477c1f8926ca6830c8c0e581412252575426a84e5141a020424883ed07ce33942ed9340a9cb454c50654e3a252284a868c7410f5e43428dcc7410f5e137c8dc87a2a99f0284a72545f8e82575a9d1d01d015549762a6848d010612cc1c986d507d2175c92e92e8a63b221444b5299a99e1e928dbc3f7270d2c7e23c8477163d2cce89f82f892e311b459948b78b2e4292430c0f3007a044a419c38b12e1072e45b81590646072c4198a5310c227bc17086ff224e23544169021140521862de891909f2155c89492912c0a041452480fd092a046437f82db258e21841d383a9146628fc24183f726aa46a694c845c85eb00fc17a483385b646a2288c6fd106620c444188f90a2146a60ac88b7039613e40a093a306b646a450189ef263a29628d4c15900fe4a44a8291b7055246a29d1c8b700fe0c8c0a095d5250713549415391908e206a8e5c5bd2395488e08595d0916f22dca2f414589f20ea40a251bf86560ce450548b7916e0b940e585c309f205648dbca592b2a280a8b4c6fd236d22de0ac82e5039622dc8b485c307721c3c2fa8f229f5f00f40b848b782b20c8c17281cb0b860ee438787af116e27bc91191bf1f5d488e2a5854d149228cc3629222a37f1ebc3a090b90be6189c2c7877a916f0c8c3a087af116e056417281cb0b8613e43879129140629247d78a3f07521ebc3a083b9217217cc2c7918114660954a7193e9071646fa8f5d0270f054656281808127224dfc9d8808d071d45260408491232a03ac05c80bf234e4642472d501017611fa021c503021a010a0e5c3230aae4eec040850302b2280c09b832b0396296437e873f29ae23dc47c88fd111e201c08c82db29fa05244f791291492125427988850e320e9c2dd920507da28fc246844729f228ca0e5d3bb02b2280c16d954b149223944f781cb146612348128a0305b6552c52484f30dfe0cac2818081064605048a984e709d20fb4aea91eb0b764e8c42648e58dfe452481041cba04a10040a0954b149213cc16d86ff0232280c19580810646454c27495d514a647ac424884d105a223c167871902f616ec2df938b28be23940e5554b85b6280c1958323028244a49ef89ef06024084416884923d747ac1ba54e581c203ac0568465089d44e627986c522714f7eaef95d4a777056451253298f5e194c315848f0d4d4b2ea038688a57f17a43e35255861a27ba922c19f28b547ae12c8a52a31f096c2df95eca2d3294c12d89c0a06f16fc12d868899b70eaca7248b1a7be4292375c6eb22d1137e3d787412301132e063865510a90c8e9948a1b206e137c27985452652583c1918a170996283423c9123243a491444b44cb89e61afc2a28557091a020428181190dfe49542dd91532596139c8f54323a06e583c26f86bf09424ca438788b1141a463c37989e50996170c4db807f252203f490e8323078e0c4c66d518f891e243c35f85450aae046437f88010b76170c4db807f252203ac07481cd2c0a041405380570031200627984950e264b2c46a88df1102226c1dd855e899727e427986bf0a8a463c40088d7112a1c4ca128a1107ee132c8ef86fd2ac228728efc137015a031c0a48341139d463e39c854521920c2c3aa48b1a06e123cb07932909be020428184f30d7e15142ab918e89bf4ca4509870f206e137c45884ff2652583c50b84f70a824afc44b888f10c61bfc50685bd08f244948ef82d7021e279226fc48d09bd4afe2af912308ca137c50648b18e1e40dc24784df2652583c50688b113ca4dec4fc48b18dfe150427b8069116226dc46a88df05ba20b4869889b22ee552ca1289cf1422031caf444dfa14e043408784ff0a921264853839301024afc08383e709be0e3c80e83fb2775586650b85bf136d552e89e8a1c87970ea423383caa06f583c9948a0f206e58649948a132a96285c0408477243a587e07e8128ac3340dc9948a0f0a8213dc2ab8a132a961afc24880810a06463e08c86ff24aa463c2f482dd136d552e2a084f71426552c5065037a652586481b8af326f62c128afc057031d40deb0c932909ee150450789e50d8240dc50b84770abe2254864915f13f140de36084ff121e150427b86ff25760b5c99288d508e611a48698a0d142244f40409037143958768bf8018ac335864994960f141e285c27b854100d2586e23b89b70abe46d62df86ff05ba46d28bbc119068e45dab0cd3292c1e283c48784f70a8213fc45888d511be434c44d913d0abe28742398469141a28440409037a2fe40dab0bc5970b2a43bab0ac6c12575584e94a8aa6916301a408789b723564a542dd88b11419584623783a9015e1904918480588de0ea40578804ac1f4ca450a50b7890642da570c34115c1582e063845c88230fcc20854cd8b7a170c550531f8ada18c28c7c5030a8213dc98f94cd264a03f41c48465231d582647c888f0e2557fe03f80eaabdf0b8caf755e18c0a)) (q (ReplayFast.packedGroup 6 0x4b2615286b30ded4b1e34f869908714a6e2e094d2a3130c4c8c44d1183fe344293ec593203149de3028630a4eb4224ac78782a4db0e1c1c1843ca4371cdc3ab51db893e1274135511f8b2606fc88f51a98f1e131ca6a4b278e6e1e324b8c3b108b91cf639e8971164d1cf623c873ca32b17540e751898c321d5a8b3c4fd21ed45462f283e8a293176439548b589ee22d2897c1f51cd14476a8986a499b7121c66d505b890e54f2827d04f039d3ea62a09160813f0fec04f4f3989364be2624c1ef1d8d2ce62de868496673f7c77581e71e712c8634e9598960b15048574af38c56122c21a4add8ca21f2254fc0c7121b120c485c3f708bd239636292ba916b14f4a9c4801a0761d5a38dc49f093a09ba2cdc7390c32539a288c1812a19034e2ac9166819b0334069450790ae22a21ddc1d3049a3b1a1cac3f709024bda191c48925ed072e1d584ca822b173c1f4404d8396285428881150a0e01fc1dd839507720c8c02681cb0b36285c23c89e511ca26da2cdc0750a9a123c31586c3087214cc1d1859b06321e0a08ac50700fe0eec1ca8323009a15340e585570e36045409288010232242a08ac1cb009a0c8c2a683950776141c03f871b09fe155c09684b5022a046c1c1890b0d860fec8a7471b916a049438d48b5814e13fc09684b502360e0c8a74801891e1b0c98683fb11a51c6e053890f11a51b0e2a6912e8a23141c03f83bb072a0ee402681cb0e1e037c28885f5299a22d2288c50700fe1b0a283c1cb142a0eec1ca81cb1002141c48692910a21141e288880107760e54191804d0a9a072c27f917f2522043454f890f0a0e120c94d450789f2155c50b89e51422046437f85bd05ae0ea438d92c7112e141c8914a9f88f2285a486c0fd142e279450984792435144640083bb072a01340e58557025203f4486851092e311e44b8490d89fe04c408a890b8e1e53341dc85f509f2540450b89e50dfe0b5c46f84791f523124441848307522842472ca130d8a49c485995ee916b02a44db8a1713ca05c423c81691cc920060e5804d091e03a405683bb13ca4de44fc46c3864601341dd839509f2072c36189e5136e28742e195c713f10eee1ca84f9009a072c191855722520eec03f8801166e2a7c08c86ff092a170c16e91ab258e23541d383a9105a2cc48bb848307ee582c56e480187760c8c0268395039622d403f91290aae284ca8089b702321bfc29e88d50b86434c40089f90d7642f426f8a1c8777072c50a83bb116b0c8c0269129072a13e40e58557121e284c50b81190dfe125429e91231126225c440888f074e0ea4a808a112522581424183f726aa04148d443bb86460134894839509f2072c2ab848f0dfe22d4aff8a130252540408c80fd077522d602680a9014e072c19186ff091e4c34894839509f2155c5098119092a14f40948105003203a40608a1107524c74a1243bb8a7a125446a88d711be22042e4889b094e0eec93848af84ae1a22445d39b01c11cee2de94d28baf2ccc47b4519a59212a21cac39529f2020428c81cb0e7514464f28a17142645444db4395a9f2020428193150646013424694a10a2214640e5855729c6285c50a853d0232222c07e810b115e52248a984dd09ce047c1f683950032175c1fd80a724d2025407148af8dfe13cc24a8a17136e586416e9341258e235c1d385c924f9222e2798a150102140c98a848d29424a44a78918d136e0f9c9a0839711be006444d88e524e211c4508473d88e22c82288c519009a123ca7c85110a060204094915309ce046c1f3839702251cee4f28a13142a1b1416b86ff09e614f4b0f92748a2353e42818081262a0c8c026848f261a072c2ab94e309e604648a489cf068e1cec50e8511136e58148ca473ba50646e2361c31921a1146602683230e1e13fc28c94f90102528424684b3072649748ed451989fe013424794f901020e4c82d9152809b01340e58a148897137408f911c828b09448c4404d8396283c2258145009a072caa78a12828b072c50784ff0646152c02681cb08e614fc22588af0dfe13dc2af8897111e224c869882d0ffe2874486890b0696433408c82d725761e3c16785190a2a1cf439d95db0d8616940a481451116089445a48af89ee14fc02684730abe112c0e58323112e1d0444784ff0a960ee427b86ff05ae4aec89286bb142e1ebc96c444b8396112c4f2404d839601344578b3908962bcc08c88351609425631e9277235904ce0998148809b22bca7c81cb141e072c225926d27be064c29f86ff09ee285c23b855f1126225c41690d3111e28744f2890d121604641a582d720a6433495d94e1059e1e3c39e873b0d860134a2485a521294f7e22593df24db020428181cb143a279493689f8aa6f14fcab7526d8dfa14fc27b952f24da571aa7cc1cb141922be0e58a15115e53e28a8c4f70a7a1b148a89540a9f3072c50748af915e14fc27b844b0396285c4f284770abe224c416902113f14f7e0e5853f09ee586c50b48af83960c8c0a093df1419112e0e58a150896072c5078323115e072c27c853f08e6157c44b886300fe01848948a13071653e41e848af864644a40e588af0251540694a89b6a9f3170c4db48af81fa283c91b8a128a230b74457882d0a2223541d3953723554d062df91aaa62b046c082812aa3bf18f4508444b8396477c50b832329c6) (q (ReplayFast.packedGroup 6 0xeac21b80d907cd510e15190809fef1604a6645c582fe510c2e24cf199e240341e28ff69de71bf43c74caf9de60f1465746a1acce1a82b48c35501aa1eac299853708c6139c0ab559b85c21bf4362959aa28f151435f914688071d34201568f810a40fab46c11b020a43729f1c0c904664e02863d1f1250603f403090c6a63f419c30293e2a6330c5c931c7bb06fd48e613a8f88a28b04740a749478e721b0418782e104c21bfc4a3850d2a524c6447384c32471251e37f82f7228a498c41f4929931a24a4201898a928325044a3433186620c9c1978a6c91b7047c46d43d583e638121dbc565263d014e1ea8053076d251e4bf89470d8e2642b45cac9067a29bab44c11d06ad4d0e21586348897046c2254e0b9c164d3c9a18eb69c17387c72981e71c155a1e27e854b2cb95a1609e814ead07002413755a99fca1c447ed4de1835e068c6fe489d9bc22274ad45681852a38c2b3fc27f1edd59f6b3e8279051e38cab3ece3d05063d9a989c627262559eea1e858f287d59e61098646acef21ac86991ad098e1e22827c6fd216501ee03d810b02da413ab3ac34324ce20f497e5673ac3e448a57dc353023a483457d8154ace313d423995452cdf40ec9e1561bac3623da96fc7b50f524b7c3d287310cbe163c880566d88da4c8ab35c73f067e53ee13094fb217959a61a98378a4cf1ce4185953290eb3cac1bb8f1e90131cdc93345138aae21bc43a88851012144a755ceab29a9599e4518747250d4d6e37f935a91e31ce4130830911e159960be88492cc720b4164566188a2224ab2fc30f05a60dd2b2ec77f0e561cb42d491c480e7047c039903ea16342c485e565b9fc2395c0f68eecacb30c1c9e65657a2664762b2ac6290af1594e37196518b1a1caa956c46927864ab4449431b8e820c6ab27c7050f51593611785ad213555e62c883a290b7101c1e0838c8d97128c15e885b0d9511ee339844508f53dde2b685f09cab1644abc4e398b5a377e5ba818f00b613aa149c3df2c8d09f613e82931eee0a5413d8dde84fb593413e8e55050a38ca13ec27d052e38e2b26cdb11b6a09fc6dc4f778526376c1418dea85270a6414982811eed592e0038174ac9314dc0ab56478b2217cab22c503071e006403983e6a447047486c938124464e7ab21c35327b1590606284892b3158fe3808119026e0c1c39f8261228946a6869886b0c7a11440a391a8ac7b1cfc196878cac77047409894cb2c730374b1bc13b029d492e08f80bd029d010e04085030a920e4c853848d00860f9c083838f014e492a07fc0ed01fd58d666e83c51f9958ce33c867f202142562359094ac6303c409f562f8a7a14fc518562d96ea063c2d683eaac57242419e8900ac535114033532389ee4c8ab13c9b32c4b223c9a056238d82578ab10c1cf038e01440c84a8984aa2a22a1bc581078a019ca1b838c9293252426a8aff023a0d4c0a8852527024f64b0c91f10016527c089510386a65592755d61902a12c0e0be8eaa92932bfc4a4811d06a605449ec91030f6e2c0c4f8890713ea27bc4f685410dfe1afc85989e70a065862859c4f70b7a448c8598712aba323bc44d9270960704741a981510a6e1eac298852521524e042ae84ff2a5a13ac1c7845895ff04743da87052205252608e8b0306a605444a487b715f7440c26a9618929304741a981512ba22bf457f93d912922c040628afb08e249c4b0fc8952c374324a244b03a992251a4a4cb0312921414b0cc131025a013c0189422ac1f00ccb05c59302ed57be15f913f05e557b604b81d6abbf4a4403f87d50389560e24f849902252bde2a78538951f560c54785c315ed575e7ad87111ec95756948807f0faa073aae8c94725670474959552d89fe0434a9655c7a73e453c05480eaab33047486c814f01d204ec8a753c7826e046419e8148a2cb152c9e391650ef556560239555803a0192a0ac5810f220e3442b88149a235054688516f83b255540ee4f9b89fe45ba306c60d03b93dbe7cd8e391eee0a1c7b74f9bab2a395413a8f9aab2b09cc13d8e46927b098416a8e8a925f24bc49e89512b0f0b540be82611d153b2e0e9830704c23b2aab7cf972a970afc7ba5541860e09840b48e3288a321ac8698450a2931c1c3818579216a4522a9ec6510e824a1aa32c5050e591bc637b94650de154e614e882504da004ca8f552b809608440bf55019c3a390c0d08dfa9b6736cc1428e46a82b5404a0a81f503ee35baa0ad5011a9a0804a0a5501840608140fc8d429a2354046888d0b040e5052688c1fd1a2154067148d1b03f6394aa7cc701059d53c630681d8a9cf30cc35152ad8aa614fc9564df79bee3edc1468e72a9c7126424e86f6a9c30cdc98151778dfe0b748bb445188a205ac263925aa9bb139c0a745138a260522a6ac11d02a920960048007104a0772a66c3c5071937961338269001e15bc0c84de19bc2379414a8db2a2f345e409d94caa9871c143d9929c90fb1514363887d098243029adc4f726b5438687084dea913177c2e99100a89315042cd439b8dc213f41cd53df866254aa99ac4ef26692d2627b8b48a69b13c4a6e508f8d26423a98ec13b26994c363079586879f13e41e7478580521e1296cc54b25b1375e1388dd6824704840914c7989e631e2905c7b32415480e2809202a58b155496252f98a8e530a97bc3f90c21) (ReplayFast.packedGroup 6 0x4372865c383001615d42b8856b28561eec31994bd1d224a448f88129221a50f2363c6c721950b361668918a9230b6412d8374859b0b34a4855eb865a57aaa48c15912010b36a64891529220b3444990d3217a2482166c541284a0b3493884652c1d0b362a094250282150418283831242245c48890cb0d76391c2598907059a244aa48d61b132642f447e889b292258ee29e95d0a9232454a1289692c761194a48563ba4e25742b0dc915070650ac0058017002a0044a7b832709de14f4490873f26621194236960fa9222442a64c11d299157ae39f863d0f1957461c1800b002e005400894f72856247a875c7050f6643aaaccd0c92bd54bd63728e4789fe5be26cfd3d71b3e09dc1408e46a593070cb07524789ce0494089803f07d5475e297852909d5473e27a91cea2b702a403c80eaa05340a40fb81eb1d7140a66a281e11a5d3dae30294389d5b14d40a84d2b8a9643ba575c5950af12ba601e82a902e12b8e81f850323ad2b5e2ce92c8959f0a74a8f4acb8a82574497a4ac7ac3642f2546c8f7150b43242cd493f9a82343c0f08d2a9273043c8ad47f58aa6133623383a9092a150c1c587f511021334434885f10e2491a49bcae9158e2b3c08e91532e2a43641a78353064a5c4c29e84ef159624fc38096a9126e2b5c47992710e6e225c56c888f062e4a548a68939150a5c3405e9598927f0c941a9834f023a2b1c8a98acf15d25c4cb8a853d09de2b2c86c893f15d649c444b888f252a2a34948960501fa041490e801915da02f418b912b229a40a2565cae32d522b2a574cac7069e2414b4e4ac7ae2a128408e834f15d2598428290dd159e04c48408075158e3a44b1d89cb1ed626c2748c01702252b1e08e813128e201d449b8ac7150a58ec16a8e411e423a44b0581a11d592ba61a789cd2e2a0d3c1a983252e2e2bac380873f15d214f4277971895d30d3c5745717ae2e0d3c4e55719959e23cab8bc34f06a62784b8a84f3217a44dc4725715869e275c08e90d9069e241446956ef85aa5bbab89c34f13b12b460b085a511492b3e1a789d9023a0d3c8a98acf15a211b44ea4ad1869e2742567c465023a03140a7853502761174269838529952b362e1916892730d3c49c811d22a64364232832511e6157c39b873f112624dc56c8acb21a658e4469914d0f1e04a45688ad50c7a03f491b8acf09062b3249cc11d22a613b427a8131127258e29b5d42f1bc5377e2ae80c326d64da4b898531027a135c2748ddf0ada16cc0ee8244ae27030c9b5823f048e04f48f7570f8b7e5c3ab88c1a91d115c3e2389322a60f071498381cea0531eec08e807f22a64a44b5790d9029e05540748037015610ac292853706ee1e0c8449028ae1b01fc8a992912c0a041400c85712e1706448285709818a19a2b30c11d2d7154de2a680d2a61750941d4930aa04711e4938481788e218f4b3044c38bce1aaa168c3492a6d0b3629f8261217a23f444d88fb10e223e4418833f0e0211a41f995692836130c25f9023059a0b44227815b05aa513440b880aae0f053c29a90f8ae0b23ec438929eae07198494753b3875211bc31e93b324ad5c060cb8f22adff19a47b156fd8a6a10d2b7dc00702f15be608784b8adef1b1437f82d718f15a8e1aa94d581865352960c10f2d450e76960839d0b221caaa7ec33329f95bd60429030ade71aec7cd54cf823a05440a780c306b11316a7584c511ed491e1e58061299d0e7e1cf924702514ee69dc9086ade350ac1c196e4addf38c40ca8f0caddb127c9b751f3815255e2149c54b23e60a4c37390eea06b0ff422f4e978a9a40d2745ce971bf60a0c74556eb83aa090ab74c11f02614fce38385cd0e614b9615593f29d071c1c38192e49c8337fc7908e91032a39026ffce831c4a06746ff4e83832e06a474152e58d564b9435456e7869e0df2b72c54b09fa1b7488a53c98102454c039812902364f227fbc0231fed5b8e3248610adc31c1428094890e615b7e74981ad1cf95b766f08ca0adb705f416a82612daa3a2a7b5c26105aa3daab6cc0fd25615b5e246843aa5e71c14b2792f30f495a5e3829696a12f00dc84b56d58ab65184ac4852f25190e7e01f839eada712448c856d18316518438591d8ad9f005400b813f1e715b369f984bb02e1438e19390e2a3a7152c3a091d2ad9716343468630ad93011c1e2806526e21582909c4252425337e01d8cdead8f164493956c589fe43ba15ec02b05795b0e2ad87c6ad8300d496b56bfa8ea1caab5ec5730c6d1bc63ea82ab2d761bdc37884ab27715aee1559086ad7301fc81856b7ac0a0062b5ad069097154ce1819532ad671efc1be44bb808212eab58d22f09d5533e1d483f3299e40e2b57c07f01c15ab61a89564ad571cfc3c65661acc249c2b54c73f266147268e4889ead4f13dc23696a5276e21ac438889311f6157c285924ead4b13dc37e85150a1223ca8ffc8312309304635f86fd23fd2f8660a8c11057e2f8292dd4250c86224c43590d324b6115a898d1312359238e061939f274a238c07056a38dca459ab50c70519c143d608890f4ad3f152c29c569d8a0a45e21f1c12923e20f8ca1e50c78e5651942dd90c6a6cb04749b2569b8a0a532ab4cc033025158e608e90d92c72453aa60d4c11e615a5e1a8850525bd5a5603f812ead270cdca9b566782364372a66c3f708fe))))) (q (q (q (ReplayFast.packedGroup 6 0x49fa4b9c1130032047c46948af8b7e22ba4b7c96f06d20dcc7a0496f9e4a0dac7d049658c860cdc3c749638c7a1e3a363c545061e1b1a263c4690a7e1304263855f250246b24afc1b70362323248ac0610b76468a287c53f07e6506cb3b8789112613042af42cd8a7e0fcc39b941c85372424166829b123913ee23890288537246448a82cd0536143c48d84fb123e11c485644fb88e213dc4af88930abe49c429d85091276245c2a9890112421574a7583a9122213ec8ab495fa1a6250c4908945ac8624ec48045538ab6154a4a1c73f24c1154eb218db28a271bf44a1450f85362454a52891909ee24441d4846d0a1e248437e8513120a154ca978901100704749b445538a7e150496645138dfa1cfc4a186430a1249ba287d4a5122213dc37f9103120258ac28780af2d5a2412287c1190752154c9e385131006143c9db494389ee1cfcaa6488983a61c52419c353241920ae4be86bf13191c560be82491ce9172e7748ec303ea3852178cee31d7a07d470742ef85de57f214dc29b294a0bc225ac6bf1b3d0bc64af829b121e245448c891b08e20b6c37f8383070a140c04094a107d6244c2dd853f26450bbe474930885370b3448e890f128a0bc42a5838309fe44a425a90ef01fa1aec17784f72b76235c415829b120d0bbe4a282f10a960e0c27f90ef0d7612d407e9129059a243c177896312860b8438a88d710560a6a178c2ef05e225e4249895f16920b34ad08383106625944c1897d12e614f41c585cb1fde1c447d2483385de0bc44bc8493121e257c5a482cd2b4224441c185bd1fde20cc4b78889277d25be0058017002a00444b792711113225c44786ff05b64492419c83312f50bc648b8911092a243c177894512be2d2416695a1122a246429e846d0abe224c44c88c1130e246c2ae90d329ae24542a6855307060e1c2ba8577002e00542de8fff087a10d406d892103ba1d0412c8f391f523afc6cd826f026a112478982f111113ffe309825929a5261ea8a890e930b0d549b3495f859a24724a2c2cd123a15dc2b582cd121e0bbc3e489450dde56844af8963130e52ac4bd495f923e2454166890f05de1f244a2895f08e22d240058017002a00442a0855f112a432487289678d7e53da4afc9651316260c4c6897d08da49c435f95991129251616689150706257c4b2898b1306263423687390a82508444a90c921ca54a435d8e471289257e166891512be26144b3899108e2587ca104a85950a22524afc2cd2b424a742a489192816257c2498ffea53b0b34a4f5157823a54727d4c46f22ad113e061914485df244448c82ef122a243c166891d2a2a13d4ab4889321a6535c490886b112e223c44a90c90aea00542b880112b763ea448f88c303be113c4824fa98d760e0c0058017002a00447d486bf120e391ca7b42ef922a0b3448782ef123131667768f3b03ce3f82177c46d070615d400a929d1226525c24781dd063e247c39c83050a8231647ea8ee31d221f0c17783551f754a76236929d259b244ca4b891ea53b15d400a81df0e9a0c14489848f120a0c7c0e98ee2a3a30ca4a9951cf86aa030c1224c598aa63f547e28c591e623b8c3e181e503ce194c6b58fd10eae3f4c34c88e71f9e22241e28449003603646d250cb8a92527a227c19108ce0fcc1d4929f2196113a495c1591255432e1128217044239d2856c4f70a8240a6b0f855e9b671d04b674805826e20126cfc755219247424c7c4ef0b9526266cf93d704f20a0c6d942e99e6e0ba478b493da052388470681e51a2524ce7b789332d0259f2499cf6f051659f2497c7bf2539248e25e888687c71ed4b2742cd87c60b34487892306fa1efc48d492387c60b3448783830016005c00a80111246473c49787bf219624cc97a94f69267002c2b58177120e15c4008818f002e15dc1378261131224ccb77893c9313005c2bb826f0a0a0d4448196db120924be00b857704de15c4008897d131e26243da94a906a242b42f58191125e25128e7c325123224544b583e31236529496684f51221248e48c84ef064a2454166890f12d6473c39f892301024b36380873f23ce2442491c7010f0e13bc250849512d6141448a800b0936005c00a927f026204a409f84e302264c64a4d854f2942248c488891f07524b12491c92323cf11b447951cf859a243c8e789210942002c00b812902261ed4a1f82ad06fd473e48a82cd121e0f8c48c8081122212848f385bb239d479e00580172952263c3df943d0e560dfc8f882ad0225473e2368061239e218c44b9270a1971efc282929d09d24a2a4b5d0cb12310f8e48a83e311262464238896b24e2583a4b5d4b307c6224c3378915059a243c238855f224649c425e896b010252848f395d11242244c480943f07e6185c35d92cc92d726244b554b387c6224c48a891908e249c4a59960f8a825742a59d0bd08e249c431e912328360fcc48b8913008624421f1c91926360f8a865c5412c750f8e33782cd121e0f8ca508921131315c42b587b5287e52a44c485f10e824a441bf82ad06410f8e33782cd121e432c1f189210f6a42b4886c32106fd3a4609b890087c72454166890f08e20f8c3da892087c715ac2ba866f059a243c865862f0aee005c00a8e9103ba52cc7839003092609bc040903f07c63e2c8c182e9055a3f82748c00b0aee15ac37b8e912306) (ReplayFast.packedGroup 6 0x5072163c2c7114207dc5df42c783ca0594450849d15fa31140fd8c412a724fac61a82c717cd2bf60f28afd02c922860f2816511422bf611a87ce914307940b28afd03fe07ec24e849b17060aac2ce8c5d0f9e30cc4508c64970707940b28afd03fe07ec5c1849d057e0b1462a953918752e0e5c1871b05692e0e9f58bf717e21a3c3b7863896d716cc118818d001a19aa57ec1e502ca2bf438d82b727d607dc5d882a1057e2ef257ec71b0561231e0fb81fb178522862ff85950ece18c2013c027004a2e8a2d0c1b7177d0af61dc82bc820316840db87110201204611c8c228def06f483946cb8a2200621b6cbeb17e60aac5d8416590222ed4a20947510222ed40b294410dee303c4508c0518122fe424c84db099e2ffc39781b70e220db446382a91752128c03f8abc86db20445da8bf90d962e0c2cc836c918f20445da9441006605e237bc49d0932136c267859d05561bdc37a876b0e611b2e3658811176a510401981652d76303c4508c051812126426d84cf282a2ea45ff872f09460a443888afc8d9720445da944100660594b5d8c0f18122284602858104e20aa414e8bff17522ff4388802b0d5a1b2c06f83bf180d228624c8811176a20e6838874fa882167c2b1c033010605d21b6c1ff181505964088bb528b2543c1578c0f05462ff43568bff291e09c46008bf90932527c0c9836d0e9e0e946028589061605949a99475037a2e746048bdf283a1c4440a88a10d9105960b28811176a5164a878bff055e303ca478b6b0ac63024a468711281628a22b1c811176a5164a8794ab293d0596600949f06da0c2c4088bb528b2543c1578c0f291e12643a783a5180a16241c082a317fa1ab40b28271093a126c26d84cf0e1e1cbc2ea86c9037e4b8c2fc88c717be30342d285628e9f3004a348bf886db1d3c4088bb528b2543c1518bfd17fe52940c98c0117f220445da94592a1e2ffc1b682af181e0a8c5fe86ad04e230242bf87110d921ccc41c82e68e9f20445da94592a1e2ffc1578c0f09b6133c3a78c090e5e1c44503474f90222ed4a2c950f055e303ca478c010e9e302ca3194ab85462ff45ff94a5837e0afc5ef549f90222ed4a478c0117f2518ca34412f89ba133c0de812ea937424c922548f97f230040fd8b82a91b126426c84cf07d60fb42129284a8d307f46055459893a127c1368bfd10222ed4a2c8b6b006605c40de8bdf057e2ffaa2cc061288313742678130a83b168ca95419b8b06066c2d185c6a837163434d85f0a48b084c92252e38b4e4b8a408c81117fd502e24c9440a5e70f149794811902230040fa8bf8a5c7127424d858d25c54f5e2ff866690232fe4a0e84dd099e04c45fc940b17be06a4a0d93d7093207e460583a5180a00b42c5815f102220dc0e08bf906e63024a8782e7055a1c44607544187720f141e38c052c06301aa1bc04700c9506ea0d950ea83b07dc5c1541b89321374267849f022600c40985415806e560aa05c2bf0e362ff29ebc27104ea476c5fe5353805e126c24f808d26a54ede2679574a7631694a268647a722191a9d4c8190fe602ca9b6c1e31add4d9e0fe81e71a5a1f5467c5339a8b2206291cd2392672349c0f88d42a673081c0f98eb6a473353476081ef1e693dbeae0948f03ca3b626f5d5c11e49346e68d81f703fe07947094d1b9a12346c0f08d369a13079c0fc8d089b7307dc0ff8bd297a30a3c91c489d8aca159c33247a189ca1e8422d428b913a0a2c5e88db5051e37aa499c9332cfa3dba499d67f12650a2e44e8bd1050e0a2c6dc4d519aa2351a49fc93f267238740f28e08a67307dc0f58eb4a4b3150427b933924b14d6e198968aa5e7008ca0a52df804650da96dc33d2c7d46e6a4b91b8a5b30074a34515b891a456a96bc7492dc514460388510a1c3525c870485b8b0e216a966c7052cf54a7616b935a931f14fc4c74acf904a2b3a5a3c5ff2d950af62c482bc904b0a7441243ff968e0a6a04ec09d07fd0e6e2a4839aa4df523414d5261845e426c2b694388a3313cc28c518f85ca463a913c46b26d947ee27f92d891cb13cc4724af38a9a2bca8aac0832761428e0369154926b428c49a50ad8d12501c93849358f6a1c14b3d94a90a0a593c49a866105364b7a49ac93525e5428e1a889caa0674cac0c8805b214540a638385ad28793ffe08e9419273d3fbe97296b49f5314143e44fa586b224dc1b04e9380760e9421893a925ad08f611e94409d0b0a8407c90649ce34b6c7b24e01823a43626fdc0c32bd932de0ce8ca59c8a07fc6874c9f996e327c81981b7036a329264fccb7193e39f40dc8e92996f37ec65b819f0342332a65bcdfb196e069c7914dfb833a06940d18cbe9bf337e47389501033a06947134df99bf25b7c0d481b11d0937e66fd8df9036e3802738c19503365c0267accf51ce1033e9c08d9d2906075c00880cf07dd3ce62a683209b3b001c00a809707dd1fee0b981710ace1fea6c3d5ed03ae04f40a94cff8e02505a67eccff1a0a09e467e4d2589ba14e203ec50300fa04aa67acd2503f208146908d4f044a33d2692cd251d0e3d741128d9c9a4b07dc69282131b0d39c679c8e03042639c279ccdf91c5608946c84e1582fa26ca6d9c56923f5202619b88089b371984b48498380fe33a24bec661023a0d5406a969102ae1394913497b8e821ebc3d349798a0a)) (q (ReplayFast.packedGroup 6 0x1d1c134822100b21d2439a82e90b9e50fca5485050f6a0f8c35d832506a21e1448c89d90baa5b6c4e04785861215049ca88ef1136448c47881371d225b844cf45cf86120bf4130929d135604dc19e82f71076239ca2442fd94aa4dec4d342e98f2a1e7c1be81008443040448389ef05d227cc27b805905fa27c42e789b30a6e20cc4cc8221139645dc8a087848443040448389ef09ee01642e789b305ba1bfc3db87490e6a148c1a8865326224e741bd84d504420bfc4f686bf11711e164cc833d026e499a2e7c7b700b2150439a952506fa0dfc3cf82ff0d521a8c23286131002157a17ec9ef00b20ba44f984f70a82241c3a3874905fa173c4f3850325d20214b478ae3293a04a408d84651902491c2af84b3112a27a43acd0c92a89173e4f780590a8259ca17ec9ef00b20ba44f984f70a8226cc17e89cb0b9e279c8da91228b9f16fc4f780590a821bfc16e932308e2336c4f542fd85d227cc4d985bf13de13dc29b8101106626648d587d122ed0ba629b81011066266402c89ef0a82241c3a38749287e52a43da89352d2e522445185bb0b1e17544f389f122021d644d98b6d09ea11e412885ab1c2a157cb088bf511264adc4f5410185fa0ba408089e500b227e41848741063a2aa2174c10113ca01644fc8741063a14dc3cb82e905fb1d1c13442e9a6ba48344ce4221ac2e1e1202cc741123e28240808a1b0b9e1d1c3a485370e6a20cc4d68059064a1e5c3cf835104d2277c1108a61295214142ea96db138d0886130813726f240848a1882f05fe44fc17e8221041a0ba202cc1010e82286c1be87410202286c02c88c6956b0cf4558c26105ae3da2463c7410202286c3da8a610a6e20cc4d68a090b9e1cd48a147858d4616442c790ee8b9f1d044fa41018e8204044fa81010b9e272c3c2853706aa48323c2c101116e27ba2e7c74106c60c74080836d065e173c10487490a6e27bc45b811d0f0a1e5c7f1814f25da3bb41078f3a916f05644cc45c58b6a40ca097c04b0b4608442e24101916e0404187874106c60c7409782e115623e3a097c74106c60c7408088c70e8e09a40978a0695631e5c7ce4a698806269a463c101061e1d041b1831d0e8e231c5348aaf9336056450148c782020c3c3a08363063a14dc297855b118e483428296610f2e0d544da958923c22732463c7470a6e09a4080830f0e820d8c18e88c724192aa61308f78950f453c0954a6984d2438c463c2610f2e3de245bc3250f0b1d041b1831d2a091b3601e960a8b9f1e7c3ca8fc282031d0424d8363063a1d1c504826905a604022d0c83b1091126e1808a0886db0c144f142c785be45b2097c2d3060a04061308f66804f08ccaf64025804a009c1b682c703ca05940fb8db9118e2f5c30281010b1a2bf42d08bcb025e174424d45a195fa16b45d8849928522d9c296d24500924ce2097cafd0b1a18140508389173a04bc24dc6cd0c6104be29684d90a3e1a6c2e7845b179a10dc5588aaf08da2aa2080c1e502ca00946dc8605058e07dc5eb8ba3118e0db4050852d093a126c26c84db0a3e2f3c33c8101025e22dc2bc87850b7210dc93085a11736085c2478a8a916f07dc01281e502ca0b1c1b68db9020204bc5e58ba3093216545ec84a3137d16860978bcb17ae2f3c33c86050a5e14b424e849b0932136426d9261045a118c5cd87ab0b4215e42ca8bd909462aec55a844514d22f322d0c4dd24c214c41168157178e2e6c30285650b4211145e68785116e18c4534c69d17b522de18b862b27be2a823c2c6050c6e1b363b78bda825f18145eb85310a5e14b424e849b0932136426d84dd0b2e15e42dc926108c62e6c10b812f045a1eac5e381570b4211145e684230d9a42922d0cab9069629a2097d2611736126483d8a87116e11142118bcc820300940f28165020236e2001c04b0005040638d8605093a126c0808aeb056d04060e381832ad5009616381e502ca136426d8785020200942d08b83025e16e2012cabd02021e141b682c703ca059426c84db03f616848348bad18c2316c2cc8b8318ae009433c81750b7200cc9308b732d922e7a55ec10103ca059455e90a10b412af608085a102de1c3c080849d09322af4377876703f6319255ec1010f0a07ec62d8c410e22318a080c785058e07940b284d909b60aac0ff8101157a18145c18b7921412af65b78c6e820307fc26787850556136c39781e502ca0db424c810120d22af48508baf18ea128c635410183fe0aac24e81e502ca54e43c2836d058e2e9c6378c73187a31d4627857f020222b43f182bf17e21f340de8ba125b22dea5d3c78509b607940b282c709b218145c18b798b72060c0ec4b6f98ea1c446274785a8ea40222d0c1fb17510db61b6819d03fe313c1b6819f032a06740c98bbf27ee2dba1b6c5a1032607940b2849d174e2de40b381fb03fe41a45f5836d17e22fb4a9c86050b322f943c28be696f316845d881a917cd16860f2816516f216842d68db915fb127424d8afc973b1004204840d179a2f4c34d8605203d16865bc8b9d0b422f3a5cec1a9035a312a5bcc19316f251bc5ce4ba983fe31725cec1e502ca2de45c18b9d03fe2dea5cec1e502ca2de45c181b503fe313a5c1c49d093618142cc857896f316b45bc81b50372312a5bcc5ad17062de40db8b6e970715940c9947295fb18148cc48a18342) (q (ReplayFast.packedGroup 6 0x37de0eb95ed0136053a6f3c1d31dba3b1c73d82bf0422084c7688d971e1209a42b78573018a19b26dbc11d02aa379c6db4deb8e7e074c1a185d725f9379e062829a9b7f13dc2af4db7823a42a40a885350a4a05549c08317273e3ffc8a780c523d21bb49e7803f06fa1ef43b780eb087a124a6bcc31713c535de833843c9a57152c8f693b91a55357e0ff8eb29a4f349c6e08edb050a3b22693cd271b8e09dc7674d27852209e46df4d1d9d8a34ec0ff8f0499f733ec0f281f31ba133ee67d81e71a05344e78f81e703ca4fb2682cf4303ca3412685c7d50ad2405a682cf431af2079c9cb8fea99d707640eb85672df532067b78dea957b4f4484e87fb15792ff65fe81e7190133269dc90ee99033dec7d082791fd52af67b78abc98eb4a5c3ba86da98e703e409f4c6f83c2079c7374c6b83c207dc69e41eb9c5e3b1c0f58d5295c72b8c1eacc6b040a0f52635cd0b03da349a61ecc3d1c41312ea498c4a98ab34740f28e1698a3002407c8cc898830a9c6204c4b9c12079c7224c4597da079c6db4c41a02e03cc35b93cf0a961dea0b3c1e1292607e414781671e09304e5ec8988970331046098b80987f07e4a17957726d5305e0fc8d5704ea3582609cc1303f230fc13a8c509827305c13a8c12988351f46208bd503fe2eea620c275040a30fa5dfc0850bd6073a5decbbd177d0a066208c451b960a047864c45851a09d46e44c419c3a50c46d74be797ce351261ecf4103da3ae25ecc00727b52ef65ec91db04f22ef261dcd1f1c5e079470c4c1583fe305261cc1ff1c892e9614782911b5e2e9467b931f03ca36b261ac28d1baa07dc0fc81e11a0a37cc0818dc6853337dc14c828f052236ea14ccde705323922607c5670ad2483c0ee4c0d83a60d0c9f04c0b8b261f525fecbfd1e3d1b6e36786db0bce539a604cc091cb207847784c0983ce4e12603cfe903ce3bba602c59d2119300667581d697ff3c7c7d081f91c7d2ff67a182791e212fe66eb8edd03c2079c0f28e491f6a4e5c6b24bf7837e444a5fac03302e12fce13482670ae6004c0ee416782ce3b64146827517da0a9c7034bf183da37424b6c96d1d692fb66e28dbd03f236b25f3cd7703f2344a5f2d3e503f207dc6c54bdf8aca494a5edc00f01ea4b425ebc6ff21652f3e2c985ee979b043c0944bcb89ee4aea5e3c557138d2ed638287a4975f1c1402c87a4960b152427e90ee94d729ac0d781b51c4d29ae79181ab1c85155e4ca89b50aae270215bc4ff056d155e39c874d02822c142a08557138a29ac37f89c3175e26fc35f90b313724ac407e830b29692ebe4e1810f2c3e150489192b11371155e5828bc7137e271427784950a821ce408c85570dfe1afc5d7915313720c2c3aa8d9f11ce23bc440889b077a49c25d7c6bf09de15045da812901fa456486188ed175d2ed608d84e70a82519c0408baf137223bc44d8bb4978f150419e813702821d344e2815914d613dc4db84ff021e4ac409681291372139c08d9467176a224c41d90d3245a2724b56926713612ed62af942508ca2ec69aa89bc975f0c2c9ca42b7856a3fbc15b4b05952226d44e08baf13861efc582837e975f15045d74b058a822c144e18baf867a04dc481859b11ce20ec8699267227a26c4b4b89c8960b0bfc5d787bf0a8204dc39c89030a0a23244e487012cea44f44d888f721925514582875713761aec309848f0e5a1cac35387030bb230ca5d7c33d026e1ce44d9826105ee210489f880711ee4f1c5d7913d13912ebe481870500b25a5c957946a952327040ac89b694d729ac4d989b5253a271a535ca91157e55c45354ba7874212e25d1c50324092e8603f95df038a164c0e64b9d891e047449b93812152571a099c45b08ba18ec056813308a5038e13488cf0d6a519201ac5350a4a02a424180c5086e00d40714b9b926e2dee9c0969a96f30fdc8e14b6f810644625b6c54123112d9e9cc812895fb0ccc9984aeb926e4832545c25904aa2a2a571cd1b1c523b040f58d4c957b24fc9e88dea95773b547d081f31abd2ae613a82791ce50d1e817958486630cc49ad833b068e29c2554caa9157238340f98d12957308140f68d2e955335dc72c81eb1de124d680e906291e323c449a8f1904ea38b249ac28f04f2386a478cf291c3a0a0c78642df85be231e12783749173175439548a38a0a46ca417c2a52ac520062b2944a8fa31b3c35c47858a9a10ea3a8c01d2b6d1d2627e84ea8cc70a6c33393930cc51d1e0df823c8b9f16643ea4449845e03821f1c7470e9243a49ce42fb90760bea1bdc7470e92437c9ce42fd8906116a174c4772cde4d82110c2691ef1040608e924b2401016602c8735020208844f18a030a820ba450282fd140e1b0427b86ff05ae4aec1bd932511ae19f4a57437b940e13dc36085410dfe0c4c6cf42fd92121d1c3a494a90f6a4b34b4b85d5139a26d45b6817d05aa3a62174c9090e8e0ba450388a329510ba627b86c10f6e150439a86ff05ae4aecaf188b911ae119417f90c90ea2184c1bd879f0d4d088608080590e8e14dc299822104d220cc17485cf07c60bf42a08551061214cc39a8261253a26ac52d8137067a0bdc4208807278e02b4ab08a43015e27741a886531efa30e4224851a8b9f0e1414d832312350f8e3da850529521d1c3a496970baa228c4ed96db13850ba629b81011066) (ReplayFast.packedGroup 6 0x1ddc1be81292a1e47c45c09639068e47641b081d52a26599c8a741678f7a44ac948911302ce3d0e5f988cf1d322a5a79fd2911e221ef43558c1d19ce3cfc2f985692256444c13481669e7f44ac88980e302cf059c2294f1b8a9a17ccb23858f27113c46040812926fe5b4c3de912b0152010c089811b22a5392613089b495732ae472482831f6d3b3e8408ecf1e134f549e94e919eb23a447034eef927e3b3e76788f09db7308ca3880e09d333a641344ecf84ea09e462a4e9984ce1d0c0098009230202aa748c2790f1539ce99790870ef939a60d08e59842241f4a0e4e45800a00340554e438092168c9ba4e3f84761aa2718ccb903d2329a714cee9042e365270bd5d71e5525b61c3896c9c273afc6a581ef1e6538367978d4703de3aea701c1e503f63b92666cccd1dda07ec69e4ccd83ca078c6ba424197f6090264dcc9b199a07047018f2b032a3a62701c1972e21326e7248e2f036a067464d81c11c05382e6668e491c5e06d464d4ccd9c1633340d48cc29c1706bc96e4e0985e2078c7124e059dc607847984de7aaba379cade8f3a9bcf4ccc0f18e2e9bcb0e141c3845b053536de7058db71bca078c0fe8e129bcb38a40f88e049b6f382c9a782032a4535766ae8db71a8207f46b04db7840e07ec7924d5d9e3a35740ff8f969b2f0e141c3829b0912344a6c3c091020635e630687809a770c1c5014d378f9e08d41be4d2d81222e9268dc7bd091e18ac83386a727de1b0a689c45b21aa1954986845c9a0b1b542bc4cf5812e039a673c6a721aa4fbc0734c75aad653c43c04c33986638f476981e11e3930ce6198eb503ea3822619c1e903c6387260ec6a70b4e1aaa36ac54b0e861b543bf496d870a25b414d4c039806500c0fa81fb1a3d300e6ba8e5703ee3cea5fdc655053630ca5c8c6df261d2e269a38b891ae607947754b8983f6078c69d4b85970a30745c481ef17f52e165c88c0303f62e125c8c1e503c62e42637d23918de31d40f2936c98eb31bc77381fb1a6d31be0fe81ff03ce34b2622c013001202aa61acc451b5d2e9601780aa92972a5c49f8989186a476c5d2894a986b0a3c61a416785021e2c703816704ee3112625c4992d3d30be84e817117bb00cc0704b539c3231bc717496d891211724a5cc551c591e2e625896c899b14149f990b522925192229c2ff1af21e2c39f894b062e26641a2813708a6074417c913f11ee4332229c31713de0c5c26689f108a61e2c6bc894b13320d1409b873f05c60bfc86688f711fa44fc44d880705f24f1c0f080ad232e279c27a8b5301d2039c03f909d18de39a4315847313d12d4e232848f278627a2266c4530f1635e44a5831713320d1409b89070e7e0b8c17f82571366433447b88fd227e226c40382f9278e078405689ef252201fcb57803701d2119493889ed0a9613fc695928b18de2f743b2844a88a7114c3c58d7912960c5c4cc8345026e1cfc17182ff099a27c443a837d219a23dc47e913f1136201c17b93c7057e02b4744823b1ec618f44f58a9f2b5627a44f3951913dd1336229878b1af2252c18b8999068a155417189ef099a27cc37e84f710ea494461788f911fa201c08c82dd278e22144d980ad00fe465ca8589e7075227aa266c345062e241c39f855502321c0443a90cd11fa31d4b7280e3100e14144f68f1b278e4fcc27784cd057e02b4744946f01d113362478491091227a44f384cd13d5114e3c58d7912960c5c4cc8345026e1cfc17f89cb03a60be4420913f100e23dc4e58999068a1cfc3c383610e024f1c22982171d711e2e17183170f1654d44e58c0d1af20c5c3c595351396074c17181650b8a272c61e89b28b8b4f64a9a87410ab60c5c948807f17424a0c5a991d90b8a22cc3eb84ff212e5aba61ed6d10e293036a9a93d9004e55ac3e78c1f19d65abcb688cf4956b00cc997478b862e27da171c3170f621e2c4fb8c0d0f161ec43dd83770f7a0c5c5058a5f14c60b8c948908115690b8e17189c8981b1e2c3b787b106ee26bc490811d02aa37ec9cf86ed006e00f454b4bff9e1a38c40fc8f6c8f170c5c3c58d79129630f409b899897fb11e499140c981920fba55ec29b273d20f601b86ec8f171dbc3dd83770ed60bfc3c58a0314aa2af44d3920d026a0cfc41e496d92da387255ec137068a20f23c5c7bb06ee1ef417f878b1006361c08e920d02aa2af45038a5b181a277255ec1350dfa2af45028deb13b52af637e813517fa37ac482961909fe140c4eb8abd13a12ff6484961909fe140c50089fb157b14f436290b28f171dbc3dd83770f7a1dac18b878b140e266c16b834b1f461b145008bff156313fc695478b85fe1e2c4d5833f05ae2ac482e8bfe85c70b8c0b48257157a387241ec73f17fa20f4928478b8e7e04dc1a28bfd108244fc44d88f72a8e1e2c3c68a5b098218ec31f863d277e27745218a9f146d2ff617c82f704be2ff261ec76f0f760ddc3b5831705fe35e44a5873f13e62664aa3834511ee44fc17c81d118122b8c5d08bf7180e344c3888d04980f301c79f4c09981230f2571c17115d21bb2209c4750716104a54bcd1b15c5252eb218d79062e36dc49b81d306ee04741a78df71d8e3b7417f8de71bca3b44161894b00ae308c67381910aca57524a5c9370492074c08e814f1b2e04d409e813b042e37ac784894b152e1f5c5b3800512e5)))) (q (q (ReplayFast.packedGroup 6 0x23da83dc0812b2141ce063906704890b4638082d0a0bb0c2c174501f862e153436f94bd0c5a5972768c1370e7e0d140994ce79f2e07e471e4b9d8cee3cca1bdc37b2531137e20084df14912a16a78928c900b2944aa38a4c8b43046440244df9462280426f8a4b173a2a1450983271da2293427b82db02b22694b5189d7203e339c286850b29d21684a9942f7864e0c0413082f706e9339e8918ce70abd407e16d83272013227c7ffc85329d13dee27b85410e720c141ba884b109a2144864888f11361d5c38c867d0abd3b467888327122e5a8cb4e96611ef6275c4f689bf05a62124130817d2cc52a165ce84df14963e844d28ed1149a2a1452787b12a6a275c0e996591fd744ac4f64a8589be292c7688a4d09ee245c2a0929d13da2a14891855f144611c42818081256228f498a810b2ace11fa768c4df14962e747d089a5122e5a5c3da89d71086293ca2b928f0f9e27b407181d304c23b42421c33d026e15044214fa1922e0474b218353241a055452785412c32140c7d04ce788e2339c5114fa1ace6288a5cec4df149629447d08c69217a23fc4298b9d14263dec52682db29d13dee48b969d2cc227b44df830129212e7626f8a4b14a242f447c888f18d23e8408e8fe9149a13dc9a08f7b137e02b4062968f17393fa640189d7122e42ec4bc969d2cc227b484089bf28e2561a7dbd1e914453e8e171837c9f4329444d2834509be292c85e88f711fa0564864880714264f1c0568f7b149a3dbca248a4e9ef7137c52590bd11f2223c27b9341137e01fc0748465091a120cb528a232a4e28f27b7c9a514a20d1409b873f0f7644ac1bf89ed05fe53ea5ceca232d4e28f226fcb9d1ede3dec7d08a4d09ee284c7d08a4d05b6047419389171d9e275c6fb83030496074c1ba884d111e56ec35d84df063e3b4a7d0ca13122e141487087b321d6530c4648a4f13ae26fcb6a831d060a47827bdcb9d1e22284a7b7cb9d1426294439f90cf11ee44fc0ac89a5023a294439f8a13064e245c76789d706b2054409a9532973b014c5278541122e3dbc4d28fa1149a1bfc57d8a51122e47a45ce96411ef53e867b789a500a6245c3df969d22193dbe0298a4f1ede29347c68a51149a0cf409b848f2d5a275c933883f108220c44039177278e26fc05696009f1b1bfc27b833d0a824a24a9788f911fa11944478807278e02b48cb80e9144601fc94a89be9edf0cf40298a4f122e3df45288309251227b447e968d100e123c9e380ad1edd3df648b9697287e52a4a6188c913ae233ca3d89bf2b0e27b27bdca3d24b6288a17bc5a105ed3dc609d803500313dbe07380e9014e453a7b4c0d926952a3654690bc9e870204a5b4f3f86c25aca794c24d10e9210e2cd884324cd1ba626f86d70dd21d042ad94970c5615348dc929921be136c899835707f24bdc29c813d03ad3c6e06295e89e2305644d24f0d80b24a1a767c48f235d3a5e08e90a92d6d2bee3db8afa9d17326c6fc4e498c46595271dc54d0dbe4452545c24b151538de2c9859d0e5d1b0e315854d091e1b0c8f984349c37300ca438de6852f0a2414b92ea9c13118c14d4e0588f24d126e5c48b2b7d114623884509a6f1c143d54d1b814e469a676c4e909ae179c3974ce7a24228f2376c10b0dd90c261a281370e7e0c24a7d4ba381022e8a65bc07f24fd3106aee88fc983b08e484d49438c3655ea262c94307e6131224dc30f09350db61b689f48b8b03144b684890b8a302e074802f01cd2ae64b6939901d121569c383f71c891ef66e58f29050a3c32386c6510d2b0314244845f10aa14d4a6e45c5818a006409184cda9be4e1a178cc45279d0a4e37f932282cf0bc40b381e91c09059e7048e4e824b1abc3864053a29a014c68d81670f7a4aac605862b22562a5c6208e07282a114c2478c1d0d4e525c2a68f1106fa1e2c13c8f5905ea10d474b83f9099a3c6c2e28ba080a7059c78887bd22561a541be8ab908a633b470d8e37210238ec6738d97046a12243518e991a6e2e0403a8125024e560c99b805309d60a4c0ee95130e3e23c45e88bff1d1639240b48cb697a33b3c68681f917a13b3e13a827927cd0a4e09381d517b213341494e998122418a71dd081152e1e2c7039499188a00dc9e7923f04f23924b7282431eb237e42d386e70be538de3de912b02ce1a541be8ab91c6e2a5ca4c8c4520c64f3c27f951729960d8271bcced0f7a44ac78881670d2a2ae41be87cf03b2075c60f86a32a262f6469b94132855386e70d8edb1c8a062270dc23b045a1a8c54b8e4517c533b63de912b02ce1a5455c837d00fe2e840e785ad0bba34dca4c8c4520c64f3c67691c50122024c11d861122c934de0708027152d33b6722819095731ef41be869502ce44ac60587d515c600f480d86ab0d4615945d095830912171611d85c50cd9252e55c8f711c760a3c7c6469582ce1ef4895862119da3c443b291fb17b2418c0ee958f08a63b3c49f416782ce18ac3108ced0f7a44ac34a8e99252244ac9e8898908a51a560b386210c5633b43de929122564f44229898908a6059c3bc876525221ef489593d10c4218ac6768bf31295059e3de81670d4634dc34a4d0d9a1a386c0ff8e368d2b1ef479f912b25222b8c09480df152d059e3de912b2522444c79f869509120a6c78884531e86059c4c494ef08a644ac94891130ec6) (q (ReplayFast.packedGroup 6 0xcfc50e542da85a0cbc19389cca85b27e419d89cea7cf4f9ca01d40306520cdc5055403939a0cb44f04b51ac6a3f6a5a2d4030c7a18fc4ea4b4196822d1423a8b50a85726a44d585bd133d50761c589faa817296c31e8a42a807297c4f08641148d4fb651d838b145946fe8df89f9068a28729f3c9cf13f20d0c50e53e5809a269a9edc37f27b54f860268a54a7b7541c50a53d98a8e486a2bdd30d0af530d68338435087600ec1d18bf18ace16125f6c5690ae618c225ac6fd0e6e12d253ccc3517da07845f84a7794ee29e29eac1031bcd4f4e3c1860d1b6d4f26048951ea773159c0ee4c3983ee30e29d9c45306414eb65fa8171273b00f409453938ad25af2664d1ed19914b6613a8d3e9677394c13a8f74965b03cc9e7494b9296186430d8b2c92972cec30e8b2a81c71eec28286dd1a56038c4a5439b87364b629c4c0a711a6046c08f8d1a847f314c11f53859cfe086475b5303a5a20f9a262c46b098947ce39b87391635210e1a192388dab0b7442142218daa0882260c4c123e6239a38cc6ff05b61c6289bc6fd260644dc9a05379a2a617d29bac0c3023a436403f8cb72c0a038426986cb01563df414d536d81fa46321ffc29b018a25b41ff536b864a5352365c44f0276030c08e90d9196e581426986caa6bb02b490f535b827a055a9aac17f272219129a7c3591d714d1ea0c961ca6731c4479953378a923e6a999c69f039d3fae7f588d4859305f41645311a1ee41da228c63d08a14c3e34b80e4a5fb11bc2de92fc95a32b4440d424183060902463c2e5118d41269a0904929214bfe16d91cd2b754bf631e8689117621ac86993b28a1f11a428742ef8a8a0bba350c7b30d4146be2d29678a0df37949d64fef97f646ba5c8c0a720dd126e3dc8b9086db126c1b64d0b8546342a1eac3d51a1307fc6844ae995d23fba6efc34f1bbd4bb62a295fc982313cc60852eb80a6517a5fdc38517f51f4614f90808e071c0c3e852dd854a50b242dc02310b54b363da92cc94270b3450952138076484a947d28f0c921934a9e829b21694b6636e9686a5a30e0c9e446a19bca1a82225c4e308951bc62ce86f0a14f121ca664947864e251a259d0a7055a12ca112c445044a4ec2960c11d12710f8e1aa83e2a4934864543506f891e41ba8e9c3f324912a1e08e90d9150d2fee2b5857717f51e9e1aa865301861e9a8e7c653239d44ee88087aaa1bf1ebc8e94ba7870a0e1c70443e387c644ea370c7b30e0a1b8437286d121be3c32471d167174d054e061835502a6149447152b7810623aa929c5050dca043c96092f5025247c492952af853612246f246e189fa1b842ec8728a493119c92451058c8257c245ec685246622f428a9104a557439c94b50f589fa1b9487a52998d7643da930c651250d494ea09872ea48f11c47a945c5a6aa171291cc6432e0a50ca263c643098e5a4a907c10701f5481622e829a91b347b446c49178c2e245a8d0c4fd0dba4682900d0850c6147ce869922aa3cb4a44082807f2c0a542c07491e185364e6a8edd6370b89471e31d8694a3871ee44514ced80fe33b481846c38a661b0a8dcd107288d2fee5fd838725fe0a6a8dad68d0a0a49fc08e80c321b225b48a751b38a62055a8d3c56123334dc40335189866e094c82982d3238d461608f806b026140f6070903d00ee4e649179636a1e71534879516da20e1cba8b2d0b12921321e3968c870e6112a68f284a89fd720b441d8feaa29319448ba51438a9a1d049ff87810efe1894ad99656a2835b4475351198f5e3b1a1b3cfc306ce3e7288ac83b05e52af60628abca21b592c0ed50efa1de1e2a87dc35512fa4e0414d80c8a1df1dbc3e447a9999a3cea2aac7a90aaa1eaa874cd9921f63ada3d3c7a90f4e13a4b2450e386aa0912870c4dd203942de007811b25a1426e6db92fb1a21417693788c89f4315bc7d050218cc20a6c8744ad5864e2b527f5c2c904160bca56ac32f15a93fa6298814e85ef0b4c17b4abf8aae2afa7dbc229057e0bca7d0c5730ccd2436062890c9f1b135c0aa46e38e0a1b8c36990e90f56091c0c191009efb031485b4f6f8b821a2204cc54f013131a63208456922f11dc34340d1a5aa034400c484382fa46149a048058dfa53823c8c0bd00bd15563a087c889bf424c3c844c58e7e155426242cd859a26945008fe9100a137c0298a4e89bf201452682cd134a280448b84df1462151c39c86ff149213dc57d8a5118d223cc2398fb6900b293416689a51402137c5188a4b1086293cb218a4914a214fc27b84770e7e1bf4402484394960b344d28a0109be28c42a387390dfe29247d084f708ee2944402cc6911e50b3616680531402292c40282cd0f76050426f8a31219e3dbc4f680e3251e4b34130927b0c363e2a402c2cd1492137c51884770a7e293427b855f112620b486988050f6240847f542cd94020b344218a4f09be28c47be909b14a1210e5268a01149e0b345248137067a3e3452884df14625ab4aa489d6859b293c500873920ba137c5188a4b0a8e050419e884314a244f438088f721924d8417f837906c229241669417147a41ec5114843922e5a5c4eb8843149141765008a4d149e292c26f8a31149213dc82e41458b7e0512867c5050f7652f4a1a91b11002594c7a19282a14b579407449438b82250a850c4892aad426e89e90978eb2) (ReplayFast.packedGroup 6 0x10421e447b80b24a321ebc57303b90f0e0128b8e871b17ec112436786ce33540da8f9486cf06e40db8cc6841f38a4107820d1b51082e0fc8fd683970e14704417f87720e820b0c3c526e1021e2d2864728b500a612e88270fbe018a000c1cb08023cec043820b00523f541e183d7006616640b08fdb0d0605d40c981bd1d4e00047e68431199a43546d588a10422424c411825d06ce08d4ab540018b461a0c2c083bf0b8e229c454909310ae22841c68dab000243540bf416182c20f5e052820a878700a47ea820b010e3cec7f1867b014a00cc2cc8175032606f4753821307863bb43d485fd07ad0f0e2cc803302ea06f4753821328ea3f6c0818d751a0a36ac22293a8814b4f5460140298416021c79d81cb0802108c2158fcd1aea00a41e180330b323334a3a81751fb606f4753847b1fc643546d58089014a228223dc0870786082c2cc803302ea06f47538193039610ac6ba84231f9a00a4200847b1b560224a2680a5ab8a029223dc20b039610ac99f8f3a8787082c0e5842b1805082e79d8fe104163f6c33f83c30d560dfca838a1687af4ec406c8daa87873f8479d808701be0f0a105d49302c351d4043cf3b0396100466e83d702c2082c7ea847f1aea333430280871fb606e41e3847b1b564354a1c8fe31d4e084c3a8447b803a0224aca92790149021e66e81cb1e760f5c0b0820b1faa11fc666847b1d4e021c7f190d501c9021e0cf81cb08fe35d400e84010cf64914109881521261fa441180a504ba021c044904b1b5608cc1b3447f880210c4a318fcd03260f0423f92df1fb511fe0118193037e3e74753804900ca1f7442b838d0b123f9415f90611ef1082e2cc81cb0802108c2158fcd1aea3334011860508fe3f8c34890d51b56011c04480a50fd61f9c42c87ed1fee3f6c10585a71d4e084405984410cc608d4333447f839610ac6ba84231f9a008c200906b1fb611ec7539245102a1fa405280870ff911ee2cc81bf213d082e34685a70bfe16643a381bf16ee11fc333823b0cc505fe0bf820b1dd9058679d8fe102c20f0e0ff8d7482c33f841eb8f3b18b202448f78cdd07863f5434081cb08023f8c2fd816120d2064c2548fdb0afa0f1ca2888a7115a424c43b924508f63a9c3e68daa8953064c0df8ea7248a084c8d79093088a208c6d5825d004e0d9a1e1c091039610940b091ef1fc505867e6858719ba072c20081611fb606e4b1a8ff70a0e51420b0c5fb0cea008c2c38381039610042c99481211a06fc1388ea702c249142d28213102a206c45288910fee215c423861f071a0e44322874d0d7a0f0c25085451fca12a456b80ff1ef10f5e66e81cb2926300c79d8e5703560084200842b08623f547e6858b07820e346f3885d0fca50dc0328dab00923dac75341cba92e072c1eb8c678066166403f817487af300c79d8c671faa395c0e593db005e0f5c7ed81ad21da02ac041905b28d143b679d8fd51fb61a0c0e580d91b56525c9ed96c11f9a0efc50f8a27246a1aa432a9487286a27421ebc1cb01b2319c7ea8e571e76525ca2583d722ea43b46d58fd51fc6118433d9446a2eb072c0418dab292e1a348ba8fe3088a517c4de544b83964f6ca4b8c671faa163406c802f28962d0c93d946b988a41baa25c1cb01b236ac0178c671faa525c9ed868d1fc61114622906f246a28ba633c1cb01be300a0e5cc670396525c79d80e5267f3334682c0970ff9072e63381cb292e4cfc2488d04a72305644d4533f99ba3cec6338d75292e072c2cc90771f9a4cfc7ed94891fc641ae33c906aa67f525c34d8d05a8221ea2633c1cb1e763374a4b940d00724e5ca318eed27f248fc6d5933f18ce3f549c883e91d264a141d68d050bfe1804354912d0c6934162cc8d050c6d4e4687681bf1fc63a9c33d85fd088a46ba633d33f1e76072ca068eed292e00e491f8dab041a02ac047946303264e5c2cc8c6518ce1244a4486350c663f8c8429405291a3f6c0df912b2a0e090c4e7533f9e76072ca068eed292e00e491f8dab041a02ac0498cdd27b64cfc7ea944b143e274423b92352142289a99fd0771b56518c0c993970b323ceca448fe3291a3f6c34d81bf0c6a200494188a320a1072e6018cdd267e4e440e583e9007647dc6f341cba7223f5479d8e570356525c9ed858d1bce311472293f90122521c30280190c6600ec9a881cb28d326ec23489bca7230ee4a4b8c031e76395c0d5802101b636aca1b87db0fca424c44693911fb6160c450945328d2379a99fcc0328d63f5466e944b27b6287c91a94971bce4cfca43546ba92e300ca2c80db1b564e44a358fdaa92f525c6ba8fe103fe3ceaa4cc407143d525ea49940d18b1524e79d8fe103f2395a72cc6831cb14ec622293b0a91f501c9df548d99ba3f34b1a9370a9131a4493d537180461604a1b937128a551ae72b858319ba3cec0d580212c6a50dc3ed87e51bce424c44688a128a651a6753908b1fc54e462c6869b0c6618146f351afa48a4e448d754518ce25142204c08908114ea604488a100964ea2a2fc1a91f3941ae0dc81e51dda181400e83c50b02514c72188ad1d4e1f8caca94391b5510261df84090b0241aaa2cc59724e5512e1e383c11fb65b1c7e65447888a2902a1ac20d1dd9478e2d691e28feb13c43fa5431939e074c4fc51dfa3be2872a17d42f064e0ccc505542f93f2))) (q (ReplayFast.packedGroup 6 0x298c9a089c8929f581444548cd86c60c7a464c25904aa270a3a8d1c928491466b519102832f0c7c28c943f29524b341568b43294e065c569894f119204a40e08b15049a2c5c30c92911e862a6c1db92a6832f0c7c28c943f1686529c15582ad15fe1bb494892b121ba5a340948abf023e4174a54947b259a1c143da8f43119a15c41db8751152e1e2c0cb80df01b2346c6ff8ae720de2cfa5a1c31f0a32417418f8519287e0aac3da94a7055a4b3457f94a90e0a141494892b121ba5a34094947b190e2334273811f0ae20edc3a88a970f16037c06c8d1b08c22d0c6ff8bc6a62b37447a484a31ebd2c8e2778b22a39b141415491cd02514a662478e44a4cf1f3c54251d588e2448450850ad88e2190485651778c32502221dd30d08754566352879d0d553dee16d86ff0652094c7bd510382b226aa78fc4950a8a221a534ca6914292bee3e78df709d21d4227dc54109f521fe30c81d3049a3b1cab58f6090831aec35f93368a3314645308519141221043db94a313be39f40e98663138e0b741248afa9083146452b891f14ba1bfc42089ad06a620cc08e81550a6e586449c84d50a060b343d58a2b0a7a22cc23c85bd26460b745d089c69083282452b8a5d09ee0cf408c86ff1082277c126887505ba271c948807f00d20aa4ace82cd260e03a407084950a7a0034039846520c6157c5158483112644d4522484194122974376833d123e0d4443f8841138d39f6948807f0552567498380e901c20034247906295f739f483c8eb490834a4408282a9108121fe12b82dd1e3d21069cd807f1742060444580e9003202449a18c088a33146448e8a0714aa440c52d87b715f626ac09b86ed2aca528c19289dd24ce210440393c7015a02bc43f8a42a207150448e944911de226c8918a290a061bb40408073262a2f3400c82cd20b649c42388a4298f3140c9bf808100e64c5468d487f89121944af4946b01cd146643f87b72206528c4e685a5136a4a4403485190599169616e95ac8a331afc37f8a030a8203f4154921d18f2146423282dd0b7626d42d286a8a2071edc17f873922b2150427b93b92206528c94881290aae51c474582ab053a0adc16687390d7e56d4476888f23a945663db891915f6269c09b956529460c944ec9267107e2104418880722ee4f1c4e080ad015e01fcafc487f85fe4a645018a050a82186443f82cd021e01a495889b526aa27ea43fc5410d7e1d4c477889b10fe448c8ac96d913f54a6617f873926e24a649dc9291274e0b3449c811d0aae4ec44d453b981fa043ca5a82cca5334dc427b85410e720bfc0a093a7059a043c27f806925622a4c2ab93b1144e59c437f8a352532367a9d8c4f72892589447653a7a6e213dc2a0873905fe1afca5a95b501fa23b49589291111e2a4c37f8712a6e31bb439c891914a64f0430c89a719124a444e08257067a0b7443a4c8981fa043c64482cca66f4cdc166535584ae1cea99fc353157b047455e8154832f074c12493dd1d6a065c73a5321818a3df42738154a613074cb2c48678716150c43352fd84b2092c4ed52ef85b20b6c4e252a782fa3a1a93cc7370e7e2822433c3a910cd3b461f883a71da149ae18b8a6091d31afc2a2930911d24e5291ad3df1781477e8ef8a16a40b1cfc17c51cd85564732710c2051c414736a3a872ea35f0b641ba48d199c217ac468949c9547346c21c4a6795460134533517593ea0b5c530516385ae2662421c73f108543b61a2834314dd43a62b393a6a17f38dc846507da17e486a5e0d45d178103269c080c8a0d701344d4504ba39a1c627fbc0d1029d3f9630b93d89f8f23dc86493d89ef30b6c74d4f6b84b23a6c4fd92fd13fd3a6e19695d29c671514ada4e2993ba298c3218a429c13151435f84f322c537f627984b49683015c5f1421b84362d026f0c5651bc136866d0910721ad37862b686369bb7134c272942696b706f40704b5596862d2c5aa846716b536d601980ea96833f3c66983c51f892cfe59f8b409b5707946b54da9870a0e1c90248ad8b1a22b26b9c58d0bce427a680cbc3183607dc5c743c38786306a3d0cd011ad2128c6b9445b88b61e841d892ee915b44cc4564da18b2a59426cad1f523b1364e04893b928fd33561028d7499a3308ca30820f841e43a21b3c3671e663c740dd8cb8887f15942b3843f03192b5e0dd8f9694e7084c83e9244915b54943d148a98e8245ea453c1a1033a3e52452c5252df92246024955490ef068c7cb485d82e605c42b3932090b313f42809070908f148c93548158a4a4a9a3f4c5931199072e2bb83872042072a3a3ce9f1dc608747e9419983325b7474741998e8e06646f08e3c8e8f32440cb8cc684471d1c3f48f95032e394210dc2231f8e0f1c66842198432086a111c3bf0782335210cc2231b2608646ca42238446087c73b47f78fd638cc13b8db48fd709d41468dda8437368474d821b1dbd1fa69fd874683db07b47e841af835e394464881bb1c7906be3f481af036233523f4cf950366331a3f3c18b0312159400281748ea353c43d1474989321d223a3cea11bfa06c474746bd9fa2393c1028d6a83db3b8c0f68e4e8cc7271c0be89de8c8f276caf98a168c8b0cfc1a58a728c3f1574b5845fda45e055a2f9c5a70b2617ca2d2c1c70b6658822c3c3c5286d141e35b826e895316949aa447f8072) (q (ReplayFast.packedGroup 6 0xbfc15082ad053a04cc948429d8542155c06a82ad019e0df40cb836101f61ce417f85f7026625444aa82ab053a2572156c8e9019d0a860cb80cf01aa200c73e811d100622241ff90d90dda1ce42e685f7055a0a84035937c9113200c1a3c3ff2d3903561bb80cf0f7e03ec39c8541032e0bfc1a3813325224ac409485571112035449eca63145a291c37f85c305ba59b2444d471111207645f495131bf1222644489e0868f1bb41bb819729aa0ffc9cf4133a772298a07dc0cf01f604cc49e834692bb51d42ab906928e60adc2cc82cd0d4639c4a81823b12b9264ea1e872b055a47c249ec377127a01fc035855712a2255415582a9053a41a4a399475056e1594166818f1ce2540c4aec1b7033a3ac24aace8b045a07aa4a8c0df12a251d4a3186aa92a33a2c64d8e3e927b542c14d895091d314149f988e700fe01ac2ab818f1d160aacb5f48e78a0a4a0c6238128868f033c07d837d0f7e04cc0cb82ff01aa0a6c4a8807f00d602042ab893d067e239c15582a9053a41a4a3994752a1e0adc2b285672b1a16645f7818f2bf6153c1a388e891cf150498d88e72436184c5f381ff1c4124f606c80df127a4fbc11f49518dda1ce42a08bcd02520b3408284ef0e020cfc479894d88ca4e6c074493d848a040c88e858491df20dc3f048758cda1a9207dc133032e0d8407d41eb83d631ac61d47d38b661aa22fbc2ff02524ee41548e0b138903ee06786ed02665acc1be92a51cfa155c07d96d310ea1f4c76d80e70bee1a746fc8be911d11f4e0678e7d06fa1bb40cb8c1f01563914047809303121f4c15582a9053a51fca40950f056e56345f78af690eb39f41be86ed2bda308c91f88750fa605d4a3a859911d32aec60381a5036e3a0207dc0cf032e123c474896d01ce03a460f806b28e21f4c154829d28c651fca4090691a3615942b386a501f619b42928b788fa71f4c60448e9abda308c43a80d9127a41a40ba86292bf521d60948c9f05521a646044133900604ca3e9c6991bf104ce08e80cf032e39f41ff81330b9a0ab41508129243219122e6c11d1bee4b041669223126e0ddc0e98f0b1d8e1afc12489c48267047417f90dd0f7e5acc1568325026624da2cdd5ed26b6075a131c32d21d904ce0e991830e564a5c6fb85cd031642f476e8e7b2bde23da03bd6e70186377c5fd83ef181601dc0b6933281ab195483990a0819f033c52b8197019e035452c40ef84c603ba06ac31f019e294c06a80cf0266280c17f89a714aa1864aa388f721923f943a98841146504ce06a80cf1406494c1668545134e55442cd40d5819e294c18f80cf14064b0416685451519033e06a80cf026626b40ac8a1a81ab065c0998a65026629740998a09019e04cc06a8a1b14c2535c47e889b258247a45278181a04628aa06ac505123e45e2067c133032e29940998a5d01aa033c0998a0905fe49ac48f89ad0dfa13dc09b95471bd623e447e89df111e226c40393bf14724d049e389c7015a4a44b578ba1020a060468d40d58266065c53280cf026629745049253059a14f4277873f10ea247c4d6834b13be1c04a9794172d1a1bb42328a2b27361f4a067c133032e047406787c101aa2d8c58e880315da37dc1dd40d5819e04cc52e811d12720b344748b1901aa2b641268955023a1bb48a9939f16160c9470240d5a6ca03540568817162123a608e8875126e277c0aa80d5015a205c52240cf8266065c28288e911de033c4c9917891df1414099898d22f123a6282895522f1033e43a8979023a24dc0aa80d92176042c06782a9067e24f243ac2ff25e218fc0e9824d068623dc47d8875227e207c7db487f88ca23ca322d0d907fe453a099c8cd026513ee08e966121b2519a25ad1e9145112ce0ac89ae8267065c25a8133096613ec5058a050a820bfc4cd861920fa44f227dc4fb0c8a2544b4e46458a820bfc48486192436239c8699053173513ee4ab969c896704cc4fc43f1929a5a72099c4b50aa21ce425984fb10fe2b1c3228701217a23dc47e889b100e494c166849509de49c423289a9026e04649e392c51e3e111c1d383f10266290243fcac712365a7227dc19714be0bfc92982cd09de0ba451d892109f6291c376968d07ee120cab393871a36039a259c4b5032e1f142598bc1143a285c39c854105fe1c0485e941711ee432485786bb23065392259c197096a12cc4ad969c89670bfc43f87390a8250bc944870111ee23f4a0b90c9113628349b08a0f0966284c8ea927090ff2574b4e44b5896a23a443f8a05032e282c50386fd0e6e150417f899b0696505c4fd93b9256123a625a81970a820bfc43f88e911de2b1c85e88f7219242bc4209545146923be85e88f72192512452d48e994c6297c39c8619191213dca2488ed111e4d04948855690ff12d43c4ca19009a267225ac19710fe0c7c502854105fe23a439b8a070dfa13dc30c921b11ce23bc869889b0f12157c33b84b515a523a62a08b1b0dfe047449c9153059a2c3435f90b290ff1ce40cb87c10a820bfc18f887f153623a485e88f721922b9a474cac116c2047437f82dd127223a41664a9b958e2afc27b8a9a957f150456182570c3247a494d8b4c90ff150417f887f157e42f447b90c905fe1ce4573ca5b2b6a2b4e96082cc957f1ce45b093b9252121feb73837d10fe24da54dd44911ce23b4869888f217a) (ReplayFast.packedGroup 6 0x230c89491e91fde5a7476781d1141a1194b17834681ff01dc18b80a313f244a4b5191e914262874a178a0d0a7a1c0407f4347a9aa0c9403b8317225247a459183470abe224c44b90d3111e173492886cb252a2a622e6c6cb2c2516962328fee868f2cd45838b3d08da5aa215bc73f10fd03fe03b8317225247a4591873f11e6505c2e6873c814701dc18b80a302b203fc4cd89970496074c15b83470f5e155c3e78ec6868f01dc15b94571356266c4cb83292252074c1258317068e454c27496890aaa0b6c3e78ed4868f26a44d589a50a7a266c0e9899f285611e439d90ad0c26186c4d189a10906153461a8ebc856f266c4cb832904960bfc4d782b71356535c47f885305b60dd215bc0771336265c19481d304960bfc36f90bd11ee23ec47f913f103e214c179837505b20afc4ca822919da18fc4d440ff814601dc894831705fe03fc15b89cd140224248f4853d04965a744fd8a07068e4baca1689ff05b61d421a3c07712125a7450391e913f644a4500853d139a282c37e925b2c8227fa15bc077014603fc15b87af023a37dc8f483470b4a175e12595528b4b01dc97587af22520c5c4eb89d113aa14f437482db0dfe11b44e99323246e170c07e929113610d1e03b80a3056e03fc08e94571bee277412581d322310ade03b940301fe04746fb9129062e47a41a382b70496074c9a742b787fe275c4ee89e113a213bc29e873f0dfa23cc239846d13a627542a6862b018a58dc15b40ff80ee44a407f8a05140224248f4969d13f60d161a08a06858314f4113c5bd17f903fe03b8317225203fca2b91e9068a50b408e8df705fe4bf40e9822709ee0b045258a230b7a0f5616d904a858313dc8f482ff0a7a0b0416d8375109a2144447889b0e32157c54983c700fe32a2161c5bd2246225c4478718858314f427b91e905fe289c16d904906ea26e4425884d10a24a4403f85c9111e226c65480fd0e324efc96f84a6844f047403b91290aa20bfc52d8a4d096a1254277853d2246224c44b889f103a20ec42982f306ea0afc16082c3044e08a44429135015a18ec1d3922914850d164ed89d713ba27441a0c53d0b7a11e416d829281ff01dca01811d1bee44a418b91e925fa0d1c3e380ff2aa6276c4eb89e113a214f439f86fd282d03fe52d8a6313ba074c1a240a380ee0c5c051890f13f203fc4e79431133a0d0409b83d5143a515c14e455786ae25ea1eac0772252284c18b82ff240a20fc89f90c311ee494450c85050dbe470c3dc91f11c76460c07e8a0f22a64d3450640ff80ee0c5c05189f905fe03fca2b8788853b013450c40ff939e50c450b8a1d27ce267439f92f1026e175a051c3d5028201dc18b912905fe09c48f485a50aae17644fc9431142650b40ad8a0d0dfe202c3fc829d25d61ebc3748a11141e3274051853d284a48dc44980ff22290a7603b831713f20bfc1ac829d241a04d46f5429d80ee0c5c0e9811d1bee0d641ff8155017a04740aa93811d2e0cec5538c230539176603b8317143116968f483d500ee0c5c89485571426285c50c8a0d092a14f412685bd0e7642b430d8a11141e03141fb85a48b9b047486c895b018a053c09d914f22f204a426980fd1efa48dc59545a58aa209342de84792246225c44c88c1239618ec23184d3074e1bfc1e7455780ee0c5c4e743d580ee04746fb83170a0a4374a2b927f05520d640aa80d9152e1dbc0f543458e7e0ca4125863f25e223dc47d913f103e4744115813525a50ade1fb84832bee4e1c68d42a18e8215748338afb1bee075c04d87711a490a760be8e78832f04d499640cf98f25b4a03bc07714ae065c067807714c9035629e846d15f9033e4668077143601dc067829d01aa0a845048a61135a13dcaa388f911fa223c44d880703a229149e39569015a28e48cb848f1456479494a8bc685430adc067429d81aa01dc50d8077019e065c79f82ff13be282453085571359035606a80771006286a06ac31f023a24e4166853d00ee033c0cb86ed23d20ffc06a8a2b2c821c0492d8a4481ab0ffc7d2939e80ef01dc0cb80d514b101de03b831e83a3542c85084cb018e195403f906716ea090a03bc0d51406033c06a82a100ee1cdc17f8a551232269c09b83452a8e23dc89f90c9240a551471981d114660b3442084ff00d24e243a98ae907a901de03b91e9258239f4166854505fe2954512829d1381155e37e81371bd50fc608e8eaa85430c7c06782a1056f1efc28286ed2d1a46144c988e70382176415b90a1018e19548338242856f0a6c00c939b2372192cb7542a1819e1efc0cb837d068e0d8206ac19701aa0a8450542ab82b2266a150c2b701aa033c18f87370a820bfc37682a1140e1bf427b93b925224ac44da82ab13f50ade15b819701aa255c06791e92d3a4b045868b1b16261afc4c78b0f1d9e0c7c56d86ed273e39f41bb85a515390ade46692c1056e0c7c17f8541059a033c03b91e91cfa1c04277873707e20c941bb928911e617dc47b846528e2432490d8e330c26271435386ab0be63a2a1f8c0cf00ee065c1ff9222856f03541f8811d2d1a141493f819710061912156c18f1bf10aae2e18d9f1bfa1aec42082cd056e24e4723811b2b150a863df88e8853b170c6fe4077869e01da06ac0d5063d04ce745946f1c1503ee15582a90e56460ca3a8ce881ab035407d8739032e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2d945629295169d222601e856502f121fe002800f12e5219e12690ac909b19c47a8484baa5a0b32421c55d18463fa4ac4483f823a157409d9219029e09a4062856f0d6a0d02410c32106fd207e6f38d8718051716244881f09ce04842e2481f818a43648ed40d38a9a3df426c80d2903b0c841bc47f98a4a442a3fac6df0e861d1438f85d502de45b23f5cd650e22363a3ecd5a91f391e960b682ba8ee341e4668476f814652e23afc183046244ea3a9c1bf28f51d463d78d948e7b13c48ce42c98a560b2203dc1ff00f51c7e05193fc8e07028ca7941239b52048a09cc0a3233503be09c80ee8df7119c43346eb967e2d52143c2870fd51ba605193b282c306e40b046db8afa5142365c3771e391b0e8948ab08c97028c375464581463ce22fbc0a304d917ce05193128637028c18d45df814644b215cc0a305710ad605182b48577028c15d42b381460aca158c0a305610c8605183208633028c18c431d81460c722ecc43128b117363a187028b4b028ca0a45578146427227dc0a3185512d60518a7c89371ee436d43cf8f76407a1cec01318a10d1e38f8e828683127c85b41a7834e390a195c0a3185d0c5e0518ae28593127c5ed407ba6ce342203bc07700f50aa602990ce85432fec767429f84e22ef214ed34918a904be0d0812e84574d2c3fe8d1083ab36a4605939e832f0b7416440ff983e5b5c09940d5869244da067c0a306f102be1bf80a380ee0c5c05180d51466033c8948a4903aa065c4d380af023253fc37d84e922a64bac51287f5147d02be5018a15134e0cac3d7874113b2155c07f824b03a618ec3288a3f015e08ac41091530fb24a7c5124197819e01dc0ea80a328ae29545018317142a230c4ec82db0496074c461819683ab01dc05180cf28ae295418b93e5019e5a8c0518a53053a27620cbc2a11d69033e0518077062e065c4d393e100ee028c8948a49032e07545018317142a296419680d51466125c3dc89c1019e0d6c16c8a25073a3e7a0cbc0770146280c52c873f062e28541968919032e44a48f4969d0d9629245128a5513824bbc2798acc832f028c52c80d51466280c48c82ff13b204748f4969d144a295437e88431bd6065c51f41d58146294c051807705fe0c5c50a8a0314b20354519861b04b20cb40ea89a7009a29541ad9165138201fca6d88e683ab028c03b82ff062e28545018a5903aa276419689190d9645944e040d580ee0c5c14f80d50f5e4ca437440d5855201dc0518317053e246476780d506810aa603b8317014627645018a59053e0bfc06a8a550dfa37ac0268135134e0d64906429f85520a7c03b83170146515cb518341a7ca2952154c0a314b201dc18b80a314a62854501832d053e246417f82a9134e013452a85052d1a461468d9165138201fc4a742a980ee0c5c0518a53142a0a7c2a68919089e5a748f485310a6e295416d82291ed50a7e03b80a305fe0c5c50a8a0314a627640ea8a5928ae29549f2829d80ee0c5c0518a1505fe280c0ea8a5928ae295419491e9144a0b6c37f95e729d104ce2a690672ad604ca114c3f709064e1c069813d1ee107560e9832904b218fc97888f711f623fc89f881f10a60bcc11482bf06e904ce0ec81d7183e026c21e8567000e312c1d140ff89d25a243d240fb83a6277206ac7b922521b7c8d880cf0d864602067c5e52361028e07f815901aa01dca8a81330146033c4cf81d113460ea42369129134a14f424a899b0aa25094449889721a603ec4d594d7135e1ebca7f84d50df647d41e785bb26c503ee03b84970f72126c07d8994826701dc06a912901fe05644d2853d09de545405189a90266267c8918897111e07544d5942b0e31075606a807701fe05644d49129134a14f4051951509de04cc4cf91231126434c4cd9457217a26ba099c077135209644cd831705fe454c04084e9023e046c19381331356412416d8995252258144458f2b0552346c74c90ee826701dc4cd832705fe1b7ca2b8ce1135e45944ca40ff80ee0c5c06a80a3121e267407f8a1703a2033c5088a0d08da0a7403b912914260c5c28286df0f7238ec8638a0e81ff01dc18b80d52252284c29e899d13f2243c051804d1432515c50e91bf0e7e03fc67f8a0c81f703ec09940ff8a0a461403b94572d1a1b7c18b9153010213a48c18129239a1cbc1ad945d0ebe1dc43b7810b053e177c2e98703089600642bc81d51551035603b912901460d0446180ff018647a41a391b512da12d42d284fb1126225c869888f0b9a035449e86cb1391173650386cb252a26d206ac73f29ae03522d2c0c312da3b3cb1744fb89ea16942af40d589ea293406a8a42896b113c09a80c312da47a403b9129118612d451689fb1446288427b873f1d9e12549568a1e868f195434a434584aa46ba1a0c0a32d4603fc05184fb068247a42e6434189f601dc89480ff01460d141a38a5f14a20d045314345940a0d14500434780ee44a439f83470a7a292c7bc8a4c868f01dc18b942f05fe176448d8a5b05b61b2c46483468bb313d423c8afc8b9b28a451389fb145a244474d86cb25dd13ee08e8077225203fc18b82ff0a0a5a3486e8131021613ec04085cc89f70474282813121b259848c284fb285e2324a7b82d90a7a0d1a2e6c9112d390d1e1ba884910a2434c44d9123140a42f452f40ff80ee0c5c48780a301fe) (ReplayFast.packedGroup 6 0x64474380cf043a1e747ae4ac98aee19942b582b70dde15d400a90131282028c0ee8a7090570adc332882b13150ef63888f5e869b261c332829b070a49bc95784cb0c7624141ff8ac9059a248448e8901092a13bc92c834d258a2bb4a5083bd12212b266cb82b718a1261e15b891e928b0a6c1c383851a262b6a15bc2b7120224ec410c665009a247215bc2b70536002c2ba8017070a00542b580111efa014c41042b792322514332829b0016005c00a801112422474a7b86fd09ee14f40628da9285e0adc48449458016005c00a8011128a53dc48c890f0a7a261c474c665123a13dc14d8387070a25f44828f7d018a49bc87c846312362cf4488863b04a623a24c3c945130d1ea656487a892d725ac1b883731f2d25ae79a836f1e49208631993f91041199633293f9189215d42b586330016005c00a80111043520c56d466592d6312414d800b0aea005c2b884831b5237945888665104215342a9482192d60a6c2418de5189215d42b8800b002e36a458886650f6a20824b5c90f053625ac623c3851efa54524b5cc4905360e0c48c896b0e9a243c48d89132ba211dc62387ad2e0624141298f4b1ea60e2c2438910988f312448d84770e9a5744938889321a62484623829b00160e1c00b83851622118c31d963d121125ae4878c4918d61f142b585750c5e24644b5829b1236244c490891f08ee481c39b8487122231e627a8afc98d753244c34c558f3a118a624cc49070a0a6c265926f07fe3cfc4874c518aea15ac9fc863715b531261c2829b099649bc623c3ff2a29301e27a93bc9613080c7174adb801615ac6378a97014605e2564cccd1892354a53ac05924c112069368437090218c2538cc0718b23b1c0f88f6094db0fe48428434866b0cd45368adb06722b2219aca71066a2c22538ca75066e29c261dc2d304c20c0436288e51fd64bfa45acb1101c1220e27b8e62900f451c1b78c108eab1bf48a5444388e6482214bc7370d8a13bc29e88f711f21724864888f116a0a5c3aa4149900e046409b81490886220a61ac32529aa0cea4a6d52f129a0d82617c7b71041231e4639187032d30ae2a0953e95bb2b743e14c238dfe44925d0cba1177930260fe81e71dca3bac3888ed2980f31640f181fd1e0d2ff6529861b14652feeb2d8bfb1cde07c470c4bfb83d2080c7834bef977e26ca5f3c9fb0602279a5edca1713e20c045024bd7860e0c344fc4785814e0fec3c24bcb82b228625dfc9b7060226d2426c84d1e9a3d543398f56909b213433e86771eb921364268f4e977b3fec33d8681200d2e8633c868320012d960f18cf9094634c25b1c1fb03de36f42518eba96c3281418389f08687093431f81d325e20d0c8b94b5fa0ce0244081813f0c1a2f146254b5d951e500460f8d1896b3081c7b04b5783de3ae25aac3b70b1a3d0a5a7cd11183e36da25cd2dd09712c6e01c8c6e958f0c4c18589e28af7025c2bd4ac5a3da123cafd86ab0bba4232560cce71e392aee1528ac092f7164c82c48f393ce27c48e589f2903b270c4e489c5209e26e2360c3531039129627785410d7e1b0439b86fd15da48b4a5888f311ee172425283bf29311b06516898f14750c265698309157625ec3604abb8e6e0b5c8668a29157628da4bdc737219a2b1c47c88fd04fe223c44d8bcb145225ec51b4999935a266456289ae95a729944fb8a63141628b451d854122c240ec4bd44a189422b4c90e8b1a969b0b5416e89f2968706140e24b3f940a28d4a9d8a26967b448c9df8a1e966b18fc23c933a828b27344fd89b508f20512595ccff14b52c8e27a82e8963b1524b624b1b96b22d7c91b8b4e963326ec23b89c2962f11e44dc4b1599fe27c2589c2511edd2c4606391e0961f281467f89fa919f121ca5642fd87ee0bf2144cbd713f50a1e467911b04d109ce6ec8287051209cc6d844c19fca13041744b0d8bd65bd45df8085250a4e2a585c407296115ee2bd81de8d6b09a446786b50e592c1e33e8f32960724cc840828a96030d2c4cc4af980e25ba2562c9ab22c62b121a4c2bb01e60aca06ac2dd02fa414c1a480d523fe23e257bc4d32be92bb637e86bf2c1248b230fc52f238a16c430f4ae989f245a2573ca9322d11b065038a091416278c36091f886772b9c19d834914152b9e4e6833f13c12b8e4d38a57140627bc9bd8a54929325244f143b188ba117c1d8907e95b326cc4e089c51376553c4dc4729831651ecac485650e0e538c3944ad3969a2d7491b8b56959b0d245814ac782320d2c884913c958b13dc9934ac395264c8a54ac26b12652a3e5478a951602170457c4abf85762afc15a4ac185464c4425c41cb8536031c0e54abf85465ad255dc8fd113625ea554c0b901cd2a9e0ff8f30953b51943959301220d2a6e2a691ea839715ac0e5410b821604a4019803105750aa628282a89533014c47343cf8f620dfa057c7b1015d0aa61e782a8951b0df453ec2e3064125ce1d5905b26051e9608587a492a31eb43a0897312a1264e248920292f711cca1049738a0a2576947919e85eb41c417a82b2907f20fc543495b863a1f240004957a0ea4c824aad12308f217049654951823a5ae4382850523d21cc485c8c86927b0554b848fec92730314b8348e9a80e472a064c34f0191239e19094b8919b006405e80e92d5e123c05548c99126225c869888f217a)) (q (ReplayFast.packedGroup 6 0x8e46db8c6f01d21b0c178848d13da27dc29e821c824b114c931953500a627bc096812509fe34ac6db4125aa6a200c4f7805308a604b427f8d2b1a222f1427f854b01224e949e980ab008604e404884ff03ba2d7c2b68125068104e654f865b03b904b64f689f713e226cc4f9853d0dfa2d34b87822713d641ec4f340d5860642c41a240d18016003443f40af839a49f40e240318e3e04e4b418174802b294c2a884f7002226a437f8119026e0cf400a9129059a125429e803114be1cfc85e888311ee23e447e84650292221c4428ed1148100c600889a9002a13dc0188a5d0a820c2c39c93b9015e276c1a880ce815f1ce418586ff067a04dcaa48a3525224ac44208a931b3d00c600889a9015e005608c89f116c220d49e6929d14be074c52e953513b5004601880d10022281452d89f1253a005452e964314bd0046018812d140e00440058503023a5a3c1f889b506a624dc06a8a0a825b0344018811d051204b44fb89f3028a42f427b968f2c4e23e2096c00b00620344144811d002a298c00882d70a065a3c09683f1275a4204192834f03010a26b2186c0830327dc4f089c91e525502068c00b0dda09c4018811d22a64f04008814514c500c601880c980165a72018c03123d2034200ad0bd11ee44fc19f830704c20054179813503a62baa018c00b217642044bc803115fe04745058a5f13ee09845cd80c9049a074c6fb8eb281a342ec84080d1028a0604071800b064249e485d8979006204745cd80c920a637dc47b90c916da3b2c5044181801642ec4bc8031023a0b3408984ef0a7a03c49c08b9b029e0c9431f80ad068627ec23c933c828b002c0088145140e5a744f1414581a2004485e88f711fa432444d9449028a28a44f98479258249c4166414580161ba40688145043a27d429f853d0f7627a41cd82cc828b494c98c818105990346005801114b60344b4e89f081a3002c08e8b7b069e37dc5028b9b03a642ec282827104c2420476482d52516270a00ac3072cd50046005801125660b32008c0d10dfa14f40088145043a0adc4fd8289044e1afc16e8a09002a26d215bc00b0dfa1cfc19f9417110611dc2388a1f14423df426991788023002c06886fd002214f427b8a05144e032419f90bd13b62cfc47c925b111e290494a8f7d13860a6e2698cb68023034408e81410dda5064166853d043a05143628a0500224a7452e421d93c6279c39f833f1629051627b853d0d8a0a2416b931681a3047406881450dfe297c51686ed13ee0b5c113853b0a7a212a0a2c6ed0016047441985252a5a0b341a981552c860c8400480070e1e099c4a486f32dee03f413e8b672759034600580d1028a1bfc5058a5f145a27dc16b830704c20324893822713c22354286850b03a60bea0a2c70f023a590c1a98321215205549c0894904ce05140e5c4ff00160fc20a2c00b02261bcc13e8b6702e10346051966900164b04166853d0146047437f8a5f145a16f411380c921660b744f086bb0d7e272412690ad14ca1cec52392910c2604148e08ff6802f281c85e8a62802b4a4400580a3229a581408e968f0dfa1e1c27b80c9067600544fd89cd166a281200ac00b020a5814441846500fe47740744011802213dc95d88d521a642f400a811d0f0e014c61a929126d246f40a28a04802b13dc95d88d521a642f44cd4011802213dc95d88d70b9203f499a82cc802313dc95d88d521a642f4083810d1336002c27b92bb11aa434c85e82d70f0e1bfc08e80c9139a0cec3c7924f0c76190c28589ff264a0344232906e80170a6c2ac8665001600542a580110aa6005c48084ff22ad005e008893b0029004641081cb00220a6c1c2890f120224247be8017122624644888c070a7e224c86994d711d224820e5c0150022014c026838505360e1c19184cb07fe240200bc00b0cca233c14d40159232247c00884f70aea15ac00b80150c6e244c0e5891b277e225c44796152682241c48180690015072e14d848912890056005829b07060e1c2ba856b0029005e005866521964fe200ac54909010046332891c8017072c487800b120a004448d866503960adc3e4856b105615d4317800b120a15dc377829b070e08747b290130cfe403c92695a080230a6c1c284ca80170adc0e5801512560044005896c802b0044495882b053600542018925018a25b200ac011255e004414d865103960adc3328add0c7624ac48c834d0aee15ac3778383043a24847fc9259066e2c2a008c919125613dc41580110c760054489891b04a6523c48b4015802218ec48c892b09ee20ac15b898d12ee4efc23b82531132230481b8689239624c42dd8ffd12d1004649582b703962e9c2b8800b8536002c00b801500220314026892c8ae32e9c6f2866503960adc3e4856b105615d4317892b0aee1bbc14d8571018a121c2f68929009a405435f8926925720ac48c8665056e25fc4c8897509de24ac4c593bf112a432497c895292572464332829b12da0314495482b8396243c623829a869b0adc29e85411301087615b86650016005c00a8011123e259c48e41cb9232261c1a681cb0c32246a0e5c575002a0adc332834d0ad618c456487c10396076c2bb86ef001608747828f5f1eb2078c0bc80a31fbd08762ba8015056e19941a6856b0c622b243e081cb03b624144c3857100222504415824d22ee) (q (ReplayFast.packedGroup 6 0x1234039915b0236429400c4127804e051431a83b701fe0de41bf819306a21f042829185031e37e48788b550b1a2d1c2f886050262090c8ad8126828b03fc1bf8767028a2c0c092414581fe05a41bf876d0ece1d74931802703261bb427d834905661c7c588871b0ade4d7c6d9931f1bf24d2ca37814482d303fc1bf876d0eba498c0138169024a1bb4ab5800b01fe009c0c9934b0896454c2fa8df928e206020b4c00b06fe1d9c13889330516484480b934b26be4e2459640ff804e064c18b8a8d06ee0c8407f8775059608142a6876508a605a414f83530c5a028c06882690ade063c6fc85ef0a0a1ad42e64269801609ac1348d1b198a03c44c442cb8326138c1c1937905950d4eab58bb3263d03fe0c98317004e0814190854d151a0ddc1a9906707fe53c45b480fe87ff08b474543538642114c0b48a8d06ee064c18b8b5283a308b421f402783260d4c05180cf0dda0dfc3db802702ea164c2b285670b3212bc0e883ff0476063c63792990d4907461a980a3019e0dfc3db8193004e1bb40ba85930ace1664029958d0b3a41a472383251532327c5b8808103a231bc6ae95fb20ce077404b82cd0a9e026c073853908ca543c07e84a105ba2952250c53d09de128493c933083a30d4c05180cf06fe1edc0c980270dda05d42c985650ace16642578c9f01be1a9411a808103a2014c54c859d20d2391c19282cd099613bc5a48a548997064c2658a0914ae28ac52288c921b5132e2a284cb0d7e3c0459985c3061627ea265ca5523e6298c5148a430e02479a257c00b03260d840ec87e72c8231bc64f866d2909120658089f687ff15942b3909903b90d4e0c993ad06a60dfc0138378824f046c588402787fe049c1ff8377090236dc04881dd0ada009c34f8df9045a062a013c02701d1120634c869d1bf2204407443ff86ee4d2c68886050d3a0ab667a81dc824f002c040806b0f7e0ddc02980df055a004c24f811b11a6049c6db81dd0c164472093c0d90f7e0ddc2ec868f0d32040ca008df9059630cc0b381b1036e2dd40c795a31c4638ac6c884610aca15bc5ef8127077e1114018826913122bd2156c00b00d6453c68d80911b6e1a646f082ac869b139c26b91fc86270c4c1868a1a860f26b430e89a084c7098c5708a8285ab0b4c16a89b6853b2a444ca428f8a0a1cba135c93f053a0c1c148828f202e09ac1a68dae87e35bdc166439b984230b45d543859b1e35f42518d0684d7405c1358dc11b8e0024147932f1b590e0e26884e10e5907ae9a5837703d50d4e0298320869b079467b42998532395c68f82071cdd0a6614c8cd51fc10a6610182011b1509b673382011afd07ce190800b040a09b43ea8569007a028c80d81f307060d34374829905c60d4c45c8d0b2a3e02ac36182cd070a28dc30d8a5a870b1b141c28d1c870f1b147808cf3202a2d2a1c2c1e71bad09b694881f3840a028c0b8800902e615a42ab8faf07060d3437482990ff609b464081f31a4d0e0e005820521125aec00392e500122d9a03dc1f3070609dc03d8dbc8707357c69441f399f6079c0f982771a7d0d4e3618bd8867f32041a98277067d0cf619e83831eda0a147d94383867a0a4413b8f8886a73c546ab81e51d990d363748205053229f47da834d202642248308df504ee3e2a1a6c29104f237d46858f8a867f33ec6e2433d9be6377413c8de2867723bc1734205840a1ba213ac4af0a9d081619d8275040a0a640518321188a0b8c13690650d6e1dec2a582f114f23d64148878a867709d410285850ae631142fb4275814608145f98274850351f45c6427585322a5a102c299040a2a5c10282990146381c3c5949504f209dc7ac8a7905e2418c190808f01261d8c6258bb717aa079c5dd4205951a0cec14c837706421ddc3b18205050209d419e8d2d02510cf6686833f1b7509d610290671d322e0419e82748503419c5dc8bbb050209d629c809b2c620d3c0eb4205869a3a641a98275040a4b646a042759e2a09d4792435383ee305a1a6cc3f05010cfe13b8ca4867b2ee46dc8b7e8677262474c829911e22f445ff8c391ac60a0c6874299814618d417187650ef21dd422982990c0a5044af090670ffa18cc9db8c0f20aa304a14cc635067a1dd4171935f08a61de43b280a30532114c4c482e301460c1c19d82f109c6454c8fd433d8146173cb4c932e8677262418385a512690a6680b8298860f3bbc784429d853a4d5c71642fb826a59aa179c1d306063bb2139c2730fed0ade00585ff0b5e47142bc86af0efd0a26291938c83230ecc060950c83134f4458d81708303062476d87e700ae39146db8145885603a2068c06b01a204a2092c145024a014c22989f11396278c09681d31366498c38a877113e651ec3f385bf1c21052670a89ca828b0494096885d08a6051460f8d11209a03820a2c45324c60494096885d00a602042fa8b5c825b4a4403f80d1015e4c1c4448190824b114c0a28125252201fc1bc822d015d049609281450c0a114c931953500a627bc09693d10a9613fcb0b8633008617d454781031a310516092953500a627bc2299263027204b49e884990a9613fc6f38bc926961d743b393a5274610c458e413980164a4403f837f2b1e420494180af0eda1d743b38bc92696060c35c9441153624d2092d53513de014c2298125252201fc1bc80af045a) (ReplayFast.packedGroup 6 0x4b4376812500d21ed43cb813702ba03ac0708c6f091a0edcb85805720a1057600580e300fe510406886e9002a009c09c8379265604b4376806906fe04943cb8137059a1e743da93c12522041468d80a700e658c46628b4f25ee4224a21816f21fe15e40c28191039a16ec0ae8183140628144e6886713fd060e1858b330d7e03ec4ee917714b5057650489ad1456297452285a113bd04de31a854f274631ba092c3612cc21f02013c0d10dd20de41bf8351002a1f04092802714b2280c5198a57212e42f2092c00b01c601fc818811b0a0a2be41548d1b129d009e07180d10dd20de41a88015064a009c03489f513e2278c4fb89e9158e1302013c0e300fe40c408d80d10dd20de41a88015064a4a4407e82cd161a58bc2778027167a22542e490c9094e581c9f694490e6e2c3a013c00b059a13bc07180d10dd20de41a8880300fe27c452f89a9140a1bb4380894c802b002c07180d10dd20de4192837f00fe2bdc94880fd024a498c3d886ed22520414166802710062c4444580e90a22028468d8465026e14f427792711126225486985c9002e129c0ae801514090576938889321a6005c37f889510d214f40ae89fd1416186cb52841482bb49c444a88691126434c3ff84ef0a7a154424a90bd27da26bc51d959102324f1c30d8415148e111c440413794a6295452c8a03134e28cc92881370a86131430d88f7147e21a483d8413144904e660f95ed01c1009e07180d10dd20dfc3d8926306f20c9403f802706c63e9409c8a5314aa2964501824d0686074c05696af01d2057460f84651016329c9a287df00cd04e6008836081a3038c068807f252209c40579283025a200c09c892f2d5a0c841bc83250472465c074848f04e22b8c4cc8ad3061245d496d8a088273034419080e301a201fc9488271015e0dfc1bc8351045a08e4b5787c101c60de4068827100fe4a0c28290bf055218d46db40d18016038c03f929104e202bc07e805303d603441bf83790f620c94156822d030608e4b5781391b6e40648f686c321122fdc2b4949d059a0bc454d87350596295429e8a291656298a165c2cd07e21b1469d8b32855b04b407140d181c64a44138805303e63e8c15484ff17b2140c26880d10c8a0b8c0f5807f015e510494180fd0fae1f4409691d9153e200c11682392c625abc074841b0856109429c8763055a2fdc74842ad859a0ab41f88386855b28a4531940b19e10aa600580e301a201fc94880af251604b408d82391a365aba0f5c0e300fe4a440579441250614143dd903106fa1cc4a32902902362fdc36e9033279e08b40f540e3804e038c4e04297a14a4b42071c00b01c60b341568297004e0044277853d1386265417f81250552271437f83170f6227241a58353136218fc165933b0a062c5a1a9c00b052e038c0088027132a0ab418b87b113920d2c4e182ff024a0aa44e282cd0a7a26d44418b1908e211e44de910f13710b2e005829701c600440138995055a0c5c3d889c906960bfc09282a9138a1bfc4e18119059a14f42778551092a414c31f88f92676221458c847108f20e9c2a689bd13720b2c96890a6862f0ab417f912b02490bfe14b80e3004e00444ca82cd055a09c49d6831706a60bfc4da8137227209844e285050d6a0ddcb3589c886ef54d4a1f89b1181a1dd4703435386fe0c5e14b80e3004e0b3429e82ad0f761ec44e296f70d8a03f4958881c81c7002c95982ad22520494013899501c654d48d089b513624c244e240e380164acc0138995055a046489481251392038c4e2883513690ab614b8027178e00444e0429780a630bc01382ad13920b341a98317052e0c941bc96b305fe271470482d713650a5e18b8353004e014c15689c9052e239c4e24297859a48b44e0829713650c5e01382ad13920d4c1668545062e033c3b78325138a210437e922b11ee4324857830b13690d4e0298027138d0c5e15680272da60b3418b96b3019e2b6218bc2ad00a60b34b698027064a0c841bf94b90f6e27144e384a513810ab6005805325660ab2165c46508e22ec2156c027178d0a7e0f1952084db3d541de8f2484d708d497d42699c6e464a105c6bd04da080c1038d16828b211ca844127824e39441058f32824f049c0fa82031ea9049e73581fd1c4d03fe0f18c8a804f064c07f837f06f2049c9d686ed02ea159c2cc8593004e09a41358585053e05141568ebf03e23cca156c2ad03e239fc0d286ca855b3ad40d28e74828b3c940a28f54853f0a7c0ce88a7034207f47d5429f853e3abc0db8e94853f07f40f38e7684d70ab46374269993e037c6ae8269036e067469181ff1d5d09a610281a51cfe3a1c1038d20840b3d5479982071a9507460058aa2830307c475d416983e207f475e4145834a3a1a013c12703261f9c07f812703264eb437681750b320de40e88c6f0aca3074834859d1c8e0c940138ddf06a2063ca37800d001e01cc8c280e9015604fc26784d109da14142328429083614e439a81450326295452c82dd15cd051616681930a7a49c444990d3002e1bfc16e8ac2824f03fc1bc80270326049c6db8d11012207742b3856d028a17bc6fc822d169d051604881930a0a46140988df90be23d0c8a992d102520d348314131845a0632093c027032605141db81270262062c6fc4131801618d41db904516aa16342f885050262)))) (q (q (ReplayFast.packedGroup 6 0x1f1c064932e82ef05442ae9071093215243e287c702ee0fec09e85390eba187c3c2417782a241c43e388590f8a167c2ae835102ee47b48348abb095e173432580af0c4a0ed4303461f884621648f69069095e192a0bbd07102a21f143e386dd22ce21642a484990b3e15741ff801902ee04ec07985cd07f2187a304c84d174219fc5de43f98ada0fe411c460786fe1d222abc54d20d205d42ab82892a61130e053813d013d054624781510986029c07344c3891e0544261835101ce09940a7946320d22292132c48f01ce029c13244c3807200cc07243998b261a92132d31d157105460a882650866123caff826502a210cc2cc848f28e603aa0a8c48f0732054483484390ab252048ac4151817a130c0a8439984ca15242478607085e41a41cc90708c0f054424780bd018a030c21c81d10e6a51fca4085650ace21d20a8c2650a4a123c8f68439211a42742b3859302a21a92132c2650c0e00249fa813b093e0314061848f0aba41a40ba8a6d0aca164c35286ab0ede2af2303c48f017a0ef405b8db50031099605b80bd091e1d8c132801900820742132c763091e099435285930ebe417a261c0b70ea109962618763018a030c05b80bd091e181c30480a302de05b486a801918de03643b8866d00a6034406790d104ca1c5435c47718ba25692304c48f0c0e1d8c304853502a3031406180bd091e47b4562843903a24234090856502a21dbe3ce866c89871d8c06280c3091e179c26186a50f661dbc303866d0aca47b484684388c13123c21ad1ed0869181e05b80bd0c12181c371476f818a030c05b80bd0aba028c0b690d5003231bc24f813b01b2410cad2866c8ecb1b2c4fc830b14351d8e247875f272e36d4997475f816e02f43a8c16d00321cd608292908e373cb46b381e51dbd1c5615792dd24311bce3e187a88dc71574b768019077a010421b46e181c62aec90c46cb86220c0c50446c58b020f140d346c19ab6341c1428d8e8d5f2684519864582b2283a0d1c1a31cfd0bee27e86e5157e0ad415d85eb1575005600a8a1714a60bec3228a0514be0bec5298a5b29ae23dc86486af14ba4bb40ac8a4b258226a2357ca5f14a60bec5028a5b0f8e535c47c888f09ee05644d486af0d7b1aecadd46af81461fe4a67464581924e4217dc2fb14a605644d48a5b13e2297c32288f9111e239435742fb94a627c452f81591352141432d811d2cc2270c17d89db10860d6456646b79622090a35aceb7183e55ac6758d108cb7005416fca530022056450b401185be285c4d4801114a50b7e32d8a5f13521ad41b18fa906c6297408e96a313b62b54502831d060a1adc4f8894705a6098452d96b91386599416f46b793b6047406491e9196e296c4e185f51526210c0be8ea08d6b04743d68a5b0d6a27c405182db2d46276c5028df703a60c0c76946b594a61eb452d84f72d46276c56a8a0518761abe21f8a4a8ccb1cdc187887c8cb71e1c1b189a9023a1f1cb5c85050192270c4f882d905f6276c32388432375191685e8a0485f70d8c2278a0517b60bea317d6850031187e156861d86fe1cba2feca4b149a16f451145f782ca17dc0f181e1178517de60d81e9177117be093842b1a3117b62468c448bab07f46c145cf8b5a2f3a2d2c5a503f6078c63d45af8ffa35e22d2cc7d03de329a2d0cf970e223f5a2bcc1f11d7115ae2bc856b1ea915e60f181fd1dfd154e2a9857903f607f46bd8d890946340a2bbcb890aee37343d081e51b86128c7704579a62a081c6a8457796c62d946a8457584da15d40f88b3326723c722bacec51d6a1c4475f4571a1121674a3981288ad707c475f4145a0d24f4484e8144887b10f40f9455981522af21a7c34f1f45154e6e687a103fe37a47e484a31fbd15167e88e4f03f23cc2288c60b00a5002e00591dc819b002c06644ed8016187a270c00b2491040600581008997002c41f44c580162a72114c00b04511306005875e895f002c3fa44a7801622b2252c00b1b41116e005845a8943002c3a8449b80164f1224ac00b0bf9120600592aa88a7002c9a343e380160f8a225c00b150d054e0058152888f002c370443f80164aca20dc00b20790ffe00590f487e3002c8a143ef80161b8a1dec00b1a350e1e0058e488707002c24d437f8016441a1bec00b11710dee005837a868f002c1a3437980164e621bbc00b21bd0d8600595cc86a7002cb1c4351801648ba1a5c00b27c50d0e005844a862f002cb0c43098016591217fc00b23290b8e00595b2859b002c92e42cb80165492156c00b0ba90aa600594ca8473002c93441eb8016508a0c8c00b07dd060e00592e882bb002c90541398016234a09bc00b238904b600590e6824b002c8a74111801642d2071c00b022103460059132819f002c88040af8016409a029c00b0af100660058018804f038c948807f01fa4a0c068801500a624bc617802713de01a406782cd064a0492013c01500a6034409689f50a82038c03f9283125e30bc94880af004e200c37489e306f212044f989f7047255b4441412d804e038c00a8053185e01fc941892f252203f403480cf23ca0b3419284650922123c25040278016038c00a8053185e01fc948802706f20d84096811d0dda041486c88cc824b295452b887b14b1009e07180a30259005606880e300fe5104374837f06f2005401381392656) (q (ReplayFast.packedGroup 6 0x19fc6f78f8304ee3eb21fdcfb107f609dc6f686791be10fee7c086791f0d0d460d48cbe866b1a3434c84a684c7098c19a431f88ea2c920d9ca6b063e06cc70e432b884e23d218fc1b914d50c7623b8471145d0c6e280872e85c729fc53d8471150108fe0838018843f0204282848712e5086603f88b482af055c05186e913c905deaf5863d11f621c422b415786c60c620a2c5410dfa43041b491f882433f1c85e409f819605143ce815102421f3c18c82190196051409081570f9e0c6404f87950a9a49d4948415782421f3c05180cb028a1e7404f816d1579034e06981571e82078c778415783fa15e2069cfbf1dbe079c796409f819605143ce8121013e05dc83480cb02a216641d8876728c605d42a680d30f5a12ec01e8577137e28f45098a4d1402292c4eb847105ca16fc181884e828b04840658151043e16642ff83b10a9a1d04069866706321f3c2d885b30efe055c8449061243205141bc9472828b05141a887910031087e09080cb02a2087c11f80a3063e0c6c5d7854d01a61dec7d0859d15621bd211fc0cb1152087c0908765285a3f0a10fc12101961e7c18c87cf22f61d9462c4157816e130a0a5ca1113aa094c52041218296032c32f8355018605442ae81210b320ec481080cf02ea153424e8005263e08fa090c157019619641aa80c3043e029c0548120843f032c1aa8c6f1b3a07720abc14b01860caa0a5c3190186032c1aa8659205a05440a583b102ae16145ee90fb0195027e06596a3013d055e63793a10779052e06587410a9a197c0a587830b3a0b8c0bc8c0508fe419c637414b81960d54061902d0b3202bc1f1849d0ece43fc13380cb0e8215341aa80c3205a15740b6931f09864e8400c4121892a149429a80cb06aa030c090409f8632027a090c47f0321027e065815102ae3e8404f854d0e820fec3ce8a5313b2093418e821f017a02dc86a8451015e16cc0908ead0dc6036c9c2871a824302dc05e855d09ba04841a8814b077a00cc29c841901d5087e3e78d991e5a087c75b4451a1aa05da1fdc15114a627641268f3b063b409450a42b794ae583450a409f82a20adc06581510f3a027c05b866b04330ec40bbc55918dd027e065879d013e00140c8409f81961e744ec902d02a2055c1de809f0cd61d9410c85b30cce17fc637409f81961e7481683bd027a367404f41578196054424180c507ee3df49c384e701a60adc3ca879d02ae14940bb42b794a6276452b8a151406094c1828f3a81a70fdc2419387019615343a080d302ef04f437140cb89a6054400a8027056e18ec48691df07f61504065848d0c3e448c449889521a643240bb863d2892282a0bbd4d9148d032e2698151002a05dc15b863b121a0fec01391df019647a42e6831c856f054400a8027056e114450a84e508f211c4506910f14211396269802708a228542a08a1d02a20054380926511fa226c8919271141a010c509445189a6054400a8177004e032c22844af865a280a228c31f0c320c447f18fe107631664465431d863e0c447ea42b782a200540bb8027056e278452c8a1d04a60c7424183f721f228b423c8f52863b00544f082532dfd0ade2698151002a05dc01380cb056e28541d88669142211c418e900509ea123450643b1942a005424180c512160fdc1d890f9113a283423c831f1196550a18ec5410e6e11c4276855e856f134c0a88177004e032c18e811d056d0c7639b813527ce1e3447b913f063a27648e88a02863b1cdc9f3878d11fa226c18e80150a82448c000830523d227ea15bc015056e150422888932246492c0a790d9015a031433484e5095e1734511900501ba114a257c48d008612bc80244518e6e434c3c68809064a055c05680c508a2275215bca15056e4cb433442b7802a0adc4ec44ed9126434c9f3878c89cb205c8f48a2089a705dc0658151004e286c00a8259063e1d9479d42b784a63d8a065c027063205dc06586b91ce6051601c87a88197054400a80cb04b2051435c81770146134c2cc87a91e7602a415b842b0606491c4ff44d3814629c20a2c0cb02a200540bb8145014609648128f3a828b05dc0658145059b009c18c4145a4aa0002065c027142a009c50e84d301961534013817702a247b40a282cd01520c6473942cda1e60b34b308a188197009c50e80cb09a71cfc4fc40cb804e032450c86b90a9a05dc0a8871502da05bc1668483018a242c1fb8f7d270e134c27282b7019613b215bcf7d09a60fdc87c8483270e028c05382b7077a1b8483842cd89ee287400a91df1422495c23888fb11fa21c444d92710abe284c28482cd08ae283215bc54d0906031448583f71efa4e1c5bc82b709a613b627686e28e2b153483489b70e2a43cca318b788e2b287400a91df1422495c23888fb118222ba35cc02706321ae438a8537089d1c560bb854d0aba1e043128585263e31945cc81fb18611ae62a6817718ea028c6754177804e05dc004803d02a21f1c282844a8cdb279c2e089b28c3f28b431e8a208c0f173451f846f1449173623c8471144112be2388a3c87f7296431e8a3e82ef05443e28177091a1f1c28083fb0dbe12bc8348083231512be24683fb0dbe17345b793f487f747b495b817082ef05440bb87c707f6173484383190a9a12ba2e6c54d01461b7c257c78323820a2442380db014e0d440a743fb82a2) (ReplayFast.packedGroup 6 0x518c0f19475037a2eb462b8c5b186e2e7c5f5802b070203b4045800311410f0e0b880a30ec600963238171004a0e6c2ce876b09b2136c2678751078607f45ca8b8328ea51cc1f281bd291216e23bac69b28210e6e1cd875102e2028c26e85112b9e518a3a8c76b28190e6e0b8839b07861264251ca13060628021e1c0a307850e6e0b8875109460e6c0b84751972e0e6e012839a89472df42518b9282e31d44019808502e11d463a8864789ba410212dc64704b609444e747718b2642323b7c08507d51dae246875e8ec705943b18b8f03c62e1a3b1c1ef03ca306a3afc4d9099e0f9ca3a83e48ea300f4ac147158e2a340237ac6f516ad1d263a48d388a1f34d42878d6c8e93353c0f18d708e5f1cbc0f18d6d0cf235c2397cd390cf234d2394c71b0dea351238acb8703ea2dfa33bc67703f61a0c33c8fd28cef1c4433b8f37040238aa388cf3104023892079c6e3069203cc49982f28df707d468a46f99dc636ac7984281812a07ac140813e81ff15640fa80ff191910d699784348deb07ec0f18d2e8de3043c4b045cb8376257a0f4c6830cee172c0f48f368dd31b3c84292010c661d7466241e983d238aa371c2bb05160bca367c76d086618d2071c0e30e0503e607c826e84073f043678f8e806307742b385730061017e26e84d9093e017a0f6c1ed0dc607c41018e0e8dc73bec0f48e668dc33f5c56b8cd68d6b1d7490046a18b32464a336c7eb1b0914ce30285990c6d143e0f18d4a89374c34a788c0088b70edcadc421d843a379a229cf3b16b2354a191c03513c90bce01a802713c9087653893970f5105de6f3908d0f510526125830303a61ad206ad2610a661ecc32883230d42376c22d40598c261bea01ac9ef116e05244fb89e3217a23f444d811d0d6600d486c8537027627ac092805912f227ca02cc8fd113623e4447814900b227c406a89ef02ae0d8c38784f72b761f0cab486bb22e227a20a4c05913e203543d787b302ed03564f780d513e613dc0a4815713c608744fb90bd11f2223cadd86bb0ff21aca10ec9e301aa27cc16d86ff029227bc02c89f102ae4bac3d390d106ee27ac4e589e92c5e11a499286bb0efa55ac17940d5829201644f896610a0a26cc24d89f701aa278a0a4c9ef00b227c44fa854102923fbc3d394d508ca12444fb832513c6279c38084f5271d05260bb9661136614142ae89cb02921ca41278e8882ef27cc16d86ff13ea10fc4f682ef13c501664f7805908ee11e423889e913ce44844f5405982ee27dc02c811d21b208744e582530cda27ac01a80c51272225444c814f263a279c2e488c10a4a14c429a81250a1e08a431d89e908c646341d980fd08a64d344f6466d823a08744e5825323d219b2344c4ef0a7a49c485688950b7617249bb466d8c82279c287863d91762314435889b18d21424891450f8cde1a2447996b90cd905de10e89cb20a623f444d803502ee27aa10ec9e32d4627dc85e88fd113608744f58035823a24e44f7803513cd0876b5189f713de05de31e89e3217a23f444d873f0cde11c4287927113d227b4021821d13ce14240bb46cf8e223ef201ad2d5180e27a4062848307ee053c98e9387006a0062362d0d9263a0de21fcc56707f11ae627e88e281ab0c9c06a46b3804e533a333c1a11cb1197e01186c48c3f11bc37c411784224ea2077c11701dd183e359805289371ebc4ae445b88b6126a1cec49f073917365a2801487e3028c1f843478e3a0d1a2dfd41d140115e602b80e88aef0c0caec45599c623232288c16509db13b40f181f1184d13b660d81e718b911fe83493f5087109062b7856504810c6618c8cba887b31bcac7934a80bf017c00c4437a12242749e8843887f716b43e9439987322ee45e981fd17850e661cc81f50406309a1cccc5d03f2306a1c1c3831e9d0cfe1cc83fb067e32321fdc1f903fa32421ccccc1193207d466b43838406389219fc20319710c860fa8e5e863307d464942ad83ea3972140c0f9056907ce6bf81fd1a91075e2cc839880f701242db924480130c843bb876b0eea002403d96bb000e028c8f68c0525ca055c844906106320cfc1c1906708790026190807b2d76001c0518c0502ae42243ba906100120cfa03dc07b06420a04b5d80070c1a2b3c30992e502ae42243b5838303ae2ed40f981bf10260fec00a41f385025aec972803303e5075e14096bb0066001c97281d7045a07ce0f981cc85035aec00380092d76001c051957f03b900260eb81dd0412002203dc6130502028c602815721121674830807a80131ddcb5d80070c1a0024051860f270634ac9db8319027e24dc7d141f38eee1dacb5d80070c264b943678383055a183c23f81f306310d3e69e81e71b150a06b5d80070146301421b8c810c1a0a04276834f06421ddcac244ed9716305462743838706179c33586a2886f1dd4190434f814647b460285250a6a3a141a787752bc21bc49c98bed086e1a740ab80a317f10d3e18c96bb0012001c27681d7027e0d3c19044ed8146301464044e58b4e1442269c4f70e2253449df44c397ae278c18189e485e30bc449a44bba1aa039a253cd0501c91256306853885e3152c178445188a219ec340901088a3400c33a900487f70fec2288f251e2a09dc6e8445188a2125413b8dd30ce2373a24acf230ce23c9a228cf170ce23c4a1fdc3fb0cea))) (q (ReplayFast.packedGroup 6 0x50042e581cf03d2270a089c2cd093a17dc302805282130b34084908927a9042608482cd0ece42240818bc90bee061c08992c3021e2f7a084c2cd0ece040c8448bc90bee061c0898109030a1eccac041858ade1d9c2ca81870c6e10cc01b8cc5203a03c4013801903161c7439286a1030a56220c5c3b50ade1d9c2ca8bdf0f8612b406884eb00b61a820c3c7670c02188c13a89348227009c1668767020642242ca8637084217dc2198bc900a61ac429c901d02261f0c0c382cd01e21a3c34c869d006e1d94b18871b041e2ae40c58df91361061e8e79630822700dc029812d0d621b442ab8112821315b40c382cd1bc210cc2b7856d0d1e422408185f71792557c9618109068e00dc62186b6868f023480e82450f2e1d2a0c3c2cd0ade165431b843308421a7484481030bee2f2401b83470f66061c1f5901d0a7203c400c4187830e1a823dbc2cd0a96312c9db84b519922f223dac62b007202ac0478027272e12d4a318627000617a49a88083092250147498cdf075a04da3d8ca8b04b51e9e86a80e88f470b343e18de68dc70b343e28de68d730b343e48de685330b345fd92fb05310dce16687711e660b3401c8771272e1ae2014c37300511ae67eb81e727923b9227ec2cd2a0d0f5e16686e285670b3449982b285f70f5c137403f807e55e215ac2cd1a2107660ba803d03b109de1668c6e83b30b340ec91130b2605d4003803118dd076613b8573059a51d463781dd0026001c45a81d884ef0b342f582fb20e2154c6ae81bf0bce13f413b82b513e22bbc35c802715e11ae61668259060639fc15f8f0e81f3156c83380f90a7113f6a3a826f01ee33a217dc59309fa1ae417d88d880130b3400443ef966e2cbc2348a30836706cc1f747a1a53e1e469408c068f1b2c7408947858f0a403480586751eb51e2e10a814706d629ba3c2d6331ec219c433f8f6284b7096c4db477b9e622e7479b477989aa4ae23bbc59524ed1dbe503830314311dae79081e31dad114e86a930e80130024229475f8f5e1df23adc5851a21125683384948eab07ec641475183fa081c63e474f9d7a07c4798472f9b6e31bca3f94810b3a0a7a394c1e319651c6e04680bd00311c5638a8681160d1c567e7867f1e6116863808c2a8aeb3cd47eb86791fb90a7e2ba871518120a7c2d04715966607f40f18f048e233e5c0db8fd68deb3af40f78d488a1f143c7018e128dd71cbc0f2867903f63ba2360c2a310c11a8634c868f2b5e0e1a33ec71b0dea1ca2330c67d0d063cd225dc4bb0d49196611f84ff15f115a601c8abc89bf1e74a308ea88903280c19489d887df332ca1d8c8e863f11dc18f42ff80fe2fd213cca29038f01344cf40a380920f14011865f00ca093426f87da8133071c051816d267e026413c41c781860fba051d45701460514240909b17da43c417f81c700da485a240c7b30c9a12021f7c27901460d548be90eb0cb20fbc38f85690c62191e6db93ef1a2109e6051870502de05b499f94570c8e0d548758661013e1d941f793592d42124c375827912963f42323c7cf28ae05b499f809f0eca2af4051945702da1c142ae879d0f3e42ac632854f27461ea204cc7050aba02f405b90d51166191c0b6809f00322af4a2b849f02761e743cf90ab0131191e0518f6903890b4e37f82d3224a089c46a853b0a1a142c284853f0a7a20ec435860b139a27f45008c69093208a44ff460b860243122e7c08901610abe15789b6847f043411f45899406296452a8a250e7e2ba22bec0c32639155e0788538869f269c23b89a0867b17ac95f4285837e173a13bc33d050a07fc13b87bc850b0a1467e42af82fa273a13cc4930dd653020abc9df04a62972004cbe5069e07fc0fd81e51fc23c1c0ab8009202609e401e8825055d09e60ff81fb1fc2028c004901302ae079478381790ad254e47c582791f690d3e1a78d8b03fa35d405181570012363c2ab81790ad254e46ad82791ac9155e0ab803d104a1b02148c313064509de2ab829104ee3c622abcdd504f23722142c2851ab209dc6b1428585220a146aa445180123014637434b86964c7214ac4511ec23d8c3398f5284f709ec72d827f1c6909ee14a827b1efd15160de946e89db29142378a2a870715141c181fd03ea399a26dc7111a910336066955b00310ac613982b105e50fae3ad874a87cb03cc54a82f28787033c96b80d10f450e6e50389b50b8627ea1b2c0390aad0ace15982f2855f3e2c1428df4854b16042bf857d1fe509ce1398dd883474b2439841719972068c78e41659e5e32e479992f31cfd058e38a8d0103f608045dc41458c1617fc6db40ed900e1afc1b2814480bf53d43aa40038e9e000a012c0850399000e012800302e2028c02f86a101da2e3c5ca81fd170d017e267805f09b21dba076c0ed1752306a076c1fb040e309a02fc003007a13742c9968f02e90096001803d02e2028c26c84cf004a1444048875f01b6037c02f83eb005706fca40402580061a840b882a3055e028c24e802518ae318c60d8c3707021624356802b28ea4b8c0c181bf16e631842fc8beb15a24912015c4d9099e00aa012c4d9099e0094015c3eb01be0f92012c0030d4205c4151876b0bd206fca08816503c62f82001c4dd208205c41cd82a500061674a3981bd17c1000e0b8839b054a028c323802502ca0f0c276935302c6) (q (ReplayFast.packedGroup 6 0x3e5c4b58ea3033a26da00fc2cd1fa2016c3308fd71e6a19ec7ee8fc9068e009c62e8c5f08b2181c06080c5003e1c9c39084eb12d6046c18f81d1163e2ca200fc01f04f1016e1a3800d0cb500b60ac8010803f0b3400683c1077e335c7eb80d90bea070c688400d859a3cd4166812f19ae00347e4805d1fa20f0402d8023005a007c0cd8da7034e02d47f041a7859a335c0238fc91fa20f04011866f1fae0fa435281b928aa50dc104823b0462194c3ed8fbf1dce2ab43f6808b06e60ce405840b5859a011c337869328da3f741048445076a50dc3ed87e50fc61fb443c8829016a11f40ac825c83370b3402e812f005a007c11e86a505fe5934a408db680bb0b340068fc9025e335c2298fe11fae1a5c1e285811e6a3f740dc919928a5016e166800d1f9204bc66b802d00ae369c1ed84531fc23f5c34b83eb1e690036166812f19ae066c0d3802d003e075462f81b5001a017402d83a1086e394c2108db6886f41dc942877919450e860d384910272580a0dac03b18a6063c352856509220e820cdc2cd025e335c016801f0b5a066c2f28f35086e51b47cb81b50aae3074061802712de299a2abc12f08a603a226dc2cd00320244397443788a60f6e097857900590ed61668363836a3e5a0d3c2cd034d0bfe1668c6f2c9a0392097c2cd005a04bc06f83b51a2104be166812f0d4a0bfca3a8d1085ff04bc35281d504d70b34a3a82fe825f00b4028801f18a501ee0db8f96805b0b3400f81d50cde3a8c0168cd700f63f24a098fd71e6a04bc352836301b2369c734906906d636dc1358fbe86c70b3403d8fc9034f007c8348d10825f0b3406f83db1a2101ee1668ea300f60b347eb802d19ae3cd40978da701b2037425d8c6e825f0b340d085810b4600b466b866f009608444508e69025e206440d83630fe622342e383bf1fa2037c6b7804d0b9d01ee1668ea3005a335c0ea807b1b6e34b4688407b859a3a8c016947519ad01960ce8f96805b0b3443b82cd003e0754032802d077201ec7e490771b6e34445f8927283370b340ea90772d8e344203dc2cd0cde197c1e08fd708a63f42032c2cd004600847e490691ca500b61668049003e19bc03287e5111a00b47eb865f0336069c7e48e530afe01047ef882f2add00b61668fe1059a1a4c7ee807b1e69007e166801f12d600b217fcd2d1b6d007e166801f086e3f5a00fc2cd05fe335c00f8c6f1ade3cd40c981d50bd206fc83b8ea31f92114c7e880e5078243544488fdd29361f6a229c2cd0d3e3f8221bc2cd05fe335c00f8c6f1e6a07542dd81cd0f9a369c07284911fc241dc229843685ff0b3400f8c6f1e6a19bc0de81c31d463f5c2568e691b4e435406e86a4803f0b3479a866f09b63f5c00f8cd701b206f46d38ea312d639a200fc2cd09b63f5c337801f1f92197c2ab8ea2803f0b3425684db03aa19bc83b83b909221a9417f82cd1fae3cd40c98e691d46422c7738373041a007c12e8de9104e4224455829f0ac1155e16684db1fae3cd42ab80db1fc2369c34b83ea8aaf0b3401184db1fae0f142568f35032619bc352908b1dce0dcc17fc2ff1b4d0dce106837289b70b3479a819303aa17a4a3a81bf2d8e335c7518fc90092008c7f086930d3e3f747e89245078216da016c2cd005a3f5c6db8d1101223cd40ea8d2d01560bfc66b81c90076369c84584379f920fae0b08fdc805b0b346db8d111ca63cd40c981d50cde17742f492731f9200b46968cd705fe369c1a386930d3e3f747e8821707820dce12e9445286d0bfe16681d505fe31bc6db8039247d0bfe1668f350326075433790d51fba1f347518a7319ae34b406e8d11038612ea0eac2cd18ba317c2478fe11fa20bfc72981d519ae0dcc1f580271b6e108434984370bce17a42568a19009a269c4cf83c108da3f2453d842f153e126a256c2cd12d510de16682ff1ca6075466b8f350356009c14e837385fe07541b94421859a00847e8866f1fae1a941e38583034e422c7514373859a123c6db8dfb01d1075616682ff1ca6123c7e8866f06e60fac05380d91e6a36dc6d381d523de161460f822d1fba17e4751819504490fae16682ff1a210dce166807f05fe394c79a8027053a06a456042ff859a10041b98cd705fe41a47e495fb29023f5c37092de85ff0b341b98cd7091e3f447f0840103263cd41f582ff08423f241e092df00ce3f5c3ed8693037e424c7ee92451d45108605382f5a5222f3496882a305e90fae16683731fc2123c62e8c5f18de57ec40a8453260a01043528dcb012e55e42a4849486e701fc16694751fae00cc0138151091e3f4421b906908fe3f2405380d9077e04948cb899f009a5a3451442ff859a123c20091ed05fe10dc7e495fb19ae064c96f8372876b00cc2a281bd0aca05d21a3c2cd1fc109d616681d3049a3adcab58f34830b0b340c293f083170b348448109269618140c5924318061a74166934b19ea08aa107d04d01cd062e166908902124d2c0b194770ec21dcc98f4185859a136c0fa81fb1a2d042616690890b2a00dc08481850ec21dcc0c588010c66044c3028bc9274507a61668091011e2f242fb8cc4831706143128767211216140c3c2cd1bcd06161668109006e42242ca81030c6a490c4659343179217dc0b3843108661804536901d01e200646f382cd0bee2f2401386b90e3a1c943918c3311b6) (ReplayFast.packedGroup 6 0x57e166815f033a1b7c00e8625098a057c0ce86df06920b349a582cd02be00740ce81a7085606643d680150eba1b7c15d803703d2006442a860702cd069e312862d06fe10c4215875d0dbe13ec2a6831b0ba60aec0578037093a4074184419d803a18b40cc815f030e1d9c3ae81a702e210ac21880a9014e06740da83e900de00620dac2cd02be066400e862d030e1d9c3ae8171033a10ac0da816703a30ef442a860720d6296a0cec4fb093e067437441b5885606e40da89571219070624f813b0dd106e61668166836b181c16f41a7859a00740c3875d0ece06640af84fb269617dc0cd81e9198a06741de81a70bea56e41bc8b42834f1d9c054875d0862069a0cec4fb01e206720d3c4fb061204140cec39d05710656175831482c30fdc4b8415f859a05840af81950029057e166818726960b346db82cd015219bc179862d0ece1d742188bc90bee057c374419b859a4d2c2158db683330b340cac62b1b6d05c6166934a82c30b341e782cd0e824d2c6db85f7030e1d9c19182cd015210c42ad8cc502bf057c3c6828a82bf0b341ce80f104f9056ea018262825f270452a8a250b86162208bc2cd022e3f52052c2cd0149045e8978f52819f028c05ac0b1078232d40f18cc28167028c05883bf1eb6078c78140b19e96078c77b40a39ea6078c77e408b826e033c3e1407b859a05c2032c1ff0019012e166822280570b340cc4021859a1d7a00fc9bf138a26d417789c6803b0b346db400d80ca003400e807b038900761668065032600340258ea2801b009c1668021005600746d38f35003e3f7410b800d12d62b7a010c2cd003a369c03d8cd7008e01940c98f35003e3f7433d85751fa206fc7298db71a223e5c010809124263f242c5806325221f7432c880f02be09c45968b3a80f701fc032c2cd00563cd4006805b804e1ec2015c2cd0056394c00f805b0aea34447ee8f350cf63f449098fc90b16037c66b81ab003a369c02382cd1ca600847cb80630fba203c0af8e6d16760a341538de880b700ac02d82cd1ca601fc66b8021003a369c02381931e6a007c7ee821700f5016e166802b1ca6007c7ee8f35003a369c006805b1fae06b40328fd1088a2adcad5890b15562acc2398a5280cb0b347298f35035a007c7ee8d11003a369c10b80df0115016e02d80648117335c023802100f700a47cb4065801a270a02dc2cd0056394c79a819503563a8c0e08cd680570b3479a802b1d460194025c2cd003a369c0258f35003e3f74a2688190fc6016c33d857501165204a3a807a81170b347e881c319ae01ec9098fc90046018a03dc01d01c1016e166801d1b4e007c7ee944d2126208c79a821712d60972015c2cd1e6a00340158c6f045a3efc02d807b0116009c1b58aa0811700ac00e8b5a80f70b3400f800d0aea3f8414281bf0b261c8c0ec405b859a064c79a800d00b6478c388405b859a3cd4040836319ad00ae1668f3500563f5c03d82cd003e00ac2ba8fd7003a369c79a8fdd042e022c0518cd702c23f2483b84251fa23e5c1e3805a81470b3400680df037a3f445559069077e3f22045c2cd003e00ac2ba8fd71fba3cd400e8da7001a56ac0459069156e3f2422281611fa2037c66b408b859a0ee400f85751fae00746d38f351fba085c0418cd71f2e016e8d382db2c52097200fc2cd003e3a8c02d808b0ea606fc118948118dd022e1668fd7059a016c00f8ea30b661514166805b001a007c75180a3003a369c773808b1e6a083466b8047016608ec7df836b028e02c43f8880d02b502ce1668f3500b6003400f8ea301463b9c66b801d01d202cc63780391b4e19a47f080270f3a3efc0c8878a81670b340dc801d1b4e011c045820d0882121c24180b320ee1fbc7e487df0046161a051c5b304620f7497d86f708a9016e166801f1d4636dc6888091028a08c40ef401f859a007c79a805b033e065466b94751ca5016e166801f00b6335ca3a864680b70b3400f801d1b4e012c03080e901c2484c7e4802300c60b3400f801d00c203a407092131f92169c32382cd0fc220dc3ee885700c205ec0068771290209c47cb896b057e016c1738f751bd21c3c8309051057a3f7a044c58f0c1d016e16682a32a95007e1668fd7003e31bc6db805b059a037c66b8f351fae06840bd80a31f920734834405b859a3cd400e8da7001a022200fc2cd1e6a00746d38fd7001a007c66b805b01be02267e883470cce1a0c02ec02d14a5016e1668f35003a369c45088190fe60844025800d1ade022408b80b10882051c7df82350cd21e747f0401f859a018479a801d01c203a416680910342028c7e4842524790076166801f01b631bc86a82cd003e037466b80db1ade00746378d111e6a3f7402d857500ba00fc751405d845e1d4a01fc19f0a59007e166801f068e009c7e88f35001a0b7c33d86611fba3f5c2d3859100ba17c430380bb01824a4411f803e80bb0b3400f8fd1001a0d1c01382df0cc23f5c2c88f350cf63f742d38c5d18be0f7c85280eb007602d402e841f0f8e1f2483a8abd0f3208e41e980f5027d02d6166801f1fa200341a3802705be19847eb9413052d007e166801f1fa2016c3308fd71e6a19ec7ee85a7068e009c0068c5d00ba1f1c3e490750f2a3efc1b58a19009a02d4062904718de15a46db40b585c60d3c452953680bb0b3479a85eb047a))))) (q (q (q (ReplayFast.packedGroup 6 0x1aec3f8810f21ee26ec4e08159132a26d48f4967113711fce3ea89c10a8213dcadd88d7219243944da47f1938e1fb44e289c113664a744da47eda0ba02223eac027136d10061dc840107161de4307478984a64b3a3bbc6990d36068a396c3b505de0f042f84725878a1ada37bc027139d1b6e017803305691b360138a1a8d1b009c50645b5a0fa5362223c7d505610d060dc86f7078e03fc10d418b831631140b8418ba72609bc0c5939304de0aca0c5c18b056103de0b885f70e5e0fec0c582b104de03dc622838706821c942da43fb8e3e0f921a0c3fb070d09ce15a8585003908e62b78239265e001c3fe821c84730874004940d158a42720d1c60f04720f0413140898a0a1ecc382855b05e629d4786864d0c92435c949872d0bce1a34223872d01120d040d18273279e0ad20d1c6cd034604a20ddc2ef0842003435285890922036c83b82790be2011c01183c503764dcc36d46d3856a1b4c13b440b83fe081c118869f040a0ad424890770be2102c5198777143e0f14177815906a626823bbc027141e102e15a840108161f8c9d781e88dd7009c50746d381d651d425d4313804e0c4c18687b90f1116760ac8a54895f009c14841dd82c2420c48541d588ee11e450f418d8c0e289c520846d14a505ce013844f019204d430583228263009c9f2812f826204bc5014165804e12bc50a4131826205942488fee825f009c3c38173142a0594257870f025e113c9ba813529fa0c8a0b2c78702ca05ce01382db142904c63c3813082cb009c50a8a5913b20cdc50194d711fe214c125902506e904c6013870f0f8e009c27e8a14809b009c0264005804e1ddc2ce87ef02ea51cc098878304ee1d9c3e4872302e6009c0028277076e063464f83b10c2641a42008765138626d413a816482e709dc1d883b702ea0014a399069080208240c78c9f02cb009c287876513861bac0b241318eee16743f78175000e1fb43bb87ef20d204c42a687671aed04c601387770b3a1fbc0ba8007000a05cca3990690f921f1431c87230da62fa4013860d041240840ee87651a6e15b41b3813103aa270a3bbc77f02e20ad43b387768fdf422494847ed8ffa00223f5c02714311f9e09694648fcb009c50b47e3881a081c0ff85f08fab062c15947318faa06d22b7c0a50369085e2b38f76836b1cc40da82170add06d60da92e68e6308c40da8f6087f7066c1fd47078e561cc4383812c83770d9c0d3856b037608323bdc1ef1d850b36166877a84370b3410d4715859a1c523adc2cd0eb51bae16686ea8e9f0b343a74763859a1d8a3a4c2cd0e91143e166850e81e70b3407942b1859a0ac23f0c2cd21351566166855881ff0b3407f4163859a058a1ccc2cd073119de16686768df30b3437c4165859a05923efc2cd11610f9616683e48fb30b345c24145859a05123ebc2cd2ab11446166851082930b340a44203859a080a19fc2cd067d07b616681ec8fab0b3470d443d859a10f20bbc2cd02ed0876166821c8fa70b3493a45af859a16ba2fbc2cd0bed17be16685ee853f0b3414f47d1859a38323e0c2cd16a119f6166867c87070b341c14553859a154a069c2cd01a51efe166881e8de70b343794127859a049a105c2cd041506261668188840b0b3410247bd859a29c2115c2cd04550a1e166828684430b341104747859a1d1a3ddc2cd0fb1000616680008f630b344534367859a0d9a0d7c2cd035d1ea61668dcc8f1b0b348e0478b859a45023c1c2cd0f511e061668d5c8eff0b3460142c7859a0b1a1bbc2cd06ed1df616690d084e70b341394779859a565a3afc2cd2a211d4e16695048e970b34a3b472f859a2f22394c2cd29751c761668bc48e230b3468c46f7859a5002370c2cd27fd1b4616693008d6f0b346b646b1859a3a82350c2cd1ca1199e166877e8cc30b347de465f859a3f0232cc2cd1ad1191e1668da28c6f0b347c84625859a3ee2307c2cd1f9917e61668ee08be30b3479745d3859a3a722e7c2cd1f89171e16687828b6f0b343be45b3859a1e022d1c2cd1b4916561668fca8b170b347e94589859a3cda2c3c2cd19b1160e1668fd88b030b347f1457f859a3e622bcc2cd1d4915d61668bc28adf0b3472b4569859a39322b2c2cd1c9515861668c908aaf0b3471e4545859a306a296c2cd1e5913ee1668fba898b0b347b3449d859a3dca23ec2cd16e511661668c1888ab0b346324453859a3c3a222c2cd199d10de1668fce88430b3479943eb859a3e521edc2cd1cfd0f3e1668e1e876b0b3479843a1859a3a7a1cec2cd1ad50dce1668c7e86c70b346694347859a3a3218dc2cd1d1d0c561668ca086130b347c942ff859a350a177c2cd19710bae1668ee885c70b3477142bd859a39da153c2cd1dc90a5e1668eb6851b0b34655428b859a3212142c2cd1e3909f61668cc684f30b346cc4263859a3f5212ec2cd1fb508f61668ea684770b347ce4239859a3372118c2cd1e75088e1668fc280cb07ec032421783f20032108c2cd1da6079c78e420d841a1ca4660420d83e207f465341f38ea233020eac2cd001a186c0ea867f02c907a60f482cd03e62a9c6b541f3840e07ca0f4c00d1e9e07ec6bf41d98c3200320d3c1a703e2078c79241d5859a35b40ff8204836b07f458441a79d6a07f476c4199859a153409b81990dae1dfa0ccc2cd026e02bc8bd4167804e) (ReplayFast.packedGroup 6 0x3260138a108133009c4fc40699406009c02f84f50a8201a44fc8a0505860042034c02713f2004418896a3013201a434a89fe80d3009c4fc82db0dfe1c3c2a0805f08da0a4cb1195e307360c8c35f80691401027eab58c1f041502662a0805f0c7619444ff846d07525094449889510d643248d6845713fa145424781510eae1f3c30981ec802303ec3f6823d01f6043c02f818d0132294c5028a4109ea507c39c8893107621acb5189db013e0504064801108f5027e31d84570a2e474204cd6a301f608f40c6810f00be02644ea83a9013e598402d409f804e273418289d90a821ce427a941f112a43243ab86130582071c04f87e0838f009c4e6830513b2150439c84f5283e22548648757272a1aec44b88630582162433883c907122c144eb8acb01920c8a04cc0fb047a0634087805f038e026418884f5283e227c42982530b1219044ff83292cc2524400f4099804e03ec11e818d021e017c0e384f5283e2264460854104a61d3431d89550d0e007c30980990fc20a441da809f0925071e013810f0e9a0adc1298481047a28fc32081c70b1108f6386823c858327344ec89d3060a2c8a14bd661003d08f607d823d121a0a5c0628505023a0d4c09590d90553418c070423d804e08f407d87051b36043c3a6942d05520b543ce8f3d058213ea16ac2631ea60b061b6809900b50aa607d87051b36043c3a682a91c0219aa154c02709061c146cd942d05521e7427e42a98c6a034a11ec02700be043c07d823d08ca03143828d9b285a03a46058297038e016c09186c4852f0314605931d20dd08f6013874d060a0adc23c8a04838f14b43ce823081f75a8c087823d038e047450380fb1bee0a5a11ec24b13b9071e1828a06821f043c52a8a57140645f44ec917d0f5a141408e94572cc200d400f8843060208f2087c02700be043c4a88505023a598406496a31412132c3318843006a0a44154410f94c25a8c50389dd021e290c0e38a5b0f5e1df41bb8a37149a0c0c20041c7838e143428b9123250231a20e3c02704a611b40e38893284a49c42858a4d05ee44a419141c7907621ac634851523a1057e320846d1626255445d850910d631a2087d6a313ba047486c874125d6031452d9145263a11e412985250a6214d40928229146e301c44c88c12a3618ec57b846280bf017c0af87ed038e1a34514810f0d1a057c02f81c7133e230c4e887af13f6099e57d85d682bf057c513405f80be28b20afc26702be28a43468a2b13f60c1402f8a2d144a05644cf966101920474b518505003e210c01a89d1099605f4154c26121020d1a133c68d00be28b40af8a290e0a1eb40e3899f29da2744451966117ce007c0be878a838f4eec346415f804e071c02f8a2d02be5a8c4e8415f8552289427b868d02be00d41298267016e02f419789fb17ce30ec97f8a230d7608fc25b42678d1a0aa40af803505c227ec5f3931d04c2099c26242a98282043c346415f944a017c516874102be181c0ea854d1efa1364114415f804e1a34512805f145a1d040af86130c96288c9388897111e224c41684f72d4650b44e886d52b76007c35d96050e6a1e34080415f804e2894346805f145a057c510897d225227eca168a2324e20b6c804415f944a017c3468a2d22525a8c51189d124e2501c3c4405f944a057c4cf868d00be28a43c3829d8a0a0aa409d86b282bf0564346405f804e28940ac870f0f0e267c02f811d0cde43643e389fb02be043e0878a2a82bf009c27b878729ae23f444d93bf143e153406585af02bd017e013810f0dfa289427b8a2713f628ac4cf94d711f2223c14e832300be0b8451187170a961aec08e952d096e5b1486c92bd047e1e34925429d93f6535c47e889b144a44a408e8a2324e211947f789d10606074c6fb824b052d08f60be823c84bf009c4ad410f933e043c51682db0666304421f8a22821f289414e8a2309fe27ecb518305253a0c9c4e88035021e01a4270801f04be231a14ec9fb0d7e289427b92ed11da223cadd419d94aa05648f489aa803f009c14e8027003e26c43ea82c11392067406489b305aa270c5df918885ab009c3ea819d019226cc16a82c113921c0400f89b1066e17144de896511fe214c12595b0833b27044e2832d11fa226c26389c30b8a06744de89c70a8250943f944c7865a23ec46089c10faa047400f89b10582272431f82532396454c4dc419d804e1f544e0811d0582272400f89b10b8a26f426389bb02a237dc0ce432d8faa0b044e486fd003e26c419b880512ca1e3c4e191c71379007e01387d5138226d416089c9217a23f40ac8995113623e444788f7227e1c04196873f089e05cc2928537138a4bbc27b95bb0d7610fc4df801f24e2199c2328fef0f8d0b064e087d5058226c40ac96a313290b0601382c105390b4e382879d0cae19743f342c18faa0cbc16087f11386094c4e089b505a6271c39c80c91366597c17b8849026a145c4359145015a031497089bc85a7009c16087d50fe2270c12987ad28ae2fbc11842c1804e0a743ea89c504121fc44e189c125de1bfc19789b51ef6271c3a082c113660b4c3f9d1e913710b063f889c3138244a48f489bf058226e23f8c02713821fb44e287f106ee1df43d789bf13760a7438689bd23d226e41cf8c9d071610040fd8f4a8fe31f544e387ed138a1fcc35f89bf09fe)) (q (ReplayFast.packedGroup 6 0xaa20b7c027063e11dc235821f166105b601384772786301c25f805f212a087c508414982921eb414e415d804e28720a9c027244905260139661023a1bac2828a150a7e052404091bd1272264c5088a1707e6054c12d82af10863a220a9c027142a45f44fc94c5143905260138a1500be002c50e8c071126434c85e89f88267020402f4111a3d2002a087c311001903ee1a080ef87d2017a071c027246a0d6c0694089804e1f243c180090c721dfa042c1110ccd0116042805e802f011452180170fd6277452a81591356031408e91451272055450385250a6214dc02f800b064a08a45318a37180e224c86992f12d56471c52d4077a292002a022c7eb0b3a0112034c46d2615011600b8045135611047148069001501164d5804500d306743f5404594aa005c3f589dd00be002c23684f514c60cdc02284570a2a142463b404590d621c444988fb284a142ca194017940e29540228a610a821fac182806913560c9c03b808914c6005c2da88f711fe44fc429844f26ea04d4977920503ce0dd2044c0692d4626aa03bc0270fd6281c03489ab008a298419180772d46298a03bc30500ed01a62ce87ea808b009c50c8a55220629540228a4d09de14f4013811d1432281cb5186b321b2030c531813b024a1cfcab68afc808b009c3b78a0722520c8c0348a63008a26ac03bd66b026a113a034c0270a322862022c027179500b61fb8011a56a017a005c02d0022002c00f805f0b8613e41728069064e46ac47088530aed00b6005801f006a00b402f86cd00ba150403b80450b860b74149846d08e6032478d86ea80ef1fb401a405d804e2852005c027006a00b4034800b06460224022805d0d9a4a7450a405d804e002c1918035011201140168069128e5a8c0a489de8017009c016876500ba01dc01a807f2522581439a90d900160384132906280ef009c1aa968880e31f0434e821a80bb0474013802d006a01c40ae81cb01c655f45ef805f00ee4a84077942d2c42088c330862502de022c1df805d01a22c8427d40ef82ba01dc87d40e3804e00b401a807102ba01143d2820321f650b2038c5dd0bce0b2c1bd86930d321eac384807107f6007415a86ef0122166c20b938101c501c60b690fb00bb009ca16859b01a501660138764808b009c07d8a18806b009c016806900be00d40088045060a0adc52e85bd08f20b6c149853d087e293a022c027005a00d4008870f0f92071a01ac0352d461bda01ac02d0d9a1f9430c8209006a01a413a87e4806b00b4366830b00d100b602f8059005a1f94b5186f7006a217c4358045015a187c06280c8808b4514013810f0f5a00b450c86ff00b2017c27c87e50b7a00d443288dd0e261aec02e912705ae0c8c3d2811d10c622fcb5186f70a6a04ec09e878d0032184c038815515ee31543f2818d019219043424035804e017401696a30dee043c3d68a1900be13e402c87e50b7a01a4099818d01920ea432091a30792008c1c08035004e017c3f28a190b7a011446e88c1049a4412022c02700be1f9450c8641263a451408e90d90752064c37f84f90b7a449c38982d70d764a4419187a50f1a03f400c8613008a2ce49198063117e18f41fa87db01de25643e5413380ba043c062811d228a055429a879d0536118a02ec027005a5a8c37b8069285a043c3d68a190dfe017c27c80590fca16f400f82af0bea0b7412891ab09be235446e88df105a2194460889b032e0b3c882826109920324191890d22521bac603873d166d00d6056824d246100b602c806900be00440168a530b7a13e419382db0e323ffc470402d806a004408780590ea60d543ce802d00be04cc44b888f00b904ce23c8c0724e228c44eb890d03da28f202ec05f0b7a13e438c403580be01a402c8011026601740e98153006a11e42a58499021e1eb43a0855b04420dac10591cb0d1618ec30987ab0b8e135427486e705b6567c1f5420b88f222fc1b4820a8443017c0348011026601740e98153006a09642964035864a00d2105c4ff2bb500d623c82db18460a4c46a850d0a1620ec30591290069054e0e9805d0266017c00884f90416054c24083d48417094c4ec815386aa030c7c6815283a70c0c034405d821e016402e41338022043c02c805f0b7a0172087c02700b21d04034805f021e46842a585df04160c8c1438133060209841104133804e1f9450c82610b7a3e12087c10f00b201a402f870f0266074c2de85fd05b608f43bc95cb146908f63a086e107c6099c4ed41d38e1e082c181825c8267009c02c870f04161d04034855b00be1f942de825d047a130c1f886f70266074c781423d80be1de43758ff1044f0e2c509420b8e821b44ae4410f804e01643a68069021e28643f2917d0dee499c1dd4059804e230c3d787410e9a01a402c810f14321bdc94680890f9e074c24b8c3d003d01663d7877d06ee1de402f80590c1e082c0e38a1284171df43d7838b0dd6071e16d823a80b301a402f81c700b20c0c50941c78efa01a418186ea80b30c0c01384c30f5e071c31d864d0c9219441b080c900b216da0e3c7af0be6230c25091d90fae13a438585211bee0f0a034c0990022017c0348a0914065a8c4e682db038e27fc0f68a050f5e1df41bb89fd073e16fc7d341ed8b7a094c31e9104838f1bfc3a092eb018a28148a282270a4a14c429f822913f9) (q (ReplayFast.packedGroup 6 0x1a043398588831b0ed433a858a81e70474160404b93b2265c0ac86f680570634037800d00565204834804b01be020402f82d503ce364c154404b803e00aca4083668057007c0cf806f031a007404880ab091e012c015806f031a007c0cf801d012202ac247804b024a020407987232a2609ca025c01d00962dac35241a9867e049c1e28568834b0e0c0fc83c10ad106863d886b0805700acb2680e8833f01bc0c686db007206bc015801d0d3e593460540d1a3ee007203dc1b7034a0f6a039c3eb050a068418d406f802a01bc0c6800d003e0d9c06f871480df005400f818d001a06a4037872700e601ec015918517c501ee3f491e300f619d42c3819f0af101ce00f807317c65204015406f80de16ec00a801f031a564c00b804d025a097c3a081ab0b8e1aec847858f01a2074c192918f032d06ae02689a70a7615341a7819705ca0a4a0d4c18d0102085ca3a827280df06340d480170bea06ac01780d900de4c7426d41aba90206a400f818d0356135c12f802b0b5a40ac8af878d029d06ae00f81ab036213a40d6802a8363007c0d581a91b66063400e802b2c9a06b40aa879b279506ae2ba847d035615120d6c55d1c7106a639087270aba06340d480d9263a51d4135839911b60ef20d4c72724fd06360d8818d01d206b490981a928c6007c0158c710b5a1c9c87e80732c5906b60c681ac85af0f142f84257a3ee02ac36786350e5e17dc3ae901c831b007c0d881a928c6196c06f808100be176412b858d1e862ddc2d585ad1c8211840c6425784ae0b520d8d463003e03640d78b41005506b6a3181af003d06a634c81ad0352007a0d6d463079e108400f81b1050906a634c81a90d32518c35081b70aad06a600f81a9035a0faa16ac3b508420efc2f840718eee01c2167c6750ce210820c0c5f103023d2210dc3e90436017a165c8ef00c50b0e248805e85834c7431742b7819211c402e42b38756017a087c619021d0046232847500210abe11b8170855317e417183c1077e0a3415394750d32007214fc04d032d005614f89a90222005214fc7e502b2294a013c02707dd074601381d0853b009c371408b804e022a14dc0270f450a46013942e850f009c35c4275804e1eda133c027067909960138bc084c3009c357425b804e1912120c0270985052e013814a844f009c5344223804e477a110c0272469087e01394308413009c53b41d3804e15520e5c0270661072601396c28387009c25a41bd804e1f220adc0270f8504ee01387c4825b009c3e340ff804e0d6207cc02714dd034e013835e8137009c1ab4057804e0d6a029c55901fe15840f0828c808312c40e4801e806318140ed904d2069009601285250a6214ac29b8041086200c498f8170806301043118597084647b483480310bce2164383837f043e1a3c372812d20e20eb464a81bd0b7100c601380410c5610c401880250a6e14ac2988525263e1bca020c0270062009429b8053102a0ad424591ed0b3e01041d1864b24a61f0c004405380a60094292853700760d0c00e8057054237da02bc08f2c6231cc1584053804a023c83491ed00fe0bd2018c77d004a14dc029906900ae0ad400e8425011e40bc32492870d4a544c1c9957d0ae600c41f2405780a641a401284310c4640bc0b84053804a14dc29a85310a4a014c2b385730c4619243088dcb013603e402b82b500760e8c005813f2c620acc07a84ab2d29015e02986490c46009429b85350c22026c24781510d4a58c40e1812880a7014c314822080a7009481780530f0610c43de4053804a40bc02b843100a6194c3ce80d30107009ca164053804a40bc02b8431003a47b421285250d4a372c2e8907100a61b647cd405781a2009429b827702e2108c19a868f00821eac03f81cd0106039c02b809503d6513c8c683948107002c09d813d071e41b2012c02702b6072c11184230b2e188c31580250d1e1a6410481d30106022c3e18797044e0904114c027285a19f2041d1ed10b2087c372812d20e2020c64a42278f2e1e4cab584c122dd0826111815b041205c43fe80130a0e111a012c223004a089c0e9c02723da074c25a841c844f00940ad8208804b088c05282230b2e108c0e5815b045241c401385e90c56188c25286a9044e1bcc9f58024847b19b43dd81fb1c2d08a68f68223085a108c0e5815b0a5214bc7cd86d9070e4ed424d87828447123c11142278f3e0dea111c15b0da5072e0ad90690396108c15a41cba0d2056c0e582098e960ad40b1841c8397072c834815b02e214a429785230af6039a0e5c15b155241a4115815b885e10c40e58b9102b641a4104415b8862056c2b382218b3e09ca0adc42f08622e440e5815b0413183400e415b804e10c42178b91039610948f681510442216410486ab0d4a022c3ca864f0c1a0d740ad80d28443009c294852f0442082435586a50116410c327879503b6038a104c60d041108862f386a520861874372812d254616c48aa421f8bce1872105d0890251082601385d101161ef2101c29f002d072e21881cb0732074e24c88388397009c218841f085e14e425a91ed0e39071e375822700bd06766209432832f009c4ce416f80fe4a4494188d082db4a0c4514149804e01fc57b92910dd61ee416f816f0f5a05240ae8a1517821c040b6889321a646a4829878f1422273c31d80c710e6) (ReplayFast.packedGroup 6 0xefc67181f11959069627b84f31491068e0268016832706ec00640479e8a0f147a6403f82760002011c52f0a5214dc35a4005800a008c01f803b0862165c1d280ab23ee023c0498131008e4292098c635100204dc13a4047800a008c01f84910bb100fe0028023008e000401f80390b324e5c0e181150d9e00aca2087350dd214dc04793a30686006421591532062428c10d80e903a225ec88f904d0e8e012a08ac6cf03821c6c074842b26863914055875d21c20b02043c037252100fe01180050206008c0238001007e1d7400286cf00e317dc3978167126a04a2033c31d146611ac51f403f800a011c000802b00464d0c0de821b11d6178402f9277007d014e01c90a5015500fe3968053037200fc1e081e10ad1011e011800500e2017c248811522a204c49a8821b189a15ba014c527038610d2011c00d000a018c0148067002a063438a85a7010e02a405380230b2255e42179057008e1dc40b7c01d011705143ad4047801a1c540c685a70c320ffc3728855034a13b41da81e723de0b8a011c00d00c600a400a871500ce017c02380230345021e014801500ce017c031800d000a021c02a90770d021cb2033c02900c6003400280010056064c0b780a9002a063438a85a70bd6178c0e4808b04be153409b834304ce1e6403381e70d020e0c1718c050dae1392033c3b9076a151417783d300ce17c43ee885710b5069609b826a8117022c13581bc82df00140318029000200ac006801517fa063438a826700aa0c7482d8cdb01564bec01c801c80ab00341da838303ce5034171402980c60014014802500aa068c2b7813100bd01560318029004a0014015935100a900a60318005005205bc35386a50bd200aa0b7c16f003a018c3d3416f8052018c0028131248241a2098c21b26a25202043c05f000a0cfc1c18047078e5b1c093406380c6123c2488029800a021c01480d18ade50343de4087807641dc0684063800a036c00680010056018c246850302de39146228015002e186c02689a101e600dc2254063800a0034000805f010e06b40318425002a06dc0dd908b0399018e000808700be0034002801500c6503483b81cd036d021e0029213004600740488049015210a43068343206243a42c24063803a00340028127037619fc84581ad04610126048883d0155011e19f800d034a1cb2011c029002a00143b8802b037e00a402a808701b6064c00686150c3601242f8827907b60a14011804700c61f6c3ee909310ae51341c8858912f61c8c3d482bf0546114a024c005001a19d4024821127de15fa024c00d0cea09640f380050ee209c401581bf0052021c0c981310bf20bac15e802312f60124031870f067504c6006867504b200143b88271005606fc0148087032602442c291ef21d215e42ca870f0092008c16582e6810f001400682ef03ce0a3404880150cea47bc2c340558052017c006872d00aa0d8c340801480ab001402f800d0e5a079c01f809100aa47bc0c640558052005201fc5f907820b8a014c66f00be00140158193001a00a4247821b0e5a179c34981f903ce005c154803f0ac2161c0df815104fa06ac18a8213058a1114119804a807f00340fc805f00aa0f04011858b070606fc01f83a080ab017c0c985cf0b2a15a42fd81bf0ba601241098087095211b409840298cde017c002802b0326003402a869f0d261cb40fc81e7055206a401485cf0b2a15a42fd81bf0c6e174c1098087058a0894233846d0c4a191c1198ae48053064c1e080230b160e0c0df8309074201241098028835307e4a06856080ab017c002800d043606dc34b81f9036206a2002c055001a06bc0e581ff00be03ac00480052bf6102c34f87250cb1001602a80090396003400a861904b6211c002826b0276295c02a800d0c3207fc00589ad02b21b32135c54d0b8d096e02a800d002a186c07581ff09262ff407080c503c908a686a92b5018e4c320ffc0eb0922005402a800d0c3612442468bfd23d2079612d89a0839701540068277039603ac24883d9002a06ec86a80e08397015415a907720e2152401291ed000a3e6a02ac1ff02e203ac0e58aa50396017c0ff80550a1e06dc13583c503c9072e07081ff0fb203ac24881710b32123431987630c6a072c842850303d5015607581ff0ec61f6434d8055042e12341f086350396421407081eb82e204a48c2803d03d505e6061814d04510156075869b03fe05c42cc87630fb20a2c0e580e1050200043b3875d0e421c9c3d68055052618cc2499085018a05e2149c5990656032c0bcd39d02f10a0607580e1015a0a2c34d81ff02e216643b187d921d256e44bd86330b5216ac17e8001025a1d743d5832b029a0254149959f01ea0a02149c05f09ae04e60b880150252005c09c80f1007a013445a89a7134a268c025853d0c8201a2145c0eb0d3607fc3b187d90c6a2d1c87883b708b6109c2418601210a000409d87210e4e34dc16480e1050302540a6813e83cb0dcc0f2828c84d719640f285f882f30a040bc41cb8eda000204dc1cb013619f210bc58d0d36123431941ff9a0a03820e9c54d0c1a171a0e6c1e70cfe0a9a0ddc2cf0b1219fc2c141b1a81a00340dd81e703620a320dbc2ef05ae10820d8c2a7078a17e20d7c2ef03fe0dca0d6c1cd005506ae18a858706c60e34145419f856a51e40b8418d831a)))) (q (q (ReplayFast.packedGroup 6 0x102c00681fb04d9012601080a10a9a1db43b9806300921dfc2cc94750f0651cca089297013f08f400b40638eda0084050854b0a9a4a143bf404980421db4050877f004200140fd876d008602842a68f4b00921dd43c14049804200140fd876d008602842a6878319863d6ca0883c50585010e01080430eda098c0fd8f528087008405081e8804315340218021009201540218021009215343b6809e8093149406d914480431534021802100c6012404f80df0a9a028ca06856e814700142a6854b255202c410e8209009a05b400b409f84c6028ca06811680ab027c02a40498086018c010876d00be1534024801d0dd6065c026801701ea052400a801f2902250a031c54d008600842a580630eda0204024801d250a140c0cb804d002e4a0c58682692902569a04fc383281a04240fe872880c7010c2a6809f00c6037c69680a304c5027e2a5854d00761f7a031c0430a9a0084031940d0f7a1dcca318b6f053e005a031c117036a061c8fb8605006e085c9c5807c8087018c2a5854d056a4a14088809f002a07a4010853b025e284c375805d008649c402f8895090e21a48d280c8825f186c37541119a8e35ec0fe8658813f152c03181e9092200842a681c680c715343b687731b021e0c3bf8775282203d4336801680430084031876d09f9018e04f83830116037c03182f2813f027c00a82590a9a503408480df000a0dbc0d341098e9e1ca204fc4fd0a9615343b6809f1a5a5034002808b061a0bca04fc01d250a027c394816900a9027e06f84910d3e0014106805f0ad60dc41e281808043027c08487af00421dcc00441098a76152c04f80f5002e0694084855f1126434c088839d06e23522088c0f5002e152c2a6849100be04440218a5129ae2802088ca3b29ae27f2021d237131e03f435d80428213027c07a8017021201344d340218f5e00846c086910941042607a8017025e044452c409f813e15345fe801504b204243b68d52821300341b78d60813f00542a58109013e3c42084c0150a96153429d8525228a113c05680c50212274c517864100d2044a084c01504b2186c08489d7244e28f2084c0150c3649c444a88690826044a04fd2711132230444a886904b2153429d815904c2186c20984150d16017c1f985bb1746268a021c54b0a9a010c3b682b5250a154a021c77f250a0e12005ca570086277c00586cd02b226b450483290222297408e8a65027618fc07f893c8087002c52e8043147211dc29f86cd02b226b4b518a6514120a4493c90bd110623dc00b913f02e5010e00586cd02b226b402196a30d9600fa021c00b0d9a05644d68043148a042448680c5090604ec06581dd0531010e366800b02ae277c52e8159135a010c02f81ed02be0a5c00b40438016297423886cd02ae277c0ac89ad010246f4021848d01fa1a24527400b8d9a05644d685c5148a002c24781510542027c2368113a3d2017a04fc09f0371002e3668159135a17145228a390a7e11a4089805f001613d4532927915f9044e366815923d226b2084c00b023a24e203dc27b0cbe1594141849c80e701cc03d81a1084103de0fd82011c45018e186806281eb1ee407a86df047103d63dc85b70ade03d43c18d730e5503d69cb849728c503c6281805e815f3d4c1b88262801f03c40b8800f01b204a2007c01d0ace15b408980f70ab603c430081450ae605c412190e30212061c36786e9203a04fc00780af01ea063c4c18286821315cc2b6801d070e18840c540f781ee03c42b9826f056103de00e81710ada15cc0578161002a051408484330afa015c110824501b6031c07b4109893e007430086030212015c2ae936e821300740b881610ada15cc0578145048a036c06380c3044204220b0c5730ada0e1c62240af815e3112084c01502de03de09d80671fcd03c607b80f102c200740b880f70866311207bc171006e05142b68567003a2c4407b855b21c60424218819b0866029c089813f14d904262b3856d0ae6007430080f70212062e0c5801c8213156c0b8801d015e044c17881090e3d03de0b88037003a15cc2b680f70c4202bc0d5c257030d03de07b829a82df0074311829c81ef05140b880371622090c2b9801d01ee0a720b0c01d0c02180c2b6856702261cbc29c4127839e007c0d985cb14d60d4464b4125ad1a14148c2801881230054026834e8117007415a8091024e0cfc06f808b02de1a94040807f024a09ccb46951281170ad4093833f003a037c00a8161011618220ccc5bd002d058615a8127067e007404880df070603646968161033206d439183490249066615a801d024e0cfc06f8d2d114a0ad400e8127067e34b41cc819903621534ab94161802a50a41ef842f0c0e46dc0b083ff20ad049e0308005024e01620ccc1bd0369049e00e82b50122049c8318c450e05049e03082b5003a06dc0d782730ada159c83380050732070c012819907f222940d58af30d3e017c1e28126836f024430686df04d6418c15d41af835e06c609681b4835f0ad400e80910c1a06bc1359063188a0bec15c41af836a09cc15a801d183e0244306839903861da424a81af2b2643a40d880e90bda47a409f41b1845e07120d7c2b5003a307c04891ef00821f3411687ab09d2007415a809102aa58c467241ab8ebe07f40d541ad89b2000ca5f41ab8ebe07d473041a9878e) (q (ReplayFast.packedGroup 6 0x21e280805e81030c44002407d8cde06f2038c66902761602037c0950015019e001800a80ab1c5400640478df21bd40fd81e31a65010e34c856e806b32bc1df83c71959006e77c8ef5078232c2003c3e900be001c00d80471979006e1df83c71975001e1f4800700bd004e1f4805f000a004c01a801b078232fc0fa8c9680370c847a3401387d2017c002801300360f1c156804680370c640024013877e0f1400d4011802203dc37d8d46802319642b481f70be1001e7a68cbf07823d1a001c0110026000c003806f003a144401c80ab247e023c02180df000a09040e193a30e82451407140438026000c037801d0072001c055808f188a0154021801501ea005c026919100be04041308473134d010e021905b00cd01be0018013000e34b4a06800501160902003c0030026029c003808b00de01c410581d280e3004c038848f002a123402f8003000e022c03780050152029c00887bd024a005c09685bd0e8215ac2e387ef290101c60378003000e022c00980a700220d9417a8129051242242e3406f8006001c045801301be01fc1b240078026029c001801100de183400385b3007a0de4120802a80df004c0018011003a11448f685c705120196120805381be0012003c0130152004424f8003014e074c843871d09360d2c3068007007b090400240078006004c00885b3000e0bcc189802980fe00aa003c0110006004c2d9807f048201ba001c013000e029c3fe80070c5a000c04f8166800f004c001802f015647dc63380110e5e17dc80e875d030d000e00981030026000c2ec8007005218ac05580390ade1a6434e80fa8053004c00185d900be001401e842b019e000c02f8015000e00f40b38053002e013400980a9002210ac01480e9272e18b40028613022a01943618105134e07444d28b110a7a1dac39d82db049a03e2032d29128c5014e00980a9024a4e5a01ec015000e000c00980ab100200e402181b9024e021ca0d40078026001c053803d0356004c053803d214a023c046809300224e5c2cc81c3281e52240d69084807b429400980a70006176402f80050022189c07a869d002e05dc058804d0de200f44d2838b04c100f6009808f011a4512001c013000610c41d2803b0b2e02ac8fb8093011e429424881308007004c081803d0026000c3a287430eba061c0c194628007004c008805300060d3481f4053802201c4009403d80260fa4215849110024e2c081803d0eba04dc2cc8186807b004c2158011007a000e0018052807b004c008872f0bee4e8c49a807c806b39940fa8f4c802700d413b80650022024401e85c70c1a001c00988b5043251d4040801f0042017c04dc5c10b86025e00a809581ea005a048c01129e2171c01ed089252215c201ac0650022166401e80a3012218ac2468419090600d402f809701661d7404a904d013e038204ac5990ec614e404f80e1015a522c04a932f01ae049408f81388123028c01e80650b3200440488491000618cca0887450c061f6429c809b0ac605e40704091814600f403285990022017c83b80b5012e02cc3ae869d002a18cca0886030ec614e4025809f049a001407087d10b4a0f14048850503d502d6032859901661a7431994110926180c062841b28e60382059d56b0f05028e0328599013e03aa048c599282218cc874850e807b01942cc8097007a02443c18767013e028c0c4810b02e9028e051843d2521028eb028735116900f626784dd093e00f404fc07f28e500f6095803d1169025e00884d109c614a40e18ab50fa604aa048c60500ca1664008931f0ffa427c3a1875d0ec2001c00988b506fa51d404f406582c61d2c15a817100224c7c3ae87be80c7402c67783c51fe900d601a80ca80a700e49cb81c32745012626e91b2804f0c0c0024021840a01942ea86b6802315340108063004e1484024827708ca12ec073801100290126031854d004201242a59285004e014c099854d00c603443b48049281a008401383b90086005407a820280a7119400283e900be0244a0681a90ad5009e031854b0a9a0124942802128ea009c02f80530123001404883c103e61d443aa4091822201941038f4880a751d42328052804f0124a3a854b0a9a4a1401084650a42009c9a888eb002a005c03390f90121009e0249475000a164c031854b0a9a4a140108465003e52040ba800904ee039401e87690452154c05180271462044412a84071a99018e02487730eda153401080630f06504407a8017012e51d411e40978f0611942534063809216643b9876d0a96153494280210a4200e4a06923f00c603d43da801700be119404b947501661eea04bc0b50009018e232801524f6117c03340498a9a148c28f851d00920ad40da808b0ed20bc41eb40498eda0292021c05f03aa11d4519401180ce4354062801104c1008601080a100920ad42a5854d004201240328043014214ec292874d0012018c3b4947501ba4a1404b87e3228a098204bd28501420814152800d1ebe30a46128f4901461b0478a827f0d5a12b413686eb14260174364840524e21ccc44988450329018e031802101420124004876904ee152c2a69285000a07ec1038f5f002a028c360803d1e2a038413f809705e61e0425686eb00ba134c0928016814702842a984a280c70084050804900121da42a6804301ea005c05080090d3e) (ReplayFast.packedGroup 6 0x276451f813f0752190422685091179001e0c08005001e0ad40458064800b0044002801b000e00540068023052a05b40ba4023800e0014006801b02f1004600d8439002203acab58c6702e1002602780b727020062002c0070062006c002801101fe02240048439056a015492f859f0a9202d2004c015001205c42cc80f728ea008c69b81990a1d0026302814901b6058c0bb4007800a006c0088025001210e4963817718ce0394826800680131cc43c1800901224134072409180fe51d40c14031803600440188089811205e454287828063005400d800500221e7401880e303d100c60488003001611e406b813f010202c40af9475006205c2048c0a508f211bc51f4055887609da016c25313b10036001813a800b006c0088005004a10e4006820f02e10036002801b004a10e43118629002200343c192c70156045c022847e801b41340b7910c800b000c005801b002200540438005001a0154058802d062205a46a78f5703de19dc0a48ec280ab004400d8005001a033c9eb80f70bfe04240b880bb03b5003600d8439056a09dc097906921aa05ba002c0150006002c30c8005087209dc0f4800d0122039486a831101ad001600a80870006002c2c680cb01f200b40b89475000a02040b4877b0e91006e00d8055014e027c049947f00860542053c0550036000c0058011002a186404380a71e9e032c01680a4814f01540088015010e02a4001800b0c32006c05380d70cd6032c10f8ec08153000c00580810622011408f40a5810e000c00583b51ea20c440b440558036004402a80a5002a021c02c83b4814b03fca3a80430705015600d8055014a03a4a3a804300fe0542052c0d901fd0156001800b002a11e402a80d9027e001202ac01508de11e4001800b0c32006c02a8311001a032c0524055802a11e402e401b8022006c00a80870006002c30c8055014e02a40778147085e10c409b81611eaa3d3c834859f0b7a0f1c05a8017020201b41ff41478022006c00a808700aa016416a40efa90e19ac097408784b2093437b401b804a004405380ef000e01fc0434007800a001c0f1801a81df521c33586a4810f000c005801f010e020400382490ded015602a8025022e0114043c18300b200aa02ac0a70022015402280150006002c04086f7049a03bc2188619025e3d3c33587bd056e021c0de40558022016c02a84310266001a02ac01500b20152052c90b147d00460528011004a10e455480ff18ce08aa052c01102fa02943558059028e00aa052c0a528c6051e03f80fe814b0044012817d014a004c02c80288023016400840e3830a05240234011802a05f402a80b101c603dc2cb8147030e1c4415780110d060bfc2048278830f05f400a80050052061a0a3c17d01620ed40dc818504b208dc11a80a9157a065c2d1814709f5061e118825d0d06098a0c1c6ab27ee15ba059c0f1026602ca0bec17d0302003a06bc05d08f200b415b400f8b1a010c06b80f9001d05f60be8181011601fc01e4181a8ea03fa0bec17d29020546045824102a105f621c9069056905e600480f70efd05de0c28011077e1c420bac0f90f0502ae03c80ab01dd05ce8bf801882df0114072416d8b2e164409741698dee19040644167889205c200ec66f056a00740c980df07ba0102058c0b1059a1a0c33d8582806b0f3425f83d0803703bc01a801a82c7165c06b40b1859a10dc33c858a813b02749d58276812b0254058808682c3002c12081d882bf06340064157ad1a1bb400c4151805615ba0a4c59901f105163c286a3002904fe188805c827b0c3c1794139818a03a209bc01d086205c2098c489002904be30486a5002904b6ae18014824f025400a406f9de62c9c037410987ee0422092c0c3130a0d5491d411f805608c208bc2c301dd04561618014821b0b8437e853f2b3645ac07e8082820f195400a40ff80b2001204cce4725ea1aec8ae801680f701ec04c40ed80d601d408e80c3058103361d392090565020e0788133025501ee02c80ed155e047403d8083002e5bc43f6800b0522282ca6c88ff10a65ae41a2801e81070b6c55780ed09fe04740018083130a273494581148107002c50184f70522282c35991f9264e1494b7982f280f701ec001825e80f72abc50180ed0106005427f811d0aba1264b5c801f2922212442890d3113601ec005854129b2448c50581330e0a04ac275810d011e03cc05b823e80f7494c4f1811d2d72152c8d091110dba54b4b668a0b0d66041c840807b0e02258c3c78535027a03fc4ff863b019904463f6801481db280c15580ed0222047428289852d72273408ac843003e05f416c831a822303b45008083140613bc5058701023a141435996b9003e0b64001800b1856119411d83170056039a076ca011406005c0888a0b01da019a088c083023a26144e680671406280427786bf04964bfa085c13301d1020e9b58082810f021c159805e82130acc22e410384a2057a044c0030111008e29180228203083400240fb80060c1a07cc00324ed03de00183b081c7000c46540db800643c206bc0030c610166001805881a3000c31a40cf80060eda065c003168d02d61dc83a280bf0fb402f40b387ce017a058c48500bd02ae1cb805e8147123402f407980f2017a04fc5e900bd02562f2805e8127176c02f409187be017a047c3af00bd))) (q (ReplayFast.packedGroup 6 0x296400a89a7067200b401c89d9006e030405d801922fe292401f815700161b1c1794037800228cc51f93e90752190c01b4039800200ec009802d004a00ac52c8015134e0ce45198027015a031c05c80bf147e4fa400c83f30752474c08d917f006e21b44378871149218ec43485c910c623ec2a184f1269a0e2c07e840f079204ac30985bb0a0a00e40ad814480770004016802b002a28cc01380dd01b200ec02580c727d2011a01dc0010056296400a89a700fe007c0268017007e002c39b8027009e00b40128339146648e41278a3f0176055c16382f2802701d4000802d004a00ac52c8a33004e02b40098131147e474c43888fb00d200e601f807b29ae005a016c115008201e4009c0eb007200ec01e802d002501060008115004e48fc0324015800200ac5198a59004e02b401280c5018628fc4ec83f3066e190c00a88fb10e205ac8e9846500ca092c0544027805629640158043004e0102022c0590049009e03d8027004901060008025008228fc0b28a3313b2000c00587372472045402280e7151202a2020c13100c6039c0178123099a0102021c043004a034c3a94043805600944d3804d002e00fc005804300fe0202021c001004a00ac51989a70672013400b8055147e010c1d493e9006e18ec01f800b003e269c19c8119227a0b6447c883129f205ec02b824680ab0004098812d01ce03a41fe8ba4806f44c400a402b800200ac01b8260808b045402280e8806f00dc08e807b004a054c013c0ed004d00de000802b006e28bc51d8025015a015405b80c3017a274c19b8643002a23ec47e88711136047402f823f010611b4910405f800258bca12811280b704cc93f4055800200ac0f24037800200ac01b80c504c100de098802b01ce03a401780368083048c1604037800201ac130402b804a0104098803701ce03a4021807f08e602bc015837106de3c8201bc037004a12cc01b8041018e04c4025805b0002030405d82b3026603c405980eb00be00ec0b98e54808300dc020802502b2268a01bc0410a7e009401b80c300f6015452380430e7e11cc63c405581864c740988063020e039c017906e806f015401b80c500c600bc035c06b01e500de02a8041004a2754523833700de010c04680bd023a020c07e8037047e006451e810505e619940868097001501be0208a4713aa016e012833700b501560208055018a291c01289d5066e016c08a8065826603aa02dc7010a7e11cc27a938f00f5015602080e70262291c073813113aa119429f807b0a26016c00b404188d214fc02a80ad00ca045409980eb014201bc2af84bf09ee487c00b886d008221a4208406f80ca11a429f8893112a21ac434921f20720e9c1c480b280ab11a41f9853f004a010c27a8c071126225444b883b10d2223c02a84150c2601c4037811d228a055403d8135064a01cc005803f0f1a1af400b40738e720c1495682f903ce1162038c159004901be00080fa80d3536400540558086301c44b8863111e225486483a909ea11a429f802501420384030807f00ea01ac8d183cb0886007c0798389081a026c0ac800b135e269490d80990279010e08a810a804b0004375805d0aa214fc01280c900aa0fcc021819700d2057438082d10dee030c03d914500de0a4439f813511ee248c9c7406980020174012805501921bac29f80690142044400b84f72ad2224c44a886b10d240e41c4807300e204cc05980e9074e4d72039c06901be03fa021c0250192017402a80430222068a021c00102821bac1f9805d0a7e15440ae82650e02013400b803f00161cdc89e8c2b11f623f425e84bf10e2146c0a1921e804b000402e86eb026201cc0cb804d002e00fc012804300160574132847309ea1682039c11d018a018c01880ed02a501c6603889710c62254434889310d611cc29f83f300ca4a7c20a80ad0c76184c0748915025d01be85e807a80d3000437580030016017403481152ce201ea034c00100ba1bac075804708e604ca032c79123a5018e098813880b700fc00580ff2ce204ca02ac00100a901660018081001500c60628030808704cc021402d805a022a020c1270081015637584690191011e0008003008e061429981e8802b01bc00a40538cde0bb2021c0950029010608b8014807f03d400a403180ee0052016c0430029009606a80148047075c00a40218cde034200ec7b30029006e3d7801480231a7c00a400f8d3a0052006c68f0029001e2ad94c6800b01cc00f400180060014051848f002a000400f85c1000e03fc2f780df0035000602c800f001a001c002848f0022000403f81bd0042059c020401180a60012007c005091e00fc0058005091e04ec00e8483002205e4007401d800e001424780150146109421580df0c32018a007c007000a123c00a878508563d8c0fd8d8c801b002c002848f002a120c051800d0cd2173409d80711ec6052c00783710a82057437b80690e6e08540ce400d800e00142478015090600340cd80592ad60072006c007000a123c00a84830146003402d801f0b82008c210836f1e45008e064805d02061bda006c005091e005424180a308ca008400b85bd00190086382800700fe082c147401b8a1e0524010401189fa088a007c02d00b9001e2dd8005091e005424180a308ca001c006c0030016021c30c868b11762314435889b2842) (q (ReplayFast.packedGroup 4 0x5540a783550a4a00148d687a110d6023c44982c124e254b4509401180f6065c0d1800d00ba004c29f802302ba009400c84f5112e218c013806100fe007c00880350716284c8d09253001612bc00e40278006003402e84f50016007409484af01fa494c91b8a12804b04cc07f402380060034005800f001a002c00a807b0f0e017400982910e02048461584af09de494c509400d80120032007c023001e0172011c07b0a8e004c00b8dbf0eb22252007c74d001e13f2004c0030012002a002c16900090006002800100a50086000802100090076174800480374d840024019a246001200ac6170009004e23b800480231704002400f80fa0012006c0010dd5002600080050042043a002c001004a004c0228005002a007400d80170016089c2018541134213dc030813300fe301c239801f112e0b942e18863222e4c8a002c015000201ec0098031008a156c012801d0036002c18280090f2e1e740148005033e037402780b7029a00cc011809d0032127c29c854f0266483c11f84ff02fe12e2002c04500f6004c00d802500160c1401480e70022003c36d80f300da01440024009808a002406c802f032100260228013001a00cc0048190801b0ad40b88605001a367409281de802b13f40124013805600544d381a3005600ec0098027004a) (ReplayFast.packedGroup 3 0x480030022001400b8021001a008c0ae800b001e005402e8013023a14140038c6d0002016a00bc00d0032008c0ae801b0cba195c00b800500221c1408e850523ae001c28f80490f3a0b4c22a8085095d006e002801708c614d48a280108033003c0334017818a0042002c011000a0314006805d0a7e004400282b30032225c43188950b9213d41d984e70026053c1608525001a0acc273952d142603349a6806126d90016006807b002e0e9c02e8013019200141f99214802f003402e80130a7e008c0ae886d10d6432444992711b7e284c00b91a10016494c257801a800b003406483a709ce0174009802302ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37494 : (runProg 6 (evenMask 217) (s37494,get4 s37494 0) p37494).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H2 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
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
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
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
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z798 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1156 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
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
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1542 := (m.lowC 29 0 [28, 31, 25, 13, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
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
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z2003 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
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
  have Z2074 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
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
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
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
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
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
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2527 := (m.upC 49 0 [48, 53, 57] (by decide))
  have Z2528 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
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
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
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
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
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
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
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
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6397 := (m.poolC false [18, 63] [40] 0 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6477 := (m.poolC false [23, 53] [40] 0 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6479 := (m.poolC false [23, 53] [46] 0 0 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6549 := (m.poolC false [27, 51] [40] 0 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 20, 63] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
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
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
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
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h14 h16 h22 h27 h64 h72 h76 h78 h81 h88 h91 h92 h93 h112
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := posOk (f:=f) (i:=72) ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mpr h72)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u8 := (R u72 Z353 72)
  have u12 := (R u76 Z565 76)
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s37494 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3462,Z7837,(R u1 Z3 1)⟩,⟨(R u22 Z1112 22),(R (R (R Z5142 u14 14) u78 78) u93 93),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1943,Z6414,Z1943,Z1943⟩,⟨(R u113 Z2712 113),Z7406,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u76 (R u72 Z185 72) 76),Z3716,(R u76 (R u72 Z185 72) 76),(R u76 (R u72 Z185 72) 76)⟩,⟨Z1315,Z5273,Z1315,Z1315⟩,⟨Z2078,Z6725,Z2078,Z2078⟩,⟨Z2856,(R Z7504 u88 88),Z2856,Z2856⟩⟩,⟨⟨(R Z483 u12 12),(R (R Z4124 u14 14) u78 78),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1520,Z5647,Z1520,Z1520⟩,⟨(R u107 Z2276 107),Z6908,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u43 (R u27 Z3018 27) 43),Z7625,(R u43 (R u27 Z3018 27) 43),(R u43 (R u27 Z3018 27) 43)⟩⟩,⟨⟨Z968,Z4688,Z968,Z968⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6044,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2525 49),(R Z7026 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3208,Z7723,Z3208,Z3208⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3542,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1164,(R (R Z5158 u14 14) u78 78),Z1164,Z1164⟩,⟨Z1979,(R Z6466 u88 88),Z1979,Z1979⟩,⟨Z2762,(R Z7426 u88 88),Z2762,Z2762⟩⟩,⟨⟨Z247,Z3765,Z247,Z247⟩,⟨Z1340,Z5378,Z1340,Z1340⟩,⟨Z2155,Z6797,Z2155,Z2155⟩,⟨Z2887,Z7534,Z2887,Z2887⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4188 u14 14) u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),Z5754,(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2315 109),(R Z6947 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3083,(R (R Z7646 u88 88) u92 92),Z3083,Z3083⟩⟩,⟨⟨Z996,(R (R Z5065 u14 14) u78 78),Z996,Z996⟩,⟨Z1780,Z6154,Z1780,Z1780⟩,⟨(R u49 Z2576 49),Z7137,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3255,(R Z7744 u92 92),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1196 u88 88),(R (R Z5174 u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1996,(R Z6534 u92 92),Z1996,Z1996⟩,⟨Z2797,(R Z7447 u92 92),Z2797,Z2797⟩⟩,⟨⟨(R u72 Z333 72),Z3829,(R u72 Z333 72),(R u72 Z333 72)⟩,⟨(R u27 Z1363 27),Z5414,(R u27 Z1363 27),(R u27 Z1363 27)⟩,⟨(R u43 Z2213 43),(R Z6825 u88 88),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2959,(R Z7574 u88 88),Z2959,Z2959⟩⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨Z1586,(R Z5791 u112 112),Z1586,Z1586⟩,⟨(R u45 Z2332 45),(R (R Z6972 u88 88) u92 92),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R u109 Z3134 109),(R Z7663 u88 88),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z1025,(R (R (R Z5083 u14 14) u78 78) u112 112),Z1025,Z1025⟩,⟨Z1850,(R Z6312 u92 92),Z1850,Z1850⟩,⟨Z2647,(R Z7217 u92 92),Z2647,Z2647⟩,⟨(R Z3311 u112 112),Z7774,(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩⟩,⟨⟨⟨Z141,Z3653,Z141,Z141⟩,⟨(R u27 Z1255 27),(R (R Z5190 u14 14) u78 78),(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨Z2047,Z6590,Z2047,Z2047⟩,⟨Z2833,Z7470,Z2833,Z2833⟩⟩,⟨⟨(R (R (R u72 Z400 72) u80 80) u88 88),Z3864,(R (R (R u72 Z400 72) u80 80) u88 88),(R (R (R u72 Z400 72) u80 80) u88 88)⟩,⟨Z1426,Z5550,Z1426,Z1426⟩,⟨(R u107 Z2236 107),Z6863,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z2986,Z7598,Z2986,Z2986⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4596,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R (R Z1624 u91 91) u93 93),Z5870,(R (R Z1624 u91 91) u93 93),(R (R Z1624 u91 91) u93 93)⟩,⟨(R u49 Z2490 49),(R Z6997 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3189,(R (R Z7684 u64 64) u88 88),Z3189,Z3189⟩⟩,⟨⟨(R u22 Z1096 22),(R (R Z5114 u14 14) u78 78),(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨Z1880,(R Z6354 u88 88),Z1880,Z1880⟩,⟨Z2669,(R Z7248 u92 92),Z2669,Z2669⟩,⟨Z3355,(R Z7793 u64 64),Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3467,Z7844,(R u65 Z21 65)⟩,⟨Z1148,(R (R (R Z5146 u14 14) u78 78) u93 93),Z1148,Z1148⟩,⟨Z1956,Z6430,Z1956,Z1956⟩,⟨(R u113 Z2719 113),(R Z7413 u92 92),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3722,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1319,(R Z5335 u112 112),Z1319,Z1319⟩,⟨(R u72 Z2085 72),Z6779,(R u72 Z2085 72),(R u72 Z2085 72)⟩,⟨(R Z2865 u64 64),(R (R Z7511 u64 64) u88 88),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z495,(R (R (R Z4148 u14 14) u78 78) u93 93),Z495,Z495⟩,⟨Z1526,(R Z5716 u93 93),Z1526,Z1526⟩,⟨(R u45 Z2299 45),Z6933,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3037 107),(R Z7631 u64 64),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R (R Z983 u81 81) u91 91),(R Z4708 u112 112),(R (R Z983 u81 81) u91 91),(R (R Z983 u81 81) u91 91)⟩,⟨Z1731,(R Z6056 u88 88),Z1731,Z1731⟩,⟨(R u49 Z2530 49),Z7032,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨(R Z3232 u64 64),Z7728,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3550,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1170,(R (R Z5162 u14 14) u78 78),Z1170,Z1170⟩,⟨Z1984,(R Z6479 u88 88),Z1984,Z1984⟩,⟨Z2772,(R Z7430 u88 88),Z2772,Z2772⟩⟩,⟨⟨(R u72 Z286 72),Z3794,(R u72 Z286 72),(R u72 Z286 72)⟩,⟨Z1350,Z5382,Z1350,Z1350⟩,⟨Z2178,(R Z6808 u92 92),Z2178,Z2178⟩,⟨(R Z2891 u88 88),Z7541,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R (R (R u76 Z612 76) u80 80) u92 92),Z4240,(R (R (R u76 Z612 76) u80 80) u92 92),(R (R (R u76 Z612 76) u80 80) u92 92)⟩,⟨Z1574,(R Z5763 u112 112),Z1574,Z1574⟩,⟨(R u109 Z2320 109),Z6960,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3099,(R (R Z7650 u88 88) u92 92),Z3099,Z3099⟩⟩,⟨⟨Z1000,(R (R Z5069 u14 14) u78 78),Z1000,Z1000⟩,⟨(R u43 Z1789 43),Z6182,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2603 113),Z7142,(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3262,(R Z7754 u92 92),Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3614,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1202 22),(R (R (R Z5178 u14 14) u78 78) u112 112),(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z2012,(R Z6549 u92 92),Z2012,Z2012⟩,⟨Z2815,(R (R Z7452 u64 64) u92 92),Z2815,Z2815⟩⟩,⟨⟨Z340,Z3843,Z340,Z340⟩,⟨(R u27 Z1381 27),(R Z5532 u93 93),(R u27 Z1381 27),(R u27 Z1381 27)⟩,⟨(R u43 Z2223 43),(R Z6842 u92 92),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z2968,(R Z7578 u92 92),Z2968,Z2968⟩⟩,⟨⟨Z750,Z4464,Z750,Z750⟩,⟨(R u27 Z1590 27),(R Z5802 u112 112),(R u27 Z1590 27),(R u27 Z1590 27)⟩,⟨(R u109 Z2360 109),(R Z6976 u88 88),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u109 Z3145 109),(R Z7669 u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z1038 u88 88),(R (R Z5087 u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1858,Z6320,Z1858,Z1858⟩,⟨Z2653,(R Z7227 u88 88),Z2653,Z2653⟩,⟨(R Z3316 u112 112),Z7778,(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3672,(R (R Z167 u8 8) u12 12),(R (R Z167 u8 8) u12 12)⟩,⟨(R (R (R Z1302 u81 81) u91 91) u93 93),Z5201,(R (R (R Z1302 u81 81) u91 91) u93 93),(R (R (R Z1302 u81 81) u91 91) u93 93)⟩,⟨Z2051,Z6612,Z2051,Z2051⟩,⟨Z2837,(R Z7478 u64 64),Z2837,Z2837⟩⟩,⟨⟨(R (R (R u72 Z404 72) u80 80) u88 88),Z3874,(R (R (R u72 Z404 72) u80 80) u88 88),(R (R (R u72 Z404 72) u80 80) u88 88)⟩,⟨Z1471,(R Z5578 u112 112),Z1471,Z1471⟩,⟨(R u107 Z2240 107),Z6871,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z2990,Z7602,Z2990,Z2990⟩⟩,⟨⟨(R u22 Z894 22),Z4616,(R u22 Z894 22),(R u22 Z894 22)⟩,⟨(R u16 Z1631 16),Z5972,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2508 113),Z7002,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3196,(R Z7689 u92 92),Z3196,Z3196⟩⟩,⟨⟨(R u22 Z1100 22),(R (R Z5119 u14 14) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1886,(R Z6364 u92 92),Z1886,Z1886⟩,⟨Z2673,Z7261,Z2673,Z2673⟩,⟨Z3373,Z7808,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3493,(R Z7850 u64 64),(R u65 Z27 65)⟩,⟨Z1154,(R (R Z5150 u14 14) u78 78),Z1154,Z1154⟩,⟨Z1965,(R Z6450 u88 88),Z1965,Z1965⟩,⟨Z2731,Z7418,Z2731,Z2731⟩⟩,⟨⟨(R u65 Z226 65),Z3756,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1323,(R Z5347 u112 112),Z1323,Z1323⟩,⟨(R u72 Z2094 72),Z6784,(R u72 Z2094 72),(R u72 Z2094 72)⟩,⟨Z2869,(R Z7525 u92 92),Z2869,Z2869⟩⟩,⟨⟨Z505,(R (R Z4156 u14 14) u78 78),Z505,Z505⟩,⟨(R u22 Z1534 22),(R Z5736 u93 93),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2307 45),Z6937,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨Z3067,(R Z7635 u88 88),Z3067,Z3067⟩⟩,⟨⟨(R (R Z988 u81 81) u91 91),Z4724,(R (R Z988 u81 81) u91 91),(R (R Z988 u81 81) u91 91)⟩,⟨Z1756,Z6068,Z1756,Z1756⟩,⟨(R u113 Z2551 113),(R Z7070 u88 88),(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3237,(R Z7734 u92 92),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3575,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1187,(R (R Z5166 u14 14) u78 78),Z1187,Z1187⟩,⟨Z1988,(R (R Z6490 u64 64) u88 88),Z1988,Z1988⟩,⟨(R Z2782 u86 86),(R Z7434 u92 92),(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩,⟨⟨(R Z321 u8 8),Z3811,(R Z321 u8 8),(R Z321 u8 8)⟩,⟨(R Z1354 u92 92),(R Z5392 u112 112),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2201,Z6813,Z2201,Z2201⟩,⟨(R u113 Z2924 113),(R Z7560 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R (R (R u76 Z616 76) u80 80) u92 92),Z4308,(R (R (R u76 Z616 76) u80 80) u92 92),(R (R (R u76 Z616 76) u80 80) u92 92)⟩,⟨(R u27 Z1578 27),(R Z5769 u112 112),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2324 109),Z6964,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R Z3103 u92 92),(R Z7654 u88 88),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨Z1004,(R (R Z5074 u14 14) u78 78),Z1004,Z1004⟩,⟨(R u107 Z1827 107),Z6294,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2613 113),Z7191,(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3294,(R Z7763 u92 92),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3618,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1208,(R (R Z5182 u14 14) u78 78),Z1208,Z1208⟩,⟨Z2020,(R Z6556 u92 92),Z2020,Z2020⟩,⟨Z2821,Z7456,Z2821,Z2821⟩⟩,⟨⟨Z344,Z3849,Z344,Z344⟩,⟨(R u27 Z1386 27),(R Z5536 u93 93),(R u27 Z1386 27),(R u27 Z1386 27)⟩,⟨(R u107 Z2227 107),Z6849,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z2975,(R Z7587 u64 64),Z2975,Z2975⟩⟩,⟨⟨(R Z773 u80 80),(R Z4540 u93 93),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1607,(R Z5818 u112 112),Z1607,Z1607⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6980 u88 88),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3179 u64 64),(R Z7675 u88 88),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨Z1042,(R (R Z5106 u14 14) u78 78),Z1042,Z1042⟩,⟨Z1863,Z6332,Z1863,Z1863⟩,⟨Z2661,(R Z7234 u88 88),Z2661,Z2661⟩,⟨Z3324,Z7783,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u76 Z175 76),Z3684,(R u76 Z175 76),(R u76 Z175 76)⟩,⟨Z1307,(R Z5258 u93 93),Z1307,Z1307⟩,⟨Z2057,(R Z6688 u64 64),Z2057,Z2057⟩,⟨Z2841,(R Z7487 u64 64),Z2841,Z2841⟩⟩,⟨⟨(R u65 Z437 65),Z3879,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1484,Z5611,Z1484,Z1484⟩,⟨(R u43 Z2244 43),(R Z6882 u64 64),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z2994,Z7608,Z2994,Z2994⟩⟩,⟨⟨(R (R Z930 u81 81) u86 86),(R Z4632 u112 112),(R (R Z930 u81 81) u86 86),(R (R Z930 u81 81) u86 86)⟩,⟨(R u16 Z1639 16),(R Z5992 u92 92),(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u113 Z2513 113),Z7006,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3200,(R (R Z7696 u64 64) u92 92),Z3200,Z3200⟩⟩,⟨⟨(R u22 Z1104 22),(R (R Z5123 u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1890,Z6386,Z1890,Z1890⟩,⟨Z2677,Z7287,Z2677,Z2677⟩,⟨Z3386,(R Z7826 u64 64),Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3505,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1159,(R (R Z5154 u14 14) u78 78),Z1159,Z1159⟩,⟨Z1972,(R Z6457 u88 88),Z1972,Z1972⟩,⟨(R u22 Z2749 22),(R Z7422 u64 64),(R u22 Z2749 22),(R u22 Z2749 22)⟩⟩,⟨⟨(R u65 Z233 65),Z3761,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1327,(R Z5363 u93 93),Z1327,Z1327⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6789,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2877,(R (R Z7530 u64 64) u92 92),Z2877,Z2877⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R (R Z4172 u14 14) u78 78) u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R Z5750 u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨(R u45 Z2311 45),Z6941,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R Z3077 u64 64),(R Z7641 u88 88),(R Z3077 u64 64),(R Z3077 u64 64)⟩⟩,⟨⟨Z992,(R (R Z5060 u14 14) u78 78),Z992,Z992⟩,⟨Z1772,(R Z6098 u64 64),Z1772,Z1772⟩,⟨(R u113 Z2555 113),(R Z7109 u88 88),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3242,(R Z7738 u92 92),Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3587,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1191,(R (R Z5170 u14 14) u78 78),Z1191,Z1191⟩,⟨Z1992,Z6501,Z1992,Z1992⟩,⟨(R Z2786 u86 86),Z7442,(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩,⟨⟨(R u72 Z329 72),Z3825,(R u72 Z329 72),(R u72 Z329 72)⟩,⟨Z1358,Z5402,Z1358,Z1358⟩,⟨Z2205,(R Z6820 u88 88),Z2205,Z2205⟩,⟨Z2942,(R Z7570 u88 88),Z2942,Z2942⟩⟩,⟨⟨(R u45 Z637 45),Z4388,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1582,(R Z5782 u112 112),Z1582,Z1582⟩,⟨(R u109 Z2328 109),Z6968,(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨(R u45 Z3115 45),(R Z7658 u88 88),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z1008,(R (R Z5079 u14 14) u78 78),Z1008,Z1008⟩,⟨Z1837,(R Z6302 u88 88),Z1837,Z1837⟩,⟨Z2626,Z7200,Z2626,Z2626⟩,⟨Z3301,Z7769,Z3301,Z3301⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3635,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1216 22),(R (R (R Z5186 u14 14) u78 78) u112 112),(R u22 Z1216 22),(R u22 Z1216 22)⟩,⟨Z2041,Z6577,Z2041,Z2041⟩,⟨Z2828,Z7464,Z2828,Z2828⟩⟩,⟨⟨(R u72 Z380 72),Z3860,(R u72 Z380 72),(R u72 Z380 72)⟩,⟨(R u27 Z1418 27),(R Z5540 u93 93),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u107 Z2232 107),Z6853,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2982,(R Z7593 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z787 16),(R Z4569 u112 112),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨(R (R Z1620 u91 91) u93 93),Z5837,(R (R Z1620 u91 91) u93 93),(R (R Z1620 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6990,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3184 u64 64),(R Z7680 u88 88),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z5110 u14 14) u78 78) u112 112),(R (R (R Z1090 u81 81) u86 86) u93 93),(R (R (R Z1090 u81 81) u86 86) u93 93)⟩,⟨Z1875,Z6342,Z1875,Z1875⟩,⟨Z2665,(R Z7238 u92 92),Z2665,Z2665⟩,⟨Z3337,Z7788,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u72 Z180 72),Z3696,(R u72 Z180 72),(R u72 Z180 72)⟩,⟨Z1311,Z5269,Z1311,Z1311⟩,⟨Z2066,(R Z6712 u64 64),Z2066,Z2066⟩,⟨Z2847,Z7493,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z449 65),Z3883,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1490,Z5622,Z1490,Z1490⟩,⟨(R u43 Z2250 43),Z6904,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z2998,Z7618,Z2998,Z2998⟩⟩,⟨⟨(R (R Z934 u81 81) u86 86),(R Z4656 u112 112),(R (R Z934 u81 81) u86 86),(R (R Z934 u81 81) u86 86)⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z6010,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨(R u113 (R Z2521 u81 81) 113),Z7014,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3204,(R Z7704 u64 64),Z3204,Z3204⟩⟩,⟨⟨(R u22 Z1108 22),(R (R (R Z5138 u14 14) u78 78) u93 93),(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨(R u109 Z1924 109),(R Z6402 u88 88),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2681,(R Z7399 u88 88),Z2681,Z2681⟩,⟨Z3415,(R Z7832 u64 64),Z3415,Z3415⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3463,(R Z7839 u64 64),(R u1 Z18 1)⟩,⟨(R u22 Z1113 22),(R (R (R (R Z5143 u14 14) u78 78) u93 93) u112 112),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1949,Z6416,Z1949,Z1949⟩,⟨(R u113 Z2713 113),(R Z7410 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u72 Z186 72),Z3718,(R u72 Z186 72),(R u72 Z186 72)⟩,⟨Z1316,Z5276,Z1316,Z1316⟩,⟨(R u72 Z2079 72),Z6727,(R u72 Z2079 72),(R u72 Z2079 72)⟩,⟨Z2859,(R Z7506 u88 88),Z2859,Z2859⟩⟩,⟨⟨(R Z484 u14 14),(R (R Z4128 u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u22 Z1521 22),Z5650,(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u107 (R u76 Z2277 76) 107),Z6913,(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,⟨(R u107 Z3028 107),(R Z7626 u64 64),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨Z969,(R Z4696 u112 112),Z969,Z969⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6050,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2526 49),Z7027,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3209,Z7724,Z3209,Z3209⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3545,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1165,(R (R Z5159 u14 14) u78 78),Z1165,Z1165⟩,⟨Z1981,(R Z6476 u88 88),Z1981,Z1981⟩,⟨Z2763,(R Z7427 u88 88),Z2763,Z2763⟩⟩,⟨⟨(R u22 Z266 22),Z3767,(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1341,Z5379,Z1341,Z1341⟩,⟨Z2175,Z6800,Z2175,Z2175⟩,⟨(R Z2888 u88 88),Z7535,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u107 Z556 107),Z4220,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R (R Z1571 u78 78) u86 86),Z5755,(R (R Z1571 u78 78) u86 86),(R (R Z1571 u78 78) u86 86)⟩,⟨(R u109 Z2316 109),Z6954,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3089,(R (R Z7647 u88 88) u92 92),Z3089,Z3089⟩⟩,⟨⟨Z997,(R (R Z5066 u14 14) u78 78),Z997,Z997⟩,⟨Z1781,Z6174,Z1781,Z1781⟩,⟨(R u49 Z2579 49),Z7138,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3258,(R Z7746 u92 92),Z3258,Z3258⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z87,Z87⟩,⟨(R Z1197 u88 88),(R (R Z5175 u14 14) u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2003,(R Z6536 u92 92),Z2003,Z2003⟩,⟨Z2807,(R Z7448 u92 92),Z2807,Z2807⟩⟩,⟨⟨(R u72 Z334 72),Z3830,(R u72 Z334 72),(R u72 Z334 72)⟩,⟨(R u27 Z1364 27),Z5416,(R u27 Z1364 27),(R u27 Z1364 27)⟩,⟨(R u43 Z2214 43),(R (R Z6828 u64 64) u88 88),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨Z2961,(R Z7575 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R u16 Z726 16),(R Z4452 u112 112),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨Z1587,Z5792,Z1587,Z1587⟩,⟨(R u45 Z2334 45),(R Z6973 u88 88),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3137 109),(R Z7665 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨Z1031,(R (R Z5084 u14 14) u78 78),Z1031,Z1031⟩,⟨Z1852,Z6314,Z1852,Z1852⟩,⟨Z2648,Z7218,Z2648,Z2648⟩,⟨(R Z3313 u112 112),(R Z7775 u64 64),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3654,(R (R Z162 u8 8) u12 12),(R (R Z162 u8 8) u12 12)⟩,⟨(R u27 Z1266 27),(R (R Z5191 u14 14) u78 78),(R u27 Z1266 27),(R u27 Z1266 27)⟩,⟨Z2048,Z6594,Z2048,Z2048⟩,⟨Z2834,Z7472,Z2834,Z2834⟩⟩,⟨⟨(R (R u72 Z401 72) u80 80),Z3866,(R (R u72 Z401 72) u80 80),(R (R u72 Z401 72) u80 80)⟩,⟨Z1428,Z5558,Z1428,Z1428⟩,⟨(R u107 Z2237 107),Z6865,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2987,Z7599,Z2987,Z2987⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4604 u112 112),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1625,Z5871,Z1625,Z1625⟩,⟨(R u49 Z2505 49),(R Z6999 u92 92),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3191,(R (R Z7686 u64 64) u88 88),Z3191,Z3191⟩⟩,⟨⟨(R u22 Z1097 22),(R (R (R Z5116 u14 14) u78 78) u93 93),(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨Z1882,(R Z6356 u88 88),Z1882,Z1882⟩,⟨Z2670,(R Z7253 u92 92),Z2670,Z2670⟩,⟨Z3357,(R Z7795 u64 64),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3471,(R Z7845 u64 64),(R u65 Z23 65)⟩,⟨Z1149,(R (R (R Z5147 u14 14) u78 78) u93 93),Z1149,Z1149⟩,⟨Z1959,Z6434,Z1959,Z1959⟩,⟨(R u113 Z2720 113),Z7414,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3733,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1320,Z5336,Z1320,Z1320⟩,⟨Z2087,Z6780,Z2087,Z2087⟩,⟨(R Z2866 u64 64),(R Z7512 u92 92),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨(R u76 Z499 76),(R (R Z4149 u14 14) u78 78),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R u22 Z1528 22),(R Z5723 u93 93),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 Z2300 45),(R Z6934 u88 88),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u107 Z3042 107),(R Z7632 u64 64),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R (R Z984 u81 81) u91 91),Z4712,(R (R Z984 u81 81) u91 91),(R (R Z984 u81 81) u91 91)⟩,⟨Z1742,(R Z6062 u92 92),Z1742,Z1742⟩,⟨(R u49 Z2532 49),(R Z7033 u64 64),(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨(R Z3234 u64 64),(R Z7729 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3564,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1172,(R (R Z5163 u14 14) u78 78),Z1172,Z1172⟩,⟨Z1985,(R Z6480 u88 88),Z1985,Z1985⟩,⟨Z2774,(R Z7431 u88 88),Z2774,Z2774⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z3795,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨Z1351,Z5386,Z1351,Z1351⟩,⟨Z2195,Z6809,Z2195,Z2195⟩,⟨(R Z2892 u88 88),(R Z7545 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u76 Z613 76) u80 80),Z4244,(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1575,Z5764,Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z6961 u92 92),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3100 u92 92),(R (R (R Z7651 u64 64) u88 88) u92 92),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z1001,(R (R Z5070 u14 14) u78 78),Z1001,Z1001⟩,⟨(R u107 Z1815 107),(R Z6186 u88 88),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2604 113),(R Z7144 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3263,(R Z7759 u92 92),Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3615,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1203 22),(R (R Z5179 u14 14) u78 78),(R u22 Z1203 22),(R u22 Z1203 22)⟩,⟨Z2015,(R Z6550 u92 92),Z2015,Z2015⟩,⟨Z2817,Z7453,Z2817,Z2817⟩⟩,⟨⟨Z341,Z3845,Z341,Z341⟩,⟨(R u27 Z1382 27),(R Z5533 u93 93),(R u27 Z1382 27),(R u27 Z1382 27)⟩,⟨(R u43 Z2224 43),(R Z6843 u92 92),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2970,Z7579,Z2970,Z2970⟩⟩,⟨⟨Z761,Z4468,Z761,Z761⟩,⟨(R u27 Z1591 27),(R Z5807 u112 112),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u109 Z2361 109),(R Z6977 u88 88),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R Z3153 u93 93),(R (R Z7672 u64 64) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z1039 u92 92),(R (R Z5102 u14 14) u78 78),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1859,Z6322,Z1859,Z1859⟩,⟨Z2654,(R (R Z7228 u88 88) u92 92),Z2654,Z2654⟩,⟨Z3317,Z7779,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z172 72) 76),Z3680,(R u76 (R u72 Z172 72) 76),(R u76 (R u72 Z172 72) 76)⟩,⟨(R (R Z1304 u81 81) u91 91),(R Z5203 u112 112),(R (R Z1304 u81 81) u91 91),(R (R Z1304 u81 81) u91 91)⟩,⟨Z2052,Z6638,Z2052,Z2052⟩,⟨Z2838,Z7479,Z2838,Z2838⟩⟩,⟨⟨(R (R (R u72 Z405 72) u80 80) u88 88),Z3875,(R (R (R u72 Z405 72) u80 80) u88 88),(R (R (R u72 Z405 72) u80 80) u88 88)⟩,⟨Z1472,Z5585,Z1472,Z1472⟩,⟨(R u107 Z2241 107),Z6872,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2991,Z7603,Z2991,Z2991⟩⟩,⟨⟨Z907,Z4620,Z907,Z907⟩,⟨(R u16 Z1633 16),Z5978,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R u113 Z2509 113),Z7003,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3197,(R Z7691 u92 92),Z3197,Z3197⟩⟩,⟨⟨(R u22 Z1101 22),(R (R Z5120 u14 14) u78 78),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1887,Z6366,Z1887,Z1887⟩,⟨Z2674,Z7263,Z2674,Z2674⟩,⟨Z3375,Z7813,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7851 u64 64),(R u65 Z28 65)⟩,⟨Z1155,(R (R Z5151 u14 14) u78 78),Z1155,Z1155⟩,⟨Z1966,(R Z6452 u88 88),Z1966,Z1966⟩,⟨Z2734,Z7419,Z2734,Z2734⟩⟩,⟨⟨(R u65 Z227 65),Z3758,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1324,Z5348,Z1324,Z1324⟩,⟨(R Z2096 u112 112),Z6786,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2871,(R Z7526 u92 92),Z2871,Z2871⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4160 u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u22 Z1537 22),(R Z5742 u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u45 Z2308 45),Z6938,(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R Z3073 u64 64),(R Z7638 u88 88),(R Z3073 u64 64),(R Z3073 u64 64)⟩⟩,⟨⟨Z989,Z4732,Z989,Z989⟩,⟨Z1768,Z6074,Z1768,Z1768⟩,⟨(R u113 Z2552 113),Z7086,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3238,(R Z7735 u92 92),Z3238,Z3238⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3578,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1188,(R (R (R Z5167 u14 14) u78 78) u112 112),Z1188,Z1188⟩,⟨Z1989,(R (R Z6492 u64 64) u88 88),Z1989,Z1989⟩,⟨(R Z2783 u86 86),Z7435,(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩,⟨⟨(R Z323 u8 8),Z3813,(R Z323 u8 8),(R Z323 u8 8)⟩,⟨(R Z1355 u92 92),Z5393,(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2202,Z6814,Z2202,Z2202⟩,⟨(R u113 Z2928 113),(R Z7567 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R (R (R u76 Z617 76) u80 80) u92 92),Z4312,(R (R (R u76 Z617 76) u80 80) u92 92),(R (R (R u76 Z617 76) u80 80) u92 92)⟩,⟨(R u27 Z1579 27),Z5770,(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨(R u109 Z2325 109),Z6965,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R Z3104 u92 92),(R Z7655 u88 88),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z1005,(R (R Z5075 u14 14) u78 78),Z1005,Z1005⟩,⟨(R u107 Z1828 107),Z6296,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2614 113),(R Z7192 u92 92),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3295,(R Z7764 u92 92),Z3295,Z3295⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3619,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1210,(R (R (R Z5183 u14 14) u78 78) u112 112),Z1210,Z1210⟩,⟨Z2021,(R (R Z6568 u64 64) u92 92),Z2021,Z2021⟩,⟨Z2822,Z7457,Z2822,Z2822⟩⟩,⟨⟨Z345,Z3854,Z345,Z345⟩,⟨(R u27 Z1414 27),(R (R Z5537 u93 93) u112 112),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u107 Z2228 107),Z6850,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z2976,(R Z7588 u92 92),Z2976,Z2976⟩⟩,⟨⟨(R Z774 u80 80),(R Z4544 u93 93),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1608,Z5819,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z6981 u64 64) u88 88),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3180 u64 64),(R (R Z7677 u64 64) u88 88),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u22 Z1044 22),(R (R Z5107 u14 14) u78 78),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1866,Z6334,Z1866,Z1866⟩,⟨Z2662,(R Z7235 u88 88),Z2662,Z2662⟩,⟨Z3325,Z7784,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u76 Z176 76),Z3686,(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1308,(R Z5264 u93 93),Z1308,Z1308⟩,⟨Z2060,Z6690,Z2060,Z2060⟩,⟨Z2843,(R Z7488 u64 64),Z2843,Z2843⟩⟩,⟨⟨(R u65 Z440 65),Z3880,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1487,(R Z5612 u112 112),Z1487,Z1487⟩,⟨(R u43 Z2245 43),(R Z6883 u64 64),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z2995,Z7612,Z2995,Z2995⟩⟩,⟨⟨(R (R Z931 u81 81) u86 86),Z4636,(R (R Z931 u81 81) u86 86),(R (R Z931 u81 81) u86 86)⟩,⟨(R u16 Z1642 16),Z5994,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u113 Z2515 113),Z7007,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3201,Z7697,Z3201,Z3201⟩⟩,⟨⟨(R u22 Z1105 22),(R (R Z5124 u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨(R u45 Z1892 45),Z6394,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2678,Z7288,Z2678,Z2678⟩,⟨Z3388,Z7828,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3506,Z35,Z35⟩,⟨Z1160,(R (R Z5155 u14 14) u78 78),Z1160,Z1160⟩,⟨Z1973,(R Z6458 u88 88),Z1973,Z1973⟩,⟨(R u22 Z2750 22),(R Z7423 u88 88),(R u22 Z2750 22),(R u22 Z2750 22)⟩⟩,⟨⟨(R u65 Z237 65),Z3762,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1330,(R (R Z5368 u93 93) u112 112),Z1330,Z1330⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z6792 u64 64),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2878,Z7531,Z2878,Z2878⟩⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R Z4176 u14 14) u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R Z1567 u86 86) u93 93),(R Z5751 u93 93),(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨(R u45 Z2312 45),Z6942,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R Z3078 u64 64),(R (R Z7642 u64 64) u88 88),(R Z3078 u64 64),(R Z3078 u64 64)⟩⟩,⟨⟨Z993,(R (R (R Z5062 u14 14) u78 78) u93 93),Z993,Z993⟩,⟨Z1774,Z6110,Z1774,Z1774⟩,⟨(R u113 Z2556 113),(R Z7113 u88 88),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3244,(R Z7739 u92 92),Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1192,(R (R Z5171 u14 14) u78 78),Z1192,Z1192⟩,⟨Z1993,Z6502,Z1993,Z1993⟩,⟨Z2787,(R Z7443 u64 64),Z2787,Z2787⟩⟩,⟨⟨(R u72 Z330 72),Z3826,(R u72 Z330 72),(R u72 Z330 72)⟩,⟨(R Z1359 u92 92),Z5404,(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2206,(R Z6822 u88 88),Z2206,Z2206⟩,⟨Z2946,(R Z7571 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u109 Z657 109),(R Z4404 u112 112),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u27 Z1583 27),Z5784,(R u27 Z1583 27),(R u27 Z1583 27)⟩,⟨Z2329,Z6969,Z2329,Z2329⟩,⟨(R u45 Z3117 45),(R (R Z7659 u64 64) u88 88),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨Z1009,(R (R Z5080 u14 14) u78 78),Z1009,Z1009⟩,⟨Z1838,(R Z6304 u88 88),Z1838,Z1838⟩,⟨Z2628,(R Z7201 u64 64),Z2628,Z2628⟩,⟨Z3303,Z7770,Z3303,Z3303⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3637,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1219,(R (R Z5187 u14 14) u78 78),Z1219,Z1219⟩,⟨Z2043,Z6582,Z2043,Z2043⟩,⟨Z2829,Z7466,Z2829,Z2829⟩⟩,⟨⟨(R u72 Z383 72),Z3861,(R u72 Z383 72),(R u72 Z383 72)⟩,⟨(R u27 Z1420 27),(R Z5541 u93 93),(R u27 Z1420 27),(R u27 Z1420 27)⟩,⟨(R u107 Z2233 107),Z6854,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2983,(R Z7595 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u16 (R (R (R Z798 u8 8) u12 12) u14 14) 16),Z4576,(R u16 (R (R (R Z798 u8 8) u12 12) u14 14) 16),(R u16 (R (R (R Z798 u8 8) u12 12) u14 14) 16)⟩,⟨(R (R Z1621 u91 91) u93 93),(R Z5843 u112 112),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6991 u64 64),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3185,(R (R Z7681 u64 64) u88 88),Z3185,Z3185⟩⟩,⟨⟨(R (R Z1091 u81 81) u86 86),(R (R Z5111 u14 14) u78 78),(R (R Z1091 u81 81) u86 86),(R (R Z1091 u81 81) u86 86)⟩,⟨Z1876,(R Z6346 u64 64),Z1876,Z1876⟩,⟨Z2666,Z7239,Z2666,Z2666⟩,⟨Z3351,(R Z7790 u64 64),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u76 Z181 76),Z3708,(R u76 Z181 76),(R u76 Z181 76)⟩,⟨Z1312,Z5270,Z1312,Z1312⟩,⟨(R Z2072 u8 8),Z6718,(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2850,(R Z7500 u64 64),Z2850,Z2850⟩⟩,⟨⟨Z455,Z3884,Z455,Z455⟩,⟨Z1491,Z5635,Z1491,Z1491⟩,⟨(R u107 Z2270 107),(R Z6905 u88 88),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2999,Z7619,Z2999,Z2999⟩⟩,⟨⟨Z936,(R Z4676 u112 112),Z936,Z936⟩,⟨(R (R Z1675 u80 80) u88 88),Z6014,(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨Z2522,Z7018,Z2522,Z2522⟩,⟨Z3205,Z7708,Z3205,Z3205⟩⟩,⟨⟨(R u22 Z1109 22),(R (R (R Z5139 u14 14) u78 78) u93 93),(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨(R u109 Z1925 109),(R Z6404 u88 88),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2682 49),(R Z7401 u92 92),(R u49 Z2682 49),(R u49 Z2682 49)⟩,⟨Z3417,Z7833,Z3417,Z3417⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3464,(R Z7841 u64 64),(R u65 Z19 65)⟩,⟨(R u22 Z1114 22),(R (R (R Z5144 u14 14) u78 78) u93 93),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1950,Z6422,Z1950,Z1950⟩,⟨(R u113 Z2714 113),(R Z7411 u88 88),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u76 Z187 76),Z3719,(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1317,(R Z5329 u93 93),Z1317,Z1317⟩,⟨Z2081,Z6739,Z2081,Z2081⟩,⟨(R Z2861 u64 64),(R Z7507 u88 88),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨(R u76 Z488 76),(R (R Z4136 u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1523,(R (R Z5712 u93 93) u112 112),Z1523,Z1523⟩,⟨(R u107 (R u76 Z2278 76) 107),Z6915,(R u107 (R u76 Z2278 76) 107),(R u107 (R u76 Z2278 76) 107)⟩,⟨(R u107 Z3031 107),Z7628,(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z972,(R Z4700 u112 112),Z972,Z972⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6052,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u49 Z2527 49),(R Z7030 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3210,(R Z7726 u64 64),Z3210,Z3210⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3546,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1167,(R (R (R Z5160 u14 14) u78 78) u112 112),Z1167,Z1167⟩,⟨Z1982,(R Z6477 u88 88),Z1982,Z1982⟩,⟨Z2768,(R Z7428 u88 88),Z2768,Z2768⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3774,(R (R Z269 u8 8) u14 14),(R (R Z269 u8 8) u14 14)⟩,⟨Z1342,Z5380,Z1342,Z1342⟩,⟨Z2176,Z6801,Z2176,Z2176⟩,⟨(R Z2889 u88 88),Z7536,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u76 Z593 76),Z4224,(R u76 Z593 76),(R u76 Z593 76)⟩,⟨Z1572,(R Z5756 u112 112),Z1572,Z1572⟩,⟨(R u109 Z2317 109),Z6955,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3090,(R (R Z7648 u88 88) u92 92),Z3090,Z3090⟩⟩,⟨⟨Z998,(R (R Z5067 u14 14) u78 78),Z998,Z998⟩,⟨Z1782,Z6176,Z1782,Z1782⟩,⟨(R u49 Z2588 49),Z7139,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3260,(R Z7748 u92 92),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z88,Z3604,Z88,Z88⟩,⟨(R Z1198 u88 88),(R (R Z5176 u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2006,(R Z6538 u92 92),Z2006,Z2006⟩,⟨Z2809,(R Z7449 u92 92),Z2809,Z2809⟩⟩,⟨⟨(R u72 Z335 72),Z3831,(R u72 Z335 72),(R u72 Z335 72)⟩,⟨(R u27 Z1365 27),Z5417,(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u43 Z2216 43),Z6833,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2962,(R Z7576 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R u16 Z729 16),Z4456,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1588,(R Z5797 u112 112),Z1588,Z1588⟩,⟨(R u45 Z2335 45),(R Z6974 u88 88),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3139 109),(R Z7667 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z1036 u88 88) u92 92),(R (R Z5085 u14 14) u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1853,Z6316,Z1853,Z1853⟩,⟨Z2650,Z7223,Z2650,Z2650⟩,⟨(R Z3314 u112 112),Z7776,(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3656,(R Z164 u8 8),(R Z164 u8 8)⟩,⟨Z1290,(R (R Z5192 u14 14) u78 78),Z1290,Z1290⟩,⟨Z2049,(R Z6598 u64 64),Z2049,Z2049⟩,⟨Z2835,Z7474,Z2835,Z2835⟩⟩,⟨⟨(R (R u72 Z402 72) u88 88),Z3868,(R (R u72 Z402 72) u88 88),(R (R u72 Z402 72) u88 88)⟩,⟨Z1431,(R Z5561 u112 112),Z1431,Z1431⟩,⟨(R u107 Z2238 107),Z6869,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z2988,Z7600,Z2988,Z2988⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4608,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u16 Z1628 16),Z5872,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2506 113),(R (R Z7000 u64 64) u92 92),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3193,(R (R Z7687 u64 64) u88 88),Z3193,Z3193⟩⟩,⟨⟨(R u22 Z1098 22),(R (R Z5117 u14 14) u78 78),(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨Z1884,Z6358,Z1884,Z1884⟩,⟨Z2671,(R Z7255 u92 92),Z2671,Z2671⟩,⟨Z3359,(R Z7796 u64 64),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3472,(R Z7847 u64 64),(R u65 Z24 65)⟩,⟨Z1151,(R (R Z5148 u14 14) u78 78),Z1151,Z1151⟩,⟨Z1962,Z6438,Z1962,Z1962⟩,⟨(R u113 Z2725 113),Z7415,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3735,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1321,Z5339,Z1321,Z1321⟩,⟨(R u72 Z2088 72),(R Z6781 u88 88),(R u72 Z2088 72),(R u72 Z2088 72)⟩,⟨Z2867,Z7513,Z2867,Z2867⟩⟩,⟨⟨(R u76 Z500 76),(R (R Z4151 u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R u22 Z1530 22),(R Z5724 u93 93),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2301 45),Z6935,(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R Z3047 u91 91),(R (R Z7633 u88 88) u92 92),(R Z3047 u91 91),(R Z3047 u91 91)⟩⟩,⟨⟨(R Z985 u81 81),Z4716,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1754,(R Z6064 u92 92),Z1754,Z1754⟩,⟨(R u113 Z2549 113),(R Z7035 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨(R Z3235 u64 64),(R Z7732 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3572,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1185,(R (R Z5164 u14 14) u78 78),Z1185,Z1185⟩,⟨Z1986,(R Z6486 u88 88),Z1986,Z1986⟩,⟨Z2777,(R Z7432 u88 88),Z2777,Z2777⟩⟩,⟨⟨Z300,Z3799,Z300,Z300⟩,⟨Z1352,Z5389,Z1352,Z1352⟩,⟨Z2197,Z6811,Z2197,Z2197⟩,⟨(R u49 Z2902 49),Z7552,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R (R u76 Z614 76) u80 80) u92 92),Z4248,(R (R (R u76 Z614 76) u80 80) u92 92),(R (R (R u76 Z614 76) u80 80) u92 92)⟩,⟨Z1576,Z5766,Z1576,Z1576⟩,⟨(R u109 Z2322 109),Z6962,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3101 u92 92),(R Z7652 u88 88),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z1002,(R (R Z5071 u14 14) u78 78),Z1002,Z1002⟩,⟨(R u107 Z1818 107),Z6198,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2605 113),Z7189,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3291,(R Z7760 u92 92),Z3291,Z3291⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3616,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨(R u22 Z1205 22),(R (R Z5180 u14 14) u78 78),(R u22 Z1205 22),(R u22 Z1205 22)⟩,⟨Z2017,(R Z6552 u92 92),Z2017,Z2017⟩,⟨Z2818,Z7454,Z2818,Z2818⟩⟩,⟨⟨Z342,Z3847,Z342,Z342⟩,⟨(R u27 Z1383 27),(R Z5534 u93 93),(R u27 Z1383 27),(R u27 Z1383 27)⟩,⟨(R u43 Z2225 43),(R (R Z6847 u64 64) u92 92),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2971,Z7584,Z2971,Z2971⟩⟩,⟨⟨Z764,(R Z4516 u93 93),Z764,Z764⟩,⟨Z1592,Z5815,Z1592,Z1592⟩,⟨(R u109 Z2363 109),(R Z6978 u88 88),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3158,(R Z7673 u88 88),Z3158,Z3158⟩⟩,⟨⟨(R (R Z1040 u88 88) u92 92),(R (R (R Z5104 u14 14) u78 78) u93 93),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1860,Z6326,Z1860,Z1860⟩,⟨Z2659,(R Z7229 u88 88),Z2659,Z2659⟩,⟨Z3320,(R Z7781 u64 64),Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u72 Z173 72),Z3682,(R u72 Z173 72),(R u72 Z173 72)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5224 u93 93),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2054,Z6658,Z2054,Z2054⟩,⟨Z2839,Z7484,Z2839,Z2839⟩⟩,⟨⟨(R u1 Z414 1),Z3876,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1473,Z5586,Z1473,Z1473⟩,⟨Z2242,(R Z6873 u64 64),Z2242,Z2242⟩,⟨Z2992,(R Z7604 u64 64),Z2992,Z2992⟩⟩,⟨⟨Z923,Z4624,Z923,Z923⟩,⟨Z1636,(R Z5984 u88 88),Z1636,Z1636⟩,⟨(R u113 Z2511 113),Z7004,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3198,(R Z7693 u92 92),Z3198,Z3198⟩⟩,⟨⟨(R u22 Z1102 22),(R (R Z5121 u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1888,Z6374,Z1888,Z1888⟩,⟨Z2675,Z7283,Z2675,Z2675⟩,⟨Z3382,(R Z7816 u64 64),Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3500,(R Z7852 u64 64),(R u65 Z30 65)⟩,⟨Z1156,(R (R (R Z5152 u14 14) u78 78) u112 112),Z1156,Z1156⟩,⟨Z1967,(R (R Z6454 u88 88) u92 92),Z1967,Z1967⟩,⟨(R u22 Z2747 22),Z7420,(R u22 Z2747 22),(R u22 Z2747 22)⟩⟩,⟨⟨(R u65 Z231 65),Z3759,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1325,Z5349,Z1325,Z1325⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6787,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2872,(R Z7527 u92 92),Z2872,Z2872⟩⟩,⟨⟨Z512,(R (R Z4164 u14 14) u78 78),Z512,Z512⟩,⟨(R Z1542 u14 14),(R (R Z5743 u93 93) u112 112),(R Z1542 u14 14),(R Z1542 u14 14)⟩,⟨(R u45 Z2309 45),Z6939,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3074 u64 64),(R Z7639 u88 88),(R Z3074 u64 64),(R Z3074 u64 64)⟩⟩,⟨⟨Z990,(R (R Z5057 u14 14) u78 78),Z990,Z990⟩,⟨Z1769,Z6086,Z1769,Z1769⟩,⟨(R u113 Z2553 113),Z7098,(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3239,(R Z7736 u92 92),Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3579,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1189,(R (R Z5168 u14 14) u78 78),Z1189,Z1189⟩,⟨Z1990,(R Z6494 u92 92),Z1990,Z1990⟩,⟨(R Z2784 u86 86),Z7436,(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩,⟨⟨(R Z325 u8 8),Z3820,(R Z325 u8 8),(R Z325 u8 8)⟩,⟨(R Z1356 u92 92),Z5397,(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2203,(R Z6817 u64 64),Z2203,Z2203⟩,⟨(R u113 Z2934 113),(R (R Z7568 u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z618,Z4372,Z618,Z618⟩,⟨Z1580,Z5771,Z1580,Z1580⟩,⟨(R u109 Z2326 109),Z6966,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3105,(R Z7656 u88 88),Z3105,Z3105⟩⟩,⟨⟨Z1006,(R (R (R Z5077 u14 14) u78 78) u93 93),Z1006,Z1006⟩,⟨(R u107 Z1830 107),Z6298,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2616 113),Z7193,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3297,(R (R Z7765 u64 64) u92 92),Z3297,Z3297⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3620,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R u22 Z1212 22),(R (R (R Z5184 u14 14) u78 78) u112 112),(R u22 Z1212 22),(R u22 Z1212 22)⟩,⟨Z2032,Z6570,Z2032,Z2032⟩,⟨Z2823,Z7459,Z2823,Z2823⟩⟩,⟨⟨Z346,Z3858,Z346,Z346⟩,⟨(R u27 Z1415 27),(R Z5538 u93 93),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u107 Z2229 107),Z6851,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z2978,(R Z7589 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R Z775 u80 80),(R Z4548 u93 93),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1618,(R Z5828 u112 112),Z1618,Z1618⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6982 u92 92),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3181 u64 64),(R Z7678 u88 88),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨Z1084,(R (R Z5108 u14 14) u78 78),Z1084,Z1084⟩,⟨Z1870,Z6336,Z1870,Z1870⟩,⟨Z2663,(R Z7236 u88 88),Z2663,Z2663⟩,⟨Z3326,(R Z7786 u64 64),Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z178 72) 76),Z3688,(R u76 (R u72 Z178 72) 76),(R u76 (R u72 Z178 72) 76)⟩,⟨Z1309,(R Z5267 u93 93),Z1309,Z1309⟩,⟨Z2061,Z6694,Z2061,Z2061⟩,⟨Z2844,(R Z7489 u88 88),Z2844,Z2844⟩⟩,⟨⟨(R u65 Z443 65),Z3881,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1488,Z5618,Z1488,Z1488⟩,⟨(R u43 Z2247 43),(R Z6889 u88 88),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2996,Z7613,Z2996,Z2996⟩⟩,⟨⟨(R (R Z932 u81 81) u86 86),Z4640,(R (R Z932 u81 81) u86 86),(R (R Z932 u81 81) u86 86)⟩,⟨(R Z1647 u64 64),Z6006,(R Z1647 u64 64),(R Z1647 u64 64)⟩,⟨(R u113 Z2516 113),(R Z7008 u64 64),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3202,Z7701,Z3202,Z3202⟩⟩,⟨⟨(R u22 Z1106 22),(R (R Z5125 u14 14) u78 78),(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨(R u45 Z1905 45),(R Z6397 u64 64),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2679,(R Z7289 u64 64),Z2679,Z2679⟩,⟨Z3405,(R Z7829 u64 64),Z3405,Z3405⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3536,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1161,(R (R Z5156 u14 14) u78 78),Z1161,Z1161⟩,⟨Z1975,(R Z6460 u88 88),Z1975,Z1975⟩,⟨(R u22 Z2754 22),(R (R Z7424 u88 88) u92 92),(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨(R u65 Z239 65),Z3763,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1338,(R Z5372 u93 93),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6794 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2880,Z7532,Z2880,Z2880⟩⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R Z4180 u14 14) u78 78),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5752 u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u109 Z2313 109),Z6944,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3079,(R (R Z7643 u88 88) u92 92),Z3079,Z3079⟩⟩,⟨⟨Z994,(R (R Z5063 u14 14) u78 78),Z994,Z994⟩,⟨Z1778,Z6118,Z1778,Z1778⟩,⟨(R u113 Z2557 113),(R Z7114 u88 88),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3246,(R (R Z7740 u64 64) u92 92),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1193,(R (R Z5172 u14 14) u78 78),Z1193,Z1193⟩,⟨Z1994,Z6518,Z1994,Z1994⟩,⟨Z2795,(R Z7444 u92 92),Z2795,Z2795⟩⟩,⟨⟨(R u72 Z331 72),Z3827,(R u72 Z331 72),(R u72 Z331 72)⟩,⟨(R u27 Z1361 27),Z5405,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u43 Z2210 43),(R Z6823 u88 88),(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2952,(R Z7572 u88 88),Z2952,Z2952⟩⟩,⟨⟨(R u109 Z659 109),Z4408,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u27 Z1584 27),Z5787,(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2330 45),(R Z6970 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u45 Z3119 45),(R Z7661 u88 88),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨Z1018,(R (R Z5081 u14 14) u78 78),Z1018,Z1018⟩,⟨Z1843,Z6306,Z1843,Z1843⟩,⟨Z2645,(R Z7215 u88 88),Z2645,Z2645⟩,⟨Z3305,Z7771,Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3641,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R Z1226 u8 8),(R (R Z5188 u14 14) u78 78),(R Z1226 u8 8),(R Z1226 u8 8)⟩,⟨Z2044,Z6586,Z2044,Z2044⟩,⟨Z2830,Z7468,Z2830,Z2830⟩⟩,⟨⟨(R u72 Z386 72),Z3862,(R u72 Z386 72),(R u72 Z386 72)⟩,⟨(R u27 Z1422 27),(R Z5546 u112 112),(R u27 Z1422 27),(R u27 Z1422 27)⟩,⟨(R u107 Z2234 107),(R Z6855 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2984,(R (R Z7596 u64 64) u92 92),Z2984,Z2984⟩⟩,⟨⟨(R u16 (R (R (R Z803 u8 8) u12 12) u14 14) 16),Z4588,(R u16 (R (R (R Z803 u8 8) u12 12) u14 14) 16),(R u16 (R (R (R Z803 u8 8) u12 12) u14 14) 16)⟩,⟨(R Z1622 u93 93),Z5861,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6992 u92 92),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3186,(R Z7682 u88 88),Z3186,Z3186⟩⟩,⟨⟨(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R Z5112 u14 14) u78 78),(R (R (R Z1093 u81 81) u86 86) u93 93),(R (R (R Z1093 u81 81) u86 86) u93 93)⟩,⟨Z1877,(R Z6348 u64 64),Z1877,Z1877⟩,⟨Z2667,Z7244,Z2667,Z2667⟩,⟨Z3352,Z7791,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u76 Z182 76),Z3710,(R u76 Z182 76),(R u76 Z182 76)⟩,⟨Z1313,Z5271,Z1313,Z1313⟩,⟨(R Z2074 u8 8),(R Z6719 u88 88),(R Z2074 u8 8),(R Z2074 u8 8)⟩,⟨Z2852,(R (R Z7502 u88 88) u92 92),Z2852,Z2852⟩⟩,⟨⟨Z459,Z3885,Z459,Z459⟩,⟨Z1492,Z5640,Z1492,Z1492⟩,⟨(R u107 Z2271 107),Z6906,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u43 Z3005 43),(R Z7622 u64 64),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u27 Z941 27),Z4680,(R u27 Z941 27),(R u27 Z941 27)⟩,⟨(R (R (R Z1676 u80 80) u88 88) u92 92),Z6034,(R (R (R Z1676 u80 80) u88 88) u92 92),(R (R (R Z1676 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2523 49),(R Z7021 u64 64),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3206,Z7709,Z3206,Z3206⟩⟩,⟨⟨(R u22 Z1110 22),(R (R (R Z5140 u14 14) u78 78) u93 93),(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨(R u109 Z1931 109),Z6406,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2694 49),Z7402,(R u49 Z2694 49),(R u49 Z2694 49)⟩,⟨Z3418,Z7834,Z3418,Z3418⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3465,Z7843,(R u65 Z20 65)⟩,⟨(R u22 Z1115 22),(R (R (R Z5145 u14 14) u78 78) u93 93),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1955,Z6426,Z1955,Z1955⟩,⟨(R u113 Z2718 113),Z7412,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z194,Z3721,Z194,Z194⟩,⟨Z1318,Z5333,Z1318,Z1318⟩,⟨(R u72 Z2082 72),Z6758,(R u72 Z2082 72),(R u72 Z2082 72)⟩,⟨(R Z2864 u64 64),(R Z7508 u88 88),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨(R u76 Z489 76),(R (R Z4140 u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨(R u22 Z1524 22),(R Z5714 u93 93),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u45 Z2298 45),(R Z6916 u64 64),(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u107 Z3033 107),(R Z7629 u64 64),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z981,(R Z4704 u112 112),Z981,Z981⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z6054 u88 88),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2528 49),Z7031,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3211,Z7727,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3547,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1169,(R (R Z5161 u14 14) u78 78),Z1169,Z1169⟩,⟨Z1983,(R Z6478 u88 88),Z1983,Z1983⟩,⟨Z2771,(R Z7429 u88 88),Z2771,Z2771⟩⟩,⟨⟨(R u72 Z277 72),Z3793,(R u72 Z277 72),(R u72 Z277 72)⟩,⟨Z1343,Z5381,Z1343,Z1343⟩,⟨Z2177,(R Z6806 u88 88),Z2177,Z2177⟩,⟨(R Z2890 u88 88),(R Z7538 u64 64),(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u76 Z606 76),Z4232,(R u76 Z606 76),(R u76 Z606 76)⟩,⟨(R u27 Z1573 27),Z5757,(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2319 109),(R Z6959 u88 88),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3095,(R (R Z7649 u88 88) u92 92),Z3095,Z3095⟩⟩,⟨⟨Z999,(R (R (R Z5068 u14 14) u78 78) u112 112),Z999,Z999⟩,⟨Z1784,Z6178,Z1784,Z1784⟩,⟨(R u113 Z2602 113),Z7141,(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3261,(R (R Z7753 u64 64) u92 92),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3613,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1199 u88 88),(R (R Z5177 u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2009,(R Z6540 u92 92),Z2009,Z2009⟩,⟨Z2810,(R Z7451 u92 92),Z2810,Z2810⟩⟩,⟨⟨(R u72 Z336 72),Z3842,(R u72 Z336 72),(R u72 Z336 72)⟩,⟨(R u27 Z1371 27),(R Z5510 u93 93),(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u43 Z2222 43),(R Z6839 u92 92),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2965,(R (R Z7577 u64 64) u88 88),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z732 16),Z4460,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u27 Z1589 27),Z5798,(R u27 Z1589 27),(R u27 Z1589 27)⟩,⟨(R u45 Z2337 45),(R Z6975 u88 88),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3143 109),(R Z7668 u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R Z1037 u88 88) u92 92),(R (R Z5086 u14 14) u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1856,Z6318,Z1856,Z1856⟩,⟨Z2651,Z7225,Z2651,Z2651⟩,⟨(R Z3315 u112 112),Z7777,(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3671,(R (R Z166 u8 8) u12 12),(R (R Z166 u8 8) u12 12)⟩,⟨(R (R (R Z1301 u81 81) u91 91) u93 93),Z5198,(R (R (R Z1301 u81 81) u91 91) u93 93),(R (R (R Z1301 u81 81) u91 91) u93 93)⟩,⟨Z2050,(R Z6600 u64 64),Z2050,Z2050⟩,⟨Z2836,Z7475,Z2836,Z2836⟩⟩,⟨⟨(R (R (R u72 Z403 72) u80 80) u88 88),Z3873,(R (R (R u72 Z403 72) u80 80) u88 88),(R (R (R u72 Z403 72) u80 80) u88 88)⟩,⟨(R Z1439 u12 12),(R Z5577 u112 112),(R Z1439 u12 12),(R Z1439 u12 12)⟩,⟨(R u107 Z2239 107),Z6870,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z2989,Z7601,Z2989,Z2989⟩⟩,⟨⟨Z883,Z4612,Z883,Z883⟩,⟨Z1630,Z5970,Z1630,Z1630⟩,⟨(R u113 Z2507 113),Z7001,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3195,(R Z7688 u92 92),Z3195,Z3195⟩⟩,⟨⟨(R u22 Z1099 22),(R (R Z5118 u14 14) u78 78),(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨Z1885,(R Z6362 u92 92),Z1885,Z1885⟩,⟨Z2672,(R (R Z7256 u64 64) u92 92),Z2672,Z2672⟩,⟨Z3372,(R Z7807 u64 64),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z7848 u64 64),(R u65 Z25 65)⟩,⟨Z1152,(R (R Z5149 u14 14) u78 78),Z1152,Z1152⟩,⟨Z1964,Z6442,Z1964,Z1964⟩,⟨(R u113 Z2726 113),Z7417,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3739,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1322,Z5343,Z1322,Z1322⟩,⟨(R u72 Z2091 72),(R Z6783 u92 92),(R u72 Z2091 72),(R u72 Z2091 72)⟩,⟨Z2868,(R Z7522 u92 92),Z2868,Z2868⟩⟩,⟨⟨(R u76 Z501 76),(R (R Z4152 u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨Z1532,(R Z5731 u93 93),Z1532,Z1532⟩,⟨(R u45 Z2306 45),(R Z6936 u92 92),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨Z3052,(R Z7634 u88 88),Z3052,Z3052⟩⟩,⟨⟨(R (R Z986 u81 81) u91 91),Z4720,(R (R Z986 u81 81) u91 91),(R (R Z986 u81 81) u91 91)⟩,⟨Z1755,Z6066,Z1755,Z1755⟩,⟨(R u113 Z2550 113),(R Z7036 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨(R Z3236 u64 64),(R Z7733 u92 92),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3574,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1186,(R (R Z5165 u14 14) u78 78),Z1186,Z1186⟩,⟨Z1987,(R (R Z6489 u64 64) u88 88),Z1987,Z1987⟩,⟨Z2781,(R (R Z7433 u64 64) u88 88),Z2781,Z2781⟩⟩,⟨⟨Z320,Z3800,Z320,Z320⟩,⟨Z1353,Z5390,Z1353,Z1353⟩,⟨Z2200,Z6812,Z2200,Z2200⟩,⟨(R u113 Z2921 113),Z7557,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R (R u76 Z615 76) u92 92),Z4300,(R (R u76 Z615 76) u92 92),(R (R u76 Z615 76) u92 92)⟩,⟨(R u27 Z1577 27),Z5768,(R u27 Z1577 27),(R u27 Z1577 27)⟩,⟨(R u109 Z2323 109),Z6963,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3102 u92 92),(R Z7653 u88 88),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z1003,(R (R Z5072 u14 14) u78 78),Z1003,Z1003⟩,⟨(R u107 Z1819 107),Z6218,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2612 113),(R Z7190 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩,⟨Z3292,(R (R Z7762 u64 64) u92 92),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3617,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1206,(R (R Z5181 u14 14) u78 78),Z1206,Z1206⟩,⟨Z2018,(R Z6554 u92 92),Z2018,Z2018⟩,⟨Z2820,Z7455,Z2820,Z2820⟩⟩,⟨⟨Z343,Z3848,Z343,Z343⟩,⟨(R u27 Z1385 27),(R Z5535 u93 93),(R u27 Z1385 27),(R u27 Z1385 27)⟩,⟨(R u107 Z2226 107),Z6848,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z2973,Z7586,Z2973,Z2973⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4536 u93 93) u112 112),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1606,Z5816,Z1606,Z1606⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z6979 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3176,(R Z7674 u88 88),Z3176,Z3176⟩⟩,⟨⟨(R (R Z1041 u88 88) u92 92),(R (R Z5105 u14 14) u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1862,Z6330,Z1862,Z1862⟩,⟨Z2660,(R Z7233 u88 88),Z2660,Z2660⟩,⟨Z3322,Z7782,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u72 Z174 72),Z3683,(R u72 Z174 72),(R u72 Z174 72)⟩,⟨(R (R (R Z1306 u81 81) u91 91) u93 93),Z5225,(R (R (R Z1306 u81 81) u91 91) u93 93),(R (R (R Z1306 u81 81) u91 91) u93 93)⟩,⟨Z2055,Z6674,Z2055,Z2055⟩,⟨Z2840,(R Z7485 u64 64),Z2840,Z2840⟩⟩,⟨⟨Z429,Z3878,Z429,Z429⟩,⟨Z1480,(R Z5602 u93 93),Z1480,Z1480⟩,⟨(R u43 Z2243 43),(R Z6880 u64 64),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨Z2993,Z7607,Z2993,Z2993⟩⟩,⟨⟨Z924,Z4628,Z924,Z924⟩,⟨(R u16 Z1637 16),(R Z5990 u92 92),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2512 113),Z7005,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3199,(R Z7695 u92 92),Z3199,Z3199⟩⟩,⟨⟨(R u22 Z1103 22),(R (R (R Z5122 u14 14) u78 78) u112 112),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1889,Z6384,Z1889,Z1889⟩,⟨Z2676,Z7284,Z2676,Z2676⟩,⟨Z3385,Z7818,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3501,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1158,(R (R Z5153 u14 14) u78 78),Z1158,Z1158⟩,⟨Z1969,(R (R Z6456 u88 88) u92 92),Z1969,Z1969⟩,⟨Z2748,Z7421,Z2748,Z2748⟩⟩,⟨⟨(R u65 Z232 65),Z3760,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1326,Z5351,Z1326,Z1326⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6788,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2874,(R Z7529 u92 92),Z2874,Z2874⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R (R Z4168 u14 14) u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨Z1558,(R (R Z5745 u93 93) u112 112),Z1558,Z1558⟩,⟨(R u45 Z2310 45),Z6940,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R Z3075 u64 64),(R Z7640 u88 88),(R Z3075 u64 64),(R Z3075 u64 64)⟩⟩,⟨⟨Z991,(R (R Z5059 u14 14) u78 78),Z991,Z991⟩,⟨Z1770,Z6094,Z1770,Z1770⟩,⟨(R u113 Z2554 113),(R Z7106 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3241,(R Z7737 u92 92),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3585,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1190,(R (R Z5169 u14 14) u78 78),Z1190,Z1190⟩,⟨Z1991,Z6498,Z1991,Z1991⟩,⟨(R Z2785 u86 86),Z7440,(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨(R u72 Z328 72),Z3823,(R u72 Z328 72),(R u72 Z328 72)⟩,⟨(R Z1357 u92 92),Z5399,(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2204,(R (R Z6819 u88 88) u92 92),Z2204,Z2204⟩,⟨(R u113 Z2937 113),(R Z7569 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u45 Z634 45),(R Z4380 u93 93),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,(R Z5774 u112 112),Z1581,Z1581⟩,⟨(R u109 Z2327 109),Z6967,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u45 Z3108 45),(R Z7657 u88 88),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1007,(R (R Z5078 u14 14) u78 78),Z1007,Z1007⟩,⟨Z1833,Z6300,Z1833,Z1833⟩,⟨(R u113 Z2617 113),Z7198,(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3299,(R (R Z7768 u64 64) u92 92),Z3299,Z3299⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3633,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1214 22),(R (R (R Z5185 u14 14) u78 78) u112 112),(R u22 Z1214 22),(R u22 Z1214 22)⟩,⟨Z2038,Z6574,Z2038,Z2038⟩,⟨Z2827,(R Z7460 u64 64),Z2827,Z2827⟩⟩,⟨⟨Z352,Z3859,Z352,Z352⟩,⟨(R u27 Z1417 27),(R Z5539 u93 93),(R u27 Z1417 27),(R u27 Z1417 27)⟩,⟨(R u107 Z2230 107),Z6852,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z2979,(R Z7591 u92 92),Z2979,Z2979⟩⟩,⟨⟨Z776,(R Z4552 u93 93),Z776,Z776⟩,⟨(R (R Z1619 u91 91) u93 93),Z5836,(R (R Z1619 u91 91) u93 93),(R (R Z1619 u91 91) u93 93)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6988,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨(R Z3182 u64 64),(R Z7679 u88 88),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R Z5109 u14 14) u78 78),(R (R (R Z1089 u81 81) u86 86) u93 93),(R (R (R Z1089 u81 81) u86 86) u93 93)⟩,⟨Z1873,Z6338,Z1873,Z1873⟩,⟨Z2664,(R (R Z7237 u64 64) u88 88),Z2664,Z2664⟩,⟨Z3328,Z7787,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u72 Z179 72),Z3694,(R u72 Z179 72),(R u72 Z179 72)⟩,⟨Z1310,Z5268,Z1310,Z1310⟩,⟨Z2063,(R Z6700 u64 64),Z2063,Z2063⟩,⟨Z2846,Z7492,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z446 65),Z3882,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1489,Z5621,Z1489,Z1489⟩,⟨(R u43 Z2248 43),Z6902,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨Z2997,(R Z7617 u64 64),Z2997,Z2997⟩⟩,⟨⟨(R Z933 u81 81),Z4644,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1655,Z6008,Z1655,Z1655⟩,⟨(R u113 Z2518 113),Z7012,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3203,Z7703,Z3203,Z3203⟩⟩,⟨⟨(R u22 Z1107 22),(R (R Z5126 u14 14) u78 78),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨(R u109 Z1918 109),(R Z6398 u64 64),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2680,(R Z7292 u64 64),Z2680,Z2680⟩,⟨Z3413,(R Z7831 u64 64),Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3540,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1162,(R (R Z5157 u14 14) u78 78),Z1162,Z1162⟩,⟨Z1976,(R Z6464 u88 88),Z1976,Z1976⟩,⟨Z2755,(R Z7425 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z244,Z3764,Z244,Z244⟩,⟨Z1339,(R Z5377 u112 112),Z1339,Z1339⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z6796 u92 92),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2883,Z7533,Z2883,Z2883⟩⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R Z4184 u14 14) u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),Z5753,(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨(R u109 Z2314 109),(R Z6945 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3080,(R (R Z7644 u88 88) u92 92),Z3080,Z3080⟩⟩,⟨⟨Z995,(R (R Z5064 u14 14) u78 78),Z995,Z995⟩,⟨Z1779,Z6134,Z1779,Z1779⟩,⟨(R u113 Z2558 113),(R Z7131 u92 92),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3252,(R Z7741 u92 92),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R Z1195 u88 88),(R (R (R Z5173 u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1995,Z6520,Z1995,Z1995⟩,⟨Z2796,(R Z7445 u92 92),Z2796,Z2796⟩⟩,⟨⟨(R u72 Z332 72),Z3828,(R u72 Z332 72),(R u72 Z332 72)⟩,⟨(R u27 Z1362 27),(R Z5410 u112 112),(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u43 Z2212 43),(R Z6824 u88 88),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2958,(R Z7573 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4420,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u27 Z1585 27),Z5789,(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2331 45),(R Z6971 u88 88),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u45 Z3121 45),(R Z7662 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z1019,(R (R Z5082 u14 14) u78 78),Z1019,Z1019⟩,⟨Z1849,(R Z6310 u92 92),Z1849,Z1849⟩,⟨Z2646,Z7216,Z2646,Z2646⟩,⟨Z3308,Z7772,Z3308,Z3308⟩⟩⟩,⟨⟨⟨Z139,Z3652,Z139,Z139⟩,⟨Z1254,(R (R Z5189 u14 14) u78 78),Z1254,Z1254⟩,⟨Z2046,Z6588,Z2046,Z2046⟩,⟨Z2831,Z7469,Z2831,Z2831⟩⟩,⟨⟨(R u72 Z392 72),Z3863,(R u72 Z392 72),(R u72 Z392 72)⟩,⟨Z1424,Z5547,Z1424,Z1424⟩,⟨(R u107 Z2235 107),Z6857,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2985,Z7597,Z2985,Z2985⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R Z1623 u91 91),Z5862,(R Z1623 u91 91),(R Z1623 u91 91)⟩,⟨(R Z2456 u64 64),(R Z6993 u92 92),(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3188,(R Z7683 u88 88),Z3188,Z3188⟩⟩,⟨⟨(R (R Z1094 u81 81) u93 93),(R (R Z5113 u14 14) u78 78),(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨Z1879,Z6350,Z1879,Z1879⟩,⟨Z2668,Z7246,Z2668,Z2668⟩,⟨Z3353,Z7792,Z3353,Z3353⟩⟩⟩,⟨⟨⟨(R u76 (R u72 Z184 72) 76),Z3713,(R u76 (R u72 Z184 72) 76),(R u76 (R u72 Z184 72) 76)⟩,⟨Z1314,(R Z5272 u112 112),Z1314,Z1314⟩,⟨Z2076,Z6722,Z2076,Z2076⟩,⟨Z2853,(R Z7503 u88 88),Z2853,Z2853⟩⟩,⟨⟨(R (R Z480 u12 12) u14 14),Z3886,(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1519,(R Z5644 u112 112),Z1519,Z1519⟩,⟨(R u107 (R u76 Z2272 76) 107),(R Z6907 u92 92),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,⟨(R u43 (R u27 Z3009 27) 43),Z7623,(R u43 (R u27 Z3009 27) 43),(R u43 (R u27 Z3009 27) 43)⟩⟩,⟨⟨Z959,Z4684,Z959,Z959⟩,⟨(R (R (R Z1677 u80 80) u88 88) u92 92),Z6042,(R (R (R Z1677 u80 80) u88 88) u92 92),(R (R (R Z1677 u80 80) u88 88) u92 92)⟩,⟨(R u49 Z2524 49),Z7023,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3207,Z7710,Z3207,Z3207⟩⟩,⟨⟨(R u22 Z1111 22),(R (R (R Z5141 u14 14) u78 78) u93 93),(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1939,(R Z6410 u92 92),Z1939,Z1939⟩,⟨(R u113 Z2708 113),Z7405,(R u113 Z2708 113),(R u113 Z2708 113)⟩,⟨Z3460,(R Z7836 u64 64),Z3460,Z3460⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37494 ok37494)
