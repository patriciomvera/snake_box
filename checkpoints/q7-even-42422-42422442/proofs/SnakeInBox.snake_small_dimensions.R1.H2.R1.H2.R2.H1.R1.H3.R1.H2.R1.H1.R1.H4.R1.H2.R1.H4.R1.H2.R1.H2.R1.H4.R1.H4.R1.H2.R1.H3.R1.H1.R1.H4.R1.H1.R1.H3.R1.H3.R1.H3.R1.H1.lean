import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1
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
private def s37553 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522833) (lf 8781397866791225835556) (lf 57349)) (node (lf 8486322021408760414342) (lf 107214597996598) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 9298086847040151207976) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7449927719) (lf 950352989393338382) (lf 7449927719) (lf 7449927719))) (node (node (lf 110511187370117) (lf 3227973) (lf 8781532987974186729532) (lf 110511187370117)) (node (lf 103915460059301) (lf 1144052852273938499) (lf 103915460059301) (lf 103915460059301)) (node (lf 8781650092566125297806) (lf 138550679928886) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 132507057823917) (lf 7010402333927667777544) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 14295408787) (lf 3449251) (lf 14295408787) (lf 14295408787)) (node (lf 1515577) (lf 7527136356769936703512) (lf 1515577) (lf 1515577)) (node (lf 974919) (lf 8855337975369133785142) (lf 974919) (lf 974919)) (node (lf 1990771) (lf 8707908112678497615880) (lf 1990771) (lf 1990771))) (node (node (lf 103364831690900) (lf 1144021518340046878) (lf 103364831690900) (lf 103364831690900)) (node (lf 4362592317) (lf 900806791725006878) (lf 4362592317) (lf 4362592317)) (node (lf 1843297) (lf 8855392024062220468288) (lf 1843297) (lf 1843297)) (node (lf 139105067245805) (lf 1153011674090078222) (lf 139105067245805) (lf 139105067245805)))) (node (node (node (lf 1597575) (lf 3178789) (lf 1153024869706203172) (lf 1597575)) (node (lf 3825541129) (lf 113262784528442) (lf 3825541129) (lf 3825541129)) (node (lf 7969930299079227113608) (lf 138550008840236) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257833) (lf 140752454975524) (lf 15638257833) (lf 15638257833))) (node (node (lf 11476787339) (lf 3457359) (lf 8560226103384309628990) (lf 11476787339)) (node (lf 12819161231) (lf 7084306412609045069848) (lf 12819161231) (lf 12819161231)) (node (lf 5436448841) (lf 131954281152576) (lf 5436448841) (lf 5436448841)) (node (lf 69826572574799) (lf 1098966279136378888) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 12282159251) (lf 107212584542232) (lf 12282159251) (lf 12282159251)) (node (lf 12953526441) (lf 8855364980474223640600) (lf 12953526441) (lf 12953526441)) (node (lf 5973385241) (lf 918839882200645690) (lf 5973385241) (lf 5973385241)) (node (lf 16443662549) (lf 101165807632396) (lf 16443662549) (lf 16443662549))) (node (node (lf 8191210140627843104910) (lf 11543273516) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 9445602264933595545760) (lf 9298059819944828796958) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 876645) (lf 9371873840927309676616) (lf 876645) (lf 876645)) (node (lf 14093884494345342271550) (lf 1153052356020912142) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10000343173) (lf 3211569) (lf 1153049059096592422) (lf 10000343173)) (node (lf 8560118005452542083208) (lf 1135014321366990912) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 44535388921925) (lf 1080958476085575724) (lf 44535388921925) (lf 44535388921925)) (node (lf 7181262891) (lf 950363986925699122) (lf 7181262891) (lf 7181262891))) (node (node (lf 10671480967) (lf 3490145) (lf 1153049061915164752) (lf 10671480967)) (node (lf 925737) (lf 8855211858086892765208) (lf 925737) (lf 925737)) (node (lf 132506252353741) (lf 116562057658446) (lf 132506252353741) (lf 132506252353741)) (node (lf 140203773485263) (lf 7231889363602151653384) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 101715631349911) (lf 918841536568459288) (lf 101715631349911) (lf 101715631349911)) (node (lf 11658900736126696767532) (lf 8855193846986918133790) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 761883) (lf 1144026463994478650) (lf 761883) (lf 761883)) (node (lf 16443449529) (lf 855777391849848844) (lf 16443449529) (lf 16443449529))) (node (node (lf 417827) (lf 1144021519279570988) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 116559507521576) (lf 117111747322053) (lf 117111747322053)) (node (lf 1925315) (lf 9371900865823608832078) (lf 1925315) (lf 1925315)) (node (lf 17249067233) (lf 936842191719497770) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 13355835527) (lf 3178813) (lf 1153035865762168882) (lf 13355835527)) (node (lf 33538124898341) (lf 954876383787122766) (lf 33538124898341) (lf 33538124898341)) (node (lf 114362968260804) (lf 8855392013067104190508) (lf 114362968260804) (lf 114362968260804)) (node (lf 62129722466349) (lf 1098994321514725456) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1204243) (lf 3162479) (lf 1204243) (lf 1204243)) (node (lf 65424767508519) (lf 7379517368183718068248) (lf 65424767508519) (lf 65424767508519)) (node (lf 102762089264516544363790356) (lf 900819985864540214) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 13577312605488510992464) (lf 7674692286165279014920) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 7969822190145161560200) (lf 10940039198) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 69823216705591) (lf 112160789856286) (lf 69823216705591) (lf 69823216705591)) (node (lf 2056347) (lf 7822320312737077985344) (lf 2056347) (lf 2056347)) (node (lf 16980599027) (lf 1062952873400696844) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026913085091496068) (lf 13691805772) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 5302181895) (lf 7379562412976084877352) (lf 5302181895) (lf 5302181895)) (node (lf 6778560549) (lf 936823494854443016) (lf 6778560549) (lf 6778560549)) (node (lf 3195139) (lf 1044939577892864062) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 548871) (lf 3293461) (lf 6936741473815424745508) (lf 548871)) (node (lf 22542605918217) (lf 918841538581725238) (lf 22542605918217) (lf 22542605918217)) (node (lf 110514274869385) (lf 9298167911833444024360) (lf 110514274869385) (lf 110514274869385)) (node (lf 16040911047) (lf 950363984912433172) (lf 16040911047) (lf 16040911047))) (node (node (lf 900803497552822404) (lf 3375433) (lf 8781587031169715273788) (lf 900803497552822404)) (node (lf 103365704237220) (lf 86871619387416) (lf 103365704237220) (lf 103365704237220)) (node (lf 44535523156041) (lf 13690830906) (lf 44535523156041) (lf 44535523156041)) (node (lf 139104127590605) (lf 738678308946083848) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 14295408773) (lf 3391869) (lf 14295408773) (lf 14295408773)) (node (lf 35737953443865) (lf 9298023787849274884120) (lf 35737953443865) (lf 35737953443865)) (node (lf 1777875) (lf 8265060179407863906358) (lf 1777875) (lf 1777875)) (node (lf 16846332147) (lf 1153055654153191432) (lf 16846332147) (lf 16846332147))) (node (node (lf 1302559) (lf 13087604776) (lf 1302559) (lf 1302559)) (node (lf 106115691421881) (lf 1134993975837933598) (lf 106115691421881) (lf 106115691421881)) (node (lf 1585320401457348696) (lf 9298167925027583557696) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 141304224653501) (lf 1153019370671587342) (lf 141304224653501) (lf 141304224653501)))) (node (node (node (lf 1335443) (lf 3309861) (lf 1153035864822644772) (lf 1335443)) (node (lf 92919941079177) (lf 131952334995514) (lf 92919941079177) (lf 92919941079177)) (node (lf 8560262142083443753096) (lf 7527091331768779194412) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638241449) (lf 950357389318963242) (lf 15638241449) (lf 15638241449))) (node (node (lf 909820593553129611) (lf 3359063) (lf 1153049060707205182) (lf 909820593553129611)) (node (lf 104465014505614) (lf 8264898033328603856920) (lf 104465014505614) (lf 104465014505614)) (node (lf 62128917192777) (lf 113263120072776) (lf 62128917192777) (lf 62128917192777)) (node (lf 13503521126143666995278) (lf 6936714436824497684488) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 6715326495144419672198) (lf 878288798956634136) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 34638710399027) (lf 9371900836136794882072) (lf 34638710399027) (lf 34638710399027)) (node (lf 15101272277) (lf 1080969471201902650) (lf 15101272277) (lf 15101272277)) (node (lf 16443547861) (lf 127554087092236) (lf 16443547861) (lf 16443547861))) (node (node (lf 12953329823) (lf 94568939208748) (lf 12953329823) (lf 12953329823)) (node (lf 1597507) (lf 8855446048566051340318) (lf 1597507) (lf 1597507)) (node (lf 876611) (lf 8855446071655795523656) (lf 876611) (lf 876611)) (node (lf 141304358887615) (lf 1153035863748902932) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 13221666949) (lf 3227955) (lf 7231970447087142141994) (lf 13221666949)) (node (lf 10994520700901422022666) (lf 927851487487967304) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 51132458639373) (lf 7600959372857044434988) (lf 51132458639373) (lf 51132458639373)) (node (lf 15906726059) (lf 950373883201585212) (lf 15906726059) (lf 15906726059))) (node (node (lf 927828394254614662) (lf 3195235) (lf 1153052360450097232) (lf 927828394254614662)) (node (lf 11289668611578869858322) (lf 10201022488) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 1080978823360118984) (lf 139651802185806) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17114718439) (lf 6936777487219280986120) (lf 17114718439) (lf 17114718439))) (node (node (lf 119307817394325) (lf 1008913529116033048) (lf 119307817394325) (lf 119307817394325)) (node (lf 139101174472877) (lf 774706001218994206) (lf 139101174472877) (lf 139101174472877)) (node (lf 1007691) (lf 1135020364117164090) (lf 1007691) (lf 1007691)) (node (lf 15638143161) (lf 1098971775351734284) (lf 15638143161) (lf 15638143161))) (node (node (lf 1466531) (lf 13087719478) (lf 1466531) (lf 1466531)) (node (lf 117111478853765) (lf 139649252048936) (lf 117111478853765) (lf 117111478853765)) (node (lf 1597603) (lf 9372081009808703979598) (lf 1597603) (lf 1597603)) (node (lf 141304358772929) (lf 855781796473192498) (lf 141304358772929) (lf 141304358772929)))) (node (node (node (lf 1122313) (lf 3211583) (lf 8707709980683172020280) (lf 1122313)) (node (lf 59927477723179) (lf 1135020368882270286) (lf 59927477723179) (lf 59927477723179)) (node (lf 1695823) (lf 9298167914032467279916) (lf 1695823) (lf 1695823)) (node (lf 110016824881924623630630956) (lf 140753327775852) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 10134659219) (lf 3342703) (lf 10134659219) (lf 10134659219)) (node (lf 105015777091763) (lf 8855256894083166552088) (lf 105015777091763) (lf 105015777091763)) (node (lf 1098997070630109380) (lf 1008906378532044854) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 132507192074449) (lf 7231979435594699227144) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3959644179) (lf 878301993499017246) (lf 3959644179) (lf 3959644179)) (node (lf 12953575607) (lf 131951999451166) (lf 12953575607) (lf 12953575607)) (node (lf 8389402717) (lf 9371846814931498893376) (lf 8389402717) (lf 8389402717)) (node (lf 1144052860663513322) (lf 1062953972912341004) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10847144912192706764834) (lf 14228676692) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503843527) (lf 8265006128515753967656) (lf 15503843527) (lf 15503843527)) (node (lf 15638241445) (lf 140746615840776) (lf 15638241445) (lf 15638241445)) (node (lf 3260675) (lf 1044949473497514064) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 1106053) (lf 3490073) (lf 8707664933691781955620) (lf 1106053)) (node (lf 7046766631) (lf 1008913531129298998) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035269) (lf 11543199788) (lf 128107132035269) (lf 128107132035269)) (node (lf 1908841) (lf 122608164274236) (lf 1908841) (lf 1908841))) (node (node (lf 900812294652502148) (lf 3244363) (lf 1153049060572987452) (lf 900812294652502148)) (node (lf 1062952877763674276) (lf 7379409281792660979736) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412361) (lf 16107044922) (lf 53331750412361) (lf 53331750412361)) (node (lf 9298240007368016167116) (lf 828750301493657608) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 3691192343) (lf 3539325) (lf 3691192343) (lf 3691192343)) (node (lf 11511056563710617518104) (lf 7822320290746845429784) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1728663) (lf 8855364996966898057270) (lf 1728663) (lf 1728663)) (node (lf 2007157) (lf 855761998686830604) (lf 2007157) (lf 2007157))) (node (node (lf 10551960982613777367054) (lf 900827139132686376) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 141300197744825) (lf 7600923336363444011038) (lf 141300197744825) (lf 141300197744825)) (node (lf 123709622460577) (lf 9372081002112122585152) (lf 123709622460577) (lf 123709622460577)) (node (lf 1153060609606910140) (lf 1153024868229808142) (lf 1153060609606910140) (lf 1153060609606910140)))) (node (node (node (lf 2483101701) (lf 3227943) (lf 8560118003799113007142) (lf 2483101701)) (node (lf 128104447402121) (lf 900827140743299136) (lf 128104447402121) (lf 128104447402121)) (node (lf 99740291179273090748661770) (lf 8855256905078282829868) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 132506789159081) (lf 950363986388828202) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797121270128132100) (lf 3391835) (lf 8781587035567761784900) (lf 9887797121270128132100)) (node (lf 130854635749518) (lf 94568200896536) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858317001) (lf 138551887888456) (lf 114912858317001) (lf 114912858317001)) (node (lf 140203907735787) (lf 1153011673687425032) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 10330573011789929414664) (lf 10939990040) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 34638576115755) (lf 9372026936926361485336) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272265) (lf 954873077803057210) (lf 15101272265) (lf 15101272265)) (node (lf 8523800679) (lf 765702099425329164) (lf 8523800679) (lf 8523800679))) (node (node (lf 12953329817) (lf 954857689941966892) (lf 12953329817) (lf 12953329817)) (node (lf 1630403) (lf 9372026940224896368670) (lf 1630403) (lf 1630403)) (node (lf 1990885) (lf 8265069198701746569292) (lf 1990885) (lf 1990885)) (node (lf 9445881521099197104318) (lf 936838893184614436) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 2617319431) (lf 3424567) (lf 8707718980185845383210) (lf 2617319431)) (node (lf 11611234443) (lf 1135017070347386952) (lf 11611234443) (lf 11611234443)) (node (lf 100344827885064449117683724) (lf 9371846803936382615596) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 16846250155) (lf 140752455172156) (lf 16846250155) (lf 16846250155))) (node (node (lf 122889) (lf 3211625) (lf 1153052362060709992) (lf 122889)) (node (lf 100067571941522) (lf 113259898847256) (lf 100067571941522) (lf 100067571941522)) (node (lf 696403) (lf 139652204838996) (lf 696403) (lf 696403)) (node (lf 1974385) (lf 6936804508817045258248) (lf 1974385) (lf 1974385))) (node (node (lf 101715631349897) (lf 1135014318682636312) (lf 101715631349897) (lf 101715631349897)) (node (lf 1564735) (lf 8264916051025648255006) (lf 1564735) (lf 1564735)) (node (lf 1827019) (lf 1144030862041055290) (lf 1827019) (lf 1827019)) (node (lf 134155989614776) (lf 846777889042399244) (lf 134155989614776) (lf 134155989614776))) (node (node (lf 88255274378863047984037892) (lf 1597498) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172896167502018) (lf 864783491727310888) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7852597349) (lf 9372026976508780085344) (lf 7852597349) (lf 7852597349)) (node (lf 141304224686305) (lf 936849888300892216) (lf 141304224686305) (lf 141304224686305)))) (node (node (node (lf 2751668233) (lf 3375425) (lf 8560226100085774745656) (lf 2751668233)) (node (lf 7315234853) (lf 1144030866671910996) (lf 7315234853) (lf 7315234853)) (node (lf 100949364644900102929432590) (lf 12214288438) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104396091627) (lf 765686706262343688) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 7748434236364146507923) (lf 3457393) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 105015777091735) (lf 900803493190123544) (lf 105015777091735) (lf 105015777091735)) (node (lf 729171) (lf 7527136373262611120182) (lf 729171) (lf 729171)) (node (lf 141303419347153) (lf 1153025967338799112) (lf 141303419347153) (lf 141303419347153))) (node (node (lf 1269899) (lf 918823944785068062) (lf 1269899) (lf 1269899)) (node (lf 17114341567) (lf 7084369466302363254814) (lf 17114341567) (lf 17114341567)) (node (lf 794719) (lf 9298077853035035983936) (lf 794719) (lf 794719)) (node (lf 14020088513050675347516) (lf 1044949469739221004) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 11342766215) (lf 16107044931) (lf 11342766215) (lf 11342766215)) (node (lf 1646665) (lf 7527172394363048755240) (lf 1646665) (lf 1646665)) (node (lf 16443547845) (lf 122606955347980) (lf 16443547845) (lf 16443547845)) (node (lf 3350935) (lf 1071984265401319528) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1597573) (lf 3440927) (lf 8781478931584518651940) (lf 1597573)) (node (lf 2751766537) (lf 105564055535674) (lf 2751766537) (lf 2751766537)) (node (lf 128106595131529) (lf 113261241024556) (lf 128106595131529) (lf 128106595131529)) (node (lf 108807456308923179341512744) (lf 17181696160) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 2885804043) (lf 3490125) (lf 1153052359107919932) (lf 2885804043)) (node (lf 16040419495) (lf 9297870665461944008728) (lf 16040419495) (lf 16040419495)) (node (lf 6510223439) (lf 112163071557696) (lf 6510223439) (lf 6510223439)) (node (lf 9298226494919463764140) (lf 936836692550746120) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 10671562903) (lf 3441023) (lf 10671562903) (lf 10671562903)) (node (lf 12953526455) (lf 8265060162915189489688) (lf 12953526455) (lf 12953526455)) (node (lf 999917878626533526) (lf 9298113876334496874550) (lf 999917878626533526) (lf 999917878626533526)) (node (lf 1675403390463279188) (lf 846758097832804364) (lf 1675403390463279188) (lf 1675403390463279188))) (node (node (lf 105014166282391) (lf 1135014319756378152) (lf 105014166282391) (lf 105014166282391)) (node (lf 141300197728417) (lf 9298023791147809767454) (lf 141300197728417) (lf 141300197728417)) (node (lf 1013431976446263456) (lf 9298077857433082495048) (lf 1013431976446263456) (lf 1013431976446263456)) (node (lf 69826975227967) (lf 1153029266276384782) (lf 69826975227967) (lf 69826975227967)))) (node (node (node (lf 4630618117) (lf 3244331) (lf 1153024869840420902) (lf 4630618117)) (node (lf 128105521160329) (lf 954870336271843392) (lf 128105521160329) (lf 128105521160329)) (node (lf 15772278987) (lf 918828887084318764) (lf 15772278987) (lf 15772278987)) (node (lf 7449976939) (lf 1062965521945559082) (lf 7449976939) (lf 7449976939))) (node (node (lf 5301854223) (lf 3375457) (lf 1153051260133146692) (lf 5301854223)) (node (lf 7583834157) (lf 7527046284777389129752) (lf 7583834157) (lf 7583834157)) (node (lf 132505178595529) (lf 123158993305676) (lf 132505178595529) (lf 132505178595529)) (node (lf 16175194343) (lf 8560036922513145774088) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520954929301) (lf 107212584730648) (lf 88520954929301) (lf 88520954929301)) (node (lf 35738222026797) (lf 756691602709479454) (lf 35738222026797) (lf 35738222026797)) (node (lf 14564270233) (lf 1144024264971190330) (lf 14564270233) (lf 14564270233)) (node (lf 17248985305) (lf 140748494503948) (lf 17248985305) (lf 17248985305))) (node (node (lf 1008911880453079192) (lf 1080958479508570156) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042054213) (lf 105564391079976) (lf 55531042054213) (lf 55531042054213)) (node (lf 1990887) (lf 9298239989218691383372) (lf 1990887) (lf 1990887)) (node (lf 141304359002353) (lf 140748629737510) (lf 141304359002353) (lf 141304359002353)))) (node (node (node (lf 11208302727) (lf 3277113) (lf 8560226092389193351210) (lf 11208302727)) (node (lf 3020251173) (lf 1080976073842098252) (lf 3020251173) (lf 3020251173)) (node (lf 130306155323595) (lf 9371864818334892130348) (lf 130306155323595) (lf 130306155323595)) (node (lf 68727060930667) (lf 140752455188542) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 5435924489) (lf 3195245) (lf 5435924489) (lf 5435924489)) (node (lf 1499191) (lf 138548666662936) (lf 1499191) (lf 1499191)) (node (lf 1728659) (lf 138554572243056) (lf 1728659) (lf 1728659)) (node (lf 7584211025) (lf 8707691939896383438856) (lf 7584211025) (lf 7584211025))) (node (node (lf 7969714099905612644488) (lf 878294296917508126) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 35738356211743) (lf 100066161770526) (lf 35738356211743) (lf 35738356211743)) (node (lf 2056403) (lf 1135039055815114810) (lf 2056403) (lf 2056403)) (node (lf 8389615731) (lf 855787287454646284) (lf 8389615731) (lf 8389615731))) (node (node (lf 125905692598437) (lf 13087801408) (lf 125905692598437) (lf 125905692598437)) (node (lf 8412670172895966150788) (lf 954855485616898088) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693637) (lf 1004393985495842824) (lf 7315693637) (lf 7315693637)) (node (lf 17248821441) (lf 1062952876890751036) (lf 17248821441) (lf 17248821441)))) (node (node (node (lf 92919001325703) (lf 3522881) (lf 8707718990081450033212) (lf 92919001325703)) (node (lf 33538124849165) (lf 1135039058432458864) (lf 33538124849165) (lf 33538124849165)) (node (lf 131405666967695) (lf 113261912113206) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104127639725) (lf 140746615259144) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 1243039678052057092) (lf 3228021) (lf 1243039678052057092) (lf 1243039678052057092)) (node (lf 855785096552530070) (lf 1080947480969297944) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 680007) (lf 8855301946572114755638) (lf 680007) (lf 680007)) (node (lf 1085498367919587536) (lf 8707800026287440527368) (lf 1085498367919587536) (lf 1085498367919587536))) (node (node (lf 12684894363) (lf 1008913529518686238) (lf 12684894363) (lf 12684894363)) (node (lf 140200551833759) (lf 7822239229252087496734) (lf 140200551833759) (lf 140200551833759)) (node (lf 1843423) (lf 8855365002464456196160) (lf 1843423) (lf 1843423)) (node (lf 14020088509751603462204) (lf 140753461166092) (lf 14020088509751603462204) (lf 14020088509751603462204))) (node (node (lf 12282290311) (lf 17046683683) (lf 12282290311) (lf 12282290311)) (node (lf 57729796874249) (lf 9371846801737359360040) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 127557509644300) (lf 1892455) (lf 1892455)) (node (lf 3260685) (lf 6789149506826970382372) (lf 3260685) (lf 3260685)))))) (node (node (node (node (node (lf 155653) (lf 3178773) (lf 1153012775078117412) (lf 155653)) (node (lf 1384489) (lf 864791194952532022) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 8855392010868080934952) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16040927463) (lf 1004417075643023374) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261111941) (lf 3260741) (lf 1153029269363392572) (lf 110512261111941)) (node (lf 130303739125925) (lf 1144052856904466556) (lf 130303739125925) (lf 130303739125925)) (node (lf 8781650092566125265038) (lf 139650191573046) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 139104396091597) (lf 7674485120582419595272) (lf 139104396091597) (lf 139104396091597))) (node (node (lf 10268876933) (lf 3187075) (lf 10268876933) (lf 10268876933)) (node (lf 35737953558569) (lf 7600923333064909127704) (lf 35737953558569) (lf 35737953558569)) (node (lf 581655) (lf 9298059833138968330294) (lf 581655) (lf 581655)) (node (lf 8255348851) (lf 1153049057083326472) (lf 8255348851) (lf 8255348851))) (node (node (lf 12617777306) (lf 11274616867) (lf 12617777306) (lf 12617777306)) (node (lf 4362592313) (lf 918821190502924318) (lf 4362592313) (lf 4362592313)) (node (lf 53332555800657) (lf 9298113881832055013440) (lf 53332555800657) (lf 53332555800657)) (node (lf 139105067180221) (lf 7010510423617259749390) (lf 139105067180221) (lf 139105067180221)))) (node (node (node (lf 1204363) (lf 3195173) (lf 8707718976887310499876) (lf 1204363)) (node (lf 7046897705) (lf 116559171977274) (lf 7046897705) (lf 7046897705)) (node (lf 8560226109437932765320) (lf 139649520484396) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 128108608430249) (lf 950352991003951142) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 13624270987) (lf 3539279) (lf 8707800055974254477374) (lf 13624270987)) (node (lf 16040583335) (lf 7379454317788934766616) (lf 16040583335) (lf 16040583335)) (node (lf 62128917192781) (lf 138551351017536) (lf 62128917192781) (lf 62128917192781)) (node (lf 69826438324303) (lf 140748226887688) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 10671546503) (lf 107212987195422) (lf 10671546503) (lf 10671546503)) (node (lf 12953526425) (lf 9298086838244058185752) (lf 12953526425) (lf 12953526425)) (node (lf 6510288969) (lf 927847081589604410) (lf 6510288969) (lf 6510288969)) (node (lf 139104664576213) (lf 103364830920716) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 8191210140627843072142) (lf 13087637548) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1153027620231151776) (lf 8265060166213724373022) (lf 1153027620231151776) (lf 1153027620231151776)) (node (lf 876647) (lf 8855392028460266979400) (lf 876647) (lf 876647)) (node (lf 115457101795695841518534718) (lf 1153055654555844622) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11074084997) (lf 3326257) (lf 8707664936990316838954) (lf 11074084997)) (node (lf 1044936279962468488) (lf 1144021520621748288) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 59928551710789) (lf 1135001672419328044) (lf 59928551710789) (lf 59928551710789)) (node (lf 16040960235) (lf 140751649783858) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3514795) (lf 8781713142954398154832) (lf 113810124955783)) (node (lf 925761) (lf 9297933715856727310360) (lf 925761) (lf 925761)) (node (lf 132506252353737) (lf 123159127523406) (lf 132506252353737) (lf 132506252353737)) (node (lf 17114718443) (lf 7674611221371986198536) (lf 17114718443) (lf 17114718443))) (node (node (lf 101715094462601) (lf 927831143637172248) (lf 101715094462601) (lf 101715094462601)) (node (lf 1423205656064114732) (lf 9371702681051725103134) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 680011) (lf 954876376337989690) (lf 680011) (lf 680011)) (node (lf 17248887001) (lf 882798990016725004) (lf 17248887001) (lf 17248887001))) (node (node (lf 1351843) (lf 12214255651) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 123156577386536) (lf 125907840344261) (lf 125907840344261)) (node (lf 1925283) (lf 8855446074954330406990) (lf 1925283) (lf 1925283)) (node (lf 17249067201) (lf 1062942981286101034) (lf 17249067201) (lf 17249067201)))) (node (node (node (lf 11208417415) (lf 3195197) (lf 1153049059901898802) (lf 11208417415)) (node (lf 24741897609229) (lf 1080977171206242382) (lf 24741897609229) (lf 24741897609229)) (node (lf 129756332400842) (lf 9298113870836938735660) (lf 129756332400842) (lf 129756332400842)) (node (lf 68726792429645) (lf 140752455336016) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 1543675923) (lf 3211631) (lf 1543675923) (lf 1543675923)) (node (lf 34638307680295) (lf 7527091320773662916632) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632852) (lf 918834384642457654) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 132507192107241) (lf 8560136001704948105224) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 1269787) (lf 10603749406) (lf 1269787) (lf 1269787)) (node (lf 69823216705567) (lf 113260301500446) (lf 69823216705567) (lf 69823216705567)) (node (lf 1126021966727823514) (lf 8265042170506912530496) (lf 1126021966727823514) (lf 1126021966727823514)) (node (lf 16980599019) (lf 1098981670956531724) (lf 16980599019) (lf 16980599019))) (node (node (lf 1026915284114751620) (lf 13825761358) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13893181639) (lf 7527136365566029725736) (lf 13893181639) (lf 13893181639)) (node (lf 15906709733) (lf 950373879711924232) (lf 15906709733) (lf 15906709733)) (node (lf 3219847) (lf 1062953976402378814) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155659) (lf 3375385) (lf 7010528450110397169700) (lf 155659)) (node (lf 57727112241189) (lf 927841589735833654) (lf 57727112241189) (lf 57727112241189)) (node (lf 114912455614601) (lf 9371954888128416448552) (lf 114912455614601) (lf 114912455614601)) (node (lf 16040911015) (lf 116009886548010) (lf 16040911015) (lf 16040911015))) (node (node (lf 900812293645844612) (lf 3408201) (lf 1153035866433257532) (lf 900812293645844612)) (node (lf 1062952877763674276) (lf 6715326495137909162008) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 53331750412365) (lf 13825065018) (lf 53331750412365) (lf 53331750412365)) (node (lf 139104127590573) (lf 747685508200841224) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 954846693886673028) (lf 3416479) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11511056563710617518104) (lf 9371810764144247308312) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 1777863) (lf 9298077847537477845046) (lf 1777863) (lf 1777863)) (node (lf 16443662515) (lf 87970459795468) (lf 16443662515) (lf 16443662515))) (node (node (lf 10551960965571011592206) (lf 878301994170105896) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 106115691421857) (lf 1144001175226892318) (lf 106115691421857) (lf 106115691421857)) (node (lf 1585320401457348688) (lf 9371954901322555981888) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 139104664527037) (lf 7010591488410552565774) (lf 139104664527037) (lf 139104664527037)))) (node (node (node (lf 1597587) (lf 3326245) (lf 1153049058962374692) (lf 1597587)) (node (lf 128104447402149) (lf 131954482479162) (lf 128104447402149) (lf 128104447402149)) (node (lf 1663051) (lf 7600878308063751618604) (lf 1663051) (lf 1663051)) (node (lf 128108474212521) (lf 950360687853895722) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 5167489035) (lf 3424599) (lf 1153051259730493502) (lf 5167489035)) (node (lf 130854635782310) (lf 8855193843688383250456) (lf 130854635782310) (lf 130854635782310)) (node (lf 6510223433) (lf 116561655005256) (lf 6510223433) (lf 6510223433)) (node (lf 13503584177088541573198) (lf 7674584199774221926408) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 1253401) (lf 878294296514854936) (lf 1253401) (lf 1253401)) (node (lf 34638710399019) (lf 8855446045267516456984) (lf 34638710399019) (lf 34638710399019)) (node (lf 14564368585) (lf 1135012667535654970) (lf 14564368585) (lf 14564368585)) (node (lf 139104664461525) (lf 129753110380556) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 15100813471) (lf 107213926907948) (lf 15100813471) (lf 15100813471)) (node (lf 565315) (lf 9298167906335885885470) (lf 565315) (lf 565315)) (node (lf 106994141370981130044981282) (lf 9298239987019668127816) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 140204578824383) (lf 747687708834709540) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 13221798021) (lf 3277107) (lf 8707709972986590625834) (lf 13221798021)) (node (lf 10994736881380184383522) (lf 954873085252239432) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 59928551661581) (lf 7822320301741961707564) (lf 59928551661581) (lf 59928551661581)) (node (lf 16846282987) (lf 140750105501756) (lf 16846282987) (lf 16846282987))) (node (node (lf 1006739465) (lf 3228003) (lf 1153055658985029712) (lf 1006739465)) (node (lf 11289920813158002606098) (lf 105563317338136) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 1080987069898670284) (lf 123159530176596) (lf 1080987069898670284) (lf 1080987069898670284)) (node (lf 16040911055) (lf 7674647250169005228040) (lf 16040911055) (lf 16040911055))) (node (node (lf 101715094446217) (lf 1080953530968047640) (lf 101715094446217) (lf 101715094446217)) (node (lf 16980123837) (lf 7379472335485979164702) (lf 16980123837) (lf 16980123837)) (node (lf 614427) (lf 1144027563506122810) (lf 614427) (lf 614427)) (node (lf 140753864818904) (lf 140748897206284) (lf 140753864818904) (lf 140753864818904))) (node (node (lf 1351717) (lf 475171) (lf 1351717) (lf 1351717)) (node (lf 125907571875973) (lf 819747495050919976) (lf 125907571875973) (lf 125907571875973)) (node (lf 8929278100447367282850) (lf 9372026969911710318676) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249050865) (lf 140749435043890) (lf 17249050865) (lf 17249050865)))) (node (node (node (lf 1677795335) (lf 3244351) (lf 1153024871048380472) (lf 1677795335)) (node (lf 59926403964941) (lf 1008922877850550356) (lf 59926403964941) (lf 59926403964941)) (node (lf 100949364644900102929465414) (lf 9298239971626505338924) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 110016382146554406048989228) (lf 140753462091886) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 12013707411) (lf 3375473) (lf 12013707411) (lf 12013707411)) (node (lf 101717107957927) (lf 9297978751853001097240) (lf 101717107957927) (lf 101717107957927)) (node (lf 972894631594852500) (lf 1080963973643714614) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 141303419363537) (lf 7674701293364533772296) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 3959644171) (lf 864780749256523806) (lf 3959644171) (lf 3959644171)) (node (lf 106115691372703) (lf 138549069316126) (lf 106115691372703) (lf 106115691372703)) (node (lf 6241820749) (lf 7600977398250670227520) (lf 6241820749) (lf 6241820749)) (node (lf 2072701) (lf 140750239547404) (lf 2072701) (lf 2072701))) (node (node (lf 10847144904496058220550) (lf 15033720928) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 13893165191) (lf 8855301938875533361192) (lf 13893165191) (lf 13893165191)) (node (lf 16443613413) (lf 140751649439752) (lf 16443613413) (lf 16443613413)) (node (lf 3285391) (lf 1062963872007028816) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1138821) (lf 3522841) (lf 7674674287159932289060) (lf 1138821)) (node (lf 31338833174537) (lf 1135014320695902262) (lf 31338833174537) (lf 31338833174537)) (node (lf 114912455598217) (lf 105564659515436) (lf 114912455598217) (lf 114912455598217)) (node (lf 62129453998121) (lf 116011228725310) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1138699) (lf 3342667) (lf 8781713131959281877052) (lf 1138699)) (node (lf 129754989961380) (lf 7526983234382605828120) (lf 129754989961380) (lf 129754989961380)) (node (lf 62127843434569) (lf 16912449594) (lf 62127843434569) (lf 62127843434569)) (node (lf 9298240007368016167084) (lf 846764700003172360) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 2080563219) (lf 3359103) (lf 2080563219) (lf 2080563219)) (node (lf 1405158271937216536) (lf 9298059816646293913624) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1827015) (lf 9298086854736732602422) (lf 1827015) (lf 1827015)) (node (lf 68727329415253) (lf 936826793187459084) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 86441664369572064459407374) (lf 918841537642201128) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 141300197744801) (lf 7822284265248361283614) (lf 141300197744801) (lf 141300197744801)) (node (lf 141302345441441) (lf 7600977402648716738632) (lf 141302345441441) (lf 141302345441441)) (node (lf 1139548161054703804) (lf 7674701296663068655630) (lf 1139548161054703804) (lf 1139548161054703804)))) (node (node (node (lf 4630585349) (lf 3326247) (lf 8781478932684030279718) (lf 4630585349)) (node (lf 101716168319113) (lf 918839888039215168) (lf 101716168319113) (lf 101716168319113)) (node (lf 13893214411) (lf 9297978762848117375020) (lf 13893214411) (lf 13893214411)) (node (lf 15638012073) (lf 950367284923760682) (lf 15638012073) (lf 15638012073))) (node (node (lf 1171471) (lf 3490139) (lf 1153035866970128452) (lf 1171471)) (node (lf 4362444841) (lf 6715389545532692463640) (lf 4362444841) (lf 4362444841)) (node (lf 123709085573325) (lf 139651399532616) (lf 123709085573325) (lf 123709085573325)) (node (lf 16175194347) (lf 6789149491433807593480) (lf 16175194347) (lf 16175194347))) (node (node (lf 10330573028832560988180) (lf 13087473688) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 94905178124558541550665754) (lf 9372080980121890029592) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1843417) (lf 1008916274136809530) (lf 1843417) (lf 1843417)) (node (lf 8523800631) (lf 846766893925957644) (lf 8523800631) (lf 8523800631))) (node (node (lf 15100813465) (lf 954870334929666092) (lf 15100813465) (lf 15100813465)) (node (lf 1663171) (lf 94569274638376) (lf 1663171) (lf 1663171)) (node (lf 1876163) (lf 8855365009061525962828) (lf 1876163) (lf 1876163)) (node (lf 1153061708313116862) (lf 140748495519780) (lf 1153061708313116862) (lf 1153061708313116862)))) (node (node (node (lf 2617368583) (lf 3178809) (lf 1153025969620500522) (lf 2617368583)) (node (lf 15772000427) (lf 1144024269602144328) (lf 15772000427) (lf 15772000427)) (node (lf 100344827939109294114947084) (lf 7600977387255553949740) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15772246187) (lf 950367286265937982) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435940873) (lf 3228009) (lf 1153055660595642472) (lf 5435940873)) (node (lf 133053122240674) (lf 116558433779736) (lf 133053122240674) (lf 133053122240674)) (node (lf 1745107) (lf 131956428636256) (lf 1745107) (lf 1745107)) (node (lf 62129856946281) (lf 7010591485112017682440) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 119307817394313) (lf 1144003925751349272) (lf 119307817394313) (lf 119307817394313)) (node (lf 35738356244535) (lf 8855211861385427648542) (lf 35738356244535) (lf 35738356244535)) (node (lf 2056415) (lf 1080987063388209210) (lf 2056415) (lf 2056415)) (node (lf 140753059381432) (lf 855785088431357964) (lf 140753059381432) (lf 140753059381432))) (node (node (lf 10773348921001831055364) (lf 12885426211) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 7822338331541218279556) (lf 900812289283145768) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258181) (lf 9372081028500401651824) (lf 7047258181) (lf 7047258181)) (node (lf 141304224686273) (lf 140749837697080) (lf 141304224686273) (lf 141304224686273)))) (node (node (node (lf 4899151881) (lf 3408193) (lf 8707800052675719594040) (lf 4899151881)) (node (lf 4094009357) (lf 1080987068958376032) (lf 4094009357) (lf 4094009357)) (node (lf 100949364644899552838074382) (lf 105565330604086) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507057873101) (lf 846751500762972168) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 1220629) (lf 3482023) (lf 1220629) (lf 1220629)) (node (lf 101717107859607) (lf 918817891968040984) (lf 101717107859607) (lf 101717107859607)) (node (lf 729159) (lf 7600923349557583544374) (lf 729159) (lf 729159)) (node (lf 141303419314385) (lf 7674728314962298044424) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10671579283) (lf 918841536971112478) (lf 10671579283) (lf 10671579283)) (node (lf 140200686117023) (lf 7379517371482252951582) (lf 140200686117023) (lf 140200686117023)) (node (lf 778319) (lf 9371864829330008408128) (lf 778319) (lf 778319)) (node (lf 14020088513050675216444) (lf 140751447654412) (lf 14020088513050675216444) (lf 14020088513050675216444))) (node (node (lf 15503532199) (lf 16107724912) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874309) (lf 7600959370658021179432) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547813) (lf 116011093688332) (lf 16443547813) (lf 16443547813)) (node (lf 3547567) (lf 140753058922600) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1138823) (lf 3473695) (lf 1153022670682914852) (lf 1138823)) (node (lf 7046766629) (lf 107215269134394) (lf 7046766629) (lf 7046766629)) (node (lf 119311039013001) (lf 116559775957036) (lf 119311039013001) (lf 119311039013001)) (node (lf 13282128667113555558440) (lf 1004393987374891044) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 5033287691) (lf 3359055) (lf 7674728344649111994430) (lf 5033287691)) (node (lf 12819193999) (lf 9371657641756916432920) (lf 12819193999) (lf 12819193999)) (node (lf 7583965263) (lf 113262583201856) (lf 7583965263) (lf 7583965263)) (node (lf 9298240007367613317292) (lf 1044923083607834632) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 10268893319) (lf 3473791) (lf 10268893319) (lf 10268893319)) (node (lf 101717107875993) (lf 8855355973274968883224) (lf 101717107875993) (lf 101717107875993)) (node (lf 1777753) (lf 9371954895824997842998) (lf 1777753) (lf 1777753)) (node (lf 13724936101522781798484) (lf 90170691190796) (lf 13724936101522781798484) (lf 13724936101522781798484))) (node (node (lf 105014166282383) (lf 1144006675268616232) (lf 105014166282383) (lf 105014166282383)) (node (lf 141300197695649) (lf 9371810767442782191646) (lf 141300197695649) (lf 141300197695649)) (node (lf 1153045214564909216) (lf 7822347338732888768584) (lf 1153045214564909216) (lf 1153045214564909216)) (node (lf 14093884496544902529118) (lf 1153035863346249742) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2483200005) (lf 3260715) (lf 7674728331454972461094) (lf 2483200005)) (node (lf 828755251310133384) (lf 1008913531800387648) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 13893197963) (lf 927836086473277484) (lf 13893197963) (lf 13893197963)) (node (lf 7315742795) (lf 1071972721200316458) (lf 7315742795) (lf 7315742795))) (node (node (lf 10671480971) (lf 3408225) (lf 1153052359644790852) (lf 10671480971)) (node (lf 925741) (lf 7600833261072361553944) (lf 925741) (lf 925741)) (node (lf 132506252353743) (lf 131955086458956) (lf 132506252353743) (lf 132506252353743)) (node (lf 140203907735759) (lf 8781397851398063046664) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 84122774184073) (lf 864780748853870616) (lf 84122774184073) (lf 84122774184073)) (node (lf 68723839311931) (lf 7084306415907579953182) (lf 68723839311931) (lf 68723839311931)) (node (lf 1777817) (lf 1008918473160097850) (lf 1777817) (lf 1777817)) (node (lf 17248985273) (lf 846767993437601804) (lf 17248985273) (lf 17248985273))) (node (node (lf 303139) (lf 1080971124496269356) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 109962437656616) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1892547) (lf 9372026965513663807564) (lf 1892547) (lf 1892547)) (node (lf 141304359002337) (lf 801734202898137130) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 1153035865225297962) (lf 13355786375)) (node (lf 4094009387) (lf 1144026466477916236) (lf 4094009387) (lf 4094009387)) (node (lf 130305886871749) (lf 7822347323339725979692) (lf 130305886871749) (lf 130305886871749)) (node (lf 68727060930661) (lf 140752455237700) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 663565) (lf 3244397) (lf 663565) (lf 663565)) (node (lf 34638441930803) (lf 139648178307096) (lf 34638441930803) (lf 34638441930803)) (node (lf 1744981) (lf 139654083887216) (lf 1744981) (lf 1744981)) (node (lf 7584194665) (lf 8781478916191355863048) (lf 7584194665) (lf 7584194665))) (node (node (lf 7969822190145161576596) (lf 774706000279396382) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 69823350956087) (lf 10603675678) (lf 69823350956087) (lf 69823350956087)) (node (lf 1728667) (lf 1144046255204073530) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 882808885621522444) (lf 8389615675) (lf 8389615675))) (node (node (lf 774711505958748292) (lf 13423108168) (lf 774711505958748292) (lf 774711505958748292)) (node (lf 1630279) (lf 1008898681950650408) (lf 1630279) (lf 1630279)) (node (lf 7315693605) (lf 950352988990685192) (lf 7315693605) (lf 7315693605)) (node (lf 9482770506746634698944) (lf 1071960076145508412) (lf 9482770506746634698944) (lf 9482770506746634698944)))) (node (node (node (lf 110511187370119) (lf 3547567) (lf 1153025970828460092) (lf 110511187370119)) (node (lf 59927477723173) (lf 1135039060579942512) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405532717199) (lf 116560447045686) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307900154029) (lf 720654014831771656) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1243039678253408260) (lf 3277173) (lf 1243039678253408260) (lf 1243039678253408260)) (node (lf 828762948696850582) (lf 1134990677303050264) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 974931) (lf 9298023804341949300790) (lf 974931) (lf 974931)) (node (lf 1153054011731837136) (lf 8781587002582412951560) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 12684845205) (lf 1080971123556745246) (lf 12684845205) (lf 12684845205)) (node (lf 17114325151) (lf 9297978755151535980574) (lf 17114325151) (lf 17114325151)) (node (lf 1827023) (lf 9298086860234290741312) (lf 1827023) (lf 1827023)) (node (lf 141304224768245) (lf 140753863868428) (lf 141304224768245) (lf 141304224768245))) (node (node (lf 15503646887) (lf 17046986878) (lf 15503646887) (lf 15503646887)) (node (lf 99135754527527676485877828) (lf 7600977385056530694184) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 17181597708) (lf 7449944167) (lf 7449944167)) (node (lf 3293453) (lf 6936723459416915230756) (lf 3293453) (lf 3293453)))))) (node (node (node (node (node (lf 90119) (lf 3227925) (lf 6567806592340562624548) (lf 90119)) (node (lf 2751782949) (lf 878307492667850806) (lf 2751782949) (lf 2751782949)) (node (lf 114912455614661) (lf 9371900844932887904296) (lf 114912455614661) (lf 114912455614661)) (node (lf 15638257863) (lf 140751649488910) (lf 15638257863) (lf 15638257863))) (node (node (lf 110512261243017) (lf 3293509) (lf 8560226102284798001212) (lf 110512261243017)) (node (lf 130304812884139) (lf 6198817661073102192664) (lf 130304812884139) (lf 130304812884139)) (node (lf 8781650092016033906830) (lf 12885426234) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 139104396091565) (lf 1152999579059339272) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 14295441557) (lf 3219847) (lf 14295441557) (lf 14295441557)) (node (lf 35737953558553) (lf 8265006119719660945432) (lf 35737953558553) (lf 35737953558553)) (node (lf 974871) (lf 9371846809433940754486) (lf 974871) (lf 974871)) (node (lf 7852679219) (lf 1153051256106614792) (lf 7852679219) (lf 7852679219))) (node (node (lf 12617728148) (lf 11275624488) (lf 12617728148) (lf 12617728148)) (node (lf 4362575929) (lf 1008893184392511518) (lf 4362575929) (lf 4362575929)) (node (lf 12986944728738600517712) (lf 9371900858127027437632) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719085) (lf 1153012773601722382) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 1335435) (lf 3227941) (lf 1153025969217847332) (lf 1335435)) (node (lf 7046766601) (lf 116561319460922) (lf 7046766601) (lf 7046766601)) (node (lf 8560262138234951729288) (lf 819749694074175532) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16175145189) (lf 1004403883113906214) (lf 16175145189) (lf 16175145189))) (node (node (lf 11476885643) (lf 3375445) (lf 8781587032269226901566) (lf 11476885643)) (node (lf 16040386703) (lf 7527028270378879615000) (lf 16040386703) (lf 16040386703)) (node (lf 6510223437) (lf 139650862661696) (lf 6510223437) (lf 6510223437)) (node (lf 69826438291535) (lf 6125057697579801018376) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 12282224791) (lf 107214597963811) (lf 12282224791) (lf 12282224791)) (node (lf 12416524441) (lf 9371873814539030609944) (lf 12416524441) (lf 12416524441)) (node (lf 6510288921) (lf 954868679756480570) (lf 6510288921) (lf 6510288921)) (node (lf 16980549861) (lf 104464342564876) (lf 16980549861) (lf 16980549861))) (node (node (lf 8191210140077751713934) (lf 819749701120606252) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 1153027620231119008) (lf 8855355976573503766558) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 942183) (lf 9298113886230101524552) (lf 942183) (lf 942183)) (node (lf 141304358985967) (lf 6936741465019331723284) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13221568645) (lf 3162419) (lf 1153019372550635562) (lf 13221568645)) (node (lf 1044936279962452104) (lf 918844288233209928) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 42336231399437) (lf 1144008871808286764) (lf 42336231399437) (lf 42336231399437)) (node (lf 16846266603) (lf 140752455090226) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3539297) (lf 9003074071839315427408) (lf 13892706439)) (node (lf 1369155863667114024) (lf 9371720692151699734552) (lf 1369155863667114024) (lf 1369155863667114024)) (node (lf 8855446076609906966728) (lf 131955220676686) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 16040943823) (lf 8560054936911655288840) (lf 16040943823) (lf 16040943823))) (node (node (lf 88520954912905) (lf 927848735823216664) (lf 88520954912905) (lf 88520954912905)) (node (lf 1423205656265465900) (lf 94568603549726) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 1007699) (lf 1008919572671742010) (lf 1007699) (lf 1007699)) (node (lf 17248886969) (lf 936842186350477324) (lf 17248886969) (lf 17248886969))) (node (node (lf 1368227) (lf 12215148598) (lf 1368227) (lf 1368227)) (node (lf 112713432342661) (lf 131952670539816) (lf 112713432342661) (lf 112713432342661)) (node (lf 1990851) (lf 9298239990318203011150) (lf 1990851) (lf 1990851)) (node (lf 141304358904033) (lf 140748898172970) (lf 141304358904033) (lf 141304358904033)))) (node (node (node (lf 13356032135) (lf 3244349) (lf 1153052358436831282) (lf 13356032135)) (node (lf 59926403964965) (lf 1080977173353726030) (lf 59926403964965) (lf 59926403964965)) (node (lf 129756131049668) (lf 9371900847131911159852) (lf 129756131049668) (lf 129756131049668)) (node (lf 68726792233005) (lf 140753059438696) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 1812111379) (lf 3244399) (lf 1812111379) (lf 1812111379)) (node (lf 93696104730989123407855638) (lf 7822239225953552613400) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 119311307415701) (lf 927841584031416374) (lf 119311307415701) (lf 119311307415701)) (node (lf 141303419363565) (lf 8707709954294892953608) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 2080595987) (lf 13087522846) (lf 2080595987) (lf 2080595987)) (node (lf 69823216672799) (lf 116558836432926) (lf 69823216672799) (lf 69823216672799)) (node (lf 6510321749) (lf 8855337980866691924032) (lf 6510321749) (lf 6510321749)) (node (lf 17114816755) (lf 140750105313292) (lf 17114816755) (lf 17114816755))) (node (node (lf 1368103) (lf 13826023502) (lf 1368103) (lf 1368103)) (node (lf 15503794375) (lf 7600923341861002149928) (lf 15503794375) (lf 15503794375)) (node (lf 16443580645) (lf 936823495659749384) (lf 16443580645) (lf 16443580645)) (node (lf 3227907) (lf 1071961175657136190) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 548875) (lf 3408153) (lf 8707628904894762926116) (lf 548875)) (node (lf 3825541159) (lf 927848737836482614) (lf 3825541159) (lf 3825541159)) (node (lf 128106595147913) (lf 9372026945722454507560) (lf 128106595147913) (lf 128106595147913)) (node (lf 15503777959) (lf 122606956314666) (lf 15503777959) (lf 15503777959))) (node (node (lf 7379454317793297612932) (lf 3424585) (lf 8707908141265799938108) (lf 7379454317793297612932)) (node (lf 129753983303844) (lf 711652307900809240) (lf 129753983303844) (lf 129753983303844)) (node (lf 62127843434573) (lf 14227767354) (lf 62127843434573) (lf 62127843434573)) (node (lf 130307497500845) (lf 765699906710355976) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 1237015) (lf 3441021) (lf 1237015) (lf 1237015)) (node (lf 1405158271937331240) (lf 7527172385566955733016) (lf 1405158271937331240) (lf 1405158271937331240)) (node (lf 1777815) (lf 9371864823832450269238) (lf 1777815) (lf 1777815)) (node (lf 16846315699) (lf 765690004797243404) (lf 16846315699) (lf 16846315699))) (node (node (lf 10551960982613777399830) (lf 92369915953192) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 141300197744829) (lf 7379562407478526738462) (lf 141300197744829) (lf 141300197744829)) (node (lf 1585320401457315920) (lf 9298239982621621616704) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 1153060609606975724) (lf 7674692289463813898254) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 7158066364012550996100) (lf 3162407) (lf 1153051257985663012) (lf 7158066364012550996100)) (node (lf 101716168335497) (lf 138549404860474) (lf 101716168335497) (lf 101716168335497)) (node (lf 5302231115) (lf 7822239236948668891180) (lf 5302231115) (lf 5302231115)) (node (lf 16175145161) (lf 950362886877184042) (lf 16175145161) (lf 16175145161))) (node (node (lf 5167489029) (lf 3490135) (lf 1153052359242137662) (lf 5167489029)) (node (lf 130853293572238) (lf 9297915701458217795608) (lf 130853293572238) (lf 130853293572238)) (node (lf 7583965257) (lf 123158724870216) (lf 7583965257) (lf 7583965257)) (node (lf 13503584177088541540430) (lf 8560027915313891016712) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 31337759285257) (lf 774708756306296856) (lf 31337759285257) (lf 31337759285257)) (node (lf 34638710399003) (lf 9298167903037351002136) (lf 34638710399003) (lf 34638710399003)) (node (lf 1777877) (lf 1144019866924613690) (lf 1777877) (lf 1777877)) (node (lf 1135041812513980628) (lf 130852622024716) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 106113677910169) (lf 918828892922937388) (lf 106113677910169) (lf 106113677910169)) (node (lf 614467) (lf 9371954882630858309662) (lf 614467) (lf 614467)) (node (lf 1892581) (lf 9372026963314640552008) (lf 1892581) (lf 1892581)) (node (lf 1153061709118554334) (lf 765702107344224292) (lf 1153061709118554334) (lf 1153061709118554334)))) (node (node (node (lf 882795696851320965) (lf 3326259) (lf 9002857878166480322602) (lf 882795696851320965)) (node (lf 10994736873683535806474) (lf 1008916280780783688) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 100344827939109294114947140) (lf 8855337969871575646252) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040943819) (lf 140751649865788) (lf 16040943819) (lf 16040943819))) (node (node (lf 122893) (lf 3342691) (lf 8781713156148537688168) (lf 122893)) (node (lf 11289920815357025861650) (lf 109961363914776) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 1080987069898670280) (lf 131955623329876) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 17114718415) (lf 8560090965708674318344) (lf 17114718415) (lf 17114718415))) (node (node (lf 119307280490633) (lf 1080971123154092056) (lf 119307280490633) (lf 119307280490633)) (node (lf 16980091053) (lf 7600833264370896437278) (lf 16980091053) (lf 16980091053)) (node (lf 1007643) (lf 1080980466318344250) (lf 1007643) (lf 1007643)) (node (lf 140753864818872) (lf 846774590507466764) (lf 140753864818872) (lf 140753864818872))) (node (node (lf 10773096719422698307588) (lf 1335354) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 125908377247941) (lf 8264961092519480180776) (lf 125908377247941) (lf 125908377247941)) (node (lf 1876069) (lf 9372081013107238862932) (lf 1876069) (lf 1876069)) (node (lf 17249050849) (lf 846777895753318456) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 1677795333) (lf 3277119) (lf 7674701319752812838968) (lf 1677795333)) (node (lf 4094009381) (lf 1080980471888609364) (lf 4094009381) (lf 4094009381)) (node (lf 100948774286038799349235726) (lf 9372026947921477763116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 110016824868412175078228012) (lf 639585914816921608) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 12013723795) (lf 3408241) (lf 12013723795) (lf 12013723795)) (node (lf 101717107957911) (lf 9371765728147973521432) (lf 101717107957911) (lf 101717107957911)) (node (lf 1098997070630109332) (lf 1135007169977466934) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 141303419347177) (lf 8560145008904202862600) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 1302683) (lf 878307491057238046) (lf 1302683) (lf 1302683)) (node (lf 140200686117047) (lf 139648580960286) (lf 140200686117047) (lf 140200686117047)) (node (lf 8389369941) (lf 8265060184905422045248) (lf 8389369941) (lf 8389369941)) (node (lf 68727329366077) (lf 936856480001851404) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811120682653817520134) (lf 15033983072) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 15503777927) (lf 9298023796645367906344) (lf 15503777927) (lf 15503777927)) (node (lf 15906676933) (lf 140752454746120) (lf 15906676933) (lf 15906676933)) (node (lf 3318163) (lf 1071971071261786192) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3359007) (lf 8560118002699601379364) (lf 1204357)) (node (lf 57727112241161) (lf 1144014371850010678) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906181) (lf 109962706092076) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282160193960349040712) (lf 116012436684880) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1006739467) (lf 3375437) (lf 9003074060844199149628) (lf 1006739467)) (node (lf 12819194023) (lf 7822131139562495524888) (lf 12819194023) (lf 12819194023)) (node (lf 5436465225) (lf 17046683706) (lf 5436465225) (lf 5436465225)) (node (lf 8855504637150434525356) (lf 855771899257929736) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 3691241495) (lf 3383707) (lf 3691241495) (lf 3691241495)) (node (lf 106115288719529) (lf 9371846792941266337816) (lf 106115288719529) (lf 106115288719529)) (node (lf 1826967) (lf 9371873831031705026614) (lf 1826967) (lf 1826967)) (node (lf 68727329300565) (lf 140747017928716) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 88521357615247) (lf 954870334661230632) (lf 88521357615247) (lf 88521357615247)) (node (lf 106115557171361) (lf 8265006123018195828766) (lf 106115557171361) (lf 106115557171361)) (node (lf 141302345375905) (lf 8265060189303468556360) (lf 141302345375905) (lf 141302345375905)) (node (lf 1153060609204256956) (lf 1153025967741452302) (lf 1153060609204256956) (lf 1153060609204256956)))) (node (node (node (lf 1409392645) (lf 3162411) (lf 1153022670817132582) (lf 1409392645)) (node (lf 128105521160357) (lf 918841539252813888) (lf 128105521160357) (lf 128105521160357)) (node (lf 15772262603) (lf 9371765739143089799212) (lf 15772262603) (lf 15772262603)) (node (lf 8855486620552901755048) (lf 950373881993625642) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080497675) (lf 3539291) (lf 8707908145663846449220) (lf 2080497675)) (node (lf 368681) (lf 774702702684110872) (lf 368681) (lf 368681)) (node (lf 132505178595533) (lf 113263388508236) (lf 132505178595533) (lf 132505178595533)) (node (lf 140203907735783) (lf 6936723444023752441864) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 10330573028832560988168) (lf 878301993096364056) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 94905178124558541550600218) (lf 92369580261406) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 15101272217) (lf 1080973869248479290) (lf 15101272217) (lf 15101272217)) (node (lf 7986798647) (lf 855774093314916364) (lf 7986798647) (lf 7986798647))) (node (node (lf 15101075617) (lf 1008900885470511148) (lf 15101075617) (lf 15101075617)) (node (lf 1613893) (lf 100066832859176) (lf 1613893) (lf 1613893)) (node (lf 1876131) (lf 8855446073854818779212) (lf 1876131) (lf 1876131)) (node (lf 1148555359906676926) (lf 828753601639153702) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 9597689991) (lf 3211577) (lf 7674728333653995716650) (lf 9597689991)) (node (lf 1053936882281627786) (lf 927853686511222860) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 100344827939109294114897932) (lf 8265060173910305767468) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 9224444023324234301610) (lf 1098994320306765886) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 663567) (lf 3342697) (lf 1153052362329145452) (lf 663567)) (node (lf 1089971177395601554) (lf 123155503644696) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 1728707) (lf 138553498501216) (lf 1728707) (lf 1728707)) (node (lf 7584211053) (lf 7674674271766769500168) (lf 7584211053) (lf 7584211053))) (node (node (lf 119309428072601) (lf 1144021517937393688) (lf 119309428072601) (lf 119309428072601)) (node (lf 35738356244511) (lf 9297933719155262193694) (lf 35738356244511) (lf 35738356244511)) (node (lf 1826971) (lf 1135030259721961530) (lf 1826971) (lf 1826971)) (node (lf 2056315) (lf 936849882931986444) (lf 2056315) (lf 2056315))) (node (node (lf 10773348923200854310916) (lf 12886237248) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 8412634141899923931268) (lf 918826688061063208) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7047258149) (lf 1004380791356112904) (lf 7047258149) (lf 7047258149)) (node (lf 17248952545) (lf 855787294031331388) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4899282953) (lf 3440961) (lf 1153035866164822072) (lf 4899282953)) (node (lf 7315365933) (lf 1135030264486920288) (lf 7315365933) (lf 7315365933)) (node (lf 131405666967751) (lf 109963377180726) (lf 131405666967751) (lf 131405666967751)) (node (lf 132507057873069) (lf 855758700151930888) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 46730922074131) (lf 3391859) (lf 46730922074131) (lf 46730922074131)) (node (lf 105015642841255) (lf 927825091356999704) (lf 105015642841255) (lf 105015642841255)) (node (lf 974937) (lf 7822284278442500816950) (lf 974937) (lf 974937)) (node (lf 9445818464107210014928) (lf 1153029265873731592) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10671579275) (lf 954870333990141982) (lf 10671579275) (lf 10671579275)) (node (lf 12819292319) (lf 7527091324072197799966) (lf 12819292319) (lf 12819292319)) (node (lf 1040479) (lf 7822347334334842257472) (lf 1040479) (lf 1040479)) (node (lf 14020088513050138345532) (lf 140753058463756) (lf 14020088513050138345532) (lf 14020088513050138345532))) (node (node (lf 100616656707719) (lf 16912769148) (lf 100616656707719) (lf 100616656707719)) (node (lf 44535120437257) (lf 8265042157312772997160) (lf 44535120437257) (lf 44535120437257)) (node (lf 15369543845) (lf 122608163454988) (lf 15369543845) (lf 15369543845)) (node (lf 3178765) (lf 1071986464424575084) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 1204359) (lf 3490079) (lf 8560136017098110894116) (lf 1204359)) (node (lf 31338833158153) (lf 109964249595962) (lf 31338833158153) (lf 31338833158153)) (node (lf 128107132035209) (lf 123156845821996) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175145191) (lf 950352990869733412) (lf 16175145191) (lf 16175145191))) (node (node (lf 5033517067) (lf 3408207) (lf 8560172060188781084734) (lf 5033517067)) (node (lf 16040583339) (lf 92369177608216) (lf 16040583339) (lf 16040583339)) (node (lf 53331750395977) (lf 116561118134336) (lf 53331750395977) (lf 53331750395977)) (node (lf 1957999) (lf 1062937482117349384) (lf 1957999) (lf 1957999))) (node (node (lf 12282175639) (lf 3506559) (lf 12282175639) (lf 12282175639)) (node (lf 12416639145) (lf 9298077831044803428376) (lf 12416639145) (lf 12416639145)) (node (lf 6510288981) (lf 9372080996614564446262) (lf 6510288981) (lf 6510288981)) (node (lf 1675407238955302996) (lf 91270202834956) (lf 1675407238955302996) (lf 1675407238955302996))) (node (node (lf 8191075032088930599054) (lf 11543085091) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 869299194305118368) (lf 7527172388865490616350) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 1153045214564843680) (lf 8855365006862502707272) (lf 1153045214564843680) (lf 1153045214564843680)) (node (lf 14093884496544902398014) (lf 1153049057485979662) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630683653) (lf 3326251) (lf 8560226090190170095654) (lf 4630683653)) (node (lf 1044936279962468516) (lf 1080969474624847936) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 8634004080183119200394) (lf 954857684640153644) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7315742763) (lf 1098994318964588586) (lf 7315742763) (lf 7315742763))) (node (node (lf 113810124955787) (lf 3440993) (lf 8707908152260916215888) (lf 113810124955787)) (node (lf 532521) (lf 7822194189957278826520) (lf 532521) (lf 532521)) (node (lf 123709085556937) (lf 138552156323916) (lf 123709085556937) (lf 123709085556937)) (node (lf 17114734831) (lf 1153012773199069192) (lf 17114734831) (lf 17114734831))) (node (node (lf 101715094462613) (lf 878307490654584856) (lf 101715094462613) (lf 101715094462613)) (node (lf 68723570860077) (lf 7379454321087469649950) (lf 68723570860077) (lf 68723570860077)) (node (lf 761931) (lf 1080976068271767610) (lf 761931) (lf 761931)) (node (lf 16443580633) (lf 140748628738060) (lf 16443580633) (lf 16443580633))) (node (node (lf 319523) (lf 1144008871808172067) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 112161460944936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1892515) (lf 8855392031758801862734) (lf 1892515) (lf 1892515)) (node (lf 141304359002305) (lf 846770199171924010) (lf 141304359002305) (lf 141304359002305)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 1153024870645727282) (lf 10134610055)) (node (lf 3020251149) (lf 1144026468625399884) (lf 3020251149) (lf 3020251149)) (node (lf 130306155323589) (lf 8855364991469339918380) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727060930637) (lf 1044951125986181200) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 663561) (lf 3309933) (lf 663561) (lf 663561)) (node (lf 31339772796967) (lf 819738698957897752) (lf 31339772796967) (lf 31339772796967)) (node (lf 64327135043605) (lf 139654889193596) (lf 64327135043605) (lf 64327135043605)) (node (lf 7584194641) (lf 1153022668803866632) (lf 7584194641) (lf 7584194641))) (node (node (lf 7969822186296669536392) (lf 774706001822973982) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 69823350956063) (lf 105563719991326) (lf 69823350956063) (lf 69823350956063)) (node (lf 2056395) (lf 7527172407557188288576) (lf 2056395) (lf 2056395)) (node (lf 8523833403) (lf 936852081955274764) (lf 8523833403) (lf 8523833403))) (node (node (lf 1026915284316102818) (lf 13423370312) (lf 1026915284316102818) (lf 1026915284316102818)) (node (lf 5302198343) (lf 1080956277062320168) (lf 5302198343) (lf 5302198343)) (node (lf 7852564549) (lf 1004403881100640264) (lf 7852564549) (lf 7852564549)) (node (lf 3162371) (lf 140750106132540) (lf 3162371) (lf 3162371)))) (node (node (node (lf 110512261111943) (lf 3178821) (lf 7674728343549600366652) (lf 110512261111943)) (node (lf 59926403915789) (lf 1144046259834699888) (lf 59926403915789) (lf 59926403915789)) (node (lf 8781650092566125297862) (lf 123157516910646) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 139104396091621) (lf 6272532570977943535624) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 10268876947) (lf 3309941) (lf 10268876947) (lf 10268876947)) (node (lf 855785096552431766) (lf 1143997876692008984) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 679959) (lf 9371810780636921724982) (lf 679959) (lf 679959)) (node (lf 1153054011731804368) (lf 9002947931467330224136) (lf 1153054011731804368) (lf 1153054011731804368))) (node (node (lf 12684894357) (lf 1134996726899245086) (lf 12684894357) (lf 12684894357)) (node (lf 1144019871287656606) (lf 9371765731446508404766) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 2089183) (lf 9371873836529263165504) (lf 2089183) (lf 2089183)) (node (lf 141304224768237) (lf 936836692953399310) (lf 141304224768237) (lf 141304224768237))) (node (node (lf 15503515783) (lf 17046683715) (lf 15503515783) (lf 15503515783)) (node (lf 99135164195684672269221896) (lf 8265060171711282511912) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 17181696012) (lf 7047274535) (lf 7047274535)) (node (lf 3326221) (lf 7674593222366639472676) (lf 3326221) (lf 3326221)))))) (node (node (node (node (node (lf 155655) (lf 3277077) (lf 6789167521225479897124) (lf 155655)) (node (lf 31338833174565) (lf 900827140072210486) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147973) (lf 8855446054063609479208) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 950352989795991572) (lf 15638257831) (lf 15638257831))) (node (node (lf 756688309476966532) (lf 3342661) (lf 8707800054874742849596) (lf 756688309476966532)) (node (lf 130304812884133) (lf 6346391613663047041048) (lf 130304812884133) (lf 130304812884133)) (node (lf 1712209) (lf 13422362682) (lf 1712209) (lf 1712209)) (node (lf 132507057627309) (lf 7674512142180183867400) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3375485) (lf 117108257235077) (lf 117108257235077)) (node (lf 31339772715033) (lf 8855301930079440338968) (lf 31339772715033) (lf 31339772715033)) (node (lf 103367511432038938879508502) (lf 7600977392753112088630) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 111830139851395719213236274) (lf 1153052355618258952) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 12617777300) (lf 11274838056) (lf 12617777300) (lf 12617777300)) (node (lf 1441187619047702584) (lf 1080950779504181278) (lf 1441187619047702584) (lf 1441187619047702584)) (node (lf 12986944728738600517712) (lf 8855446067257749012544) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 141304224719037) (lf 7674611224670521081870) (lf 141304224719037) (lf 141304224719037)))) (node (node (node (lf 1597579) (lf 3260709) (lf 8560226089090658467876) (lf 1597579)) (node (lf 101716168335525) (lf 123158389325882) (lf 101716168335525) (lf 101716168335525)) (node (lf 8560262142083443769480) (lf 7379517379178834346028) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241481) (lf 140752454991910) (lf 15638241481) (lf 15638241481))) (node (node (lf 13624500363) (lf 3391829) (lf 1153035866567475262) (lf 13624500363)) (node (lf 16040583311) (lf 7600815246673852039192) (lf 16040583311) (lf 16040583311)) (node (lf 7583965261) (lf 112163608428616) (lf 7583965261) (lf 7583965261)) (node (lf 13503584177088541573222) (lf 6789140484234552836104) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 12282159239) (lf 734173610880778264) (lf 12282159239) (lf 12282159239)) (node (lf 864792845495894168) (lf 9298113859841822457880) (lf 864792845495894168) (lf 864792845495894168)) (node (lf 5973286937) (lf 1008911876090232890) (lf 5973286937) (lf 5973286937)) (node (lf 16980549845) (lf 114359947362316) (lf 16980549845) (lf 16980549845))) (node (node (lf 10805829785) (lf 878301994438541356) (lf 10805829785) (lf 10805829785)) (node (lf 1153027620096901280) (lf 9371864810638310735902) (lf 1153027620096901280) (lf 1153027620096901280)) (node (lf 942187) (lf 9371900862525073948744) (lf 942187) (lf 942187)) (node (lf 141304358985919) (lf 8707800032884510294036) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 11074183301) (lf 3195187) (lf 8707691958588081111082) (lf 11074183301)) (node (lf 1400875) (lf 927851485340483656) (lf 1400875) (lf 1400875)) (node (lf 59928820162573) (lf 7527172396562072010796) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906726091) (lf 140752455139384) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892837519) (lf 3162467) (lf 1153051260938453072) (lf 13892837519)) (node (lf 1466419) (lf 100065759117336) (lf 1466419) (lf 1466419)) (node (lf 1008921229322191048) (lf 138552290541646) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 140203773452495) (lf 1153014972222357512) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715631349909) (lf 954870333587488792) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953559213) (lf 6715389548831227346974) (lf 12953559213) (lf 12953559213)) (node (lf 679963) (lf 1080977167783411770) (lf 679963) (lf 679963)) (node (lf 17248755897) (lf 1062942977795899404) (lf 17248755897) (lf 17248755897))) (node (node (lf 1400995) (lf 12214362166) (lf 1400995) (lf 1400995)) (node (lf 125908377215173) (lf 138549740404776) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990819) (lf 9372026966613175435342) (lf 1990819) (lf 1990819)) (node (lf 141304358904001) (lf 846774597218435122) (lf 141304358904001) (lf 141304358904001)))) (node (node (node (lf 7305658333200028598407) (lf 3277117) (lf 7010609525898806263864) (lf 7305658333200028598407)) (node (lf 33538124898317) (lf 1135020366734786638) (lf 33538124898317) (lf 33538124898317)) (node (lf 129756332400836) (lf 8855446056262632734764) (lf 129756332400836) (lf 129756332400836)) (node (lf 110016824881924623630630988) (lf 140753326932051) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 3422724115) (lf 3285391) (lf 3422724115) (lf 3422724115)) (node (lf 93696104730989123407757334) (lf 8264961083723387158552) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 134704470204565) (lf 954863182198292534) (lf 134704470204565) (lf 134704470204565)) (node (lf 132507192107217) (lf 1153024867827154952) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 3959676955) (lf 819744752982736926) (lf 3959676955) (lf 3959676955)) (node (lf 11732696719620923932726) (lf 123155906297886) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 6510321741) (lf 9298059838636526469184) (lf 6510321741) (lf 6510321741)) (node (lf 17114816747) (lf 936853181466918924) (lf 17114816747) (lf 17114816747))) (node (node (lf 10846928731713944436742) (lf 14228414548) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13490512007) (lf 7822284270745919422504) (lf 13490512007) (lf 13490512007)) (node (lf 15638241477) (lf 1004417075240370184) (lf 15638241477) (lf 15638241477)) (node (lf 3252619) (lf 140750240350270) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424537) (lf 1153014974101405732) (lf 77978150488493595035746308)) (node (lf 2751782921) (lf 954870335600754742) (lf 2751782921) (lf 2751782921)) (node (lf 119311039013061) (lf 100067101294636) (lf 119311039013061) (lf 119311039013061)) (node (lf 1071984270166769830) (lf 116011094507580) (lf 1071984270166769830) (lf 1071984270166769830))) (node (node (lf 900812294652502150) (lf 3490121) (lf 8781695117560772362300) (lf 900812294652502150)) (node (lf 129754989961386) (lf 7084261376612771282968) (lf 129754989961386) (lf 129754989961386)) (node (lf 5436465229) (lf 15033172026) (lf 5436465229) (lf 5436465229)) (node (lf 139104127393965) (lf 801728703729385480) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 2080579607) (lf 3506557) (lf 2080579607) (lf 2080579607)) (node (lf 1405154423445192728) (lf 7600959361861928157208) (lf 1405154423445192728) (lf 1405154423445192728)) (node (lf 1728711) (lf 7822347328837284118582) (lf 1728711) (lf 1728711)) (node (lf 1126034063570387122) (lf 846754799297871884) (lf 1126034063570387122) (lf 1126034063570387122))) (node (node (lf 10551960982613777399822) (lf 864783498371137576) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 106115691389089) (lf 7527136360068471586846) (lf 106115691389089) (lf 106115691389089)) (node (lf 141302345441489) (lf 9372026958916594040896) (lf 141302345441489) (lf 141302345441489)) (node (lf 1153060609606975676) (lf 8707709957593427836942) (lf 1153060609606975676) (lf 1153060609606975676)))) (node (node (node (lf 1089541) (lf 3211559) (lf 7674674288259443916838) (lf 1089541)) (node (lf 128105521160359) (lf 138551552344122) (lf 128105521160359) (lf 128105521160359)) (node (lf 5302214667) (lf 8264961094718503436332) (lf 5302214667) (lf 5302214667)) (node (lf 16175145129) (lf 1004406082405629994) (lf 16175145129) (lf 16175145129))) (node (node (lf 5167751181) (lf 3359067) (lf 8707800059272789360708) (lf 5167751181)) (node (lf 130854635782286) (lf 9371702677753190219800) (lf 130854635782286) (lf 130854635782286)) (node (lf 7584096337) (lf 131954818023496) (lf 7584096337) (lf 7584096337)) (node (lf 13503584176538450182222) (lf 8781388844198808289288) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 10330428896601853558792) (lf 878296495538143256) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 33539064487979) (lf 9298239960631389061144) (lf 33539064487979) (lf 33539064487979)) (node (lf 14564368537) (lf 927851479636181050) (lf 14564368537) (lf 14564368537)) (node (lf 8523800691) (lf 17181179916) (lf 8523800691) (lf 8523800691))) (node (node (lf 123705863954585) (lf 918841537910636588) (lf 123705863954585) (lf 123705863954585)) (node (lf 1614019) (lf 9298239963929923944478) (lf 1614019) (lf 1614019)) (node (lf 1925349) (lf 9372081006510169096264) (lf 1925349) (lf 1925349)) (node (lf 1153061709118423230) (lf 846766900637040676) (lf 1153061709118423230) (lf 1153061709118423230)))) (node (node (node (lf 1105927) (lf 3359031) (lf 1153024870108856362) (lf 1105927)) (node (lf 10994736881380117200906) (lf 1080973874818842696) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 100344237589254090412032012) (lf 9298059827641410191404) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16040943787) (lf 140750105600060) (lf 16040943787) (lf 16040943787))) (node (node (lf 5435940877) (lf 3178857) (lf 1153051262549065832) (lf 5435940877)) (node (lf 133602945163411) (lf 112160387203096) (lf 133602945163411) (lf 133602945163411)) (node (lf 1080987069898653896) (lf 138552693194836) (lf 1080987069898653896) (lf 1080987069898653896)) (node (lf 9372026984762366017742) (lf 1153019370268934152) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119309428007061) (lf 1134996726496591896) (lf 119309428007061) (lf 119309428007061)) (node (lf 138551351550124) (lf 7822194193255813709854) (lf 138551351550124) (lf 138551351550124)) (node (lf 104576584825608356753915930) (lf 1135023662652096570) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 140753864687800) (lf 140749434142732) (lf 140753864687800) (lf 140753864687800))) (node (node (lf 10773348923201055662114) (lf 548922) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 117111747289221) (lf 9371765736944066543656) (lf 117111747289221) (lf 117111747289221)) (node (lf 7315726437) (lf 9298240000213807661152) (lf 7315726437) (lf 7315726437)) (node (lf 17249050817) (lf 855785095008075832) (lf 17249050817) (lf 17249050817)))) (node (node (node (lf 40133852209157) (lf 3350935) (lf 7674728341350577111096) (lf 40133852209157)) (node (lf 3020201997) (lf 1135023667417153620) (lf 3020201997) (lf 3020201997)) (node (lf 100949364644900102929465358) (lf 9372080991117006307372) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 110016824881924623227781164) (lf 87970057125896) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 12013756563) (lf 3441009) (lf 12013756563) (lf 12013756563)) (node (lf 105015777091751) (lf 864774695634288664) (lf 105015777091751) (lf 105015777091751)) (node (lf 1098995421161226388) (lf 1144014369366425654) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 132507057856721) (lf 8707718961494147710984) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 1269907) (lf 900827138461597726) (lf 1269907) (lf 1269907)) (node (lf 12953575583) (lf 819741997492781086) (lf 12953575583) (lf 12953575583)) (node (lf 8389369933) (lf 8855355995265201438784) (lf 8389369933) (lf 8389369933)) (node (lf 14020088513050675347548) (lf 140750642249740) (lf 14020088513050675347548) (lf 14020088513050675347548))) (node (node (lf 12282306727) (lf 16107462768) (lf 12282306727) (lf 12282306727)) (node (lf 8486430125394151096454) (lf 9371810772940340330536) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676901) (lf 116009885581324) (lf 15906676901) (lf 15906676901)) (node (lf 3326211) (lf 1062977066146562152) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3408159) (lf 8707691955289546227748) (lf 1335429)) (node (lf 3825541157) (lf 1144021519950659638) (lf 3825541157) (lf 3825541157)) (node (lf 119310502109321) (lf 112161729380396) (lf 119310502109321) (lf 119310502109321)) (node (lf 13282160193960349040680) (lf 122609506451536) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885787659) (lf 3391821) (lf 1153051259596275772) (lf 2885787659)) (node (lf 11476983951) (lf 8855148807692109463576) (lf 11476983951) (lf 11476983951)) (node (lf 62128917192783) (lf 109964048269376) (lf 62128917192783) (lf 62128917192783)) (node (lf 9298240007368015970476) (lf 882793497022201864) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 10268893331) (lf 3408255) (lf 10268893331) (lf 10268893331)) (node (lf 106115288719513) (lf 7600977376260437671960) (lf 106115288719513) (lf 106115288719513)) (node (lf 1630359) (lf 8265096208204882935862) (lf 1630359) (lf 1630359)) (node (lf 1675407238955417700) (lf 765693303332175884) (lf 1675407238955417700) (lf 1675407238955417700))) (node (node (lf 88521357582479) (lf 1008913530189774888) (lf 88521357582479) (lf 88521357582479)) (node (lf 141300197728441) (lf 8855301933377975222302) (lf 141300197728441) (lf 141300197728441)) (node (lf 1153045214564909264) (lf 8855355999663247949896) (lf 1153045214564909264) (lf 1153045214564909264)) (node (lf 2089087) (lf 7674728318260832927758) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483134469) (lf 3195179) (lf 8707709970787567370278) (lf 2483134469)) (node (lf 128104447385737) (lf 927847087293972544) (lf 128104447385737) (lf 128104447385737)) (node (lf 13758980235) (lf 900814488306401324) (lf 13758980235) (lf 13758980235)) (node (lf 1925227) (lf 1044951123436044330) (lf 1925227) (lf 1925227))) (node (node (lf 2080497671) (lf 3318163) (lf 1153049061109858372) (lf 2080497671)) (node (lf 532525) (lf 7379472332187444281368) (lf 532525) (lf 532525)) (node (lf 123709085573321) (lf 116561923440716) (lf 123709085573321) (lf 123709085573321)) (node (lf 132507192058063) (lf 7674593206973476683784) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 10330573028832560971784) (lf 89620398686232) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1548349) (lf 6715371534432717832222) (lf 1548349) (lf 1548349)) (node (lf 1777865) (lf 1135017065582231610) (lf 1777865) (lf 1777865)) (node (lf 17248985321) (lf 1062939679260966924) (lf 17248985321) (lf 17248985321))) (node (node (lf 123708011454617) (lf 1008913530458210348) (lf 123708011454617) (lf 123708011454617)) (node (lf 46734412161093) (lf 11274764328) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925351) (lf 9298167931624653324364) (lf 1925351) (lf 1925351)) (node (lf 17249067261) (lf 936839992696242214) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 10134560903) (lf 3227961) (lf 8560172049193664806954) (lf 10134560903)) (node (lf 1417261) (lf 954875284275494988) (lf 1417261) (lf 1417261)) (node (lf 114912724082885) (lf 8855355984270085161004) (lf 114912724082885) (lf 114912724082885)) (node (lf 1941613) (lf 140751649882174) (lf 1941613) (lf 1941613))) (node (node (lf 106505) (lf 3178861) (lf 106505) (lf 106505)) (node (lf 133052920774802) (lf 131951596797976) (lf 133052920774802) (lf 133052920774802)) (node (lf 1990867) (lf 139653010145376) (lf 1990867) (lf 1990867)) (node (lf 7584211049) (lf 8560117987306438590472) (lf 7584211049) (lf 7584211049))) (node (node (lf 6789122479188201341064) (lf 756694358199435294) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 69823350956091) (lf 9371720695450234617886) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728715) (lf 1144037459110920250) (lf 1728715) (lf 1728715)) (node (lf 8523849851) (lf 1062950674377408524) (lf 8523849851) (lf 8523849851))) (node (node (lf 95119098552453) (lf 12885450816) (lf 95119098552453) (lf 95119098552453)) (node (lf 8412670170696942895236) (lf 927833887450021928) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852630117) (lf 1004392885984198664) (lf 7852630117) (lf 7852630117)) (node (lf 17248952513) (lf 936852087324147772) (lf 17248952513) (lf 17248952513)))) (node (node (node (lf 40134926082057) (lf 3506497) (lf 7674701321951836094524) (lf 40134926082057)) (node (lf 7315234829) (lf 1144037463741677664) (lf 7315234829) (lf 7315234829)) (node (lf 114912858267791) (lf 112162400469046) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104127639757) (lf 936823494652559368) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 46730922074117) (lf 3178869) (lf 46730922074117) (lf 46730922074117)) (node (lf 855785096552530086) (lf 954846689523875864) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 729111) (lf 8265006136212335362102) (lf 729111) (lf 729111)) (node (lf 1153054011731837160) (lf 8560226073697495678984) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 10805797013) (lf 1008895937332641822) (lf 10805797013) (lf 10805797013)) (node (lf 17114325175) (lf 7600878300367170224158) (lf 17114325175) (lf 17114325175)) (node (lf 778271) (lf 8265069192104676802624) (lf 778271) (lf 778271)) (node (lf 114852565098911132447113276) (lf 140753326931980) (lf 114852565098911132447113276) (lf 114852565098911132447113276))) (node (node (lf 127005875314855) (lf 16913031292) (lf 127005875314855) (lf 127005875314855)) (node (lf 57729259970569) (lf 8855337967672552390696) (lf 57729259970569) (lf 57729259970569)) (node (lf 9003074085041038983332) (lf 116012436029452) (lf 9003074085041038983332) (lf 9003074085041038983332)) (node (lf 3244301) (lf 140753327358060) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 1335431) (lf 3522847) (lf 8707709969688055742500) (lf 1335431)) (node (lf 57727112224777) (lf 113260637044794) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443769540) (lf 131952938975276) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638257865) (lf 1004403882979688484) (lf 15638257865) (lf 15638257865))) (node (node (lf 10403045515) (lf 3440975) (lf 1153029269497610302) (lf 10403045515)) (node (lf 16040419471) (lf 756688304174596120) (lf 16040419471) (lf 16040419471)) (node (lf 62127843418185) (lf 123158187999296) (lf 62127843418185) (lf 62127843418185)) (node (lf 69826572574827) (lf 1071944681372106760) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10671546515) (lf 3539327) (lf 10671546515) (lf 10671546515)) (node (lf 12416639129) (lf 7822347312344609701912) (lf 12416639129) (lf 12416639129)) (node (lf 5973385289) (lf 900825483422728250) (lf 5973385289) (lf 5973385289)) (node (lf 16980549875) (lf 93469226123276) (lf 16980549875) (lf 16980549875))) (node (node (lf 8191210140627843104918) (lf 11544059948) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1153027620231151800) (lf 8855337962174994251806) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 843877) (lf 9298086864632337252424) (lf 843877) (lf 843877)) (node (lf 14093884496544365527102) (lf 1153051256509267982) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 1153035864956862502) (lf 4630814725)) (node (lf 1044928033423917192) (lf 1135012670153392192) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1679437) (lf 1008900880973905964) (lf 1679437) (lf 1679437)) (node (lf 7449960491) (lf 140751649718314) (lf 7449960491) (lf 7449960491))) (node (node (lf 13892706443) (lf 3473761) (lf 8781695128555888640080) (lf 13892706443)) (node (lf 7583834153) (lf 8264916047727113371672) (lf 7583834153) (lf 7583834153)) (node (lf 132505178579145) (lf 139651667968076) (lf 132505178579145) (lf 132505178579145)) (node (lf 16175194319) (lf 6936741458422261956616) (lf 16175194319) (lf 16175194319))) (node (node (lf 88520954929289) (lf 900827138058944536) (lf 88520954929289) (lf 88520954929289)) (node (lf 1423172670715281452) (lf 7822176178857304195102) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 1007709) (lf 1135019264605519930) (lf 1007709) (lf 1007709)) (node (lf 16443580601) (lf 846770192460890124) (lf 16443580601) (lf 16443580601))) (node (node (lf 352291) (lf 1144008871808360492) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 113260972589096) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990891) (lf 9298113889528636407886) (lf 1990891) (lf 1990891)) (node (lf 17249067249) (lf 855777398426681386) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 11208351879) (lf 3506491) (lf 1153025970157371442) (lf 11208351879)) (node (lf 7315234859) (lf 954876381639639118) (lf 7315234859) (lf 7315234859)) (node (lf 1062963875027697860) (lf 8265096202707324796972) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727060930605) (lf 1062965524495695952) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 1225023080049508360) (lf 3342701) (lf 1225023080049508360) (lf 1225023080049508360)) (node (lf 34638441930791) (lf 7084369463003828371480) (lf 34638441930791) (lf 34638441930791)) (node (lf 102762974726248130400632900) (lf 864791188308705334) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7584161873) (lf 7231970428395444469768) (lf 7584161873) (lf 7584161873))) (node (node (lf 7969822190145161576584) (lf 10603487262) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 34638576148511) (lf 109961766567966) (lf 34638576148511) (lf 34638576148511)) (node (lf 1663131) (lf 7600959383852160712768) (lf 1663131) (lf 1663131)) (node (lf 17114833147) (lf 1044938474622779404) (lf 17114833147) (lf 17114833147))) (node (node (lf 8412490009117514285188) (lf 13691543628) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 6912811079) (lf 1144006672785031208) (lf 6912811079) (lf 6912811079)) (node (lf 7852564517) (lf 950362884595482632) (lf 7852564517) (lf 7852564517)) (node (lf 3187075) (lf 936853186835775550) (lf 3187075) (lf 3187075)))) (node (node (node (lf 92919001325701) (lf 3195205) (lf 8560172059089269456956) (lf 92919001325701)) (node (lf 59927477723149) (lf 1144052852273938467) (lf 59927477723149) (lf 59927477723149)) (node (lf 8191291231262545068174) (lf 131953610063926) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 132507057823949) (lf 6936615357632695353352) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 117108257235091) (lf 3252619) (lf 117108257235091) (lf 117108257235091)) (node (lf 855784546461073558) (lf 7379562404179991855128) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 778263) (lf 8265042165009354391606) (lf 778263) (lf 778263)) (node (lf 1153054011597586640) (lf 1153035862943596552) (lf 1153054011597586640) (lf 1153054011597586640))) (node (node (lf 10738679956) (lf 1135014319085289502) (lf 10738679956) (lf 10738679956)) (node (lf 1581121) (lf 864777994169171998) (lf 1581121) (lf 1581121)) (node (lf 1826975) (lf 8265096213702441074752) (lf 1826975) (lf 1826975)) (node (lf 141304224768189) (lf 140748226936846) (lf 141304224768189) (lf 141304224768189))) (node (node (lf 127005875298439) (lf 17047249022) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135754491495030974873608) (lf 9371864816135868874792) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 7449927751) (lf 122606285078542) (lf 7449927751) (lf 7449927751)) (node (lf 3375377) (lf 8560036937906308562980) (lf 3375377) (lf 3375377)))))))
set_option maxRecDepth 524288 in
private def p37553 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x45dc77e82f503c200540178e7700963bcc0238e8701c63bfc3b68ef90ed613740e181dd05063b0c0df87f9077e3bac0728ecb01ce0cbc07c82cd100611264818844877f0e04195833e81cb0bd40f080151daa070c1df40e389ba177476a81c31bca3784071834507023bac07287ed01ce3b2c1dfc2e905a103960e187010e0a3b2c17482d481c713742ee83ab10ca1f9c402888111f203e407d83bd077e1c6c07180e50a4e112422287030a9e22d43f5c1350e3b1fcc40941e1a2ee3bf443e8ee1237a3be43b685d70fd63a1c0e191ad0b4e46440f08ef30bd2137477b86db0cd2236c3f388f90e3946b68bb8efd10fa3b848de8ef90eda175c3f58e8723223bcc26e803d235a112c73b51b7853a3bea47ec55d08c51fb638d80f90fda23f28dac84911fe20e28d3c71b087e46d28d2c6390bf64692441c1c31105469633485ab11ae240c46348838bd207823f5c87d1dc245dc77e81c303c217a42f78ef71df21db43f586ff0df21f2c5e382111d6e1f5c6518381233d1fae8bb8efd10fa3b8477c876d0db633645e282111d6e1fac3e787948fd70bd476a887d1dc232841c08eeb1d320bbc0a3832685eb45dc77e82f50bba464477942f5a34e45dc77e8de31dfe46fc02580471de63a1c26e91c31dee1bb46f191771dfa46fc0238e8700963bcc26e91c31dee21f477083ab005e006477f91a70bde0e140e18de72382083475b91b70c0e18d41f883bd1102220c8d287e70fd63b2c43288fb05ea0cfc38c8eeb0e020cac2e586491d854706023804b2381470e023804b044647062778bc0a37f469c8dec5ef2377070c0f051b985423a0a8dbc6070402018c03287430a3146d626d84dd07b23bca8d9c0610a311fe604b81bf10c2219c3ef87eb106a1fe412680b10c6e18fc21f8efb0dca1a428d8c3af07b146a60328518a34f464443e8ee1070a45dc77e8ef90eda469c73b81c31de646a4743804703c146be3018634a35b0eac1df871b110646ae47388faa353112c01c83ab0eda175c26e8345077e4544432519f85463baa46cc669058a467c46c51a79df217a477b86db04462f145dc8bc70fa61bfa8d2c7052347220c3f588fb0e3121f68bb8efd23223bcc2ee887d0bd217bc77b8ef90db639dc233844b182e0a04761919d8c7a06fc8ce487da2ee3bf48c88ef30bba0eac0e181dd03c20a04143802f008e3b0c73b8ef91d0e06fc04b863d0896137412683bf106a240c43e5177838617cc8bb91a31dc20a040ee51a3a2ee466414191a31cee3be48c88ef308ce112c64451a3a2ee39dc2f981c303c200548a791a19d960ca4775829b227d467e4828840a33317cc8c7c1c303b945de2f981c303ba3b0c8bb8ef90c7a463c0df91911cee3bcc04b844b0bb246628bbcec30be6070c1438ee122ee0cbc765914f002a07828bbce77050e3b8476181bf22da0e148bb8ed4a33b025c2259198a28f070c8a3519b81d6453a8ccc66b11ae1f7c41a824ca32f3bec8cac2a71d05237e7618203044e08d475b8ef70bfa07a48b9824c8fe31fc446f5193920620b28c8c1c3009617d40f0518f9df21b6c77b87371dfd463646b866aa3171b9477f48318fce20c2466c5ab0fe223328c4c2570386004c0f191879cee17bc13b8ef8a30b18f412551838d22460632286470ac545fe162917d905a240c41f41ff8b9600b40ff802d22f7049c17e5179838617cc38581e3002a0b528bbc73b1dfd45d673b809704ba09228b9c82f22e3241441b516f81ce0b22425c7eb109545b604b8267067e09248ae8860a2d7112c60b51698386078a8b3c8451206214a8b2d15d0fe945160e19144a2c70ebc02585f507a945861d7804b0bea0f5a404c1bd03d11fb63f68808a2bf070c2f481dca2bb240c41a515b9df217bc0f14847905e24144235159800e0b2a8abd11b03091fee45b87faa2ab14ac27651538fee454647f8880a29f1c2c16b41db8386076a8a6c8db229723fc41251498ca6029c12a51478be61c2c16b801503c5232e3f388cb0b55451616882d3002a16c40f151438bf6185a8a0ce77227f0334741469b8a52166234bc6970b5e1a6a89ec1bf00a607aa89dc915102944e60e4816f05ad44de02885fd03d544d60b880a70ac51ade2e586b70d2944ce0518562a26315e42c985910f5a157423e512f8af2134c29485189d5b08441028eaca25b15e429987d50b3544ae2bc84b3086611fa894c16d0339449e2bd910aa24b10542038518a24719343674429a1e206940bac1750059108e214850b084544861d784e70be20f6288fc1c30bea078a326c64d0c96158a88ec53902b9446e0b781710059446629c815ea22f22ec453c90b114d44560ba80a8a227242c45d444f885a113a888c43b0909443e2be851889ff141427f879ca21b15ec1f18433096211fa885c3e3090544261f18579096e11fa883c579097a165a882c43308bd440e7488e8b05ba3a3a880c70d05ad43fe1a68186a1fb04d487dc815122a202a87cc31f21ef14ec0af50f58aee059c3ae818f21e71e740b0c81d118624720abc1610a1a055a878c11f02e60692877c6770d12172a876c6790d16172a875c085084943a61ac90e2a1cf15c428e85650b1143960b6819ea1c704540c650e19df61b5477c50df8ae212bc292858ca1bb159c2b884a50b0b14942c250db808e078a86cc1bf0656092a86bc1bb03a1) (ReplayFast.packedGroup 6 0x322434ceb7005e078c11a8ef70bfa080c43e8ec3037e038c4028e77012e093441b87e3105e44f474186af1dc2211c1c090da908f1abc770802f0406038c43e8ec31d6e078c11a8ef70bfa201487a87df107e0b1436b8efb1cee033442388688d5f038c0f188d90d5e27c460948d9805e080c071887d1d863adc0f182351dee17f440290f50fbe235c46782871df239dc36d85cf233a18643358ef307e210fc8b146af8d5e078c46c82e9228923660f1887d01c6201476181bf005e3bac15588d9227e237a46cc35b18461af4440c2c3183d201643e8ec30c6e18f431f8ef91df617bc46c88811cee3bac4028ee11dfe1e246f0c6e50d2527c61cb8efe91b321f4761863f1df618f477c8eb7005e078c11a8ef70bfa080c1438ee11cee025c4238eeb054e3a0c6f0913c908f21f47618805837e0cac1c0916c8d5f3adc01781e3046a3bdc2fe887d1d8606fc1018ecb0d5e20dc3f1882f03d244f41718e831dd6211c7658eb7005e080c43e8ec3037e078c11a8ef70bfa1abc41b87e3105e07a41718eeb227a3a0c0f5804f11c61f9c1538efb0dae1aa4234880501911abe75b802f03c608d477b85fd10fa3b0c0df80e304061abc1988eeb22ee220643e8ec30c7e456a423c2a711b11abe0df824b0492169c002800b03d6211c16641e3805e080c76a8eb703c63bac16f838310fa3b0c0df8de503d227c441641e3a2b2078a170c0e30d5e304a0f1c2e1005e090c2f48ed501c6078c4408c12a1eb06fc416883503d64386002824c8d5f0da48a241e390fa3b0c07181c306fe0e147708eff03c60d3c02587891cee3bcc77c90e10bb24672170cde51daa21f475b8ec3037e038c017820322b23bec31f918703d207ac89e82d905c200140278e83049a20d441b87df0fc620fc47186af06fe0e147708e99050e066c870837d0f2e1a9a357ce8310fa3b0c77d863f005e0d443f381bf01c6080c16290e1050e3bfc7708e771d32066c1c980c916ba11a435790f522d9461e43e8ec31df618fc0df80e3105e1f8c41b9177a27e09328adcefb22b30a9c8a0513f812e39da86dc2a71dd5379675b86011df6168c0178ed510fa3b0c0df80e3040639dc8a08097054e0934775883507060b7c4f8c7df10a60c32434d1951dd51f9e6f289f10fce3b2c4348023002621f475b8ec3037e00bc10181c3046a3bdc0f185fd0b6207a416c82d49bcb21a4009802f0386090c2f481e293e321a4049801310fa3b0c0df80e3038627c23f3c8690126004c43e8ec3037e038c0e187e713e320bc3f18837049a18f48ad47e781261f9c43e8eb71d8606fc071802f040607a489e82d905ba0b8c7418ed51dd602ec11a82a71dee3bec36b863f049a20d441b87df0fc620fc4718de48fcf21f475b8ec3037e038c01782030b4616942fe824d1dee20dc41c82350fc61f9c76a882f109244fa434c09310fa3adc76181bf005e080c4348ecb13e220dc41c87e30fce20bc42490db0b4a17f477b82351daa44fe16e915903cd436e43e809310d23b2c4f888370fc6238c41788350fbe20fc75b8ec3037e038c017820303d244f416c82dd05c63a0c76a8eeb017608d41538ef71df61b5c31f8de58d4e0b143cb837f06f927c643e8ec3037e038c8ba824d065e18f477082871df121a643489f11dc200bc049802310fa3adc76181bf0406070c73b8de103d20b641684de190fa3b0c0df80e3105e1f8c41b9175049a0cac31f8eeb1df60a9c89f486993e23b84049887d1d6e3b0c0df80e3005e080c2d185f90c0217f41268efb1dee20d441b82350fbe1f8c76a883f10d20e1416286d11bc23be43218e77019a3a0c05f82a70d9e3bac3cb832b05be0d9a6f0c87d13e2195c14749f1805e024c011887d1d6e3b0c0df80e304060a1c77c863d049a20d441b87df0fc6214c41789f105b2237c0f481e71daa18040298efb1d060a9c7758383061927c60e182d091b318fc77d48b59d320e6477f488193e23a6243ec8d9038637842f481e322820a7c14d8eeb10fa438432488b490fb00bc6f0822b1d6e21f476a80e304060e0c4404de191b221f476a80e3005e3bdc121829505323bac77d83830dae304c60f87d70df927c61c98efe91b321f476a82811dc20e1414180e3005e080c8a0829f052e0a6c8708eb71dd62206162917d0fe51fe63f980531dd61fe40f5487d90fa22023f0c7e1001d220601782351dee3bec36b80e30386220460f86f90bde19240f188b580260952440c02f046a3bec440828105063b8477c86f91cee468401782351dee1b5c4f886390b9e089c75b81bd01c6070c45a833b07024694775870105d20b4a45ac02f046a3bdc2e780e30406070c65088d9062a1db4169870b1df92206017887d046a3bdc77d86d711020a0c37c8c909103038c608487d853e4502409c5ef0d2520160cd8e98900706f40f481eb05c6014c775829b1d051fe630091b68fe706f416f81e903ce18040298efb053e3a0a381c5fb077f1b5c30b41e18ed61a4c77f86d10dca1bb477d91431ded038e0f080e285eb23e447f88da83c339dc12b81c304ba3b0c324918904a907760e190da81cb116c2b1402f838600bc12b81dd230e00ba071cef904ee39da017d1771dfa21f477082f503c20054017804b008e39dc7798e8701c61db477c85ef22ee3bf40f0801503860394380870505ae3b2a072c87d1dc2)) (q (ReplayFast.packedGroup 6 0x3b0a001c00d1d9600bc75581bb0fbe0b3400181d48fbf003476587051bcd073e0e78eeb0fbe3b841c087e3108e21220eac1d50bbe379a3fcc1cf1dd61f7c77083810fc621a23f9c1cf1dd61f7c7708381001a3b2c0178eab05b6085c4698823120a215418647e7918620423efc7e3039e3bac0068ecb005e3aac0dd87df1daa0b6c10b88d31042240c422916f10f90b260178eab040a003476581cf1dd60b8c3f181bb11a62084481882d108a079c00382c88fc7073c0f4ceeb001a3b2c1988ec311b6073c775800d1d960cc4761802f1d5606ec75b82e3040a1f8c741829f1df618040f4882d1206208473b802f1d56081413788d28fc700bc7558eb7040a003476581cf1dd60b8c0dd805303ce20b4481882111f6234a336c1bb066209948c241d38376074a0e7c1cf005e3aac10b821b116a3b520e7c02f1d5606ec0e78eb7052a0a8c1508ec31df63a0c12c8837107223fc41288d2839f1f8c3368ec3005e3aac46981cf10423a0c48182a70fcd1f8e3368ec3005e1f8c755466d801a3b2c0178eab053a3bec3008803105a240c41088df11a500360178eab0376003476a821711f643d44108903105a436c75b87f31dd619b4761829b0ff23a0a336c7f31dd6436c75b88fb21ea2084481800d1daa00bc75582170cda073c8cb47f3a1b63adc47d90f51042240c41a882d001a3b540178eab042e06ec16f87f303d2079c76185a321c1436e47d90f51042240c41a802f1d5606ec73b80cd1d060a9414b8efb1d8618fc86d50f5801a3b540178eab042e234a436c86d11ce20ea86dc09704993bce29d8750916f07248cd48378c7e3bca0e7c053037620dc0f5859f0b46073c45b8ef2906f06ec416882f120624144108837039e168477950d980ba146277ec50b2261219e47388669de702641264e878a6e18cc3a84de78e7e3bf245bd15d1041221645b88849bcb464c4104de3837607524f8c3e5084d21f6743817d1d31186e2fe861a8fc7098c73b47dd990a0d8c5ae45a987ce00b21ecc09701610ef61d584dd077900360178eab001a081475b820305d6072410d8ef70c0e080403180651bc6379c3a4851881df06ec0e7400d87b20bac0e480ef0fc60032077c3d905d607242dc82d2801b0f6417581c9005e3aac0dd8de7040208bc77b85d513e23b0c12c887d1dc20b4c168870101c203bc07680eb1d0e00ec0e6882112061f7441a88c7001a3bec15182a51dd606947418099049a20142d4800f11b202dc77f839716b923661aa835316b1003631f85fb001921f60178eab04b223644108903106a21f404c8e83054a0a8477d8eeb0c7e43624f8c3d911b70a5c8a0487d805e3aac13681bb049a201431f832b233e3bea1ecc02f1d5606ec1ec8903104223ec46d887d03a1236e0178eab0bbe236c77e48fb805e3aac46fc26f1ced236e0178eab0baa1cfc77b48d9805e3aac13688d3805e3aac0dd81cd005e3aac43ec0371ced18de0dd85df039d0f6675b863707b11f9e77d866d8c0218fc87a4637906a20b40178eab03760b643f381e70b46180400280531df63a0c336824d0c6d19b60178eab04b218de14f8ec287b307241688eb7039200bc75581bb0046005401580e101de03b40758e87007618dc16985b10b7e1c04386870b1dfa177c0e98825104e23fc47388db100e23ec43e88d304aa19b477082851df203e40178eab0bbe378c6f384db09ba3bcc1eb83d9224a10fc77b86db0cd519b60178eab0bbe236477c876d234e19b246cc02f1d5600ec6f18de701f2136c26e8ef301ca0f62469cec321ea17f445ac7df1ded21f60178eab04ae096412a8ec28c6f00bc7558835105a3adc0dd85a303d207ac00280530c6e3a0a434c825108f23fc432833e900b06ec12c82488c6f168431b802f1d5603ac743803b01da03bc01181c90376379c16985b10e1a074c4118825120a23fc42087f710ca201477c8869047e2edc4238ec30c7e3bec1538eeb06560d4c1af8ee117722cd41ca819e90d300bc755803b037616840e9882511fe21943fb8823120a210431b8de7108e3b0c31f82591df609241538eeb06560d4c1af83611dc221a41cb83950f5e067c5b64869994a1d143d74847805e3aac01d829b04aa3bac12b82851cee3b841c0834501620b143b5843f0da21a42402c63d0c723b0c14f8efa8fcf00bc75581bb05b20bac75b820503d11f8e00e82d08fbf1d1477f46af8a5614621a0d1250c69078e371863483c3019410040e380924482017c02f0406038c43e8ec3037e078c113822b1daa3bdc0f08ee1070a0d04775832b22ea20d43ef883f058a1b5c35741e1805e07840f1822b1dee089c76a887d1d8606fc0718203050e3be473b863d0db6025c12688350fbe20fc1628383019a46e477541e183c621f476181e10c7e1abe77d82a52281078601781e3044e3b541a08eeb0706078477080e3116a304a1a0c1e305424502006c24d001a16aa170c8ff11a5078643e8ec301c60784765832f1821078601781e3044e3b541c2822b1dee21f476181bf01c6080c1708eeb0656092c0f7883522f21f7c77e883f10c2233c2e882c506821b5c36d8efb1df217bc32181e083c71abc77088471d320e04775802f0406038c43e8ec31d6e078c11a8ef70bfa20143f381bf1cee025c12688370fc620bc47181eb227a013c741819b10d23bec36b86a908d2) (q (ReplayFast.packedGroup 6 0x15f43d642d783920b5a16ac1c905a90b460e482d085a7072416950f9823a43e20d1c57f034543962bf90e4833b15fc0ce419f8afe067a0d0c57f03411ebe2be87ae8f6715f43d952598a6249621b5c1a906d548663af9218a3ff0db48ff5149838e4522883c531220d43c62bf90f0a50b00b447d811702b14a0e1e28460a5030114230527f82da49f60928375034b15fc0d2527b8e4e1d3a93cc3e50a3149de1db83fca4eb062c2a5846ca4e700740855271822216162928571026a477c2c2526f822249b629287eb21cd49ae927921d07a949a621984628fd71fac46251a7821e469a933c5370f964996316874aa4c71cac391916ca4c315ec1f18518a4bf1e5c3ab87db0ee618b43888750a4bb217440b525b881a146292cc579097a166244cc8c3113147a62bc91e8a4af17a431a5255823a05722c4c5710b11494e2bb810f031948de2489236a4a3477409a524f8ec61d842e5524d8ac21e4a446c90111191b8e3e586e30e99492e8ef812e8ce319f4338480f901e240443a8386a49313d476546718ce2172a885c6bf221523ce3af837b11e5244e48a857512261e723d8c57d0d7a1ec2923c3010e9d49163e5875f22f315f48bc52438eba15d41b087330f3945168a2924189ee13d4879523f863e1d4a91ec57f06f21eba3d8c37b0f6148ee44d8888a21715fc063910a89c3134427044e989d2471c1e38694a473155c28c523787ba1002276c52d09d948d63938c1aa467181428c52318f6e1d3a917c3b707f53bee2bb8efaa3a7043c09946e38dc61e52871c57706ca438a43dc3e323a5200643d8800a45b0c24558522b9016226e48a889aa453180c367413780e201d455b412f826e13dc09752278fa23aaa912c74b23962072479c57d11e5488e8ee8874a443126462d44ed89a613b28e3c4d3238d075626981d491e71ee435e87b091e323cc478521f8a1a1d3a90ec6830f19486e30e874aa43315f43db87ae89db1c9c27651138f96444a90bc4b9224d1f8e2bb87e28fbf0d5408783870fbe21f290ac8b510e5484e1b190f38aea43ca765c5751d9548463e9839ea41f10cc2b151fb8ae215a43ab91fa9fb71a847ed50f3a1e60632906c105023a14bc0ad51ff8afa1ef48ff520b86760e1a904c6d30edd481e88d817ea2ab134c8aa485d92162172902c4d1076e137a427c915109d22a648a88a90a0d20561ac88152389480e2a690da9d5715e426185310b2d205640a833b1d5521e643d8878a403246c450c8f3114147fe3af87aea3fb01cc09a51d98aee0d948ec51fb8f3a44c42c451f98f76166a8f9c579035647ca1b5c16d06d547de25591f580e6000a8f9c12506ea43928f8c0bb005947be26e8130a3db1d843c751eb8eae436a8f4c4c10b2d479e2818130a3cb01cc09851d98eae476487151e38a4612ac2c3519b922a244c88448c190e221dc48a88c3102a23048cd818c9df73bec08788c5031a207e43d881e85cb0b94428c90110a1478609991df917a4776480880ea3b70e1c3ae816710e220d648a8834a3b3058486d47e38fc60632484c90b12121dd28ebc87110ee24544618815118206342a08588a3ab0d6c75bceb7221123e638b886511fe23e28e9c6bb08f947462be8373033e15843d751cf8afa0dcc8725159a2b220528d3c5250ae2059c8d3818ca39b1d9c3b285caa397135c3b2870ea393134c27651c7878213a28e2c11510f9470e2b485711172241c2c586dd0ee947062f18692a37f0e147e751b989a613a28dbc8c3118146b607582d0a34f43ec09951a5821e21f2048c57d06f61af43d9408f811e004404851a18ebe0d3a8cfc57d06f61eba40ec6251039078e30185e303c5466e27b8588a32f18448cac3010ea546263908729230f1b0c36485caa30b01cc1fe51798d7a1eb28b7c7bf0afa1c7c392875f22dd45de3a985e50e5945d63ad833b0ee545be3d6916d8d621ad42e5515b8a76056a8a2c5752289456648a88b8906b15d441a436b8afe0dac092819ea28b162445c8915106b20544898834902314ec40848458aea21128a0d0e7070e230446188768fe715e40d987f2a27f14dc316875290d315e42998868a27b1d5c87390db226322e4890c9151225445e31686fea2271a0c3c851098aea1ccc1ad879ca1eb22e487350e1820a060286dc5750e660d943ce4869836a21a277dc5250b113b2e3ce8eb792263aae48a8871070d3a0e1ae8577108b15a43068845121213d448588bb0b11379e399835b108923ee08180fd0059237e2bc87f291b70f8c21348d3904a1dca45ac90b121121f62bb835502ce0632434c7d90b35212641290e6908f134428e84e3222e439a422c5750eae18343ce88379212242c48b4835831a14143ce47f38a661fca416c11902b520968898908903b15f430e85cb0ece1ac43d64811823a056a402c4d30e5219342e548038e3e1c942e547f9918620723f9c7cd0b351f8e1c387df902a2454438469b823a0be2306c7570ee50b262bc869a849714b43a741d1807e07420f0c52b09d507561e084ea839f10ec884400d8c1a1462005c1c50c1a0782001c02f1d56237c3f1800d1d9600bc75581bb05923adc0018ef70436234c4108903106a21140e782cd001620140ea41cf805e3aac0018ef70436234c4108903106a0b2475b87e30376169c12581d480071fe43f98ed50fc6073c00141d591b6) (ReplayFast.packedGroup 6 0x149462f4c698a42147455f4c2f985e12bc60e4c2f86422ecc18c8301272231a42b6830103524e5c5598b47185e01c40878584a72f15b49cb8ab098d330cc5618c6902224e66038926ca72f30749cac0711d594e4e443882aa7232af46318c2d18be01c42b48eac8d8f18bc3a646c18d8e1b042e5538f8bda0f529c6c3ef0a314ab608a92aca71702e496b53898eb621ba9c3c7330a0e24629a0d34103154e164658864a70717c41e853818f821d3a9bfc43708c94df68db8588a6f71a0c33e83d4a6f303cc0ae5377823a057a9bac3e308f94dce877924f0f194dc603c811b02b14dbe8db858aa69301e408d9348a6db10b4437536b8abe118a9b4c0b9031d4d9e29d862f064a1d4a9b2c3d70bda118a9b1c7cb0e9d4d860d2935f81760304016535d896a10cc964530187ba4c029add3090f25441625a9104a31b16ac8c653598f7e1d4a9abc1f100cd4d563db875f0f594d4e285851702b94d4639992bca69f1fbc007534d8c52172a9a5c43309094d2629d832502b94d1e2fa91b0a68b228445f53438232057a9a0c50308d94cfe2459296a67b0ed4212533b86be059c947533982364a1299bc6a1266b11c423785032667152c0c5533187c6132a997c633265b0b045d9532ba242226c3ab86a10f361404238486790ce4472994c6c90d86200a993c6430d294c9646788af0d4d4c8e1bc819ea64315743c9531f8d3a1e6a98ec36324a522462ba81110e66224448e879aa63711ac900879aa633242c1225317821e02e409892e3a3ba4b8a488c71d1221030e0619128a62b130c2988598a62705b4988c12506ea067a987c3dd01724b8c4468400a61b22341fe51e78806100426e91e6a5a3114c2a4876e90cf14dc28b842525a21d423f4c8670fd14c2e2818134a613157423243c78a561ca41e391b8a33f1d7c8cf53078c6618a41ea52ad82ce4ab2982c05501114c0e08793018172235297fc9190222141a97ec7110e9d4bee3d787ad06a21a740c8846f25f3228440d52f7a49e158a97ac7570f354bce3088400a5e310d42e552ef86ea4a8a976c5490f354bae2a6879ca40744ec89090e3a406438a974c7bb0ebe0ddc3d752e78a52165a972c04101114b8e40c889f11a946768ce8562a5c30d9496790daa5bf14b4276872701e646e409883b525bb140c1fe447b8c9a11ec21e52dba436493c3c752d18e224b4296cc43708c14b5e1ee846c91a3185c45588d0a5ab01141e952d38bd61d42968c3b509bd23d609388f4a59f24743fc8190a59b14cc3ea8596a59714cc3e68596a5931afc24047838f06158a963c8b92276062a962d1310b114b0e27088a7258322ec2c352bf823e00b295ec7570f394aee1bd9218a573149416552b786be063295ac6110ea14ace2f883d4a56310cc23e52af81660f7423852ad8eba0d7c87952ab885a11b2954c54b08d903c608f80f0a54f179c1ea52a583de0ac2951c1ef05f945ee0fa917aa54307bc121529da53a04d288fc04b223d4a768ee929ca53f1d7c3d7529d917a0b2a94dd13b253322e41655297885a11aa94ad1b9252701241ea52758856195c231527183de0bda92fc4590ac5478e350846aa3af179c1e8519d886e00b289bc3e3083d3ab61839270922b1c443b7490b808201142754905824e240e02d851892030f348dc48ff8bd61d2a47ac121005923a6246865d11cf1134235889b112923863b5925e900b1c8440248d58ae649d2274c4d309d11ade32186b6919315c48eb48c18ae22302214c57f085120763df881c908f159442348c784d6467243dc4b910f5230e2b891e283a317840e848ad841e3ab22c6c215226d063e2bb818e83cf06f40f342cb8ae216320e0c1c105950b360e082cc83d706f40f5424d837e0932124c1bf0491093e0df824e87770eac1dd446d8ae611b2271c4d109c5137e26884de8b1715c42c5479d8aea1e720c9c5770325062e2bb818a832315dc0c8479f8aea1e7a3cdc5750f351e8e2ba87a288e715cc23944718ae611c2235c57308d511be2b9846e839b06ec0e6454f9186153a448c8c31121223e461888e8fcb23fc3f2485791fe215a455c90511591f8648287e090ff241443f4863920a218a411c9051045141e48085068e0f242c38348939216224a44bc90b112d21be48a88aa90b7245442d47ef90de1fba459c86f11d122c643788d4910f21bc443485991ce2162403c8e7100d16ae48185aa915f240c470470791ea1c1a2d5c8c70b5522b646485aa8a9f22cc2a748ab915e153a449c8b10a9d141e4558506912322b42834431912210c23f7c8930861003e3f7800e8fd31fa400747e58fca003a909c75d02ce484a948c5fd03db06f40f6528f822a06362bb818ca51b14942c3c5710b0d471e29591c6a51705b40d38119033d1e862ba87a0a1d315dc874523f8a7648fa885c4b922154a260d491ce90230c7c40851ad839246b20f0c4d303c147e62be91f8a50f0c7474351298afe44a28a7c1c9229d44462bd9110a203072488043d1875e0f421ebc3af07ad1c3e26b870e81e3136407841df8386077a100c1c5040116762bc859c8b3715e42cd45998af216622cbc5790b2d13be26984ee89d7134c275443d876610f21e9c3af07a50f561d783d488ff15ec23f43ef87620fba12ac1c704a912062bd848088fb15ec23e44838af6120a242c57b09091ed62be87b48f5b)))) (q (q (ReplayFast.packedGroup 6 0x121c37f46b78f9e1e5434186b7073e268424384a509561bf43168c468d6f1f3c3ca867d0d061b8c4d084a5093226b44d786b718a52d3e1a59113242215944d08ac3894a305a4dbc4a50956311a4dac10f0aca13442b88c6d18623104399875d06ca4c740b38817103244ec3fc88930a0e22e448e842b07b6313c3d1848709321a7423e8c5c9367043c929819102ce02e461d49b1808a46c2497c3b30ac524b6617834b0f7a1d7c3c885eb18d2486438f87ad071e190c56189b113662d3c496892f22da2b024d9c9b718ce26d48b749b1936626c48b78c60969f06a42b28c1916a92b0e29b913f0ea626e44dd8eac957f0c541cf495d8d7a1eca3f4cc13035231a4271895d157a2afc5618ac1150e15943f48ac5169b4eac55a47e98fae159455a81670eb62d343f48c43156614dc1b68ab70f6612ac461869d0d7622e455d889b07ba02e42384b4d8afa15942b884d1102e44ec44988b90856313c4618499156e21ec55d495d982606a45a2895d169a318c62f8c650ad24eac61e4b4d92ba2d345a78c1c986f0ed42304c338fae30b618c9390969f15946118b4f118622e489d93a4969f4eac61b4b4d92ba304c0d484e3169a0c645a88c6118ce2d3c5a94b518fae44fa5a7c3190aca2d4489f8b4e96a31f5c5a7cc6d275631025a6cc1303522d144ae8c69169a318c62f8c2d18ca1ccc1b291fa969b25746348c1d09c6304c5a687d7169e44fa5a6cc6d18d644f4618495d982606a463484e30f862d341b687b312ba2d4435e8b5296a31f0c3d98b510d7a31825a8c7c30f6630745a88c19895612646194b51989e043c3d988b922762d440b3818b0172307c35d8c189867313435d8c4896a3226c89d8c3718824c0435d8c3a92bb1f0c1b687af0eca14dc4ae4b4d982606a463484e3169a2d146198c6318be312c6168c3d0ad22d4499d4c33981e304c3e18c33183a12ac60a4c3398664cec89d88b9183a313e2b28586987f1aec23e4c33986e30fc87388b92276226c9dc4b51a27622e44614b4f969e303a5a6c7c3035231a46278c3316a22d4c2b2913f13420e3c24c87b30d762d32627c7c318c6317c6308569227e26841c792210d761eca619cc0f021e14dc3e18b4f227e1d4c620863326762ecc40c8071060e49425a7c10f06020c845d98071026a202c89d933b18211c1e8ac90e689c7304c0da8c1d1826138c3838b4f16af0c643e7834b27212d3e6348b4f156e2af455984a90aca06a42c38a87117244ec3f44b558b0e22e489d889b265d2d3e0d490e316970dc490c47078e0e30724d3c4dd241125763e1831922ee1d3a4adc3370ee51c1e3838ab08fd34cec55a470798261fa438383190a1a0da417e81ef26591c1e60981a90e0e2d3c61690df117244ec4d34707982606a4271857118d213442b290e7117222ec45e9121116a22348ee93c5095e2d2c0398c3316aa256c4ae939716ae044492187570e6649b445491fb0f360f7c16d869f0e0e1c4c38a91e70b561b4c430833f0ee930ce87388b92276448460984e3278a313c9d68c32989f304c27193c5181e44f46114b4b9696309c627913d18a14f1687388b9113644ec0d487c3095e4cbe99793b916894f062b08184a773043c98093b9184a30ac9a7c16724a60d449a753b9a67630ec9c2c371269f1b343d9532f9696309c99d8c36a56f180c8e647e989c631a43f48ab098df07e40164c43925e24b43e18ab526762acc1b689bf863226f63d787b30cb626963a987670eca180c2f285ca8fd3269495b8c1b182606a45a290e7117622f48ee810f095e223445a8897117244ec2b282d90ae2304c18c87e9263a30dc9e08c428fd3043c44d913b09a2314463789bf137a3114039930102ce1d6c09893b9031621bc3b780f701ea1fa405a80b70cb24d3a95bcc130352438e8718b448e0f134445a88a709be1dcc38383b9270a0cfa871d0df117244ec087932f224244ec8718c4502ce4ada9e1c43308c94f063ab807324da4ee43b9833f10ca215c9dd53bf82624ef60798184a7731c4495a91e6934b304c9dc89a4a7770b0418653b986da1f0c18c87530e9e1ebc2f293b78eca1cb24d2cc13035212bc86f88b9227626945a78c2d134f4cec61e49a58f8615944d0874f0ea62d142f287c3021e30440b3818d06a20d7c3d787b3134a269c36491cca76b47343d653b3a1ce4ec61af93af82ce22e489d928e89c714dc27153ada1c631ba756c61f1005267648c90e289c7304c271899d1d594eae0b383630eba4512756cead18254ea60f7823c9d5b1f3c75653a5a63a30429d0c1a916894cbe61a931d18493ab69978752985f1ef43af834b0f1d2676160899c93430c04756899d86422eca271c4e31835196e3e1874e89c730846098c69185e2ac460e8c1321ce12bc45c88bb227606a45a293a1021e229c4ce89a10ada0fc432d84df09c6062c01e80f5016602e49d28c19221a305a315c62b0786107a9d3c01322ad4e9644b88b50fd14e8e09281a5054a0bf2999c0b9266611ba9d0c711265e1d429cfc6330ea5196e2a681670cb54e760c5939b82c606123f4c65d0ef21dbc2a685490eb6062c229833f012a02dc3f44ead80e21614756810f272f06a45a34b5783522d5a8a8c0b90315196e45a88a70ada137c27187730ede00f419f865d0cb621948a883baa63b059c98e539186d20e7a634cc69157a) (ReplayFast.packedGroup 6 0x6c409b46b38d721acc2e554b183de0bea2c6c1bd0b1952be0e382550b8200b2a56c51d0d6d52ae0b39252a95318bc3ed549f8bd208dc02181dea91b08c4a4f41fd84a609440fe948d0401182e154860b0d9d387e30582009bbb10b43ab94409baf377411082171bad377670f82191bb9529e20e808a83fb16ec0fe802c98df094463754a58afa15fc50d8a4306c625b2a50cb93076e2e326ffc0b91bfd524e2be857f29265284a4194a3a8fe2e6aa50d4930afa15fc5b88cfd1c4b0d8c66f4e1ba942386c10b8e24a94308341028e1e918f1764463549f8c0e527602c8200a93718f41264dd99bb208141078dd69bb3376410c8e1aa8f318e43354e038082022a6eac57b0af2035c06d8dd51c061bbca3c52ad8e664ab2a4cc6d7058913161f884c4a92f15a49d547178bbe1c1438b54938afe524ca4ac35d06b60d5c5b754938afa15fca498cef06aa2df2a49c57d0afe0d4c1ac8b8aa92315f42bc87850fb5523e2be857f06f9523601085caa9171d5c8a2548984a202a2a43c565275552161b18beea9070d941b08b7ea9030144a36547f86be34b2a3ec2df1011026604c824ca8f701440f65479883a1332a3bc63f049951d60499460a8e71b5c2fd8618a8e3014ca36546f86ba2f7aa36c60103d551ae368944ca8d319ec2e5546780a617f40f54c4f8a3a313aa32c4990595518e4588832a8c30154064545f806e0732a2ec5350b35516e29d8752a8b314dc29d808ca29b176ca2b914d0cd5515e01b90d6a8ab025c12654538362061aa28c3dd092211b2a27d44f1b2e12446d94d938946125c2548d92a89f122c24e8d9ca89b190c348544b8a5a1c9c8dc5449817a4452a23c4190bce01141eb48ff8bc623faa22c5230922161aa08c5232821510e29182caa2b313cc281858722b20632a20c4970d4250fc3cd84f50a02161c9a2846aa87f246c48e88a1236e11ac2798586a87b04140bf543b8a4612a448954398c521d427fac0450bce10641ea4ff19fea1b6c7f85437820a13aaa1ac5ed0be21e52752c21b042208947525433a86640841378f64a86709b41398f38a8631aec26386fea01350c48048f3f04ca3cca804c26b201150c67b0901f04c6412a130c26104ce09e480642619e8e098479b542f828a021aa16c32f20a530f628e8c3ca85712cc2cb500984fa4022816cf3904ee40b2821c3311f894046829825d1ed54016802825f04b24042802d04304e24012a14c5ef231d2c6e25284af1635509e0d493fea84b11bca11c53d0b0d318e3188c62a843159c2c3541f8ace128c2c3541d8dfe11e437b541b838a070c11f5419808e012c275541780e632ca35bc6b70b1150562b485671979504e3308c20a82315a42c3540f9036228440c857701720f74283854308d9068e0d1855f0a2e1212a06d0ed0f21502e169870d0f5d47c608f93fb21ca05b40d08109024647c2a04c1f30c1d501e26681d5099543c68789407034a10a42af83eb08fd501e28b812308fe10ec01654058906120428b855f0349075629581d4a807191c21e54018212061a9ffc16d03054ff688d818282eb047c0d181a1024605d29fdc16d02fd4fe63ad8772a7ef47343d7531789564c5a9fac5250b114fce06b8f72a7e316c416953ef916220aa960c89725814fb63ae89128e0f1c1c94753eb8e6647ea9f4d25d06654e4e0d493e882e74e4c1dd40f182e603c208fc11f21c94fa61a5818182da06029f3c68f0f214f9623c84caa7c710b423753e18d0a1e4295fc123257d478e24f842d07ba478a9efc0d1025d4f760eb802ca3a314348e853db86e61eba9ecc3370cae1dd29ebc65d0eb61dd29eac0c703414f4e0348420a7a305bc21e856289c7138c0c953cf8d3a4f361b887b28a9f153c487522187ba48829e5c255053e4f263b387b4a7234f249c88c82a7934f1c64a835f16d94f1e1b0836516b54e469c88c70a78b4f1412c826f04da3cfa9e2d3c51e6209cc80453c584ba096c79953b981d204a2939c01124e54eb602393a58be645a29cbc0130046042a9c8c36316b10a2e342828aa65f01248d8532d89721bf298bc0730b0948860399316a42314fc2c452098d9e0ab28bbc7331227244c2c3516da3c24372882c1110265438e5b58c8106ca3372756d1df0b1139ee1db84e08b3b12ec2ce4c6b8a8214fc87942e58e660b9448c4c69866e0602632cf0b01ae39ea631c3e30972109a630c4af0b15317e1ac811511920e1a0f0c3c90212078262ec4830a16165a628c7f10cd531368ae824c98971a0c8824c4386322d42489c913117130f68ac8c4e98631a0c22f4c198a6e18b420f4b55916a205a5a7c01301112b1618c874e958702840164abd86e648624dac0c7090926ce41e824c93432334035800e902718cc26747e98c92204a09bcc13036a04da271d2f908e104de2718c13026e1fa2496c4b50df504de09b834b183e0c641b49210826f31a44968c1d035204dc55e8a8715661b8c5624137826e306a371d0e70d6f480c45c413783522d143e7834b136a1adc1a8838f1342157409b87110f021b8c2b289b3102e44ec45388b909be313c1da848708bd26ce0878191136602cc35f84b5090104de3ca874d0d0618bc31686ef1766023c09b89b70005268688986e38dc6494c0b38c108dc744ec45c8ac3189d1ade4da87cf0aca0d2c5a787610d6e1e0490889a10e7e)) (q (ReplayFast.packedGroup 6 0x579e1ee95d09c4b0d9471255e5876e325aae6c42d2b99578e2af847cabc31af43668dc2abbf04140c255dd810a318aae8c0b9085a5742aedc4d70a31301e15e8c0692b722d44ad55d992160572aebc5ed07a156be1a695aeabab15bc8ba55d38a6212dc2cb55d183224be4ae647c586ee1f1290ad175242a0e1a329c6530879573e05c842d0ade15dc0b383550eb6063c27c881709fa224aae6c48f08d94e2e250842d2715572e1768518ab9314a48e445a9876216a23e8c7d127c14b4644b88b525a14c0e1ee9302ab8f0ddc3da55c586ee25723e2c7c512b9570e9808c8a9dfb129c057866108a516763e286bb0976167477e859689f315dc21680b9091e43140c584f92b83224c40b55bf8f8a3aaaadec3b50e22538aaddc7a50ac556e631886f8ab6f0ddc3d955b58eae1d6c69655b3822a1f8aa85c42d2a1524261c387e310e6153448453e38172062c97c93e2ab63157c0c255af8ebe1ee49f055ad82e2158aad5d5ab1a4e0d746ab55ab86aa0d8c6c5558d91ea5632ad4c5570909569e0068200aaff16b4abf5209838a4822a6fc5c50b820ecca6f443b876610ec47d490582e2156c08e95152a3a241447d46eb890a1bac23f55a5823a0bf2951c11d25454d1e0259346ab471b9c3d655a1876e2bdaacfc0731d455676a1a83d0ab37058c9295599808e558aacbc0eb05ad56561f58518ab2705c412a55918a52472495994faab1f104c48583d4ab1b0f9c357558b8c92095222ac1c3038e0a22228c4510a7a1152ac4d58906c60d7c68d55899aae0d94674554daa9a323aac3c50d05f54a9e20892a6ab0b03340c555838bda191c34855818c921a42abfc5b70d2155f6023810aaaf71db486755798e121da2abbc1f1047d55d605c846caae7015404355718eb61d5c5ef556f85822f0aab6c1ef2ad70bdc17e812105ad45460879150aad31d6c3ab8d5aaacf16c42df8690a71315dc9c4556589165082ab1c5ef22d155361b18cd6a2ab17cc8dd47c78f8e5532277d15509dd267640c899caac30fac242555f871e3f72aaec57b07c61abaaadc0c5005955663b786570525555e6d7931d1a6d55560398d04aaa701cc67055518166449e25c9126aa9f338498e8d048ceb19d42e55431a8621bdaaa6c37112b9552e25c86f8aa930da41ce4c6f856231bc157554786da1f1c4ae554586e20e82aa1c665015e114aa84c4b92a1145b6088916caa830dac63f5331884a4cc4211553f8bda4cbaa9ec059011554ee240848507c6133a9e4d44d27921a425fbc07317ed13be8b184eeaa731294a1055378e22540e2979502aa6b0c54950539d821e03cc9ce44e98a5613a2a99d1d32a63477c9fa5495821e484aa41c35906aa33ba5c5d49529062e2aa97c33b0fbd54b629884b711b541b67e7859520d954ae15e82b7176522ae45588e2a18b10b405c818b25f211b2857d0c51f4e1374857552982020424016552786760ce461055258cc219946ac529f8f764a7aa91c6bd06ee0ac2904c5bd038e170c904552182e2060aa8fc2550b5e45a2a8ec3b109aa14629e8c02309b24f42a8dd4370a5e4acca8153398a1a4ce2a8cc56102fd545e0b8843b015154560e481c505f5544e26b82d705f554462b0877f0305543e1ae835716b5520e1aa9482aa1b416c830832f2115542e268856b1125542635f9374aa0f1a843d0920127c54e260b39388aa0b0ddc08e831b254525a64b38969005925f64be897f0059056608d807b02b1540e08291c8a24f1afc89355018a6212dc2cc54ff8cba19945a954fd8a16166273dc56b1cf553562de81c5038e170c36782aaa9070d4c1ab8b7c9bab03346ea514d84fa45329ebc56f27ad4f2e05093caa5c30454970545586425352a27c35b290550be12e94549b27364ca274431808250ba1d6c3ad08611fbe1d687eea9e315f4a7854b98be252e2a24c75722114e0621d9448a64714cc9c0487b824a4c8a0e8c57d10f506ee0dd81d0a58714742b292c2a9f714a427554f983665172a7bc75706ba4512a6dc33310be21743fc891729b51abe26986aea9eb44ec2bb875b10fa059c27e886e88f7158c051847a905b069c41654f380b610241f748e7885a239a474c42d0ade23a2a78c4d5076214ec28c54418eba5102a77c33b27ad46fe1c091bea9db136c52a54eb8a4a148453554e98fae0e9aa73c52d237153961a8839ca9c714a48dc54e186461f0ca2d54df8ed2158a32dc3230a76196a85fc75d0eae28ba85ed0bd0daa42fa752c565122522b675288ad1ffe086475c54dd875e0ec429c8424a9b7059ca6cc36329af1e740c6c505031953563178242a9a701c42c2427b8396402413d8260a08f09641389046a1d714e41d783b10c6243aaa62c57d29894da61b1936894ab0ebca2589e8948b121c60c8c31148a122c24e8a48948b29542488a4498630ebc1d98c30a86f14bca1b54d18ebe15f4a67c3b309aa05b42b154cd875e0ecc3418464a9970ecc1d88c3e98330ebc1d88c18a99314b427554c78a76531626a83b12987047428c54c18646456a61ecc3d031952fe51a83b71471297652e8a53076e29c2a5ec7bf0f5952eea2686910c8a1eb289bc4b9226d52e627383d6a69b18849a649a58c06192c2e547798a661f049c087b3134a1eba3b8c7710a7e1de2898d131248552de94d8190a96b14fc2a68efaa967207c48f879e8d73) (q (ReplayFast.packedGroup 6 0xd2c34187270f294c0ea2182cb0a4a2bc255fd715260606242c081b911762afc45a833702fa5af4388969315f63524087889b227602e4980818b2aae15043065303913644ec57e8d392606352a55fd7150fae2afcb7d5715893212ac69756fba4061f5c56e8af506325bf41a8839e957f480c645810f113644ecb7e93012d720d446708abf17a553660b3912122761d74a6c52c9a5924e72b5fc1152d7d55d605c84992df60b2c2a0853d09e6063c97c9574ae2713dc4515711820a13b2b87c5410b15228e05c88a308dd5bfeb7f96071b7d59ee05c84992df6162c1a888b90f6a44ec44d869d2cf54d163d78351017212649a284f709e64bec2a584e2ae1b0b0c66d570b8576304ab84d2032dc55c1e1ee9422ae0b1a1c2325703a88e01141eb85f10ea131ae24c835d0596162c27b84f518d520d61ae8834ae03063c0c8854d09fd5bfe6cf94438956510ab7ec4992d695bee24c858b2d6a22e2b7cc4650aae154428c56f78d0e12fc23156f58d961212b79c69d0df95bc646184991b415bbe30e86fea3c3478416552b586024ad2b76c62f0ea5063689d91210f3e1e842a6818cadd717cc396521186ba21c443b88c9224246dc90884feadd30c743a856e7851e46f414456e5876a539a799c2771e655b8e45c858aadc319fc39656df8056006408556dd81d655f2122d34d04895b6e0f98242adb3187c3a956d7a3be04c2b6ad3ad2b321e4aaaac5eb0e59345668a96192aa95b4e3199534ada31d5c3ba4f1381ae3c4ab67c4d909ae0b52b66c7bf0e9e1d2c3178326ad971af4a5e56c9a36e57ca950c62f2541317e292830518bd5b0e40591dd227622f4b6156c788665582183c071060d5b168db87f92d874fd42a09252ad83149408783650e661adca5a854121e55afe39990f291c344fc29b88e0ad7b14b48e4536fa6de2472037c06f01ee04c2183c30702695aee3a8865f12294e7608788bd23ba22e489d939cad7302e4b5bc525021e22f48ee88b9227601c49ce56b5913644ec05c92a98322063c28192a8ad67043c0c856b18a4a57cab57c565196d5ab618082f8ad57046c0ae519d823a54542be83770d360bf416b81f909ae4672b54c4af1a995a9e346846308ca0f0c26656a58a724982497c4d5125d5a8e0a28242ad4357cc8738dccad3f02e46a4569d895e0b2ab28c34d2ca15a6e88d8562ad33360c2559697a86e0f046b35263893235d23dcc75f0f721eb435d86b50afa134c29792630a32007c1f755a38de2568ab4ac11d063652c2b49c5690c1912062198480ad231a3c3c9532188ce118c273932099f333e46098cdf19f65a3e19e865f2d1b1d6c2b495f32d1720943ba56038866580c242561b8eb6197cb0d5689895e12646885341897e1be2907c57b241d152624c80b9113644ec2a6854926815a1e99d8ac6aa1310cca845685ace62f72b0cc4330962586294ec4ab00e64a7299bc0b9266d5a0e845876d218d556e05f955a980b1a3c926818497b32f6498e8c04ad03157c2324c3781e630dc270567bacf61264999486390c620bab3fc0b9266959f647a82fcacf7140c238539da73a04c2b3cc68d052617d42325281a5020612b3bc43309624dd2b3ad3cb05552ba60b3933b15d24544688567386d22afab28c4330d1e1e443ca846309625942b38c6832cdf10cc25a8462a847206c89d88a11172508c236566d8316043c56d566b8aba118c25f96518ac21574b288184a68b1eb43d7869d06a250940c785410a96161c9a2846eaccb12642b38587117244ec44d9664acd315042c3566786da1ecab32c42d2cc702e49a052c981664b22a12c81b2276228445c9424987f10cc25a8c3eab6356c423055f9892257e4a224ef79dee409c104903cacc305840c9565f8c221b8244fc49f23c61a8421683dd113e4c6c2a28506acbb059c50c565b83de08eab2cc5ed236151fe712947f19f9592e7d982051f714dc6297937109d60f3c0164fd3ac963f4ab2bc06904855956a438cccaca7439c666565188ca52e602494b8ac9f07d4033564d89520b2ab25c3851fb9592608e837ca8df0d54a3752b389d64acc8e4533f87ba510c45c889b267d591e8c88292ac8b4df443b564386aa59061ae8c94ac7f011c0ed55a1ab422bcab1ec11506b20642b1dc1c9038a0bfaa41c35d290558e61aa835d1a7158de1079480ac6b44ec43e5633a37e3f52b18c2932c5f011c8aa562d99124434645521d8f721d7c90e562b87ba12241fe56298bda17ac8dc48a39146207c0c5562788c2118c2f68692ac4b2d543ba44df914a137ab11c35f1df558862db8692ac3f587c25484911a8d587e69784971a694a062af9281223558762af8182ac370cf43ba56198782118286cc06121b13bee2b48efaaa6715a4a99525da4ba0cd2b0bc10f022a2baa9b2d36508c123de2d588f6ac2b13ec449552383de548ab09c5b3005958460b39368ac1b0f3cb0655bd889a56f43b7560f8792583648594190099582e8c395c6ac1307bc1bb82fcac0f0f04a1b5605a4e64b92b01c50f0ac556361e081d525b25632b00c56d22e953f625994fd256157fe2598598abfb057c0ad82fd03f2380aafdc2391fd157e698688bcab1b0784ac69528abef0d3cafac68708c557ce2b48588abe3226c99955ef88ea1462af6c6cd2b8d4cf61ed933ca557122c95555eb86aa0d6463855e9822a) (ReplayFast.packedGroup 6 0x1bda339c5230ce521561e081e103aa14ac96c80f3020216a49e981308d8b14043d14673895602e4b834655897e444c34185590aa615742b087952dde1c9497b4399886a1952037c673073201bc3628adb0ce60e6403786c502ce043c42a893721be22e489d818b017202cc8868cc8926f372c87388b92276062c05980b9221a371a42ac10f02ce586466d90df117244ec69c46c5a7561d741b194d90ad2159445c95750d8a2b4cb0c83c128962c8a362d6c521be24743cf869d2cee36f46e2864b8e4e471a037c06f031216040dc867307321b1456d406f8ce606242c081b907321b1449b810f0a4a0b2c45c88bd2276477499d94ab06a201bc3e7834b0c9604d43f0c301073d192e03980712a9e59cc5fc406f831216040dc867307321b1449b864b131a059c0878525059622e489d818b016e02d499d88bd23ba0dfca0b8135026221546d78a8114fe373403780f50fc121560c48581037219cc1cc86c5126e192c4c68525059622e489d933b117622d41bf85692c3604dc1a38525059633444fe89f910a926363628cda926f12bc2558dac8c9714b4292810f02ce0b2c45c88bd2276477499d818b0172336c32587cf09da1c9c0798ac51a2a04c2325c937086615ec0b3810f0a4a0b2c45c913b031602cca558351117a477445d88b509a626340be81792d7a158cabc864b0ca20aba4c6d4ab06a24cec292810f282e04d4098830101e65af466e85690eb6586c6418da5184524e62b493f8926f149416588b922764b22362d2ad275653642b485651172510c3628b1115c218ac58946c5a9b222e4a2193ab0aca15a495690df1a02368c6d5862b863214b43e7927a873319cc58a8c950a6e06242c081b917b20e6449c893715ee2be428e856521ce12bc35b88b915ba44ec44d8319266e2bd41b482c1221a59dc1f184b1153e0a9436286cb250e18ac17b88030df71c2c396439997b206242c081b92d820e6424384af1a3228ac5148ceb1a9a10cc88696770632439c34e88b9031a0d4405f82a505fa4a0c47a4399ad8214945ec81890b0206e41bf82cb0df64434b3b84b1131a0d1c1cc8137053e3dcc12e905a931b22e489d810f221a02cc0c8835109620f8cb3b85250a6e4e74b5b80690842109c1d783c50c662f2c4c68319017e0a94b3e46fb8a4a0b2c45d88b51172226c89d96c10a6e1bec6d3833707320d2c56287112d26356499b8d489b4f5b0429282cb11721bec44d913b1b4e4cdc6454da78a4a351c05c96b9273a2f7403496d297b306242c081b92c320f040ea91c7289603cc0be8d1917b22be457a8afb017215a499596e29a3312bc24c8d4697b35b04292810f059622e445e913b11361bec8ee813100d201c45ec93372da62f5a5ecd68517ba1cdca9a4b15992a2b243398da7260622e468c81890b0206e41bf810f162a322c5ec87cf2ca204dc15d8c9097b3324c68c86731b4e4c0c45d88b5031216040dc837f0ad21d5c5ec8337068e1dd409b931f8cbe32425ecc757021e14943398da7260622f48ee8d191176321c03981890b0206e445c920318e20c6489d8b15191610cc44688b522424e74059931f08020ff43088bd906d24ea4a9a917b008602225ecc10f0a4a01cc09883b50eae15a45ec84dd0ede195cb4093bea63f0f6c280931f09092f666a682c117b12156292810f117a47749368131273a03d407b80b5016e1f863f08855277534663398c951a322b226d2c7110e421dbcab5865703de591c2324d199b4e4c0c45c9203031216040dc8d191b4a31c26d3c4af095634d26d2c3190a4a043c45e91dd111a14b46d287530c22321c039840302620ed407994c89b4b0c642bd8525021e22f48ee888d0a5a134c1c98399190e01cc09880f32d7a532439083af076a0f3cab583fd038a0f6c28c812722ad3466087961f19162c5644d913b266e4c0469a46fb913644ec675933719c919ce0c48581037219cc45c90e70df62c5455f8c431a3213dc27a852524262ca268cd0e72be60b2c24c8d0f255a5a84b388dc09a1f3464b388d0e962b1bec33988b92886439c0c4858103722c545888da70a4a0d8caf995751b4a59c46cd4b15a886555c58a93ab0ad232c237dc6731172439c0c4858103721bec55f8c431aa22bdcb608ce68df7510c9ec8af12aae1494af98d368ce744ecb3686730df6542499990e715ee350c2929464a66712fc0c4858103724ccc57e81890b0206e4b7d839516a14cce316889b22761f5c08795c32406352c24c96f32665570e29288bd23ba2d441808321063204d40388bca8df719ccae193d92ce21bea9ecd0e7288634c237dc1890b0206e433995c3096a22ec45a971915f62bf457b85650fae480c56e875706320da435f839f27b21beab8cc1890b0206e433995c3096a10cc3eb8c8708c24d942558073008a3bfab8bc50b0ea5570e5649715113644ec08795c3190d19ce89d81890b0206e455f86732cdb059ca6c971726ba02ccb364b15a8862c54b588daeae2f44eca6c8adb2593059c0878d39831602e46644abf8a5a1f5c25f862d07820754211841f00b61d4c19084308ce706242c081b92aae2afc21984b50ce634e496494429a7334e490197168ce712d421984d302fa05e4b5e920f08c619ccabc52c99592149464a92032e2e01cc96457178fae30b46704abf831216040dc95572e2a2afc98155578fae))))) (q (q (q (ReplayFast.packedGroup 6 0x531493c8abf239a1d44b53871118224c7c3b74a198f7e0d4429d84cd186e57ac08e8a19221d282e2ae855906b20d442be853b144a288c6738065823a0c7c17e910f001a01948e683ef0c4e0f0c9698464928b2514af5486795021bec32a81b106a2486443388d5989e162ca2185692d2e360a433c6fb06a24864433835f02ce02e432a853b036222e445d913b11362c8458a88a703161a743df810d09ee140c3da94f108da15642ae853d221e23545058a7f07ca2f6418f951505f22afc8e68751078622dc2f5815d0816117a5ecc55d0b02280c67c96a7239929fe1a8835f036216042668c3718e628662be853b063e0bf40ae8059001a0fba505ccf51b0254141608be691ab251463948678caa06c44338c4f1a4a5c44b038d2b14fe347a433c6550362286450d80b90df614ec2c088b9117644ec44d96b50a922c8458a88a7116a0d4434e87bf0f6e1ed46948d2b0ab215742b48a0b2c0e349428e8abf10ce443c1ed83e511aa473408a96a719be304c18f96ba90cf050409f813910cd2afe313861f2399282e29d8d1f1416043408a910f19be0c7c17e81fb03f20fba37dc65503621bec4a18abf189e2f646358dc12e22581c6e48a7f1b4131ae0b3875d24820b2a5eccd432c0e510c6974abf8df622e455f89b3a9b2332231dc16710b615a43ad833b29ea1dd419a863b0fdf1fbc4d94b27a9b235f255fc6fb1915253e890913b2e01250e4a1836306aa35f24a1cd2306ba352a37dc65503621becb888943189e2f646a88c6b1a49250e32a81b1117244ecb5a89432c220d54652494391725ad459086fb0caa06c44a1831f129e2afcb208b119a5a1a846944abf8f9644fa4a7c8b9113602e432a81b12d6a253ca28842b12862c9c2b2851d063e0d4408e82fd1176229c37d97110a7616040f78abf099a30dc0ae970308c11bee32a81b10df6313c5888bd9aaea0d8c1aa835f1b0a251467e4b118df6313c32a81b1162255d4593c9451aa20d746924b118362250caba4af58322063c27b96688df702e432a81b1117222f489d96b5111a0d44590869d0df6059c99d961106aa062c67e8d91021a13dc27e8503063e25142b4938905f20bf421581ef17de2bd41608d8e95eb2bd45888d688df722e4b5a83510caa14ec0d88943023a0c7c17c8945164e48fc3a785e50df52c9e32a81b111725ad44a18945063e0d4408e82fd05f22c8434e85810fb607bc55f8af5129d2c8644d913b2cfd2afe45c96b5113602e41ee852328a210ac55f4af58a7612fc31687510e165b8437c4abf957e0af4a374abf917a22345888bd0929f58e468f4945863e0d4408e82fd05f214eca1b95032c0e04141e7872105ae057400e81ef0115250ea418e251a5919563f08581031206e403787c3129e126425584af128625145878b21157e0d2c32a494f80de16040c481b916961f844a78af500de16040c481b9164615a42c58569128a250c3e18581117622d41b887c70f5e1ecc590855d0eca586c8c396a71575253e0378581031206e43e1894f0ebe1eb434e9344929f01bc2c0818903721f0c58a88b901721f84aba8c4f06a21ebc3d987650d3a2f640b38ceb031613dc2c38569164e253c4a88901230d33ae40d9425114213cc2384c498b160b2c29e971297b32bec5c5c5690b152c5605c913b11365ad41a887b30d3a4cd2588c07507fa0ad41da970518252bde1ae8ae989322a06b5a8a69917255d23f0c581031204ac0dc806f169604ac0378581031206e43e193850fc1299e2b4961a92031ca4296890094cb4a6ca554a63a9062e2a524c45b2b05291e28f8e7a82b314e40ac41fd838a07f2515c52723cd28862b494f6943f1254a074a0da8024ff2505c495260126962b794ee8fc301bc0c485810372149457b87e1227622e450589a50a6e1f0c2be83710f661ebc364855d0ac21d945068487095e29945319187078623fc22f4a0d8b0e313c2b48dbf14ce29a440291c6934b1f0c4d24a0b8fc244ec45c8af700de06242c081b90f8614944d28a2b0b0e15a466349a5817212649e794248fc32bdc03781890b0206e43e1810f0fc214dc4d28167267652ac0c5835101721ecc3d78765143e282c257968914ca298c5064a1f8a6e1f0c5338a691a2628368c383190c4e1d4a505c1890b0206e403787c315ee1f8429b89a529560d443d9810f02ce062c05c87af0eca15742b4928d117622d45058319158a1d4c313839f02fa07543964a0b8ad24cec03781890b0206e41bf8a0d15d2282c8c3961b078e5a9c09b49a58f8634645408d4906e2351c5108a1f0f8614942c087b30f5e15742b08765057630ec1a396a7030a26940798753060254ca3f0caf700de06242c081b90f86043c2668b1102ce4ceca55818b06a202e43d987af0aba1d9c52487e1145712bc2558d9c8fc3160426686c90fc2367c689807314551f862b4928d117622d452387e1262d29261a39626948f15a42ae85811b3a291c524961b239a5a9c6244b118b02346454083711a8e287c51087b30f5e1b242ae91cd2d4e0aec61d4af7831216040dc87c700dd2afe3e1853716a212fc55f862d071e1d2c37f87af0bd64eda540c10f0172062c0c8854106a24a343d988b90d3a57c253fc569118528aeb398a29811e000a4fcc36302ce02e424c89f893fb187c3a549f9a6d24564a11498d8d3a1e8a49bc6fd08ba) (ReplayFast.packedGroup 6 0x113436983faa8cb0474afe54518daa1dc2a12c2c11771064e50f8192a8471ea41565417858235ba5f5d52b18260ad415d8beaa2a7454c05853d592c225949ea540f8afa530a9fec11b12054f662d69620a7ab06cc08d9206a7a707140e382aca77f149c80f5125a46644949ddc52d07ad43f6038852121fa52aa9dbd57b21a5138e1ee84950172138a8fcc6e92505459e187916721a905560aa81410a313796018947b1bca435a23dc75f02da15fc0d591f90f76142428687ad08f644a294bc89b22424a5c9cec5010f354df618c82f8a6db14948fd53698e5a1d4299bd6c9121d4cd61b783a2a6672094a10532b8eba059c1b194da937b1f0c4de531f823a14ec68a936705fa0be48a788b703f20054045815ca6071f3c1d3443d818e10f2980c4f526f923de47b8718a5370c74b044d39917244ec0b3835510fa043469c46958ebe1eb4965929b0a664ca43618c010f1a0d3447f8694a5ef12ec966448189661202976c5330f9a4b22975c7d525914b4e29992c98356166a94dc75f2b4645bc3c65283903a1d94a5e50438ad21494b229042a4f70ddc3bc527986ee4862931c7c129f149061bd928aa43b14d42cc5211854e1bf2906cd371171482e43892111182448427a92eaa3fb04945164e7b86ea39ea8f3c36f2515475618291d498d731aca6c88b8a39f04e4074810aa37f148c1ee95f8a347242cac8519d8bc61d32590c48b28422c8445c5173ac6646fc1c18fcc813318f404c515989ba468c1de47ed8e0a039c3f651138a1a0bcc7bf51059f7e3f5419483311f793efe194832f1f7d40263038f7f80160804031851884d33dfc0668f2e84c34024130827f04d23cc287ac6d528f1435638281c083a717540e94daf85ba36ba852c20703a520f6419883d20b707ac002824c9fcb42947f285952159410e182894ea03f0c1488250158a4e47f27e5c347284d3cce1b793d49cf704940638e1782da06920dbc1b728b938560f282b08593540ca1b85f1020a14bc0d981572b1e0b226e6c48d2a0d37267f390431f950ba617482d09b8f3b9c1fb90829b8b14dc29984ce9b831b5c36d90d49b7f004c05096e69b7b46448dd85e9084936be8c9844928f616940e04249849245cc4044daba37a0a3c0ed4da7835a04648e74da5939227149af4da38386584c8dd4da186de0e926cec6d90dae43026cdc70b05a5361621984b52be935a60b681a90696060a6b0c4a50956329a43fc5d30b1a0eec43f882e9abf05440434c5b98b60a6c1444c5b808e46f414d828e971712645c54c4998b631226a8c52b2c1d353e106947c9a9b194412a4d4b82ae057c08185110a2a046cb4d4d479c2a385c2b14d438afe533a69cc8b9118a216c43c8333070e0b1cb564d3791364484530416186ba1d5c3cf816124a534be0d88317241926fe1b687c30a5a26fa68fc6bb0ebe52f268cc5330b2d345629d874e9a2353243964d0f8086220a680c21b28ad33e602c8229011933ae80a82111ff1337e0b681a098b709c4136826f1ec1312662482751e65312679b8273203d30de006938c98031d7c3dd878e85cf1ccc1734bd98d661bda593c567094a162a590c5730ace4db257ac4d314ff135c3964a6188e211bc28092ec94bf126459088b92e1e3122239c191031e140c282854b0a9a11cc90087a2945f22e457a4a2d8356439250cc2832ac526ce19083a6929f0d4c90548d58a661f042cd48678f7e4d9a3f7c16706aa063a2a4c35d129d01be032854900de06c4a2190e70fde219c9d592ad0ad22354b888cf51ac2047418f86fa91ab439cb4c88d490cf35a4b038d848fdf347cb038d248c771d7c3db86cd0f59152603288670c761fbc08e831f0df614eca62831f023a1b34a8283772b8e26cc34d87650a920574045801505ad1fbe45c913b0fde18ec0d8933b18e526ce06296c6928b0474511486791721fbc31d81b129b232923f7c63b0362321237dd10d2cee0a9415382fc8cab1a3c1a687928c7701bc2c081890372019405ac7c32709019632a8065093212ac25786fb016a18ec21f90e710ce1fbc4a296fe8fdf0d540b385770ad21d6c19d95f309ee13c415b887d102e21744498335013a19043f74867816a439c32a8065093212ac25786fb0c76059c43396ff2e2237046de8d9b255a1f2c316923f1a1d219e87384990ad22884b7896071b8118ee24c97152c0e439c6a140b580ca195424c84ab095e1bec43388b922764cec21f80b5136618ec9228cc490cf019424c8c8a8df706c46918d5f1af2581c316926321ea14ec89d933b19e60c7c9ac8b2680cb195437d80651432219c5164945ae22298452f89451b7928b65c58c4f056e5bfc3af97110f6e316c347834d0f21219e4338a1900ca1bec32a843f117244ec99d80b50c764864922837705863442511c31f2a2918ee6899505057a300205ac16706aa22e489d818f016a22ec45a82b70c75286603286550362326a505d1cd2c1525168b7921c90cf01946454549820605dc075910123390196433806506aa2a02032ca810df619541a8921900ca313c2c594430ad234dcb038d4e80cb1bec1a8921910ce0d642be86550a7622e4590869d0f6a15642ae854919da28bc51680648a93195437d886711722c541a88b210d3a1ed42a488bb116a2514505851d0aba15643df88a70afa14ec2c08569143257ac08e831f2a2a)) (q (ReplayFast.packedGroup 6 0x5cae2bc85332a39343e11b8d0eae5315fc092951cae4f1e1434857258ab2154c28c52378a4648da356c26f04b23d02355c6ab0b461ab2987c3551ab521b6087930e8ceb1a0433a424f86ce21b4127571f8a661f043a548e987ba0edc47456f38e1655ac6cd563d84664552a76c63d285d4fc60668f90a5b70334737523ba2aa1d2a236c3dd076e10b4b15923b08d94836a76920ca43757cc27a92bca41b14b496d41bd837a18044664ffba7e246ea636cea9041e3fea629c6a1252d2b0624b86a1241926ee3e5921a88a7308497684529373031c26442498bfa0922229d725036a2d14b92971f08a63082406c7270f1d114e0d996f3181e114c5608ab5248a4ab4611445398261f342298c1f244e3052229c115060a0d64b9192e3202a202c40691dd2276225c43a933b2c7a43a41c380cd01aa15042a583372e4e195c2298c530d0626ec4dc8c6d26523002629cc5325955c9e3c8875f1889488e9119014ae4b237c6105723821e480c182970eae43298c7f3571fae3e30829aec0c726b95c7e46f971f036a304cb8d952aae3f06d44408c12ae3b06ac5a2571b863a5bb2b8cc62f2e2b0c743a95713a3ba40529e5d3cb1b915c3e4059014ae0f1efcae25185876e4612b76c5330faa5bb2b7fc49b2dfd5c1618c83a4ae0321a460956ff86ba11cab7dc48d0cba1d5cb6886a12c334a5c483454f8a9e4f5aa84c1192a1111ce3509619017211cab79c2c318254bbe09292ee832702e40c944df8e22137a8f2c52723c95bc61ee9054a5c702e424a83dd021e4b8c80a56efa8324e92987c52700e64c3ab71c01f004a03249e949b18be226c261bd1a9186d4c7e91f862d263d28be1b483a48ce702e433996fd145d40be30e8752a0275b8c817820520255b8e10b820d1ff93a9e75982051d4d5b8616b82f8a6c714b43939362ada7179495b56bb804200ac094951cad7314b43a956b78a6e2afc3a956ad843640c295bc7b3256e1ebab53d28328b55a862ad8182ad370ddc1b88326ad330104085526b8222405290dc52d28961c9c276921b0e96179c933810924d55a5e292830782220c1a96dd44b0e4e50d496d568983520dbc8f84ab3834215849ed4a8795660454543561b894a4e52179c2f32c35549ea938c10a3bf477c80f4c5398ae12ec62956858a661662b3fc8af0d5159f616e8808aceb0b6416a43bd807a0ef2b39c257223d36be0738dae9f87195c7e1567184ae59b602181daacd3015c0a18086a8c717f40289462ac3f51bc59a4615ac3e18527d6c045271d099e1338fad04f23ef2133c26704c63ebab20c5bf0e5958ceb198f1f04b23c6ab19c26f04ba3eb2b13d62704e609747de56279e46096c78f562187e20222b0fc2e110713f0e7e1961e8fdb137401e87ec9f8709dc12e8fc2ac3f3cac12f8f1eac3707e461b521d86ba06321e9d51b07a543ce0d9921c89fb13f427d90f2ac33207c48f881b114202e43508a60ac27245c40b875d09fe21f2954c89d102e4aa2b07c537063a4e7a4d0c06d1341582e972817eac0754a427653e18fa60d249f055fda57e1462428c73310a2141c17383db03ca183a918d2310ebe4d543db871f0ea61e44321934c82bb0414297815c8327045439983650325276e0d38119225202f44ed810301fa36944f689eb26bd55ee1ee849508e111be236846f07b61a7428c8559297955e641b879e9b4b49046d289db01fa040c0d38119225227fc4fd935eaa8710b4aa1520da41a313a6d2d5fd0932276c08280fd0206069c08c91292af6276c07e8103034e0464894928b189e22e4890835126263694abc924313a155e62b2851d0f2e55e49af875d139957f64ed80fd02060b240d38119225227944f1935eaaf727a44f3935eaaf34c4c9af8da522ee27ea9fdc53b27ab1efc941874aa2b715942b48cce9b9b0af45e44a23857a2efa4edc1a727f5056e64f80c3857a2f0a05ec0bd24c6056c66e81a711bd02f60ad81a7243a121ca7c8119225202cc94583510faa237c4fa89f719b2288c65880bd198e1a841ee89db08e102f60d38119225205b406180bd2af1288e92c9501197a331c21686a108de276e450891b0f3e1d74649415b834e44b493194f90312288c4fd89db13ce540c39d815a9447069c29a81190afe5474abd49db90d2069c90e8119225202cc945835113aa27bc51189c513b603cc8ad8325057a26124edc4870e664d4448b891b114e22849ea89e31b9a1a844ef847124b20f744ed53d5896612dc4ef8a4713b50b260d38119018e44a20adc105036614d4164815b105a58349ea55f9892a4b5a8b3c11322cd57d60218156abe30dc4191853b13794ca69949354ab8f3a1c8c855c3821e568e18490fcab07540c39d82c8aaf705b408c950901760304abcc8fb02fd55d60b38efaaaaf371423f554f8bce1d2aa9ac5ad0c061cb43a552618a6e4982a99d33902bd4d6e347935aaa475874232505b8392071417b4ef78c0218fc82d4215aa463ff410a8ef6aa47072c10f8ef6aa13069c894546383d6518c30b505586ba043cae84ec3a0aa0fdc76155078bc61a4237ad2830de953de2bd9602a9df0dec06387b50aba15842428517034944660429118a9b753c452140c38236030aa67c1ef2a461af4b3a54c5a4961622a61c4cb238e1332a41cb6b06762d6aa3ecb5f076e2d92a3dc4d705ad21ee0b6887a87f7) (q (ReplayFast.packedGroup 6 0x13f424889490a6615fc26a816d25924bb43e094de89230bd44f689230b8217140d788df13810ee64f282f512f213f449483a912f600840138019005615e4a63896906a60dfc2e085bb21e6498c24389810d9e0df43508fe487531f54a7c42f5875225941aa89e507720bd44ff94f1021a21f489d8a6885eb0d544f283a907720bd463593ab092e12442b288c685eb1d6c2b482f512ca0d540b3914513fd0bd6a78810d12ca15a419d875b06aa059c43e88172276217445a88b923860ccc19a877522ea439c2c587050c7a097c2eb848b0e320bd433543b9875213f44f2892902ce16ac3ad833b0ad228844aa83b91172199c89d90e912690ee6a2283b90b15199e1bb8d388b5713f41d4892902ce0d541d7895112b2512c635894712aa30f490c811506ee24d21d4c4fd0752248c49943b9927e121c24b8c1912990ea62e085c512fe17042e289c109fa27941d783a9289636944908955128e1d741ab851d0aca25646279177122622e449a87310e5e4484b9495a30f3e14dc4a686a3127e1f2c1ba909f076e0ee44a085ab0d06235c33390aa92b3279424b84911299248e08c94f0892327942488487148a306452848c7875e29b4a258a7a8e3b0ebca25871d14b2231c52b471d875e512c38e48c7948a30f238ec9e5004e008424c80b90ce601940648c4f1efa292c25f8a6c89fb231c4f2871d132a27fc1ab94d109fa248c0b38efb13d9248e4c9830906021d6c19d94d106ae0ea4491897912b21494af991fb108a22e445e85050e621cbc3889121111a4774943879f2b4625bc351897b25de07bc317965693270d5c19d875b2a5e0e1c765897910ee13d4b6444fd89aa1c743b588c70af22794a6f8163132a27fc19d875b025615cc00c8021132610b42b796fb09fa25ec3ea971b225a2564043817900e23b9a27ec3572c2613f4449499389aa1c743b588c70af22794a6f81630a6626544ff833b075e17042dd8a55132625cc4ba8a6b09d61b3c4bd817702f63f6a4c9d52f02c20c2435089f32e3629ac4c94a558ada29544b9952f2e5a0c2452c971b1325295652a8a6b8a661f548f44a5594aa0b0c4bd4a558ada5cb44f949958b8a231c2e0871d12ff1dac4e0471d918e17042e289950e3a25fc4e0c7691a851c764ca871d12c9249618e92a08e3b0ebca2589c106ae279497694eb0e3a247c46292432b46249452a8a11149a14dcb944a55875e512c8738c31059524961d7944b25da53ac4f2892509220b2a492c3f125da2794508849514e11c7638e89e525da0ebca2589c106ae29ac52a89251496439c45c91212486568c5038a4f06ea1f2c52290a7299a131a492c9e506ae12445388924a5df0f7424892ee924b0d5c3ae83af28964bb4a758491059622e4890879d0e5e1e7c35186a509fe568c92188bd111a0f741d4892500e64bbe91b813507fa174c18488d094e34bb4095801900420dd40448073270d29564e08a6b075e512c4f292ed29d60d5c09585730032008452a8a4d09a20f745388a1125de0dd40448495270f3bc477587cb09994bbe976807714de265a538c111270e490a535c71d075e512c97694eb0a6e5ca44f683af28960d5c3ae89e514d629c448e91b721ce0b2c24b8a6c94e3490cad18c7e94d714dc1d783b10f96291431682cb084a22e4034912109fe04d4180913e9383265446383af076226045418a6b0a424bb453b90e7117a47741618a7d0f9629144e0862d0a6e1094b948069142e0444182813493830ecc2bf84d502da158c529812b0032008415b80730112270477f834d0d0a131cb35879494df0c74977499593ca231c1aa91a52276207c45c891f255e265453795a314ee439c53855a38eba1a843cf4a6fa34a44ec45c92af132a53ac4f690e7059629bc618ca4514d9266653b8a710e0e285a4cac9e5118e27fc2998579255e469440f891f02ce0d54087818902561d74a4a879f0a021a84b5d899513324b2c24389f3218a570cb8d8c31132526661aa810f14f65c6cad18998a55f0ebca2589f694eb14cc3a74a6b875e29c4a258a8294ab0ebc53a944b14d5265652a8a6e918f2654957875b06765cac1aa91a502ce1f7c40b8efb0602217445a833513da0cec4f283af004e00843e0932301921c443b880b905863e644638f14ae5726544b254d1825600640158027004204a4b9594d112d2410c4bc54d186760d540b387df1df60c1450852af932a15f4095802b00424abc09496bb2e5614b44e4835329a225fc53a8a6f2e67059c38354d186a615f41d984d50ebe158c4f6816312ca1c1c4f452afa4f227da4cac12b13ca0064010923d255e2654a688a7514265ca429b80890122294424c80732e6313340014995a47a27b419d89e5132a15b43ad90e7117622d43ba8657255e48f4095801900420244b9797290a6e0224266845f1b26000c1618073149d117e1d783b308bd5cbe1618c7ea55f48f4b9792ae81231efc04852afa9a227da91ec5330f824b224cac99525a62654b98923d29a229ba91eca6b29d6410caf98a0f11720494b94923d06f2226c29b85610f66292c0d2869d09224aba4cad7310f6e1efc3e08a6f14da29ac8218a0f2e521d1c97782bf13295cc6b9987c10a5a5ca41d7944b2e615cce29697290a5a0ebca2592c92e6327dc4e4972fa08627b2b96c33b29b2059c48381610daa5b42618c4c11861) (ReplayFast.packedGroup 6 0x14442b149c1891e550a4cccff1132f1b5436b8fee932b118c26683c508c9264e162917d101126461f883ee93171b34a774989892a48824bfc29705fd11ce24d847292fb14cc975497b8ace5c224bcc567085a50fc94b879b117213d42c3495b8afe14ec08c951c92b314dc2124955835225224a8c5671bb925263eb9334928f148c9f549418d421ccc3cd41ad835a274249fd121289124d61af892b822a30f2494c75508e120de41b877492271d741b089129247043c87e48c783524cd2416c3532e650fee24b8c4f117a223445d88970aca148c1ee842d076e0fec99f46ad899a4d922a7c75b0ae610b42a745bb824a385a248c377299d0bd60b3810f218906b617a89d9092206b449944918b7606b400c8021126a022435687c313ca231c24c84910b8a00ac41683210f8e0dc4b048923099a0b540398a07214e41d416d9060905b0064010808913ca126449489228b7724d435687c30b7616cc286892b0ea620b44a3492980e601c44c8482d892206b4356882d118e24d43e18929125614343a9893f243e1c4400c80210112279424c862f099a2504001837121be1c741cf88bb0eb615a44ad493f8d3a0064010808913ca12644a8893f129218bc26680032822034445c889b2af525262dd85b3128f1f1c31a492b821a06b400c8021126a02244f288c7093220b4356849106020c844a48947127e24ac03a892292930064010808913ca12642b4871d1245251ea6993171321250626691f5149d24d635687c30afa14dca8e8935124227cc1608988925300ac01096670f660dcc09449218a6e251a463c6ad035a124417a89e5003217140158021147625243e188c706e64f6c3d9856112420b5449485371282021c4a3c321273d250629b8a11075e0ec42dd8021084a18cc4cb820100e23af477882e31d9d24d629b83af00320ec45a8862d064259a4212492989221ab417a8a3b13ca06b44a4801900420224526849500e6248e3e3973092430c649d148c78f8615f49e789791292043c0b380b90316206c45088c72af62934621960f14e60b044cb48c7929225e4087816714225aec1af88c6905b1ab42be81ad09220bd44f2921926aa0d4434e882d147625248ff8abd142225e4b5d811102ce231e29b84e3149920b635682f513ca4d5434e87b70ebe2d2c9a2919f12d91c764a8807314a11c667ea8fbf1f910ee605c875d07711ab64f282f5092227fc356871913d90ee624d83b88e3312642b493ab0b5625944ec836b13911ab624889ed13fe27dc4f281ad05ea0ebc00c802b2896042c356893d128e14742b289f9272624a2356c525035a00ac00c83af2896042c4f284990eba0bd43568a39272625d40b383632c22043c05c96652d6a0ee445c871c8d5b14942b289f913b24e4c4b2467382ce4542333c371073d09ee3e193cc84c309ec13044f18d5a402c12e8f34835b13c42e281ad092227941d785b3286e199c1a5872d0ce5199e27889e5092206b433387190ce7196c8f386728e3320b40d883230056171416c82d50a761cdc1d08351118e4d0c38c48c785b2523409d951d1c8e391416e8e26905b06c4191853b105a231c39b83a106a21c62463c65b0ce719cc38cc9ed15d22592339c35f06c22602333c4f103620ebca1b83230a7617142d986670ce61f3c9b446c5876613540bd85628ce717142d9874d07420d2c396466789e2479c4b284f106a253840d683af286e12440b382d9255a2662278c1ad09220bd44f283af14761264278896d0232536c3ae873306c250dc51c851d1d4916ae9b7924289e328ec24c835f150106b629d849105ea279426a83b1004e00840d68a3b140a0474a0794c72e52536ca52896d01921d746ff84f100de28d20d6c491035a0da41a889e5003200ac01380211422126433341ad8b560c8c24889e5003200ac01380210d8a284424c81ad0fae219c8758921142e281c4b483630ce506b64f284910b561b145088499064600642e0802b004e16ec0108c7f118e25a46d381ad0232285c36791190d4213347f646c586464a8a341c7d726cd16ae19185c500561a0c3eb85ab12421b142dd80211316080438c4921835a368238cc9e5003200ac0138021019225a438c83630f8e285a38cc0b91f1608347c145ab8d061f5c191849113ca0064015802700420d441b48a11093216ac08c913f12d219cc50345ab8d060da42488a1106a2279400c802b004e0084a788a170eba1c640458c19097e28242d584f18ace10b424c857302ce02e4954966509e2224a38cc499064614ec00c802b004e00840af81ad12d219cc503862d29b91a0e29d849113ca13541d8868314e6284424d940f2e521c6453b897906a211ca341c6830e3231fc160898a918f2a0452f83630d3a285c3f9c7c30f651c6619185c500561b1608e96e08d070d444f280190056009c010836918fe126c333ca810b570dbc4b444fd875e00640158027004225d4a25897c89f31f5c1918a2e89230bd443489d888e3043c27c43b9903e247c40d88a10d420d8c362847085eb13f449983b90b560bd42bc94c70fe6284a1dcc5ab05ea12441dc866724c61fcc9568a828ccf0b6429985792d7516ae17a8491077213f44f285ab2b9e250453582c3129916ae17a85ab0af2531ca7c87d52e5d16ae17a84910772059ca7c82c323b21f043ea8a7c85eb0bd44f6449185ea)))) (q (q (ReplayFast.packedGroup 6 0x461c3d948278bf22682412d1051f8d0cc683d833120b9201e0e281c705551fb6b438a8886630cc4827478989464ccc9eb458dac5e16322f2c52d0bca1ca43a5431786da0c5a38dd68b0b0d0c5618a956c8e2f059cb11466f904a1dba2f2c5e70bca46e218bc317074906be0d7945c8cd72364af58b5a8c33173c31c93250c2d17462e581fb2ad5169e39495c88b1b46441dfc5f31a210ef626c947a86170b0c5a942e38eba0d5c1c38ecb260221da105c6d50c72112c33541ed8422519a0f2ce5f0eda39820e9c5fb0ba2088c1df41cb8bbe378a07dc20d05ba03e6300880880a30834b3e403f84465262000c0011c3a074c68780011c3a074c021803f0aae134c0288e331bde03e471e80fb061608cc70391bd09ba38e4232844b196d03ee0008e1d007e074c76b80f989ae134c28485f30ca61cb43c3875281df010c1198d5e80a3134c0008e1d22c2074c2099347007e155c2318287223d00fe0008e1d1bde08e40f2855b09a61364021810b028a060a003c2351105000626984d9000238ac2c6800705c6381a003c00701dd00ee0229658800f014412b803b007e38dc2ea8de3000e38cc07d8e23007e38dc2c68045105622c402881cb09a607b41eb83f1082603e436f8e3483db17b414640fb8b1a01140008e2b045a01640f6808681f3175410585fd0c31001e0288257007600fc71b85d51bc620a44428827100e20848c9858d000238ac26b84d909ba0ef41f880fb040608b471180f9000e039c94896751c5103ee047812b01f516961f8808e8b1b376c2c680dd1c6916366ed858d0b4e16922c6cddb0b1a169601f8e368b1b086401885a501a2380441588b11042464c2ea94731c760a942c68e228b4f01440e585a7051919a62f186ef0c69169e26983f107ee38cc22e95d68b4b014412b80011c56435c2ef85d51c7a1cfc71b459f80b2021a185c4d309b20b8e0a5969880670fdc01940ef81de38f211cc55b030903be00080ef1c5507b60a88e0a80a3000471580511c7a03be39d8e3e80a301441378dee80a3167c5d9830b08a607b40008e2b1c7e0e5c60985df066e03bc41091930b4a38dc11c822f1bb6388c0288c1d05c60b640f342e389a6306c26b84d905aa303c71482e3228116962ef859f01de20ac45887f1104e46ac71f81ed061630843c48e3909a61b6c334866f0b46169c21f86190e360fc41db8e3325aa074a2cfc30b03da000471584d30436081410c8e371c46376ca23948d1c660bac71487ed0b3d0c2e3b581ed000238ac71f8397069d07b60008e2b09ae1364716826d1c7e00fc71b85d504362ecc1908c1301de209c8d5831d0e760b5471e8e290e2e0cec608403f9c7e00043a28e2a8003072c0008e2303da38b41368217007e209c42c8e0b0b4a0c2c70045a5819a37ba185c2a11c5a0e1426b84d91c621694095830b05b20b6c16a8e288b4b38b41c284d3051204da01fc21703da38b4136803f039907b60008e230602072c28481ed1c0e3bec6ed82170b4a305c3a845a589a608c4a238bc11c66137471e85a5051a3acc7524efb81ae37ba76bc5090ea1305e2d28c170be22bd43c38e3e982f38cc6f781cb0aae38e4232827d08960a3460b4ea58b4a38e46f785571c7e1e1c57a85f11c6611948b545a58f163a920e9c1e51bdd000600082dd1c52135c16c84d905a900060e9882123260004103880903ce18040298e3b054e38022cfce0703db05f470541e581ae376a0e9c1e503a5000600081e58bbe175471e8e370e6e38fa000c001105e208c0e9d0a5007f00dc6f740019c620b7c10384d303ca11244108001252207b471b859f214a00fc0188e33288e376a000c20709a6000402890a503a6376c2f08e37288e38ca0f2ce3105be081c4048e3105be081c2d281e51c52070400381e683cb0c0428881e505fa5b3a75cc25b1ec13ace759826f04ee09748064eb39d663cdc12c8f469d67097c1388f309d4f458cb1791b89d4b17ac57a4d97895612bc6cb4e4589a6158a713c51f240938962a488b89bff14e404288da9bcb129c2578d949bbb12846b24da78c0237926a1c7db0e6e1e4a69cc3d12706553a680c6c126a933e60398ef490ff0d749054033806621fa635c35518d533ae293929c82e700fc0b94281850227e24e0c56f138131be3e5920c8fdb17743f649898a4e2622630c5672c35310e3ea8eaa95670dcc5594c3d8a52468a4d9c7d7136530c61378d00950313645404a7d804e29f204cc25f01311fa614187e8877b17741de4c19808633e2329c0432c79029e0538652980b532c0d648e196a2238258dd3d318dd2c6629392de83ff416c0ff489f8aea227a482c55512092af6292916c89ab1354a6f4a818a22544a53ec025274d29ee291964c94ef14948e94a73869a3012538c35d1c4929b63cd92012af529a62d685b90c422966b5c872c94af12fc3eb911694ab06c418b839c949f46dc6304a4d846a45520b9c5e102e606ea525c5db21ad28ee51d820f041a3a9a522ca45040a08448134a45a07a086c7fe4a3b9f56085c7da4a398bba4562517ca2f1472088c1108eb8947328bc7598225206128be106820f04223b5a50bca17040a08346754a17942e085cb564a179ff2088c7ff419f8afe158c288819e942716bcb204a0996362cac2538b18940b071c0098027014205d24fcd18f03b616bc009825493cb) (q (ReplayFast.packedGroup 6 0x95c75c8c491a9a5b52332c65f0cca36d2801c20f2005076eb3681db008e055a330d0670cbe19846b850679b1a19946b7504babca32627e6cfcd0723412c1c8955e9f9b3f34835839320cd4e7e1b296bea7274ab4649538d8cba32625f0c07300e22f82588cb111a45412e825907aa5bb4b748f253878926150e29387330a85401e24690068a871a841ee854283470dbc79980c703454df6639836119094dbe3eb839ea6831a1c9a0531f84ba3c8a905c1472d4540c635090309fc342a485085951fc1444e2ca8002953f01cc03a8aae947301cc03a8a9e92f3122c4bc46f58f7e1bd201ec03d147124160a589049fff070c7ff46d38b9e1b4a703c51122251ace1d886b29863112c7034a7d8baa30c235ac01b14f91ac635a86b10d7606b42e548518aea2142892c31f263d11be2be846e8f7716b489246958f761a52122d20b04894d163df96a68deb3fc437a52258f7e4892482c14d12090bd624782f49b5f084c6d7533f86c6584a436c3552b85125624a886ca5b715e492c95ff186d319663280d125b54cf657e835515353a160668e84a66b01c4001533386f6216210ac21500054c960668f94a2cf459c199531981e64aca244c42d09111ace2d985c50d654c2e8e687b4a08f0ec41d9904690b321643d753018782119a0fac12703ea0bea978c43729114b5e9568c8ea52b1294b84439987324a548e4448989124b5a977c37d14c641ea8fac7bf22d9341625691f497f301c40398bf92e363412976c071061204d2603c2c3180d4bae388874aa5bf1aeca5e52c7a246182428c52c189a658a48c1447f88fe06b2236c51f091211b2954c3b721054a8614d9078a45f14e4aee449d893a48ba94ecbb524862eda8c6d18d18f926d61ad835719d11ace35983b3136a06b28dfc4dd237d44de3168537226d233635186a511994a4e3049122a52358b4643519b8eaa466a934ccd7248631f280bd47d16c1313618290168c8302743208c4ca4cb12b4515525da40a119c23183c325e149463088a2aa44312cc958520d857a2f12898d13121cd482e0e281c3047507de0fb823ca40b1a34a345201a0f60e0c83551e9896649a28e9c37b056146ae18f81ad0a761efc2be862d0e7e207491284d705a2007408b938ca347044498b48d391a657ca8cfc8ff0e4a1e328c3c6cd035a461a8c6c303178545f638f934ca2ef13dcb1a516f8ece4d328b6c57d247e2514a6383772da642928b5c1f32399203e182880f203d456637c85950ded451e43a850524a144b648396d0a23f046c0af5119a7164be4b084f739e2a03547b951178db63fa2884c8ff297544168ee83068ccf1f0c3334e3582ce1d741b18e34a1fb180c3a94a6d8d4229b2875d3b12d394316a6c88b92d3a13dc27a9212a1570d5c19d88f6a14b0c7c68a50518aba1182826c4af0b55412e1cd8fd4841b083450b5047890a06b281ac4bf2b7140c624b8d36a05b19ec129828ea0471a1c37b501786b614941c3901723a9406e2929109060a044448c891d23ba46dc09a80dd0595405e29f9644a01f06c47ee48f78eae15a429288452be647ec45c88bb0e5e1cc489088b50f3e5b442eb863911ed4036ae6844f09e64b02227d5cd267a113a805c293051258a4ac04891a8324c622a1d31b0a862242803c6a10eae15bc32e842d252e225448395bc9d4f0d8cad144efa8323a9c8aa84ee9bc3170c2da8de09fff071c9e28289133d28be50b8a2f008646f210fcee72042087c8484ffd90061e527fcc525298924be0d6857b125d3d2e150860e9dbb142c3074df59bea413c1398f4a841b083476e948d042e081481a420da03608841068eb1291a400a7f9cedd203608847584edd8432085c76e4ff187620ecc23e81ac9fdf35343c84fe58a161d2a713c56b1c4d3d260e386b29e8f56845784f3f8ec21c8c3c746b38d7e06b435945738ae6542a717ce2f1ec609748264e2f84e6096c7a44df584ba096c7b24df19bea38bc1398df09beb097412d8df49d733cfc7a3825d1d713d1e79f904b04e63d1a79fc27504ee097c79f4fdb859e0bfa7dccbb31f72592c108915f1fe53f2629d902f100634527e3c3692e0905d69af81749f5714bc7d54fbfad822f227ddcc2318224ab45a24fb58086527c9d2874c9f57447cb7791b89daf3ed476b82f7228e3eaa7dac74d0ea6451c286937c9f57487c17e4f8b8d8e1e2c77d4f8384b209bc7a54f41a08e401c12f90169e6f1d740b3836327d24c7279acf3904ba403a798c61d10053c4e0b3925d26753bee38f87250c5e2f6276bc22b22bd3a969f98efe925b1afc4964e6181ba03447894e3fa05a09c41378f76967b01cc59e4e3d8ac24f9a71dd62f1a1e1d325fbc5b50b8e1cb2412c0472b2e16c48dd47198e324414412832b1f752aae5fb8aaa9c731bc4b9347ab8aba1eac2424e378bae463271ac47d08fe1a7405996610f4538a68b78e289c671d7c3db87909c63437408792c684d744848db921a84cb38c4132900b04d63cd2132c27d04ca3d02718cf692046098c8284e2d82fa4392715c16706aa23041c34e298a6e1efc9324e23824a0dd49b04e1da9c64a4cae44e0b8a4e22348ee930b07f91b4e36994789c0f176401c83ba9c033a6406b8f269bdf1c7c3874ddb8d1e00ea6afcaf50e95305e296851885e30bc428c4b53835a4fdc36748d98bde0a1c0ee48598eca) (ReplayFast.packedGroup 6 0x358c6b6872727064aa46bf431ba7e60c6c2a784411ba2354c5d48665a55a31fa2a7c36920f655345b3444196ce335c64792ad1a12129c160908b179a248426743a186d20c641d041f9a9f2110480780991c9a394429d854f2b5641ec1be811d128a531c852923f063e146438f87252466200c9278791230205c489c969505f618d40fc840d11f644722a7cb95170a2eb41ab907b06fa04745d18ba91c9a129c84584cf2d4a132a220d4f9013214ec9aa875f0f221e3c47f871f13d6461a18dcb4b01330c6c80780988637026418d94f916cd0c6e18d809929f21e5c33282570a9e11046c38d531b9e573c1aa875b1b86578483d90990f5a0ddc355855d18fe2394471953b102a3c4c418917105420c0c77b903888830b0c6c484411a4d153e6b682c31b690c6e04c94f92b5641ec1be811d281e361c6e88d53180e4cac18d82c7296102667ee87730a9e02640da8bab17522e8c604886e8ee7153c04c87731fb9199634b8665212d110672584408ee706d43b98dcf1b6e129c845938509951dce3b98b2b1b6a354c2b781670eb611c49c28dc28ee71dcc69d865d10df129c84b908b1b8a44223b9ce4b0ee611062b7865d27ae425c4839389297623fc2f68dc52106110484547738ee624841608bfc8ee7133c6ca84ad2115153e04c854f0ee62da49e98b6111462daa3b9c2c30ee6204e1aa8c908ee7324483d8ad70fbe0c141bb8c7e8a9f4f4c7258e4f0ee62e5c5558b8f17322dfc54790970ade129c3ad93d72116241c40981630a9e21bc7b28b91088a12dc8418b8d0bda0f5403980451dcd204e5cb8aab212e393472891812306541c2f5971e8ee74f4c64c8813160e34a46c6810f02ce1d6c2b78d190a6611c46bc84b71aca149c039934f102e206445a91dd0ee604d438892469027204c1a88a3f161234ac3d9810f094e059c34e86cd27c635ea51fc3510cba425c29988ff2791204e40988a3147e359c5848d2b148234642998073021e52ac2648ee71032023c8ee90150d9a0c043d687530eca45ba451c65d212e14cc88448138a62574c2cb81ad090e204c51f8b091a5635ec0878167085a02e497d88a3157e4fda409c65d2212425a04cd41310263f7457c930f0586026484b8af9261e3d947268e5116822e3c5cd82c1094e035c066944f1676422c7738f9116e21644b079305008a242c9e69082968350fca3c95b50ade1dd4483913b168234b45858167021e56125a0c36315de043c0668533031623fc0b1918295f3026483d837d16aa2fac57c8bb1175e2e9454b82bd2ad24e8c5a08907121e583c890888f1a3214cc18e8b9f0f3a121c3a9852700e64bca57ccaf91b762cc46e98d5b295655a42b7962495f3425c7268e51197634d457c8d59274614cc48388ff2276566c8c14d35a9b2241c9d18cd897d735bc6c78d29172e44b46c64b55a0f60df404c909716aa0b0c7b2837d0d2e0b0406b80cd16763b9c7c8829b00aa583c14481d701112d561618f6517d634d46b98d2d161636445aa94aa9a6b34d46ee92fd1112241c9d18d67161234ac299831d093e149ca4a80730ea64bce28092f2a74715bcb6852fda276536457780cd2d6537766b88d5d1a4212b4a6c908b120e16443b8831d25f934d60478c0d81ae3b9a5f5ce4b2ba6583c5f58c0d1a6a10b49d38d909a6b11cc606c2c117c92faea0b8be281330264987946905862aae5c7865d1731026632b907b06fa014c04c8aab172e2ebc5d28a97173e0af425094ff00e62d048458ee70b223032555ce4b1c9e2fac5558dbb1662374c6ad87df29560c0440b85330e9e22d438895d49557195c555825f1a7a2be469a952500e631047738533181b0c743a982370525097e32b816729b21d7499f8871120e21741c383350602091c12f828f08a6315caea8bdd8e2229d2555cbdd011e53647738871070e08845554beb9ade2c1c6c78d291aca36346ee856f0a4e5254a55816729b21d740398501102e22241fe84431125026683d805306fa02645cb82bd2c1e2d0204cc5310b2e121cae986571c960264b078beb17ba4cf415e8c0ca67b1d7499e4bdd857a2f7299ec167267e217419a8247051d02666b78d8f1a5236346bc81670eba15bc21693a280a70df416c86d521320a9c151829d1f2240e48278053013220e441882c103cd01de03b945d28ce0d5c5a180712679519e51c8b80a8bb2f845474077a8ba51bcb1c835d00ee4cf2a2ecbe116160d8c57753a78ade56d43ba890727124e9c696530fa8ce51749878d8ea8f351146c85469a87e1974a228cdca87f50fc6b983551a81519e5cb8bb106ae2e1aa2ec35d06c634a2a22c36306ba34aaa1fc35d06c63482a09d3f310252d565aa93d6a7e706d47ee48139026195c9f9940f9eca036c06680d721163e4477384cf27ca107484c93f78dae42429f9cdd11b6a354c5d48dcf225b15bca6c912ca7d3059cae04813a12e4fa44094c09975219745d148139b9e1b7436d82c1211642444098c08a7d332e432e8cd28ccb19946e794131b6d4f4e0dc8fdca2cb0a6c83d4c6786021f7a62ad16528ed19963328c670cba31529e7c5b10b7e1a4a328c6510ed14f36a508b8ea7631d742b989171d4d4e9e6948d231622123494b539da9b2241a96ec0730a4e22348ee92dc88d715d4449889d122e4e7423553a38aee224c40b889d2cc53ebe1378faea0cf))) (q (ReplayFast.packedGroup 6 0x111e10b8053286640847b2845d210600e421f83df104220a48c987fb019a02c47c88005012e413c14b9039040a51b210bc21708ed08c614f904e842f425c2ed90910b9e1b6c10b869500a610fc7b28277088e185484c863d207208442fe8231209e19b614f93f08c7b01641148e1f247e306230ad09700a61a5410b85db1eca111c13b90910db610fc31c85fb0da6235c3f8919322ba22bc42185e1207208440f68ef701f21a9c1628f91209e0d6c8b245e180860164114808a888f1a5422387728bb7085c687869484e30154045420b883a082a118c63d18a220f210bd0972042014c21f8f65052608c481c821721221b6c10d914d0c7218f484c8299209d08c601b82710bb6014c21f820514962084415915d0fe253b42f042178d2a408401b82710bb6014c21f948d04622ecc10b906b05de0bac83d905d1bc62084415915d0fe219b42f0c0cd21ea17822ecd201073e304a1ddc41122c5082e374886e812b12946cb405380a6420c1058f650d2a104c448405384163d9434a80950086111c84b887504161a541f880951eca111c84b8477083a42442e980530b0217648278097019a3e441dd90990dae17ec30a94768bb3010c50c447791223d92223c3f1088e17646188277110a036c13e80cd11ba422c04b8f9108ee413a2f0d0990d8e413a04ac6951eca082c1f880530b0240842f08095212e036c845841d212229f410d882b11620334a398f9121320eee37393e484fb00e48a983ba812b408401c83f1088e30c413e8885110e23743fe80b1012e02548278f9108ee224606d908a88ef107414f90910da64262105cf650d2a082c84192d5008a546c06693051f21082e34a8f6508ee082a43ac2572ac511de06d908b0086014c2c080cd1f224c1426384771c9a39447ee815382a604fc28c420b91221b441058f65204250cc2f083df105622c406d908b0dde1b9c84890990436450a1efd0210bc200e46f1420b9eca1a5443a908b1122082c0298581098e4fc40218055283a08dc045420b912221d47b2869500d2014c1499097089609dc62385230da2422c2ec8581098e0334a2184691f2222f423c941d111a426430886390416100446b83df2cfd224643a908b00a61604267486f8c0621ba43ac0db1ec921be11b92568f5705440a58186888f111c225908b0ee7104c84146c7853e3e4234acee701ae3d9212fc4bb019108861f884c681f72b541828c7c8133229c713405380a6097c02980990d2a03ec1ba907b2516231c73d812502da0694060822119ae0d5c647422185b21b446b68d77091e422c2638221040607bc3189039212217f43b9899284432c145f480711dce107404390910086088207dc69500a61eac07d907b0d8e1f167c880cd1ec91eae7ee81a9193d1dce0578f648d8f066c7ee469580a6024404c454f8d761eac3d644419b8e424204cc0530132097e0d58fdc8133014c669809903f30b0c64f40fb936a355c1a98d1a813306a47ee405380a6026407d94f91d56097c16c84410a9e07e468c971b0976023c77386c700e601c45fc8bf117e61a545e946c7811e3b9c3638a9f00ea28e4553911915491b1e15e8aa28d2b5254280905483f33aaca7c971b011e07e4773861995fe01d4550454f9d5653e4b8d808f1dce0e461c88a9100ea2a12220c25f0f8a03ea1c8c0711679097e12f831ba5de228c2a7425f81f63aaca7c8fdd0b3a1af40d685330f664d541a8825f06365b8c94193d526b2456438883010cae0e1c4388873227622d43b8961710fa5a7c0c8431b84be1af43d983512d964d5484c859d035a1e5c368831b021e07e4101862f21225c7cb7191590bf6186438885eb239a07cc307839107b63484ae88d22872352ac40b88b50ee2328a18dcaff16022b7caf48b0284bf1af43d983510a66167412f831b151a2dbc5c08111060a110218dc1ad0d7a0c6cb71928307224d645ba8b9d06020444220d223070d0e469aa928327aa4d643888301070e21cc43a88b523ba57545d0926b16f50c6e9aa8a93124e2a642b7928327aa4d6438883012429097e35e93550a6616740d68a8f16e22e3c5bf896b171a2e640fc81110ade4f54b76871106024fe4488901483f3023c5f08ee681f74f4c29d8b6703f203ecad590a5247e5c64316861d04be0af46058bfd17ea54ac250908b0cd24cf45ed425f8e2235b46938d8b088253646c489070ade18320fccc9f27a6219c06140fba5de228c5ca409981f6014c0fc8fdd036230b443495891f9a0e4404c862f0d8e1c4489f8c8f19ae5364956880b114a342467f8ae71c4e149c039810f1a2e04c429688912631026689f80988443086c81041f990d22d9a07dc7c700a502660478ee704422aa40398bf480a702640fc831b27a61dcc02980fb05864c3c56b8c910a661dac3ef83010612336c4f78bc513e60adc3a9874f08a6188438f825f21da425a07dc2c30a6603ec64887df06020c244f78bc513e648c207dc94d12961a52029cca1190a1dcc43780531146059c6528363263a4cac3ae8817103e217448f83350f3e18fc1608bb9063a07bc835903901f620bc8b8942f1ec9228e1be947f20f5014e2998b0b127a24ec57792ad06c62b7c83d82c10576014c5508c13212e0c7433c875322fa1d3a437d2e90a663944b5d89d50d291dce5ae86ab85862da22a7cb9b06fa2dc4a27907a8883) (q (ReplayFast.packedGroup 6 0x55fc63287dd17f20a84b2d86690ea228bc3888b3b17a24e743b84a6d94da2a3a595c34d182e1a5a4a1c943155619742398d6a938356d46b98b9b1a5a35f42b7816708e1265e79580d71d391a5e6528ca30ff22b2a330c7cd16aa21a460985430faa0cdc330869717b636346b78b970f82363c3ab93a3120e243c890889921b6270463f8d79174254045838b2b1ac9150e434817516aa1f543e087cd194214ccaff9685090e49641808b71132e47cc6518ca52b6a2b2c64d8c970a8631ca5b8cc17194a30b45b88c08985b138c3fcd5b5179a1f743cf891d0ff230645c8931d1a453066642867316b9305e180937717f9302e4348b550faa2f6c65044e396162ec42714c099b222e642398d7a89c72c2c577875d09c529b6a6c8b01120e2e8a4cbc535268505d63e08175131f2d543ea82ef90d232820baca6d132e05b40d5817f0e8a1f344348b550af20d3c26a898f02ea0a1c6528c0905de47f2604cc65064e08fc150937d17f105d6536899703561d140ba91fd024a44a4153899882eb2d544348a6d132e06ac3a2816d02fe1f342bc84d5131e0d3c193941b1812075c0d5817513320a9c6324c09851a08fc14a829719bd263e9459509064a040c07e935f0542070c456898e932f1f344cb4a61903e247c40d88a10f3e29843ab875d1a91301e96382aa979b1a8464d499797b629b4434874516aa265c2ca8ca50fba2f341438c0906fa0bbe177831d180d30265f58eeb0dbe3bb25f5c0d701ba3d9a5e6cca50fba2f3418e9424979b0df45e686dd17d5265e5ed8a6d10d21d145aa8997050e2ff418e8ca50fba2fe41778c07915a2ee25fec37d17a62fe679280d71d29265e5aa886914da1d14b428bf9063e0c744cb4bef967652145e8499785822a8459d8bed17a22fbcada8363263a265ca594bf9890e0df45e98fe317d71b6c7f04193993a32146398c971936147c0b3819297b72d54434970a979b3bbc7b480d9214529b653681ab17e929b63e68beb10d20df45fa8b550b2a0d3c5ed8bcd050e596ca1244e3951e2bfc58184e30172141453644e395de2a3c0b38a8f15fe2c0c35084e297d72fac4348b55194a47f40d5937d1f9d2fd674880d71e412fc626992c10cf61da40724beb90d22d5465287dd20da3b4c06c8f5297b71b7476a80d71ea92f4e53894a319f92dc65b88d90979b41cc76c80d91ead250e4a18b8f200e2e424a1d43f200e250a5b8d445173129c65388b7097632bbc1b18a8e82eb047c0ba4bad87724c725b8d44f16e12eae18f9254975313442b68af896ab2d543ea87c12e192cf61618b3c974719749d14ba1836643e25aac2c30faa2d540d990f918fe276c5cfcb69255a32425cec7570aea2b5c5b48c911976331408781670ade10b49099615267d2d565aa87d50eae0cdc5ce8b3d967a2b5a5cec37f16aa1dac1a787d5066e2e364f9837f0f2e4c3c3ab8ad716d232444f791d51e6e54bc99f8167057a31fc163830110ba05845e283350d3a07bc12182470476184431982ad03ae32bc3638495017e33125c0d13b16ff2b5c5b4931d19212dee1618cd896ab1f345824b4f84ae0d3a5a0c75d167b47548f98c7e965701cc74e4b0585861f5466c4af982ce0d8c2ba8757066e494ca6c8817120e224c93a96d095bf15d439992ff28912aa62b78cb69547035406d8e6c953f2e64a4a8d2a947f28fc7a280d31e1928fe06580d91f0d22164428a3e952324449da4a7d8a1623fa52cc0192dcd21be36681ad038e21ba525d1cf0a3103b607682d0947f421477083f720f928e6927870f21d900ce79d8f5f1ce600cc7ad4a1f808646ea4dac16d06f911fe1d883b308fd264e00d8b4e92d70054168494dab26060a49ec62f0c5a022a472c8e5030d24ee78c8f5b09ba3d8a490c47d07d24ed2488c5eb233923960c2816d0371238e3af93e691bb0fc426742318daa08c246bc0571205231e0219154915f1cf492d8446914b4c243c848a3808e061a448c5e9235d221e2568de4910b221483f83f91dbd22161f983f51dc5185e074813d021517f60a3810a8bab17f42ea861727de515a43ac4d3182d20f62f4883c90df0a7442c48438e7a146241ec6cd035a071c14e92b6905335bc6948b971af2059c9f147fd8b7254d23fdca1f01725aca3f8c94317211dce2bf95fc8dd34afc89446d3a57e069216ac70d05a91b1e47a82fa8d4f012c2324695814219b606483d9236518f62ac87ac8c2b49cca2c45e18c1e4ed22edc5db1ce6033473f45db81a2035c78745d982de042a23bc74d0f5a1d9452c44478116023c29d93fc87b30174064431b833606e213ed15d1ded08c68bf9636844b181c3a48f7e8437086c75482252039086e10d82191dc5085e6368219040a3ad20efc3f1099106de1f883d4835f098c01b83d880a711dc34a8231042e010c43a8217046217bc34a80430386014c7b2845d210600e421f81df21321b9c10590910ba6111c8278097016209f43fb87f507e220c48ae824d0b46178481c821103da20247c882d908f24c140d684cd035e06dc18d82a710b1111e0ef90990cda3d920efc217046217bc34a804300a63d9422e9083007210fc1ef904f0506077c11985d905364fc21efc09718aa02c2118c21700a63d9422e9083286608c43fb914b07bd08c62239099042e014ca198f6508ba420c01c843f019a02c47c880970461) (ReplayFast.packedGroup 6 0x2da466283dfa5c6465c24a4285819a3e8a138c0cd01b63e6a01ac0a3006a130492295f70aba45e20e7c99328c100d65358cdb01463464259848714d6039c883843f261e328419b8b810ffe0adc5b48caf198a324460f8b7f00e602e44c4933f02ce0d3453080df006a21741ef81c082eb298c5e9412d9ed6036c85340e7a5a6028e3e080a30cc2560c33090f3036614d405180e70fb204b42bc83370faa1f340e784c9088e09c46528c9919462d746508ba3120e44840ba41cf8f9a1f5433081b321e614d405180e70fb204b42bc8337010201eca80841d081606b40e7834f0c16329464c8bd3050a56d46508ba3179a55e2142cd2b1b1a360c6bd84391731073e0d69509251619a4153935f0b6a170c51e8691133105d68f58c72814705d43ec80e70146498c56540a38faa1f643e681cf0312028c27190f3020a12cc142834e89c7028c4a18533025a242c0e7818902ea039c3ec869701124c14271805b2255028e0e781890f9a039c3ec812d0cc243cc0d984bd09660d3c374817b01fa028c0c98ca4814712cc25e85330af2028a374c7cd0fb20d3c3ea81cf0cc243cc2598189050919860ba80e70fb22b2a0e7c12d0fb2039c0ba81cf13b62d720e7c8b3151d05d63e08a2f0fb221343ea8533025a2aa448586e9021e1984073833715de15bc32e84a72b6a1dd4483890f0fce073c0ba95012b221fc607991e5192d05d6ada8189138253640ba41cf909a2bbc2b78337145e19743ec80e72b6a1dd44878899120e44ec25386e90ed614cc0968aa91216043c0c486610af205e40be84d5187a13acae483b508121cec22688750a9610b4929818b06a22f4c3f880b320b6073c47a4aef8cc2039c3ec8c9895531ba433087d5109a039c3ec83370ff23264536cca10cba26e6ada8ca50eea241ca6c8c848dd31f044dc80e70fb228bc5ae87d9109a04b4330812b01ce06ac3749501194a32648038c9a945f1f643ea80e7194126e63e0884d0cc21fe43ea812b01ce1f64096833716ba32640d586e92d0a54042438ca10cba56d46528c9b0eea2f34b0c47f98ada2aa2330c12b025a14cc3fc890b128619823fcc7c1025a04ac45987d501ce1f6464e87d901ce21345ae84d10ada328465287f9190a12cc57c494383aa05f492c484d8f9a2132459c1ab24b21ba2426c7d901ce328a425c7c119b5039e3e080e6907714a448586618fba0222305c11d128a204418f911b1075180e8bb8906888f26e4a8440e785861f540738cda88771e7c3d087570eba1ccc67640e78f9a039a0e0c75d0669052e128951681cf039c0e087d50af204b429a81b3029654043058271823a2514408831f04e210ec0bd8e0329620ef4223414b8fb21f540e080e721e614d40968579035a180c264807b083a102c330814b027605ec1a7883b0c170b0c305483b928a1d4428c88fb116e155c540869b05425222330c0e721e604b43ea86030992104ca1b840b083a01ec04083f1035a1f643cb81c1036614d42bc881114c60df4330875117ee06cc903466182861cec28c8e55077a38247298e410e0a00f2301c7970faa070430180e68c172e7c63f4603836649643ec8535025a15e41a78285027605ec07e80a314c60df430592f1020a052c0d694d511f6016415482b104a61b3c2d685b90c064da2305d46104a2384c2bc92db180d028e09d814b008206b44a28661014609c4978802c84e3016454093fc81470104a3082710542028ca588a81088f158c3869596850b06cc92c81ad0a6a1f640968579102205fc1be855b02e205bca3094d5050a242c9b88446850b05fc2af9259035a04b4a6a828508ca01141eb92070b5a16bc02c86cf05610a16142867b0c160aba334c11909b214620e0c9db01cf1f54073816185862b5a073cb050fb21f544a1834f04ae0cdc3ab91d5025a01a40e083570cd20c24355810f02ce525479b94d9267e0b0c0b084f50e5e1cc4405885d18fe039c5e241c185863242073c1ef0d3a04c419a80e7048e18fc0e082ad109a212c459883b0d5209342349474928728bc09681ab0dd24c5419b8942945f06ac09686e9262a0cdc56c82c3168235624c7c6cb2811250e3ab8b3c8fbb015c02d912e8dd305b437480212c151ba60b6960b1326004400f80550dd119a692486688d2f1f545834669870e451c7654661a54651922a1d4af1d6510e60b393b082eb34b46908b11252e348a096c98f0f9a1f042a1817d02f206ac0d985930b2a21a40ba8b550faa0cdc34b89970af210e496095c90e6e19846c88d730cba129c09646619946572438886612a5a19a49c6812c8cd3129c2568d5c8cc3250c3344439932e329433087dd19460c04ada8c990cba129c9d1890722421e7c34e812d2ace55543a8950708724604287847c825b3be40968fa6932f2bbc5858a6d16111a5e5ed88690faa150c0be8179035606cc2c9859516aa15e45658697086647a423089972b921c845f84997994632946428b5d17523272334c771120e19a45c894d91a4519a689d8c188cc332943ee87f91811150e3e0886916aa1f546508b5510d2150c3308c0b26260cdc1a68ca3194a4df464c8ba3120e44849a88c728cc321a45aa87d519421f04330854310d205d45aa96850b1e2caca808869069a2d546518b5510d232945aa886917fa4e34434834d0faa5a142c7817506022d5419b8997050e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x180e3eb8fc68bab21c443f913b2242150429f94d68b771c4490f45a78e22137e8ba86030519125615e916688f70d7c789446d9092299a223c56911a50a362b4828c888b14b43a5428da66e4fe20c9c073237e47920b0c4d10ada224a094c3790b75028e35e8433096a248433f892c81333f0c7fb403590d204a404c876b069a114c0b080a329f200d40c988df02f20a3415d8b06851b1dac229875f26aa14cc8cf93270f1a1c7c497869d1a32121c23d8b5d021e0aec51e8d011051064e04c924502c104a60c98099806a028c14681290a66111464c809902c244246518ca10cba14cc69c8c9d209642e2146c0a3006a346404c8129099214cc0b0910911aa05f42f284eb2b9256441d791630e42005c1a786c10f5a1ecc9da855d07d20a342424445892a00d423687f9088e058405181290a6634e404c910929f2137c2d3865d1eee42e42228f47134a53d448345a7814653e456b459b8d9a56da26fc495014600d434b4495888e04a404c84950586028c01a8d19099205842438caf199a01cc1db86cd192256dc8d28c7f10320c147054495806a0264330446d81322dea223c035014614cc964812916d6058469c809922122d845b4865d28fa42e2094c16111aa05f419b80a3006a53e468c84870132574c0948533194611b426f95c909d610443a98579080a21d408687110bca06b42cd856f0b4e197424a8a37088d169e19b80a3006a0584a7c85331a32121c46a80992ba604a4651846d09be05f4275840508221d4cae485e5035a28f4223459b82c20cdc051803529f2346424388d50132574c0948533194611b426f817d09d6101420887532b9217940d68a33088d137e3fc8c99159606b40878ca10cba137c64d80b9085a4bec3aa8abf2cba11c226fc10f2e3e1c4464d849581722c54216890725f61d543bb446d814614cc9648b5d025311b409480a32ba600d404c866105863244ae78cc488db028c299809925921aaa094c0a32ba602640b088d502fa346429994f90252179427595c9082210142998753035a111c1618a78888f462442c87ad276a5a6c8b5860e8253028ca7c8ad90252028cae981611a32121c01a8cbd021e333c6638c930ad610b405c816712524bea094c0a30a664b245b5409982c2028c29992c929f23aac04c85330b3a2d745658447192d02660b0859d035a028c75588d502fa14cc96494f9006a15e404c84d309d65724ac88c3d0e42004400b8015103a25743a981292d3502660518eab02c2346429992c929f200d423687f9013216740d6848715122b445668931159e1254569409981460584a7c853325923aac23680a302c234642ce8eab006a14cc96486e90132028c0b08d190b3a3aac01a853325921ba426f81ad066e0f7c4f191f90ea6319c64544df9952573c64340998b3a06b44b08b6316ca2d7c80b807323f21484b15971f11161c4404c446d8b3a14cc2364495876e147c8fc8b1509be5c7a236cb6b1962331c1ef8ad8851b0a6c146416190d205821c8d38323ae1d320b0c161069a237c0be853301464b24a7c866908da0e443b582bb08a50e4627692cb1942489c25d8acb16ba325c1c88c9a88db05840c9c34d0ed61f620b0c1930cd211b40b080a30a664b24a7c8035066e265c5834161814653e40b0446d8146346425d8533259253e42368b0b16662c9454d95cf15f911b60518d1909763aac29992c929f211b424a8aff151e2c0c5d884e2892b028c68c84bb1d5653e424a8ad106ba573c2718af0892b028c29992c929f22a22236ca9916122c4c591835d07ba574415e96172e362ab2221c37d213d0e4603983dd01720bd42368d24832719a40c980a30a664b2419b8391194615bc5368b5c8723064cb868193014614cc2cd817d1a324b2401a8337069e2dec1c894fb0b4e563c09582c317190e463ab856f0aea121c09582c316d233346488b8d173a134429094d9267e059ca4a8069096e222448388930a0232bc9d181cf88860ff20c9c1930146346425d8533259200d40e789c11b21073e0518d190da214cc9648cdd16da3254ae784948327073c0518d1909763aac299859b02fa4b2401a8337072215bc0c995c90e221834483913b1832326a0c9c3910ade2d744dc86570baa5c640c945d582562f840478d390ffd0e4654f8b991af634ac28082f4839f028c68c84bb1d5614cc2cd817d090e4b2409580350af20cdc0e784d32b9253ec61e95910e2200440098015019204a4143856f0c1a241c15e82f300ee01cc1c896b517e50bce7428e788253458cb8c862f047e04a461b4287857a2f1a0e7c34f097604ac051828706fa298c7b580cd01ae3e540e78ef0850f095c25d86d1025614cc01a80a30af25c6c69c808f113237ac73c87ff050e1bbc75887531e060af42ea82f31d792266038884d80e62eea3ffcef51cf2112c78247d9856e114a334c035014619a434bd4f9159d19a634b80a3006a14cc64c8d1925921ba425d86688dd3329c5b083df19691a5e051803519323aac3304669806a19861618cba892b125466d460b902e091c42e81c089c70f749c595d11142141448d92bc8983149c03984a124ed125625d8cc881cf047418f82fa806b028ca7c8869006a2b2c161803514d62b5a01ac0a30a66346425980e7006a441c64b8b5d088f0f7c64d4035858600d407380a31a3212cc2999107195e) (ReplayFast.packedGroup 6 0x335a2c5cfcb124e162c5b549278b16254c4938fcb0a4a15a453349278b160d1c1c7892729d206c40d48a88924f3f2c49385690b1625540d88a8d209a2b5a4aac7570e6615a41a3838f073a0d449a8891d236e2a244b0896516d212bca1d8c4f16be2d940acc15921c1249e2c5895316da369456d458b924e162c4a996c119b9249e2c589532d821c5c64a458b8b16254c4ab458b92a60d1c1c7837f0b1653a40d889548b17254c1a3838f06fe162c493895529ca2e1a493c569068e0e3c0d8839d06a2249c4b393ab227a5aa4b84496799a25ccc64a458b8ad20d1c1c7837f00de060c1ce81630abe0d448ec928f0e0e44ec45c88c30b16121c25784611b960f046d64957a72633724aacb8316f5254e1a3847085e70bcc06880d71e29252e0c2868726d524d666e8c812d822daa337c65d0cde507a493c347020a514a489c57727d252aa463c6210ea51fae07485188fa701e488f44298fa6145c1f584288fa74444242855f0da5199e25f93008bff17fc28344fd8a6e5b62238c38f0ccd10c60479573086235421eac38f2a910e6e29d88c70e9d0e3e1a39427071e0d1c1cd87d30d0a4f843ca87610e7e1c9459e43a38ace5aba1cdc323071e1dac1a3895506320c8443487cf07360e8c23884db0a5a1c9ca2584ed1e7e13f43ca943500920f544918977124e255c4b88c6112cd11c65b384710fd6244c5ac85250d2e2c942b28b3e92272a345498a09152e2a5457385670a3a1ccc48947eb96fa2a6c57c8b4287470c841cd838f0f9e21a418c895506460d1c18083a30a5a1c9ca2584ed1e7e1e541d7943500920f54079892313d61fac49a90c506c6469c4a549359336254c50a8c6114b5248e4fe90ec8fd725ec53b91dd117a43745ea8ce30fd634f21d1c3a32b12323c56a8ccb12462f0a1d1c3a3126a431463f8cbb15ae31845e24935874624d40878995179e2bfc68649958a4a4cec40c913b23ba22e4b4b953917fd24d60b38a0916622ca449a8ae6874725ec1d196c116810e8e5ef83a319dd25ee5048add15e625ec57e439b933206d41c783470d1e26641cd93e72ca22c542ae899493330e3c34783470306266487f4471967211c45464999ac6249324aacb4b071f0d1c5768955071d0e8e57e8d4102222bfa1c7cb5515da0d1c1808319064621a41c783a313322dac66a961715b201c42928135101644ec98e933b1a3926661018d5519da26645968b7087471f1c576438f90d22bb41d187c7071e2d9c18c832315122dbc2b48203068e1a1c149919108ce121c9ca8b58871f1f5c43483230632080c180837f15de1d6c5c18071021e0e3c52b95892956206440f8cb918fa335c8ee891f170a1ccc80a87a3198632b434e8b8c94af043c57f8aad06c632fa1c7c38f0fae21a419183190d0e1f8452b9589011e2c4a5c1cad515b601bc1b18b8695df0e3c3eb886906460c64180837f16f601c40878b8315de355cac48d3b19d22e146a286bf1712202c80a8d33171b18b49964b89a276213c0c882e7016638525c2c10f091e5ad4ae8880b09e604d25c1c8690602361434387e114ae35149718d3296f72b540378b7a87472bb443483230632080c1a38b7107462a245b38b6f96b231845b04471970a2dbc6308b8287471f5c1d1835110d20c8c18c83010f8e2ab456a810f191e1d6c0b394ab1032207c65c8c7d19ae477448f856f08e21ccc80a87a3198632b434e862d242e12e49084aad8ad22ab45c3c56916f61d6c0b3914515b52dee2b48afd15ba4a545794159820a07840ac4b718d0e591ca914aed868e509c5768b5586422f1c190886917860c641918321153a2edc5da871716692666676899915f52bb67e58aec965b2bec5c48d5518c21f8469f4aed90d20c8c18c8301058231fc5968ad719a615a45768aad170d2cb65d78dcf1ab22cbc1af96c32d2d2bb638b8b688fd704443f54a99965a2bec54c90c516652b9e5738a8b15da431456e47eb8a4a01c43f590de96832b745e58ce716de043c9cc415982b2446a530c4a514c125ae4b58ffa967b0a3c7a486f6965750b482f4b25a486441448c4b118abe118210ccb110432400a58dc3e507d2132258ac79522aa0a4a589cef101ae3daa588ceb1040a3af2585c45d05252c260c296e7008e0a22583c07101bd2c167bb876d1ef52bfe2b38afe960754c453b4aff894a534a57ccc61174d0b9608a836505ca47aa577c569155b01c4554c525021e1fac9fa4a9f8a4a043cb6b93f4951f4b7445e4a798c861b3a536d4d9240631c2533cb5b16b21a5c5b64a61895e2e9251eccdb240631fa51bc7110eda597c3a84a33ae4a1ed2463d62f118e055a517d55b10fd2126192884893c7442c64d49c18e8a22b24dec0431b4526e675180d71e5d2696269920e9333318469f499783e60a649854231891a314a117c20f04610896117822488ff11fc8784989824e593a34dc31f0d35250e28a8e068fa300d43e846b38b921aca497c7611bdd24b601a8c009253159c806444f891e113a470c61d2355234e3e58efa91671f2c7c54899988623821ccc5af0731222e18c8ed690ff411c58d48498f963f22414c5091abd0c561b483148ff30dc44de47d98412369a374c0c7035a4d7a355d3c52b1631222eac35d0ba91a5e962924283471afc0d1467f848e0702334c20d293a3fca330cf831e6909ae483826b121d)) (q (ReplayFast.packedGroup 6 0x135427788810a660ea43ea8a6b259a12ec75584532e3254aa229c35d0312114c5438ab91576579c55b445388a630a461596f1184d114e2298757060a4e7c90192e102c6202c05982f3006a01a427ed3bd025d13be60e971d168a307401a93fe89ab308c60e9263156213546098c1d11aa06ac22984ef168a54bc60844ef86020c144cf89a324f6303a26ac869183911c64e08218868715a419d8e2a85cf14949f58111060a31341739243026a0d0c431963688ab12642928d3725310ff60f085a90d5d0f563a894a917650e3e1c78390879f102420b85188747367486886df21910e4685e86d90dba43321c7c6d70dbe430a1a4c339176d0d1e12d8f1709ba3d0a12ccfb304b23f12133c2671e5d09b6791826d1e35041e29781072bb10d164b0896500590c5624682310d4223ac37042e1802a00ac07586c6844748e424241b5909a2a72090c6212db502566cd91ed05a5014609087cf06920e3c1cf836f16ae2d2c43483cf0e4e01440d689c912ca27b44ff89e92ca20e8ca564051871e04843e78349073e2d5c1e78d9b16960dbc4348727062a1c9438f837f061a17e427e81b50e7a01443428bd880a31dac12b8347099e02541c890c120ea422c85990610446174c1a2886505c220c4381805121920a8c81f41b5871e04843e784fd036a2d5c1a4839f079e366c43481b107aa1dac12b837f118e40bc3a9808f068e181c02984cf012a0d1477f903f1f5241d48308daf10c10f5639287270e3e5b7c22a830d09fa58141ea850b0e7a0bcc1538f4a87ab231c62d82f2879f21a409087cf06920e3c5ab876b04ae0dfc3ca878f0d0a1a3c3b082d30e9e14b429b8dc5012a0e44830908b2166432c38283450bba23e21a3c68f27ce594426688fc862b27ec4f589e7139a521c4b0430da49e5032167c53f273d06d60908349071e4c0a04ac09507f904861c781210b160d1c0da95488243162c1b58121061a2daa090c58b02420d1c1c7836926dd04862c5836b061a2d9c2c5830d06d625942c5830d06d62da42c58121059e0e3c1ea8953061a0dac5308471079e2cd42678400859f0e3c1a3836920b649c418a917b059e559c147829304a24f72200c12b040601c451443cf8eae14942b48589117622d45b0865d0ede1c4474384d482430c34090858b06d62da2090c58b061a0dac4b2830d07aa254c2c5836b079e2db45b287570ad214941a3838f0b1222ec45a84af205a22f48ee888d06d2416c1b58401024210cc5af967900e60b042e88b3509ae07bc938917b05fa5bcc386850d0ea2483c308911b1456075caac440196b640b42b48b6315825104059842b2cf2100495284d585822cd21e7c58b068e40b41c7954906d20dac48084ef0ba20f3c2dc84d5080113be4808347205a0e3c1b491c70e421742238c36b16d90f562c5830d06d60d1c1b48a5515110c361ea830d19a90ff64438da9094236d21eac5ff068e162c23883d5061a335c37d838f068e0da49b783fd0a5a402c277916324e20c5438594e68df70e3c1a3858b061a0da49b783690df655bc66946fba4e20c543858e868bff0d1c816838f0b160da49b7954908e20f54186836b124e17fc1fe8901079e100436584d52ad60c542e8829914b11356480852d0e425af43a881770c6a26943869270880306b436785b90ba10f3e200857b079e0ebc26a817729910f3e480905b0ba21c84a7396bd079e04045174401920214b40d685d10b721c84a7396bd0ea20f3c080863510fe07bc8bd80c904a20aaa1feccd307fa01cc65643fd8eae043c647931d06c65364909881f1112202c48384f50a02247c098879f195a332c25683fd080215b44d345ff8242334c2ff8cc2824310ccb3b86fb221a12c4152829f0242118417b8289229e571a2ffcbad191d174682d85d087ab0f54186c58b068e0e3c18685ff10ae22fc1b4936f11e2159c9d58c9291e336e48628d3e917f162c1a3838f0fc2552242bc30d12a633722ffc30d0b160d1c1c785ff0f2e215c45f93ab12ae2bea45fc567074634bc58e48578b160dac1a3838f06fe01bc48294e915322cba2ffc30d0b160d1c2388347071e255c59945778e6217fc97a430d8b16254c2b48347071e0dfc1b4954914aa4dbc03789710aee4eac648856927561d5c9fa88bb116a043c16c838f04ae0dfc644865d17461dbc19f871110ca215c1608bb7061a3a1c6758c868aef0e3c1a3858b12a60da4aa48a5526de0dfc037897119b615a49fa88bf11e222ec45a8897117244ec2bb84af197e197464a875b02ce19cc9eb876f1c62332438880b312ce10ac0b0844d2dca33424b8c56915b64eac564490580de060c0c3890521f1259ea9d869d146e142caab495783625522196c32d16410f564ab858b068e0f524aad0fb23c9162e4348fcb0b1632042c58c7d0b160d1c1c7856912aa1d5c4b885252be622e445d88bd2242229c44691dd12ce1f5c9b794e906a247ec3cf85050a021a7489f897b16e612ac039840123ca0ff430880f3076a1d3481194c90e222dd47138b7892f714949d5955319c21f8454f84ab19c603cc1fe83b5076e5324673496792ce2d624bbc0f325b9259e4b38c7e92e315a41a3838f12e231fca7481b115164eac56e497196b2259e8628c7092ab162c4a98c8281ef03dc07a87e48b173f2c2c5895525ae2d9a4abc1b115a925562c5892792a6) (q (ReplayFast.packedGroup 6 0x3a5c1d0c6b303710e7e01589dd06db06b41d79136869f1acc4b6431784ce1494015802704f62904a668a352a7222e489d931d143509ee292835d2d8a52d448e879f0d3a3fc4823848701663894165426782ae24ca130c7572965057e1f98eec8057009c4ec82c313e5009e02880190056009c010815f295e014409b80190b6645a4759415f82be01442e085b30d320894349415f8696014409b8019004e16cc8b486aa82af00642e085b306da0984028813722d2055c3e7834b129a099a0abc5b304c2014400c836d22d20ebca1b83230a7606b42bd85c10b8a0084396865b02ae057c3a9921f127a470413d94c082bf014409b80190b8200ac01385b300421f5c349854282af16cc2e283af286e1cb432d8051003245a4191853b035a15ec2e0815702be487c3a887d7238209ee18b87690d8909860d6857b298e0ebca1b895b04c2498c13d426193fe0ebca1b826106da256c0d6857b298e0d3c1a28163217e27249cf8964869f27b44fb89c913d244f44b24345806a060a130c95b035a15eca63836d11be0ebca25863b02ea27fc00c802b004e00841308a1112d2283ca438a0084c30064015802700420d141a78261144d0d3e08a8733035a0ecc1d881671c6a121c1a7436d834e06c41d781b3286e06b42bd94c704f709ec4ec434d869a04da1a7c9ed139227a44958964862f312409b42919d720a3e147813684f727244f4896513da20b44e842618dc62892112c1ad096a1afc7f841a3a63e3ef20bdc29104c204de0d18453026e308c4cf89a313b62d140bd8c0f2be2304c1129711182220b460d422584f604dc0d18c23133e268caf8834e82f705ec61081a324f2308a0bdc27b026e068c611876b069e06c43e18316826f09ec0d18c23156204dc1bf834f243205ec1828377181d04de2298ab10a4a068c6118c130f86089409b839f06320db41d2439f84f60d2c6108c110346308c2298c0f0e2e2d149448373156603b49e5422584f60d2c61084532be622e489d83370f860894388828d088e26a44d5854d0eaa26fc3d793db184a0d449478b48844b1f0c2be852d09a609ec3a7874b158a0e5419082251f7105ee3db827b066e114c2be875f24324d541a891411836134c39384ed289614b42f2878d021205ec3a5878308b64c9c316937a86170c74b2d427b84f60c2c4ed8ab0861709ec5588b45073e0c2c1ea8c1108a60e8460d84912a063084a9387110ad2137a1d0c35508a65ccc607439f87aa304c3e1839f03620c8caa2439f84f62ac2185c3d50616304c1b683190f860e7a185c3d52a5609eca828ab084f709ec1858c1307aa04ac2c581370f860e822c5c27b0616304c1ea954706da1f0c29683190fe602d42f290fd20b61b0c5a944918ebe1edc406430b87aa09ec44084912a5509ee13d8c13181e162c185835906a62d22185c27b07aa303c2c58c1308a617e45a490431842491418545f9860a044422985252d8604d406880dd296d162e1ea827b1826303c95d84531842410c608427b84f6162c9ff8b4484f7068c6118c0f04f6306c22985f9182109ee22990e7117244ec99d81a3188a114c05a827b187617fe34e8a5e8b17114c29281a32742162c61a8c2502ce1f846149665016a30aa2fcc71718421c9c617458b82560dfc09b84530a4a068c3f0858b136e0b2c45c88bd2276477499d8307188a26ac4d48bb30a5a17e22c5c453034614ac2c590dd18c222e45d9913b267631144d589a90bf30c843fc458b88a614940d18c39135e31644d6871721d630847148c5687ab308c0d1c5ff0bf2068c60d84530b160f543158d2f0cde30821eac3d50f2e1ae22c5c5f908a65b042ff81a31836303c315858b184117fe2fc81a308a6304c2ff8711246a3084a938e828bff304c2fc84530bfe54acb608c0f0346306c29694e723924a1c1da80f30b5230522ffcc13156217e42ff81a31836114ca8181052e221c446108a211d06058c63446cb8baa0d741c345ff87aa2d142ff8c2107aa068c60d879708a61604b8881b90c561ae67dd8c0e8cdf15a45a645ff88a6162e2b4858a8bf32d141eac3d502da068c60d8ab1034e50f21eac3d50346306c4cf85d3835205b479981ad2d110f566088c1308a6149409581a318361e5c2c0875d0a5a174c61095270ad2111c1718711060248b41ea874e8ba7068c60d875d182605b4229944b09da0ebc0248101133e406c7118c0e8b5312ac54794428347068c2d48b4508a614742b2858911724484921816d0ba64c4460741a388a616a42e981a318262d240b685ff156a17e49888c248bff16a44ed8b488ba7114c2b2858b0ba6069c5a245d39562174c22981a31826303c2fcc51d0aca162445e91dd11724484427835b0e660b9c3d045d38ba6068c6098a6f2a55174e22981a30b0206e20d1c4db06fe1ae40d185a988a615942c5d3ab1821161e28e85650cdd068e0d1836b1689068e2c38453181e162c62086e3169216a40d18c3a8b53114c24c84530aca1b8c5a491e7156a4e542778bb28b17303c89884528b0f114c2c38c25218a2d1c0b6836f0b15161e2e98c210eae16a4229851d0aca12bc3718587169222e40b691211e66250461d45d38b52114c1a586e3284e2d222d4c73308a614742b28361095e4fb22c5ccdf1e6602cc5608c2a89df1f5c1908da088a73074229970089ab1b2c9104453983a) (ReplayFast.packedGroup 6 0xc14a978cd9265224b2177c1ad19a6212c079801906fe0bbc3cb8cd9062e0d440d68cd3031a0adc09b81b315ae062401a89ef19220df40b3833b2a5e4cfc99582bd060221741638bc5038207d4123828903ae455a177c1ad0f9a334a0d1c1ad19a6068c3e68cd8834706b4669884b15ae32840c481a31702202a0d1c7970eae068c08791e5195e3244a979495057a0c0427a8bc5026207bc3199656831b0d3c66c818d1921068e66d8c7f147a0c14970880b27bd06360d68cd3006a063418b8ca100a204dc3e4833d19b60d8c7ea418d835a334c1a882ef031a0db419d8ad7070e0c040d1436d803206b466988d50a660c5c1bf8189006a15e44f7952119220df419d88111742383c9fe88fa869f06b446f8cd2862f06b46698317069e237c66c434f862e0d3c1ae81ad19a600d47ea833b19210c5e0d68cd303662b5c18b8cdb06da3364648833b26564ab4a9782bd058e31fc180927117890db60d68cd30f9a006418b8cdb06ba06b466981b315ae043c0c4803513de0db43c887950eaa1d8c6488b7f1032207c48f85330e4e200c66684d10a4221b41cc8bc486db0c5c66d835d035a334c01a836d0d161a2409b8cbb015e0e7c648436d803206b466981b315ae0624087831719b60db43938ccd0a42134438f853306ba00d44f78c9116fe1d744368819103e2f1448f839921de0c3465d8137015e0e7e19c8f588733231c3108301063a31fc399898d10a10db600c8ad7035a334c01a89ef0f1e2dfc927881923ba14cc3a7874b0602187c80a8cae862f06b4669929f035a334c0d98ad719b20c5c63f8305102a324218bc019035a334c4f78779063a48320c6c1ad19a6063413d8ca1062e06ac4098b68862f063413d8ca1062e0d3e66d81ad11aa334a18bc1ad19a60d6c1ae8c7f23e62da213dc1ad10d2334a0c6c1ad19a6063401a8871227606045b4827b15ae4e6c929427b835a334c0c08b6924c6336ca6c8c90830300d40d58180831b06b466982ef01e621c40d68cd304f62b5c4ed810521e603f4081926303662da4666848719b6063434e8019035a334c43988a710e227bcb5a8cc52ab654042408caf148e32ea142c1ad0042334a13dcc91035a334c438913b234a00845b441ad835a336c1428b69062e328413d8ad719221d7480d836c835b0c5c65081ad16d20d3c1b6cc7f14de48321a7c1ad16d24aec66c8317194209ec56b9043192106b618b8ca104f62b5c4f7810f192221f41aa913b2aea22e466c90e7243233341bb84ed0a5a06b213dc3171942276c5b4828519b60d3c13d8c7e869f54149064317862e0d3c5b4836d1ad233621b6c34f16d2550456b85252be622e4890836d0f86336c9218c9086db2b5c1a78b692a821494af988bd23ba5a5c5e283210ad206a4028813719221a5c0158cdb0e2247443a7434f95ae0d3c6488c7f2676206489d91dd11725a5c86e8bc519760a1438b8cdb19b21f843de832106960e9a1a7cad7192214941428cdb23fe3364af988b9227619cc05a8cc484f7276c5b48c9102ce0d7c99d87072276333445c8b27288609ea18bc01913b62da41428cdb13de57c2142cc910eba059c4f78285194220d49d58c6b101622e42b385650b06121c65d8ccd062e2b5c0878855095632ba18bd607288632ba142cc910cca0a14648862b2ca90a16648949719b109ee65796071975068e00c89ef1922059c1aa91a5102e217413d8cd906761d6c1998335058e091caba952f19a60c241828035178a31fc0d181ef026e0beca908289114623d213dcc9111be334c13d8309060a2f1463f81ef150200641828c7f06122f148d2913b1172205c42e835502ce27bc1c294b521ce43741998335199a32ec163824709da1c9c084852d238e24bc0fa82fb0ea24d3488d85150cee1d8c326839884f7237c6698c91234a44ec45c8355234e03cc276965284cf00640e38ac2844b3aec819821d200106b600c93550f6e1d7c8d69329125e1e340abc8ff230d037ea218073249500ae19e828c804f0a147bd402182da06ac1a24019803227b401592f70359006601586b300560db401380df146212ac1338073062e15a42c081570032008404481ad075e06e44b68e971d322a7c25a80f3299252fa06fc34f004e16040ab8019004200ac1b6808904ce09ec06f86b30372567c4b740df84ce149418b834f2be609ec462880100560db401381570d6606b41d983b10dd602cc2c08019004202241d781b912de01cc255822523ee037c74b89730de2112c74e434f862e009c1a7856900560db413381ad07660ec45298a4300e612aca0888b922760e7c37580b30d66260455483832d650e7e013834f00560db452982670b02055c00c802101120e84acf434f862e15a42c0815700320084015836d0112099c01385c50b9216cc3df8c050d62121c82387b301660d4418d928d117244ecb59834f2b3e25bc50e887b2086281a18bc3170b0200ac1cf8157003200841b6808904ce06b41d783d52896347c3e58a5d19f2294a1eac15700320084015836d0112099c01385c50b9216cc5418a510f7e1ac4acf904706361eca1cfc1ad075e0ec46258c3f15050c5e0ab8019004200ac1b68089035a0ebc18b8c4b096a294438e8ff108be12ac8c54317a55e278418b802b073e1acc4ba439f84ce16040ab8019004200ac1b68089004e0ebc1cf8073076e)))) (q (q (ReplayFast.packedGroup 6 0x732495c5ef0d250e463818464871f0e3c36d8390924f0a7436949238c5e1be2490c60f074102a612880a889d300d407d8c9e89bb24d456c427b8f9a09ea09bc4e9026d095e12b84dc86f3095c1bc431784ae0c5a0a5c14b026d1fee3fd813692275bdc09b4905929604da480cb09026d23ee585813683b7095c0ed405180a204da3dcc7b9026d238e471813691f3095c9e748f584ae3eaa479d341026d23c681181368e071c0c09b48eba7ce04da46cd02d026d222e12b888a91ab095c7da48d39bb604da460c2572b1522fe12b89f88ceb19d409b48b384ae58fa444c25722bd221e9ad81369103095c8cc487f84ae468243bc2571a9921ce6c2813690e336fc09b486d98b604da432c2572749195632a813690c729cc09b4859acf204da3e8c7d1026d215e12b959890a3095ca8f484d84ae527a0fec1fd026d212e12b94289093095c9d641dd84ae077241ac25722910e9e1d381368cf719ec09b46798cf204da0ebc1d7026d0a0e141813684a7094c09b425184a204da3fcc257231d1a1e34381368d33095c34c425584ae0952149c293026d1a3634681368d171a2c09b41d983b204da340c681026d0a2614481368d27095c3494781ad2204da347c68f026d13a63b087810ff109ee9738529006a13b4393944b1e7e09ec3ca80490ec611749c787f909d10c361868136903b00d4393944b286a3872409c5c12391204608180fd0dd120360828186830306040ba480584ea3caa26ed58b1fdd0d1e7178347127609747d284dd20910d1e139834684fb464c13e48038a462b320acc5bd05f9006600c8158861b006418647fb803249722e8c0190ba11fe600c89228fc30064aad4429803210a23e7c01914151f2600c88488f7b00644cb40a38032028a3dcc01914711e3600c8a908bc300642f04783803224823bcc01925011dce00c916a8d8f0064363473d80321dca369c0190da51c7600c93b48e2f006499947038032481237dc0191ff91bae00c8f308dc7006446946c58032388a361c01911651b0600c93608d73006442c46b38032340233ac0190ce919c600c86708d630064b5b46ab803226ea344c019256d1a1600c93448cef0064a99467380324622337c019257d19a600c96028ccb00649fd465b80324f52326c019244918d600c95f08c57006494145f9803247e22eac01917b1172e00c8d4a8b93006455f45c780325632122c0190489171600c93388b830064a9445bd803223d22d9c0192699162e00c87788a8700645064515803247c226fc0192651123e00c86c089030064942445f8032493a22dc01911f5114e00c88028897006440243d5803220721d9c01923990ec600c9156875f006488d43a7803243b21d0c0190b9500b600c802c841b0a54106439f98fe33ec32e8cf087330fc431a4397803214643b9819722290e3601a8c8f19ae0d8c1b08b6706d631f21bcc01927b21a4c2e1864327690db62df8d10869f063419ec051057604da0cfc05102da337c502819e867314b4a6492b3081221d218bc8d92bea558a142c28b050a123c24c8db48517126c25384af1b610a166e184a51b6509ee01a878e84cb009471680f10dd1067e8a4829b1a9a067a0d1c01928961c9c2968025024a487c07685e50e960c9c497862126e64c1a086c685026d009601289d505b6273408689fb06ae068c13d89610baa059c51089f504ca0c049d5856526c6279a13dc9cd021a09ea132c1c703860e1c19b8339051604da086c9cd05b6068c086828512c209944ed89c512620d4c821830513ea0e1cad78339026d0a164e682db0346070c2de831713ea0a141a1893106021efc43389450cd2261218bd24505b504364e6831712c20d540864317939a0b6c0d1826513b62714498904311e627d2086c019034621dc8db90e713ce21c489d89cd05b6059cb62887d118224c408685670ad2540ca1b89df13ea0f043dc42ef838e070c0bd42db858606320d6c2c303590a161aa81a32aea27d213dc9fb050a09ec4e2428593b624c43ae901b034509ee09283752c7509960e281c906f2049417f41ff9c7a04da0e7c17d1ffd068e4f580351ffd00960d181cf071a01441a581c7038a00946f082aa804b00642e180290346073c1cb8017004a16d42e3838d03fe014409b81c7038607247a0900504ca0b6c4e241cf8386014409b81c70cc1068e0288137038e070c9e2418d831a0a145b4418d835a334c0d18ad729f206cc0c641a3839e09ec650812b05de068a0e7c27b19420c5c08781ad19a60cf466d835d0312346424381cf195e574c1b68cc509e65ad440592ed178a583c1be41cf869e06b4669853304f63284087833d19b60d7429381cf197650ac3fd8cc4839f01cc0e78cd9035a334c68c8487021e0e6440b8819114e22348ee8b19202a33341808bdd1c4d0e66095833d19b606245bf434f839e33640d68cd31a32121c299812b03120cf466d84f50a020db465783df198a50ac65d8b8100e622244059185163233320e7c27b194206b46698d19090e14cc19e8cdb06ba1d5c1a784f50a0213ec1b68caf00e60f7c662942b197632442b7933f0676536448988b5274622240e7436d84f6328408781ad19a60cf466d835d2ba6441c66295d119750d3e19e8cdb292a324219ec1ad19a61f04299926310d24b2456b8ca116d2006418b81ad19a627bc1bb8c9118fe) (q (ReplayFast.packedGroup 6 0x5b42bf837f004a003c056850d024a048c1258c770cd201b421b81a30efe3912056c52d066e31340b680ad197a31dc27680f582fa4c42056c06d004a02b40be810101631ba489440ad8a4a15fc27694c903aa0ed465884ab288601cc43a88bd07b64c32049c0250ba6024c055c0911949024e01285d301261aac6514093804a174c4ed8acb0a4a0cdc3ab84470e2202ac63993eb06a2024c28a40ab8e2202660b69311012705f4b5e406d82125832035c02b001f276c18c82b3001e2b2c5648051069606a456c968f031a13bc15a8a9c801f0acc007806b024a0dac6529707031a0b0494d8bb880d702ac00782b313b60c640ce8099194a0dec15989db0632439c45e91dd060e2ee44468c85022205b419b9219169e328cb46828d0e2202b40358537192e01cc2558a2b19d6184418086db12621d32035d21919460cdc14687150e261c44b46865721ce22f48ee8307177222e445d89d313ae044426885710afe0094b66818d0f12196464c8169192e3a1c319830124da04cc036806b01ea024c36d816113421f9439a87f7115202c41ed8df90a3105863ad816b02c210ac21784630962326a049c5110a2e065c04941698e22439c45e91dd111a01cc93292b519d5024e87388bd23ba15fc7438633060249b4099806901ea109421383c3078a115c36985630126209c1d940ad93b60c640b6817f01e604cc8f283011d0e325a04cc9db0632003c0128051069606a40568c9506e61f0c3f9819f27b6474404c87fd11fe0eca056c36f035201441a58337033e43947e180ed2d1a37243e18cdc8157003c1598c8d19a232741b987c306d606a40cf940b1b91003e159800f191a32741a5836b22b610ec63d400f8566276c18c816d066e11b40ce812506d632144eb89d30eba439c45c88bb118a226c8908801101e0d34651968d051a1c4c38a87990f3a1e6c1a88639034a39ec53780b319362ee424c8ac1119a1a945838e37015602b42b992ab02d20f840074799824a23841a88799034a02cc73d845519352386398850121ce22e4890889b0eba274c4eb81250f3e18e473d837519360694ad180b32b9a38da407c36b03991a8e5378bb8839b29bc0e6446d8aca0acc4ed8319066e10ec6428051069606a48738c9311764fac45a83512da2067c7e1443b93b60c6434b419d82da0cdc6398c7100a20d2c0d48c812d1a0a342368fc30e2206340cf829b0fae0e2490f819c8567276c18c8571066e0acc351880f189a271c63889c318f61d741ab84d10aca439c15e9141056e0b0c45c88bb117a2ed4180834d031a448445a888d049610ec3ce84ff2d1a0a342bb869d0a021cbc32b86391246226471b8487230a31d2407c6a30566203c49988e1190524ce19b830522820d4c64a88e181220b6a407c6a3056631ec6468cd120864aec66746a38566276c5638ac915a6159418c82c30d2e06340488ada8567276c1598a6f0c970af454e42b393b60acc18c816d0c960b0c15b82bd069a063487388b92242226c09283371cf629bc1ba9707177e260c4c38bc7034a2f24b46828d01660d5c22a92bd0e261a8c3528501255638da325ca6f057a2f0218cc51d0a4a2b4a159ca6f057a2eda125c33715b2313464041cd856a2ee20d6cbc706122b62015c02b16ba092c5b6950f035a00d45b382b316d6073419b853b063e21141618711057a06343a8862f1669092e0e6824b2e0e0632125c02b05862d720d6c02b16ba07340d68b6d2e0e0b6a0d6c02b16ba0c6401a8b67049606b218cc02b056e2d72125c03516ce2a2429282b316d600ac5ae833716b60a34b4685d70eb61b44b5888bd111a22ec45a88b9224215a44b1895f2a1e42ac171936d0f3e1c4c18083090a021cc431c889911a238dc24e8b5e8057073401a8b670566192c18c8a890a4a2d6c0288b6b0ad25a3c2c4802b031a22f43888b510fae22348ee8b5f04961d3403984ab24a22d92325c2b316d6073401a8b6716b6014469781b116ca1474b4784f903190ace1a58b5d069a192c544880f0f964d9c1598b34901f2d741a682b90319192e0e6864b24f22db2325cb5d069a0cdc32588c510f20acc59a80252a1e0e1c15c83010cb71b0c0c6464b806a2d9c292802521ce16245b2856716c2192c5af86ab14f606320e6c03516ce0cdc5ac865b151214944708b5d060a07345b5866b101e450407984ed16c9073647081cd0ed62d3a498c7bf0319238601a8b670696196c4708b6b0ad22a242928a6691c307341a58b6b006a2d9c32d8a890a4a2d6c3e3968f0319196e32d8b5d056e073243fc2bb0319196e5ac834b16d6196c5b6887f006a2d9c2b483372a062d6c9e3871104d64fe243fc03516ce0d2c5b5856916ca1474533465b804a18d20e6cb59006a2d9c19b805116ba0d345b58b5b0ad2410c54481cd16c2196c5b6887f1176231445a887927f21c4401a8b6720862a2429d894f06021d3c3df81ac90ff00d45b3887f16ca581ca218b5e90ff00d48738b668cb700d45b38569066e51246f3891d0e2246dca8190e716c907360288b5d069a2dac5ac843f10fe073445c893f16d9073601a8b6716c2159c5ac8025066e07340288b5d069a2dac5ad9043151221fc45d88b527f24f5c388818d0f7e14ec3a5865b1a2a1aec470487f806a2c9c5b341cd839a21fc0c682b916b921fe43f96ca839b1f1c1a740318062) (ReplayFast.packedGroup 6 0x121c1da92c322a202dc07b83ac813b15a400683370a5a02745658525021e4fd43c4828d117a326438891dd238e1fc48e4409d8ad20cdca81871127f2293c487409380de01b40158189006a024c0dc8167001a0cdc8b68c7306be4cec38388172276327445a88b9013a0634922950319461c4449c409d804a29ec64b8ae91936557436681410d621eb2049c06f0056003404992190c760d445748c9a81331494532409381260634037802b00da00340128337194615a404c8acb0a4a55d49fa87892d1a0d4445d8c990cae1ebc35c88a7261254642f283b501e6138464e4099801a45b463980990ad20034a8c87ad0d9a59ec64d409986be003408297331939024e037802b00da0034012924512ba1af4b658ca306a218ac3b2957515961bdc3329555020a5462037c34f0f8e0d3c3eb8051069601b4015800d01320e2c1ca80931c7e1984488864900de1a62049c051111623540498b1281330d3c3eb8051005601b430180930132027405683210c5e0e9446a86f705465152056c051117e2204444901107121d3204ec099069e1f5c71f8050813301b4015834f0c06024c3eb80510696195c04c884b013a02b405880f1a04a09bc7b540b187120832056c7d70cc2014204cc6570c0601441a58189066e0c8404c9673062e215ca6484dd06325a3204ec33717922f1cab8929d0ad220da04cc7d700a20c84317823d074a0a5412c409386be0d8c641406b8c1652aa015c02b00da003419b809900a2276c1a68acb194614943ad8093031a12bc3c4806b21be111c64c852d117a1c448dc91c723920ed44bb8c9681270034015809300d50266015806d001a02645a7809d194a02b40c6800d13b62b2c0078c9d0aca02d405881cd18e502c63ae8361016102d64ed8acb11864a3464b849913c502c639981110f96003401288b9117a44848ee87a32d2e1a745dc862f0d861bdc180878b262e499c64b40ad801a00ac4ed8acb02da009403590df09da042445c81010d8a44849218c72813b4aec5a7406d801a3214028834b192615a419b806d192a026404e818d0fae02b456493f52d8222ec63888b506d2222cb6886571c7d02b60068c85013a06341a58099192601b464a87570ad206c427c8c7125c20354b84409d801a0cf46424099804a00ac2e9806a80db003464280510696324c2b48025066e0dc43e186350f8e02d43d78ac9031a322c3aa85250cbe125c38d400d815a01b404c8c930ad20274006802b05b6324c1bf8b4f004a0cdcb8386bd0f7e31c431586f7022a195c34080f11211026603680ad192601b4006802b066e026445c96b121ce2b2464a8c8d2a6e3a0a04cc2b701321534006802b066e02c429284470ad20274b62890f0eea175c08788c9070e0c24b5888bd111a1c4462f8547224201b42b889cb139e32546388bb711ee487495e8577250e1c4c31c86d50a02321c71b88d1093902c604c854d224215a4056806d013a0034015837f006a0cdc15b89cb139e2b2464a853b0d963a0c135921d14da486c95e83010e221dd431c90a50ea222f427a85010e621cbca8186d50fb61844316888d1c6e323424e8c86813315a4036809d001a00aca458c9480db0274056800d00560dfc19b8167169e01b42b49575291602640588adb19a2169ca8140b1801a00ac036809d2aea1d6c1a18569015a0dfc5a78167066e02c416c9707031a0afc8e1830f10b653d44298641066902c619b800d005602b41bf8b4f00da026404e95750eb615a40b3802502662b4c3f6852d016104ce036800d00560d0c180802505b6044e35e868480db02b4006802b004a0cdc0898cdd0d964eac9568c6b29b24cac180915b282a160c6408487101622e4163852d00da04cc56c810f10aa510c6584133823a581cb4a815d2a7a0bea089c00d0056059c04e80ad066e044c640811518be1f8c56c8303178e219c16d4113801a00ac0b3809d015a0cdc1bb9707031a0afc5e381ef2a0a0c7417b8ad9058e5b14a5a885f066503c618084768163205c89d885d116a470c19993f9031a0b1c388864c813b003401583550cd6590cb83818d01e2003401596430cd60d4404e86cd0f6a1d94b83818d06aa02c204ec00d0cd600acb219707031a0d541a880f1013a1ed43b280b1aad607bc05840f1863a02c615f8bb6813b003401583550bfe322a04cc75b02ce0d542b4851d21ce20b4b46828d117244ec42d94f510fa0ccc19a809d022643548da949a801f0094355400d831201ac296800f09a615fc1bf8025006a02441bd898b257614540be940723921ca439086730e2e1ed439b873b169e15743b383b30ba2366c078800d1c2e145c30781f3013207f41cb4099831a05b42bf960d25820e3a006c0250a2a05f40788035280e134c4ed857f0176065c13283fd001a5064b06890b1b26090400182150369003e0c4806b13b602c456d8ac906ae003c2b4833705c62114180871101322b1c9f583030a462a747438acc816314b400796b1117622d405884db066e3134b4987110132271c4e180f5a15631c2058c00f0a4a05b419b8c95051a410c3888c8301ea4722007c00f015a3372007c9db001e2b64056c2b70699003e0c4806b066e003c2b380ad13b602c4649824b05c629bc0d640b1804a13b40be8101021202c2056c9db03120094092824b069a01ac15c86ab0319003e19b8c4d13b6))) (q (ReplayFast.packedGroup 6 0x816028948e82971c3432840bf817e052a0fcc25500a107de9e2828883bb0ebc0c1419383921c2c1d04191891624a2097c5650325045634587b880db04543ea8eab12fa2d7c08a87d529f225f4544812f022a06440ee806c83eb19c422f879080db25f4299806d16b10776039852702220c1409a82b71016466c3e8412f825e04544be8b6a822b077408a8191025e1f5475594f914d64bdcb8d8aeb1a26340cb788d0a83bb04540c887d51d56077497b81f50a6601b467083df19c907d60ee835d03221f543ae931d103e0adc48f810d0f3e1a7431786f683bb04540c887d51d5653e40ee8ae10a6601b20eec11506ba06443ea8eab12fa53e43cb837f14d600d4299806d103a2b8cace8ae5076e110a08ac35d025e1f5475594f914d604540ee851b09e6165c25d81f503ee2c74ae88b2283ef5c8c6cc90551b3d07d63ea81dd0a36165c25d8eab29f229ac40e84f3022a0d740fa81f70a3e32dcae88b1e83ef2c34ae88b0e83eb4ab4b9185211a61077695681150faa3aaca7c81dd25ee07d4b918c8683eb2bc41ee8ad083bb07742a38545273d07762ba87330a0e26720c8c1910faa53e4325419192fa07d415e92f714461f54755853307be2eea097c7d51d5653e401a92f703220774097835d09c607dc03981f9011e0af4773833b17ad07e63ea8eab032204bc0fb972303ba0d7427192f72e3631e20fbc7d51d5606440ee812f06ba138c97b94f915a104be3ea897d29f22a243ea8eab032214cc97b897d03ee04bc5bb835b060a4d440889713123104be3ea94f912fa3aac29981f70322149c03981dd0ade4b34243875707ba07e431796ed0602081434e86f70cae04bc975876e825f149c0398907121e243489087e7111e382ca24812f230a0ed407994c916f108161ee842d26364a5c282970e83f3023c15e8de915be2cda0fbd71903eb0af459a41dd8faa3aac0c8853325ee1d5ca7c8a6b006a07dc0ee81f501664b8457182bd2e322a920fbc97d14d62d820fac1dd162e02e47c8833b15e50776b9183df1a0e5c6415e8bfa83ab3124149419192fa29ac3ea94f925ee2d7c566835d021e32a405c81911036207c450891f194e573428092bc83a30a4442b93c4839b1a1c23341b58d0e0a4a0d7cbe10c3106b67738f090eda3c1206ac05504cd01be03780d501b63c2a0d1c1d705250576730815d0005067e0ee8184833b4b940c2418b84da09cc7d741898142071c13385bd1fb505fe74582051d1105f6460828282f31a3c233416982ba398401741618242114a0aece611545056e7eb8f2704f23ec20a0d13b1172206c450956509e64aaa099c31d03ed03de09280ec811b0fc404640f187661ed2056c10308b64ff433b4037806e02b205bce6b0dae3992058c57b2bdd02b604b81af0fee1fd48a5915d21ae1684126409da3961c0a04dc70b1a2102263b987ac80df3c9c0668f7c80db1f2cb8c402b8a5a112c8e4400d806a003404d83010056022456a853b00de2d9c04e8c7d00da06349ac92d719ad02760158035001a01bc04d830101122b5429d8b67066e48fc3a887110f0e3354036818d26b2335c04e860d0ee214f42b6856f0cae332c65c96072cde32b46618c8f2c2202e497c95f8813b00d4006809b060200ac0448ad50a7601b40c6935919ae01bc5b3890729b2323a035c5f12e062bd41e7402b80d618bc00680350056056a04dc00d006a01bc5b3802b193e0cdc647835502ce026cad98c7c8137003401a802b193e0b6c0068035191e022456a806f16ce00ac64f833723ea335c1aa91da811300d4006802b025602242748c9f00de2d9c19b809a811304ac006803500de2d9c0158c9f066e323c8d287df06aa059c40b881f06020c2442e88b5123e2f0c04e834d19aa1d6c19982c703ea07bc93882fb2b0e0ddc66b879f0d3a02240c687db0b765142044c1ef006a00340158c9f069a335431793a904861d440218711011257544798cb8813b003401a802b193e009415c865b169d026e3ef8c8e812707442ae92de80df003401a802b193e0b6c048800d006a00ac64f89db012631f42748cd706b6323c3ae806e8127003401a802b193e29bc061406f801a00d40158c9f066e3adc66b406d801a00d401581f880d7003401a802b05b6327a015c34f0fae0d3c006806d064200ac028806b20220a04078406d805601440368e591cae0e948088179106a3dac2b180cd10ee02847ca406d801a01ae3e3838c8057003401a836f16ce0d440158ad5191e52ac40f837106d2247c934402b869e1f5c0d88323074a00d400687c719ae0e344ed8b67005600d40068c8f07160e24006803518fa0d2c66a875b066e11ec0358051048e58ca035c683073500ae0068035191e059c028833706d2222c89284f100d62b52006c00d00da00ac0378093013632740068ca5013a525c651409d86c600340129711001e2b2c0c68525021e4eacb6180990ace121c2548c9910aa325a04dc565001a01bc0498ca500564eac036409380de00ac036800d066e024c3df87b7031a328c04e8c9d0a3a1e2464c809b159614ec0068c9d0a3a13442b483372be60a34b4688b90e22195c89d9389267610ac639846308ca0c7c08e8487076a1d44961944726f1026e00683370a3a1e2464c84d10ad2274c4eb8167021e4fd4b4688b90cae196489d9389031610ac04d846308ca) (q (ReplayFast.packedGroup 6 0x22f48ee88b9113600640b6927d016629bc15e80e100e62eec29b862d00d201b424c82b701ae02540c88bbc81c3003427e409580da00344398687036a12fc48281cd0cce244c14880f3008e0ed48c8961d258640d403291cf02822d9200cc06d0126003404a81d90032039c64189c3138e31ec64087570a3a439c45d88b501c231dc252812f08d21afc09f93a3088e195c389816b07a231d41db907d2106420437981130bf641fa0b5c62d2a9504fe04a80e7027e3202097c06d0126025400c80e7190231ec641812f027f0cec638412f98f204bc1ab8c70825f1d5c28e84470e222bdc5ac89db158e439c45e91dd1172448427f82bd228204bc5da83011d0e31d2070c06d0126025400c80e718f6439c45e91dd117622d445c912110b614746408c830eae271c4e1915b001a03d463c849915ee2d644ed816d158e0adc34381b5030a0a4463880f3008e042c123835706765a340e0960101c24fb427f879f0bae05ac3898731026218e44d040f5856e21ca073c09300da006407a813f13b6039c291851d19a22d946558af7057a18b425f8cc11bfe2f02073c13f13b603d4049806d012a00648ad82b710e6039c136413f80da025414340f5812601b404a801922b603d418c813f19ba0adc073413f812a01b400c915b012603d418c8589117a477445c91212892334456d8279197e0c1408883070a6e18b49368bc900d2318c66480691176225c45c889b01a2035c22740f5812601b400c89db01ea33445b690e7117244ec10f40f593b601b404a81f504de04fa00cc09500da006407a8287851a03cc143428d80da024c1468cdd15b2406c292901f0a7e3ab2146c06d01260a3456d9449123a46dc5c58b27056e2b444398ace851b14948ef96b0850f16041bf8281801a239207ac095190201b400c8ac7138e136c4e1809301ea320a13ccc8319ba32cc56d8569060a468a00cc06d0126025400689db00320a046418cb316da510c45c913b04f243a2140c9db00da003409f826f1902288413cc1632bbd09be95692031172510c643413f96b22dac5af835b128d00664ed806d0126025400680252c0e006409f826d03ea2d6457b8c7884db320c5b68cc906b22ba209fc62d0a5a15ec1f184b911b604fc43a41f580da50544ed81f5197a4a545b541f580da512448e91b717162c9c15e8cb5245e2ef20ecc06d012602540ec83c70e52540cb5e94e701e60ed4136826f03ea31d42d48ac684df32cc2d48ada83eb0d6c0fa426d996216a456c41f58e664fac9b6880283b301b4049809503b2148c28e83191956334463d8ccf13b60d6c3ab8b6515d24b84aa88cc083b30254036915b0126162445d88b503ea076438882b704da039c66e9175192909b604a806d22b632048ba8c7083eb07d42fa8265801a075210fd1c51929039e2c488bd23ba22e4890884f01ce1adca2489db16d5076604a806d22b616240fa88b9224218942fb82b703b20a1c049821f2892373210fc2bd176907d615b868082830a7c14e8e1681cf1ccc1ad93eb0f420b9c56c40c38e52540a04ac00d004a1f2c04a85ad0b5e19f437d4095804a003413187cb001a009404a892f03ea16dc036858101260dfc07380c302da26d40dc972081cf1f2c049837f001a00944ed87c906fa298c83d82bd0691030e3e5800d028101b615b806d043e2d9c0498cd701864b5c63e40c3818618bc18e93a9004a00341318925008607bc049806d19ae335410f8b6706fe323c19d932b058e039c36381b92a41030e03680c2843f01b410f80c284c71f2c08687950f221c9438f87630dd6175210fc2b700da276c56a809319ae00340128a6f18fa087c66a875723aa0cec647421f8f9604343718794833f03cc472406d92fa024c0368b6d075214cc97b92cd0faa2b6c66484c307be32ca0cec0a7280605ea0a0c19f286503ee02a819c8127024c01287bf01f6491466a94f90b3a25f4adf821f15b2331c5b58cb106024b8a07dc093004a0504180821f01f618bc5e1918d061247d456a40fb82820094180821f0f7e024ca2d970701f5087e3df8533259a17e43a94141ae0e024c0a089db24c62d9c63e8815191d05063b587bf01260dfc006802501221af4b65862b0eaa1d943b3814114d614ccadf971f0e2216749669359090e0c9c37b865711fe555404483a10d3220ec307823f2782145c14180f3055a02cc1318819043e477419d8ac918e24efc64342638cd6098cb598b5916c62d7c5b093bf24561222131c7ed1591087e40b881b116a22843bb853d0ade11bc65a414195aa2d9ca978c8e812702442c080928227197431c866311561aa205cc75f0f6e137c3c74093804a491405c821f2e0e098c3358093191655d41a18ad10602044a049c0250f7e45e43b283d50d76024c0a087b3096a0adc35d94310d0219d41f4854f05421782131c66b15d1087e92280b90f7e4914012800d0d7a5b2cb83862b0eca2d6ca418b591fba410c544811310ce19940a88b350b1a087a05ccb6b0172331c01287bf012632c46498523028212d465e95391172166c89d91c51901050696f855d0f7e1aec37a847d14fa1e0a05cc0b9197a1af401287bf0c560adc47840b9817205043f78c9284b31f043d6424dabe6486c27b92ce806f098c01b4159a0b60562125c7cd14e909062d7836c842b008c170420d9b5607da099c6210265) (ReplayFast.packedGroup 6 0x1ae4156835101660734a4181b519620cec64341cd96ba06d464b4033981a00ca0e0cac915b22a245658815158d06d608789552d6506be3e085330b2e037c32981a911fe009400c8035035e4424aaa867b0b721c745a982a703631f0417941af8ca61cfc47193550e3e0e9c9a384c90c1210920abc7c10c7a14cc01284d702ad06a63e0853311fe037c012801909be0de20cfc29d04b1037e991971f125a009400c87c10a6600d42be819f035208d43108629063a1a2438e81b10b66135c8e582d101be00741f7829d285606ba0d8c64f0c8605ea0d7d10902f506a693180350f820064b8f819f03525a6c99141a98f66078c44881d4833f0064b8f86270c3e00943e086890e3a0a74299892d220e442401a82908323003405c418b8ab6235c1d7416789a61364abe4161801a08e20a0c5590be62bd439d879081eb00340a080f509a64d1c2ab816102ce062c34784628317212411c4167828203d426985f514fd05860a084d301ea17d426b872d09a603d49a3841302ce070cb39919111b205820b3c0f50096134c9a385f50ab2143c2848653149a109c57a873b08ba1e420a0c167028105ae36d86df1cbd059e07a804b09a6156c26c81830bfa06120a0c5090ea203d420884d3268e070c26b96732322188c3fd413f827e0af41608d80827f2f9c1618c0281eb156c07a812f801a061207ac50f0a12011c07a84d909a6011c085855b0227051407dc00d030503d621286331b790006000825d04b637ca028c05101cf006443f40df8e92146417680ec816b00340fb40ab830e54444248792814b235c04340a38a1614340334095830e060c02083ae81230a146a3406d8c9217bc34c4019803221a4006806d003201440518df480db01b400c83230121024e006818a81230064028809100da00340d889b303b50246036801900a200340d8818a80db0064006806d064202440ea864926de0a540fc823b047a18c44c94091803201440488a1900262302048c00d003201b4190936f001a00640368321012201441c9829b053a1bdc42682f2812301441ce829b18ca010c42880a5030501b6036801900a2024404982b50129028e3eb8018812b2f0c5da8b351f7e2a72036c06d00310246048801881271f1c00c4091801a30ca00cc019014632645358c9f012a328c2b4800d190a024c5ae935d02da326c24c8091194a16ac639812506ea29bc93e8bb9056a06140da8901104a25fa049c019190a028c64c8a6b193e0254651856901264eac3df8ca48147006404980a30faa327a051c019164e22e489080a316ba02d46398c85248602aa05ac01901462d740b6927d0166276c73d8c9b164e22e444d92ab0a060f6c2448c9706ea0494565857f0d462bfc180853705f20ef428c40a38ace00640518c73190a4eacb838ca48147006459388b922764cec64240958f96024e00c800d0126327c535897d29f232645ae8eab1596325c03984a1012a326c1ee82f51909025675594f909761afc2cb800318ba142caf180fa81270064012809316ba025465295c5190a31cc99d835f22762ba445c8c9b164e028c64c4095803202d46518569012602545ae40b5803200340129245194a024c5ae8c6f193a159404ad3ab1909024e00c8093194603d404a8569016a22ec45a89db1596160400680e70cae1bbc3b787110e9a0c040898c97033e037a089c6ef0a6e1d2a073c0190126328c2b480b5117a477444688b9224205b44ed8acb0a4a024465280e70dee1844317862d1772325c0d78307246e31cc73d8c9a81cf006407340f580321d543ab87b11949025600c8093194615a405a88b9224205b44ed8acb0032024465280950dfa039e34e86bf25ea326c399845501ce31ca04ac0190c5e18b45dc8c9709561002049c025001a31bc13189db0b0223949cb81d11182419a036c1a9001a252200cc2b700320034012826280330254036858101260dfc00680f516da2dac0898b61003206e454496b11172216c15b86870306520ca878b5b0522058c33f4019812a03d400c831f16d6024c5b6806d2906543c42282bd0e222cd43178ef28227025404980f516da01b459388b91176448445a812f08d22dac3ab856912be258ca41950f2da24af43cf872f0e62044a097c06d164e231443c88bb116a22e404a80f516d6129421f809316da1d5c2b4858116c64a5c34e94832a1e0e1cb688301057a195c44c8b35098e248a07ac093025e3374036809301ea32fc09f88bb116a22e442d913b00320b640a08c952aea0d0c43e8167067657543ad84948283024cb2140f580da024c09f88b901ea3324b2196fc827f2c9ca2190e72d6232fc6598cd12c0e2b6a097c01900da009457b812f198e15ec09f8b272886439c65e8cb1199e12fc2e3413f825e22e4a6c8c92825f01b42b493ab06ba0adc57b812f164e510c12680b3252104be0368a210a9615a49d5835d04d61d5c45c88bb2242152490e8897257a02cc39787311916273c4e58873224e32246b08c8702261dbc2268711076a0edca738c8c81cf02cc93e40e1998e0cec6454095812a0c0400c812502da003415b837524fa29bc17e82971201025600c8e7b003205b44ed806d001a0094988927d018229bc04a85230a4a0c645668a9d18de0f1c0f084310c5a2b648dd821b06762b2204ac01914de288c00c8a6f13b6192c03684990596))))) (q (q (q (ReplayFast.packedGroup 6 0x1e141364121909259cca6488492ce60bec43280130886095c424967305f6110c43280430be600943c282630e3e0e8439d8120888721940098a1304a90bee17d81d30f0a23e4a6495548883009400d8013272e0dd221dc55f025d10c62b080fa84ff040c07e80bf0fc2558422d400d801a09fa217c00d110910ae00695b082fb00340be4401801a229211dc00d047509e60068278830700340c14141801a05021fec00d2801037e00680de87df00347e94137801a04da0bac00d02e90fb60068df087c3003440641dd801a077204ac00d0129056e006815a834700340d143df801a1eaa0d6c00d03590676006819c8157003405543dd801a228a0ffc00d03fd095e0068256868f00341a343d5801a11021e7c00d2a410f1e006961c861b003418643c3801a23ea1d9c00d0bb50ec60068778875b003492643a9801a221a147c00d051d0e9600688d8841b00341064331801a0cc21cec00d1a850e6e0068718872f0034b504395801a548a1c9c00d10e10e3e006886c871b0034990438b801a4f021c4c00d2d050e1e0068858870700348b9437f801a577a1bcc00d2a190dde006854286eb00341d84373801a3cea1b8c00d1be50dbe006879486db00343c8436b801a3e321b4c00d21110d76006908e86b7003484c4359801a3d321abc00d1c910d3e0069076869b0034764434b801a377a1a4c00d1c21061e0068186851300341444343801a42121a0c00d1dc50cf60068f5c866f00347394335801a3c8a199c00d1dc10c8e0068eb4864300347494319801a3c3a18bc00d1d7d0c3e0068e7e861300347684307801a422a182c00d21210c0e0068ee685f700346fa4001801a24ac3f486450c8e37c40008562830b003415e884903090be600687c485eb3b0c82c42ef886e56b2176c5370c3e27c2173d61f17dd045e08b802c85c300347eb429187d2263a029c00d00a502e60068025017106a600681a880c70fb428c80630c1d097e00693fe849b0034b408184842f25f412f4211801a085a077c00d042200340779093041f0a7c0e94031905e208c01841d3801a0a42077c00d01de421c06d8f6081df00340778ee501ae3d82077c00d052200341328f61049a40dc0e9820f001a0154077424d801a3d8406682971f1d074e0068f6103a6083e0668f8e83a7003413281d305c2464c41f90690086083c34e8055053641e41c182c5049a08dca5342e1801a1804834820f1a9e51c483c829b1f1d074e00682650086213484685fb05c208cc1149069206e0b9c7c782ed212a074c46791931a9e4a82176c26500862192173c00d04ca07b441988b103a6219484a42e1ace20992077c0ef1fb1083e006820f04233e3c0668f60841f00341088ee5041e0a42108c265001a0a4414b903704220b820bdc00d02f50b8e1f894b885c3343c846420f801a083c14b9036859f0034a1942cb804a0e82163c6db03b50afe36f81da857b00343c942b9801a1ad2135c04104d50ad60729658856708cc50f42a3824a4392149cdc121a21b54867428d80aa376434a41a58afe05b44f281a4850f011c003427f8b7216c422f878084f316d42e1869105dd09d616181da806b21a401a4183830e17640c1426d8bd609b2137c8c708a509b6324869284d714b430a4263886a1a9a12dc29f05e5057e0af8eeb21360fdc850415f82be3ba41fc909c82bf0fd40af42598e461cac1d0424da11a1b5c8494247801a589a0bec18302e205f211dc23b1fb209cc795423b847609fc402423b84ee3c8a11cc2510b81089e29291e0843f143c26b89208437145c28895bb0909082ea25852d2dd24642104d7090a820b3a0fcc29f124d07de1048eda83eb179c1a041e183c2464208cc1192c91078e1428e0083c318cc8b041db803206320eac1d51eee09d40ecc00d1ec9075613b8273001a425a0e8c7570cba0c520e6c6f9071e06320e0c29b053e1eca0dac86f0f5906ce39d87af053a1eb20d8c5bd05fd04de3ca81370f1d05d6475868f261102f63228768815b0094390872910ea0fb41d04035806a0c7c05e926306fa05d40d981b117f100d60d980250a6a00d42bc8183030e156c0b880ac836300d43d541af8fc2558401641a983ba040c0c3419f803209ea0abc77b0ed1037e4da8184811f053446b4089801a3d42019c033006a07543e085330b2e00cc04480df004a006401a85f3011e1d4c0ab82590e3a15742b087650e5a163411385e116361194273818482af037c3e085f3006600d44378290811f037c2f987c10066009401a808f0c421c7441e8290811f037c2f987c1004a00cc04480350b1a220414785b9107a1c72044c0351c6500ce01987c10a6623fc06f8025003250ac884871f0d6500ce931808f00661f0429988ff004a5a6c35c40338f8214cc00c802501be055c01a81a900660a240cf9107011e1cfc47f857d10de022412c93c1047e235c972419f89be4422047c035035200cc14487c10a6600943a9858b0536067c14e878d0c4253e404781b0833f00942c585330f821d4c2e4819e80671f0429980df004a00d40198753035e1d943b385b32c5e4f020d7c0330a661f043a9859704b2082c01287c104b2162c15382f28067037c329873f060206a414187c10a6623fc4348025003200d42cb81af09221c84884858d087e441c22e831d064a089ca6480f3247a070424880330ce6) (ReplayFast.packedGroup 6 0x15442a985550af602441b8c57f0af206e211cc23906e90dae0a281b886a73b0c1f983f91d810d1e82c905707ea3b1219ed42306f90cde22e9658866b43041fb90b28667433c191cf0507ee42e218ccf6d1cee3dc421185c68147028c3a84317a20e11da187c4b708ed0c2612980b485d70fbc00386f6857714ec2e2959509010ade76780d71e9d0a8e29c8476851b3c041fa90b482bf057c250427792b211da135c33b178d099e1a9835f09fd026622384e30132135212ec2950f79095e14981da84ab0dd425485c083bb070c1ee81dc83cf1b540c641d58a5a43642e0419583861cdc2d994e72dba1c3a0c2c3a30319022604480d7061105660ac8337019e0c3a0acc0d301b20c62090c33302420daa09ed36b071a04ba090c0d301960cf2077c42508ed035622f82bc81571b5c0c6400181aa11b404780ab01de04f422e80d503620ecc0c2812102b202d41f6824700021df492f8195037205dc47a8347056e0aec2634001815603bc047813d0766056405a82470242117400094e702ee0d1c15b84e8830b165406b833481df02ac1d9808f03a602840c2823b0b2a006409080ef09c20a6c1d981d3053e028443b87b481df21dc15e40ab8766023c07781d30156006411d81d5053e02842ca84e110ee0a6c3da418588da0352055c019076603bc0e980a110ee09940478257030a0af405581950b2a06e4267853911ea4d1c39b93308363035c1b840ef90fe035404786f108d903561d9833701aa0974077831702b319240508254827b117437786f10279053e25f8476827b12fc1ea84768277173ca3140d584ee0cda062c32301ae0dca047c08f01ba035c19e408f8666036c19b407783b60b04161850280bf03540c3805f0082023c03b8025018a053400c84e10afa062c07d40c5830e010406240d582b204f40c3805f0082023c06a8e19072e079a06ace3b04ca244402080fd02763454a2d80d515ea22bc6ea8dfc827b017c1ef8187008201dc062c39704d602942aa84a480bf00940c38c65018a017c09e881105f504f60ac80c518ca0a6c15140c580be31941c1813d18ca10c4012818702b20284062817f08b62fe417d95ed05ce053c0d883dd08e1053e4128470827b31940c3813d085e22cc1c7413d829e04f402f8c6502b20bec050829707b20bfa0a7c05f18ca10c40478077030e46b4412815905d60a7c3da801909c211c41738fe6827b017c6328431030e03f4081814f027a056414d829f02fe099c5fc87b50a620a3417345318f6a0bfc9c8428d852e0ef4412828c89171bc4270442f853602d202fc05f18ca0e0e14d815880bf3194012818702b202841c1826507ba017c2e0845b03050e0e0ac8019011e1fa40bf838285ef1ed42704159841a0f7405a405f85ee0044632805f003605648d6818685ef00440c38c6500ba018402f801d05ee2fe42c090f710ea042a047c187011e0f7407d85612c5e46f415e41e3804a31943f084cb03c50e0e1c18a3b0a05023e01280b5011e06442d1817f04be2fe424582e6811f009407d818700820ebc02d80570aaa156c43a808f030501de03b8345004a061c02083af00b6015c01a857910ea060a03bc345085e05c401080770a6202d463280c9053e0064a7e88df0b69168e14d8c648a6310bc13285e3016a05fc45682750a0505fe14b8c6480ef0d14217855b0ac200840b88035016a15e4632829b17f2031414f82970cda1ed429882e700ee05fa217c18707ba58bc8dd83dd006a17d4a71818286cf14342de9008849f108c217847683cf09ac052400586ce21ac418880903ce168c002824e8b8f0fdc23b45bb8d1e09922dac2652b0202d22d8d52d08ed16be03e84768b53006427045878eb21c4c2c345a789c2014a1f1c3e308ed168693084768b3b14c423b4497892e40c445c92b88b370a7c05a40f589a6155c2ad80f526ca03ec2ca86ac823341c4103903c80a3014408c413f80a204fa06fc05101bd06060288180873f01441cf428180a20a022c5c05114e10b9e02882e68b130144555407780a201da18dc05106350e76028839c8b070144a48458180a2524a2bbc05117d106e602881b88ae7014467d457180a2280a2b6c0511ae515a60288be28acb01446b5454f80a232622a6c051171d15260288cf08a8f01446b6454580a235d22a1c051193515060288d7c8a7f01445f2453d80a22e4229ac05119e5148e0288d768a3f014467a451b80a235fa28ac0511af514260288d888a0f01446c1450580a235c2281c051177113fe0288b3a89fb01445f644f980a22c0227bc051154113c60288c8489df014465144e980a23272271c0511595138602887da89bf01445ca44dd80a22e4a26dc051173113560288b5c86fb01441be44c980a23292263c0511b0112ee0288cf687130e2486544b58a6e4eea255c4d301ea4582254c25103a51296028857f037203ea250c42308ed12762ae836c810b021423b4499852e02d224ad37508ed12460e980b50bde1a42245c47114750676234819c8913058c1a2447780320b6c23b447b8e064c22130d31d06c6098223bc051192d11be021826488db035c0ec446984a202d222ac16d0da5113e11e844b853202d205dc0bb04a24452223c051193d110e0288c72864f0fa426a42fb80a20c9a136c11b2351098e08790148243098c2f981210ff1098e16780b504ca)) (q (ReplayFast.packedGroup 6 0x10148e79724848f0a4420e423b883e05d43e687cb27861072117c38f07ee03ba115c0250c2e473c074810b01f60f1c0c5838282af00943b1875f02ae117c137838f0c2e5c92107c41f03a507ae20f8557095611920f3d3b90a3106fe246842d089a239c44b83db11da597c20d417b8a82490c29a40a989b2155c2ad80a9005904ee3778607073103f62ae82bc81eb0a740bd40d3823614e2067ce71019e39f204fc0490305003e069800e812f12840af84ad00de0bd2049c38f0835013e25682248063132435085428013063407784ad11ba0892002c09705c20014004804f012603f401885c900be08ec0eb86d101ae3cac78e822f05d61bcc04f40978062025c17040318012063407a8031023f039c14140f5800a024c07e80f5031900c604980fd009e00242e4805f000a091c06b82c300623c7c78e8235040e09f45fa807310a60c4a07ac0d70daa3caa04fc13b1e51025e37889b88127013c004805f05c23194012809301ce075c14189b9054e2fe404b838d054e0e6c278809f06920cac706409f88f203d404f8023023d027e1de82d7005a1c3404f913281eb0ef400e806100ba0b44ae582fc812f319437380e703ae11e40ef841d0af2163c0ee80f521b1024e1078c64809f319415289b900be0024115800505c203f42e586f1031a00c606b86d71e51002663280b5052e319405a85c9053e03f4049800501ae3c6c78e8031290100162e4805f000a02d40048e8b18ca0a7c07e86011cde0c841398e8928be20848c981eb009e0e02004cc6500be1264002c1e7085e39bc190827303ce0a0c7468097037e075c17085c9046a08ac5fa8e8b070a001407e86010c7e51dc41c883103d6202400482d922060b7c74b82d30e021c2c46585dd1d410b7e22e92a6800b1bbc6328479054e190c9148bf90f2e0cac16f800483cf3a8c74e81d305c231942e8829f0de6079c07e45d19d3a0b1c74d442f9d360c84737827305c20a0c7468ea318ca1bc40c686d701fa0a9c0378bf8823f047c064438198ca0284190802505362fe427883291d1e061c02f85c108b603acb6e830b05a10b8601f80dd0ba10b162868517083109262578cb882b700fc06d8f2e807f00fc0ad80b480df0cac278403f81ce017c2e4815b1f820b8401f8f2700de380404b82a7054a08dc1198fdf1f6e3fa47e8832b05be092201fcfed01ce017c0ad8fc105c23c9c7008097046e08cca3b8fe91fa245741c2883f007d056e0ad85d503b5056e0ad8fb11e4e0b842e4806f1c0210bc02f859b052e3f7ca2f8fed1f6e0e0441088230c02464c4208d4f058a3f4436b95fa8bab039c1418e011fd6017c11b86dd222d174e36e81da8b3316742cc45d19cde036c74c45cf91ae02322e5c17f03a51726101805e87370e6c27845c78582076a2e2c41900fa106a24bc49703b516ee022944707da1f74b10407f8b7200641cc407980fe01e42d1c27b0351022e46b851901161022278c27509e112c630884b08b0314ec5d545538d0e063229cc3a30a3114de1ed927707c514c632e81da8a570f8c20c4513a3220992267c38f08311336337802d07464d5a263c16d025d130e1fa80ee897f134c0ea44bd840e12e61c683e3083512de063927c89630ed425044a58bbe1f62240c437017511de2b792d0843715ec10d43358a264a4a0c5c555031507e60e381f881c303842a14215960a076208ac0e7022904f620f813c81ab107c06a41578e12055a014c029042907fe0ff83348863039c2dd406d80da0a0a006c0e7001905d6073817482f3039c0bc43a981ce0ea2213c0e711a510960738862874f039c1d341ff81ce07fa1b6c41f06d9108e07386548843039c33c441f81ce1a3a1f8c0e70d15022e1f8808a883b0fc426643d187e20f421ebc3f107ad106e21384768833107c23b4417884211da1e4c3c908ed10562588476882712e423b4411882211da207c41308ed0f061e08476878b0f1423b440d882a11da205c40b08ed10262048476880f101c23b4405880a11da200c63108ed0fe631684768107020c23b43f78c4611da1e5c3cb08ed0fd630f847687e7103423b43ef8c4e11da1f6c41908ed0f9e20e847687cb103c23b43d9883611da1eac41708ed01ee03d84768103020423b43d38a5611da1d1c3e708ed0e3e1f28476871b14dc23b4383804a172a186c0e7061909760e2825c866b039c3478401220e04bca5c836e85db0fa4b7a427b828a0dd2112c3351dfd084e28795a8840f18cc23b41f7844a07dc7578213203107de10381f68417130c23b411987b6573206cc4bd08ed034e0698e75019e3a02069c0d301b23c42007cf931ece032c775400780fa070c02585f5268e458c08c9191000e003c39384ed04f6082c8d6892f05120e0c17640d1871a034406b8f10871b39d40668e8087070a44a61428981ce117c1444373824e0dd2144c3a70579046608c804b260e464208cd34706e6458a086c555025d03f674f80d71e5901f603e804507a601ec086814501fa00941e7802c821b01f402283d300f600941ba407d80fa0e0c13240918232409a03ecfad0812104c022803b07063fd43938373004a039c03e810d01221abc09bc4690b7901f629591c9004a134c073810d05f604dc03e877d012221d4074802d226a0a221b9c52b06e50e0e7fa85f5268e458c29582b306e71c9c3a840918af2) (q (ReplayFast.packedGroup 6 0x12c13780070956051c0f087531de6090c27096eb0afa1d9413682ef08b502162fa804b23220f841eb8085000903f607e8463086a0b2a08ac3f5074101d630980751d9a0d041978ec481ef1d44203851881db0ffc2798402800f003400340bb804a0c32055c4a10156093c037815e81570d4c1a34015802a145c2888087015614340e38265008e03da043c0ab038e021c00a81230a2e4a2c06380bb01da0bcc37286f1090503b60209621082611fa05dc015010e02ac06381c70042047c4c580bb059e0bcc12880410cdd02ee0e381250a2e143427080e7083e1e14128866f00920104076815d022a237426140ab810e0054012938103b219ba053c1830661021e05380ab002a048c28b85110a1a4a2c0b6857f004202d402380190996021c0cb80fa810f02d40e985ef02d2460c0439621046e1712053c015029602ac0538015024a03a4288816d0afe158c16a819d038e008405580a7002a145c288850d0176010407bc73d01ce094205dc15d0442132c37886f304ca03bc023967301761cf2055c01501ee0054055825f032e0676029819d045606869928f6a833b3e240668f4e8307060c27840ab802a145c288850d02da05d40d081cf015601240ce873c815702ac0cec0e7090102ae0b681750342073c0d58015024a145c288850d0cde011c0208265001a15fc0ae86f108b2497c245841d0f4a02ac077900923a506561958a3e8157118420e80aa82eb00540a5c19704bd005600c818d1c2e0004020928b2ae60054180806903f228b418e82c3088e110c274926f09c5025e1a186d706d1005600a8e170002015494580412c42081cab94015803207e494580011c2e010402a9621145a03cc0c6838d0ea21c441618447108e13a2000ce17018e00640128015145a385c0008047012e052c006877d0ec61d8426581d3053e07aa0a5c097145a00540fc80190002039c023802509c21d943b387a50296047c107857f0125052e01281d3041a124415581f30e05025e0b68a2d002a4a2c0fc93970032385c00080e702ce011c0c6857f0ac6052c00683a505ee0a7c0e9820d056a497c0ca80968297029ca0181d280034a2c70b801900020054516816d0afe02d4132859b052e052c17b80e7001a0a14265819d02ea158c06b8df6829719240c680f30efa13843b2814b2b2e0bfc16d8443088e138c08882c1044e140c1808244841f132c0f5c1cd0b66220a0d8c4e306762b62055c20701dd024e2ac84e10eca024c20e80ab0259024e2ac905111fa01242f6870307ae12d43dd809282eb0a142658002825b13841c6910e800304b41a58015145a385c0b68000825b00545168e1702da06c4000c57f018e023c00c84cb001a00042d387a5053e497c0e94001811e000401284cb083a00341c685a70f6a5c943b280ab880a0e3c23d401582da385c0558013002a0104096817483b3011c05a404f809e12820bac57f03d6014c0ba81d90ac60b5c2df843c83d744040ec846d0605076611d84f083070b4c595412d815601040238049002a28b470b816d025a02d20bac4f1077a09ca0a5c49b01c104b60ba81c90afe099416780190d1a063402980c7053e0a5c35c84f1047622dc0a582d1077a0b6492f8183093612bc16185228183035c78340ab83d64a2c70b84f1039204b415b829f04fa0d6c060846d03b20c0c107962107ce053c0558304856f072413e8330825b072415b812d20a60cbc13e905e825b0a7c85680c1162604b4b1083e7029e02ac85442b783920ca416f829f04fa3d3c83280c1056e588406d820f07ce053c055906285bf0ca419581c9208a09f607586e8839307240e384f1066209f4169c32b0652411213ec1c9038e13c4595833083d7385c06381ea84e7390c1948e5683d700640f5423b96260ca415b420f841e04b20ecc0db03b1083e11d830683d728b42658285060e429c0f5820f01d608ee830822b865213c20f5c1c9038e07aa107c6e91c2d07e60b681010212009436041eb86f213c204bc097049d060e865903f1dfe4324252902882f312fc0ae40fd8b7216b400680fd0e5a4dac23384e7025d03f623381790b7203f401285b70b6505e6132967301fa075c2d684b50ea208cc0abc1d3039a0a7c0b4413d8b3a14a41eb4063809216b43078063071e17041eb40fd8a26119a006c00d083e0094231817926d623f409e85570aa210d424e80fd025e114c39c804905c60e3c1158518801b003421885f303d607e422b91910096083c11d80d907ca0f040c1857f02da04bc0ab8562847710c40fc804b001a17cc17184ed07ad083e00684310be607e4025826f041e08ea137c2a30a5e0f5a107c0e704a2083a11dc025086207e48c8804b0476091e9a483748477009421881f92322012c00685f309ce0b8c22d8411048e1cec3e981f1241507e621881eb001a107c0128465049a4dfc0ba83950aa210ccb17859503f205240a2845b028e09b406982430de610720fcc23b02ea107c1ca859508620934023800d2c5e119421a855f26fe083c0dc81f904de0e3c1fb940884df0094229424782ae0db20c1c1b903050036006843123220ea2006c41f06de0eb4006859501f50036137841f01fa11942118763004a003400c85b304e60f34123828884e709bc212841f01fa039c2328049070e0f5a137c425083e03f42328049075a03ec211838d0782) (ReplayFast.packedGroup 6 0x101c04783c9020200b402e84d3225e43642aa8126811f019c1f6808f080e001c13284f1020a54fc218820703b10416033812d034a04340b0843b08fa19b2056c00704ca05d404f80e509e20aac12882b100ce04b405683d1288e0f5c0e78687009218140c6839907161ed4256830b03d24e445f540ad80ce04b404f80e505620aac1288175034a001c132880706120784082810d239204bc2af80ad075e0324b06847d0c0a0e8412c81e38032559a056c05d0159041626985c1020a017403083710a3107861bb805500090696285840d039e13940d28186839f0f441eb92b1002203220d2c5290a5e06e20bac09f01ca0ac40ba84c681cb027c072806d09a605b400384690afe019c12f8025025e06640cd815d0b82139448140e5813e073c036c0070612069400380b5038e019c0968045288e0f5c8d881cd043e0f5420484310d0e01b42bc8599031614648e7812e80db0734022806d09c2062c2be87a701c9073e0d28045000e11a40128101005a1f7402d8057024e155443a41a580ce001c05a819d853605720c8c0190d21027e003806702fe027c14a80b482ff01140a5c0b5052e057204fc17f038a019c00380b5052e027c1ba805902b9027e00380b5052e019c0968469038a06440f885c1005a02a422d83d7013e03a400783710295064600380b5052e019c02f800f028a167a0bfc35102fe06060b68015025d05fe0bf81fb03e62ed413384f082ff0d440e28067025a03c417381ef272104b62f685e70399019e04b817f066e004c0338021025a0c3c00880c901b254fc0c38595081e0bca0bfc067025a03642f6820b03c2071c129819f0d2103460bf81ce814717b40ce40678b8e04b42088405081e0f9400381e104a6094403383c301460a5c11f80970bda0cdca9f819d039e004408680d10536071c06481b908261a440c882e7162638e40aa875081a3031c0f540a3800e0f0c0f081c7025a1044202840f07ca028cabb823f05320a54068825d0bda0f2c12b83af0f6a28cc2ae821b03d503460f0812d081e104400380a3047e0a641e18067080a006426584850aba07e42f685f104ae0af427040a3825a019c00383c30b8e0784051833704c9028e202840f0796012413282f303f20e2c37884cb090a0a7436681a50145019e09683c10032132c00383e5081e10442e381e104a20f2406881c7080a078c11f8181020204bc3f080e300cd078e09683c10032132c003840f0822171c0f08251079203440e38405052e0a5424284290abe049e1bf81e281a3071c14c829d053e08fc22a801909961b34051c2e701a1019e8e495030b82019c09382fb014507e62af932f025d07ae00c84ca83c706e407d41e1800e02d20eec2c1031907661358502839f08fc02f419d89a64cbc0b0419784ca17b42da84ed07a106062af816f035d057e00a81b8825b0064096800707862372096c0970bda11740db83d107fa011400980110306085c00381b707a2005c00980110cd216d204fc09f030d025e0038264810b025c36f86d906b901b649b81848097129c124401b9cc61b647354007825a006c003806b00da070c02585f5268e06dc042919109560064080815f0302078c2d7837683031ba40dc415fa89a0ab415781f103de0ebc1029182825b006c02585f500d64d1c0db83d3000e464425580190af201b40e1944d23060ebc0f890d90559040600e810106e9006e096806b268e17d402581b707a602148c881c303a6057c00d801d074606740c68197039e31940b48989077616541498033088a038c14e8180839f15e403593470bea012c0db83d3095643620cbc01b003a065a0cec4010836082c0cbc281000a06e400084cc82bf074c03593470096070c11c412d80d64d1c2fa804b036e46440e185af04a901ae0429191009617d4035812d030e04bc0b6815f0b5e016c02b81b9225e0f5a0afc15f032e11740b44197825a04bc0b68187010a06e40af8187025e157c23181838b2a0bca0c0c18101a1057e096812f02da04340c3806b0bea012c04284ab037204f486c412d80d6012c042927309ca04b407d80050386062a096c06b010a49cc1e084e50032006c02584ab03860dc409681ab0cde07e40cd815f2b2a10720afc06b010a49cc27284e70bea46440b4823705661d42096c06b010a49cc1b884e5095606e409687dd21b205a20abd0d902b904b604281b906e201ac93984e5095616543ee812480d717d402581c306ea01ac1eb85c1025a1a1c254412d809601ac0428007025a58840c684ad011e00bc03981b109e100060cb8000825b070c02585f506ea01ac1eb85c108ba12a207ec37b09c101ae0ee804b03860dd4042800709560f048e7806b01fa0364202840f037204b400082f281fb012c0e1837503ba0f048e7808500d603f40ab84410096070c1ba81dd0782473c0b480010192078425c4001833600020abd1910bea12ac11b83d508120acc3a887530b06146207ec04b03860dd40ee83c1239e464425584630aa203f40a5c40907aa146207ec20702ad01ae04283c12dba17d4025800723221a1c0a7840103a61bfc0e6846301fa23f42a8870f096a1cec14c806b0485021600c804b232202149a381050386091a042c5f5009646440e1808507ae04141234125a1b20bca091d6ab06e902160e19191010a012c12383c10386464403c80350bea)))) (q (q (ReplayFast.packedGroup 6 0x19410380d080cb16bc04a405380160a0400c814f03720dc400a819906360dec14e8053001a138417983e704ad014e20f805306f6122a029c2f307b2102c07f85188017009400c82a30016014c07d81a90ab61554069400b8032014407389db054610540a780670022004c081804d01620324126811f083e0bcc270858112d60194077800b00f70cf4154406587ea1cdc04e405380320a8c073806700a60e8c08d96f900320a8c028805301ce019c1d180ef00ca10fc346820707ea46ec38184d701a604346f68e5b1c42051c0b9821d1c8d0196073806700320a8c02883a301de0a8c0a780e700ce003427083f50afa034c26b85570721014e00c80510546039c0339437082a053c1ba83af0272116c006937f0d1a19ec029848b0afa024c92f850f011e03ba029c0e706ea116c00c805100f6006420a80e713b600340288053012201940a382f3072601fc1508207048501fe3d9954d162501ee278845b02720bcc12882a5054e01fc053405180f6020401285a2803303a4012805101f606a40c38011003205340c5401981d200640128051035203ec2ad83cf002210742bd82ba80a3039c0338019083a10cc23280e9004a1a340288089029204e4012857b017e0fac28c84d7091e09fa05fc025017e116a044c0e9004a022403c80768113039c097816f0716006420e80e900ce10cc232802500a2022423a83e926a61eb43da87030e760ba48e540898d9a0222058c1d7009902260b0857b01ce019c2198465083e00940aa84f1025e05bc1c5818d26961ed429d829b0b02048c05a82d10542075c16081d9176a022406282dd069a035c1ac40518032039c033841d08661194028847901d2107c2d380b3086609fc4ed841f025e058c278809101620d541b184c8816313c40c7913b1172510c66a833b088d01460738067003210742198465083e122c07489db031a01440e482f300f2068416082e680a3039c0338019083a10cc232841f091603a434684f100a202fc17680250e06135c058812f02de03c4b6381af05e60be407b807902a2010c14a8399142e076207bc2f3016a01e44de40f18af611d40a982f2816309fc0a480b081d3006420e80f1037205b4097801501d20104b10819901ed03fe6fd80cd1c0903de1f5857b015903c607480e700ce006420e843308ca107c0c380412c420fac02a848501e21b3424540f181d2061c020962100aa09a2074c00501ce019c00c841d0866119420f81b902da04bc00a819b01d2122c3d387a929ed03a60dc816d025e00540cd82f281cb110c22384c90412135206ac55708c1025e04b8466815b21d4939409f8c4216cc103870f1322210a048d48309a9023e26b83f50595023602287dd07ad022e46b962080ff051c17e91ac80db184c048405980060654090403b80ce001c01d801b00b201140bf88ac80b3019c00d81cd011e01b402c85790afa16a4031405980ce006c09680070612016403f8025043d01fe03f803b00ce023c09684b50406022a03fc007003600ec02c8a17011e019c09684b504060c2428b80570c1e01fc16582f1016a0624158407f82860bea02cc067011e04b401d8007013e16e40fd80b5040612d403f80592b4e0714046409f80ce04b401d8203096a023c0038309038a027c02c83a10402135c09b8518813f145c287808a811f019c00d803b000e052c456408d83fa03a41ba407f800e13640fe80b480db107c03e401b813e019c09680070612009400d84d309ae0f5c08a401b800e00ec033812d013e023400d82190e6e376401280b504a201b41eb96bd03aa0572036c067025a027c0568025000e006c01d808f011a086439b83f507f20f0406a84e100da03c200dc067025a00ec04f808d000e0c2401280b504a212d410183ed288e134c03f83a10c3a006c2e788d7022e1eea00dc18d1c361d1400d408d800e0c2401280b504a212d410180670c0e0a5c1d0815d00b20fb4a23802d011a03fc39091c8815b027c033812d096a00ec101800706123fd48d881b709a60fd41fc80ad038a0e8439080e5031a1d144a1801b03e903960e28203000e375c07b846906cd02b604f8067025a46c47fa803b000e376410c8737004a5af42348178813f00ec0338007008a05fc13282190dda0634238809e811f00ec033812d000e0c24965808f008a01240bf8265042202b41e28190815b02b49668196815b14cc965820314d6165c0c683990e8a0c9c809849301c1023e2998067000e04b401d8203004a00cc2bc80ad036e0f5c05a8a6b2d0a165c269825107321cdc3dd83670cde16f4ae4808f027243649dc40ad880e14cc003830900ce04b401d8203004a15e41fa83a109ae146400c818d07da02d42cb82510e8a0d9c04fc1f70db2404a047c2b1055a09442de837c8077019c047803b00c71bf40c2403b800e0c24033812d013e039440382ab04a2023c0318175003200ea031c21f0afa03c43da8edd00c60e2a01dc18d010a073427882b1100e04b4056803b05ce0404008805500c20f5c25a841a8203017c0808105024e107c1e884b90191049e0c68691078a12b45f581e8820b46c421881d88203011413d9572807708fc02280550076109c1eb84e10812488406440ad8a5a02b411e823f0e76015440940ad80be0764b88819f0371023e0ba809f01ca0aac12882b1100e019c09681a5015a) (q (ReplayFast.packedGroup 6 0x354588920f25b203242bc801b062e167425082c511ae19b400c82b3045200a403d400d8016039c0078579016a071c024800d007601142cd80970d1a04f40c5812f009e102402880db01521faa028c00d009e0f04073800f0092011400580b5012e1a3409e81c7031649cc097404f801e002c0068049008a039c04b868d011a5882006c0490016003c06a842b0082003400ed621003a013c294810a809f003c2bc88d6801b0034005800f08c210cc2af80d503b6037c0198080801b021c007800b08c210cc024842b0082039c05a846701aa414427881c70af2076c00d800d010a013c18b859d099e235c00c870301b603ac0d880910e1e1cec9d48033272252ac161881f0992150c48f8ea6809f002c0078049085601042bc962100b6015c056404983b6039c00d800b009200ec25084ad00aa052c52282c3047e13da024c00b0b36057200cc00b001e15e406a80d90855003e04380e70016003c02481b900320f1c23080070b3609a2024c00f01ce002c02480070076166c04e4049801e076c00d800b01a6013a007c1db01ce003400780e90076006400681db0a76002c06a806b004a10ac96c845b11ae055a00cc0e70076021c00581b9078e1182007c00d03b60064035808701ce006c005806d0d921b3402881b9050213c41e380fb08c611842ad868d000e01242cd84b500f2031400780d100de016451f80ce80f301240738007010e006c07894f311ae113c18e81e680db039c005803b20a21ed2028c0e70036002c2788051000e0324588842b022602aa028c59b00160574012805107be112c03c81db095a021c006800b00da56945da81d904ce0d3a036c1db095a006c005806c810f039c043803b000e0254006825f13b6008407680e90aa603d2043c09501ce003400584670aa6008400c837b010e10aa04ac00b012a0272078c5a507aa0292014c0292a2a00b2076c15f050103a63d4801881bf006c005838d083103761ef85a481b711a401640d980820292069c0d3022610aa062c159024102560b6825f018a04ba02ac00b1a09006e00d80550016346202ac0d90036076c005802501b63a9402a8095076203141b540db85860b0425780dd01b61b642bb8e791ef208dc2cd40d98036002c04ecf73001609c2035c5790afa006200dc0e70016009400d80b500d62c4496c80d520a2118421580fb241e15443a180df02d20314336401b81b2002c04e846100360a7c0ae40d98016027423083b501b2195c0ed861100d20fb425680ed111a23bc370869d007502760ed80250aae15442ae843708660f1c21d809d0e86037e0a280410116235c1f985c114950276006800b02ba067414f80c5013a164c33640d98016025c00581d3106a118a069c00b1621032600580070506119a062c19b002902fe3688a78817b1b4446e40b18da21312053c6d103bd027e36884ca813b1b4417b40098da2002204dc6d10b69024e36881f4811f1b4413c40898da204fa040c6d1066901fe368839e80eb1b4496040658da2460a030c6d107390176368950680a71b44abf404d8da24822021c6d1279100de3688a4880471b44891401f8da21b3a00cc6d109c1005e9db8304802708dc1324011803e005cb10400b8016004401280130b2a163c07d807f030d004e00580d9006a00442598021002615e407f82690b22006405a80430115006600580d9006a00442d280e70966008400982690b2203fc2bc80190346022a00cc0e70016036401a80110966008400980ff08b21a3401180190ac206d2018c237023e3e7436d8f9e8047039c033800b0022036401a85a50966008400984650506008c099837d27220682011c00b01b212cc01080350022004c07383a514d6063436782c3004600c47bc4023858603340188fa0803300d406c857901f604bc2c880410115004e02a962100260322008c00b14d6063401a8021096603640088019004601340ee803700e62a1427b8aa72dfe00cc5574037804210fc0198eb11cf200dc763829b05ce2c4a026c2f30047002c2ca805f0033002c01084b30af200642ca858f079e0e5c3368c6480330094008800b006a00842598579016a006417980a1097e49cc064401981ce0044132867b001614cc01984b314d615e40338161009a0dd418581f12aee436406f922905610046005857901ce070c00c85950b22008c0b0801103ae04941ba401181ce019c011824d05061a340058161057200642ca81ff0b2200d401084b301b229ac2bc805d073204ec02985b90c0a163490f820d05f6004417880c90551017607380670046093434684f105060ae400580190b2a07fc2c88a6b031a008425980d924761d2c008809b019201d40ec83b28047002c00c859503fe164401a84b30af2039c033802308ca4c242ab843500ba17a4143804703861d3cb178a690b66064c39091cf24e6027a02ec02303a60064005859514d6063412d829280a748cc1cc4023801600842598053003a008c064800b03060062029c00b0af200640bb803501ce059c92f80470b2a07fc033810b29c61c2401980bc8033070c005803501f6061c1ee83af18ca0174030912f24e5002e00c80250016017c03280048017002c1408053003206e41b8801503320c6c04083d90816059c28c408185e600340a780fc80ff01040c54053816a009400c80e700ce014c1ca817d00be) (ReplayFast.packedGroup 6 0x205c40c8097114e477400e830f0a85007600d82631c4e0c04388824a801b18841484005801a0084002400d800a4c4c00684f1088e006c2b785250d2e110a006c01b003a007c28485252842009c45c857322420032013d313000b007401e8027079e023c0c38345000a017c0b780410b5e00b2013c027003a027c01f404580361d5c2b78531071a10b406d80d10c222254483844d0ede0ed43888fe501dd00fe3cb85a902b500f600d8027008a00f4058803e807b006c013801d007a136c28a80571142246c05584f0807b006c293856f0eae00f40878543003615d4216805700f6227427d8489112500f600d853d013a012c26f8095015a1372013c4d5003a1e5c087803d004e16a40ad8487071a001403483e7009e00043cb85a90ea5014645a89150ea1013e00d85a90a12159c8ca8584808f02f401f403d821e061c07991e5101600e6a6c84f0804f0c3c2cc401d84be13c400e836309a9007646f8447003604ac46f825f09e200bc04c401b84ea011a00bc76b000309d400b8009003a16a43a287470602011c223856f003e000427480df0a3a313c45c88bb117a226c8ee802709aa00f4271803900362aa201ec32500ed009e023856f088e0c044ed84e30072006c09a811108860c742e385028037011c00f806900e601c40138503015e032c05f801b083604642a14039808e0c047fc8abd00e2110c18e85028003011ca8196bd09c603cc55e8b031ff2110c26a806910f600040944027912e14c423b803d08a1007600e802109a9007601984c90eae011c2b785310602007422182e506ca4d4448b8897116a5b443b78705255a4e7c2a58165059a11244308079067d007618e8076802f039c00b8265002e02d405080c1003a018c01382bf205203c414f8f9a804f0064860401d8012028400b80c1003a171c13a80b501ae0eac04d85cd016e009c869902b1eea01dc31b80cd045a13a44158f9d2082070438980dd099201440de4027802e02d402780271e723de407a829f1e29009e00480a1002e030400e804f016e171c13a80b501ae026c2e68039019a03740138f8100ee072c116882b008e13a47c288b1076e186a06ec01704ea02d414f807705360c7485687b309e2110c1b084c881af42dc7b7804f019a42ec14f8f98803b028400b801c818317b4033805b00c5007605a801d009e0bcc14f80c0802f028400480d7002e17bc159801c81af002405080f701ae17bc02d82b3009e03060608f7881af001c15f838901ae0c8c11980dc81af085407e80d7035903f61ec874a81ef02840048657058e005a05bd1b929c602f41e940a1816e028413240b780ba192405a80a1846a01da02ac17700c900263a0800901ce1cec39f85eb00b6018c03380b70bd60124037955515ea0094120810900ca05c40bb818b097e3192004c2650e761cfc3298009058e007678180d71ee9002639d873f219e0afc86380092ce6019a004c73b0e7e194c00482570e8213ac12083bf06661ff438480ef07c600740d981d28013050432985f30e761cfc3a080552c5e002407b84a1057e174c146400984ae028400481d2817f02f405f400984ae03f423a800881fb193c058822f10de0072050c5791a324b4c17981d3014211e433640fb846e1d4a07bc225094103d6073806701e3039c2e380cd1ede06ec410919303da0a6479e40378bda00dc02d849481773f941c787250e3e02ea05fc09f00ce0f8c13b40318062076a051c0bf03b5002e00580a281db06fc0ed40eb801606da05ec00b017a076a058c1db001602c2053c1db0016029a04fc1db0016027a074c00b07a1038e00585c480fb002c03e4009801600240ed40df8b0e076a04dc1db0016026a049c09303b5023e0ed800b011d022604481da81b707440ed40d982d6076a040c08103b502de05b81da80ff076c005807e81ab0c540ed40d3975a076a068c23103b5033e005858903b5032621c81da818b4e1c0ed407583b6002c03a40ada00e076a055cea703b502a686281da813b25440ed406583b6002c032406180c2076a04bc3b903b5025647481da811b0fec0ed408788e6076a02ec00b00ba076a042cdc103b501ee44f81da80a7076c0058052809b01340ed40799dfa076a021c1db0016010a01bc03703b501be00581e28047008c0ed406d80164f42035d44103b5016e0ed800b28d501669eb81da80af478c0ed40558016038a028c69f03b5013e36b81da80971a840ed404980160642023c00b0a9d011624f81da805f128c0ed401f894e076a00ec01f03b5006e0348073097900660ed800b094e12bc00c80350586151a00cc1db0016006400d801d0066006200ec28b131606e200cc1db0016012c0ed800b00360074256849b094e121c0d5803504ea13e42b2856d0a9a141408780190ad201c4278949529b2098427a880b0d3a04c424a80f30875006600581db095a126c25382750aca0f8c00d81ab0a9a15b4243859d0af2009410384b90832020c00c854900534ab4278401980160c743a880e300320dcc19c401d890e4b2c0ed800b0095006e0ed800b090e12bc25684a70b3232e200cc00b1361003e2d28002801b490c278400b801e00d40ed80e70036002c0068007003212b400e802f01ae0c6200ec019001a003c00580e7000e10ac02380d5003900660068087001e002c07380070856011c233868d20a2))) (q (ReplayFast.packedGroup 6 0x1c4402c8003017200044c5837b01c2003404685e30011004e00d8003017201bc029800f0a6215bc278875b00162c9c45d88b50ede1c4402c8001011e490477980912766178c3e784428023000c0198447003600441c680030172003c00084f10eb615bc29885c9164e140c45d820700a1004600d801f000600cc023400f800602e4277400da432010a005c0030066111a004c38d0ea1000e00184c8800b006c1af93af164d000e0078797006a000c00a81a70019000e0078003002a00d400c8797023a001400585a9247e429410380170b4200247318093286e004c0088542802f0fbc57a400b80361e5c00a800f0006001408e802505465c44009856b002200742bd83e32bb65c9400b800b0619004600d800f006a00540d384f10192004426f401d801e00d400a81a709e2148c9d5853c802f006c3cb84f1002a003c0018005023a009415180350eba5c9400580170b420024071861100c2195c06a8542802f039c18f84d909ae0e9c144914f15021a6c14a828e800b04741518035071e0fd491f85a901ce038c05f8009028a0582001c00f002e047418f8003286e041c06180ea8007006c0078017063e047401a8015003202f407381a709e2004c00283b700060bf484d836303de00fa001c01b001e004c1db8035017a000c00c80e7000a005c7b6831f20de15ac00e85c7001e00d400a81a709e215dc9d584fe803b0b6410181ef062240ec42980cd23263e5c07c82a72161005e00d8797001e00d400a8019017a039c0d3837d0b16429c2d4971100260edc002909a802b000c27183e1002600d4223801b003e13c40548011189e22e489084d50f2e13c40b695092622031c0bd4013806a13c428d80a90022137416485448023006c2b3842d00d5003e00184e2801b006c223802f01c9002e1f887250579002605e85a1013d001600380e90bda0992001c009025600140dc800d001601cc00d80bd003e000c53785a4801b006c004800b017a01cc293812b000a0dc40dc801f09e21d7400b80110026159ca108697117a22348fb80c7001a1a7410984830a1614dc045890b0a3d003600d8009025600140dc800b0a4e13c43ae80170022004c2b38697018e007ca1088bd111a22e4890857100e602f40078bb502da0dc43cf879b06a2140400a940509820034015851e802f006c004804b12f2031425d40118036002429185350ace1a5a007c01b003e080c007400b8036007c00580110026159c2e38bb50b5613c2009c009088d00460058009025600140dc816d24fe12dc05980110b8e15da008c5c7092e14fa005c207071a00440058009025600140dc816d0f2e004c07380bf0942038c25c850f010200ea009c4ef002300243cb876b002e16a41c682070ea5002e00d8009025600140dc8371003e1e5c277800b03020d440cc84f10eba00441f1838d002624748db92b9088d004e3cf869d044500460dc816d06e2027c026807d0b5e020c1c682072896106428780bb01020734210877d00da042c1ba400b801204ac00281b903360602004c53300120074002812b001616940088595002600b400b891101f6026a009c12b000a002400580110b2a1694299801d0356004cb8a8021019e00a403f40218b4a004c0538f7704ae074c13280cd08f200c2008c0090256002c0088579003a14cc2cb8021004611bc04540238036007c06c8e5c8043006c00f873708de022c1ab81e509dd0046004812b00161694008801d01ce01bc01085b3046e0c22010c021004600b4299875100361d5c2b786570071008e00e801709dd002e2998009003a00140d585790f2e008c0138207010616bc01e8037001614ac04783af00ca17aca1c8017063a010201ec009004e16bc0418207004614cc00e8005035615e43cb8595061e5c5401e8911002e010626d851521c6021a01ec0491052170c1d78064804f007401180530cae14cc00480050af21e5c0138595061e103c051803d0082150c00d87570ade00240348005003e06ac02592972176171c044880b120e13fc290876f021e47ba020c01d0b8e13f2013c02d003600743cb8023006e009c1f7805b00ba191c24a861101b6150a01bc05301ce00dc051803a804f14cc00281ab0a5613c4013803f8b8e13fa005c50f00161062011c02d0036001401185950a66002400f8579025614c472f803f040e1cdc2dd80a529c6010485784e8807f00140118595007e1a740e6403f804209842784023803614cc004801d000a007c0d585790f2e346418783e7007e136c067853d0ade1d5c7338e69219e10b402580ad08d602140b187fd004500fe68c830f09e2009e06985428013006c002800900e6007c889801b0a6600140048073003a15e42cb80e700ce3bd401383b70a623c14274803da99205dc03a4027803637ac77a83b70a0e532405b872900aa1ffa004c01b004e00142ca802d01ce019c187859d003a007c0228009040e171c29f400981de3f940049716805b007427740278036007400f8027005a16c4103933509f900b600e80210a2a034c2784027803600742ce8021003e14c42b78757004e00b400180710a7e081c00b875100731c443b78039120d00b600d859d003e0f8c2d88417040e00dc77c80710a0500860108004804f006c2b7804b01da12c406d40218356135200ec4f1000a06ac26a92cb01ce019ca2584e9263a) (q (ReplayFast.packedGroup 2 0x1d4400385e70135001600d800f09e2002c59388bb116a016400180b92482024400280772a0a110a004c01b0012002c28e84d1001e13c40088b27117622d402c802f0eb614c400180b9006606e44c5837b013e038419690a2801300440018033002606e400d800f0a6215bc278875b00162c9c45d88b50ede) (ReplayFast.packedGroup 1 0x2750036000c05c84f101ce003c298856f0eb600040058b27117622d43b78711000a0024274852d29ce)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok37553 : (runProg 6 (evenMask 217) (s37553,get4 s37553 0) p37553).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H4_R1_H1_R1_H3_R1_H3_R1_H3_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z260 := (m.upC 5 0 [7, 1, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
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
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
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
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1000 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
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
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1438 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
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
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1881 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2099 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2100 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2101 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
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
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2235 := (m.upC 42 1 [46, 34] (by decide))
  have Z2237 := (m.upC 42 1 [46, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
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
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2700 := (m.upC 52 0 [48, 36, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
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
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2856 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3898 := (m.poolC true [11] [16, 32] 0 1 (by decide))
  have Z3906 := (m.poolC true [14] [16, 32] 0 1 (by decide))
  have Z3926 := (m.poolC true [26] [16, 32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4094 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4193 := (m.poolC true [14, 21] [16] 0 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4201 := (m.poolC true [14, 25] [16] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4222 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4280 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4292 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4317 := (m.poolC true [21, 25] [16] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4421 := (m.poolC true [25, 26] [16] 0 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4425 := (m.poolC true [25, 28] [16] 0 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4427 := (m.poolC true [25, 28] [32] 0 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4429 := (m.poolC true [25, 31] [16] 0 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4431 := (m.poolC true [25, 31] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4440 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4486 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4658 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4666 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 37, 38] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6025 := (m.poolC false [3, 63] [40] 0 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 15, 63] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 18, 30] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 27, 30] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 57, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [15, 29, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [15, 39, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [15, 51, 63] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [15, 53, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  intro h8 h16 h24 h26 h64 h70 h78 h87 h88 h90 h93 h110 h123 h124
  have u8 := posOk (f:=f) (i:=8) ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mpr h8)
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u26 := negOk (f:=f) (i:=26) (fun eq => h26 ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u72 := (R u8 Z353 8)
  have u14 := (R u78 Z671 78)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s37553 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3399,Z7408,(R u1 Z3 1)⟩,⟨Z986,(R Z4472 u93 93),Z986,Z986⟩,⟨Z1862,Z5401,Z1862,Z1862⟩,⟨(R u49 Z2588 49),Z6118,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z182,Z3635,Z7779,Z182⟩,⟨Z1126,Z4731,Z1126,Z1126⟩,⟨Z2046,(R (R Z5596 u26 26) u90 90),Z2046,Z2046⟩,⟨Z2773,Z6740,Z2773,Z2773⟩⟩,⟨⟨(R u78 Z492 78),Z3861,(R u78 Z492 78),(R u78 Z492 78)⟩,⟨Z1413,Z5013,Z1413,Z1413⟩,⟨(R u43 Z2222 43),Z5676,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨Z2893,Z6874,Z2893,Z2893⟩⟩,⟨⟨(R (R u78 Z720 78) u110 110),Z4252,(R (R u78 Z720 78) u110 110),(R (R u78 Z720 78) u110 110)⟩,⟨(R u24 Z1627 24),(R Z5259 u93 93),(R u24 Z1627 24),(R u24 Z1627 24)⟩,⟨Z2435,Z5775,Z2435,Z2435⟩,⟨Z3189,(R Z7081 u64 64),Z3189,Z3189⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3488,(R Z7460 u64 64),(R u65 Z27 65)⟩,⟨(R u24 Z1006 24),(R Z4528 u93 93),(R u24 Z1006 24),(R u24 Z1006 24)⟩,⟨Z1885,(R (R Z5441 u26 26) u90 90),Z1885,Z1885⟩,⟨(R u124 Z2663 124),(R Z6348 u64 64),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z232 65),Z3684,Z7803,(R u65 Z232 65)⟩,⟨(R u87 Z1191 87),Z4942,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨(R u8 Z2062 8),(R (R Z5613 u26 26) u90 90),(R u8 Z2062 8),(R u8 Z2062 8)⟩,⟨Z2795,(R Z6777 u16 16),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z554 107),Z3898,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨(R u124 Z1457 124),Z5038,(R u124 Z1457 124),(R u124 Z1457 124)⟩,⟨(R u43 Z2246 43),(R Z5709 u93 93),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z2975 124),(R (R Z6922 u16 16) u70 70),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨Z774,(R (R Z4319 u26 26) u90 90),Z774,Z774⟩,⟨Z1674,Z5283,Z1674,Z1674⟩,⟨(R u49 Z2491 49),Z5801,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3236 u64 64),(R Z7171 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3546,(R Z7560 u64 64),(R u65 Z63 65)⟩,⟨Z1039,Z4584,Z1039,Z1039⟩,⟨Z1944,(R Z5460 u93 93),Z1944,Z1944⟩,⟨(R u49 Z2700 49),Z6502,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3762,(R Z7836 u64 64),(R u87 Z343 87)⟩,⟨(R u24 (R u8 Z1220 8) 24),Z4962,(R u24 (R u8 Z1220 8) 24),(R u24 (R u8 Z1220 8) 24)⟩,⟨Z2089,(R (R Z5632 u26 26) u90 90),Z2089,Z2089⟩,⟨Z2827,Z6811,Z2827,Z2827⟩⟩,⟨⟨Z597,Z4092,Z597,Z597⟩,⟨(R Z1541 u26 26),Z5204,(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u45 Z2301 45),(R Z5731 u93 93),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3094 124),(R Z6963 u70 70),(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4368,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,(R (R Z5346 u26 26) u90 90),Z1768,Z1768⟩,⟨(R u113 Z2516 113),Z5842,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u124 Z3296 124),(R Z7326 u16 16),(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3598,(R Z7722 u64 64),(R u65 Z127 65)⟩,⟨Z1100,Z4652,Z1100,Z1100⟩,⟨(R (R Z1991 u70 70) u110 110),Z5495,(R (R Z1991 u70 70) u110 110),(R (R Z1991 u70 70) u110 110)⟩,⟨Z2750,Z6666,Z2750,Z2750⟩⟩,⟨⟨Z406,Z3818,Z406,Z406⟩,⟨Z1369,Z4993,Z1369,Z1369⟩,⟨Z2177,(R Z5654 u93 93),Z2177,Z2177⟩,⟨(R Z2861 u64 64),Z6850,(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z617,(R (R Z4202 u26 26) u90 90),Z617,Z617⟩,⟨Z1585,(R (R Z5239 u26 26) u90 90),Z1585,Z1585⟩,⟨(R u109 Z2327 109),Z5755,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3137 109),(R Z7005 u70 70),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z933 u90 90),(R (R Z4440 u26 26) u90 90),(R Z933 u90 90),(R Z933 u90 90)⟩,⟨(R u43 Z1802 43),Z5373,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2532 49),Z6005,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3319,(R Z7372 u16 16),Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3418,Z7414,(R u1 Z11 1)⟩,⟨Z992,Z4484,Z992,Z992⟩,⟨Z1867,Z5410,Z1867,Z1867⟩,⟨(R u113 Z2613 113),Z6202,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z189 u72 72),Z3652,Z7784,(R Z189 u72 72)⟩,⟨(R (R Z1142 u70 70) u88 88),(R (R Z4924 u26 26) u90 90),(R (R Z1142 u70 70) u88 88),(R (R Z1142 u70 70) u88 88)⟩,⟨Z2050,(R (R (R Z5600 u26 26) u90 90) u93 93),Z2050,Z2050⟩,⟨Z2777,(R Z6764 u16 16),Z2777,Z2777⟩⟩,⟨⟨(R u78 Z503 78),Z3874,(R u78 Z503 78),(R u78 Z503 78)⟩,⟨Z1430,Z5019,Z1430,Z1430⟩,⟨(R u107 Z2226 107),Z5682,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u113 Z2924 113),(R Z6883 u64 64),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z724,(R (R Z4264 u26 26) u90 90),Z724,Z724⟩,⟨Z1652,(R Z5266 u93 93),Z1652,Z1652⟩,⟨(R (R Z2458 u16 16) u64 64),Z5781,(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3199,(R Z7127 u64 64),Z3199,Z3199⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3495,(R Z7478 u64 64),(R u65 Z31 65)⟩,⟨Z1018,(R Z4538 u93 93),Z1018,Z1018⟩,⟨Z1889,Z5446,Z1889,Z1889⟩,⟨(R u124 Z2669 124),Z6406,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z244 u70 70),Z3716,(R Z7811 u64 64),(R Z244 u70 70)⟩,⟨(R (R u87 Z1195 87) u88 88),Z4947,(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2066,(R (R Z5618 u26 26) u90 90),Z2066,Z2066⟩,⟨(R Z2810 u23 23),Z6784,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z559,Z4056,Z559,Z559⟩,⟨Z1467,Z5046,Z1467,Z1467⟩,⟨(R u107 Z2269 107),(R Z5713 u93 93),(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R u124 Z2986 124),(R (R Z6927 u16 16) u70 70),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u78 Z806 78),(R Z4326 u93 93),(R u78 Z806 78),(R u78 Z806 78)⟩,⟨Z1678,Z5303,Z1678,Z1678⟩,⟨(R u49 Z2500 49),Z5807,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3246,(R Z7282 u64 64),Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3557,Z7598,(R u65 Z70 65)⟩,⟨(R Z1063 u23 23),Z4596,(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1961,Z5474,Z1961,Z1961⟩,⟨(R u113 Z2714 113),Z6578,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R Z348 u72 72),Z3767,(R Z7841 u64 64),(R Z348 u72 72)⟩,⟨(R Z1275 u26 26),(R (R (R Z4980 u26 26) u90 90) u93 93),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨(R Z2098 u72 72),(R (R Z5637 u26 26) u90 90),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u87 Z2831 87),Z6830,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z604,Z4104,Z604,Z604⟩,⟨Z1560,(R Z5211 u93 93),Z1560,Z1560⟩,⟨(R u45 Z2309 45),(R Z5736 u93 93),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3098 124),(R Z6969 u70 70),(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R (R Z4424 u26 26) u90 90),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1772,(R (R Z5351 u26 26) u90 90),Z1772,Z1772⟩,⟨(R u113 Z2520 113),Z5852,(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3300,(R Z7345 u16 16),Z3300,Z3300⟩⟩⟩,⟨⟨⟨Z141,Z3608,Z7737,Z141⟩,⟨Z1104,Z4668,Z1104,Z1104⟩,⟨Z1996,Z5501,Z1996,Z1996⟩,⟨Z2756,(R Z6698 u64 64),Z2756,Z2756⟩⟩,⟨⟨(R u65 Z434 65),Z3825,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1387,Z4998,Z1387,Z1387⟩,⟨(R Z2202 u110 110),(R Z5658 u93 93),(R Z2202 u110 110),(R Z2202 u110 110)⟩,⟨Z2872,Z6856,Z2872,Z2872⟩⟩,⟨⟨(R u45 Z637 45),Z4208,(R u45 Z637 45),(R u45 Z637 45)⟩,⟨(R u87 Z1603 87),(R (R Z5243 u26 26) u90 90),(R u87 Z1603 87),(R u87 Z1603 87)⟩,⟨(R u45 Z2332 45),Z5760,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨(R Z3153 u93 93),(R Z7012 u70 70),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z958 u23 23),(R (R Z4448 u26 26) u90 90),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1827 107),Z5377,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2552 113),(R Z6025 u64 64),(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3323,(R Z7383 u16 16),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3437,Z7440,(R u65 Z19 65)⟩,⟨(R u24 Z996 24),Z4496,(R u24 Z996 24),(R u24 Z996 24)⟩,⟨Z1875,(R (R (R Z5432 u26 26) u90 90) u93 93),Z1875,Z1875⟩,⟨Z2628,(R Z6260 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z193 u72 72),Z3665,(R Z7790 u64 64),(R Z193 u72 72)⟩,⟨(R Z1146 u70 70),Z4928,(R Z1146 u70 70),(R Z1146 u70 70)⟩,⟨Z2054,(R (R (R Z5604 u26 26) u90 90) u93 93),Z2054,Z2054⟩,⟨Z2781,(R Z6769 u16 16),Z2781,Z2781⟩⟩,⟨⟨(R u43 Z522 43),Z3879,(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1438 u60 60),Z5023,(R Z1438 u60 60),(R Z1438 u60 60)⟩,⟨(R u107 Z2234 107),Z5689,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z2946,(R Z6893 u70 70),Z2946,Z2946⟩⟩,⟨⟨(R Z749 u16 16),Z4280,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1658,Z5270,Z1658,Z1658⟩,⟨Z2479,Z5788,Z2479,Z2479⟩,⟨(R Z3208 u110 110),(R Z7144 u64 64),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3501,Z7526,(R u1 Z38 1)⟩,⟨Z1025,Z4556,Z1025,Z1025⟩,⟨Z1913,Z5450,Z1913,Z1913⟩,⟨Z2673,Z6418,Z2673,Z2673⟩⟩,⟨⟨(R Z272 u14 14),Z3735,Z7820,(R Z272 u14 14)⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4953 u26 26) u90 90),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2076,(R (R Z5623 u26 26) u90 90),Z2076,Z2076⟩,⟨Z2815,(R Z6792 u64 64),Z2815,Z2815⟩⟩,⟨⟨(R Z587 u16 16),(R (R Z4070 u26 26) u90 90),(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1477,Z5053,Z1477,Z1477⟩,⟨(R u107 Z2273 107),(R Z5719 u93 93),(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R u43 Z3016 43),(R Z6933 u70 70),(R u43 Z3016 43),(R u43 Z3016 43)⟩⟩,⟨⟨(R u78 Z815 78),Z4346,(R u78 Z815 78),(R u78 Z815 78)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5309,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2508 113),Z5818,(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3261,(R Z7301 u16 16),Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3575,Z7608,(R u1 Z91 1)⟩,⟨(R u87 Z1071 87),Z4616,(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1966,Z5480,Z1966,Z1966⟩,⟨(R u113 Z2725 113),(R Z6600 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u24 (R u8 Z359 8) 24),Z3794,(R Z7847 u64 64),(R u24 (R u8 Z359 8) 24)⟩,⟨(R (R Z1301 u90 90) u93 93),(R (R Z4984 u26 26) u90 90),(R (R Z1301 u90 90) u93 93),(R (R Z1301 u90 90) u93 93)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R (R Z5642 u26 26) u90 90),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2840,Z6839,Z2840,Z2840⟩⟩,⟨⟨Z608,Z4116,Z608,Z608⟩,⟨Z1572,Z5217,Z1572,Z1572⟩,⟨(R u109 Z2319 109),(R Z5742 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u124 (R Z3102 u123 123) 124),(R Z6992 u70 70),(R u124 (R Z3102 u123 123) 124),(R u124 (R Z3102 u123 123) 124)⟩⟩,⟨⟨Z906,(R (R (R Z4428 u26 26) u90 90) u93 93),Z906,Z906⟩,⟨Z1778,(R Z5363 u93 93),Z1778,Z1778⟩,⟨(R u49 Z2524 49),Z5865,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3304,(R Z7356 u16 16),Z3304,Z3304⟩⟩⟩,⟨⟨⟨(R u8 Z158 8),Z3614,Z7754,(R u8 Z158 8)⟩,⟨(R u24 Z1108 24),Z4692,(R u24 Z1108 24),(R u24 Z1108 24)⟩,⟨Z2021,(R (R (R Z5587 u26 26) u90 90) u93 93),Z2021,Z2021⟩,⟨Z2762,(R Z6718 u70 70),Z2762,Z2762⟩⟩,⟨⟨Z455,Z3829,Z455,Z455⟩,⟨Z1392,(R Z5003 u93 93),Z1392,Z1392⟩,⟨(R u43 Z2210 43),Z5664,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨Z2880,(R Z6862 u64 64),Z2880,Z2880⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z4222,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u87 Z1607 87),Z5248,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z5766,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨(R Z3180 u64 64),(R Z7022 u70 70),(R Z3180 u64 64),(R Z3180 u64 64)⟩⟩,⟨⟨(R u87 Z968 87),(R (R Z4455 u26 26) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1837,Z5382,Z1837,Z1837⟩,⟨(R u113 Z2556 113),(R Z6052 u70 70),(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3328,(R Z7389 u16 16),Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3463,Z7450,(R u65 Z23 65)⟩,⟨(R u24 Z1001 24),(R Z4514 u93 93),(R u24 Z1001 24),(R u24 Z1001 24)⟩,⟨Z1879,(R (R Z5436 u26 26) u90 90),Z1879,Z1879⟩,⟨Z2651,(R (R Z6292 u16 16) u64 64),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z206 1),Z3677,(R Z7795 u64 64),(R u1 Z206 1)⟩,⟨(R u87 Z1187 87),Z4935,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R u8 Z2058 8),(R (R Z5609 u26 26) u90 90),(R u8 Z2058 8),(R u8 Z2058 8)⟩,⟨Z2785,(R Z6773 u16 16),Z2785,Z2785⟩⟩,⟨⟨(R u107 Z545 107),Z3883,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u124 Z1446 124),Z5031,(R u124 Z1446 124),(R u124 Z1446 124)⟩,⟨(R (R u107 Z2241 107) u123 123),Z5696,(R (R u107 Z2241 107) u123 123),(R (R u107 Z2241 107) u123 123)⟩,⟨(R (R Z2970 u26 26) u60 60),(R Z6908 u70 70),(R (R Z2970 u26 26) u60 60),(R (R Z2970 u26 26) u60 60)⟩⟩,⟨⟨Z756,Z4308,Z756,Z756⟩,⟨Z1667,Z5275,Z1667,Z1667⟩,⟨(R Z2483 u110 110),Z5794,(R Z2483 u110 110),(R Z2483 u110 110)⟩,⟨Z3229,(R Z7157 u64 64),Z3229,Z3229⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3521,(R Z7538 u64 64),(R u1 Z42 1)⟩,⟨Z1035,Z4568,Z1035,Z1035⟩,⟨(R u109 Z1930 109),(R Z5456 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2682 49),Z6434,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u8 Z309 8),Z3758,(R Z7829 u64 64),(R u8 Z309 8)⟩,⟨(R u24 Z1216 24),Z4958,(R u24 Z1216 24),(R u24 Z1216 24)⟩,⟨Z2081,(R (R Z5627 u26 26) u90 90),Z2081,Z2081⟩,⟨(R u87 Z2820 87),Z6801,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z592,(R Z4080 u93 93),Z592,Z592⟩,⟨Z1521,(R Z5197 u93 93),Z1521,Z1521⟩,⟨(R u107 Z2277 107),(R Z5724 u93 93),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3090 124),(R (R Z6945 u64 64) u70 70),(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R Z828 u72 72),Z4354,(R Z828 u72 72),(R Z828 u72 72)⟩,⟨Z1745,(R (R Z5342 u26 26) u90 90),Z1745,Z1745⟩,⟨(R u113 Z2512 113),Z5833,(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3292,(R (R Z7319 u16 16) u64 64),Z3292,Z3292⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3585,Z7618,(R u65 Z117 65)⟩,⟨(R u24 Z1096 24),Z4636,(R u24 Z1096 24),(R u24 Z1096 24)⟩,⟨Z1972,Z5487,Z1972,Z1972⟩,⟨Z2736,(R Z6628 u64 64),Z2736,Z2736⟩⟩,⟨⟨(R u8 Z366 8),Z3811,(R u8 Z366 8),(R u8 Z366 8)⟩,⟨Z1360,(R (R Z4989 u26 26) u90 90),Z1360,Z1360⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5648 u26 26) u90 90),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u24 Z2850 24),Z6844,(R u24 Z2850 24),(R u24 Z2850 24)⟩⟩,⟨⟨Z613,Z4192,Z613,Z613⟩,⟨Z1578,(R (R Z5235 u26 26) u90 90),Z1578,Z1578⟩,⟨(R u109 Z2323 109),(R Z5748 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3111 45),(R Z7001 u70 70),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨Z922,(R (R Z4432 u26 26) u90 90),Z922,Z922⟩,⟨Z1782,(R Z5367 u93 93),Z1782,Z1782⟩,⟨(R u49 Z2528 49),Z5976,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨(R u124 Z3309 124),(R Z7366 u16 16),(R u124 Z3309 124),(R u124 Z3309 124)⟩⟩⟩,⟨⟨⟨Z175,Z3619,Z7772,Z175⟩,⟨Z1112,Z4714,Z1112,Z1112⟩,⟨Z2032,(R (R Z5591 u26 26) u90 90),Z2032,Z2032⟩,⟨Z2769,(R (R Z6730 u64 64) u70 70),Z2769,Z2769⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3845,(R (R Z484 u14 14) u26 26),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1409 u123 123),(R Z5008 u93 93),(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u43 Z2216 43),Z5668,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R Z2889 u88 88),Z6870,(R Z2889 u88 88),(R Z2889 u88 88)⟩⟩,⟨⟨(R u78 Z700 78),Z4236,(R u78 Z700 78),(R u78 Z700 78)⟩,⟨Z1617,Z5252,Z1617,Z1617⟩,⟨(R u109 (R u107 Z2409 107) 109),Z5770,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨(R Z3184 u64 64),(R (R Z7035 u64 64) u70 70),(R Z3184 u64 64),(R Z3184 u64 64)⟩⟩,⟨⟨(R u87 Z979 87),(R (R Z4465 u26 26) u90 90),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1856,Z5389,Z1856,Z1856⟩,⟨Z2575,(R Z6082 u70 70),Z2575,Z2575⟩,⟨Z3376,Z7401,Z3376,Z3376⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3412,(R Z7410 u64 64),(R u1 Z5 1)⟩,⟨Z989,Z4474,Z989,Z989⟩,⟨Z1863,Z5404,Z1863,Z1863⟩,⟨(R u113 Z2602 113),Z6148,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z183,Z3637,(R Z7781 u64 64),Z183⟩,⟨Z1128,Z4732,Z1128,Z1128⟩,⟨Z2047,(R (R Z5597 u26 26) u90 90),Z2047,Z2047⟩,⟨Z2774,Z6742,Z2774,Z2774⟩⟩,⟨⟨(R u78 Z496 78),Z3866,(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1418,Z5014,Z1418,Z1418⟩,⟨(R u43 Z2223 43),Z5678,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u49 Z2898 49),(R Z6877 u64 64),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R Z4261 u26 26) u90 90),(R (R u78 (R Z721 u70 70) 78) u110 110),(R (R u78 (R Z721 u70 70) 78) u110 110)⟩,⟨(R u24 Z1630 24),(R Z5260 u93 93),(R u24 Z1630 24),(R u24 Z1630 24)⟩,⟨Z2446,Z5777,Z2446,Z2446⟩,⟨Z3193,Z7087,Z3193,Z3193⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3489,Z7464,(R u65 Z28 65)⟩,⟨(R u24 Z1007 24),(R Z4530 u93 93),(R u24 Z1007 24),(R u24 Z1007 24)⟩,⟨Z1886,(R (R Z5442 u26 26) u90 90),Z1886,Z1886⟩,⟨Z2664,Z6350,Z2664,Z2664⟩⟩,⟨⟨(R u65 Z233 65),Z3688,Z7804,(R u65 Z233 65)⟩,⟨(R u87 Z1192 87),Z4943,(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2063,(R (R Z5615 u26 26) u90 90),Z2063,Z2063⟩,⟨Z2801,(R (R Z6778 u16 16) u64 64),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z556 107),Z3906,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u124 Z1458 124),Z5040,(R u124 Z1458 124),(R u124 Z1458 124)⟩,⟨(R u43 Z2247 43),(R Z5710 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z2978,(R (R Z6923 u16 16) u70 70),Z2978,Z2978⟩⟩,⟨⟨Z775,(R (R Z4320 u26 26) u90 90),Z775,Z775⟩,⟨(R Z1675 u88 88),Z5287,(R Z1675 u88 88),(R Z1675 u88 88)⟩,⟨(R u49 Z2495 49),Z5803,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3237,(R Z7172 u64 64),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3551,Z7584,(R u65 Z64 65)⟩,⟨(R Z1040 u88 88),Z4588,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1949,(R Z5462 u93 93),Z1949,Z1949⟩,⟨(R u113 Z2708 113),(R Z6530 u64 64),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3763,Z7837,Z344⟩,⟨(R u24 (R u8 Z1221 8) 24),Z4964,(R u24 (R u8 Z1221 8) 24),(R u24 (R u8 Z1221 8) 24)⟩,⟨Z2092,(R (R Z5633 u26 26) u90 90),Z2092,Z2092⟩,⟨(R u87 Z2828 87),Z6812,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z599,Z4094,Z599,Z599⟩,⟨(R (R Z1544 u14 14) u26 26),Z5207,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u45 Z2306 45),(R Z5732 u93 93),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3095 124),(R Z6964 u70 70),(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z4421 u26 26) u90 90),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,(R (R Z5347 u26 26) u90 90),Z1769,Z1769⟩,⟨(R u113 Z2517 113),Z5843,(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨(R u124 Z3297 124),(R Z7328 u16 16),(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3599,(R Z7726 u64 64),(R u65 Z128 65)⟩,⟨Z1101,Z4658,Z1101,Z1101⟩,⟨(R (R Z1993 u70 70) u110 110),Z5497,(R (R Z1993 u70 70) u110 110),(R (R Z1993 u70 70) u110 110)⟩,⟨Z2751,(R Z6672 u64 64),Z2751,Z2751⟩⟩,⟨⟨(R u1 Z408 1),Z3820,(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1371,Z4994,Z1371,Z1371⟩,⟨Z2178,(R Z5655 u93 93),Z2178,Z2178⟩,⟨Z2867,Z6851,Z2867,Z2867⟩⟩,⟨⟨Z618,(R (R Z4203 u26 26) u90 90),Z618,Z618⟩,⟨Z1588,(R (R Z5240 u26 26) u90 90),Z1588,Z1588⟩,⟨(R (R u109 Z2328 109) u110 110),Z5756,(R (R u109 Z2328 109) u110 110),(R (R u109 Z2328 109) u110 110)⟩,⟨(R u109 Z3139 109),(R Z7007 u70 70),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z934 u90 90),(R (R Z4442 u26 26) u90 90),(R Z934 u90 90),(R Z934 u90 90)⟩,⟨(R u107 Z1815 107),Z5374,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2549 113),Z6006,(R u113 Z2549 113),(R u113 Z2549 113)⟩,⟨Z3320,(R Z7373 u16 16),Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3432,Z7415,(R u1 Z12 1)⟩,⟨Z993,Z4486,Z993,Z993⟩,⟨Z1870,Z5411,Z1870,Z1870⟩,⟨(R u113 Z2614 113),(R Z6242 u16 16),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z190 u72 72),Z3653,(R Z7786 u64 64),(R Z190 u72 72)⟩,⟨(R Z1143 u88 88),Z4925,(R Z1143 u88 88),(R Z1143 u88 88)⟩,⟨Z2051,(R (R (R Z5601 u26 26) u90 90) u93 93),Z2051,Z2051⟩,⟨Z2778,(R Z6765 u16 16),Z2778,Z2778⟩⟩,⟨⟨(R Z509 u90 90),Z3875,(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R Z1434 u26 26),Z5020,(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u107 Z2228 107),Z5685,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u113 Z2928 113),(R (R Z6885 u16 16) u70 70),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z746 u16 16),Z4268,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1654,(R Z5267 u93 93),Z1654,Z1654⟩,⟨(R (R Z2459 u16 16) u64 64),Z5782,(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3202,Z7129,Z3202,Z3202⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3496,(R Z7482 u64 64),(R u65 Z32 65)⟩,⟨Z1019,(R Z4540 u93 93),Z1019,Z1019⟩,⟨Z1890,Z5447,Z1890,Z1890⟩,⟨Z2670,Z6410,Z2670,Z2670⟩⟩,⟨⟨(R u8 Z251 8),Z3719,(R Z7814 u64 64),(R u8 Z251 8)⟩,⟨(R (R u87 Z1196 87) u88 88),Z4948,(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R u8 Z2067 8),(R (R Z5619 u26 26) u90 90),(R u8 Z2067 8),(R u8 Z2067 8)⟩,⟨(R Z2811 u23 23),Z6787,(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨Z565,Z4060,Z565,Z565⟩,⟨Z1468,Z5047,Z1468,Z1468⟩,⟨(R u107 Z2270 107),(R Z5715 u93 93),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z2989,(R (R Z6928 u16 16) u70 70),Z2989,Z2989⟩⟩,⟨⟨(R u78 Z807 78),(R Z4328 u93 93),(R u78 Z807 78),(R u78 Z807 78)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5305,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2505 49),Z5812,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3252,(R Z7293 u16 16),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3559,Z7601,(R u65 Z71 65)⟩,⟨(R Z1064 u23 23),Z4600,(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1962,Z5475,Z1962,Z1962⟩,⟨(R u113 Z2718 113),(R Z6597 u64 64),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u8 Z354 8),Z3769,(R Z7842 u64 64),(R u8 Z354 8)⟩,⟨(R Z1278 u26 26),(R (R Z4981 u26 26) u90 90),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨(R Z2099 u72 72),(R (R Z5638 u26 26) u90 90),(R Z2099 u72 72),(R Z2099 u72 72)⟩,⟨(R u87 Z2832 87),Z6833,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z605,Z4106,Z605,Z605⟩,⟨(R u78 Z1561 78),Z5213,(R u78 Z1561 78),(R u78 Z1561 78)⟩,⟨(R u45 Z2310 45),(R Z5737 u93 93),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R Z3099 u123 123) 124),(R (R Z6970 u64 64) u70 70),(R u124 (R Z3099 u123 123) 124),(R u124 (R Z3099 u123 123) 124)⟩⟩,⟨⟨Z883,(R (R (R Z4425 u26 26) u90 90) u93 93),Z883,Z883⟩,⟨Z1773,(R Z5352 u93 93),Z1773,Z1773⟩,⟨(R u113 Z2521 113),Z5859,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3301 124),(R (R Z7352 u16 16) u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩,⟨⟨⟨(R u8 Z146 8),Z3609,(R Z7740 u64 64),(R u8 Z146 8)⟩,⟨Z1105,Z4676,Z1105,Z1105⟩,⟨Z2017,Z5504,Z2017,Z2017⟩,⟨Z2757,(R Z6708 u64 64),Z2757,Z2757⟩⟩,⟨⟨(R u65 Z440 65),Z3826,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1388,Z5000,Z1388,Z1388⟩,⟨(R Z2203 u110 110),(R Z5659 u93 93),(R Z2203 u110 110),(R Z2203 u110 110)⟩,⟨Z2874,Z6857,Z2874,Z2874⟩⟩,⟨⟨(R u45 Z638 45),Z4214,(R u45 Z638 45),(R u45 Z638 45)⟩,⟨Z1604,(R (R Z5245 u26 26) u90 90),Z1604,Z1604⟩,⟨(R u45 Z2334 45),Z5761,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3158,(R (R Z7015 u64 64) u70 70),Z3158,Z3158⟩⟩,⟨⟨(R Z959 u23 23),(R (R Z4450 u26 26) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u107 Z1828 107),Z5378,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2553 113),(R Z6026 u64 64),(R u113 Z2553 113),(R u113 Z2553 113)⟩,⟨Z3324,(R Z7384 u16 16),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3439,Z7447,(R u65 Z20 65)⟩,⟨Z997,Z4508,Z997,Z997⟩,⟨Z1876,(R (R Z5433 u26 26) u90 90),Z1876,Z1876⟩,⟨Z2647,(R Z6262 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z194,Z3670,Z7791,Z194⟩,⟨(R (R Z1147 u70 70) u88 88),Z4929,(R (R Z1147 u70 70) u88 88),(R (R Z1147 u70 70) u88 88)⟩,⟨Z2055,(R (R (R Z5606 u26 26) u90 90) u93 93),Z2055,Z2055⟩,⟨Z2782,(R Z6770 u16 16),Z2782,Z2782⟩⟩,⟨⟨(R u43 Z525 43),Z3880,(R u43 Z525 43),(R u43 Z525 43)⟩,⟨(R (R Z1439 u26 26) u60 60),Z5027,(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u107 Z2235 107),Z5691,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨Z2952,(R Z6895 u70 70),Z2952,Z2952⟩⟩,⟨⟨Z750,Z4284,Z750,Z750⟩,⟨Z1661,Z5271,Z1661,Z1661⟩,⟨Z2480,Z5789,Z2480,Z2480⟩,⟨(R Z3209 u110 110),Z7146,(R Z3209 u110 110),(R Z3209 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3506,Z7528,(R u1 Z39 1)⟩,⟨Z1029,Z4558,Z1029,Z1029⟩,⟨(R u109 Z1918 109),Z5452,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u124 Z2674 124),Z6422,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z300,Z3739,(R Z7822 u64 64),Z300⟩,⟨(R u24 Z1212 24),Z4954,(R u24 Z1212 24),(R u24 Z1212 24)⟩,⟨Z2077,(R (R Z5624 u26 26) u90 90),Z2077,Z2077⟩,⟨(R u87 Z2817 87),Z6796,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨(R Z588 u16 16),(R (R Z4072 u26 26) u90 90),(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1489,Z5056,Z1489,Z1489⟩,⟨(R u124 (R u107 Z2274 107) 124),(R Z5720 u93 93),(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u43 Z3018 43),(R Z6937 u70 70),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u78 Z816 78),Z4348,(R u78 Z816 78),(R u78 Z816 78)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5314 u26 26) u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2509 113),Z5819,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3262 u123 123),(R (R Z7306 u16 16) u64 64),(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3581,(R Z7611 u64 64),(R u1 Z100 1)⟩,⟨(R u87 Z1072 87),Z4620,(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1967,Z5481,Z1967,Z1967⟩,⟨(R u113 Z2726 113),Z6602,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u8 Z360 8),Z3795,(R Z7848 u64 64),(R u8 Z360 8)⟩,⟨(R (R Z1302 u90 90) u93 93),(R (R Z4985 u26 26) u90 90),(R (R Z1302 u90 90) u93 93),(R (R Z1302 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5643 u26 26) u90 90),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2841,Z6840,Z2841,Z2841⟩⟩,⟨⟨Z609,Z4118,Z609,Z609⟩,⟨Z1573,Z5218,Z1573,Z1573⟩,⟨(R u109 Z2320 109),(R Z5743 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u124 (R Z3103 u123 123) 124),(R Z6993 u70 70),(R u124 (R Z3103 u123 123) 124),(R u124 (R Z3103 u123 123) 124)⟩⟩,⟨⟨(R Z907 u26 26),(R (R Z4429 u26 26) u90 90),(R Z907 u26 26),(R Z907 u26 26)⟩,⟨Z1779,(R Z5364 u93 93),Z1779,Z1779⟩,⟨(R u49 Z2525 49),Z5871,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3305,(R (R Z7361 u16 16) u64 64),Z3305,Z3305⟩⟩⟩,⟨⟨⟨(R u8 Z159 8),Z3615,Z7755,(R u8 Z159 8)⟩,⟨(R u24 Z1109 24),Z4696,(R u24 Z1109 24),(R u24 Z1109 24)⟩,⟨Z2022,(R (R Z5588 u26 26) u90 90),Z2022,Z2022⟩,⟨Z2763,(R Z6722 u70 70),Z2763,Z2763⟩⟩,⟨⟨Z459,Z3830,Z459,Z459⟩,⟨Z1394,(R Z5004 u93 93),Z1394,Z1394⟩,⟨(R u43 Z2212 43),Z5665,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2883,Z6863,Z2883,Z2883⟩⟩,⟨⟨(R u109 Z657 109),Z4224,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1608,Z5249,Z1608,Z1608⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5767,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨(R Z3181 u64 64),(R (R Z7026 u64 64) u70 70),(R Z3181 u64 64),(R Z3181 u64 64)⟩⟩,⟨⟨(R u87 Z969 87),(R (R Z4456 u26 26) u90 90),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1849,Z5383,Z1849,Z1849⟩,⟨(R u113 Z2557 113),(R Z6066 u70 70),(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3339,(R (R Z7391 u16 16) u64 64),Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3464,(R Z7452 u64 64),(R u65 Z24 65)⟩,⟨(R u24 Z1002 24),(R Z4516 u93 93),(R u24 Z1002 24),(R u24 Z1002 24)⟩,⟨Z1881,(R (R Z5437 u26 26) u90 90),Z1881,Z1881⟩,⟨(R Z2652 u60 60),Z6296,(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u1 Z207 1),Z3680,Z7797,(R u1 Z207 1)⟩,⟨(R u87 Z1188 87),Z4936,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R u8 Z2059 8),(R (R Z5610 u26 26) u90 90),(R u8 Z2059 8),(R u8 Z2059 8)⟩,⟨Z2786,(R Z6774 u16 16),Z2786,Z2786⟩⟩,⟨⟨(R u107 Z547 107),Z3884,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1447,Z5032,Z1447,Z1447⟩,⟨Z2242,Z5701,Z2242,Z2242⟩,⟨(R Z2971 u26 26),(R (R Z6917 u16 16) u70 70),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩,⟨⟨Z758,Z4310,Z758,Z758⟩,⟨Z1670,Z5276,Z1670,Z1670⟩,⟨(R Z2484 u110 110),Z5796,(R Z2484 u110 110),(R Z2484 u110 110)⟩,⟨(R Z3232 u64 64),(R Z7162 u64 64),(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3522,Z7546,(R u1 Z43 1)⟩,⟨(R Z1036 u88 88),Z4572,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u109 Z1931 109),(R Z5457 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2687 49),Z6438,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3759,(R Z7831 u64 64),(R u87 Z340 87)⟩,⟨(R u24 (R u8 Z1217 8) 24),Z4959,(R u24 (R u8 Z1217 8) 24),(R u24 (R u8 Z1217 8) 24)⟩,⟨Z2083,(R (R Z5628 u26 26) u90 90),Z2083,Z2083⟩,⟨Z2821,Z6803,Z2821,Z2821⟩⟩,⟨⟨Z593,Z4082,Z593,Z593⟩,⟨Z1523,Z5198,Z1523,Z1523⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5727 u93 93),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3091 124),(R Z6950 u70 70),(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4356,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,(R (R Z5343 u26 26) u90 90),Z1754,Z1754⟩,⟨(R u113 Z2513 113),Z5834,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3293,(R Z7321 u16 16),Z3293,Z3293⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R Z7622 u64 64),(R u65 Z118 65)⟩,⟨(R u24 Z1097 24),Z4646,(R u24 Z1097 24),(R u24 Z1097 24)⟩,⟨Z1975,Z5488,Z1975,Z1975⟩,⟨Z2745,(R Z6652 u64 64),Z2745,Z2745⟩⟩,⟨⟨(R u24 (R u8 Z369 8) 24),Z3813,(R u24 (R u8 Z369 8) 24),(R u24 (R u8 Z369 8) 24)⟩,⟨Z1361,(R (R Z4990 u26 26) u90 90),Z1361,Z1361⟩,⟨Z2155,(R (R Z5649 u26 26) u90 90),Z2155,Z2155⟩,⟨(R u24 Z2853 24),Z6845,(R u24 Z2853 24),(R u24 Z2853 24)⟩⟩,⟨⟨Z614,Z4193,Z614,Z614⟩,⟨Z1579,(R (R (R Z5236 u26 26) u90 90) u93 93),Z1579,Z1579⟩,⟨(R u109 Z2324 109),(R Z5749 u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),(R Z7002 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z930 u90 90),(R (R Z4434 u26 26) u90 90),(R Z930 u90 90),(R Z930 u90 90)⟩,⟨Z1784,(R Z5368 u93 93),Z1784,Z1784⟩,⟨(R u49 Z2529 49),Z5978,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3314,(R Z7367 u16 16),Z3314,Z3314⟩⟩⟩,⟨⟨⟨Z176,Z3620,(R Z7775 u64 64),Z176⟩,⟨Z1113,Z4716,Z1113,Z1113⟩,⟨Z2038,(R (R Z5592 u26 26) u90 90),Z2038,Z2038⟩,⟨Z2770,(R Z6732 u16 16),Z2770,Z2770⟩⟩,⟨⟨(R (R Z485 u14 14) u26 26),Z3847,(R (R Z485 u14 14) u26 26),(R (R Z485 u14 14) u26 26)⟩,⟨(R Z1410 u123 123),(R Z5010 u93 93),(R Z1410 u123 123),(R Z1410 u123 123)⟩,⟨(R u43 Z2217 43),Z5670,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R Z2890 u88 88),Z6871,(R Z2890 u88 88),(R Z2890 u88 88)⟩⟩,⟨⟨(R u78 Z703 78),Z4240,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u87 Z1618 87),Z5256,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z5772,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3185,(R (R Z7036 u64 64) u70 70),Z3185,Z3185⟩⟩,⟨⟨(R u87 Z980 87),(R (R Z4466 u26 26) u90 90),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1858,Z5390,Z1858,Z1858⟩,⟨(R u49 Z2576 49),(R (R Z6098 u64 64) u70 70),(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3378,Z7402,Z3378,Z3378⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3415,Z7412,(R u1 Z8 1)⟩,⟨(R u24 Z990 24),Z4476,(R u24 Z990 24),(R u24 Z990 24)⟩,⟨Z1864,Z5407,Z1864,Z1864⟩,⟨(R u113 Z2604 113),(R Z6166 u64 64),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z187,Z3639,Z7782,Z187⟩,⟨Z1130,Z4921,Z1130,Z1130⟩,⟨Z2048,(R (R (R Z5598 u26 26) u90 90) u93 93),Z2048,Z2048⟩,⟨Z2775,(R Z6747 u64 64),Z2775,Z2775⟩⟩,⟨⟨(R u78 Z498 78),Z3868,(R u78 Z498 78),(R u78 Z498 78)⟩,⟨Z1419,Z5016,Z1419,Z1419⟩,⟨(R u43 Z2224 43),Z5679,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u49 Z2902 49),(R Z6880 u64 64),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R Z4262 u26 26) u90 90),(R (R u78 (R Z722 u70 70) 78) u110 110),(R (R u78 (R Z722 u70 70) 78) u110 110)⟩,⟨(R u24 Z1636 24),(R Z5263 u93 93),(R u24 Z1636 24),(R u24 Z1636 24)⟩,⟨(R Z2456 u64 64),Z5778,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3195,(R Z7094 u64 64),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3491,(R Z7467 u64 64),(R u65 Z29 65)⟩,⟨(R u24 Z1008 24),(R Z4532 u93 93),(R u24 Z1008 24),(R u24 Z1008 24)⟩,⟨Z1887,(R Z5443 u93 93),Z1887,Z1887⟩,⟨(R u124 Z2665 124),Z6364,(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨(R u65 Z237 65),Z3707,Z7805,(R u65 Z237 65)⟩,⟨(R u87 Z1193 87),Z4944,(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨(R u8 Z2064 8),(R (R Z5616 u26 26) u90 90),(R u8 Z2064 8),(R u8 Z2064 8)⟩,⟨Z2804,Z6779,Z2804,Z2804⟩⟩,⟨⟨(R u107 Z557 107),Z3926,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u124 Z1459 124),Z5041,(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u43 Z2249 43),(R Z5711 u93 93),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z2983 124),(R (R Z6924 u16 16) u70 70),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨Z776,Z4322,Z776,Z776⟩,⟨(R Z1676 u88 88),Z5288,(R Z1676 u88 88),(R Z1676 u88 88)⟩,⟨(R u49 Z2496 49),Z5805,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3239,Z7218,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3553,(R Z7587 u64 64),(R u65 Z65 65)⟩,⟨(R Z1041 u88 88),Z4592,(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1950,(R Z5463 u93 93),Z1950,Z1950⟩,⟨(R u113 Z2712 113),(R Z6532 u64 64),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3764,Z7838,(R u87 Z345 87)⟩,⟨(R u24 (R Z1223 u23 23) 24),Z4965,(R u24 (R Z1223 u23 23) 24),(R u24 (R Z1223 u23 23) 24)⟩,⟨Z2096,(R (R Z5634 u26 26) u90 90),Z2096,Z2096⟩,⟨(R u87 Z2829 87),Z6813,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨Z602,Z4096,Z602,Z602⟩,⟨(R (R Z1545 u14 14) u26 26),(R (R Z5209 u26 26) u90 90),(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u45 Z2307 45),(R Z5733 u93 93),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3096 124),(R Z6965 u70 70),(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R (R Z4422 u26 26) u90 90),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1770,(R (R Z5348 u26 26) u90 90),Z1770,Z1770⟩,⟨(R u113 Z2518 113),Z5848,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3298,(R (R Z7331 u16 16) u64 64),Z3298,Z3298⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3601,(R Z7731 u64 64),(R u65 Z130 65)⟩,⟨Z1102,Z4660,Z1102,Z1102⟩,⟨(R (R Z1994 u70 70) u110 110),Z5498,(R (R Z1994 u70 70) u110 110),(R (R Z1994 u70 70) u110 110)⟩,⟨Z2754,(R Z6688 u64 64),Z2754,Z2754⟩⟩,⟨⟨(R u1 Z411 1),Z3821,(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1383,Z4996,Z1383,Z1383⟩,⟨Z2196,(R Z5656 u93 93),Z2196,Z2196⟩,⟨Z2868,Z6852,Z2868,Z2868⟩⟩,⟨⟨(R u45 Z631 45),(R (R Z4204 u26 26) u90 90),(R u45 Z631 45),(R u45 Z631 45)⟩,⟨Z1591,(R (R Z5241 u26 26) u90 90),Z1591,Z1591⟩,⟨(R u45 Z2330 45),Z5757,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨(R u109 Z3143 109),(R (R Z7008 u64 64) u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨Z936,(R (R Z4444 u26 26) u90 90),Z936,Z936⟩,⟨(R u107 Z1818 107),Z5375,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2550 113),Z6007,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3321,(R Z7374 u16 16),Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3433,Z7419,(R u1 Z14 1)⟩,⟨(R u24 Z994 24),Z4488,(R u24 Z994 24),(R u24 Z994 24)⟩,⟨Z1873,Z5414,Z1873,Z1873⟩,⟨(R u113 Z2617 113),(R Z6244 u16 16),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z191,Z3654,Z7787,Z191⟩,⟨(R (R Z1144 u70 70) u88 88),(R Z4926 u93 93),(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z2052,(R (R (R Z5602 u26 26) u90 90) u93 93),Z2052,Z2052⟩,⟨Z2779,(R Z6766 u16 16),Z2779,Z2779⟩⟩,⟨⟨Z512,Z3876,Z512,Z512⟩,⟨(R (R Z1435 u26 26) u60 60),Z5021,(R (R Z1435 u26 26) u60 60),(R (R Z1435 u26 26) u60 60)⟩,⟨(R u107 Z2230 107),Z5686,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u113 Z2937 113),(R Z6888 u70 70),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4270 u93 93),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1655,Z5268,Z1655,Z1655⟩,⟨(R (R Z2460 u16 16) u64 64),Z5784,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨(R Z3205 u110 110),Z7139,(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3498,(R Z7485 u64 64),(R u65 Z34 65)⟩,⟨Z1023,(R Z4546 u93 93),Z1023,Z1023⟩,⟨(R u45 Z1892 45),Z5448,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u124 Z2671 124),Z6414,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u8 Z260 8),Z3722,(R Z7816 u64 64),(R u8 Z260 8)⟩,⟨(R (R u87 Z1197 87) u88 88),Z4950,(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R u8 Z2068 8),(R (R Z5620 u26 26) u90 90),(R u8 Z2068 8),(R u8 Z2068 8)⟩,⟨(R Z2812 u23 23),Z6788,(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨Z579,Z4062,Z579,Z579⟩,⟨Z1469,Z5049,Z1469,Z1469⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5716 u93 93),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R Z2997 u90 90),(R (R Z6929 u16 16) u70 70),(R Z2997 u90 90),(R Z2997 u90 90)⟩⟩,⟨⟨Z809,Z4338,Z809,Z809⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5306,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2506 113),Z5813,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R Z3258 u123 123),(R Z7294 u16 16),(R Z3258 u123 123),(R Z3258 u123 123)⟩⟩⟩,⟨⟨⟨(R Z87 u70 70),Z3561,Z7603,(R Z87 u70 70)⟩,⟨(R Z1065 u23 23),Z4604,(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1964,Z5477,Z1964,Z1964⟩,⟨(R u113 Z2719 113),(R Z6598 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u24 (R u8 Z356 8) 24),Z3774,Z7843,(R u24 (R u8 Z356 8) 24)⟩,⟨(R Z1279 u26 26),(R (R Z4982 u26 26) u90 90),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨(R Z2100 u72 72),(R (R Z5639 u26 26) u90 90),(R Z2100 u72 72),(R Z2100 u72 72)⟩,⟨(R u87 Z2833 87),Z6834,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z606,Z4108,Z606,Z606⟩,⟨(R u78 Z1565 78),Z5215,(R u78 Z1565 78),(R u78 Z1565 78)⟩,⟨(R u45 Z2311 45),(R Z5739 u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R Z3100 u123 123) 124),(R Z6983 u70 70),(R u124 (R Z3100 u123 123) 124),(R u124 (R Z3100 u123 123) 124)⟩⟩,⟨⟨(R Z904 u26 26),(R (R (R Z4426 u26 26) u90 90) u93 93),(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1774,Z5358,Z1774,Z1774⟩,⟨Z2522,Z5862,Z2522,Z2522⟩,⟨(R u124 Z3302 124),(R Z7353 u16 16),(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨(R u8 Z152 8),Z3610,Z7742,(R u8 Z152 8)⟩,⟨(R u24 Z1106 24),Z4680,(R u24 Z1106 24),(R u24 Z1106 24)⟩,⟨Z2018,Z5505,Z2018,Z2018⟩,⟨Z2759,(R Z6713 u70 70),Z2759,Z2759⟩⟩,⟨⟨(R u65 Z446 65),Z3827,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1389,Z5001,Z1389,Z1389⟩,⟨(R Z2204 u110 110),(R Z5661 u93 93),(R Z2204 u110 110),(R Z2204 u110 110)⟩,⟨Z2877,Z6858,Z2877,Z2877⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z4216,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨Z1605,(R (R Z5246 u26 26) u90 90),Z1605,Z1605⟩,⟨(R u45 Z2335 45),Z5763,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3176,(R Z7016 u70 70),Z3176,Z3176⟩⟩,⟨⟨Z960,(R (R Z4452 u26 26) u90 90),Z960,Z960⟩,⟨(R u107 Z1830 107),Z5380,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2554 113),(R Z6028 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩,⟨Z3326,(R Z7385 u16 16),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3460,Z7448,(R u65 Z21 65)⟩,⟨Z999,Z4510,Z999,Z999⟩,⟨Z1877,(R (R Z5434 u26 26) u90 90),Z1877,Z1877⟩,⟨(R Z2649 u60 60),(R Z6270 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R u1 Z195 1),Z3671,Z7792,(R u1 Z195 1)⟩,⟨(R u87 Z1185 87),Z4931,(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R u8 Z2056 8),(R (R (R Z5607 u26 26) u90 90) u93 93),(R u8 Z2056 8),(R u8 Z2056 8)⟩,⟨Z2783,(R Z6771 u16 16),Z2783,Z2783⟩⟩,⟨⟨(R u43 Z531 43),Z3881,(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1444,Z5028,Z1444,Z1444⟩,⟨(R u107 Z2237 107),Z5692,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z2963,(R (R Z6900 u64 64) u70 70),Z2963,Z2963⟩⟩,⟨⟨Z752,Z4292,Z752,Z752⟩,⟨Z1663,Z5272,Z1663,Z1663⟩,⟨Z2481,Z5791,Z2481,Z2481⟩,⟨(R Z3210 u110 110),(R Z7151 u64 64),(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3517,(R Z7530 u64 64),(R u1 Z40 1)⟩,⟨Z1030,Z4560,Z1030,Z1030⟩,⟨(R u109 Z1924 109),Z5453,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2677,Z6426,Z2677,Z2677⟩⟩,⟨⟨(R u8 Z302 8),Z3741,Z7823,(R u8 Z302 8)⟩,⟨(R u24 (R u8 Z1213 8) 24),(R Z4955 u93 93),(R u24 (R u8 Z1213 8) 24),(R u24 (R u8 Z1213 8) 24)⟩,⟨Z2078,(R (R Z5625 u26 26) u90 90),Z2078,Z2078⟩,⟨Z2818,Z6797,Z2818,Z2818⟩⟩,⟨⟨(R Z590 u16 16),Z4076,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1490,(R (R Z5195 u26 26) u90 90),Z1490,Z1490⟩,⟨(R u107 Z2275 107),(R Z5721 u93 93),(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u43 Z3019 43),(R Z6938 u70 70),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u78 Z819 78),Z4350,(R u78 Z819 78),(R u78 Z819 78)⟩,⟨Z1731,(R (R Z5340 u26 26) u90 90),Z1731,Z1731⟩,⟨(R u113 Z2510 113),Z5828,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3263 u123 123),(R Z7310 u16 16),(R Z3263 u123 123),(R Z3263 u123 123)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3582,Z7612,(R u65 Z115 65)⟩,⟨(R Z1093 u93 93),Z4624,(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z1969,Z5483,Z1969,Z1969⟩,⟨Z2731,Z6622,Z2731,Z2731⟩⟩,⟨⟨(R u24 (R u8 Z363 8) 24),Z3800,(R Z7850 u64 64),(R u24 (R u8 Z363 8) 24)⟩,⟨(R Z1304 u90 90),(R (R Z4986 u26 26) u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5645 u26 26) u90 90),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u24 Z2844 24),Z6842,(R u24 Z2844 24),(R u24 Z2844 24)⟩⟩,⟨⟨Z610,Z4120,Z610,Z610⟩,⟨Z1575,Z5220,Z1575,Z1575⟩,⟨(R u109 Z2321 109),(R Z5745 u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨Z3105,(R Z6995 u70 70),Z3105,Z3105⟩⟩,⟨⟨(R Z908 u26 26),(R (R Z4430 u26 26) u90 90),(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1780,(R Z5365 u93 93),Z1780,Z1780⟩,⟨(R u49 Z2526 49),Z5960,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3307 124),(R Z7362 u16 16),(R u124 Z3307 124),(R u124 Z3307 124)⟩⟩⟩,⟨⟨⟨(R u8 Z160 8),Z3616,(R Z7758 u64 64),(R u8 Z160 8)⟩,⟨(R u24 Z1110 24),Z4704,(R u24 Z1110 24),(R u24 Z1110 24)⟩,⟨Z2028,(R (R Z5589 u26 26) u90 90),Z2028,Z2028⟩,⟨Z2764,(R Z6723 u70 70),Z2764,Z2764⟩⟩,⟨⟨Z463,Z3835,Z463,Z463⟩,⟨Z1397,(R Z5005 u93 93),Z1397,Z1397⟩,⟨(R u43 Z2213 43),Z5666,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2887,(R Z6868 u64 64),Z2887,Z2887⟩⟩,⟨⟨(R u109 Z659 109),Z4232,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u87 Z1615 87),Z5250,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z5768,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨(R Z3182 u64 64),(R (R Z7030 u64 64) u70 70),(R Z3182 u64 64),(R Z3182 u64 64)⟩⟩,⟨⟨Z970,(R (R Z4462 u26 26) u90 90),Z970,Z970⟩,⟨Z1850,Z5385,Z1850,Z1850⟩,⟨(R u113 Z2558 113),(R Z6068 u70 70),(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3372,(R Z7392 u16 16),Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3465,Z7456,(R u65 Z25 65)⟩,⟨Z1003,(R Z4520 u93 93),Z1003,Z1003⟩,⟨Z1882,(R (R Z5438 u26 26) u90 90),Z1882,Z1882⟩,⟨(R u124 Z2659 124),Z6298,(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u1 Z213 1),Z3682,Z7798,(R u1 Z213 1)⟩,⟨(R u87 Z1189 87),(R (R Z4939 u26 26) u90 90),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2060,(R (R Z5611 u26 26) u90 90),Z2060,Z2060⟩,⟨Z2787,(R Z6775 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z548 107),Z3885,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u124 Z1448 124),Z5034,(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u43 Z2243 43),Z5707,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R (R Z2972 u26 26) u60 60),(R (R Z6918 u16 16) u70 70),(R (R Z2972 u26 26) u60 60),(R (R Z2972 u26 26) u60 60)⟩⟩,⟨⟨Z772,(R (R Z4317 u26 26) u90 90),Z772,Z772⟩,⟨(R Z1672 u88 88),Z5277,(R Z1672 u88 88),(R Z1672 u88 88)⟩,⟨(R Z2485 u110 110),Z5798,(R Z2485 u110 110),(R Z2485 u110 110)⟩,⟨(R Z3234 u64 64),(R Z7166 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3525,Z7552,(R u1 Z44 1)⟩,⟨(R Z1037 u88 88),Z4574,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1939,(R Z5458 u93 93),Z1939,Z1939⟩,⟨(R u49 Z2688 49),Z6442,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z341,Z3760,Z7833,Z341⟩,⟨(R u24 (R u8 Z1218 8) 24),Z4960,(R u24 (R u8 Z1218 8) 24),(R u24 (R u8 Z1218 8) 24)⟩,⟨Z2086,(R (R Z5630 u26 26) u90 90),Z2086,Z2086⟩,⟨(R u87 Z2822 87),(R Z6805 u64 64),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z594,Z4084,Z594,Z594⟩,⟨Z1528,Z5199,Z1528,Z1528⟩,⟨(R u45 Z2299 45),(R Z5728 u93 93),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3092 124),(R (R Z6958 u64 64) u70 70),(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4365,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,(R (R Z5344 u26 26) u90 90),Z1755,Z1755⟩,⟨(R u113 Z2514 113),Z5839,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3294,(R Z7323 u16 16),Z3294,Z3294⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R Z7704 u64 64),(R u65 Z125 65)⟩,⟨(R u24 Z1098 24),Z4648,(R u24 Z1098 24),(R u24 Z1098 24)⟩,⟨Z1981,Z5490,Z1981,Z1981⟩,⟨Z2748,Z6654,Z2748,Z2748⟩⟩,⟨⟨(R u24 (R u8 Z372 8) 24),Z3816,(R u24 (R u8 Z372 8) 24),(R u24 (R u8 Z372 8) 24)⟩,⟨Z1362,(R Z4991 u93 93),Z1362,Z1362⟩,⟨Z2175,(R (R Z5652 u26 26) u90 90),Z2175,Z2175⟩,⟨(R u24 Z2856 24),(R Z6847 u64 64),(R u24 Z2856 24),(R u24 Z2856 24)⟩⟩,⟨⟨Z615,Z4195,Z615,Z615⟩,⟨Z1582,(R (R Z5237 u26 26) u90 90),Z1582,Z1582⟩,⟨(R u109 Z2325 109),Z5753,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3121 45),(R Z7003 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z931 u90 90),(R (R Z4436 u26 26) u90 90),(R Z931 u90 90),(R Z931 u90 90)⟩,⟨(R u43 Z1789 43),(R Z5369 u93 93),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2530 49),Z5992,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3317,(R (R Z7369 u16 16) u64 64),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z177,Z3632,Z7776,Z177⟩,⟨Z1114,Z4720,Z1114,Z1114⟩,⟨Z2043,(R (R Z5593 u26 26) u90 90),Z2043,Z2043⟩,⟨Z2771,Z6735,Z2771,Z2771⟩⟩,⟨⟨(R u78 Z486 78),Z3848,(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R Z1411 u123 123),(R Z5011 u93 93),(R Z1411 u123 123),(R Z1411 u123 123)⟩,⟨(R u43 Z2218 43),Z5671,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2891 u88 88),Z6872,(R Z2891 u88 88),(R Z2891 u88 88)⟩⟩,⟨⟨(R u78 Z709 78),Z4246,(R u78 Z709 78),(R u78 Z709 78)⟩,⟨(R Z1621 u93 93),Z5257,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z5773,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3186,(R Z7062 u16 16),Z3186,Z3186⟩⟩,⟨⟨(R u87 Z981 87),(R (R Z4467 u26 26) u90 90),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1859,Z5392,Z1859,Z1859⟩,⟨(R u49 Z2579 49),(R (R Z6100 u64 64) u70 70),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3380,Z7405,Z3380,Z3380⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3417,Z7413,(R u1 Z9 1)⟩,⟨Z991,Z4480,Z991,Z991⟩,⟨Z1866,Z5408,Z1866,Z1866⟩,⟨(R u113 Z2605 113),Z6182,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z188 u72 72),Z3641,Z7783,(R Z188 u72 72)⟩,⟨Z1139,Z4922,Z1139,Z1139⟩,⟨Z2049,(R (R (R Z5599 u26 26) u90 90) u93 93),Z2049,Z2049⟩,⟨Z2776,Z6758,Z2776,Z2776⟩⟩,⟨⟨Z500,Z3873,Z500,Z500⟩,⟨Z1421,Z5017,Z1421,Z1421⟩,⟨(R u43 Z2225 43),Z5680,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2916,(R Z6882 u64 64),Z2916,Z2916⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R Z4263 u26 26) u90 90),(R (R u78 (R Z723 u70 70) 78) u110 110),(R (R u78 (R Z723 u70 70) 78) u110 110)⟩,⟨(R (R Z1648 u16 16) u64 64),(R Z5264 u93 93),(R (R Z1648 u16 16) u64 64),(R (R Z1648 u16 16) u64 64)⟩,⟨(R Z2457 u16 16),Z5779,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3197,Z7101,Z3197,Z3197⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3493,Z7474,(R u65 Z30 65)⟩,⟨Z1017,(R Z4536 u93 93),Z1017,Z1017⟩,⟨Z1888,Z5445,Z1888,Z1888⟩,⟨(R u124 Z2668 124),(R Z6400 u64 64),(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3708,(R Z7807 u64 64),(R u65 Z239 65)⟩,⟨(R u87 Z1194 87),Z4945,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨(R u8 Z2065 8),(R (R Z5617 u26 26) u90 90),(R u8 Z2065 8),(R u8 Z2065 8)⟩,⟨(R Z2809 u23 23),Z6783,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),Z4054,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R Z1460 u90 90),Z5045,(R Z1460 u90 90),(R Z1460 u90 90)⟩,⟨(R u43 Z2251 43),(R Z5712 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z2984 124),(R (R Z6926 u16 16) u70 70),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨(R u78 Z804 78),Z4324,(R u78 Z804 78),(R u78 Z804 78)⟩,⟨(R Z1677 u88 88),Z5291,(R Z1677 u88 88),(R Z1677 u88 88)⟩,⟨(R u49 Z2499 49),Z5806,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3241,Z7279,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3555,Z7593,(R u65 Z69 65)⟩,⟨Z1042,Z4594,Z1042,Z1042⟩,⟨Z1959,Z5473,Z1959,Z1959⟩,⟨(R u113 Z2713 113),(R Z6568 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3765,(R Z7839 u64 64),(R u87 Z346 87)⟩,⟨Z1254,(R (R Z4979 u26 26) u90 90),Z1254,Z1254⟩,⟨(R Z2097 u72 72),(R (R Z5636 u26 26) u90 90),(R Z2097 u72 72),(R Z2097 u72 72)⟩,⟨Z2830,(R Z6817 u64 64),Z2830,Z2830⟩⟩,⟨⟨Z603,Z4100,Z603,Z603⟩,⟨(R u78 Z1559 78),Z5210,(R u78 Z1559 78),(R u78 Z1559 78)⟩,⟨(R u45 Z2308 45),(R Z5734 u93 93),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 Z3097 124),(R Z6967 u70 70),(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R Z4423 u26 26) u90 90),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1771,(R (R Z5350 u26 26) u90 90),Z1771,Z1771⟩,⟨(R u113 Z2519 113),Z5849,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3299,(R Z7344 u16 16),Z3299,Z3299⟩⟩⟩,⟨⟨⟨Z139,Z3602,Z7733,Z139⟩,⟨Z1103,Z4666,Z1103,Z1103⟩,⟨(R (R Z1995 u70 70) u110 110),Z5499,(R (R Z1995 u70 70) u110 110),(R (R Z1995 u70 70) u110 110)⟩,⟨Z2755,(R Z6697 u64 64),Z2755,Z2755⟩⟩,⟨⟨(R u1 Z414 1),Z3823,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1385,Z4997,Z1385,Z1385⟩,⟨Z2201,(R Z5657 u93 93),Z2201,Z2201⟩,⟨Z2869,(R Z6855 u64 64),Z2869,Z2869⟩⟩,⟨⟨(R u45 Z634 45),Z4206,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1594 u23 23),(R (R Z5242 u26 26) u90 90),(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 Z2331 45),Z5759,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨(R u109 Z3145 109),(R Z7010 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R Z957 u23 23),(R (R Z4446 u26 26) u90 90),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1819 107),Z5376,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2551 113),Z6008,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3322,(R (R Z7376 u16 16) u64 64),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3434,(R Z7422 u64 64),(R u1 Z18 1)⟩,⟨(R u24 Z995 24),Z4492,(R u24 Z995 24),(R u24 Z995 24)⟩,⟨Z1874,(R (R Z5431 u26 26) u90 90),Z1874,Z1874⟩,⟨(R Z2626 u123 123),(R Z6258 u16 16),(R Z2626 u123 123),(R Z2626 u123 123)⟩⟩,⟨⟨(R Z192 u72 72),Z3658,Z7788,(R Z192 u72 72)⟩,⟨(R (R Z1145 u70 70) u88 88),Z4927,(R (R Z1145 u70 70) u88 88),(R (R Z1145 u70 70) u88 88)⟩,⟨(R u8 Z2053 8),(R (R (R Z5603 u26 26) u90 90) u93 93),(R u8 Z2053 8),(R u8 Z2053 8)⟩,⟨Z2780,(R Z6768 u16 16),Z2780,Z2780⟩⟩,⟨⟨(R u43 Z519 43),Z3878,(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R (R Z1437 u26 26) u60 60),Z5022,(R (R Z1437 u26 26) u60 60),(R (R Z1437 u26 26) u60 60)⟩,⟨(R u107 Z2232 107),Z5687,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R Z2942 u123 123),(R Z6892 u70 70),(R Z2942 u123 123),(R Z2942 u123 123)⟩⟩,⟨⟨(R Z748 u16 16),Z4274,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1657,Z5269,Z1657,Z1657⟩,⟨Z2478,Z5785,Z2478,Z2478⟩,⟨(R Z3207 u110 110),Z7141,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩⟩,⟨⟨⟨Z35,Z3500,Z7525,Z35⟩,⟨Z1024,(R Z4548 u93 93),Z1024,Z1024⟩,⟨(R u45 Z1905 45),Z5449,(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨(R u124 Z2672 124),Z6416,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R u8 Z263 8),Z3733,Z7819,(R u8 Z263 8)⟩,⟨(R (R u87 Z1198 87) u88 88),Z4951,(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R u8 Z2069 8),(R (R Z5621 u26 26) u90 90),(R u8 Z2069 8),(R u8 Z2069 8)⟩,⟨(R Z2813 u23 23),Z6790,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R Z586 u16 16),Z4064,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1471,Z5052,Z1471,Z1471⟩,⟨(R u107 Z2272 107),(R Z5718 u93 93),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u43 Z3011 43),(R (R (R Z6931 u16 16) u64 64) u70 70),(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨Z810,Z4340,Z810,Z810⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5308,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2507 113),Z5816,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R Z3260 u123 123),(R Z7298 u16 16),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z7604 u64 64),Z88⟩,⟨(R Z1068 u23 23),Z4608,(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1965,Z5479,Z1965,Z1965⟩,⟨(R u113 Z2720 113),(R Z6599 u64 64),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u8 Z357 8),Z3793,(R Z7845 u64 64),(R u8 Z357 8)⟩,⟨Z1296,(R (R Z4983 u26 26) u90 90),Z1296,Z1296⟩,⟨(R Z2101 u72 72),(R (R Z5641 u26 26) u90 90),(R Z2101 u72 72),(R Z2101 u72 72)⟩,⟨Z2834,(R Z6838 u64 64),Z2834,Z2834⟩⟩,⟨⟨Z607,Z4114,Z607,Z607⟩,⟨(R (R Z1567 u90 90) u93 93),Z5216,(R (R Z1567 u90 90) u93 93),(R (R Z1567 u90 90) u93 93)⟩,⟨(R u45 Z2312 45),(R Z5741 u93 93),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 (R Z3101 u123 123) 124),(R (R Z6991 u64 64) u70 70),(R u124 (R Z3101 u123 123) 124),(R u124 (R Z3101 u123 123) 124)⟩⟩,⟨⟨(R Z905 u26 26),(R (R (R Z4427 u26 26) u90 90) u93 93),(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1775,Z5362,Z1775,Z1775⟩,⟨(R u49 Z2523 49),Z5864,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u124 Z3303 124),(R Z7354 u16 16),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩,⟨⟨⟨Z156,Z3613,Z7748,Z156⟩,⟨(R u24 Z1107 24),Z4688,(R u24 Z1107 24),(R u24 Z1107 24)⟩,⟨Z2020,Z5508,Z2020,Z2020⟩,⟨Z2760,(R (R Z6715 u16 16) u70 70),Z2760,Z2760⟩⟩,⟨⟨(R u65 Z449 65),Z3828,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1391,(R Z5002 u93 93),Z1391,Z1391⟩,⟨(R Z2206 u110 110),(R Z5662 u93 93),(R Z2206 u110 110),(R Z2206 u110 110)⟩,⟨Z2878,Z6859,Z2878,Z2878⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z4220,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u87 Z1606 87),(R Z5247 u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2337 45),Z5764,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R Z3179 u64 64),(R (R Z7021 u64 64) u70 70),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩,⟨⟨(R u87 Z967 87),(R (R Z4454 u26 26) u90 90),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1833,Z5381,Z1833,Z1833⟩,⟨(R u113 Z2555 113),(R Z6050 u70 70),(R u113 Z2555 113),(R u113 Z2555 113)⟩,⟨Z3327,(R Z7388 u16 16),Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3462,Z7449,(R u65 Z22 65)⟩,⟨(R u24 Z1000 24),Z4512,(R u24 Z1000 24),(R u24 Z1000 24)⟩,⟨Z1878,(R (R Z5435 u26 26) u90 90),Z1878,Z1878⟩,⟨(R Z2650 u60 60),(R Z6272 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z200 1),Z3672,(R Z7793 u64 64),(R u1 Z200 1)⟩,⟨(R u87 Z1186 87),Z4933,(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2057,(R (R Z5608 u26 26) u90 90),Z2057,Z2057⟩,⟨Z2784,(R Z6772 u16 16),Z2784,Z2784⟩⟩,⟨⟨(R u107 Z542 107),Z3882,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1445,Z5029,Z1445,Z1445⟩,⟨(R u107 Z2239 107),Z5693,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z2968 u26 26) u60 60),(R Z6904 u70 70),(R (R Z2968 u26 26) u60 60),(R (R Z2968 u26 26) u60 60)⟩⟩,⟨⟨Z755,Z4296,Z755,Z755⟩,⟨Z1664,Z5273,Z1664,Z1664⟩,⟨(R Z2482 u110 110),Z5792,(R Z2482 u110 110),(R Z2482 u110 110)⟩,⟨Z3211,Z7152,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3519,Z7535,(R u1 Z41 1)⟩,⟨Z1031,Z4562,Z1031,Z1031⟩,⟨(R u109 Z1925 109),(R Z5455 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2681,Z6430,Z2681,Z2681⟩⟩,⟨⟨(R u8 Z305 8),Z3756,(R Z7826 u64 64),(R u8 Z305 8)⟩,⟨(R u24 (R u8 Z1215 8) 24),Z4957,(R u24 (R u8 Z1215 8) 24),(R u24 (R u8 Z1215 8) 24)⟩,⟨Z2080,(R (R Z5626 u26 26) u90 90),Z2080,Z2080⟩,⟨Z2819,Z6800,Z2819,Z2819⟩⟩,⟨⟨(R Z591 u16 16),(R Z4078 u93 93),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨Z1519,Z5196,Z1519,Z1519⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5723 u93 93),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3089 124),(R Z6942 u70 70),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨Z822,Z4352,Z822,Z822⟩,⟨Z1742,(R (R (R Z5341 u26 26) u90 90) u93 93),Z1742,Z1742⟩,⟨(R u113 Z2511 113),Z5830,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3291 124),(R Z7314 u16 16),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3583,Z7613,(R u65 Z116 65)⟩,⟨Z1095,Z4628,Z1095,Z1095⟩,⟨Z1970,Z5484,Z1970,Z1970⟩,⟨Z2734,(R Z6626 u64 64),Z2734,Z2734⟩⟩,⟨⟨(R u24 (R u8 Z365 8) 24),Z3810,(R u24 (R u8 Z365 8) 24),(R u24 (R u8 Z365 8) 24)⟩,⟨(R (R Z1305 u90 90) u93 93),(R (R Z4987 u26 26) u90 90),(R (R Z1305 u90 90) u93 93),(R (R Z1305 u90 90) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5646 u26 26) u90 90),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u24 Z2847 24),Z6843,(R u24 Z2847 24),(R u24 Z2847 24)⟩⟩,⟨⟨Z612,Z4190,Z612,Z612⟩,⟨Z1576,Z5221,Z1576,Z1576⟩,⟨(R u109 Z2322 109),(R Z5746 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u45 Z3108 45),(R Z6997 u70 70),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z921,(R (R Z4431 u26 26) u90 90),Z921,Z921⟩,⟨Z1781,(R Z5366 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2527 49),Z5972,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u124 Z3308 124),(R Z7364 u16 16),(R u124 Z3308 124),(R u124 Z3308 124)⟩⟩⟩,⟨⟨⟨Z161,Z3618,Z7770,Z161⟩,⟨(R u24 Z1111 24),Z4708,(R u24 Z1111 24),(R u24 Z1111 24)⟩,⟨Z2029,(R (R Z5590 u26 26) u90 90),Z2029,Z2029⟩,⟨Z2768,(R Z6725 u70 70),Z2768,Z2768⟩⟩,⟨⟨Z474,Z3842,Z474,Z474⟩,⟨(R Z1408 u123 123),(R Z5006 u93 93),(R Z1408 u123 123),(R Z1408 u123 123)⟩,⟨(R u43 Z2214 43),Z5667,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2888 u88 88),Z6869,(R Z2888 u88 88),(R Z2888 u88 88)⟩⟩,⟨⟨(R u78 Z698 78),Z4234,(R u78 Z698 78),(R u78 Z698 78)⟩,⟨(R u87 Z1616 87),Z5251,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z5769,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3183,(R (R Z7033 u64 64) u70 70),Z3183,Z3183⟩⟩,⟨⟨Z971,(R (R Z4464 u26 26) u90 90),Z971,Z971⟩,⟨Z1853,Z5386,Z1853,Z1853⟩,⟨Z2574,(R Z6078 u70 70),Z2574,Z2574⟩,⟨Z3375,(R (R Z7394 u16 16) u64 64),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3467,Z7457,(R u65 Z26 65)⟩,⟨Z1005,(R Z4526 u93 93),Z1005,Z1005⟩,⟨Z1884,(R (R Z5439 u26 26) u90 90),Z1884,Z1884⟩,⟨(R u124 Z2662 124),Z6312,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z231 65),Z3683,(R Z7802 u64 64),(R u65 Z231 65)⟩,⟨(R u87 Z1190 87),(R Z4941 u93 93),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2061,(R (R Z5612 u26 26) u90 90),Z2061,Z2061⟩,⟨Z2789,(R Z6776 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R u107 Z551 107),Z3886,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u124 Z1449 124),Z5036,(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u43 Z2244 43),(R Z5708 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z2973 124),(R (R Z6919 u16 16) u70 70),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨Z773,(R (R Z4318 u26 26) u90 90),Z773,Z773⟩,⟨(R Z1673 u88 88),Z5281,(R Z1673 u88 88),(R Z1673 u88 88)⟩,⟨(R u49 Z2490 49),Z5800,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3235 u64 64),(R Z7169 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R Z7556 u64 64),(R u1 Z45 1)⟩,⟨(R Z1038 u88 88),Z4582,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1943,(R Z5459 u93 93),Z1943,Z1943⟩,⟨(R u49 Z2694 49),(R Z6446 u64 64),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3761,Z7834,(R u87 Z342 87)⟩,⟨(R u24 Z1219 24),Z4961,(R u24 Z1219 24),(R u24 Z1219 24)⟩,⟨Z2087,(R (R Z5631 u26 26) u90 90),Z2087,Z2087⟩,⟨(R u87 Z2823 87),Z6809,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z596,Z4088,Z596,Z596⟩,⟨(R (R Z1540 u14 14) u26 26),Z5202,(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u45 Z2300 45),(R Z5730 u93 93),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3093 124),(R Z6962 u70 70),(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4367,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,(R (R Z5345 u26 26) u90 90),Z1756,Z1756⟩,⟨(R u113 Z2515 113),Z5841,(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨(R u124 Z3295 124),(R Z7324 u16 16),(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3595,(R Z7711 u64 64),(R u65 Z126 65)⟩,⟨(R u24 Z1099 24),Z4650,(R u24 Z1099 24),(R u24 Z1099 24)⟩,⟨(R Z1990 u110 110),Z5494,(R Z1990 u110 110),(R Z1990 u110 110)⟩,⟨Z2749,Z6658,Z2749,Z2749⟩⟩,⟨⟨(R (R u8 Z375 8) u16 16),Z3817,(R (R u8 Z375 8) u16 16),(R (R u8 Z375 8) u16 16)⟩,⟨Z1365,Z4992,Z1365,Z1365⟩,⟨Z2176,(R Z5653 u93 93),Z2176,Z2176⟩,⟨(R u24 Z2859 24),Z6849,(R u24 Z2859 24),(R u24 Z2859 24)⟩⟩,⟨⟨Z616,(R (R Z4201 u26 26) u90 90),Z616,Z616⟩,⟨Z1584,(R (R Z5238 u26 26) u90 90),Z1584,Z1584⟩,⟨(R u109 Z2326 109),Z5754,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u109 Z3134 109),(R Z7004 u70 70),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨Z932,(R (R Z4438 u26 26) u90 90),Z932,Z932⟩,⟨(R u43 Z1792 43),(R Z5372 u93 93),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2531 49),Z5994,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3318,(R Z7371 u16 16),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z181,Z3633,Z7777,Z181⟩,⟨Z1115,Z4729,Z1115,Z1115⟩,⟨Z2044,(R (R Z5594 u26 26) u90 90),Z2044,Z2044⟩,⟨Z2772,Z6739,Z2772,Z2772⟩⟩,⟨⟨Z489,Z3854,Z489,Z489⟩,⟨(R Z1412 u123 123),Z5012,(R Z1412 u123 123),(R Z1412 u123 123)⟩,⟨(R u43 Z2221 43),Z5675,(R u43 Z2221 43),(R u43 Z2221 43)⟩,⟨(R Z2892 u88 88),(R Z6873 u64 64),(R Z2892 u88 88),(R Z2892 u88 88)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u110 110),Z4248,(R (R u78 (R Z719 u70 70) 78) u110 110),(R (R u78 (R Z719 u70 70) 78) u110 110)⟩,⟨Z1625,(R Z5258 u93 93),Z1625,Z1625⟩,⟨(R u109 (R u107 Z2421 107) 109),Z5774,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3188,(R (R Z7067 u16 16) u64 64),Z3188,Z3188⟩⟩,⟨⟨Z982,(R (R Z4468 u26 26) u90 90),Z982,Z982⟩,⟨Z1860,Z5396,Z1860,Z1860⟩,⟨(R u49 Z2587 49),(R Z6108 u16 16),(R u49 Z2587 49),(R u49 Z2587 49)⟩,⟨Z3392,Z7406,Z3392,Z3392⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p37553 ok37553)
