import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s21555 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 9150449835259330035736) (lf 90117) (lf 90117)) (node (lf 11611234443) (lf 9002893894868871446548) (lf 11611234443) (lf 11611234443)) (lf 1843297) (lf 3522841)) (node (node (lf 92918464454789) (lf 1117004865827602460) (lf 92918464454789) (lf 92918464454789)) (lf 137450900242586) (lf 136904835899561) (lf 3424633)) (node (node (lf 46731190542357) (lf 9371954888128416448552) (lf 46731190542357) (lf 46731190542357)) (lf 128107668906121) (lf 140203773452495) (lf 15033983072)) (node (node (lf 15100797081) (lf 8265060184905422045248) (lf 15100797081) (lf 15100797081)) (lf 729111) (lf 113643491687329514818043960) (lf 1409168))) (node (node (node (lf 1597587) (lf 864777994168942620) (lf 1597587) (lf 1597587)) (node (lf 4228177935) (lf 104464745218086) (lf 4228177935) (lf 4228177935)) (lf 1925283) (lf 3359023)) (node (node (lf 5033271307) (lf 1135039055815114780) (lf 5033271307) (lf 5033271307)) (lf 175926223028280) (lf 16040960235) (lf 10939924508)) (node (node (lf 2080563207) (lf 1144030865128407124) (lf 2080563207) (lf 2080563207)) (lf 59928551710789) (lf 16175186152) (lf 900827140743299136)) (node (node (lf 417827) (lf 7600977402648716738632) (lf 417827) (lf 417827)) (lf 5973385241) (lf 17114833147) (lf 927853683088670796))) (node (node (node (lf 10000375941) (lf 1134999473395925020) (lf 10000375941) (lf 10000375941)) (node (lf 12416491669) (lf 127556100358206) (lf 12416491669) (lf 12416491669)) (lf 15906676933) (lf 3342661)) (node (node (lf 112709673787525) (lf 116558836432926) (lf 112709673787525) (lf 112709673787525)) (lf 125908377215173) (lf 139104127639757) (lf 918841536568459288)) (node (node (lf 12416393367) (lf 138551887888456) (lf 12416393367) (lf 12416393367)) (lf 1695823) (lf 139104933028083) (lf 1135023667417153620)) (node (node (lf 10847144904496058220550) (lf 9372063005305799114848) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 16711884953) (lf 139105000063196) (lf 1080947480969052184))) (node (node (node (lf 13355835527) (lf 954868679756480540) (lf 13355835527) (lf 13355835527)) (node (lf 12953526441) (lf 107764890763326) (lf 12953526441) (lf 12953526441)) (lf 1908841) (lf 3514795)) (node (node (lf 711647915559436422) (lf 9150593953745941037086) (lf 711647915559436422) (lf 711647915559436422)) (lf 15503794375) (lf 9298240007367613317292) (lf 13087522846)) (node (node (lf 1269907) (lf 136353669906516) (lf 1269907) (lf 1269907)) (lf 6510190665) (lf 8121147507) (lf 1179676)) (node (node (lf 57727112224777) (lf 101164465455116) (lf 57727112224777) (lf 57727112224777)) (lf 6510321741) (lf 3293443) (lf 954857689203769368)))) (node (node (node (node (lf 1106053) (lf 9298077831044803428376) (lf 1106053) (lf 1106053)) (node (lf 130303739125925) (lf 91270471270436) (lf 130303739125925) (lf 130303739125925)) (lf 942187) (lf 3408159)) (node (node (lf 92919001391241) (lf 1008919572671741980) (lf 92919001391241) (lf 92919001391241)) (lf 1564735) (lf 132506789159081) (lf 3219847)) (node (node (lf 10268876947) (lf 13691617356) (lf 10268876947) (lf 10268876947)) (lf 8560262138234951729288) (lf 1144046262788341966) (lf 16107724912)) (node (node (lf 12953264273) (lf 8265069192104676802624) (lf 12953264273) (lf 12953264273)) (lf 1540295949652901910) (lf 136905641238713) (lf 13825605710))) (node (node (node (lf 1409359877) (lf 1008893184392282140) (lf 1409359877) (lf 1409359877)) (node (lf 1360147564766511142) (lf 1359910) (lf 1360147564766511142) (lf 1360147564766511142)) (lf 1876069) (lf 3244349)) (node (node (lf 11476787339) (lf 92369580261406) (lf 11476787339) (lf 11476787339)) (lf 581699) (lf 16846282987) (lf 1597584)) (node (node (lf 10671546515) (lf 112163071557696) (lf 10671546515) (lf 10671546515)) (lf 7315496973) (lf 16443662515) (lf 1008913531800387648)) (node (node (lf 1466531) (lf 8855365006862502707272) (lf 1466531) (lf 1466531)) (lf 8120901705) (lf 17114816755) (lf 1135023663994601556))) (node (node (node (lf 13221666949) (lf 13422362652) (lf 13221666949) (lf 13221666949)) (node (lf 101167016476820) (lf 130855037943876) (lf 101167016476820) (lf 101167016476820)) (lf 9003074085041038983332) (lf 3391829)) (node (node (lf 918813498284261508) (lf 138549069316126) (lf 918813498284261508) (lf 918813498284261508)) (lf 117111747289221) (lf 132507057823917) (lf 1144021517937393688)) (node (node (lf 14563877001) (lf 131955086458956) (lf 14563877001) (lf 14563877001)) (lf 131405532684431) (lf 16443662549) (lf 1144052856904466556)) (node (node (lf 1035920284480454790) (lf 91268592222216) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 614427) (lf 1720444884832141422) (lf 774706007527112728))) (node (node (node (lf 1122313) (lf 1144019866924613660) (lf 1122313) (lf 1122313)) (node (lf 16711622825) (lf 134156391448686) (lf 16711622825) (lf 16711622825)) (lf 62129453998121) (lf 3309923)) (node (node (lf 9731956877) (lf 105564391079976) (lf 9731956877) (lf 9731956877)) (lf 15503777927) (lf 8523751535) (lf 109962706837576)) (node (node (lf 10478164980977407000588) (lf 136354475212896) (lf 10478164980977407000588) (lf 10478164980977407000588)) (lf 1744981) (lf 8523800679) (lf 123154966773788)) (node (node (lf 128104447402121) (lf 130851279847436) (lf 128104447402121) (lf 128104447402121)) (lf 8389369941) (lf 3178761) (lf 109961363914776)))) (node (node (node (node (lf 1597573) (lf 9150593950447406153752) (lf 1597573) (lf 1597573)) (node (lf 129753983303844) (lf 104464611000356) (lf 129753983303844) (lf 129753983303844)) (lf 1990885) (lf 3522847)) (node (node (lf 6198790635083801870468) (lf 1144027563506122780) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 8523341855) (lf 8855486620552901755048) (lf 3506557)) (node (node (lf 117108257235077) (lf 16107536496) (lf 117108257235077) (lf 117108257235077)) (lf 5302231115) (lf 7584211053) (lf 16644595832)) (node (node (lf 105563720712336) (lf 8855392024062220468288) (lf 105563720712336) (lf 105563720712336)) (lf 2023623) (lf 1121531563521802424) (lf 16644178040))) (node (node (node (lf 2483134469) (lf 1144001175226662940) (lf 2483134469) (lf 2483134469)) (node (lf 1466515) (lf 1392682) (lf 1466515) (lf 1466515)) (lf 7315693605) (lf 3408193)) (node (node (lf 1155085) (lf 864785697058848798) (lf 1155085) (lf 1155085)) (lf 1613893) (lf 9224444023324234301610) (lf 131954482741360)) (node (node (lf 10330428896601853558792) (lf 131954281152576) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 121509793800333) (lf 68727597867123) (lf 918844288233209928)) (node (node (lf 11611218085) (lf 9298086866831360507980) (lf 11611218085) (lf 11611218085)) (lf 14564368585) (lf 2056427) (lf 94568200765464))) (node (node (node (lf 2617319431) (lf 15033171996) (lf 2617319431) (lf 2617319431)) (node (lf 134152365310100) (lf 1900648) (lf 134152365310100) (lf 134152365310100)) (lf 15638257863) (lf 3359067)) (node (node (lf 2080497671) (lf 7600923336363444011038) (lf 2080497671) (lf 2080497671)) (lf 7822338331541218279556) (lf 139104127590605) (lf 109955994902556)) (node (node (lf 1269787) (lf 116562057658446) (lf 1269787) (lf 1269787)) (lf 130855776862350) (lf 136905641205973) (lf 864774701003046936)) (node (node (lf 31338833174565) (lf 127552476479496) (lf 31338833174565) (lf 31338833174565)) (lf 2056413) (lf 14093884496544902529086) (lf 8855148807692109463576))) (node (node (node (lf 40134926082057) (lf 1080973869248479260) (lf 40134926082057) (lf 40134926082057)) (lf 12819259563) (lf 132506789404841) (lf 3457393)) (node (node (lf 3422724115) (lf 116559507521576) (lf 3422724115) (lf 3422724115)) (lf 7047028805) (lf 8523735143) (lf 13087801408)) (node (node (lf 1288063580369010702) (lf 138554572243056) (lf 1288063580369010702) (lf 1288063580369010702)) (lf 12544308438262711230484) (lf 17114783987) (lf 10604380190)) (node (node (lf 128105521160329) (lf 127552744914956) (lf 128105521160329) (lf 128105521160329)) (lf 8389369885) (lf 3244301) (lf 123155503644696)))) (node (node (node (node (lf 1597575) (lf 9298275989428408090648) (lf 1597575) (lf 1597575)) (node (lf 4228210727) (lf 1343524) (lf 4228210727) (lf 4228210727)) (lf 1990887) (lf 3309861)) (node (node (lf 7379454317793767399558) (lf 1144030862041055260) (lf 7379454317793767399558) (lf 7379454317793767399558)) (lf 17114325151) (lf 1925227) (lf 3441023)) (node (node (lf 1237015) (lf 1080973873275338824) (lf 1237015) (lf 1237015)) (lf 15772278987) (lf 132507192107241) (lf 16913031292)) (node (node (lf 123158188458128) (lf 9298167925027583557696) (lf 123158188458128) (lf 123158188458128)) (lf 1777753) (lf 2056315) (lf 918844284810657864))) (node (node (node (lf 9463472261) (lf 954855485616750620) (lf 9463472261) (lf 9463472261)) (node (lf 12416606357) (lf 107764488110136) (lf 12416606357) (lf 12416606357)) (lf 16443580645) (lf 3547567)) (node (node (lf 1207006483456303108) (lf 105563719991326) (lf 1207006483456303108) (lf 1207006483456303108)) (lf 97926681115941660810297348) (lf 68727060930637) (lf 10939990040)) (node (node (lf 10330573028832560988168) (lf 116561655005256) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 1062962225558880396) (lf 68727597867093) (lf 1135019269370642508)) (node (node (lf 15369314469) (lf 9371954912317672259668) (lf 15369314469) (lf 15369314469)) (lf 16711950553) (lf 14020088513050675347548) (lf 918817891967795224))) (node (node (node (lf 11208302727) (lf 17046683676) (lf 11208302727) (lf 11208302727)) (node (lf 66524816023593) (lf 1998964) (lf 66524816023593) (lf 66524816023593)) (lf 16040911015) (lf 3408225)) (node (node (lf 87420906365063) (lf 8265042151815214858270) (lf 87420906365063) (lf 87420906365063)) (lf 1630279) (lf 9298240007368016167116) (lf 138551552344092)) (node (node (lf 2080595979) (lf 138552290541646) (lf 2080595979) (lf 2080595979)) (lf 7583948877) (lf 16980549845) (lf 1008889889079164952)) (node (node (lf 57728185999399) (lf 8781695088973470040072) (lf 57728185999399) (lf 57728185999399)) (lf 2056347) (lf 140204243271870) (lf 8264898033328603856920))) (node (node (node (lf 110510650499207) (lf 927853678659469340) (lf 110510650499207) (lf 110510650499207)) (lf 104465551409306) (lf 136905372803301) (lf 3228021)) (node (node (lf 801725406134829203) (lf 138549740404776) (lf 801725406134829203) (lf 801725406134829203)) (lf 128106595147973) (lf 140203907735783) (lf 14228676692)) (node (node (lf 12819095695) (lf 139654889193596) (lf 12819095695) (lf 12819095695)) (lf 1098999269854716052) (lf 66528440393785) (lf 1134993977180651550)) (node (node (lf 1044936279962468488) (lf 1163278) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 14832804045) (lf 3227925) (lf 139648178307096))))) (node (node (node (node (node (lf 90119) (lf 9298023787849274884120) (lf 90119) (lf 90119)) (node (lf 15772000427) (lf 9003056024455457079316) (lf 15772000427) (lf 15772000427)) (lf 193520556802136) (lf 3391773)) (node (node (lf 110510650499205) (lf 1135019264605519900) (lf 110510650499205) (lf 110510650499205)) (lf 1126004372394033306) (lf 128108474212521) (lf 3449251)) (node (node (lf 46731190509573) (lf 9298275998224501112872) (lf 46731190509573) (lf 46731190509573)) (lf 1044953874296258756) (lf 1144046262788374758) (lf 16107044899)) (node (node (lf 12953313425) (lf 9298077853035035983936) (lf 12953313425) (lf 12953313425)) (lf 974919) (lf 13872496543862660726840) (lf 12886081600))) (node (node (node (lf 7158066364012550996100) (lf 900806791724777500) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 7449600039) (lf 127554489745446) (lf 7449600039) (lf 7449600039)) (lf 1990851) (lf 3457327)) (node (node (lf 9597722763) (lf 1144046255204073500) (lf 9597722763) (lf 9597722763)) (lf 12953575609) (lf 16846266603) (lf 1179683)) (node (node (lf 10268893331) (lf 1080987067414872160) (lf 10268893331) (lf 10268893331)) (lf 42336231399437) (lf 16175169768) (lf 918841539252813888)) (node (node (lf 1351843) (lf 8265060189303468556360) (lf 1351843) (lf 1351843)) (lf 6510288969) (lf 16980599027) (lf 1080976070419546188))) (node (node (node (lf 11074117765) (lf 1144006672784883740) (lf 11074117765) (lf 11074117765)) (node (lf 16443187365) (lf 130854635290686) (lf 16443187365) (lf 16443187365)) (lf 15906676901) (lf 3391821)) (node (node (lf 112711552868493) (lf 123155906297886) (lf 112711552868493) (lf 112711552868493)) (lf 117111478853765) (lf 139104127639725) (lf 1080971123154092056)) (node (node (lf 101715094462601) (lf 139651399532616) (lf 101715094462601) (lf 101715094462601)) (lf 61028197556239) (lf 136905641320661) (lf 1144030866671910996)) (node (node (lf 127004935774343) (lf 9372081019704308629600) (lf 127004935774343) (lf 127004935774343)) (lf 1007709) (lf 1139548161054703836) (lf 1116976278524887064))) (node (node (node (lf 11208417415) (lf 1080969471201902620) (lf 11208417415) (lf 11208417415)) (node (lf 12953526425) (lf 129757942218856) (lf 12953526425) (lf 12953526425)) (lf 66528037642343) (lf 3539297)) (node (node (lf 927820697673220230) (lf 9372026940224896368670) (lf 927820697673220230) (lf 927820697673220230)) (lf 13490512007) (lf 1957999) (lf 13087604776)) (node (node (lf 1269899) (lf 138552693194836) (lf 1269899) (lf 1269899)) (lf 7583932489) (lf 8523817079) (lf 109960827043868)) (node (node (lf 57728185999369) (lf 104463000387596) (lf 57728185999369) (lf 57728185999369)) (lf 8389402717) (lf 3326211) (lf 1116987275789402136)))) (node (node (node (node (lf 1138821) (lf 9298086838244058185752) (lf 1138821) (lf 1138821)) (node (lf 130303739125901) (lf 8781397866791225835556) (lf 130303739125901) (lf 130303739125901)) (lf 106994141370981130044981282) (lf 3440927)) (node (node (lf 110511187435657) (lf 1080977167783411740) (lf 110511187435657) (lf 110511187435657)) (lf 4362592287) (lf 136904835670185) (lf 3375485)) (node (node (lf 117108257235091) (lf 13825835086) (lf 117108257235091) (lf 117108257235091)) (lf 1044953874296258696) (lf 1144045712696983758) (lf 16643981347)) (node (node (lf 15100747921) (lf 8855365002464456196160) (lf 15100747921) (lf 15100747921)) (lf 1777863) (lf 136905641107641) (lf 14228258900))) (node (node (node (lf 2483101701) (lf 1080950779503951900) (lf 2483101701) (lf 2483101701)) (node (lf 1466419) (lf 8781695105466144456742) (lf 1466419) (lf 1466419)) (lf 7315726437) (lf 3309885)) (node (node (lf 13624270987) (lf 8264898036627138740254) (lf 13624270987) (lf 13624270987)) (lf 1614019) (lf 16040943819) (lf 109964250185800)) (node (node (lf 10671546503) (lf 113262583201856) (lf 10671546503) (lf 10671546503)) (lf 100344827939107644646129676) (lf 16577880243) (lf 1080971125838446656)) (node (node (lf 1315106069458231330) (lf 8855446071655795523656) (lf 1315106069458231330) (lf 1315106069458231330)) (lf 5973286937) (lf 17114816747) (lf 1135030261064368224))) (node (node (node (lf 13221798021) (lf 13690830876) (lf 13221798021) (lf 13221798021)) (node (lf 134152768077988) (lf 1605700) (lf 134152768077988) (lf 134152768077988)) (lf 7449944167) (lf 3424597)) (node (node (lf 918828891447050372) (lf 139648580960286) (lf 918828891447050372) (lf 918828891447050372)) (lf 125907840311429) (lf 139104396091597) (lf 1335324)) (node (node (lf 14564139161) (lf 136353133035596) (lf 14564139161) (lf 14564139161)) (lf 130855776895174) (lf 139104933028069) (lf 83572547616792)) (node (node (lf 1035920284480454790) (lf 8781397851398063046664) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 1007643) (lf 1720444884832141374) (lf 86871619387416))) (node (node (node (lf 22541666164743) (lf 918844280247222300) (lf 22541666164743) (lf 22541666164743)) (lf 16711622809) (lf 66527500509225) (lf 3342691)) (node (node (lf 9731956873) (lf 109962437656616) (lf 9731956873) (lf 9731956873)) (lf 8486430125394151096454) (lf 7584211023) (lf 109964250415176)) (node (node (lf 1302559) (lf 138553498501216) (lf 1302559) (lf 1302559)) (lf 64327135043605) (lf 16712130803) (lf 136349106503708)) (node (node (lf 101716168319113) (lf 1146892) (lf 101716168319113) (lf 101716168319113)) (lf 6241820701) (lf 3211529) (lf 112160387203096)))) (node (node (node (node (lf 1138823) (lf 9298167903037351002136) (lf 1138823) (lf 1138823)) (node (lf 129753983303820) (lf 127554355527716) (lf 129753983303820) (lf 129753983303820)) (lf 1876163) (lf 3178789)) (node (node (lf 7379382255801213173892) (lf 1080980466318344220) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12953575583) (lf 9150634525732254580904) (lf 3359103)) (node (node (lf 14295441557) (lf 16644407416) (lf 14295441557) (lf 14295441557)) (lf 13893214411) (lf 7584211049) (lf 16912449571)) (node (node (lf 123155906756752) (lf 9298113881832055013440) (lf 123155906756752) (lf 123155906756752)) (lf 1630359) (lf 9187586568371679461560) (lf 16912613500))) (node (node (node (lf 4630618117) (lf 11274616860) (lf 4630618117) (lf 4630618117)) (node (lf 1990835) (lf 127554758180906) (lf 1990835) (lf 1990835)) (lf 7852564549) (lf 3440961)) (node (node (lf 1206980094170578948) (lf 900814494077878302) (lf 1206980094170578948) (lf 1206980094170578948)) (lf 46734412161093) (lf 1941613) (lf 138551552508028)) (node (node (lf 10330573011789929414664) (lf 136352327729216) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 130305886822541) (lf 66528306159701) (lf 927851487487967304)) (node (node (lf 95119098552453) (lf 8855446073854818779212) (lf 95119098552453) (lf 95119098552453)) (lf 16711885013) (lf 2072701) (lf 10200776728))) (node (node (node (lf 4764852231) (lf 16107044892) (lf 4764852231) (lf 4764852231)) (node (lf 134152767963284) (lf 130857722298476) (lf 134152767963284) (lf 134152767963284)) (lf 15638257831) (lf 3391835)) (node (node (lf 5301854223) (lf 8855301933377975222302) (lf 5301854223) (lf 5301854223)) (lf 8412634141899923931268) (lf 139104127590573) (lf 113254932701212)) (node (node (lf 2080612379) (lf 123159127523406) (lf 2080612379) (lf 2080612379)) (lf 1071970524325265550) (lf 16712114405) (lf 900803498022076440)) (node (node (lf 22542605918217) (lf 130851011411976) (lf 22542605918217) (lf 22542605918217)) (lf 1810587) (lf 140204511772910) (lf 9150296712871999160344))) (node (node (node (lf 9740205152082650513412) (lf 1117002666804314140) (lf 9740205152082650513412) (lf 9740205152082650513412)) (lf 12819259547) (lf 136904835915977) (lf 3482023)) (node (node (lf 10109040946669330530323) (lf 123156577386536) (lf 10109040946669330530323) (lf 10109040946669330530323)) (lf 4899512329) (lf 8523735119) (lf 13423370312)) (node (node (lf 1288063580368977934) (lf 139654083887216) (lf 1288063580368977934) (lf 1288063580368977934)) (lf 134704470204565) (lf 17114783975) (lf 864777999537930270)) (node (node (lf 828755251310133384) (lf 81373390077966) (lf 828755251310133384) (lf 828755251310133384)) (lf 15101305045) (lf 3293453) (lf 131951596797976)))) (node (node (node (node (lf 1204363) (lf 9372062965723380514840) (lf 1204363) (lf 1204363)) (node (lf 7449436199) (lf 8781695104366632828964) (lf 7449436199) (lf 7449436199)) (lf 1892547) (lf 3326245)) (node (node (lf 7379454317793767399556) (lf 1080987063388209180) (lf 7379454317793767399556) (lf 7379454317793767399556)) (lf 139650863194270) (lf 7449976939) (lf 3473791)) (node (node (lf 2080579607) (lf 1117002670294368328) (lf 2080579607) (lf 2080579607)) (lf 13893197963) (lf 132507124990184) (lf 17046683683)) (node (node (lf 303139) (lf 9371954901322555981888) (lf 303139) (lf 303139)) (lf 6510288981) (lf 8523849851) (lf 927851484065415240))) (node (node (node (lf 10000343173) (lf 1008898681950502940) (lf 10000343173) (lf 10000343173)) (node (lf 16443187379) (lf 127555697705016) (lf 16443187379) (lf 16443187379)) (lf 15638241477) (lf 3178821)) (node (node (lf 95117487743115) (lf 109961766567966) (lf 95117487743115) (lf 95117487743115)) (lf 117111747322053) (lf 13429734148749317144652) (lf 10201096216)) (node (node (lf 10330573028832560971784) (lf 123158724870216) (lf 10330573028832560971784) (lf 10330573028832560971784)) (lf 1062970472097464460) (lf 66528306045013) (lf 1144026468625399884)) (node (node (lf 11611185285) (lf 9372081013107238862932) (lf 11611185285) (lf 11611185285)) (lf 15101272217) (lf 1139548161054703836) (lf 927825091356753944))) (node (node (node (lf 13355786375) (lf 900825483422728220) (lf 13355786375) (lf 13355786375)) (node (lf 66524816023577) (lf 127555295051826) (lf 66524816023577) (lf 66524816023577)) (lf 16577781927) (lf 3440993)) (node (node (lf 113809185431687) (lf 9298059819944828796958) (lf 113809185431687) (lf 113809185431687)) (lf 6912860231) (lf 9298240007368016167084) (lf 139651063988252)) (node (node (lf 10671579283) (lf 139651802185806) (lf 10671579283) (lf 10671579283)) (lf 6510207049) (lf 16443547861) (lf 1143997877900525592)) (node (node (lf 57727112241161) (lf 127552476479496) (lf 57727112241161) (lf 57727112241161)) (lf 137453719077018) (lf 1148555360443678910) (lf 9150341748868272947224))) (node (node (node (lf 110511187370119) (lf 954875276826345500) (lf 110511187370119) (lf 110511187370119)) (lf 137451705614506) (lf 132506789388489) (lf 3252619)) (node (node (lf 1220629) (lf 139649252048936) (lf 1220629) (lf 1220629)) (lf 128106595147913) (lf 132507192058063) (lf 15033172003)) (node (node (lf 855771350710796430) (lf 7600959383852160712768) (lf 855771350710796430) (lf 855771350710796430)) (lf 1098997070629994644) (lf 13872496543863466164312) (lf 1144001176435408926)) (node (node (lf 1044936279962452104) (lf 127553281785876) (lf 1044936279962452104) (lf 1044936279962452104)) (lf 16980353237) (lf 3375385) (lf 7379562404179991855128))))) (node (node (node (node (node (lf 155659) (lf 9371810764144247308312) (lf 155659) (lf 155659)) (node (lf 1053936882281627786) (lf 127553281785876) (lf 1053936882281627786) (lf 1053936882281627786)) (lf 15101305049) (lf 3440925)) (node (node (lf 92919001325701) (lf 1144026463994478620) (lf 92919001325701) (lf 92919001325701)) (lf 8389140509) (lf 136905372803273) (lf 3506553)) (node (node (lf 10182728842672787832836) (lf 12886310976) (lf 10182728842672787832836) (lf 10182728842672787832836)) (lf 972888033719779464) (lf 1080995317913796814) (lf 16107462768)) (node (node (lf 15100797073) (lf 9371864829330008408128) (lf 15100797073) (lf 15100797073)) (lf 581655) (lf 13872496542763149099064) (lf 13422952520))) (node (node (node (lf 1089541) (lf 918821190502694940) (lf 1089541) (lf 1089541)) (node (lf 7449403407) (lf 129753513033766) (lf 7449403407) (lf 7449403407)) (lf 1990819) (lf 3162419)) (node (node (lf 10403029131) (lf 1135043453861691420) (lf 10403029131) (lf 10403029131)) (lf 12953567416) (lf 15906726091) (lf 1335440)) (node (node (lf 10671562903) (lf 1117024660526923888) (lf 10671562903) (lf 10671562903)) (lf 7315497029) (lf 8255348851) (lf 927847081589628992)) (node (node (lf 1368227) (lf 8855355999663247949896) (lf 1368227) (lf 1368227)) (lf 8120967257) (lf 16980599019) (lf 1135019265948090444))) (node (node (node (lf 13221601413) (lf 1409052) (lf 13221601413) (lf 13221601413)) (node (lf 16443187349) (lf 1556542) (lf 16443187349) (lf 16443187349)) (lf 16443547845) (lf 3457359)) (node (node (lf 112711552835717) (lf 131951999451166) (lf 112711552835717) (lf 112711552835717)) (lf 125907571875973) (lf 130307900154029) (lf 1134996726496591896)) (node (node (lf 10268876937) (lf 116561923440716) (lf 10268876937) (lf 10268876937)) (lf 12322920480632667160590) (lf 16712114419) (lf 1135030264486920288)) (node (node (lf 92370185240710) (lf 90169080578056) (lf 92370185240710) (lf 92370185240710)) (lf 761883) (lf 139104597410012) (lf 1134990677302804504))) (node (node (node (lf 13356032135) (lf 1116998268757737500) (lf 13356032135) (lf 13356032135)) (node (lf 16711688377) (lf 134155988795496) (lf 16711688377) (lf 16711688377)) (lf 66528037642313) (lf 3162467)) (node (node (lf 927828394254614662) (lf 9372062969021915398174) (lf 927828394254614662) (lf 927828394254614662)) (lf 15503843527) (lf 7584211047) (lf 1409187)) (node (node (lf 1946378261) (lf 139652204838996) (lf 1946378261) (lf 1946378261)) (lf 7584096333) (lf 8121147495) (lf 112159850332188)) (node (node (lf 92919941079177) (lf 127552744914956) (lf 92919941079177) (lf 92919941079177)) (lf 6510321693) (lf 3350935) (lf 1144008873553674264)))) (node (node (node (node (lf 1204357) (lf 8265096191712208519192) (lf 1204357) (lf 1204357)) (node (lf 130303739076749) (lf 93469494558756) (lf 130303739076749) (lf 130303739076749)) (lf 1892581) (lf 3473695)) (node (node (lf 110512261177481) (lf 1117005965339246620) (lf 110512261177481) (lf 110512261177481)) (lf 8523358271) (lf 9150666052579048063176) (lf 3391869)) (node (node (lf 14295408787) (lf 14228488276) (lf 14295408787) (lf 14295408787)) (lf 1044953874296242312) (lf 1974385) (lf 16644333688)) (node (node (lf 15101075609) (lf 9298086860234290741312) (lf 15101075609) (lf 15101075609)) (lf 2023641) (lf 1121531563521933528) (lf 15033565280))) (node (node (node (lf 4630585349) (lf 1116979577059786780) (lf 4630585349) (lf 4630585349)) (node (lf 168228701880338) (lf 104465013653546) (lf 168228701880338) (lf 168228701880338)) (lf 7047258181) (lf 3350935)) (node (node (lf 13624500363) (lf 9150341752166807830558) (lf 13624500363) (lf 13624500363)) (lf 1630403) (lf 16040943787) (lf 112163273441356)) (node (node (lf 711652314142883974) (lf 116561118134336) (lf 711652314142883974) (lf 711652314142883974)) (lf 130305886871749) (lf 1126035163149394098) (lf 1135014321366990912)) (node (node (lf 10773348921001831055364) (lf 8265069198701746569292) (lf 10773348921001831055364) (lf 10773348921001831055364)) (lf 8120901657) (lf 2089211) (lf 711652306021744664))) (node (node (node (lf 7231862348606289805445) (lf 13825064988) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 134152768077972) (lf 129757942218856) (lf 134152768077972) (lf 134152768077972)) (lf 16040927463) (lf 3490133)) (node (node (lf 1171471) (lf 7379562407478526738462) (lf 1171471) (lf 1171471)) (lf 125908377182341) (lf 139104396091565) (lf 1597468)) (node (node (lf 119309428007049) (lf 138552156323916) (lf 119309428007049) (lf 119309428007049)) (lf 113813011087502) (lf 139104933028053) (lf 711652313672171544)) (node (node (lf 126455045701766) (lf 101164197019656) (lf 126455045701766) (lf 126455045701766)) (lf 1558312547454107674) (lf 1720444884832075838) (lf 7084261376612771282968))) (node (node (node (lf 22541666164741) (lf 927851479636181020) (lf 22541666164741) (lf 22541666164741)) (lf 136901614182553) (lf 136905372803303) (lf 3359083)) (node (node (lf 9731940489) (lf 112161460944936) (lf 9731940489) (lf 9731940489)) (lf 1646665) (lf 69826438324303) (lf 123158389948512)) (node (node (lf 1288046537603203086) (lf 139653010145376) (lf 1288046537603203086) (lf 1288046537603203086)) (lf 12544308438262711230532) (lf 17114800375) (lf 138548129792028)) (node (node (lf 128105521160357) (lf 7231952416195958210572) (lf 128105521160357) (lf 128105521160357)) (lf 8389369933) (lf 3293449) (lf 113259898847256)))) (node (node (node (node (lf 1204359) (lf 9371954879332323426328) (lf 1204359) (lf 1204359)) (node (lf 1062944631225090188) (lf 129753378816036) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 1876131) (lf 3195173)) (node (node (lf 7379454313395251101828) (lf 1117009263874179100) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 17114341567) (lf 9150666052579047833768) (lf 3383707)) (node (node (lf 14295408773) (lf 16912842876) (lf 14295408773) (lf 14295408773)) (lf 15772262603) (lf 7584194665) (lf 16912769148)) (node (node (lf 123158188507288) (lf 9371900858127027437632) (lf 123158188507288) (lf 123158188507288)) (lf 2023575) (lf 1121531562716496056) (lf 17046831230))) (node (node (node (lf 2483200005) (lf 864783491727163420) (lf 2483200005) (lf 2483200005)) (node (lf 16308920467) (lf 1458226) (lf 16308920467) (lf 16308920467)) (lf 7852564517) (lf 3506497)) (node (node (lf 1207006482449645572) (lf 954857689606422558) (lf 1207006482449645572) (lf 1207006482449645572)) (lf 55531042086981) (lf 68727060930667) (lf 139651064135806)) (node (node (lf 10330573028832560988180) (lf 138551351017536) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 1062970472097464516) (lf 68727329415253) (lf 927853686511222860)) (node (node (lf 125905692598437) (lf 8855446074954330406990) (lf 125905692598437) (lf 125905692598437)) (lf 14564368537) (lf 8389615733) (lf 864774695634042904))) (node (node (node (lf 9597689991) (lf 16643981340) (lf 9597689991) (lf 9597689991)) (node (lf 1515577) (lf 1933420) (lf 1515577) (lf 1515577)) (lf 16577847527) (lf 3318163)) (node (node (lf 87420906365067) (lf 9298023791147809767454) (lf 87420906365067) (lf 87420906365067)) (lf 8412670170696942895236) (lf 130307497500845) (lf 116559171977244)) (node (node (lf 1946378259) (lf 131955220676686) (lf 1946378259) (lf 1946378259)) (lf 5302231113) (lf 16712114389) (lf 918817896531591192)) (node (node (lf 57727112241189) (lf 1114120) (lf 57727112241189) (lf 57727112241189)) (lf 2056395) (lf 140204511772862) (lf 9371657641756916432920))) (node (node (node (lf 84122371432583) (lf 1135017065582231580) (lf 84122371432583) (lf 84122371432583)) (lf 12819194011) (lf 136904835915945) (lf 3391859)) (node (node (lf 12013707411) (lf 131952670539816) (lf 12013707411) (lf 12013707411)) (lf 57729259970569) (lf 140203907735787) (lf 13691805772)) (node (node (lf 10671579279) (lf 138555109113976) (lf 10671579279) (lf 10671579279)) (lf 1098999269854716100) (lf 1144050661371822310) (lf 1080950781652107294)) (node (node (lf 1044936279962468516) (lf 101164599672846) (lf 1044936279962468516) (lf 1044936279962468516)) (lf 15101305037) (lf 3391763) (lf 136349643374616)))) (node (node (node (node (lf 1597579) (lf 756691601501437980) (lf 1597579) (lf 1597579)) (node (lf 4228210703) (lf 127554355527716) (lf 4228210703) (lf 4228210703)) (lf 1990891) (lf 3162407)) (node (node (lf 1006739467) (lf 1135030259721961500) (lf 1006739467) (lf 1006739467)) (lf 1581121) (lf 7449960523) (lf 3506559)) (node (node (lf 1677910023) (lf 1008918478260535372) (lf 1677910023) (lf 1677910023)) (lf 8634004080183119200394) (lf 132507124990184) (lf 17046683715)) (node (node (lf 319523) (lf 9298276011418640646208) (lf 319523) (lf 319523)) (lf 5973385289) (lf 8523833459) (lf 1080973871396290632))) (node (node (node (lf 11074084997) (lf 1080956277062172700) (lf 11074084997) (lf 11074084997)) (node (lf 12013838485) (lf 1507384) (lf 12013838485) (lf 12013838485)) (lf 15638241445) (lf 3227973)) (node (node (lf 112709673787531) (lf 112160789856286) (lf 112709673787531) (lf 112709673787531)) (lf 125907840344261) (lf 139104396091627) (lf 13087473688)) (node (node (lf 84122774184073) (lf 131954818023496) (lf 84122774184073) (lf 84122774184073)) (lf 8707854107422429315212) (lf 68727329300565) (lf 1008922877850550356)) (node (node (lf 15369347237) (lf 9298240000213807661152) (lf 15369347237) (lf 15369347237)) (lf 16711885001) (lf 139105000128748) (lf 954846689523630104))) (node (node (node (lf 10134610055) (lf 918839882200645660) (lf 10134610055) (lf 10134610055)) (node (lf 66524279021593) (lf 8707746009480191049784) (lf 66524279021593) (lf 66524279021593)) (lf 15503777959) (lf 3473761)) (node (node (lf 113810124972175) (lf 8265060166213724373022) (lf 113810124972175) (lf 113810124972175)) (lf 5302181895) (lf 8855504637150434525356) (lf 10603487262)) (node (node (lf 10671579275) (lf 123159530176596) (lf 10671579275) (lf 10671579275)) (lf 7583948873) (lf 9298276040563618513108) (lf 86871082516508)) (node (node (lf 31338833158153) (lf 129751499767816) (lf 31338833158153) (lf 31338833158153)) (lf 1810525) (lf 3162371) (lf 11543969816))) (node (node (node (lf 110512261111943) (lf 1008918473160097820) (lf 110512261111943) (lf 110512261111943)) (lf 137451705614490) (lf 132506789388457) (lf 3375481)) (node (node (lf 46730922074131) (lf 9150593959243499175976) (lf 46730922074131) (lf 46730922074131)) (lf 128107668906181) (lf 140203907735759) (lf 15033720928)) (node (node (lf 10671562897) (lf 9298059838636526469184) (lf 10671562897) (lf 10671562897)) (lf 1098999269653250196) (lf 13872496543863466164280) (lf 11275468840)) (node (node (lf 1400875) (lf 1212436) (lf 1400875) (lf 1400875)) (lf 16980353229) (lf 3408153) (lf 7527136356769936703512))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9298059816646293913624) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 95119232770189) (lf 6272640672762163413028) (lf 95119232770189) (lf 95119232770189)) (lf 15101296856) (lf 3359007)) (node (node (lf 110512261111941) (lf 954876376337989660) (lf 110512261111941) (lf 110512261111941)) (lf 21207416896) (lf 136905372803241) (lf 3187075)) (node (node (lf 10182981046450943836164) (lf 13423181896) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 1044945627757707400) (lf 1144046262788374734) (lf 16107044931)) (node (node (lf 15101075615) (lf 7822347334334842257472) (lf 15101075615) (lf 15101075615)) (lf 974871) (lf 136905775554745) (lf 13691387980))) (node (node (node (lf 872488965) (lf 927828389891653660) (lf 872488965) (lf 872488965)) (node (lf 7449600015) (lf 130853024677926) (lf 7449600015) (lf 7449600015)) (lf 8929278100447367282850) (lf 3211577)) (node (node (lf 11476770955) (lf 1144052852273938460) (lf 11476770955) (lf 11476770955)) (lf 565315) (lf 15906726059) (lf 1179715)) (node (node (lf 10268893319) (lf 109964048269376) (lf 10268893319) (lf 10268893319)) (lf 5167947789) (lf 13651140118578579005490) (lf 954870336271843392)) (node (node (lf 1400995) (lf 8265069196502723313736) (lf 1400995) (lf 1400995)) (lf 6510288921) (lf 2072827) (lf 1080977169931173966))) (node (node (node (lf 11074183301) (lf 12885426204) (lf 11074183301) (lf 11074183301)) (node (lf 16443023509) (lf 127556503011396) (lf 16443023509) (lf 16443023509)) (lf 15369543845) (lf 3375445)) (node (node (lf 774698310208405636) (lf 136350046027806) (lf 774698310208405636) (lf 774698310208405636)) (lf 125908377247941) (lf 139104396091621) (lf 1135014318682636312)) (node (node (lf 12416393353) (lf 123158993305676) (lf 12416393353) (lf 12416393353)) (lf 131405532717199) (lf 16980549875) (lf 1135039060579942512)) (node (node (lf 126455112851618) (lf 8781388844198808289288) (lf 126455112851618) (lf 126455112851618)) (lf 1007691) (lf 2089087) (lf 1143997876691763224))) (node (node (node (lf 7305658333200028598407) (lf 1135012667535654940) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 12416524441) (lf 134156257230956) (lf 12416524441) (lf 12416524441)) (lf 66528037642281) (lf 3195235)) (node (node (lf 79724190736521) (lf 11544100904) (lf 79724190736521) (lf 79724190736521)) (lf 13893165191) (lf 69826572574799) (lf 1597612)) (node (node (lf 1946329101) (lf 131956428636256) (lf 1946329101) (lf 1946329101)) (lf 7584096329) (lf 8523800691) (lf 113259361976348)) (node (node (lf 128105521160359) (lf 129751768203276) (lf 128105521160359) (lf 128105521160359)) (lf 6241820749) (lf 3547567) (lf 105563317338136)))) (node (node (node (node (lf 1335429) (lf 9150539907251877609496) (lf 1335429) (lf 1335429)) (node (lf 95119165653132) (lf 101166076067876) (lf 95119165653132) (lf 95119165653132)) (lf 1925349) (lf 3490079)) (node (node (lf 110512261243017) (lf 1135020364117164060) (lf 110512261243017) (lf 110512261243017)) (lf 69823350956063) (lf 9150666052579048063144) (lf 3416479)) (node (node (lf 10268876933) (lf 15033794656) (lf 10268876933) (lf 10268876933)) (lf 1663051) (lf 62129856946281) (lf 16643981379)) (node (node (lf 15101075601) (lf 9371873836529263165504) (lf 15101075601) (lf 15101075601)) (lf 1777815) (lf 1121531563521933496) (lf 16107307120))) (node (node (node (lf 1409392645) (lf 1134993975837704220) (lf 1409392645) (lf 1409392645)) (node (lf 168232929878050) (lf 127554758180906) (lf 168232929878050) (lf 168232929878050)) (lf 7047258149) (lf 3375425)) (node (node (lf 7453250302387237781643) (lf 11544018974) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1663171) (lf 15772246187) (lf 123158389719136)) (node (node (lf 1253401) (lf 123158187999296) (lf 1253401) (lf 1253401)) (lf 130306960629957) (lf 2007157) (lf 1144021520621748288)) (node (node (lf 1315106069256880132) (lf 8855365009061525962828) (lf 1315106069256880132) (lf 1315106069256880132)) (lf 15101272277) (lf 2056435) (lf 756688302966538264))) (node (node (node (lf 1006706695) (lf 14227767324) (lf 1006706695) (lf 1006706695)) (node (lf 1098979476094877844) (lf 130857453863016) (lf 1098979476094877844) (lf 1098979476094877844)) (lf 16577798375) (lf 3424599)) (node (node (lf 2080497675) (lf 7527136360068471586846) (lf 2080497675) (lf 2080497675)) (lf 8412670172896167502018) (lf 132507057627309) (lf 107215269134364)) (node (node (lf 7969822186296669536392) (lf 139651667968076) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 130855776895118) (lf 16980582645) (lf 10201727000)) (node (node (lf 1384489) (lf 107761266884616) (lf 1384489) (lf 1384489)) (lf 1810635) (lf 1720444884563640382) (lf 7379409281792660979736))) (node (node (node (lf 40134925950981) (lf 954873077803057180) (lf 40134925950981) (lf 40134925950981)) (lf 1116998273120665752) (lf 132506789404873) (lf 3178861)) (node (node (lf 79724123619464) (lf 113260972589096) (lf 79724123619464) (lf 79724123619464)) (lf 57729259986953) (lf 8523735147) (lf 12886237248)) (node (node (lf 1288063580369010710) (lf 136355548954736) (lf 1288063580369010710) (lf 1288063580369010710)) (lf 12544200349672429617172) (lf 16712130791) (lf 94568604368926)) (node (node (lf 128104447385737) (lf 8707691942095406694412) (lf 128104447385737) (lf 128104447385737)) (lf 6241755165) (lf 3195149) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 9298239960631389061144) (lf 1335431) (lf 1335431)) (node (lf 129753983254668) (lf 130852890460196) (lf 129753983254668) (lf 129753983254668)) (lf 1925351) (lf 3227941)) (node (node (lf 7379454317793297612932) (lf 1135023662652096540) (lf 7379454317793297612932) (lf 7379454317793297612932)) (lf 140200686117023) (lf 9150666052578913616040) (lf 3408255)) (node (node (lf 954846693886673028) (lf 17047060606) (lf 954846693886673028) (lf 954846693886673028)) (lf 13758980235) (lf 1657386792662171752) (lf 16912449603)) (node (node (lf 123158188507280) (lf 8855446067257749012544) (lf 123158188507280) (lf 123158188507280)) (lf 135254427353238) (lf 1121530463204868280) (lf 900825488254632000))) (node (node (node (lf 4630683653) (lf 918826688060915740) (lf 4630683653) (lf 4630683653)) (node (lf 12416606373) (lf 104465953177656) (lf 12416606373) (lf 12416606373)) (lf 15906709733) (lf 3522881)) (node (node (lf 1207006483456303114) (lf 1116987276192055326) (lf 1207006483456303114) (lf 1207006483456303114)) (lf 97926681079912863791333380) (lf 68727060930661) (lf 10200834072)) (node (node (lf 84628054252196339615170568) (lf 139650862661696) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (lf 990904631520952460) (lf 68727597867109) (lf 954875284275494988)) (node (node (lf 11342749829) (lf 9150593983432754987092) (lf 11342749829) (lf 11342749829)) (lf 15101272265) (lf 8389566573) (lf 900803493189877784))) (node (node (node (lf 10134560903) (lf 16912449564) (lf 10134560903) (lf 10134560903)) (node (lf 35737953443865) (lf 1949806) (lf 35737953443865) (lf 35737953443865)) (lf 16040911047) (lf 3375457)) (node (node (lf 113809185431691) (lf 9371810767442782191646) (lf 113809185431691) (lf 113809185431691)) (lf 8412670172895966150788) (lf 139104127393965) (lf 116561319460892)) (node (node (lf 1946378251) (lf 136353267253326) (lf 1946378251) (lf 1946378251)) (lf 6510207053) (lf 16980549861) (lf 927825095786348568)) (node (node (lf 31338833174537) (lf 107761266884616) (lf 31338833174537) (lf 31338833174537)) (lf 1663131) (lf 140204511707326) (lf 92369177608216))) (node (node (node (lf 92918464454791) (lf 1144024264971190300) (lf 92918464454791) (lf 92918464454791)) (lf 16845889707) (lf 128108608430249) (lf 3178869)) (node (node (lf 12013723795) (lf 136350717116456) (lf 12013723795) (lf 12013723795)) (lf 7047028745) (lf 132507192090831) (lf 13826023502)) (node (node (lf 10671546511) (lf 139654620758136) (lf 10671546511) (lf 10671546511)) (lf 990910679573102740) (lf 2039929) (lf 1116979578671136798)) (node (node (lf 1044928033423917192) (lf 104463134605326) (lf 1044928033423917192) (lf 1044928033423917192)) (lf 16980386013) (lf 3178773) (lf 138548666662936)))) (node (node (node (node (lf 1335443) (lf 10603446300) (lf 1335443) (lf 1335443)) (node (lf 7449436175) (lf 101166210285606) (lf 7449436175) (lf 7449436175)) (lf 1925315) (lf 3162411)) (node (node (lf 2885787659) (lf 1144037459110920220) (lf 2885787659) (lf 2885787659)) (lf 4362592313) (lf 109412288176133265261412394) (lf 3539327)) (node (node (lf 2080563219) (lf 1117009267364134996) (lf 2080563219) (lf 2080563219)) (lf 1679437) (lf 16175186156) (lf 17047249022)) (node (node (lf 352291) (lf 9372081002112122585152) (lf 352291) (lf 352291)) (lf 8120901717) (lf 8523833451) (lf 1135017066924834888))) (node (node (node (lf 13221568645) (lf 1116985074618007580) (lf 13221568645) (lf 13221568645)) (node (lf 16443138213) (lf 107764890763326) (lf 16443138213) (lf 16443138213)) (lf 16443613413) (lf 3293509)) (node (node (lf 95117487743109) (lf 113260301500446) (lf 95117487743109) (lf 95117487743109)) (lf 112713432342661) (lf 132507057873069) (lf 878307490654584856)) (node (node (lf 10268893321) (lf 136352864600136) (lf 10268893321) (lf 10268893321)) (lf 1062970472097415308) (lf 13724936103172250681444) (lf 1080980471888609364)) (node (node (lf 8412490009117514285188) (lf 9298276029010826690656) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 14564270233) (lf 139105000128732) (lf 1008889885857382424))) (node (node (node (lf 11208351879) (lf 927847081589604380) (lf 11208351879) (lf 11208351879)) (node (lf 1405189058732695592) (lf 127555697705016) (lf 1405189058732695592) (lf 1405189058732695592)) (lf 9076870068535266164902) (lf 3490145)) (node (node (lf 113810124955783) (lf 8855446048566051340318) (lf 113810124955783) (lf 113810124955783)) (lf 13893181639) (lf 9298240007368015970476) (lf 10940039198)) (node (node (lf 1302683) (lf 131955623329876) (lf 1302683) (lf 1302683)) (lf 7584096335) (lf 2023543) (lf 92368640737308)) (node (node (lf 57728185999397) (lf 134149546344456) (lf 57728185999397) (lf 57728185999397)) (lf 6510321749) (lf 3195139) (lf 900814493675225112))) (node (node (node (lf 84122371432581) (lf 1080976068271767580) (lf 84122371432581) (lf 84122371432581)) (lf 137451705548954) (lf 136904835899593) (lf 3408249)) (node (node (lf 46731190509587) (lf 9298167911833444024360) (lf 46731190509587) (lf 46731190509587)) (lf 128106595131529) (lf 140203773485263) (lf 15033172035)) (node (node (lf 12953313433) (lf 7600977398250670227520) (lf 12953313433) (lf 12953313433)) (lf 974937) (lf 13872496543863466033208) (lf 1008898685172187176)) (node (node (lf 1342130965958639626) (lf 104463537258516) (lf 1342130965958639626) (lf 1342130965958639626)) (lf 1135030266232471756) (lf 3424537) (lf 7600923333064909127704))))))
set_option maxRecDepth 524288 in
private def p21555 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x169c576891285970b2c0264b95972a169c14c8aed04de239c12c8a3c972b06a40af8299024a05ec0548205095a2a0a0a2c917172a24140a288ae974f197c330863517470a341504b9f84d6153c5acc5bd173e164251bc54d16b105160a2890f11ce244c51b8257172e1f7251bca370fba2d9e1468ba2946f0a341358a36828b0514487424d87422d9a0a2c28911ce093412a825712261b943ee83c10a9e05e45d2890d14da195c34a8693174e05141388ba913f2087c5184ba784aa2e9c5d4c5cf0abe16425d3c22513f12e961fd8b5e97472c8c5ab424d87ca0a240bc82a10c5e18d434a86610d26197c201837f0746173c271824d17432a1c483424d921613cc150862f0c6a1a5433086930cbe173c1bf8402828b0954126824b021e05140df840d087a071c284ca2303c614225cfc4c7097a2d325cac917172a24125cec25905412e561468b94973701a41854b998d2a18bc1504b9782fa1e025cac8e704b20a8431a86610cbe2d944874b8196462d92311c6730c4529ee53d816e8d1b2e043464b93875a0fc4080853917230dc45bc857e971f14bc2df4b8d82022dea5c5c115021a008a5c4c3fb0b852e1e18983da96c30f8c2cd8b60970b181c349816f17070f2c2e5464d87d219325c0c68f0cfd19362cd8563073e14e43264b7f87d6040408d8b0494f329e40b74b7d87a20f4c13e4b7b8a720dc2578c16f15e20a82326c3710c92193434786610cfe1a5c348857b0b92143c2dc4b79953619fa5bbc2b306d92dd633f857e96e72c6c33e4b718ae215cc2134b2396460a8231cc3b7080d18de31c863696df1a6c322c6730c892db6080853916092dae2d085d496d315641fd85be96cf040409a4b65874a2d8e1f2840296c3172c58e840296bf044c1bc4b5d85222c3a5adc15b00452d661fd837896af0f945884b2b8c5e18d434a86610c0e197c595816e96ab2c4408d866302de184631c861096a70f941d38b11026a2d4632d8b4f8d0617fa533c4b914cd2d362b7856b084d2d2e1fb8b498b4e16fa5a3c62f0c6a1a5433086070cbe05bc5a2c3c508052bbe57786928cf319ec33c4b4389fa0d2a5a0c5ab0b52109a59fc5a90a592cf62d682990bb52cee06e834c96730fe41bc4b3785760dd259ac6610cbd13761fe84a10a321372599c6030bf92cc653d8134965f04ac04dc2e3072d026604c800901352cb61fb85be95ef11e457b4aa1889a10dc5504b2b8702100a594c5450aa6109a593c4f509f2109a592c4030cae2c0634a86070d262c02582c3a116092c8e32f86610c692c8607d8248963f0ef42428594963b195c58dc6950d252c662d38b1787fa132c2e04b158cae29b2589c4850a412c461d38402961f13a42e64b0d85be0c2a585c68f0d19192e341864a96130e6c583c371153a29b2582c371026a2c0e324868f0bf92c06546816e95ff16b42b68afd852a175257dc6490d1e182257cc44d0ba52bde2b6846d084e16ac27a85d28a9715042a584268c1f198430746038d1e180a57ac3950b212bce32f86610d092bc63038aef8d2a18ba576c56d0ba92bae2aa8ae987661642573c3f905760dda22ec25b075a04e222dc45d08b60e5a572c4ad0a05072e0d2845d03952b8e300861295c310dc2474adf8872123a26ec43709b92b262298ac895bb11642814adb8942085256cc05d072d125e1c5838d092d2b5e226850295ab0fcc1bc463f8caa18fa569c2e300450ae6153836b05712b460cd843503552b3e28684d8959b14342474aa18a3212420e5c0650395165e0248aa08b1f163c1c685969597058c0b080229593017c0e645ef8d1217ba563c41d0a0517762ee8006958b058413e45df8bbe001a561c44309b50b5e155833305ad1896197832d07b5180634386248bcf04e42f386008b8b0f5419d45bd8b7a0f442e24ac185560b5a55fc44d092119ae226848e8c3b1a1c30e45e5881617943354abd89b22aee25184a507b52ae62508502956f129c1024ab581e208b2559c2ab0096111c16947a78556012c22382d48c3f0ecc1bd433f8d0e187a19cc33f079e0ce23cec3bf061517ce32a85f28c7b17c430bc67b0c7910c633d8616835f10c401a81ae89c312b410244df89be103c270479b8d2a181a3ccc79b0f320d8c1aa87a68f371e643ce83590f351e8e12c825b0fad1e8612e87e68f331e843d1835d0f312ac605683da955f14a421c855c955b02ac1ed4aab8ac6160c554c2a10d021a0c31944978ba60f541a54495892e103424a4a07875e0e5a17ec19d0336067c50342f985fa0be41cb4aa7895a1412552c2810b6316c42d78426954729dc0bd815d00450c3617082e303990c1e186838b060d2a861558373088a0b5a255c4ab09520f6a54fc3bf029d2a7632c8a9b8d1e192254cc15d015d18161f5836f02d2192c3418604952f180c3478658952b0edc5428a93879e101a548c3b705be2a14543830b063211342448502951f044c0a74a8d870e172a545c2df15130c4c1a64a8785be0d42542c2df06992a0e2d685d695030fd42034a7f8b4e170a284c9c9139a07644e845078a12105c2834a7d875a046c12d8173027229ee30386950bf529e62e5827b8c1e198434e427984f60f6413c4a778252056c0bd4a7588721232539c4c109a2109a538c4c309a6109a537c2a706ce0d9415b4a6d87360f7c20141ad833606b2535c0410191) (ReplayFast.packedGroup 6 0x109a31fc64f0c7e0ada620c5ad04f930fe12e84670b0930f63c08183115d30ee525836b13f930e628084ff084d30de22082d2986b054c0b74c3386da2de65bc857a986311141674c2f89120c2a54bca97080530b63428b35080530ae16f834a971b131c5c64c298ad614b2613c04505a130961eb833a84db0f04243826d0b29308e06d802298430b54220833a983f017c0e64c1d81d20d3260dc5a1183315b42e94c1787160e4c0a74c158902109a609c3c104da053a608c44715812abe1248aaf04a5303e02c81f4981b180c0b44c0b889a1412604c04505a5301e24382690b1d3016245848105a5300e14c8bfe98031554134859097ff16b42ea4bfd8c8a183204dc05d01352fee2d383da8edf14bc3b74bf98b3617225fbc3870afd2fd601f803906712fce1ea833b066a011416a4bf1960604c25f7c315084d2fb62138beb863213dc1a54be98b36158c2e44be78076024a5f2c4190ab9138605484e097c7158c2e54be189e6173a1a3c4ab068e0c725efc317066d2f762b18b6097b70c541ed4bd98c1e05ca5ebc3b9080d2f5614888b697a7046c0a9816c97a3057c0bd4a9d87be14e45368a9d06d92f3e1f2840302a6195c3cd816c979b19642014bcb8252008a5e4c563178f166c2e54bc5877a122c184c67b06112f0e189834a96eb0e8429c83e906e22c1454d838716e92f0621781ac977f04a407c4bbd88b207325d2c4ab0a092c262ac8374956b16842eb45e18bc2193a3d0caf30d2b183c34e868f89d2173a344cb4f0c860eb45d2824c8d0f0eb40808b3b160604ca341c3f3075e101a340c5a10ba519ee1c885928ceb012416945df8b362d7207ec1b9036e2b02014c02901fa01cc2ef85ea8cdb0b7c181466996a22d5a333c05500b60d32332c03b007e0dda32fc05b072d0b1e16383748cab14bc25985b88ca70f0432f465187be2c220d7c2590f4106860d08ab48337066c0d7422f834208ba116c1a1045907fe0cf81fe856f0a9c15b41ab833606aa2fcc67b0bf117d634485f48bbf1a242ef46158d1218521c4c6830711190e34186808a4f1a3c29345e38d1e178a079c68f01e519063478642893f1a5424f43cd8d2a0f32310c6950c4118b631686408bdb19542f6440b8d0e102a2eec6870bb9149e33a8526893f19b424f440b8cca102a327c669081517d6333840a879b19441e645e38ca60f321c4c64f071103ce2fa80f2800f178c00341c1833a070259bc3b107f22cda564c1a515910c360d2830c9777116455342cf85560b3a16ac2ab05a906fe0d181be839b06940e641c9834a07220e3c1a5038d07160d281c4863b0abc18e42d185560b42169c2ab05a50bae15682ea840b069c1024bb98b422bb259fc571167d2ede1db8a80976b0ef4242859297670c4c19d45e78bce198a5d7c4850b192dce5b9857e95f315cc57c4b8d897a2dc2330c2df072d197e2b6826b0b2216542a28af68bff2c4432f865b0cc21a0c34285ff123d2d661d68539167616065bc858096770eb41f88b8c923f0eb412e807108d6247a592c29114f12bce08d816e8c0f119c30345a588d6160a2d1c5a50b46109a3e4c7c90b1d24965a881309237131c48d492181a629f248fcba50271246e25e842692330fdc31c46938b0619f434a86930b9522d657985828fcb2c941c0837f14f11f8e2a7826b0b1d1f7e16f8b3a8dd30ed445a44dd8182008a0a2c4dd07ee04ec0a288e7120a2d643f184dd07ee101c1db84950fbe246c49284690dd11f7e0a284dd07ee24145ac8407076e125447387e3146e246423586e984de28ea0a2c8e7120a2d643f1814509ba0fdc2d38639080e0e341d787df0b7e170429785470aae247c3f285d304de146451d846b0dd61ba459347e58fca2dfc49047df89ba05141fb8b59080e0ebc1cc863911ce24143f185a70fbe2e3c48f47df851e2aac5c2846b0fbd1f8e12c82570fc5247e3f18b7f123d181e150862f0c661a5434186070d0205bc5d2c3870b052d6626e818b0f0127ee4fd816713c928de2338a50916311a452844dd89ba243a3f0c3b3146d13765ac88b109ba0e6c1d387e114f70fec09d44dd828a24145ac8ba502a622c4473854f0b4e245c576828909ba0ef448387dd00e2095c08d8a7b027113762d3856d0ba6163409d84dd0b792e9614788b70fb92d6648788b116b20e6c2a783c1174a24325acc8b1028a2d644824ba18a9e164251fc2b3147d2d661e0854f04d62d6448b8b998ada16425acc3e50dca1b9c5ac89110806195c34a86930c0e054c147816f02e20e1c06685cf09c6139c4858367174122c6458890e970b0a3c2b182590236272e5cc8b848bc3001c32a85e0916322c448948b787ca054c5aa48b58ab22e92270c1a709c122ce08d81349163051448288e704b20a2c5c047c98a3216f23b7c0fb06e1192616f8b42828b05141fb813b028a272c45b876f0f9222c44738259075a0fdc2d386391166101c03883af116a0fac08081310bfa1a3c3248b8f06e11dbe0c5876e93970fdc09d8bae938f27644e381d513952ebe48288e7175e09644894bb1851a245a5d7c18104de28f255bc1a7156d19ce1fb813b8b4e153c2df413182760e0409846718ce619c257ac38f15e92eb61fe84cb0b752eae2b7846d0b192e561cb858d090a0baa0a2c145172a22ba5d4c1d313992e5648285a70532057c13e827f172a)) (q (ReplayFast.packedGroup 6 0x18662b184e9051a18626a5c3b716192aae14789cb07022aaa6a4c79b163635224e5c563051e272a6a4c28f1a8f2f8c1e58af29a8b1e6c58d817107962f8a6a1c3ad04b6160a346c57b0d1a16e26a0c563126d34fe15683969a7b02ec05f802281fb03f40fd41238462048a4f0c32713c1048e09180f89a770c2c18286d788762b0236ac3e70bc51b2e36a86d70045161636686cb004515f62be837f0b0934e636f86e1004534de3c98bc90f2931fe1f38c7e987f0eb461f40ab879e02aa68fc2611a3d26964d089a493470d7c4d1480f901a203a54ec39b153930061d98c008dc71134371422b814e08aa69ac3b9173134461d78d109a67169c5b44d3184662cfa5b6c3f116d934be2cd828f0fc932ce1a8834f05ce32ca696c5730ae22d0459385d6868f0f6c055c0ab068d34ae12982490a521572694c15f0b4e0ff41ed4d278a9e16f2692c089092128ae34b8b0b0b71286e1d783f306e9282e15582af07ea0cd24ecc2ab055a106c20983b706060c14046848e938f27644e381db03c2282a1ecc3d90b8127664ec8a2b03a6286a39ac38702dd09d613a83da8e67169c2e047318e620d5c1b087328e631cd41ad873098e30aac1578c709a470aac156808b077e0c125a1c2af055a2d0a690c4cd0b7927164e289d11426074c5114c5d85560ab462e4d1f836207ea68ec12d072d346e2a783c104d62e6268cc25b1979345e0d8824a9a2b035c18d834c9a27336426c84a30ba534461f98376982b11d460a4d0f889a12a42134d0d82a633e25f0c6110d3e2f82685c3c307962d5216bc04508820b5a684c00900160392683c1a9034e0a0255bc0a7156d33fe29684268c330a8457785ce83d307a467f45ed80e617b430c498d933e13cc4c64d0588b2071a571c23704f912ee119852c80bf017c0e2449b893612ea0d0cae30341340e02c81c89a0301640e24cff80b2114c0e44cfd91f60a444544cfb977607da218c431016533e62cd87e499ef0a6c13e4cf588b20722679c29d053533c62868cd899df13142134ced82a60f940b44ceb847e0a02674c5950b2211b45944ce78152017c0724cc7878216521b9c24b06e609224d7c4f30b9926a601c80e7198d26964d489a506b626ba4d0c3651341268e1ac835d134526861af8367134126a61ab83611351336625084d8827b015c09e8cd899cb0ecc1fd854d06e9338e27d82e50695338617f843b007e0b52184c3bd0611337e21b843f0b19337602f8cc099ab00fc21d82ff05a508ae10380430195058e2d081630b8216f4152823b16f9058e51a816307f60a7461e8163197e08ac1fb83dd16d6157c5dc84cd054a09541308cd50e0128d613182a482c716842df8163054a08ec51a4cd784760a92666c2ed0919272622084450b7927164e281e103aa2722115ccd716d615c42b98cdb0aae16f4538822a938b33344e24cdb8b422da266cc03b012d335e5b585a10bae2dc425084ad19721702668c00b0036045a00ac009002a045a371c51915c108ae14e82a504c630f20b1c22b0b42058c2c0cb7d0b81058e2d085d7094208ac0b18b6b0ae615c42af85a11772335c2e085bf09ae1334297855919a633440d38a71054a095413186e30e121be438886f50d7a119c1f3858102021b3266bc22b16f933563718709116a1c42669c261054933461158278999f0f9445a4ccd83b6282245ac3a508ce22d42014c1f88b2307a665c3a5080533262448b0c998f028c0644cc58a5e2cda661c0a70191011e023804b06ed103e2078504998307342b984590bb50816069817282c709e413e8163040932fe0d481a704f130366068608997b0eb409a4cbb82be064a65cc3d107a609fa65bc45b039929de53b8cb502f62a8c1eb82e7069932d61c9812b069a32ce18d802299630f5c0bd4ae787622b9a4f1c16713c532be020804506ed32b6040807700452bf62d68afc995712242904ca98526057c13e4ca7823631b2646c2e701b60d32276c59f09da17225dfc08d19192c1e1ef8b0682b7056c5df4ca582362d4a651c25516a532861fe84d70b81327e0ad83da993b00e40644c9b899a170264cc4e70b9d2f2e0958bca992f046c40f4c95811a324e1db830a8b030e7c2c083709923054c5794c8f8ac62e4a218c4310be1323624483069917158c4bc4c89899a085a406c3a51019321e26682109663046c5988af2990b0f0c201480d873e0eb44064c8388a2113c1cb49b787be0dc2407c80f074e26da62fc43918bd32062b1879498ff0acc1b74b738b362dcc2e54c7d8ac625b263dc00b040931e608d88c6956f082c55b461b8406109a2f2c5e50c3530f661e890c98ef163c1c88553061631d66298302971b17542eb8571171a2c9c639c5570b792fce48c83f709962fcc58b4c3d920a18b461e4c7187fa132c19a4c6f85260a92636c10116a530f64228905187a1f72635c5390afd31761de8485060530f64878c5d187931a657b858e98cf114c0e64c658ac61e8614887a08c5b063c3c04007856e18b40034c638152008a630c54f0b1d317e21b85bc98bb040408d88b716a6316e14482550549316625a85e09587129c5614c5785221f9262acc390695314e01f8ac098a30abc1ed416d81a605b2627c289054931361588336989711345a04c49872a05ea623c4af015a0812622c07d010e008a621c4770906109a327c43f0942) (q (ReplayFast.packedGroup 6 0x1862725c065039139262b68c02970715b471946358c5e18d45958b1b06fe2e0a70dc4e9168d2fce2df858f0b22113c2d144cb89960fdc2e085bd17e60f5470d4e4787ee1334399463f854e18fa722c56d0bb1390e21d82d49c83133c19c40958026002c04a4bf18026002c0484301829a0c0404c4bdf8876124a085cbf11755011e04583bf07f20aec5738047060a042c56980bd17bd0416078810483a7074c5144e3f888a302271ec31906a52b866b98ae090f70f7c1f083e510f538ee1d28bce89c30a640af8bff15060e54270817a9c73144c5284e37809e009c0394e3597162b52257c29902be16b42574c49868e312266eccc119ba04ac0bd4b5f876a2d7a0b3c3ad04b615fa059c4a7094609fa017c02f02ce02ca5b7c09d0169079602c81e5012d2cb62d08b2c8ba30a34347438582e605c41c2838707920f2c1a28b6f0ba138ce2d685d284db15b41364e0582022cc22a8c28f0aa135e623f84731681154658d879b1c650b1e2a883b3058d02ae1eb80aa936f0e6c4db4d2f8736381263fc32d1af12eae1ce8c7e972b2eac5ca4cb587c634ba094c1291969321614884e91909116622c8ae496030a3c5804e3382e205cc1e58a8c9c6311cc1708302990b195c5a3c79b163617342e783cb0e6918d6147862f0c6a2d1c58d8b35190a2a32717c2550b2538b62b785949c5711cc2ca433d855e0aac19e4e2585223892714c0d312a919de33b853e9c4f1e6c707c0d31c1d38962cd89af17b21a741c08b351b8d2f664d7869d01a62f62711c2e50699342e14884e91a16173434e8e21966a183c58883c515e5387e1d98b389c3b0e9c5a84e1b888a0cd270cc291135d038600c801d055a03841a64e17823605ca70ac3a71b8d384e13282a4968b342c08d83a50ac6351c5a24e0384ce380a708c4550ae9382e23d8e0a9c1f0a2c0b94e0d85162e72705c46f084d371608d8dc4815f0c5c0574ab184b22ac26c4cd890cad35460d48d5080f701ec54f45c389ae170a704c1b114ea094a703c11b1a3138161ef836c9c07023c54f4e0189120c0a6ffc313069d0b2616483769bfb026424a89c49bf70a246694df984ba22d26fbcce31b5137d61728350952f0f9454b8cec96f32de41b84d5b86ca356a58bc5a1162d37ce08083709be3135c0618d7a8dab0c8c36a437d86f20df41d88ab29a5b34b42ea4def862632324c3c359130d375e2208ac09b47096c3f84d4984b61eca616c38b06991a4e2bf867d1bae1a121e1c5630d26160c1e18c2c8d27158c349412387fa030c26b8bb28223096c08d83a90ac63524147867d0bf62bcc2c1845d1b46182a084c1090245011e1df8111008d375e58d8b351bad2aae2338aaa9bdb040c2f04deb8376083a6f4c28b116e214a4e4c9c915812e262ac8b889bcf0a2c1504bad8b422eb26dec11b1b79379607d80b119d9378e26782169bc30a440b84ddf8ba634c45934ddd888210fc1ba468d8b36158c3464ddb95ce091459b4dd985920cda5dfc2bb066d03f6046848901fa2efa56cc06115b12d561f18b5496a30f8c5a84c6b873e31aa3d4c11b0fed1e960a986048f3f1ea43cf82b30f49375e6428be2824705840914c2198420cda6eac1fb03e6049c6334677881619da6e9c7f7051622da6e8c5fb08b91ec63d881b10f5d32be4378355110d199665780c8808f0b0c3328caf008e01326e7c49709fa0f3c1e8834b0722174a5a2c657168a29e26e6c3a51b8d2dee07d83e916f5372e06183389b93096c5984dc787c6100a6e2c28b15e12fde1c08bf69b87096c4594dc1851605c26dfc359111d36f60a9828b02dd36ee15883069b7312e444d4db784b222d26d9c2b31b652aa61478aa89b6b099c6c04db3873e0f9c1b644af895e0f6a664c08f19912aa62b189cb07022aa26d8c25911e536be22082ce9b5b0b7c69d4dab8aae151c2134c33873e30ca6a5cab31a960b4a558c4670af92aa6554857e895f16b4558827f063b12bc18e4da98b620f6a6d3c28f17912b561d78ad49b4b0edc16f830495a70ab4569432b8b720f1c1954da385de0e226a5c44104212e6e09c8461173531d616f83b718ea352a6c2c25b075a158c1478d84892f13f424b84069b4306c46444d9f84a610fc6954d9d853609fa2edc5730bb5366e1488bc89a8f1e6c58d8d469b33168464d4d9789fa0d3a6cac4130836123a6b9c40d1ae5364e20d84230aea34fa6c8c413083612326c7cc83091936360f98ac903f52e461cf8b909b1701540704d899636173a608c04b1821275e159807113ad361e4e482ce9b0b15fc33e879b16362e0c5794d8381f636060d8825280fb303c03e81fa9aff07140e3806308b535f60d181a7041d29d60fd81f308a629d26bdc1b1042d2dee1cf8b7a9af3110425284d89aef083c6bac4a709b135ce20b84d89ae3015404844df841a137a6a9c1f51aa607ea6b4cd691adf104420e84d89847035c6114d4f8ac60a446a74d6d840209fa6b5c0e100aa2c326b4c43f0ab9359e2d085c09acb0a545414c0f981e07ea22fc2e108bd358e25f84269ac3347c0d88c0f981e024a6afc43b0a45357614a82a49ab70d5c4c54d598ac625ca6abc7050e12008a6aac2df1a290c865858a9b07da0e7c29c836d06421b52558c5ad156209fa190c3210b71354e02c81cc9aa3068c1244d4f9a16172a6a6c3e116212d464598b511621) (ReplayFast.packedGroup 6 0xf9403f87f3074e0bcc1b740c190a60f9403f87f3074e0dbc158836b0f1e1c14384811b118a037416d893d175625241fe8313069e0d346468337066a115c06080bd09a2168c5ad83da85b71e3c03f87f30236231406e83870232214c543815f09c605ec144811d053225ca08ecd8916ad001e03f87f30f1e001c498811d023639b208ec3f112e60d6c49e864b136e214c1f2807f0fe60e9c1b78433056214bc3838703049a04cc034802d023a25bc2998579199609741c4865705b60b7458d80730bd213b4205411d84aa0dac3828709077a0c242c884730ad63304488400787e225cc1ad893d10a60f9403f87f3074e192c1b782b1136e14bc003824d0266346412a825700d239dc4b7400780fe1fcc4298b570cb2180c32b8b1b07ca0e9c325836f000e00b401989251cfa0f2c14f8a8c800f01fc3f9811d0cb2192c4db885307ca0e9c1b782b106d61c1c38183571292001c0588d8706710fc632589b70a5e0fc41ab894887e30dac2d083fd0b7d0dae429897106d63a22027c04f023a04ca1b5c85300fe1fcc2bf895f020225c41f883a111ea259c6e3865915360dbc5fb836b0f1d2fde2bf895f10a601fc3f98101074223d45838966973314e45834b51831e24c247ac85312e21e3c0c78e888b2f15b45ff457f8d0625c44b3859707f22e642bf89731222214c03f87f312e2259c4b783a71b8e196c5a7864307a60f441e7878f0e0a1c245fb88c5023622dc5e78b5105120334498827d197238a41188203150a24f448f88f504c216947328d7b191a34f25fbc85312e23a1c3c74b9990a60ecc2aa857f12e63a2c7444b5180fe37a43f9457f80fe1fcc429857f12622d445ea88c496a3060c3c7459798b6259c4b88b5112de165c5cc4b9b9aee085a2cbc07f0fe6043408a83a71b8e195c58d89490f1e1c14384836106ae24f44aa83b105be34545c58079191a036c1828b0d063232cc2cb82c109c611345f484271a6225ca5ccc07f0fe625c44b38b5112de316c4a483a71b8e196c5a7864317320de429785490ab60d841ab893d12aa0b7c62a88f504ba15f45fb8b9a98ab0b7c3c787050e1202345868461188615ec18c8c551ab1328e6bf8a1e9733259c1d8893d18b60d844a44b51876601fc3f9885312ce25c41d38ca3118a22dc2aa837901f62d4412a8b99052225ca651c07f0fe6214c4b389710f1e1c14384815f1d1a0ecc2aa837901f63a3c06a817b0232328c57a4e8d90a60a4c744c2851261316e62d896712e23a3474488c49d1f04545c58bcb01b205ea746c07f0fe6214c1d38313023638a45e74c5b80fe1fcc4b383a710a625c43c78dc70cae196c3cd8643169e0a1474489311222231406188b718b62efc14480fb127a334c74188f5123e25ba745c26517313a263c788531d0f0a140c189309d0b0fac6f94e838aaa387a740c039012639fe00980c89cfb0fac0808168800f0fac3018a9b02d20dbc0aa81570866001a73dcb8b06f138261fd83da996b054c65a4cc194e2349a547c3c104d6053a235c3fd09ae1cca03fc78f00fe05f4462407f9982259c4298a8f08d625cc0a98cb512e201fc1fe828f07ca1f942cc85c11b0f135c488407f88d625cc5478cc112ce0a3c4298153196a25c4374895f14da195c5a384e30aa203344888e0900fe043c0dd80bf009a361c5438e289c13214c0a98a8f1982259c2358973196a25c4374895f14da0a3c32b8b4709c6154406681090e0a1c246598e289c0709ac1e0807f021e053a660c18b0f1d2a3e49881890f1d0216042814e8b070a4461a446b8f1e05f43c7846b0316259a235c46b15fa160a2d2c1b11981160e46289310b06214c54780fb1a360a2c42983e502a625bc1d28b650cae2cac54b879b173a02c40b888f5019a1e3c04480ee8b0724c442988c507ca054c2c189710516346c4b78b650cae2cac3cd8b9d186a23d408c878f04ce380c0448e091221160e498857f850a214a235c46b12be1e3c1c683950abe15b44b7857f031224c22bfc3a510a62d9432d86430b4a160c2bf852f02260de41fd8a8f850a25c22c1c255151d11ae2b6896f074a157c1ca838d08d625c429c8dcd160e196c07d864318d609540a7878f03121694498446b8ada25bc1d285710ae6157c1c88395071a214c3c7818912622d9432d86430b4a39ec0a7825504ce160c47a846108d60c2c49e4e7b92de0e94382870901f62c1c297891114e216f22d2c08b011224f447a82590b4939e6044814e9cef2f1447a4e75987232ca739c43b0b192f361de866086d70f7c1d38bcd06d6180c0c188c519da02c408d83a716c62f3c32d80cd169e04cc738c06901dd316e0a98af318b622ca737cced1cdb060c46240e786262a2c16f833701ce0c12735c3bd061539a60af85ad053209fa733c5630b9d176e0e38d050bb5399621b84d896bb0a445ae827b1869042e12b810100e2042a492c9250805398e2978b4a9cc30a245ff40a5814a032272fc1a9034e0a0a17cc44f19060be416a83b3092935b614a81629983347c0fa8059198131ce0118acb1ad9131e2638c729cbb13dc6154c2987fa135c53f414b884e123c2d88545046630a20a0c14b02820e5a72dc29117b939661488b449caf0ff409d4b0f8b362c3a5cfc3c1173d395614c8bb89ca713346934e518ac617425eec3a517b92aae12c8aaa9c9f2f6c2134e4d84b6)))) (q (q (ReplayFast.packedGroup 6 0x1bdc0c68011031e1aaa008c2ab14360d540088021018e1b3a010c6af0e6e1e2c20f841309b5004600882ab1436008408b829d0aee1afc63b80c71b221acc36387470202119450146b380220aac50d8021022e15dc6c886b30d86046c080868714020bd450146bf8556286c2bb8737018e1cfc6c886b388ca2992357c539031e1aca088c1110de61b3437b841f08361afc6b686af0dda1334285851e8d5f1bdc37580e30d9a1bcc08886af0d7e35b463883570e621cec72c86c08d7f31c439483570e451abe36686f70d5e2c6435f46af8d5e044636685b301c605ac08846f38d9a16cc071816b0de6044672381108e13358c13d85ce8de7038c0b586cd053a1bcc63881950e621c02379c29d02d6065a366c6eb0e421c0435486cd0e1215dc008802113b2062c6c886f31a321af408b84651a2a1be2390c00706be1bda36cc11b01a638ea071c0e30db234e237acd11048a286a36cc15f17f635640c386f081c71c0469c86d901c51b6e1ba824706ed1b660c186a88d9f1cdc29c87388d970aac15683028d7f0d5c35646b582022c1a071cd390dd615dc37b80e30d6a1b2c39786d90d7e1b243678b570cae2c6c27986f48d97038c35a86c90d961d2414286da8db304941da8d928d971ad436486eb0dee1b2c32b8dcd16ca1b62365cb1b0e3e1c62364c3fb18a91ad607186eb0aee1bdc008841f0846008400e841b08260064390855d0d6a1c9c39586d90d921b2a395c56316ca195c58d85cf89e60a342e747278dee1bac07187210d6a108c2bb84130aba107c20d87270e5a1b2629c850b09e629a235ac6c902fa1ad2364c72f0e861d2436d89490d911bd62b18be90b9e0a3439640e38d9a038c2d68c510dee1be41fc83570de9038e2d68c5107ba1bac1d284030cb22a6c39080e316761c62071c6bd0532057c00e8019024a05f407147218dee0d5c1578d290de91c7e2798be8818f063c0634091876e0aac00882ad00323304182818f031a0242375cd890dd634e226dca0b09b634fa375c71f0dd61c4437b8c9907ea1c841dc82ab00220ab400c818f031a1cac1818d8706091cae63b83550d551c863758c9907ea1c7c38886f70e460d641aa872b18ba1c8264cc71117ae1baa62bc3a107d618243058a9b169e37cc62b824c97f70abc1fb8bfa8e3f1c4437583b91b121bdc0088021003a00646e48d571bd21c7c1478e010d7a19a408d855f19321a743078c350d9938060c586a89bd31c4420f841b0ada14147194dc998b61bd462e83550de537160a981709b131aa40c286eb8e021bac6c486f4953f022c54f4d8986ae1bda6c3c48b01211bae38886eb0d5135de1448c349ac7034c6f046eb8dd6395c38c46eb9ac61bac37b8e250e3d358e6b18d398022008400e80191a710a7e14f8c6c8dd7106c20f85ad183214141558d0d18ba1bdc1ad86ea9ac7060c6b186f08b0b0044010801d00320a142c24d63855e34a46acc0110042007400c8585050a1c6269fc2ab055e0fd419b416d8236054c0b64b7384ba2dca26dc0c309b5348e15582af07f20cda584c3fb05562c2268cc2ab0ab2286a68ac101140934360618e4099830aac15683b71c01031e1558011055e00741fa8a81176e0ebc6108335099e031a071c0e302f531de391818f0d59319e0088021003a00642c24c5b87722a023a2c2ab0e8633943a4473d85561d14672873c98af14bc12a8d3498ab169c628496f8aaa25ba628c15f18a12e661d28b9892df0ed44b74c5382a6315a625c2911a191cc6691873087b30f4c1ec45818b4e16025fbc4eb131d2fb62648d6296eb0ee42c64b7387ca22d41c38b52826f0e7409b8baa8c0b04043024b5b9b8e0dfc5e34b51899e147a599c1f318ce07ea488c111030a1e02088c111031a063c488411182221e040c587dc8af3096c5694111922a22bc48283f7108a2464203868302a6241c1c6839907722434489810104b604442bc8e61122d2cc658d85d0962b096c4294ad382a63712546c30b060e0afc56949118d0624424dbc1d1147525ce742807f0cef10cc33b497181f6381a4b7c11306f5259e1d58b1492bf044c7414955850a24524a4c25b07e124f6147857e926304043264911832223d614e8c3c918b0ee431c8485163e0fcc63b4853851615fa3f9c25b0afd1e3e2228c528e0f0e442b58bec8e0b15bc23685948c9f15bc2b585230c9e1482381cb33049912c627a84b08cd30064010812d1a7d192e2b68e45189617522bfc1530742381209bcb03026d15e60a98b30892f125c27e83d118310ae621d8c08806f00dc15c44ed851637221f8c10116e90eae1478b4686d70edc5498c2a82730dfc09c43098332065c0928bd085bb2f2c1cb40c1873e14e42b18b7280ff04041b7400780fe1fcc429800706d6040406040078f1e001c4b38b51000e259c3c782dd030a231216ec28b10a6054c03f87f3000e259c1b583f705ba25cc31c893d07562cc46e4825512de153c69a42dd90a601fc3f9800712ce0dac16e88c50236054c147816f0c162d3c68c867312dd0b760038967030a1e3a16dc28f116d001e1b58007018334cc4af400780fe1fcc429866900fe1fcc42980070cb62d5a003c07f0fe60e9c42983e50f1e192c1b782b1000e2554060813300d20b6c49e82df060a0ef44b78d1916ae24c432c86031cde02c40c180ef118a03345e742db90a6) (q (ReplayFast.packedGroup 6 0x25465f2895097f7132423d8522972b002473f4b778ada337c6894951909e2e543f7895112ba2ddc4b24ba187aa0f5c13e495192ba2d5c32b879b1742359427e88c102da25425d0cba112ba2514533c365000d16fe1e783d50b7d2656563851f14ce0c4c4ca4ba197422f960c7878a978b054c3d04ba1863e2e3e0b3895c96c71ca41854a678a460cd4533833a93770f441ea8336932b0c542854993899e343467085228d2b022c692437f8ac637e20b3c84f02ce0dfc3c5817d11810dfe5e28167128a0dfc4968381125a054c1f2828b165625845ce88f1171e24321bfc37f1a360e04496437f8d2a0dfc486899317420a144dd49938a9e30a234acb1913260e06142896286ff054c4c88995052213a45a3865716c60e041bf869502dd2f6625684570a15264e4ca891f13252f1e1a98010978b059c5dfc1890f152ebe0628dea8c9f193c2c74ba187ca054c14887e50b36258a571c59b178e17241118a28923f0f946254167928a059c48f8963109e0a1449644dd817a137249cc1f915c607da48fc7ef074e258c6e3865b169e190c32b879b109e2ebc4b2829519a62bfc4b088f1123e24e45d083a702362f3c0b680cd151625425d7c84f07c6166c6298ba1972a23025bcc4b718b1059e4a28b79109e1fbc1fe8b570cb6190c0b38965162e001c09d8961121a30a42978c3f11e22e3e6f8878a82cf169c4968b570cb6190c1fe8ba112c2158c5c781669743153c614890c96f32de45cac1830f152de66b689650fde213c5bbcbd5118113862708e6896eb0a4470d4b5b852a334a5a2c15f0532300c6248a829687022c5094ab3842e083c6ee8d748db72acc36d4b1d87ea2e1a587c4fb1be921ee43d840283a307440ef4b079a0a072c1a8432986520c92065cc8d0626032a492c3a71249152e0c4854a91eb0744473454b91ea152c26685bd07b2321c2d38cea8197002400980ca91eb34cc47a4ac38b4e0a0207bc0f7025907a61578ac283bb0f4c14041d1943207740f48a3d03a228a257dca1903bb27540ee8a3c95af0ab4157834b00212b161188ac4905b12b428546f98e560c0a35ec26518c108164168205111906fe63d81be8a9734cc2a5458388e2109a2a5c8f5034e13342de81831c8e35b4399820307f6160c35e8ad70b7a14bc2a5896515b6232a2a5c5bd0a5e152c2d588c08a9716f42978adb05221be45a289610a96148a56dc11b16fe1afc12a8647054a1e6c6bb4ad7899a16f435e8859103e0a445a28e5310a91af635e8ad68b0725b43f888c30a5e214408d85830c122a6c35f895c95af2b1c6d5439d87ce0e72563c51f089a148a561c2ad069a0042506c00f003e045c6a8470382a6046c3818e7c94131afc57d8c908b470f5467185a28437283410d8a08955f03741a74a978942146456b4a699906124a2a5c46d0a95299e0228e428cd710345f2448f95fe0a54247866b0ae61762532c419158d170e1fe85c2920322ac1488900824f098c130809880f7049c03d4a3b8b5a34b2509c3bf1619282e0048261036e2cca501c269011a2f12500c5ad050527be58d8b3516b527b64b48a6d12c1276607a824a939b20cc12c8854936f203c3d182570fe902161338084932f0ef42b68bae929312ac5a64675943619d456a46cd878209ac5d0450f85321b3224dc50f0935203e47487a311ed10be21781e1035920363df83650f8115062a0852c89af135c3954749834e09c467f474787f22e1a3a1c3b3072d1d061de83048e7f203c406839b07422042394c72909291cee26780c306751cde25c899686eb10ec21c83748e6b115c17547318e6a2f1a02cc1f503f601645de472f82f2065226fc50d09bd1cb60758d708e5700fc6eb472988760c12393c4a10a091c8e0de824a873b0e745bb47218ae615c45f646f78c862d3c48f46f385422bbc2e646ed9b9e0a6a192c32513dd1bae4be82b313250c9619289ec8db3140c5728ada8d9f0bb461b427787ea0fdc66c427584ee09d207ac0f5022d1b360af8c40859f0b3c6188e728d8f2c745f446b58a7236ca31ac28f0c690f0e1d283c28b570e6c35a44b18b5612c203fc3a100fd1b0e1048ac28d8315b45ba46bf87423a1218cc3191cb90c060f88300806f10cc01b41e5807a0792070c2af01c10c76056831c858f0fe416346b396860042358c01117291abe2d68dde8d5b0e7c5bc407d801201f2355c0c31bc5038607080108cd30234617458587f22efa284c3f719350b2616182bf07fd076e1fc82c883b330ec52c41d783ae142450f81d783ae27340ed8a3a83af07640eb89d083bf077c2c28a0f03b2284a0efca09143e077c511458583aa26da2bac28d161d04460d8826703e5038e54b803306dd00463758c670dee038c008811116ca195c3cd81530de213b60698dc089b7099c73c41118dd6038c0888c670022054c26d855d0aea1cb4363825b09da214c3a044ed8d8e0eb41558d1101f613b22bac0110b0a1bc22aec16b0329136e700870080231aa40c480108847166c209c29117b1004637b86eb01c6319c00886bd0db21c02063c1b1155d0046211811108261bac2bb80110d061572010c11b16b9004608887190dd6044400880210aee02444ec84130a72031c6b28bb719b21ac453386ac818f1bac071801102d615dc1db8423083615d40c6866880430aac50d86f880231bac071811118ce) (ReplayFast.packedGroup 6 0x40414684e90de60676536811d0cae19642b485670c422c6c54d85cd00fe167c153836f033a067e0cf82288de713a41468651074216cc1f58369121e1bfc37d8a8711e6095c37982a0950f153c13481b11b02276400a8a1381022cca501c96d0ff21e541f58a6d0cb22a6c03f82b10cc618dc080854f122e30a44a783611286280c47d825716a60a8408c828917a203741ac895a91eb23d43fc410f821e284a2a0c5a70ad608cc2a04a138376094a4f6c74f0ee20a7c3c64973915e0a7c48748f592da0a7c465433b89620ce419d82bd17dd1dbe0d88d170e7f1dbc124445b872e116c7254677969a164a1b7ca6d0cb22a6c1cd836e8ca31cfc46d436f8ca219dc1b74813834a068c0f946f38de618bc318859f0b3a2c6c54d89730ad21a3a39fc8130316003c409828512f20fac00387130e2e1fdc1d0828d09d2061446481530f521e845a38b5d0ad2159c323873e9027003c142897912d60e6c53686570cb22c6c54d881302fa23244b384e9000d204e1f580070e261c5c3fb828d09d21a3c2e685690ace1cfe2cf89728e1b32d43fb46c5851a232a0f5c3bf01162a7c0878dac82d313f4543400f83d605a4007818b0f2112c626a8cee84db0a144884171849e16843598d99099a131c1e7826d164e12c47194169850a1cfc00786c503d60fac1b4810912d21c3438889ed118e25d432b865902a60a2c595824f0f36180c2768171186a255c06687910232048c409894b054209540b487110e1a06f40dd8e7482d305a407d8a9f06c224fa0b4c3eb02d20d84058893f042e022c50986e3150d21ee10b8211016209c459081689027099c0d8808902222ccc0e18a71042e0844058820302d236ac6c1424f8a8e34c20fcc1f9049e2ad2405c40d08fa354a39fc00f1225021608780848d8b003c0f586bf82fa1e420f5c00f0fea1b140f5800f118e36f4142860912ea2a6c596852f0d7d1b160f5800f030a1e4220ecc030d8a1a520f5c00f0fea07ac007841c83f316b45c641eb853207ac00787f483d704040f5800f06d21cfc14e83eb0b5a057c72f8cdd12d2100c2d5865b169e202c0998c6d00d21c4412a89b703f211f451d480b8a5e0a7408c8bd1033203744ab835712962eb4358c28512e907ae0f5800f092f1fd420ec969053e231a126c3eb049a2c0c03f41eb82be0a642d6841d001e0a7466e86b103d6202c24b819901d607e40eb88f683d709bc0f5893890170a740cc8e690ca6300c403c0dd0d8b15cc55346b18532057c2d6829d001e107466e86c504de24e440386b101d6125a403c41d0532057c2d6829d001e3374362826f127239a472f86b10102201c553857317fd201e06e8bd10e2204a2362c1df03ea23da358c29d0331107614e841d0331125e24b8b3c8d031a042618b708d5f019c69e441d883a1a5614c8a82883b107406e86539806125e14c839517a10a0e14c815f0505107622683d9954e39a204ac039012a0322136c3d91a0d003e007841d002f15b41358cc704da2e0c28c86b30ca6068c0d3821111e9003e20e8017001d007e45488bb021622f200bc49700220ee45c185ad09ea13e420383d3002e341c59440178ada300c24b801107721b046988af7002e007c09686b0801f1074357800f0a9e14bc1b48b8309ea13e43598b29141a09545bf82850d89003e4cb856d06d22e0c5ff86951a6213f43598289001e09542bf82851026201c1ad880a801f003c63446af8d5e1072127c4fd0021003e0d4800f003e068c08b824e8d5f15b46018c710d2b2e0c27e80110b5a15b42a7813b098e0f4c68386ae883b21ec57c86948833106420e4af983162be2643cb4118311a5634a887b15f3346c46dc2850f251a56003887b190e0e6c1f584030ada2ffc14485ad02fa196454d86570f360f0413586cd19321654297855315f21944697869501f60ac40a78c17023230d41428367060a236a64cc26b02fa0e6c1f584030cae1e6c1e0856d0b2634c414288c902a613b414589591b8a033464d8a871931326e38c8715187211fc64cc3671281321e43d856d0d9a306a20ec41d0a09320e54587e898f703746ff487b9c9221ea544c0dd151131de28284a106710ffe1ff834690f721ec63d8c771cae22f263bcbb9051231dc72b87ea98f7317c638811b053e306c62b8dbc98370a144b5429f82360a7c45b487b98f621ea2ddc3f7183616842a78d350d8216ec1348aa098f731ec3398a670fe131ee5dc828918ee19cc53388c298ef0a740a98af30236315c0ca487b98e2317c43d8dbd02360a1462b896a98c312e428b487b863e0da41cd887b0cae1e6c6308c71850a2322630cdbd18bf0a143fb4c5d81be008a258cb71040612c248dc91b12a206545c7cc59171e2b4a4b1c4c908fa148a48dc9610fde057c62e85ad0532397c5698963156a300c27e84f509f215c40088b711236317c2914c5d95a631645c7896504b60a345c0895c971f31041c04ad3800e2b4c5c7818b0f152dae1b2816686130a641844b458b4e0fdc14c8b6b168a0e345404ad38fde258462e8ad3030a1e2a569cc5904b62b4a62ecb8f000d2b4e56988c0971f25741b28b8e92c7258c1428c5992a224b262acb1b0ae92efe0b5819092a32efc4a84c53811636b2628c4870362354a625c08f166531266618210988316cc61dce47122130c65ca8b32985f0c0c5f2c2e10a15))) (q (ReplayFast.packedGroup 6 0x30e459e400f801e1a0c13b41db86ea123208ac11503b505861f98313163a32340b084dd1bb22b2a1ecc4fd1c661c8428f4277801e09dc37483d889b7044c1da826709b5003e00f800f12c109de1ec8277001e007c48d83fb0ab229fc266801f12250f6600f86b0855f0a642d6815f1cbe1acc734850f0402080c1188233195a397c49c847d0b050ab615682af178d09de1ec827689b7136c0d880891ba90f66007801f15a61ba43584277803e1fd413b83d916ae195c3cd801f1b7a231a1ecc29d0332003c00f8ad31a660b6c13b83d9003e0a1440c43d9803e2d5c32b8b1b12ee001c2ba8974870329c45c442db9806194c34a857301ba0f6213bc969003f007c341801f0ce60e02114c56d0772337c13b401f8a9a18842a6801f001e15ac2f286bf045219dc3f080fb0dd21b14147815307ca1f942cc82db0c6a1f8408a86e907662c2467283fb0a9e0a740a285c3171230dc6ee84c30d7215045388b4d08e638bc15046c591f61fe412b8ca48cef1ba436287cb11522d5c12b8b2284531b7c14588b704d21f8408a86e907662c2467283fb0a9e1ae43ee8a7f0452130c6ee8c050ced1b7e003826907662c2436f822909811afe2b58b6b000d17962d08b691a362ee4144856b118222dc3f7456b92ba0a743748194897b09ac2aa84bc8aa32b2c0118201140115361c085550a9a007c60d8c71050a374a2a6c26b097b2bd425e4381801e0e02086c6830f15007e00f800f0a9a04343c5454d803e236a25ec555022625bc135895f151e33542c7449789fa306221ac2c707f20f6e2d88e4e86df15bc5a685b117b50b0e161837a803f061400f800f07b60dbc086817d18bd0dbe007801f07b610d4086828512aa2d5c32b8b1b097a15541d9836f1802157c24b44bd91ea2d9a086c6c902190bae23682ea886b003c00f83db050a1cf4086896a862f2ce412086aa821b15540af85a7021a0fec18b43db870205f44ae87ef16ae198c31b890d150e1bcc478419d9bba2af200fc01f001e39240ce85b30e8a2594086c5a702be341c1fd815f0b4e0f6c3f08ce5009215341d9854114fe043461b8abb1bba2d342138b2f08e6008c2c980ad04722b0a1b7c48704d2280c2c942c185820dea00fc185001e06741fe831f1caa057c2d3801f0a9a0c5e672862514fd0676724819c82cf030c06a831704022a6200fc1671371003e00f879106de062c1b7826d050a003c723873e801f1544007801f053a1fd44db8852801f15441b7826d039e06c425e828f02d6007c007829d0fea1c3c385800705362f1408d8a09142215a42b38b5d15a210d42cf85e48aa30dbc00f8185118d125e2e8800686df15ac25e8a6d0cae1e6c142801f001e0fac14e828d0fc61afc14d8497197e0424388870f0e16231c53989670aa22c0427684e309de13c4066859d0f22255c1a8836f05ce34f44f14149899a049408485a702be341c0d88723042232240bd82011b1a052401c80551b26008a35fc7c9003e1afa3e4c4bd0ad61f8c3e4828d14da196454d8603050a007c1f5870f0e161fd453985ab1cfa01fc2978c29064e252a3f1c01f12251f26142873f803e25d2391c1b110f51c3639f824a8d9b155c391456b803e25a225ec01f001e25da1e0c3bf1991043e1018210803f007c08783c1031612f446d43c1821e007c25e82850f26043c00f84bd078215ac4aa82850d9a0a3c084836912d6259c53684e30e321c5432b86510f3615444a68c35019a04641ab89591c0632ca366c4bd18e1194626786ab1a1a147424287a68ad7007c087800f033a12f62d3854f04d61b343f1813b08f21f242de83d3097a341c56b8b4c82172d3467440f58ade15ac5f6401f8ca2317c00f82550782003c07a893d078231c207ac25510a6232a00fc10f0c42043c1e0800f01ea042c00f870d18e1007e007810f078203d40858c1b18b6231400f828f18be0a142bf88f584ae23e200fc01f0f95042e47a897318b623143fc88fb129e042c4a1470d996a0b6c3fb40f5953e003c08783c111ea10044f680f50e1a1f2a07ac36905b616ac29780f5115d23d620088f4953f043c60d83b90e0a31441364973850a270a1e0c10f078225cc135854f0b4e057c3e48d0715ae2e7a539ca6d0cae2c6c1f583cb02ca17342e584ef09e2159c1b7497392e6236a501c56f18a125ce0be83c1878219cc1e0818511b51bce12b8ba28cdb12141de866c87830f04328c10f0c430a742a78e53180e05121e0c10f001e067446d8c5f06d20a144b5828d14da16ac331852f0c6e0a844aa825711f203d6243826901e90676142897881eb06c468b81fb04a6020407a410f821e19cc328410f800e067408786510a9e003c1e084e912ce22bc268cc2909830d9445e43c1922e153c6148365129d0a7e14588ca833b043c0ce86510a9e05f41b2878118521e1a087c651033a0a7c14e819704d6153c1b4890f1852043c4a383c106b2254c1b18c5312750a7e0ce817d0f1908a62a0854f07fa29fc2688a7309822d3423a8592833b08a4007819d0ff20a7c27489670f950a7e3f8819d8ca208a4007836911ea0a34274819d12e61884543829f023a22a41c3825718d91886114800f11ea1bcc0ce42298ca2003c50182290e9e067632885b307d6040414684e9033a1e32114c6510a9e08a43f887dd18520d943f54229801e194450185b307d6) (q (ReplayFast.packedGroup 6 0x195c3cd810f050a067c09282670516371406684ed0cb22a6c30183a5010a023c00f83c30e321c544ac89150112136c0d881111666291456981fb0e1a21ec03281c3046612c421b8cd91c7a3992092c48d004a188433186370516003c70688e702a6195c3cd816f023213b40cf877d11de379c142825511f21ba409188ed06c207ac475410f833e05c413380250c42195c3cd848d05163714066815302de0e1c27686590c06043c268890b0f02022409284e309fa0eac48b44d1833e099c01286210cb6190c32c8603001e0e94042808f053a06c46d080b119da03ec6da852f0af611840fd8089032d043e0b880250c42195c3cd848d05163714066815302de021404783c303d225540cf808904ce204c1c380250c42196c321800f074a06c40888b33101607ec0e184610af614bc0d88d1704662fb4087842682e3009431086630c6e1234145800f1c1a239c32b879b1b8a03340a984ed010a23bc583828511f205c4145829d053623ec1d5849b844a2882246c48d004a126c04284d1000e22bc2828df109811416042877089a30214638449b810a0a7414288c9028a001c01286210cb6190c042800f11522ac429784d0891b003c2a080250c42195c58d8085051a399c271848d0a0a158c2e3819f011e173c457829d053632fc08481b1099a085c0cb80bf01d2126c45f4541891a141404288cb02e222ba282c19f04ce009431086591536003c042808f003e232445783c30362136c4058d2b16f62302246c48d004a18843318637001e02141468b9d1151123604288cb010a0a7414288c902e20512092c35101de379460b40a981f633b2012c19f01520494012848d08c6003c0a9808f0a0a023c48745058112099c2b185c7036207cc40981fb08a613bc3808a7116663634108870900ca080c4a98351084e11f457244ef8a8e1502246c085011e0f0a012c00f011e36c40548125033e042423186e9010a054c00785630b8e023c14e829b197e1bec37f895d0e1200944a943c3853a065a0a4c05f160d02a61e1819f024a02a4047828b08c6099c374801f049e0524569878d01121c0437e890f1be206c4088894703f6114c53882110406109c62186cd087624ec1388a3e829302a4047814908c70a14047896a878702a40928285033e023c14e896b028a1ba40b8808f001e0a2c0a9801f15a60e7c47985c1000d05260b8890e824b023c4618085833e0214092828d001e0f0c12c82550c421964301865716360f945ee8be30796003c2b185c7003e17442318007172e05240be877c88c705f43c943c3851a1ac21b8c4cd14fd0c2600880dd03d10216092819f06e20f0c14e817d011e0c2400783e51806157c0af85ad0532397c0be86a9000e1e046db8e69010a1df21e1c15f0b5a0a6472f81f902fa236a1b8c19f02fa1e52092c19f02fa09b2054c08f12d9021605482030b5a0a6408481250bae300c1c68573010a3174282426d811e1e320cfc7dd001e067c2b1826d06e21884598865686e3023c0cf826d001e368c30c426d84da067c146800f033e188432b8b1b1cce138c5f1859917ba196c32187f7000e0e942b184cd17120dc423083c30af609543d1852f1b0206c44ec804119110dc6266851c84db023c3f8419f811e0a740cf850d0ff206540e0c65318061a5473488070331067e0cf808f053a15720cfcc5f033e1f540b887d0833f001c2d3815f1a0e13bc3fc41218ca6300c34a8e6901ba15cc1018504811f003c00f86830242023c0c5891b162a1b7c04786c504da0fdc0c5846b0919023e2ab800f02421b1455586df0d061e2c14787230ac6171c0a985d109d21c2434b86990d361a741368a9b0c86188c3078dc5186a033406880cf023e067c3a787870efa1e241b1808f0f09067e1f5839f063e30a4297837106da15ec08182a7085a118c23282b70c7618742ee81c1033d181e2d989111c8e001a047c08f15210fbe1f583ef1289170612c86068aaf1b1436f85a707ee1e5459685c10aae09b435286a9049e11ac3c3868118720d643c4448d8c721c82090c12103161232090c1210e7a1dc22a0c2331a2d123600781210e7a1504362848d02411cf60c0873c8d8b1b14003473d830a1d3c362873d001d1b1662086de824304840c586c50e7e1b7c00f868315a61f2c731870a8e7f061409046c58dbe0fdc3628d9904d91b1609086df030a1434362471193b23602385c3eb0e16003a383c733197e29c2277c29903f1048638886df021a0fac007812109de0404383852f165a1e52277c75b168a1d32090c25b0ff22d143e54025851e272c55482a1023e0484299853b0c5e2d1c6a284e309e213bc06680cf0bc2009424d473d9c9a001a391c7f3001d1b7e36f818b11b51b7e3918153050a1b7c14587a902de182c5a787f7001e0e7c0808dc28e470a143c9818511911c863f483630fd51c460c087708e1f310c6228a8c8e17040412d8707960a0e1c5c846df8d06007c5c746c58b6630ec47146bf8c3609fa24dcad7196510ae215849a8d730a744db46b19702003a141c5ad050510be015842e897716bc25d467798b6231203fc3eb00fd18d64a888608c432d94007401f8aee007a2f2c4f909ea13f400884268b4b09842d242f9881a0be22c1c2611ac115ae2b787068a9b0fcc1d782170422029c332454184b61f2a14fc28d053d123630c800e84ef) (ReplayFast.packedGroup 6 0xa5c2cb41118a1a0442094c1e9025115060f48a76835f095c0d741c3838615021e1c3f3078518fe1de8e3084ef0ccc13b4567895a1d2225bc29d177d04ae00789cc80db14bc2ac8708808306ec1298041041d00ee003806d011e060c09584b70ace34cc01d45678256245c25bcb570cae2c6c2b1868f1bf612da095c7910a9e1af469385bf152e0d7c1b3878918561e1201dc9510b5612d429782610196360401d812a896f0f942b18df90ef912d60808b7311f501b6003806d03061e4a036c183011e2d5c32b8b1b00da1e542748be90f2101b60368794811f060c3a7406d96ae195c58d859b09d217241c385670ad22d5c32e867106ca196c5a7865915361c2c1d382650f021a8c3c3808f02662d4c034812b0efa01b403881e30f0a145c59b84b7096a254431f807e82570a4c0d88b331b1a04aa388c05f038a04ae0958bd08e1714bc2aa87098b56254237fc39b074e1ef237ec4cf0186123237dc92f08db003c42844358766057c1fc82c706de12ec2c9846d08691a46418800f11ad02060408a0a838f071c0e8468b8d1627bc34846e7990a29b2372c99f001e229a36fc00f10b11b6e474893706fe24ca366c80d0f710a0e0d481a705051b260d38c63154519a61d8808d0cd21224186810e85870ec416142c187620b02362ce4903211afe43c835d10d51ac61c8838d16c51a9648d88948d132294007899c8d032354007882e8cbf2a041c68afc8c77003c42a4631979224ca2e0c3e90b81024e049805700b6281a311c3a1020204ca310c773001e1d7230ec8cd001e208a30cc797001e1d8a0d7c12f035e24ca165cc4d00fd031606282ca822304445fb413780e204da30ac00f103d17ae00788488ba32c7407245cf824a1ffa2e2c00f0f6517061f689448b53003c42245a1835e203a127c91b0c6907861458a7c80e700ac0f082f7049e01ca2ccc11b074e2f3a2bcc4a115b906fe2538209088606fa2aec58512a1155e2d482750ba915064d289ab13660d544da41c39342070a296c4a7034e2dc4719413d85fe00fc248813d05f11416269868089df03b464e44ed8b42328226dc09709a3015c32f44af87a21712246c3d3184911961de8e6b161a2f92231c43d157d10c61e88406885f12b460543c3875e1b6a085c1a3169a042c59482370a5905ee5e5817a87571154285401189fa004427c84f516e21d2451d416f889a10f424940b982de07ea05bcbc307162a02000c0b7000202e21c0c68318210b4e17682d2849f093c2f542f5805610c421742859a66304213bc441181109b643c80d31049093e30a8bc083d70fdc6b341b989d206e20e1c9a3134e0d8c4d641c1907e030442041b9914613ac44841b7910a0acc43b419f833e26620cbc197122906d644e8db910f9067e39b8980832f248c25c891c82df00e46074145801e23a2092c29117c2358a08ec7e703161e0a088c4e909e6262a054c5b10d7d023e07d81011c3e2542012c0090366284a00fc00f125100663f3800f803204740078025115d003e04781110b5a0a640af8e5f0c42196454d865b07ca009400c800f04b604bc00f829d024a05140fc81cf1cd2001c6238e091236040403f8689124a0ac4230846501510496012895482230094007801904b62ec4358408f811e0094487410f836207da054c069032d009601280a90222043c003800f0032096c31086630c6e0a8414481250cb22a6c32d83e50b4204bc047801f053a05bc48d81010d1201fc4928b7308c211941588069032a065e0af8cdd060e24e4475416f997e001c2ac8c2909821b240b74111804a02a40878019025e023c00f87010dfa001c09288c302de246c385852f1852251c1b1893b02220f3c13687df02e30d644a94111985239a4101824f14fe134c5b8811082df093c2d0855907f62e241c08c2909a615cc0884125803204762bc800e822309dc257410f8b420064097801f1a422da4297870b123502a601280a90c42196454d86571636196c1f28019001e096c097801f0b4e043c0038ca11a66394448d894f02021a2403f8361124a1184158894300d20c1a087c5a70032188432c8a9b0cb60f94007825b025e007c2668b8912360404344807f124a118415882f500d2043c14683071285043e00c800f04b61ac2054c0250032003c12d812f011e007c63e896d051a18642d38007099a2e2448d81010e1614bc6148371128e0f3c0548ba2819706c438840a98c5e18c458d8a9b0b9e399c5d5895309c630ac49d4085836a202a012c0250032003c097808f003e0a7423183e50c42195c331879b0c6e0a146de85ad11920a64734815f0382143c1018cdd046602a4042819881531c5438c825b025e0a7413788f90bfe2e740cc8a1f1282088470589f501d6075a042c5ad0532057c66e82ae804b0064007825b050a322c23186210cb6190c6a1846112f218641468007023a138c2904019821e067c0b8848d001e009431086570f36001c58d8e51024a099c1458dc5019a054c276810900321b94373890b0f02245c044824f01de032c59981b7037239d200cc10f003e067c0b886e915a60094246800f02a60f9431086570f360494133828b02de0e1c32d86430cb22a6c30183a5010a023c14e81b109de1dbc0d481970112044459981fb038600642308a710af6085c29780b1015236d20b8c025091a003c0a983e50c42))))) (q (q (q (ReplayFast.packedGroup 6 0x13e003804112a21b9c08b40418312001c0168041013a01b4079895114da196454d80cb1ada055c59d83670e261c5c0274157852a16b46b687f712a214e4536865b0c860e6c0078157070e15ec23085a51879055e5e780cd01a60d941b387ed19061faa065c7f90e361c7406540f3805a010404e81cf12a201b453686591536180c32b879b02a60f9400789770fea35b408d85ab1cfa2f4c03f8c6d12ea16d4019825f079a189c19185ef16dd0276003809d12a201b40798d6d12a229b432c8a9b02ae046c59d82c318d9055e14a895114da1974338865b0c860e6c35b86bb0fae1fdc2338539173215ec08180ff0267157c1c385650ac217645e784e301a2033c5bc851681e712d43fc409d80da2544536865d0ce2196c5a786570f36054c1cd83e512ee1fd447b8d6d0202046c2d58bd312ea22cc2da813306ce16dc06683cd03c624fc28b830f06862a144ab406d8312254400c88cb118e1f2c6b6810117322322020c04101e62542020c189005a2544020825504c201b400c83e518da31e4003837f115101b600c87ca808300b4020813b00321f2c036809d000d04ee00c88c8808300b44a8804101e71b9c00340418312006400388c712621f2a016c951005a04ec57f879507ca0e6c132811714da196454d80410cae1e6c0a98291123e37845a380cd09c60ab40798b9f0f2504ee0168aff12a2152c0c48e13051204ea0aacb1f090a193a09dc39b07ca100c32b879b163604ec0a988b70ff21cc43fb413b8032232c00c88c907360f94201865b169e099400c87cb16c2040414b870b0abe0e1c09988a9176a01c445d402d805a2bfc4a8811714da195c0358794822f00643b8406b96ea001a016c189005a001c4a88aff0dce29b432d8b4f0cb2180c32b879b02a60e6c3fc810102362f4c73e8133019a02c4738402d831200b2020c1a903461c32016c02d0032001c464813b07fa1302016c95107360f9420186591536006457f87cb00fe0a9c08085ab0b6a14d429e870b0cb62d3c32b8b1b04ca28342bb800f000e232c36e86e109d222bc2e68bf905120e1c2b48c6d026600b414183c902ae05541af88bf0b6e01ac24f81fd043a09e40208231022e308c4f9406b8bea1784313806b04bd0a0e1cd83e50806195c32c86030b5616d454d807f1cfa0f34191828282cb158c58d839b07ca14e45cc8be9153a166c2bd80ff089610b41e68165093a19bc300840b045a149a079c8b70e9d032e1b3804e813b25440808019118e22bc5b988a901030204065404f94da196c5a786591536180c32b879b02a60e6c08085ab02362f4c73e807f16e614cc099804f013a38dc01985e90c02177411780f285270ad429d8d2e850716ac29e8a6d0cb22a6c03f859b0c06195c1f283cd1cfa00cc05080b50be2185c53740c589aa2fd4062424b8836107c2818ad68033003c00c816702fa1e0a113c0ff1bd907e60d481a30495075e624821682cf05fc00c4131890a148a090ccc51235023e35984cf018634342918ac71afa35ec5ef82bd053228ea00fc3b30aaa1bf45a882c707f20c5c4a484ab19d10066047803b02be006409085a71a0e007c14c8e5503f210ac0eb401f8076059c04781210262394c01d8d33123600642d5852f1852007c1b08371079e003c49387df06ae24aa098c03b02ce023c09080190076089c1498df10261089e04781210076153c0ebcc290263003c1744121807610040cc813100760484724808f1cd2080c100850f046616b40af829919ba003c141801907ca0abc359826f126623a42ff89271c16077c0eb81bb01d605ea090c03b080206640478121026300ec0988167801e1e0a098c03b026200640078937001e24d45ab86571636003c318893317d21c7c11384e1125504c6047816700322d5c32d8b4f0cae00ec00782dd076615541848b1b0dde24d449b81310b360d5c49580dd161e0dbc2718aaf06a20f3c18d82e71cf50dbe2aa815f0b9217342af8289097615040548bed037611e4166844885bb2d5c32c8a9b001e24b403f82b11a1a24a41ab8361125619b44934167811e00ec00782dd0dde0c24007816705d3001c1b2892885bb006401d8b570cb62d3c32c8a9b0cae2c6c1d3800f126a24dc003892d0b3613a42d5810100fe1724297855f070e31b409982550b220ef4179892682cf0ecc2aa815f02ce387c16383f9022a10d45c5836f05d20b72270c0dd13f110d62aa83f9058e0dbc25d83da8263155437886ef125210d47418b3704aa09a407d8927026201c4474442b8a5e15642d58ad285270f9400786db000d006601d8018811f003c482803b885600ec04784cd1a420a4c66b8580811f060c04787928857023c00789151a6630f2161c25d11f1023e1498cd3011e00ec1618dcd0cb22a6c59d8951085613840c187950d1f0a4c65f85ad0a1e39a46ae8afd150608ec11c838d00220dec2648d5e89c3138448b442b85860c8614987111b9a195c58d856315c50b0e0c182931c261e420b2cdcd0cb6190c32c8b0b074a0f9429c8b990b7215ec0b2832108550a5e3858c06807700ec003416397ce2cca01dc03b02c60a5c66941638076023c3848183052e058c3478791197e39a4287820104622d5c32d86430cb22a6c1f2877d0d521e4c6fc8b730dee30fc59d855f01f61e142978ad307620b0c5978bcb0d911c26270803a8d1f) (ReplayFast.packedGroup 6 0x85c2a680b1193a25440b287d70e0622a20b2c9c51c160594381877082cb1d5c3aa83550ea50386151801d04c21df45ff838d0b5a175c2b985710722006c2ed8cbf080e03841e783d316fa32e40548237154e0d346c587291389055e0e0884282672dc45ff411f8ef61de43268776822f1e5469b80df85221dc200ec0df003a060c3c6401d84ca037c00c885701be006442a801d04c20c8406f401d81be006400e885881c71b1c5b240df803a098c06f80e304ca047a071c85101bf099406f8263003a038c4bc88c917aa045a071c0df04c6007413080cb11961f2c5ab86571636231c2b1871f01c62b8a06fc265003a098c06f80c4823f230c4b68117023625ac079c1530b3625a463e8b2481c7052445f40df903e216472d8854818b2294453882f1cb21f1200ec261052a16b457f80c50036038c0af850f01be060c66e823b047208dc00e868f0266075a071c29517fe15c42b98391071a16b42eb80c5197e2bfc13085db003a07f40c48165026603cc0ab89c511fa22b4481883f0fb6047c071415781d603b4107821703d22a9c258834d079e2aca079c241048608dc5be8378803b031457f801c81bf23f400c883e803b037c4b4401b803a004c005801b01fd037e0168854818b0a542d6825501e625440ab817f02be175c5ff81830ca6157c1ff80c5099e148c23081e30ed21d645ac87aa818b055c0af829517fe16b42eb80f30ca60ffc2af8391071a060c287826102fe08dc11c8ac519ba39a44a88255083a037c5c3821d018a08644e287d910762e4c47f4219824e086439640c595fe16b414a8d95091e031407f421d803229b432d864318d6215a10cc2c90605055e0ab81fd84c6064a0f1c951005a29b432d86430afa14e442b415781e62bfc2d6829504c2098c0b281570bae2ffc0038a37092a123c21e86e3042e03b4358415791e600b441940f3852a055c287823b047208dc0c18bff071a0dec3478e69040216b40af841d0e8e03ca0ebc9c5024e0ec46ed80f306f5055e1318261052a09540b28bff0abe055c40f88c3000e333c454415784c204cc0038a3711e620cc03388f882672bfc14a81570929045e3f887b300ce1fda081c665156503ce07982cd008a2e6a079c0c903ae11045cd40a5814a0672065c06704c635740c4815301e60a2406540f3946a019a067c91f12ed013e0168067019e16b414a84bd04c6044c1da80f3009e36d40d885a514ea156c09f8d8e81e706240168113097a040c07982950b5a176c003877d052a098c016811308ce29040ef8a2313f6081c10c8a2e82071254247840d026503ce01684bd0f21033e0338189019d032e1f28cf90f29019e0338103022e09940f180cb1aca13f43fa8dcd0cae1e6c07941e3822e09840818067003210040658165852a16b435985db17fe359465f8ac5072a0e442b985710bca064c5f681bd042e03a407686ae822f040c6ae80ca8207019c1f281031622195c3cd80f301a213f46b24103822e019c00c8401032600b40a98b55051216640668cbf04aa387407d826103d2040c2d68a3b0baa007c2ad84c9037a0b041c6837b042e0ae4291410387ca054c5aa8b110cae1e6c2cc891f0206088409dc1491451045e0a98c4f16a9040e0b6895a80cf100400c80670325033e48f879480cf054c067810304aa0f940338069022e1f74130826507ca09540348117019600b409d80e317fe157c0f187f4827716b456283b100f2020c0ab86cb01ff32fc63940678206098403387dd04aa00b41f28e1d022e03ec47380ff00e22b9c4834067820609541308265197e00b41f2813b019616b456281650bb6125407189c50482090c11b81bb04f22df410386c306fa0de419e838b071e0e642a88067019a2f3c3fa838703c722d4003416587622ffc0ab83910615055e1d8826504c2123c2068375026608e45be413b8206098413284010b32047c066849501c603bc061813b039634141a881c28277271411b822b04f1047e0168261076235fc08f4133891e2b7c160411f8b32054c5aa82211451045e1d3811b0bce2c42081c153054a033e1448295019d03ce07987dc81ff001c1b2890881e705b448540e3800e0d9c47540d1923e245a067cb550197247c3fc409d8a9234c200fc0c31afa1aac2678d0d1a46007c0d88523158e0aec5ef407b85762cdc31f8543067501b61d183a70f9d013e13181b100f6312a020c06b12ed00b6027802d12a201b41318d5d12a20104027809d01961e54536865b0c86196454d86570f36054c1cd83e50d461a9c0b2879316321e1c14982911bc21f945a38c3501a2033c2cf859d09e2047c11380e30bc1032e016804f0f210276027811680db045c5368659153602746b6806d0f2102763ca8bd50e9d013e020802d0a9625440278a6d0cb6190c04e8d5d15fa0954131855f194e1fd463587f6813b062404e804f0a96254453686591536032c3fc8b3b12f1032e53686571636366c5ea87f6813b0624027897717aa1fd2027c54b0312013c4a88019027614e42d587ca809f006446340418082013c3ca82950082013c4a8802d019629b43ca8d6d0b5a03cc32e86710cb6190c04e82630736001c35186a70f2614e45cc80fb020603fc3c081330efa031c2d2413388ce04cc2bd40f3805a01043c840cb8082045a04eca6d0cb22a6c3c887951ada01b63a78b3b0f25)) (q (ReplayFast.packedGroup 6 0x40c06f806701e5040e0278d6d014a00b42ac8c2914ce253a052c0a5009e045453d8854814b013c08a810301be021c2ac8c29000e158c05283c507c21ee43d08824822b25441ef810301be021c052c0a5103d040e0278d6d10b1019e0338b6480f7030c1fc807a81c307446808afa809f002c0c1804e81732a6c3018e7d0daa01fa048c153181a3242027c0b90016063c4b5804f15fe024407080b98206232408f80910016062405c810317aa045208fc04f02062bfc4bc411590120d9440b4103812202e406580f394ce22f2048c091018f002c0c78850812302e40058189009e2bfc048882f0f8a229c44188a1190a3532048c04f01720f8c005818f15fe062404886cc8173031c005818f12d6013c57f80c7017203860058189031e230c3f8811b12da166c5ae8006818f02e40058189009e00b457f8555166e031c067c0cf0fed031e065800706ce22ea05cc00b031e062402780b910521efc08d889d1136002c0618aff113e166c14885df08261a74444860f0626385c64680cd1516049c077820f175e06c404b40b9801602e40c480e1105e031c3e240e187c6002c05c80c303120384048c8590122207a070c7ad0f8e1f040708e2516ea1eec32b831314da1572067c97917aa2322063c8a71a16228205ccaff009d02963d980919622019e642800680bf0454648404f810e019c02f811f0016063c067804f137e23844e08c7901e5021e0c4800a80cf0214004811f054a0a2402f800b0312019c64587f71192054c45b89bd0f42270a033c00b0312021c0488067023603cc4b640939186046c079408782062f743f8405f90aa002c0c78851023e002c0048189054a0a2402f80c4809f204440c804f0fa502160c7800a80fb1a0c265400b80160214339807c810b021403e81870ee101f603e876100321e3203ec07d0325021603e8791001635b40428e47000e1d3c3b0879519022f12042c16b032501f603e818d0f1901f600587610dd200b2010c5a7171100562438c070caa146a005c79302a20084004800b077206340d8807d18a20ee403e8d530916316c0e0801480fb11d471640159aa612045cd400b801205440108d5d037606c4005808500fa1a0c00a8d2a80fb12240e1400b804206c4004808700fa0ebc1f9800b0b06076c2278453012607ca03ec021036200240528d1f00fa02e45f38d9f1af502960d880c7002b00540b14087804206c41db808700162edc1f9854d014a2aca043c021036200245db80870362031c2418cd114d62e6a043cd1f010e354c206866b13b234aa0e1c639076e2edc1f98cab0a4631d402c84a1182230ba0e0ce81186102a62d88acb004609f411a80a8837706340a8c78d02a21d840168019097a064a0b3c0cb1195054606f876102a2059c3c682890196033c5ee877a82cf334c010415196b6008208bc85517ba0a4440f40df801231ba010c77d022e061c0c687610012037c57f83b90e9e008462d86770e0a02640e383c3182225443c389d70f09037e08b87610012061c0c68d5d0e9e1dc40a880df12a20ebc1f98a811afe18e41e181d082a309743c8402180421d3a08bc151022d05962b783bd1c55045e3c68761022e064c25e802c822f045c0a8c76102ce1e3208bc78d0ec2047c0678b650cae2c6c08b40cf918e033c4ba411f8012357208ac11b0c162d3c3114103902a032c3ea40218f261e542cd800700421dc2048c8c317ba232a02fcbdd10b1002e0dd800b075e0fcc08a8102807728b4521821f13ed00761eb83d3066e083419a400980be098c004801d0076169c6b6826104aa156411d8ca9031e024202fc03b031e007401d8261001208ec1218547054611ac2a585a71ada2df45d08279158a160412587070416047c0bf805f01dd00261518008824f0d341a782e515c9002600e85bd169232e41048b7d07f616fc01d854b1ada092c0c78189030632fc2d385c304c209545628233047229c404889510496063c004811f81d6047c71181c2801305fc0e280091bae076208fc08300f203fa070c7c106ce1eda01dc26504c60074130803b07ee2d24122823b04860a8c72381871ada0fdc399846b0b4e2e8413c827d041605440708cfd023e278c4ff40e181c2341402f81cb1afe0d4c1db879881c324646fe4091812220ca01dc0e104c609840fe883300761dfa070c2a301c208ec00e82630b4e32ec13e40e1854600742d38b69003a169c0fe815f04fa08dc11c82610e22254407085bc823f207441f87af1086319441e40e182fe135c0ec409192a200b445587d9120215fa00ec091030e0072048c01d031e099404840df8afe037c3ca4091803a024434189508123047c070801d031a0984151825506d205940e08127046e2df431c80990121049e0e0801d01c2047c1b481650546095409380918ec21dc408d81d3049a02446dd41d386d2046c126879f16da1e420e0c01d037b06343a7412782ca06341518261024e2fc46c58c9d076e024454a820f042e1484101872b185d05fe4ea81d31431024665f8639012211bc23d83d316fa08cc0544165976e133c1fa8994823f00740c6816512a2038412a874f023e1d820b2c6830039047e08083a1023e22cc2fd8b1b022e1e4208fc11f0ee9038600e818d04c20a8c65f82550b5a2ffc2eb85db00360e342b985710ec203843598dcf150228ec27a8bed037a) (q (ReplayFast.packedGroup 6 0x7fa109c1550501024e2268092816b2e8c57780b483870a34060415d925e0064423413d887604f204bc2ed012d049e08b8e32817b0bc452540678a1a0d941af80671ab60d7c4bf408f8c920f5424b401f803e023c0ae80dd06262a2464687df05ca049c28180bd094212a415283f90f4e0a520aec08f003e141a047c085030a007c003808f001e00644cd8a5709c6139c63d8988811f007c003808f09c631ec0dc408f803e001c0c2808f113e070c18987df06ce21da047c085108e023c00f81a302b9070e2838a5682bb05740be800718aa195c1f183671c2a1edc6e38ccb0dfe01ec3e1415d830a2142047c185010a084c0e18856803f092c047801f0f4d023e061824b011e03bc15d825e817b02f40ae80ae811f02e404741c3801e00644cc408f81aa03640d1824b0096008c14983f90f4e111c06180dd052e0a9c04381c3011e0a1c563882c83872ed413284ad03850a4e155829307aa05e456242ab81aa03640d180230096092a153c247047e056a152cc9f0346008c0e3804b066d0a5e120823702b500b62b183a50d250096012802c809f013c016407b80f600b2054c0a900590a566e5802c803b007401642938e7600b200fc01f0059006e00d802c81ff03fc016408f811e00b2143cb5100590a0e276802c821f043c016427b86e200b20e9c1d3005903d607a802c83a3074401642658ca200b20e5c1cb0059098e5fd802c84c3258c016425f932600b2091c1230059093636c802c837706ec016424b9a1a00b2113c6ab00590896284802c8447352c016416782ce00b2110c4c50059087e261802c841b083401641b3836600b2103c20700590826104802c8407080c01641b1836200b210ec4bf0059085e10b802c843313540164215899200b2107c20f005902ee05d802c817f02fc0164201840200b2109c46b00590846449800f1321082e54d82ca8187030c01641ad8386164a015c02b0bda06b2049c4ad01e5013e049804e80f7024c03d40a9812602a2099c093026503fe04980fe83fb024c36441e9812614b2085c093021505ee049817a83c7024c64341db81260f6a0ebc0930e1d074e04983d882c3024c0b040f5812603d20e8c0930961072e0498504838f024c26e41c58126168a0e1c0931699070604985668377024c5f641b58126192a0cfc0931845065e0498daa8297024c0a54193812638d20c6c0931c1506260498d78830f024c6d44183812637da0b3c0931a7905960498d0e82c7024c60a415581262b2a0a8c093187104ee0498b28823f024c57b411781262dc208ac0931681040e04985b081fb024c55240f38126109a011c0930045038e6df888281c3233c00788248013065c0da8009001e067a06fc2ed09210346049805d15962ab401140cf9afa00b2065c2110059031e206840e818b024c0d38c628173133c01640b5851a2f22052c4cd00590286729802c81270214633800f0de1021e109802c810b0024016407f842a00b603f890f108a00644578845001e2414042802d14f6245457f80d0810b244c03f890f108a021c00c8b650cae2c6c0078905005a1f74457808519b6353c48b4085801e0214482408780fe21140078905121e006401688af0dd2021606589148103386413d838480ff16a4316890480db369c6c286990a5e2d3c4b88ad480d72604007887c80cf003c43c404f834e186a020ce3914ad009e00a8a4d0a22293a00ac5150a26294a005c86905222082004c0150016009c2a5808512d601ac03380090016384c14481830312010400a80850fe223cc07081a300da166c461815302361c0453c804f0abe24ec575807100be2542036c0091aba0054042896c80d7010400a80850012357406f806b012625b2035c015010a021c3f840678012009c0d8848700cd01060428851002b037c00580270a960024020801500d600b42aa8aeb003e07e42c78479090a25041b0835b0e7215ac4d8406b8016009c2a5801510ad019e02c8520809f009c0048154802b0024013800b0082384c14481890a96005401680cb1aba1554575858f0abe1214465806d16c1005640f80270082384c0048d5d07c60a2442c859b0d16013c64b8e2116221a7432b85cd135e1e6c271884d02e60054112813a809f002c0c487b28083002400580271aba013c2a58189019e0102027c0090016009c6ae854b010e013c03580cb010201fc0d880670d5622f41b088ba8103002c013854b0196231a03fc00b004e152c00480cb005a0f8c5ee80e30f9622a42ff825d11760ec41118ca280d7045c027406783621aac33480fc809f002c013854b02ce2162020c0df0012002c0138d5d0a960312013c00b009e00240528189004e153c0338080804f002c004804f014a060c0c4806b010a0104063824b14f611ac4a883ef1a4e1af450684d30986052c0b287f1004e237c46e836311b1009e0358101009e002405282a5051215dc2d9829d02a6324456d805f0c120a1c0488a9b0c5218ac013807f0cf217cc219853f0a4a02e42f180a10169031e6b6804e814b021402089690082021406f88c3010e01040278d6d010a31f4035800712da2f143f8406b8082031a033c0090ab207e41fd8d2719ca0ecc26982ab17e5010602780df014a00b453d808700ce35b402087f516ae195c03588c680830f94472881b1622010432b4067814a00b402785591852) (ReplayFast.packedGroup 6 0x6620e2c4ad026504d620a842109b204d20e0c4f9037506f61188022836b075451241a9864a0c9c1948a5c831314740034163817e09920a8ca550a22295a09ac1a3034e032a08fca830baa128408b40818522020207dc52302de147a072c1170ba503061de858d08be04ea04dc09b01f606a408f83b901822f5c1e883d307ea2bb460c85450aa60544072856d042e032c0538b9504e22a9c72480c914d6092422b800d04d63472072c56d047e090c2ca842f050103061dc80c1080d038e5078ba9143d030608f83d10452306204dc0c1010a026a060c55501f5026e72481a901360ee420383d11832140407d84ff0275026e0c5809b001e0ee408f8a8101820384469835911a10306007859705120ee454080fb0a5e038c060894514121ff2071c11f000d0306007859705120304648811b18ae261a060c3590ffd026e1dc8a81023e026c00387b906b21eea04dc3b9023e2a040de8b7701f614bc2b6840707a20f7460c81370182026c070882b01ca20ba04dc0c70832138c5bb856d0236026c0718211111604d41d08e0f05b2182454d836d05621d0418180ed0126021a071c0e301cb12e452a409b84da27e4074809b010e080407240c1859e292c0b180c106aa0d6443841638d7e21fa09bc85d10c60d6442f4135801e20ac43f888b0236383c0698311055d0456322834481f715b471981a90d8234d41dc811f165a2a045bb81f901f6032c2318639046e055a07dc6c1089a06a469a83b9023e2cb45408b7703f215b407d8463087a06240e081b481f70ee407d843115d903ee36081a90772047c596816315022ddc10b80a7022a11fc05880851a6a07e4682868304aa0a2413882990316101c12884ef07ba03ec09b800f000e08741128c97026a0712112c3630f6d0876007817f106d071644b886f038a20e209ac00f074204d42fe8a9b1756212209bc007026e03841b1861c826f04dc4a287fd0e06217209bc21d0236024442d8635026e20d210ec3630ff50456226856d036a04540e041f98ada07b423a84810b5a165c06581c103c5058e69a86c1035207e40f684750902078c0b181dd895a1284065416383521b040fc8481036a34d40f68b2d023e0ee40b18b3f150209c40ee41f983f21b0408f83b90b5a2bb460c8aa108c6085c06580a704e22a04535825083f31b040d48d3508fe06d4151826b0d8906a608f83b90346069c0d48bb7037a07765bb80ca837b153c59641a9834e068c08f83b90b76032c5408b76823f0ee408f81a9034e055c203411f8ada2e0c27c84f5027606f408f86c083af064464a8194835b105c20683b30359071603882ac83870ac454e413982360a3c1508af10c5e18cc1e58b1b169e04e42e540c1801e0a7406082c2837b109414b41ad83f206b2005c29f0015024e0d38092837306a429480f2821710440854011834e00420c7c3b703ad06062b8855682b306e400341319b5e30446138216821b003c4264029801e00a43b04053995e2512014c02904be171c0c2829f0ce601b408680530262166c007884d0103034c27980808263003c14e8883111e0d5415e40538b8e0ee4341806d090a04c4290821d0a16115c37c8464805300a4029810d830a1852060c2b3110d014e014800f053a01b43b286210ed61a84029876d1232186426383550ece07141124053801e06043a5825b03860432014c22f031e00a4147800f0d06062c03687b900a624643db835504be1eea029c00f0f7a03043e240298ac60a3c6a3867d1a86118412d811b0bf632f40de80690d062e14007852109c6399c34c869d0c1e0a1c70b8af305b20aa402982ef02b2324c368802910dd063e007829d0ed6062c3e1811b031e21cc48c86890b36104c113418f801e062c34186a500da220414781dd0c12184454d869f073a14bc14e8b4b031e1a220eec00f03161f0c08d828f02d60774113c25f11190816616840683bb003c1a08204837b046c1478d471ba1063e0078bc910a9055e1e881dc818308b406040b5801e212a036c0b500da01f6042878280db08bc0ab86df031e316c03e81850c2a046c05c83f501862ecc007829d00da1a24211888c80db055c0c7807d030a1854113800f025e2e140d8806d1081063e0ab8c5b00fa063c15c800f058e06f411387c50f861f1c0c28615051e369c34f8637173a1ec20dec1bd058f063c15c818b045d06f60c782b9001e1d2a0c7c18f03790ae616382c903160ae2164c2c70172055c1fa8c5b0f9a1d4440288010186158c3da8bb302a6173a163c181030a1d42161c97b001e21b20d7c5a10d7206bc40742c1926e1f9c4998c8f126906be0d78800857b21d4007897c85730fd420383bb056b02140c842af97fa0d120abc0b515020e341fa865f18060a4a05ac3f50c721a0c12587a7044d01b662d806d0c7606140ab82570169055e007875e80db316c03e8615055e0ad4147800f107e01b40ab42b58172030c1fa8bb318b6185408d859b001e2e14209888c855f12dc30a42ad93be16dc4ee42ab810a24da153c05501890a96042825f0f050a5e09d84ba852b05540c1425984b2095c3e14157801e20fc3d7825b02ad0a4e0c883bb080d0a1e08d83ad071109960d9821684bf097c6e7829f19e629120abc1571071097e0c2822f801e1d82116c00f1a9107fe1a8834f07162a4a002c33f0c0208b411780050812)))) (q (q (ReplayFast.packedGroup 6 0x30420b81e280871ee4007820c801b00f4006805b00a6010c026873505f6148a029c03d01362f642908b1305d50136006838b0316016c1c88393007a010c39a8519011a051422d81bf01de077a008c891001e09ba006c011034e062c0c2804d07722c4c28f852101ea121c1cb84d109b60034096404d8022010e0c2818b00d2069c341851f0a4212cc2538461086e02940938125007a0134127805f008614e4114404d824a00f400780290c2a0a7c44889210f8d010e036803d024a0134127805f073e0b1c1f3868d045100460218683013604940c2818b01da01a401e806d063a069c2d68c41009a018c1328261001e02540e082150ae2060400884050a5e0e5c08c805308ba0d543dd405384ca17f454d839d00a502562918217014605ba031c683031601b41db808d0106098c07781af15820c0c28c81a8809b2514070804d041a06dc04a8232809b0384007826d03c21ee2021c03d095a142c1d5818509c601b43418ac709661cac62080e3030a062c0348043080a2df41cb84d101ed010e3418bd70c72017c14f8098807b013401e804300fa03b410b404381920994341825f007a01346e7806d00860e641dc83bb024a093c6208217016202ac230807d030a03ec03182dd032208cc10282db02a61812031c5c100c503ee0ba81b9129e0ba408082b30f49018e29c856300c5010e07d840707a201f40268043007a085c17381a71b9e06140b380e3158903ee01e804d042e0a9420383cf18390326341803d009a01b416f83b71b4a34ec022821680c730cc35682b3041a04040db40598326018c7088a06808700f402680ca807b06c402c83cf007a010c67183d1009a021c291851f01f610f404984f70772042a051c1ef0a4500f6021806d00b20fcc60883cf009a0b7c1db8a851b4a0c0c02a803d03de021c39681090189010e036805907e630441e78043150a26a46d24043808601b41158059030a0f4c1e88dcf03ed010e03680430192028c02c83cf069a0e4c1c5834f09ee338c1e881a3009a148c21e80f3021610f40d88a68810b021407e4211810a084200fc085003d075e04281d6826f021409b42c1810a0b020d7c085035d038604280e080cf0214033406b810a01aa005c08500150ba6042869085bb021434042db810a1baa088c08502210b66042872e823b021408e42cf810a33da166c0851a810a6e0428724832b02140ca4295810a1bba149c085130909f6042892884f3021442f426f810a263a129c0850ffd092604288d0847302144954233810a260a106c0850ff90816042880283ff02143f341b9810a20120dbc08510b90646042886682eb02144344163810a22e2077c08504dd038e042829a80b30164055c04d0a45016603e8059040a0f5c1ea806d0c7210f45eb8dcf030a2c3c24981ef01de08ac0fb40598c7210f45eb81a3009a01b402c816f0156038c06d81630529038e02c8407077601b427d843d010a02ac0d1819102ea061a02cc51f009b021402680590a3207fc0bc86ec813301b40078029113206dc530404d80b2146402683cf06960e4467183d307a210dc13f84a7013206e45be40998976013a026c0590a320dac0ff8437080e0e2c1dd8beb009a0154075809906022f9c23881ef04a606e4124404d810a016428c840707160d2c1eb83d507762f5c036836b0d0636bc0ff8cbf04fe09f455b8209046206ec149819f009a08e456481f3028a06bc0714059810a01646e7829b0377061403e418381de01f202cc52109f6016465f81ba80b30164290818319722adc1528209059203ba0c1c521080e0e2c1c7820d030632c41a64183884a104403680ab02ea060a106c085080e0e2c212841100da016429084fb0526040c10683d7069a0b2c119827885970824164cc1f027508361a3827f156e03ba0fbc0851b3904ee4e281f70289016609d8215041a016209dc13b00f90b1e04282c70d2104ee3418185031601a42598dcf01d607fc58780cf09c6128412f80a500be03d41dc813b0b19017e042824f024a017c34882c90d01017e04282c70592219c401829100bd0b262b1853907d2166c5158bf8858f02143728869100a025608d868680b303b4341806d18ea1484163814700b20252163c68300da31d4740426b84d60492162c08b04c90b0e1b38264855f0c1c13242a9855e2a5208ac1690311020604083cb0229049631d82a8822b034c0408d63024a0f1c306838302290af60778ce7041d0ae62d68160855f0abc0758dac855f0edc16f8083060a012c02282bf058a0f3c1fb8c2b19b2085a156cbb704c90aa6042893285470c4c150cc2b04c90a760ef8144852f22c40a2428f831601f2130c265010a01b4130835512510986042826082bb0214116815c850f02140ae4281810a211a0c4c18900f909866e7892a8313392432982db053232fc0c480e9042a098407d821684e3110c26c42658bd60214493425b84ae051212cc085125d09460428934845f265c27c84f5027505160428145106508a6042898c844f087455c8dfe844b021437d41c584d6331a0cbc501032d062634a8299038a39a2013c0270311047e2d6811e831f0c540c7421d8626388a108c21110ca09743da4211801e09620fcc2ff19c23354741849480fb08bc03e417b853205ea07ec0fd04f2057c14d41d58c4a375a0ccc653183e1a5200fc195003e) (q (ReplayFast.packedGroup 6 0x5b6061816c825704ac0c24137836205140038469027a2942020c041000d00360068136833f003417a4105801a0412083c00d020d00060068000832f00344274161801a227a05ac0b502c1064e04a83af0245064608583b5024504fe1c9813f0231063e2838026807b00f4003418d881a10dc2218d0301ed062e04781188313113406f4185801a0a020c0c0cb0666083a09ec13d03f103360668006814b052405280ee82fb0034108417b89a2025a005c00d001505d604c810c82e702d40034171814a05a20b6c0b9095d020e189808282d702641a840c18182060a06ac0d5004505a6047810e82c3022c04c811882a7046436b810c810702641a6407d810601f2046c08d00f901e603c807c82930b1403e40c3818601f2074c0e900f901de03b807c81b3036403e40db81b601f206ec0dd00f9035606a807c817702ec03e40bf817e01f2076c0ed00f901d603a807c826705f403e40d781ae01f2075c0eb00f904c60af817a823f32fc08f412d997e04ca091c2ed05a9048617682d0823b0bb424a411986160992087c30304c90436182826482030aec13240e7857e0992041c08304c903362448264816b1214132408d811a0992055c47704c902a62378264814b11cc132407980f20992050c3b104c902461718264811f0b84132408b877a0992044c0b504f901ee2e281fe801f094c00787ba808f043411c40258526003c442401b8dbe0aaa00cc29b001e1b4a006c00d051e022c00d807d003200340078295044a01ec1558017024a0d5c13e8b17022204b40238c590386092a00dc01b000d006600d8007003209940078025011208e4006800f0782022c0b580e3044a0aac1f2891f0522044405081251996195c0a48d4509362d1a044c0250032099404880890117003c14380fa81130034324831b02d20334047812506320efc007816b052a089471d81190cc215c40c68b431ad5009600780248103022403e40198032022c00d800f000e0a540e9823880330204048801901f60894176800f020201f409181208123003c11c4081801e0202045c00f0555020600d8007004b00f411c400d804a006c00681950136001c01e80fb001e0aac11c807b89e6020202cc0a1000d00360ca800d0036181a006c07d032a03ec0888125001e00340d781ff07e21a0c62c400d824a006c003806d0222003c03d826504c20ea4166800d08c211f402c867d0af614bc29c867512350166092800f1636366c155400d8036001c007807b04c200f4045800d036207ec04882bd00da04c40d2803d017e09dc6048e3f0176088c28e841117b20162048c255001e1bd4160891a801b0794006408b8362043c006c0ed001a083a03dc489011a075c186810e803701ec00d8919001e08940b8800f044a0d7c11c801b024601f203dc07d00f6006c007829501160a0c59681eb04fa072c10f8359032e08e2045c01b02e6089203dc02501f6099403d801b001e0aac0a98673024a047416687a0804b01f40078185050d006e007801b03760a1a00dc07d0116009400d80fb0222003c04881ff031608941af891f04720aac2b680a50cae1e6c61a81191799029614a8a6d06ca3164023827c8123054c0078af30c221a7c2ef82ab013622dc112408b82220494012801b01f6054c007808b03fe22dc57982250c122a6c59d8c5907e618e2045c00f025e022c08e82248117009409280fb001e0d7c1d28239011603345458170804b0994012807b86ce0892012c265001e00941ae8238804b099403e800f014a006c07d81530222003c14a83f503160c4c0ff809115e63164308869f0bbe0ae4155401b81f6003c1448291055601ec00d807d04ca044404d81250b5a003c14a818b023a2b141ae823901520fd418981611bde31640e383f11842095401281ae8153003c13280a586c609f200dc11100f6003c07d82910556026c09285ad05120a541db80a9025e2b1405583f5056a039c11c816d0c12182c54d86431676029448d81450036030c04e818f0b09039e54580e7057e067a055c00f00f609f41ac8239015601f2054c07b001e047203dc00f01f608941af823900fa003c14a822506ca09f405483a507460e6c092826500f63162054c00f044a0d9413e808b019a2a2c161408b87ca100c32b879b00fa003c088891f05560d7c11c82950b3237140ff8289150614041b3836504ca09f41df808b05be35545a18def060a0afc21d80a882e7003c1af8239001e048c0b8c36504f903d607a8006807f15cc1cb4021807e27240108d330e5505be025815503a9059e183826502ce0bc417b89ce82cf0c1c13289d105e6291a0b1c79d0f4d05662918006825b0994096835b047104b608082ab025a365c07480cf03a504b6189826502430d8413e410184ca044448f83e305220d6c13c83a316c2100c1c386570f362d1c0b984e3019a37fc1b081b6812304041f58c9101221824058820a81571a0c055411190ae003c128410b877e0992026c04d031103f665f80a881f7207c007816281ef07d414e4019801e006412c40f582b2003c088406780ce05c403540c9842e10fc05140c1833e01f2055c639176e0edc01e82a8814b097461f83f10241028e10b8d75041d026616f8264812b0edc13240638c72099202fc3630541015602a803f0151014e124800f104d013624289970ada0ef46bf822f0aa6) (ReplayFast.packedGroup 6 0x47200bc017000d025e28680c881271434051408f8a1a09c2042c115000d020e2868134801b143400640298052001a040c27b000d01fe286872680131434004407d8a1a116203ac50d033901be2868e6480c31434570405d8a1a35ca02dc50d18fd01562868d6e809314346b4401d98320412005c0c300de01f4005805b003a141c2bc8a97044e004c075813a803b002c061801d00b611040dd8a810d0602dc020819319c201fa00ec00b00de030c03e8007019e018400e8151009604140408041065e0cb46ff805d1786035c0ca801307260b94107827500aa333406f80fd0092304a00ec07d00de002c06180cf0a0e299402d8013044e0d240e88579152e020c07b813b08aa06540a68143072d002e03780c300c20ce40058a9700e9002e037801d0102002c522401d803a01bc071808380fa01bc06180810a0e093406e821c810301f4037810501ba37fa00ec0c30672086403e89bb00de0184104801d01262a5c0fb808303de037c52b8451178603d2037c06f0532030c02d8219044204b2037c07d0186016c10c806f023d01f606180b900b501be03080c3000e016c047806f0412065403e8041010a020414b40858592060a03ec1950186016c0378209019e0864110811700c2025c04081e9010a01f204bc1891c6502160c18349183e06540a081f280df030c02d82190442033c030820f002626ec07280930312113403e806f03660744189805d010a0302049c01300e9023e061805b043208840678061011e083c009801d13762c7404980e4811f018406183f500b6023c13a832d0626024e03e8074811f030c067805b043208840934085846a084a03fcd090305018603f85ad00fe030c02d80610432088406780e4810705e40c1407f80c20a8c061805b01720412030c0c300b602e403083f5012a01fc19b83d706262e9403e816880ff018404a828f0186016c05c8013030201fc393850700fa2eec04d818b01ee0234077407f8186016c19680e700c202541fa8219019e020c04c80db01d604640aa844d030d0186061805b0172086403080830626026406d80dd01ae06540858149010a0464009818101ce0cbc226827501f90186061807d00c20234157801319f60602030c0c300fa001c0a2806100260ce4393806d146e0492030c0c300fa141c03080cf041e2eec09d8079029206542d68201053201fa043c1190316271c04881c880fb031c20c844d01261c9c03e833880c3030c03080e7089a31da042c10b0292043203fcac50045016e02d833880fb004c03f4075817a2942037c44d03de037a036c08b02e1018603e80e7055d017617380db0699016e009821680af1484003404d86620fcc56040418a420102025c4410876009a01fc28b01f5007e11681848027007c147803f00260a140d8804b028a04940888185044a373433186371c1a03ea025c133003d00fe0098c11097a007e01f801f050e065200fc1b1028a007c12b807a803f00fc0ca8013050a007c223804b18220b4c01f81a3036202240268111000e12e40d180570b8e295451e82091ae608dc0424057800e299c0d181610ada019c04c80dd02521d0a026c195009a006c03d8111044a2e9c70a403f80260e0200fc01f036205140be8a3c803f06c40774013803e030c025801300ae02e4043820100da01bc0d1803f00460b64562403f803e004c02b806d01b2065200fc06f0186004c02b806d009602e4043801f0406123422381a30292064408480c50266018456c8119022e02a4079852b059d007e02584470346048c1fc803f03220424089801f054e03440a7403f85b20654562817701b207f200fc24304822ce2009c0c30096068c0c18013017201b42468087007e08040ca8131003d015e00980c30096111c0d1805703220424060805b02aa123456c8221022e0eac082405b80de0424223804b0322030c0d18625010e080c062805b022e2b6202bc04b088e015c1e9815f032a064c203405780de012c0d1862500ae016c02e827f042608c406a80e280bb08040628ac5003e05e42e8405b8362012c22381a301b2017406d81f70406063c17c814a80af030c037804b088e068c02b80d900ba018402d8203022e06540c9839680b71894043405780de1894061804b010e08040628231158a143c2e882d8802703ac0478101002600fe061806f0096111c0d18149021201d409180ff004600fc1fc80ad04e9004e037808f0362030c080804b0346004c04b803f040204c41568194807f084c05781bc8027012c22381a3002601e402b805b0262048c1fc809d03b600fc0c981948203030c02584470346057c0aa848d00f2015c02d80750442048c08b8a070329023e047804b034604040aa8075020504060d8813d0346012c037808f07f20404312818e82071a0c00f4101970e0c4c3338154811f01bc02584470346048c670807902de063c075808280df0f44037806300de05b422381a30206023c2d785ad07aa04040b2834b020b03d452b41018b5a01bc22381a30206023c080810502c6007a082c149003d01be0b681370362111c02581230346040c037844f023a3a0c2aa824115d101be0d88145000e11a40d281a3020606c40a2831f13b6296c0378071018627c400085f10bf204145028241048e044c52f81ad02f906961e88237047e08f45af8e1f035e047452f4137826e))) (q (ReplayFast.packedGroup 6 0x13401d807504e60dca004c069030a02140018011051e003c00485b3000228e4006825a802301a400485b3000e020400e8a4a801301a4158800b000e16cc001808100020254004817501da02340c68092801301a4001828f0562001c0408085001e0024006c069001616cc001808100020254046810d01222cca004c069030a0ac42d980010006051400482570022278404d80610031002e03480070b66000c00080c50886023c06184a500be003419389e1001627a2006c0130b6600040018a391492002e054809b036204aa004c18500d216cc0008003012a0fb4059859b018e02dc34b869b161619c42dc80c90a5e118405c80af0cf60492001c00300d1001e03480b314a900160c28005037611b2002c05900d1000e02c82248003000408880050169000600280010006001c1208008800f00040038125036203040a240098026187c0cb4003802609040ec40018002001c27180408003001c0048111000a005455b809308521104001800d04aa005c000801b00d6286c0448539024a09ac134809b0086051400581bb00e204e4066400193ca0004523401793ca0c9c523400d801a00fa00ac20f017602fc003805d005a110416b8017003a030c0508067002a033c0438144803f0204034401981da0aba006c08100b2003402d8258800f01bc2508021018a044402e8437094e128c252800701460024092853700c2073c0f881e7054214c424c8019142e274c00f8a2680330bf400c81ab043500663098047017a0064205401f80a200aa003c007003e0a82010c05d00de129c0108437004a00240498241002627ac51889fd1496027c01b863d005d00860f6820e803f09a40124015812a023401e811880132964002c2550a5e0054002846108720444092857d0cfe1904585801f03da025c05880090966012402e8ab7048a08ec05180a102ae0ddc158806907da0caa004c005002a10e400480a3089a02b2004c005003e07b404b80bf0156032c05381f1010614bc12a8461002a04942be8685166a091411d802100122952010c439012a013c2a480d107260244011815501f1007e00a80050872027402b814508a6090c052817e800b001421f80c30081001600280210486032c04180bf0176099c11d8245004e007c0ca815b004601dc09d819900f9007e12180050042009c1228029003e00b607681668053023404a813b00520462010c243012d001600a823b048a090c2978255028a049405c857d0d0a2cd4002823b048a090c5028a1d14b6008453181a10335008600a86830091001609280b9140a287452d803501e20024531843f0092022c1b484a7020e28cc00285f6801304446e68008802b090c13485890b1600540a28d7f138900562a985550a8a090c13485890b0e07142c5802d012e00e40bd8083008201b40ee80f28007005401884a700060084525400380622adc104806508c2060c16589e9142e274c0cf800300e500c603d8a54802b00c403d842d05e200044f38207142a005423082b1055e01e4046814519ea06d2018cab7041210b4178803080030c9c0198000806327ac50c8031064e000615b863d0001016e04c80ae80430084220808a803b110402d80c30541001e00e8006815b05440034025815a001a005c00b004902a605480068147028c003409d813a001a068c00b02a500860058020812f001c005809680bf017c0034093800e002c0494067800e002c033408f800e002c0474083800e002c041400d800e002c00640cf801613ba066c00b01c101fe03f80068013002c0048006802b0054003406b801601aa03ec07d000d01d6003800b00e903266308006818f15d4003406f801601bc0034061800e002c030405d800e002c02e405b80b6001a02ac00b00aa001a024c00b0092001a062c0070016137a061c007001633c2060ca37000d02f627280068173119c00340b789d2001a059c4b9000d022e0058acf000d022600589448087002c021408586b2001a040c363000d01ee28a800680cb144c003405986ca001a02bcacd000d011e2758006807f002c13e402d80161e3a014c0651779007e005804502420b4c2228ad4802f002c3674007830a005c099801f000e04941d2806907c200a420181490cc618dc085803f173a0514066813f055e04640488cb7002602da014c01b003d005e00f801700370d8403440178016022400f8357008e007c2008195000e04940ae80dd013202140b5834d09c60f3c00d801702220204297828d0059005e3638dcc800f00a403d801f002e04cc02c811100ae01a40238361000d01a6005808880af002c02b83571c4a038202bc00b06ae0092003c149000d00a60058089003e100409781951c9201640888361011605cc01480b90232062c009803d8122073409d40299c2a198c31b808d028a1bcc00d401f8016061411281bb005200f400f809b00222f5c1e98683004a038c1aa817302b2015c05e80b30a15007e0928185044a181c088828f037603ec00f868300f6002c044800b0b82065c08d803d00d21ad43238e27008d01a629c83ad023600f402380d31c1e0784304860b00d22a6c321836d0afa0ac423082ae817b002c045806d0e56062a05cc173055d02de07b8147027502d652c85b714a902be04a810e803b143400e40ad8a1a037a003c0b5000d02a628680f481471434666409d8a1a) (q (ReplayFast.packedGroup 1 0x60008110800b0fdc00f8062800301a40c28003000a16cc0408085012a0004003805d00aa002c008805300fe0a2c004804b0126013c02280e905ae) (ReplayFast.packedGroup 0 0x80050005))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21555 : (runProg 6 (evenMask 217) (s21555,get4 s21555 0) p21555).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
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
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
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
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1650 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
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
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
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
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2523 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2529 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2530 := (m.upC 49 0 [48, 57, 33] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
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
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3033 := (m.upC 58 1 [59, 50, 42] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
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
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z4001 := (m.poolC true [7, 26] [16] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4073 := (m.poolC true [11, 26] [16] 0 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4153 := (m.poolC true [13, 35] [16] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4493 := (m.poolC true [26, 47] [16] 0 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4495 := (m.poolC true [26, 47] [32] 0 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4505 := (m.poolC true [26, 61] [16] 0 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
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
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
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
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 47, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6491 := (m.poolC false [23, 63] [46] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h22 h23 h24 h27 h64 h78 h87 h88 h90 h91 h93 h94 h104 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u23 := posOk (f:=f) (i:=23) ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mpr h23)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u26 := (R u90 Z1307 90)
  have u29 := (R u93 Z1466 93)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u41 := (R (R (R (R Z6489 u24 24) u64 64) u88 88) u128 128)
  have u105 := (R (R (R (R Z6490 u24 24) u64 64) u88 88) u128 128)
  have u47 := (R (R (R (R Z6491 u24 24) u64 64) u88 88) u128 128)
  have u111 := (R (R (R (R Z6492 u24 24) u64 64) u88 88) u128 128)
  have u80 := (R (R (R (R (R Z7342 u16 16) u24 24) u64 64) u88 88) u128 128)
  have u30 := (R (R (R (R (R Z7659 u24 24) u64 64) u88 88) u94 94) u128 128)
  have u40 := (R (R (R (R (R Z7677 u24 24) u64 64) u88 88) u104 104) u128 128)
  have good : Claims4 f s21555 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z5018,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u93 Z1076 93),Z7276,(R u93 Z1076 93),(R u93 Z1076 93)⟩,Z2435,Z3439⟩,⟨⟨Z179,(R Z5169 u78 78),Z179,Z179⟩,(R (R u93 Z1517 93) u94 94),Z2669,Z3860⟩,⟨⟨Z472,Z5411,Z472,Z472⟩,Z1883,Z2830,(R (R Z4496 u27 27) u91 91)⟩,⟨⟨(R u80 Z810 80),Z5763,(R u80 Z810 80),(R u80 Z810 80)⟩,(R u43 Z2214 43),Z3076,(R (R (R (R Z4801 u8 8) u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z5063 u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u23 Z1165 23),(R (R Z7504 u24 24) u88 88),(R u23 Z1165 23),(R u23 Z1165 23)⟩,(R u113 Z2517 113),Z3536⟩,⟨⟨(R u1 Z201 1),(R Z5188 u78 78),(R u1 Z201 1),(R u1 Z201 1)⟩,(R (R (R Z1650 u16 16) u24 24) u64 64),(R u113 Z2708 113),(R (R Z3978 u8 8) u78 78)⟩,⟨⟨(R u43 Z530 43),(R Z5498 u22 22),(R u43 Z530 43),(R u43 Z530 43)⟩,Z1949,(R (R (R Z2891 u88 88) u104 104) u128 128),Z4556⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z5789,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u43 Z2246 43),(R u109 Z3134 109),(R Z4876 u8 8)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5086 u78 78),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u90 Z1347 90),(R (R Z7662 u24 24) u88 88),(R u90 Z1347 90),(R u90 Z1347 90)⟩,(R u113 Z2554 113),Z3641⟩,⟨⟨Z286,(R (R Z5252 u27 27) u91 91),Z286,Z286⟩,Z1771,Z2768,Z4092⟩,⟨⟨(R u80 Z597 80),(R (R Z5678 u27 27) u91 91),(R u80 Z597 80),(R u80 Z597 80)⟩,Z1996,Z2973,Z4688⟩,⟨⟨(R Z960 u27 27),Z5867,(R Z960 u27 27),(R Z960 u27 27)⟩,(R u107 Z2278 107),(R (R Z3208 u94 94) u128 128),(R Z4917 u78 78)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z5151 u78 78),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u90 Z1450 90),(R (R Z7802 u64 64) u128 128),(R u90 Z1450 90),(R u90 Z1450 90)⟩,Z2628,Z3763⟩,⟨⟨(R Z347 u87 87),Z5304,(R Z347 u87 87),(R Z347 u87 87)⟩,(R u107 Z1818 107),Z2786,(R (R Z4208 u27 27) u91 91)⟩,⟨⟨(R u109 (R u93 Z663 93) 109),(R (R Z5695 u27 27) u91 91),(R u109 (R u93 Z663 93) 109),(R u109 (R u93 Z663 93) 109)⟩,(R u40 Z2060 40),(R u43 Z3002 43),(R (R (R (R Z4756 u8 8) u27 27) u78 78) u91 91)⟩,⟨⟨Z1005,(R (R Z6972 u24 24) u88 88),Z1005,Z1005⟩,(R u45 Z2331 45),Z3325,(R Z4960 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z5034,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1128,(R (R Z7399 u24 24) u88 88),Z1128,Z1128⟩,(R u49 Z2499 49),Z3462⟩,⟨⟨Z184,(R Z5173 u78 78),Z184,Z184⟩,Z1572,Z2673,Z3868⟩,⟨⟨(R u90 Z488 90),(R (R (R Z5446 u22 22) u27 27) u91 91),(R u90 Z488 90),(R u90 Z488 90)⟩,Z1887,(R Z2838 u87 87),(R (R Z4500 u27 27) u91 91)⟩,⟨⟨(R u80 Z820 80),Z5769,(R u80 Z820 80),(R u80 Z820 80)⟩,(R (R u43 (R Z2225 u41 41) 43) u47 47),Z3093,(R (R (R Z4842 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z5068 u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R (R u23 Z1170 23) u24 24),(R (R (R (R Z7511 u24 24) u64 64) u88 88) u128 128),(R (R u23 Z1170 23) u24 24),(R (R u23 Z1170 23) u24 24)⟩,Z2522,Z3601⟩,⟨⟨(R u65 Z232 65),(R (R Z5196 u27 27) u91 91),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u49 (R u1 Z1694 1) 49),(R u113 Z2718 113),(R (R (R Z4004 u8 8) u27 27) u91 91)⟩,⟨⟨(R u107 Z551 107),(R (R Z5664 u27 27) u91 91),(R u107 Z551 107),(R u107 Z551 107)⟩,(R u40 Z1959 40),(R u113 Z2928 113),Z4572⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5798,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u43 Z2250 43),(R u109 Z3143 109),(R Z4892 u8 8)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R (R Z5129 u27 27) u78 78) u91 91),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R u90 Z1354 90) u94 94),(R (R Z7670 u24 24) u88 88),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,Z2574,Z3708⟩,⟨⟨(R Z295 u78 78),(R (R Z5256 u27 27) u91 91),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1775,Z2773,Z4120⟩,⟨⟨(R u80 Z609 80),(R (R Z5683 u27 27) u91 91),(R u80 Z609 80),(R u80 Z609 80)⟩,Z2041,(R u90 Z2982 90),Z4732⟩,⟨⟨(R Z985 u87 87),(R (R Z6794 u24 24) u88 88),(R Z985 u87 87),(R Z985 u87 87)⟩,(R u45 Z2310 45),(R (R Z3232 u47 47) u64 64),(R Z4922 u22 22)⟩⟩,⟨⟨⟨Z141,(R Z5156 u78 78),Z141,Z141⟩,⟨(R u90 Z1454 90),(R (R Z7852 u64 64) u128 128),(R u90 Z1454 90),(R u90 Z1454 90)⟩,Z2647,Z3773⟩,⟨⟨(R u80 Z381 80),(R (R Z5353 u27 27) u91 91),(R u80 Z381 80),(R u80 Z381 80)⟩,(R u107 Z1830 107),(R u23 Z2796 23),(R Z4334 u22 22)⟩,⟨⟨(R Z693 u16 16),(R (R Z5699 u27 27) u91 91),(R Z693 u16 16),(R Z693 u16 16)⟩,Z2155,(R u43 Z3016 43),(R (R Z4763 u8 8) u78 78)⟩,⟨⟨Z1025,(R (R Z6979 u24 24) u88 88),Z1025,Z1025⟩,(R u45 Z2335 45),Z3351,(R (R Z4993 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z5048,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R (R Z1143 u88 88) u94 94),(R (R Z7426 u24 24) u88 88),(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,(R u113 Z2508 113),Z3467⟩,⟨⟨Z188,(R Z5177 u78 78),Z188,Z188⟩,(R u23 Z1592 23),Z2677,Z3878⟩,⟨⟨Z500,(R (R (R Z5450 u22 22) u27 27) u91 91),Z500,Z500⟩,(R u45 Z1892 45),(R u40 Z2843 40),(R (R Z4504 u27 27) u91 91)⟩,⟨⟨(R u80 (R Z824 u78 78) 80),Z5775,(R u80 (R Z824 u78 78) 80),(R u80 (R Z824 u78 78) 80)⟩,(R u107 Z2238 107),(R Z3101 u128 128),(R (R (R Z4846 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z5072 u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u93 (R u90 Z1286 90) 93),(R (R (R (R Z7577 u24 24) u64 64) u88 88) u128 128),(R u93 (R u90 Z1286 90) 93),(R u93 (R u90 Z1286 90) 93)⟩,(R u49 Z2529 49),Z3615⟩,⟨⟨Z247,(R Z5212 u22 22),Z247,Z247⟩,Z1731,Z2731,(R Z4036 u8 8)⟩,⟨⟨(R Z586 u16 16),(R (R Z5668 u27 27) u91 91),(R Z586 u16 16),(R Z586 u16 16)⟩,Z1987,Z2947,Z4592⟩,⟨⟨(R u90 Z920 90),Z5821,(R u90 Z920 90),(R u90 Z920 90)⟩,(R u107 Z2270 107),(R u109 (R u93 Z3151 93) 109),(R (R Z4906 u22 22) u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z5133 u27 27) u78 78) u91 91),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R (R u90 Z1358 90) u94 94),(R (R (R (R Z7681 u24 24) u64 64) u88 88) u128 128),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,(R u113 Z2604 113),Z3733⟩,⟨⟨(R u23 Z317 23),Z5270,(R u23 Z317 23),(R u23 Z317 23)⟩,Z1779,Z2777,(R Z4153 u78 78)⟩,⟨⟨Z618,(R (R Z5687 u27 27) u91 91),Z618,Z618⟩,(R (R Z2047 u104 104) u111 111),Z2986,(R Z4741 u8 8)⟩,⟨⟨Z991,(R (R Z6824 u24 24) u88 88),Z991,Z991⟩,(R u109 Z2316 109),(R Z3237 u47 47),Z4933⟩⟩,⟨⟨⟨Z161,(R Z5161 u78 78),Z161,Z161⟩,(R u93 Z1503 93),Z2661,Z3829⟩,⟨⟨(R u1 Z414 1),(R (R Z5357 u27 27) u91 91),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u40 Z1849 40),(R u23 Z2805 23),(R (R Z4476 u27 27) u91 91)⟩,⟨⟨(R (R Z748 u16 16) u47 47),(R (R Z5703 u27 27) u91 91),(R (R Z748 u16 16) u47 47),(R (R Z748 u16 16) u47 47)⟩,(R Z2178 u41 41),(R u107 Z3037 107),(R (R (R Z4772 u8 8) u27 27) u91 91)⟩,⟨⟨Z1035,(R (R Z7030 u64 64) u128 128),Z1035,Z1035⟩,(R u45 Z2339 45),Z3375,(R (R Z4997 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z5054,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u23 Z1159 23),(R (R (R (R Z7433 u24 24) u64 64) u88 88) u128 128),(R u23 Z1159 23),(R u23 Z1159 23)⟩,(R u113 Z2512 113),Z3495⟩,⟨⟨Z192,(R Z5182 u78 78),Z192,Z192⟩,(R u93 Z1614 93),Z2681,Z3883⟩,⟨⟨Z512,(R Z5477 u22 22),Z512,Z512⟩,(R u109 Z1930 109),Z2867,(R (R Z4508 u27 27) u91 91)⟩,⟨⟨(R u80 (R Z829 u78 78) 80),Z5781,(R u80 (R Z829 u78 78) 80),(R u80 (R Z829 u78 78) 80)⟩,Z2242,Z3105,(R Z4868 u8 8)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5082 u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u90 Z1336 90),(R (R Z7645 u24 24) u88 88),(R u90 Z1336 90),(R u90 Z1336 90)⟩,(R u113 Z2550 113),Z3620⟩,⟨⟨(R (R Z273 u8 8) u22 22),(R (R Z5248 u27 27) u91 91),(R (R Z273 u8 8) u22 22),(R (R Z273 u8 8) u22 22)⟩,Z1755,Z2748,(R (R Z4074 u27 27) u91 91)⟩,⟨⟨(R Z590 u16 16),(R (R Z5674 u27 27) u91 91),(R Z590 u16 16),(R Z590 u16 16)⟩,(R Z1992 u104 104),Z2958,Z4644⟩,⟨⟨(R u90 Z924 90),Z5856,(R u90 Z924 90),(R u90 Z924 90)⟩,(R u107 Z2274 107),(R Z3179 u64 64),(R Z4913 u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R (R Z5137 u27 27) u78 78) u91 91),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1431,(R (R (R (R Z7687 u24 24) u64 64) u88 88) u128 128),Z1431,Z1431⟩,(R u113 Z2614 113),Z3759⟩,⟨⟨Z331,Z5280,Z331,Z331⟩,Z1784,Z2781,(R Z4184 u78 78)⟩,⟨⟨(R u45 Z633 45),(R (R Z5691 u27 27) u91 91),(R u45 Z633 45),(R u45 Z633 45)⟩,(R u40 Z2052 40),(R u90 Z2991 90),(R Z4746 u8 8)⟩,⟨⟨Z998,Z6875,Z998,Z998⟩,(R u109 Z2327 109),(R (R Z3262 u111 111) u128 128),Z4947⟩⟩,⟨⟨⟨Z174,(R Z5165 u78 78),Z174,Z174⟩,(R (R u93 Z1513 93) u94 94),Z2665,Z3845⟩,⟨⟨(R Z455 u105 105),(R (R Z5361 u27 27) u91 91),(R Z455 u105 105),(R Z455 u105 105)⟩,Z1866,Z2818,(R (R Z4492 u27 27) u91 91)⟩,⟨⟨(R u80 Z758 80),(R (R Z5707 u27 27) u91 91),(R u80 Z758 80),(R u80 Z758 80)⟩,(R Z2204 u105 105),Z3056,(R Z4782 u8 8)⟩,⟨⟨(R Z1040 u88 88),(R (R (R (R Z7117 u24 24) u64 64) u88 88) u128 128),(R Z1040 u88 88),(R Z1040 u88 88)⟩,(R u109 Z2360 109),Z3415,(R (R Z5001 u27 27) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z5019,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u93 Z1077 93),Z7285,(R u93 Z1077 93),(R u93 Z1077 93)⟩,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3452⟩,⟨⟨Z180,(R Z5170 u78 78),Z180,Z180⟩,(R u93 Z1518 93),Z2670,Z3861⟩,⟨⟨Z477,Z5415,Z477,Z477⟩,(R Z1884 u104 104),(R Z2835 u87 87),(R (R Z4497 u27 27) u91 91)⟩,⟨⟨(R u80 Z811 80),Z5766,(R u80 Z811 80),(R u80 Z811 80)⟩,(R u43 Z2222 43),(R Z3077 u64 64),(R (R (R Z4839 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z5064 u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u23 Z1166 23),(R (R Z7507 u24 24) u88 88),(R u23 Z1166 23),(R u23 Z1166 23)⟩,(R u113 Z2518 113),Z3540⟩,⟨⟨(R u65 Z221 65),(R Z5189 u78 78),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u80 Z1657 80),(R u113 Z2712 113),(R (R (R Z4001 u8 8) u27 27) u91 91)⟩,⟨⟨(R u107 Z542 107),(R Z5499 u22 22),(R u107 Z542 107),(R u107 Z542 107)⟩,Z1950,(R (R (R Z2892 u88 88) u104 104) u128 128),Z4560⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z5791,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u43 Z2247 43),(R u109 Z3137 109),(R Z4879 u8 8)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5087 u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u90 Z1348 90),(R (R Z7664 u24 24) u88 88),(R u90 Z1348 90),(R u90 Z1348 90)⟩,(R u113 Z2555 113),Z3672⟩,⟨⟨Z289,(R (R Z5253 u27 27) u91 91),Z289,Z289⟩,Z1772,Z2769,Z4108⟩,⟨⟨Z599,(R (R Z5679 u27 27) u91 91),Z599,Z599⟩,Z2012,Z2975,Z4692⟩,⟨⟨Z972,Z5868,Z972,Z972⟩,(R u45 Z2300 45),(R Z3209 u94 94),(R Z4918 u78 78)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z5153 u78 78),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u90 Z1451 90),(R (R Z7845 u64 64) u128 128),(R u90 Z1451 90),(R u90 Z1451 90)⟩,Z2633,Z3764⟩,⟨⟨(R Z349 u87 87),Z5309,(R Z349 u87 87),(R Z349 u87 87)⟩,(R u107 Z1819 107),Z2787,(R (R Z4268 u27 27) u91 91)⟩,⟨⟨(R u109 (R u93 Z664 93) 109),(R (R Z5696 u27 27) u91 91),(R u109 (R u93 Z664 93) 109),(R u109 (R u93 Z664 93) 109)⟩,(R u40 Z2061 40),(R u43 Z3005 43),(R (R Z4759 u8 8) u78 78)⟩,⟨⟨Z1009,(R (R Z6974 u24 24) u88 88),Z1009,Z1009⟩,(R u45 Z2332 45),Z3327,(R Z4963 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z5040,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1131,Z7408,Z1131,Z1131⟩,(R u49 Z2505 49),Z3463⟩,⟨⟨Z185,(R Z5174 u78 78),Z185,Z185⟩,(R u23 Z1580 23),Z2674,Z3873⟩,⟨⟨Z489,(R (R (R Z5447 u22 22) u27 27) u91 91),Z489,Z489⟩,(R Z1888 u104 104),(R Z2839 u87 87),(R (R Z4501 u27 27) u91 91)⟩,⟨⟨(R u80 Z821 80),Z5770,(R u80 Z821 80),(R u80 Z821 80)⟩,(R u107 Z2228 107),Z3094,(R (R (R Z4843 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5069 u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1254,Z7558,Z1254,Z1254⟩,(R u49 Z2523 49),Z3603⟩,⟨⟨(R u65 Z233 65),Z5203,(R u65 Z233 65),(R u65 Z233 65)⟩,(R u113 (R u65 Z1714 65) 113),(R u113 Z2719 113),(R Z4016 u8 8)⟩,⟨⟨(R u107 Z556 107),(R (R Z5665 u27 27) u91 91),(R u107 Z556 107),(R u107 Z556 107)⟩,Z1968,(R u113 Z2934 113),Z4576⟩,⟨⟨(R (R Z905 u22 22) u26 26),Z5807,(R (R Z905 u22 22) u26 26),(R (R Z905 u22 22) u26 26)⟩,(R u43 Z2251 43),(R u109 Z3145 109),(R Z4896 u8 8)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R (R Z5130 u27 27) u78 78) u91 91),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R (R u90 Z1355 90) u94 94),(R (R (R (R Z7672 u24 24) u64 64) u88 88) u128 128),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,(R u49 Z2576 49),Z3710⟩,⟨⟨(R Z298 u78 78),(R (R Z5257 u27 27) u91 91),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1776,Z2774,(R (R (R Z4142 u27 27) u78 78) u91 91)⟩,⟨⟨(R u80 Z610 80),(R (R Z5684 u27 27) u91 91),(R u80 Z610 80),(R u80 Z610 80)⟩,(R (R Z2043 u104 104) u111 111),Z2983,(R (R Z4733 u8 8) u78 78)⟩,⟨⟨(R Z986 u91 91),Z6803,(R Z986 u91 91),(R Z986 u91 91)⟩,(R u45 Z2311 45),(R (R Z3234 u47 47) u64 64),(R (R Z4925 u27 27) u91 91)⟩⟩,⟨⟨⟨Z149,(R Z5157 u78 78),Z149,Z149⟩,(R u90 Z1455 90),Z2648,Z3774⟩,⟨⟨(R u80 Z384 80),(R (R Z5354 u27 27) u91 91),(R u80 Z384 80),(R u80 Z384 80)⟩,Z1833,(R u23 Z2797 23),(R Z4336 u22 22)⟩,⟨⟨Z724,(R (R Z5700 u27 27) u91 91),Z724,Z724⟩,Z2175,(R u107 Z3028 107),(R (R Z4765 u8 8) u78 78)⟩,⟨⟨Z1029,(R (R (R (R Z6981 u24 24) u64 64) u88 88) u128 128),Z1029,Z1029⟩,(R u45 Z2336 45),Z3352,(R (R Z4994 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5049,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R (R Z1145 u88 88) u94 94),(R (R Z7429 u24 24) u88 88),(R (R Z1145 u88 88) u94 94),(R (R Z1145 u88 88) u94 94)⟩,(R u113 Z2509 113),Z3488⟩,⟨⟨Z189,(R Z5179 u78 78),Z189,Z189⟩,(R u93 Z1601 93),Z2678,Z3880⟩,⟨⟨(R u90 Z501 90),(R (R (R Z5451 u22 22) u27 27) u91 91),(R u90 Z501 90),(R u90 Z501 90)⟩,(R u109 Z1918 109),(R u40 Z2846 40),(R (R Z4505 u27 27) u91 91)⟩,⟨⟨(R u80 (R Z825 u78 78) 80),Z5777,(R u80 (R Z825 u78 78) 80),(R u80 (R Z825 u78 78) 80)⟩,(R u107 Z2239 107),Z3102,(R (R (R Z4847 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5076 u27 27) u78 78) u91 91),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u93 (R u90 Z1287 90) 93),(R (R Z7626 u64 64) u128 128),(R u93 (R u90 Z1287 90) 93),(R u93 (R u90 Z1287 90) 93)⟩,(R u49 Z2530 49),Z3616⟩,⟨⟨(R (R Z268 u8 8) u22 22),(R Z5213 u22 22),(R (R Z268 u8 8) u22 22),(R (R Z268 u8 8) u22 22)⟩,Z1742,Z2734,(R Z4044 u8 8)⟩,⟨⟨(R Z587 u16 16),(R (R Z5669 u27 27) u91 91),(R Z587 u16 16),(R Z587 u16 16)⟩,Z1988,Z2949,Z4596⟩,⟨⟨Z921,Z5828,Z921,Z921⟩,(R u107 Z2271 107),Z3158,(R (R (R Z4909 u27 27) u78 78) u91 91)⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R (R Z5134 u27 27) u78 78) u91 91),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R u90 Z1359 90) u94 94),(R (R Z7682 u24 24) u88 88),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,(R u113 Z2605 113),Z3735⟩,⟨⟨(R u23 Z320 23),Z5273,(R u23 Z320 23),(R u23 Z320 23)⟩,Z1780,Z2778,(R Z4163 u78 78)⟩,⟨⟨(R u45 Z622 45),(R (R Z5688 u27 27) u91 91),(R u45 Z622 45),(R u45 Z622 45)⟩,(R Z2048 u111 111),(R u90 Z2987 90),(R Z4742 u8 8)⟩,⟨⟨Z992,(R (R Z6826 u24 24) u88 88),Z992,Z992⟩,(R u109 Z2317 109),(R (R Z3258 u111 111) u128 128),Z4934⟩⟩,⟨⟨⟨(R Z164 u8 8),(R Z5162 u78 78),(R Z164 u8 8),(R Z164 u8 8)⟩,(R u93 Z1504 93),Z2662,Z3830⟩,⟨⟨(R Z429 u41 41),(R (R Z5358 u27 27) u91 91),(R Z429 u41 41),(R Z429 u41 41)⟩,(R u40 Z1850 40),(R u23 Z2807 23),(R (R Z4480 u27 27) u91 91)⟩,⟨⟨(R (R Z749 u16 16) u47 47),(R (R Z5704 u27 27) u91 91),(R (R Z749 u16 16) u47 47),(R (R Z749 u16 16) u47 47)⟩,Z2201,(R u107 Z3042 107),(R Z4774 u8 8)⟩,⟨⟨(R Z1036 u88 88),(R (R Z7041 u24 24) u88 88),(R Z1036 u88 88),(R Z1036 u88 88)⟩,(R u109 Z2356 109),Z3378,(R (R Z4998 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z5055,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u23 Z1161 23),Z7480,(R u23 Z1161 23),(R u23 Z1161 23)⟩,(R u113 Z2513 113),Z3496⟩,⟨⟨Z193,(R Z5183 u78 78),Z193,Z193⟩,(R (R Z1623 u87 87) u91 91),(R u49 Z2682 49),Z3884⟩,⟨⟨(R u43 Z519 43),(R Z5478 u22 22),(R u43 Z519 43),(R u43 Z519 43)⟩,(R u109 Z1931 109),(R (R Z2888 u88 88) u128 128),(R (R Z4509 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5782,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,(R u43 Z2243 43),(R u45 Z3108 45),(R Z4869 u8 8)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5083 u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u90 Z1337 90),(R (R Z7647 u24 24) u88 88),(R u90 Z1337 90),(R u90 Z1337 90)⟩,(R u113 Z2551 113),Z3632⟩,⟨⟨Z276,(R (R Z5249 u27 27) u91 91),Z276,Z276⟩,Z1768,(R Z2757 u22 22),(R (R Z4075 u27 27) u91 91)⟩,⟨⟨(R Z591 u16 16),(R (R Z5675 u27 27) u91 91),(R Z591 u16 16),(R Z591 u16 16)⟩,(R Z1993 u104 104),Z2960,Z4648⟩,⟨⟨(R u90 Z926 90),Z5862,(R u90 Z926 90),(R u90 Z926 90)⟩,(R u107 Z2275 107),(R Z3205 u128 128),(R Z4914 u78 78)⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z5148 u78 78),(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1432,(R (R Z7726 u64 64) u128 128),Z1432,Z1432⟩,(R u113 Z2616 113),Z3760⟩,⟨⟨Z333,Z5283,Z333,Z333⟩,(R u43 Z1801 43),Z2782,(R Z4188 u78 78)⟩,⟨⟨(R u109 Z657 109),(R (R Z5692 u27 27) u91 91),(R u109 Z657 109),(R u109 Z657 109)⟩,(R u40 Z2054 40),(R u90 Z2992 90),(R Z4750 u8 8)⟩,⟨⟨Z999,(R (R Z6877 u64 64) u128 128),Z999,Z999⟩,(R (R u109 (R Z2328 u105 105) 109) u111 111),(R Z3263 u111 111),Z4949⟩⟩,⟨⟨⟨Z176,(R Z5166 u78 78),Z176,Z176⟩,(R (R u93 Z1514 93) u94 94),Z2666,Z3854⟩,⟨⟨Z459,(R (R Z5362 u27 27) u91 91),Z459,Z459⟩,Z1873,Z2819,(R (R Z4493 u27 27) u91 91)⟩,⟨⟨(R Z776 u111 111),Z5754,(R Z776 u111 111),(R Z776 u111 111)⟩,(R Z2205 u105 105),(R Z3073 u64 64),(R Z4783 u8 8)⟩,⟨⟨(R Z1041 u88 88),(R (R Z7233 u24 24) u88 88),(R Z1041 u88 88),(R Z1041 u88 88)⟩,(R u109 Z2361 109),Z3432,Z5012⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z5020,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R Z1091 u87 87),(R (R Z7286 u64 64) u128 128),(R Z1091 u87 87),(R Z1091 u87 87)⟩,(R u80 Z2474 80),Z3454⟩,⟨⟨Z181,(R Z5171 u78 78),Z181,Z181⟩,(R u30 Z1535 30),Z2671,Z3863⟩,⟨⟨(R Z480 u26 26),(R (R (R Z5444 u22 22) u27 27) u91 91),(R Z480 u26 26),(R Z480 u26 26)⟩,(R Z1885 u104 104),(R Z2836 u87 87),(R (R Z4498 u27 27) u91 91)⟩,⟨⟨(R u80 Z812 80),Z5767,(R u80 Z812 80),(R u80 Z812 80)⟩,(R u43 Z2223 43),(R Z3078 u64 64),(R (R (R Z4840 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨Z35,(R Z5065 u78 78),Z35,Z35⟩,⟨(R u23 Z1167 23),(R (R Z7508 u24 24) u88 88),(R u23 Z1167 23),(R u23 Z1167 23)⟩,(R u113 Z2519 113),Z3553⟩,⟨⟨(R u65 Z225 65),(R Z5190 u78 78),(R u65 Z225 65),(R u65 Z225 65)⟩,(R (R (R Z1673 u88 88) u94 94) u128 128),(R u113 Z2713 113),(R (R (R Z4002 u8 8) u27 27) u91 91)⟩,⟨⟨(R u107 Z545 107),(R Z5503 u22 22),(R u107 Z545 107),(R u107 Z545 107)⟩,(R u40 Z1955 40),(R u49 Z2898 49),Z4563⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5792,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u43 Z2248 43),(R u109 Z3139 109),(R Z4881 u8 8)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R (R (R Z5090 u22 22) u27 27) u78 78) u91 91),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u90 Z1349 90),(R (R (R (R Z7666 u24 24) u64 64) u88 88) u128 128),(R u90 Z1349 90),(R u90 Z1349 90)⟩,(R u113 Z2556 113),Z3684⟩,⟨⟨Z292,(R (R Z5254 u27 27) u91 91),Z292,Z292⟩,Z1773,Z2770,Z4114⟩,⟨⟨(R u80 Z602 80),(R (R Z5681 u27 27) u91 91),(R u80 Z602 80),(R u80 Z602 80)⟩,(R Z2022 u47 47),(R u90 Z2976 90),Z4704⟩,⟨⟨(R (R Z983 u87 87) u91 91),(R (R Z6781 u24 24) u88 88),(R (R Z983 u87 87) u91 91),(R (R Z983 u87 87) u91 91)⟩,(R u45 Z2301 45),(R (R Z3210 u94 94) u128 128),(R Z4919 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z5154 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u90 Z1452 90),(R (R Z7848 u64 64) u128 128),(R u90 Z1452 90),(R u90 Z1452 90)⟩,Z2645,Z3765⟩,⟨⟨(R Z352 u87 87),Z5311,(R Z352 u87 87),(R Z352 u87 87)⟩,(R u107 Z1827 107),(R u23 Z2794 23),(R (R (R Z4322 u22 22) u27 27) u91 91)⟩,⟨⟨(R u30 Z677 30),(R (R Z5697 u27 27) u91 91),(R u30 Z677 30),(R u30 Z677 30)⟩,(R u40 Z2063 40),(R u43 Z3007 43),(R (R Z4760 u8 8) u78 78)⟩,⟨⟨Z1018,(R (R Z6977 u24 24) u88 88),Z1018,Z1018⟩,(R u45 Z2333 45),Z3328,(R Z4965 u22 22)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z5042,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1140,(R (R Z7411 u24 24) u88 88),Z1140,Z1140⟩,(R u113 Z2506 113),Z3464⟩,⟨⟨Z186,(R Z5175 u78 78),Z186,Z186⟩,(R u23 Z1581 23),Z2675,Z3874⟩,⟨⟨(R u90 Z495 90),(R (R (R Z5448 u22 22) u27 27) u91 91),(R u90 Z495 90),(R u90 Z495 90)⟩,(R Z1889 u104 104),Z2840,(R (R Z4502 u27 27) u91 91)⟩,⟨⟨(R u80 Z822 80),Z5772,(R u80 Z822 80),(R u80 Z822 80)⟩,(R u107 Z2229 107),(R Z3099 u128 128),(R (R (R Z4844 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5070 u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R Z7570 u24 24) u88 88),(R (R (R Z1275 u26 26) u27 27) u29 29),(R (R (R Z1275 u26 26) u27 27) u29 29)⟩,(R u49 Z2525 49),Z3613⟩,⟨⟨(R u65 Z239 65),Z5205,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u113 (R u65 Z1720 65) 113),(R u113 Z2720 113),(R Z4020 u8 8)⟩,⟨⟨(R Z559 u91 91),(R (R Z5666 u27 27) u91 91),(R Z559 u91 91),(R Z559 u91 91)⟩,Z1975,(R Z2942 u105 105),Z4584⟩,⟨⟨(R Z906 u22 22),Z5818,(R Z906 u22 22),(R Z906 u22 22)⟩,(R u43 Z2252 43),(R u109 (R u93 Z3147 93) 109),(R Z4904 u78 78)⟩⟩,⟨⟨⟨Z87,(R (R (R Z5131 u27 27) u78 78) u91 91),Z87,Z87⟩,⟨(R (R u90 Z1356 90) u94 94),(R (R Z7678 u24 24) u88 88),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,(R u113 Z2602 113),Z3713⟩,⟨⟨Z300,Z5268,Z300,Z300⟩,Z1777,Z2775,(R (R (R Z4144 u27 27) u78 78) u91 91)⟩,⟨⟨Z611,(R (R Z5685 u27 27) u91 91),Z611,Z611⟩,(R (R Z2044 u104 104) u111 111),Z2984,(R Z4734 u8 8)⟩,⟨⟨(R (R Z988 u87 87) u91 91),(R (R Z6819 u24 24) u88 88),(R (R Z988 u87 87) u91 91),(R (R Z988 u87 87) u91 91)⟩,(R (R u45 (R Z2312 u41 41) 45) u47 47),(R (R Z3235 u47 47) u64 64),Z4927⟩⟩,⟨⟨⟨Z155,(R Z5158 u78 78),Z155,Z155⟩,Z1459,Z2659,Z3801⟩,⟨⟨(R u80 Z390 80),(R (R Z5355 u27 27) u91 91),(R u80 Z390 80),(R u80 Z390 80)⟩,Z1837,Z2801,(R Z4352 u22 22)⟩,⟨⟨(R (R Z746 u16 16) u47 47),(R (R Z5701 u27 27) u91 91),(R (R Z746 u16 16) u47 47),(R (R Z746 u16 16) u47 47)⟩,(R Z2176 u41 41),(R u107 Z3031 107),(R (R Z4766 u8 8) u78 78)⟩,⟨⟨Z1030,Z6994,Z1030,Z1030⟩,(R u45 Z2337 45),Z3357,(R (R Z4995 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z5050,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z1146 u94 94),(R (R Z7430 u24 24) u88 88),(R Z1146 u94 94),(R Z1146 u94 94)⟩,(R u113 Z2510 113),Z3489⟩,⟨⟨Z190,(R Z5180 u78 78),Z190,Z190⟩,(R u93 Z1602 93),Z2679,Z3881⟩,⟨⟨(R u90 Z505 90),(R (R (R Z5452 u22 22) u27 27) u91 91),(R u90 Z505 90),(R u90 Z505 90)⟩,(R u109 Z1924 109),(R u40 Z2852 40),(R (R Z4506 u27 27) u91 91)⟩,⟨⟨(R u80 (R Z826 u78 78) 80),Z5778,(R u80 (R Z826 u78 78) 80),(R u80 (R Z826 u78 78) 80)⟩,(R u107 Z2240 107),(R Z3103 u128 128),(R (R (R Z4848 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z5078 u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u93 Z1299 93),(R (R (R (R Z7642 u24 24) u64 64) u88 88) u128 128),(R u93 Z1299 93),(R u93 Z1299 93)⟩,(R u49 Z2531 49),Z3618⟩,⟨⟨(R (R Z270 u8 8) u22 22),(R Z5216 u22 22),(R (R Z270 u8 8) u22 22),(R (R Z270 u8 8) u22 22)⟩,Z1748,Z2736,(R Z4048 u8 8)⟩,⟨⟨(R Z588 u16 16),(R (R Z5670 u27 27) u91 91),(R Z588 u16 16),(R Z588 u16 16)⟩,(R Z1990 u104 104),Z2952,Z4624⟩,⟨⟨Z922,Z5843,Z922,Z922⟩,(R u107 Z2272 107),(R u30 Z3165 30),(R Z4911 u78 78)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R (R Z5135 u27 27) u78 78) u91 91),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1413,(R (R (R (R Z7684 u24 24) u64 64) u88 88) u128 128),Z1413,Z1413⟩,(R u113 Z2612 113),Z3756⟩,⟨⟨Z328,Z5275,Z328,Z328⟩,Z1781,Z2779,(R Z4166 u78 78)⟩,⟨⟨(R u45 Z625 45),(R (R Z5689 u27 27) u91 91),(R u45 Z625 45),(R u45 Z625 45)⟩,(R u40 Z2050 40),(R u90 Z2988 90),(R Z4743 u8 8)⟩,⟨⟨Z993,(R (R (R (R Z6828 u24 24) u64 64) u88 88) u128 128),Z993,Z993⟩,(R u109 Z2325 109),(R (R Z3260 u111 111) u128 128),Z4936⟩⟩,⟨⟨⟨Z172,(R Z5163 u78 78),Z172,Z172⟩,(R u93 Z1506 93),Z2663,Z3835⟩,⟨⟨(R u65 Z440 65),(R (R Z5359 u27 27) u91 91),(R u65 Z440 65),(R u65 Z440 65)⟩,Z1853,Z2815,(R (R Z4484 u27 27) u91 91)⟩,⟨⟨(R u80 Z752 80),(R (R Z5705 u27 27) u91 91),(R u80 Z752 80),(R u80 Z752 80)⟩,(R Z2202 u105 105),(R Z3047 u91 91),(R Z4780 u8 8)⟩,⟨⟨(R Z1037 u88 88),(R (R Z7108 u24 24) u88 88),(R Z1037 u88 88),(R Z1037 u88 88)⟩,(R u109 Z2357 109),Z3403,(R (R Z4999 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5057 u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u23 Z1162 23),(R (R Z7482 u64 64) u128 128),(R u23 Z1162 23),(R u23 Z1162 23)⟩,(R u113 Z2515 113),Z3498⟩,⟨⟨(R u1 Z195 1),(R Z5185 u78 78),(R u1 Z195 1),(R u1 Z195 1)⟩,Z1625,(R u49 Z2693 49),Z3885⟩,⟨⟨(R u43 Z521 43),(R Z5483 u22 22),(R u43 Z521 43),(R u43 Z521 43)⟩,Z1939,(R (R Z2889 u88 88) u104 104),(R (R Z4511 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5786,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,(R u43 Z2244 43),(R u45 Z3117 45),(R Z4872 u8 8)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z5084 u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u90 Z1341 90),(R (R (R (R Z7651 u24 24) u64 64) u88 88) u128 128),(R u90 Z1341 90),(R u90 Z1341 90)⟩,(R u113 Z2552 113),Z3635⟩,⟨⟨Z277,(R (R Z5250 u27 27) u91 91),Z277,Z277⟩,Z1769,Z2762,(R (R Z4076 u27 27) u91 91)⟩,⟨⟨Z593,(R (R Z5676 u27 27) u91 91),Z593,Z593⟩,Z1994,Z2963,Z4676⟩,⟨⟨(R u90 Z927 90),Z5864,(R u90 Z927 90),(R u90 Z927 90)⟩,(R u107 Z2276 107),(R (R Z3206 u94 94) u128 128),(R Z4915 u78 78)⟩⟩,⟨⟨⟨(R u65 Z125 65),(R Z5149 u78 78),(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1433,Z7750,Z1433,Z1433⟩,(R u113 Z2617 113),Z3761⟩,⟨⟨Z335,Z5287,Z335,Z335⟩,(R u43 Z1802 43),Z2783,(R (R Z4205 u27 27) u91 91)⟩,⟨⟨(R u109 Z659 109),(R (R Z5693 u27 27) u91 91),(R u109 Z659 109),(R u109 Z659 109)⟩,(R u40 Z2055 40),Z2993,(R (R Z4751 u8 8) u78 78)⟩,⟨⟨Z1003,(R (R Z6880 u64 64) u128 128),Z1003,Z1003⟩,Z2329,Z3317,(R (R (R Z4954 u22 22) u27 27) u91 91)⟩⟩,⟨⟨⟨Z177,(R Z5167 u78 78),Z177,Z177⟩,(R (R u93 Z1515 93) u94 94),Z2667,Z3858⟩,⟨⟨Z463,Z5409,Z463,Z463⟩,Z1877,Z2821,(R (R Z4494 u27 27) u91 91)⟩,⟨⟨(R u80 Z808 80),Z5759,(R u80 Z808 80),(R u80 Z808 80)⟩,(R Z2206 u105 105),(R Z3074 u64 64),(R (R (R Z4787 u8 8) u27 27) u91 91)⟩,⟨⟨Z1042,(R (R (R (R Z7237 u24 24) u64 64) u88 88) u128 128),Z1042,Z1042⟩,(R u109 Z2363 109),Z3433,Z5013⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z5027,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1127,Z7398,Z1127,Z1127⟩,(R (R (R Z2482 u104 104) u111 111) u128 128),Z3460⟩,⟨⟨Z183,(R Z5172 u78 78),Z183,Z183⟩,(R u30 (R (R (R Z1541 u22 22) u26 26) u29 29) 30),Z2672,Z3866⟩,⟨⟨(R Z484 u26 26),(R (R (R Z5445 u22 22) u27 27) u91 91),(R Z484 u26 26),(R Z484 u26 26)⟩,(R Z1886 u104 104),(R Z2837 u87 87),(R (R Z4499 u27 27) u91 91)⟩,⟨⟨(R u80 Z813 80),Z5768,(R u80 Z813 80),(R u80 Z813 80)⟩,(R u43 Z2224 43),Z3082,(R (R (R Z4841 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z5066 u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u23 Z1168 23),(R (R Z7509 u24 24) u88 88),(R u23 Z1168 23),(R u23 Z1168 23)⟩,(R u113 Z2521 113),Z3582⟩,⟨⟨(R u65 Z226 65),(R Z5192 u78 78),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u49 (R u1 Z1688 1) 49),(R u113 Z2714 113),(R (R (R Z4003 u8 8) u27 27) u91 91)⟩,⟨⟨(R u107 Z547 107),(R (R Z5663 u27 27) u91 91),(R u107 Z547 107),(R u107 Z547 107)⟩,(R u40 Z1956 40),(R Z2916 u41 41),Z4568⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5797,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u43 Z2249 43),(R u109 (R u93 Z3141 93) 109),(R Z4885 u8 8)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5128 u27 27) u78 78) u91 91),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u90 Z1353 90),(R (R Z7668 u24 24) u88 88),(R u90 Z1353 90),(R u90 Z1353 90)⟩,(R u113 Z2558 113),Z3707⟩,⟨⟨(R Z294 u78 78),(R (R Z5255 u27 27) u91 91),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1774,Z2771,Z4116⟩,⟨⟨(R u80 Z608 80),(R (R Z5682 u27 27) u91 91),(R u80 Z608 80),(R u80 Z608 80)⟩,Z2038,(R u90 Z2979 90),Z4716⟩,⟨⟨(R (R Z984 u87 87) u91 91),Z6790,(R (R Z984 u87 87) u91 91),(R (R Z984 u87 87) u91 91)⟩,(R u45 Z2309 45),Z3211,(R Z4920 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z5155 u78 78),Z139,Z139⟩,⟨(R u90 Z1453 90),(R (R Z7851 u64 64) u128 128),(R u90 Z1453 90),(R u90 Z1453 90)⟩,Z2646,Z3767⟩,⟨⟨Z380,(R (R (R Z5315 u22 22) u27 27) u91 91),Z380,Z380⟩,(R u107 Z1828 107),Z2795,(R (R (R Z4324 u22 22) u27 27) u91 91)⟩,⟨⟨(R u30 Z688 30),(R (R Z5698 u27 27) u91 91),(R u30 Z688 30),(R u30 Z688 30)⟩,(R u40 Z2066 40),(R u43 Z3011 43),(R (R Z4761 u8 8) u78 78)⟩,⟨⟨Z1024,(R (R Z6978 u24 24) u88 88),Z1024,Z1024⟩,(R u45 Z2334 45),Z3339,(R (R Z4992 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z5044,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R (R Z1142 u88 88) u94 94),(R (R Z7424 u24 24) u88 88),(R (R Z1142 u88 88) u94 94),(R (R Z1142 u88 88) u94 94)⟩,(R u113 Z2507 113),Z3465⟩,⟨⟨Z187,(R Z5176 u78 78),Z187,Z187⟩,Z1582,Z2676,Z3875⟩,⟨⟨(R u90 Z499 90),(R (R (R Z5449 u22 22) u27 27) u91 91),(R u90 Z499 90),(R u90 Z499 90)⟩,Z1890,Z2841,(R (R Z4503 u27 27) u91 91)⟩,⟨⟨(R u80 Z823 80),Z5773,(R u80 Z823 80),(R u80 Z823 80)⟩,(R u107 Z2230 107),(R Z3100 u128 128),(R (R (R Z4845 u8 8) u27 27) u91 91)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5071 u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R Z7573 u24 24) u88 88),(R (R (R Z1276 u26 26) u27 27) u29 29),(R (R (R Z1276 u26 26) u27 27) u29 29)⟩,(R u49 Z2526 49),Z3614⟩,⟨⟨Z244,(R (R (R Z5210 u22 22) u27 27) u91 91),Z244,Z244⟩,(R u113 (R u65 Z1723 65) 113),(R u113 Z2726 113),(R Z4032 u8 8)⟩,⟨⟨Z565,(R (R Z5667 u27 27) u91 91),Z565,Z565⟩,Z1986,Z2946,Z4588⟩,⟨⟨(R (R Z908 u22 22) u26 26),Z5819,(R (R Z908 u22 22) u26 26),(R (R Z908 u22 22) u26 26)⟩,(R u107 Z2269 107),(R u109 (R u93 Z3150 93) 109),(R Z4905 u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R (R Z5132 u27 27) u78 78) u91 91),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u90 Z1357 90),(R (R Z7679 u24 24) u88 88),(R u90 Z1357 90),(R u90 Z1357 90)⟩,(R u113 Z2603 113),Z3719⟩,⟨⟨(R u23 Z314 23),Z5269,(R u23 Z314 23),(R u23 Z314 23)⟩,Z1778,Z2776,(R Z4152 u78 78)⟩,⟨⟨Z615,(R (R Z5686 u27 27) u91 91),Z615,Z615⟩,(R (R Z2046 u104 104) u111 111),(R u90 Z2985 90),(R (R (R Z4739 u8 8) u27 27) u91 91)⟩,⟨⟨Z989,(R (R Z6822 u24 24) u88 88),Z989,Z989⟩,(R u109 Z2315 109),(R (R Z3236 u47 47) u64 64),Z4928⟩⟩,⟨⟨⟨Z157,(R Z5159 u78 78),Z157,Z157⟩,(R Z1464 u91 91),Z2660,Z3810⟩,⟨⟨(R (R Z402 u88 88) u104 104),(R (R Z5356 u27 27) u91 91),(R (R Z402 u88 88) u104 104),(R (R Z402 u88 88) u104 104)⟩,Z1847,(R u23 Z2802 23),(R (R Z4474 u27 27) u91 91)⟩,⟨⟨(R (R Z747 u16 16) u47 47),(R (R Z5702 u27 27) u91 91),(R (R Z747 u16 16) u47 47),(R (R Z747 u16 16) u47 47)⟩,(R Z2177 u41 41),(R u107 Z3033 107),(R (R Z4769 u8 8) u22 22)⟩,⟨⟨Z1031,Z6997,Z1031,Z1031⟩,(R u45 Z2338 45),Z3373,(R (R Z4996 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z5052,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R (R Z1147 u88 88) u94 94),(R (R Z7431 u24 24) u88 88),(R (R Z1147 u88 88) u94 94),(R (R Z1147 u88 88) u94 94)⟩,(R u113 Z2511 113),Z3491⟩,⟨⟨Z191,(R Z5181 u78 78),Z191,Z191⟩,Z1608,Z2680,Z3882⟩,⟨⟨(R Z507 u78 78),(R (R (R Z5453 u22 22) u27 27) u91 91),(R Z507 u78 78),(R Z507 u78 78)⟩,(R u109 Z1925 109),(R (R Z2862 u24 24) u64 64),(R (R Z4507 u27 27) u91 91)⟩,⟨⟨(R u80 (R Z827 u78 78) 80),Z5779,(R u80 (R Z827 u78 78) 80),(R u80 (R Z827 u78 78) 80)⟩,(R (R u107 (R Z2241 u105 105) 107) u111 111),(R Z3104 u128 128),(R Z4859 u8 8)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R Z5080 u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u90 Z1335 90),(R (R Z7644 u24 24) u88 88),(R u90 Z1335 90),(R u90 Z1335 90)⟩,(R u113 Z2549 113),Z3619⟩,⟨⟨(R (R Z271 u8 8) u22 22),(R Z5219 u22 22),(R (R Z271 u8 8) u22 22),(R (R Z271 u8 8) u22 22)⟩,Z1754,Z2745,(R (R Z4073 u27 27) u91 91)⟩,⟨⟨Z589,(R (R Z5671 u27 27) u91 91),Z589,Z589⟩,(R Z1991 u104 104),Z2957,Z4628⟩,⟨⟨(R u90 Z923 90),Z5854,(R u90 Z923 90),(R u90 Z923 90)⟩,(R u107 Z2273 107),(R u30 Z3176 30),(R Z4912 u78 78)⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R (R Z5136 u27 27) u78 78) u91 91),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1430,(R (R (R (R Z7686 u24 24) u64 64) u88 88) u128 128),Z1430,Z1430⟩,(R u113 Z2613 113),Z3758⟩,⟨⟨Z330,Z5276,Z330,Z330⟩,Z1782,Z2780,(R Z4168 u78 78)⟩,⟨⟨(R u45 Z627 45),(R (R Z5690 u27 27) u91 91),(R u45 Z627 45),(R u45 Z627 45)⟩,(R u40 Z2051 40),(R u90 Z2990 90),(R Z4744 u8 8)⟩,⟨⟨Z997,(R (R Z6868 u64 64) u128 128),Z997,Z997⟩,(R u109 Z2326 109),(R (R Z3261 u111 111) u128 128),(R (R Z4940 u27 27) u91 91)⟩⟩,⟨⟨⟨Z173,(R Z5164 u78 78),Z173,Z173⟩,(R u93 Z1507 93),Z2664,Z3842⟩,⟨⟨(R u65 Z446 65),(R (R Z5360 u27 27) u91 91),(R u65 Z446 65),(R u65 Z446 65)⟩,(R u40 Z1856 40),Z2816,(R (R Z4488 u27 27) u91 91)⟩,⟨⟨(R u80 Z755 80),(R (R Z5706 u27 27) u91 91),(R u80 Z755 80),(R u80 Z755 80)⟩,(R Z2203 u105 105),Z3052,(R Z4781 u8 8)⟩,⟨⟨(R Z1038 u88 88),(R (R Z7110 u24 24) u88 88),(R Z1038 u88 88),(R Z1038 u88 88)⟩,(R u109 Z2358 109),Z3412,(R (R Z5000 u27 27) u91 91)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z5061 u27 27) u78 78) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u23 Z1164 23),(R (R Z7502 u24 24) u88 88),(R u23 Z1164 23),(R u23 Z1164 23)⟩,(R u113 Z2516 113),Z3517⟩,⟨⟨(R u1 Z200 1),(R Z5186 u78 78),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u30 Z1626 30),Z2705,Z3886⟩,⟨⟨(R u43 Z525 43),(R Z5496 u22 22),(R u43 Z525 43),(R u43 Z525 43)⟩,Z1943,(R (R (R Z2890 u88 88) u104 104) u128 128),(R (R Z4512 u27 27) u91 91)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5788,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,(R u43 Z2245 43),(R u45 Z3119 45),(R Z4874 u8 8)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z5085 u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u90 Z1342 90),(R (R Z7660 u24 24) u88 88),(R u90 Z1342 90),(R u90 Z1342 90)⟩,(R u113 Z2553 113),Z3639⟩,⟨⟨Z285,(R (R Z5251 u27 27) u91 91),Z285,Z285⟩,Z1770,Z2764,Z4084⟩,⟨⟨(R u80 Z596 80),(R (R Z5677 u27 27) u91 91),(R u80 Z596 80),(R u80 Z596 80)⟩,(R Z1995 u104 104),(R Z2968 u26 26),Z4680⟩,⟨⟨Z932,Z5866,Z932,Z932⟩,(R u107 Z2277 107),(R (R Z3207 u94 94) u128 128),(R Z4916 u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z5150 u78 78),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R Z1435 u26 26) u27 27),(R (R Z7762 u64 64) u128 128),(R (R Z1435 u26 26) u27 27),(R (R Z1435 u26 26) u27 27)⟩,Z2626,Z3762⟩,⟨⟨Z344,Z5303,Z344,Z344⟩,(R u107 Z1815 107),Z2784,(R (R Z4206 u27 27) u91 91)⟩,⟨⟨(R u109 (R u93 Z660 93) 109),(R (R Z5694 u27 27) u91 91),(R u109 (R u93 Z660 93) 109),(R u109 (R u93 Z660 93) 109)⟩,(R u40 Z2057 40),Z2999,(R (R Z4752 u8 8) u78 78)⟩,⟨⟨Z1004,(R (R Z6883 u64 64) u128 128),Z1004,Z1004⟩,(R u45 Z2330 45),Z3319,(R Z4957 u22 22)⟩⟩,⟨⟨⟨Z178,(R Z5168 u78 78),Z178,Z178⟩,(R (R u93 Z1516 93) u94 94),Z2668,Z3859⟩,⟨⟨Z466,Z5410,Z466,Z466⟩,Z1879,Z2827,(R (R Z4495 u27 27) u91 91)⟩,⟨⟨(R u80 Z809 80),Z5761,(R u80 Z809 80),(R u80 Z809 80)⟩,(R u43 Z2213 43),(R Z3075 u64 64),(R Z4794 u8 8)⟩,⟨⟨(R (R Z1067 u22 22) u29 29),(R (R Z7271 u64 64) u128 128),(R (R Z1067 u22 22) u29 29),(R (R Z1067 u22 22) u29 29)⟩,(R Z2381 u78 78),Z3434,Z5014⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21555 ok21555)
