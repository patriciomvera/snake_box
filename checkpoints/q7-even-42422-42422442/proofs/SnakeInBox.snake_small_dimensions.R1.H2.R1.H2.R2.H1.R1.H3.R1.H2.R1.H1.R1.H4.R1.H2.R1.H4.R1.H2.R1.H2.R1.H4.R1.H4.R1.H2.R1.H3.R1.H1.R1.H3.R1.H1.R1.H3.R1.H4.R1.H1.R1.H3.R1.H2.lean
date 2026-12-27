import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1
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
private def s40940 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3359007) (lf 97867943788586) (lf 57349)) (node (lf 10551960982613777399822) (lf 1135014320561684532) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 46734412161093) (lf 1144026463994478620) (lf 46734412161093) (lf 46734412161093)) (node (lf 876647) (lf 1098994317085540366) (lf 876647) (lf 876647))) (node (node (lf 79791760605869320014209028) (lf 3293511) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 31339370061863) (lf 79168729743376) (lf 31339370061863) (lf 31339370061863)) (node (lf 7969930299079227113608) (lf 9372080983420424912926) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638257865) (lf 13959323728) (lf 15638257865) (lf 15638257865))) (node (node (lf 9731956871) (lf 3539321) (lf 9731956871) (lf 9731956871)) (node (lf 26941055115281) (lf 900803493189877784) (lf 26941055115281) (lf 26941055115281)) (node (lf 114912858316945) (lf 918828888426643500) (lf 114912858316945) (lf 114912858316945)) (node (lf 16040927441) (lf 90169483231246) (lf 16040927441) (lf 16040927441))) (node (node (lf 954862087250813074) (lf 109964249595932) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 466997) (lf 86865311154204) (lf 466997) (lf 466997)) (node (lf 6510288921) (lf 138546787385402) (lf 6510288921) (lf 6510288921)) (node (lf 14020088513050675347548) (lf 11946688562) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 1597587) (lf 3326247) (lf 15570108464) (lf 1597587)) (node (lf 106113677910169) (lf 138546787147834) (lf 106113677910169) (lf 106113677910169)) (node (lf 117111747289221) (lf 7600815249972386922526) (lf 117111747289221) (lf 117111747289221)) (node (lf 1597603) (lf 116011631378500) (lf 1597603) (lf 1597603))) (node (node (lf 110512261243017) (lf 3539285) (lf 110512261243017) (lf 110512261243017)) (node (lf 89464347826477860678582308) (lf 7084306408210998558736) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 59928820162635) (lf 918826688061063208) (lf 59928820162635) (lf 59928820162635)) (node (lf 16040943819) (lf 1099008066416705644) (lf 16040943819) (lf 16040943819))) (node (node (lf 44533509398543) (lf 79169333723152) (lf 44533509398543) (lf 44533509398543)) (node (lf 133052988022946) (lf 6641584554839210524696) (lf 133052988022946) (lf 133052988022946)) (node (lf 1728659) (lf 1144013269854797876) (lf 1728659) (lf 1728659)) (node (lf 2007157) (lf 855771900063236116) (lf 2007157) (lf 2007157))) (node (node (lf 31337759301641) (lf 864777994168983582) (lf 31337759301641) (lf 31337759301641)) (node (lf 106115288703129) (lf 954855485616750620) (lf 106115288703129) (lf 106115288703129)) (node (lf 614427) (lf 9371873836529263165504) (lf 614427) (lf 614427)) (node (lf 17114816759) (lf 1044949473497514064) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 11074183301) (lf 3277107) (lf 107764488110136) (lf 11074183301)) (node (lf 1466531) (lf 1135012670153392192) (lf 1466531) (lf 1466531)) (node (lf 13893165191) (lf 7822230222052832739358) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 14966636582) (lf 15638241445) (lf 15638241445))) (node (node (lf 10403045515) (lf 3514795) (lf 10403045515) (lf 10403045515)) (node (lf 1400875) (lf 9371756716550672252944) (lf 1400875) (lf 1400875)) (node (lf 15906480325) (lf 918826689403387944) (lf 15906480325) (lf 15906480325)) (node (lf 139104127639725) (lf 747672308155727880) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 936836693155233928) (lf 774702701744513048) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 11363716797751741415444) (lf 7822230218754297856024) (lf 11363716797751741415444) (lf 11363716797751741415444)) (node (lf 9003002018649834406036) (lf 7822347327737772490804) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 139104664330421) (lf 107762072190996) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 101715094446217) (lf 864783498371137576) (lf 101715094446217) (lf 101715094446217)) (node (lf 69823350956091) (lf 900818886352863260) (lf 69823350956091) (lf 69823350956091)) (node (lf 2056347) (lf 1135019264605683788) (lf 2056347) (lf 2056347)) (node (lf 3227907) (lf 6789203550022498926628) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11208417415) (lf 3522875) (lf 114362363281476) (lf 11208417415)) (node (lf 8412490009117514285188) (lf 138551552344160) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 99135754527527676485877768) (lf 864777996316704798) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16577798375) (lf 122608297689136) (lf 16577798375) (lf 16577798375))) (node (node (lf 112161729888388) (lf 3162479) (lf 112161729888388) (lf 112161729888388)) (node (lf 12819194023) (lf 900799096754339856) (lf 12819194023) (lf 12819194023)) (node (lf 1712209) (lf 864785690750566444) (lf 1712209) (lf 1712209)) (node (lf 1648378493627318350) (lf 129751499767816) (lf 1648378493627318350) (lf 1648378493627318350))) (node (node (lf 46731190542357) (lf 86863767650332) (lf 46731190542357) (lf 46731190542357)) (node (lf 1098979476296204436) (lf 9298023787849274884120) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 2023635) (lf 954873077803057210) (lf 2023635) (lf 2023635)) (node (lf 1693417238545760312) (lf 882796797167697958) (lf 1693417238545760312) (lf 1693417238545760312))) (node (node (lf 1946378251) (lf 1135001675037114412) (lf 1946378251) (lf 1946378251)) (node (lf 1441187619047669808) (lf 918839882200645660) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 138553297895628) (lf 122604673695752) (lf 138553297895628) (lf 138553297895628)) (node (lf 3326223) (lf 93469628776486) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3490079) (lf 114360618450986) (lf 1106053)) (node (lf 88521357615247) (lf 105564055535674) (lf 88521357615247) (lf 88521357615247)) (node (lf 46734412128261) (lf 1144027563506122780) (lf 46734412128261) (lf 46734412128261)) (node (lf 1925349) (lf 1044957719029415956) (lf 1925349) (lf 1925349))) (node (node (lf 92919001325703) (lf 3375437) (lf 92919001325703) (lf 92919001325703)) (node (lf 57728185999399) (lf 927820693310242832) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560262142083443753096) (lf 7527046293573482151976) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 15571083368) (lf 15638012073) (lf 15638012073))) (node (node (lf 13892722831) (lf 3391869) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381414440) (lf 83569326391320) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 14027432137) (lf 9298113870836938735660) (lf 14027432137) (lf 14027432137)) (node (lf 1941713) (lf 101164599672846) (lf 1941713) (lf 1941713))) (node (node (lf 2080579607) (lf 113262784528412) (lf 2080579607) (lf 2080579607)) (node (lf 3825541145) (lf 927828389891653660) (lf 3825541145) (lf 3825541145)) (node (lf 14564368585) (lf 7600959383852160712768) (lf 14564368585) (lf 14564368585)) (node (lf 1711436585663037532) (lf 1071957877122252856) (lf 1711436585663037532) (lf 1711436585663037532)))) (node (node (node (lf 2483101701) (lf 3244331) (lf 1044942872669356080) (lf 2483101701)) (node (lf 88521290481808) (lf 139646432993338) (lf 88521290481808) (lf 88521290481808)) (node (lf 8412634141899923931268) (lf 6641602572536254922782) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852597349) (lf 129756533358700) (lf 7852597349) (lf 7852597349))) (node (node (lf 7379454317793297612932) (lf 3490135) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 101716168335497) (lf 9297915697060171284496) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052440094493458500) (lf 1134999473396072488) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 9224444023324234301610) (lf 738678308946083848) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1225023082331250702) (lf 79168729800720) (lf 1225023082331250702) (lf 1225023082331250702)) (node (lf 1482805) (lf 6641602569237720039448) (lf 1482805) (lf 1482805)) (node (lf 102762089264516544363790356) (lf 7822284277342989189172) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8389566565) (lf 6789140490831622602772) (lf 8389566565) (lf 8389566565))) (node (node (lf 10330573028832560988180) (lf 918841536971112478) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 105565532881064) (lf 810742494416699420) (lf 105565532881064) (lf 105565532881064)) (node (lf 1810643) (lf 1135012667535917120) (lf 1810643) (lf 1810643)) (node (lf 17114783935) (lf 747687701318516772) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 1006706695) (lf 3424565) (lf 130854232637496) (lf 1006706695)) (node (lf 88255274414894044227608610) (lf 927851487487967304) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 44535120453701) (lf 864777994169171998) (lf 44535120453701) (lf 44535120453701)) (node (lf 16443547845) (lf 14161362986) (lf 16443547845) (lf 16443547845))) (node (node (lf 13624500363) (lf 3228003) (lf 13624500363) (lf 13624500363)) (node (lf 15772000427) (lf 927820693310488592) (lf 15772000427) (lf 15772000427)) (node (lf 61028331806735) (lf 954855486422417448) (lf 61028331806735) (lf 61028331806735)) (node (lf 15906676909) (lf 93467615510536) (lf 15906676909) (lf 15906676909))) (node (node (lf 10134659219) (lf 878300893584719896) (lf 10134659219) (lf 10134659219)) (node (lf 99517816152213) (lf 864774695634288664) (lf 99517816152213) (lf 99517816152213)) (node (lf 729159) (lf 9371900851529957670964) (lf 729159) (lf 729159)) (node (lf 1135041812513849524) (lf 747687708834709540) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 119307817394313) (lf 92369916264488) (lf 119307817394313) (lf 119307817394313)) (node (lf 4228341791) (lf 98962489376796) (lf 4228341791) (lf 4228341791)) (node (lf 6510321741) (lf 1135020364117311566) (lf 6510321741) (lf 6510321741)) (node (lf 3293443) (lf 7010591500505180471332) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13745036271623) (lf 3408193) (lf 127557308317776) (lf 13745036271623)) (node (lf 6912548903) (lf 684626310076760080) (lf 6912548903) (lf 6912548903)) (node (lf 128107132035271) (lf 900806793335734302) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911047) (lf 14161428530) (lf 16040911047) (lf 16040911047))) (node (node (lf 43431850270731) (lf 3342703) (lf 43431850270731) (lf 43431850270731)) (node (lf 16040583339) (lf 954842292282884112) (lf 16040583339) (lf 16040583339)) (node (lf 53331750412361) (lf 1135001672419328044) (lf 53331750412361) (lf 53331750412361)) (node (lf 1958123) (lf 9002893888271801679880) (lf 1958123) (lf 1958123))) (node (node (lf 83417800140907063963435012) (lf 94568939094044) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 4228325399) (lf 9298077831044803428376) (lf 4228325399) (lf 4228325399)) (node (lf 1826967) (lf 927853678659469370) (lf 1826967) (lf 1826967)) (node (lf 8389615723) (lf 1071947981517602854) (lf 8389615723) (lf 8389615723))) (node (node (lf 10671579283) (lf 98966985719860) (lf 10671579283) (lf 10671579283)) (node (lf 1441187619047669808) (lf 1135012667535654940) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1040479) (lf 1004407179635572744) (lf 1040479) (lf 1040479)) (node (lf 3227925) (lf 1044926379994775590) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1597573) (lf 3227941) (lf 134151828045866) (lf 1597573)) (node (lf 105014166282383) (lf 112163272884282) (lf 105014166282383) (lf 105014166282383)) (node (lf 97926681115943859833552900) (lf 138546787385372) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1925351) (lf 10738098224) (lf 1925351) (lf 1925351))) (node (node (lf 92918464454789) (lf 3457359) (lf 92918464454789) (lf 92918464454789)) (node (lf 57727649128485) (lf 1143993478645252112) (lf 57727649128485) (lf 57727649128485)) (node (lf 5167996939) (lf 810740295796162600) (lf 5167996939) (lf 5167996939)) (node (lf 7315742763) (lf 16376291444) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480967) (lf 3539325) (lf 10671480967) (lf 10671480967)) (node (lf 11215908654132547092496) (lf 6641539518842936737816) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 941365585509941392) (lf 9372080991117006307372) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 13651140117478999998514) (lf 114358739402766) (lf 13651140117478999998514) (lf 13651140117478999998514))) (node (node (lf 188423) (lf 13087014940) (lf 188423) (lf 188423)) (node (lf 4362543157) (lf 1144001175226662940) (lf 4362543157) (lf 4362543157)) (node (lf 761939) (lf 9371846814931498893376) (lf 761939) (lf 761939)) (node (lf 16980549853) (lf 13959954512) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 4630814725) (lf 3178801) (lf 1071984262045827120) (lf 4630814725)) (node (lf 105563922038928) (lf 918841539252813888) (lf 105563922038928) (lf 105563922038928)) (node (lf 5302198343) (lf 774706003769131038) (lf 5302198343) (lf 5302198343)) (node (lf 7315693637) (lf 14161313828) (lf 7315693637) (lf 7315693637))) (node (node (lf 2885804043) (lf 3473755) (lf 2885804043) (lf 2885804043)) (node (lf 128105521160357) (lf 7822194185559232315408) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758980293) (lf 7822284270745919422504) (lf 13758980293) (lf 13758980293)) (node (lf 13429788191944845590604) (lf 936836692550746120) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 14026940559) (lf 954852740864573456) (lf 14026940559) (lf 14026940559)) (node (lf 29140480991253) (lf 774702705234247704) (lf 29140480991253) (lf 29140480991253)) (node (lf 119311307415701) (lf 7600959377255090946100) (lf 119311307415701) (lf 119311307415701)) (node (lf 7852433461) (lf 93468420816916) (lf 7852433461) (lf 7852433461))) (node (node (lf 88520954929301) (lf 89620801650718) (lf 88520954929301) (lf 88520954929301)) (node (lf 864792845361676440) (lf 918828887084204060) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827019) (lf 9371873840927309676616) (lf 1827019) (lf 1827019)) (node (lf 2089213) (lf 8560036937906308562980) (lf 2089213) (lf 2089213)))) (node (node (node (lf 4764852231) (lf 3408183) (lf 8560226100085774745656) (lf 4764852231)) (node (lf 99517413531813) (lf 112163273048140) (lf 99517413531813) (lf 99517413531813)) (node (lf 57729796874309) (lf 954849988058759198) (lf 57729796874309) (lf 57729796874309)) (node (lf 1892455) (lf 1044957720505810986) (lf 1892455) (lf 1892455))) (node (node (lf 11611021445) (lf 3178857) (lf 11611021445) (lf 11611021445)) (node (lf 59926672416811) (lf 1143993478645497872) (lf 59926672416811) (lf 59926672416811)) (node (lf 100949364644900102929465358) (lf 810742494819418156) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 139104127590573) (lf 1062924286098276360) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 12013723795) (lf 107212584730648) (lf 12013723795) (lf 12013723795)) (node (lf 134702591025317) (lf 954846689523875864) (lf 134702591025317) (lf 134702591025317)) (node (lf 581655) (lf 900825483422728250) (lf 581655) (lf 581655)) (node (lf 17114783987) (lf 11007164452) (lf 17114783987) (lf 17114783987))) (node (node (lf 7969714099905612644488) (lf 94561892663331) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 11732696719620923932702) (lf 109955995090972) (lf 11732696719620923932702) (lf 11732696719620923932702)) (node (lf 8389369941) (lf 9372081013107238862932) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 104464611000356) (lf 3178761) (lf 3178761)))) (node (node (node (lf 40133852274697) (lf 3522881) (lf 129757942218856) (lf 40133852274697)) (node (lf 127004935774343) (lf 7084234350616960499728) (lf 127004935774343) (lf 127004935774343)) (node (lf 128107668906181) (lf 9298077834343338311710) (lf 128107668906181) (lf 128107668906181)) (node (lf 9076870068535266164902) (lf 1004407182856798264) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 9961376916589078724614) (lf 3342709) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040386703) (lf 1143993478645809168) (lf 16040386703) (lf 16040386703)) (node (lf 44535388905489) (lf 7600923344060025405484) (lf 44535388905489) (lf 44535388905489)) (node (lf 17114718415) (lf 10738581518) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235091) (lf 98960543219740) (lf 117108257235091) (lf 117108257235091)) (node (lf 1396149973103820822) (lf 9298113859841822457880) (lf 1396149973103820822) (lf 1396149973103820822)) (node (lf 9076798002143725928598) (lf 1144026463994478650) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 101165807632432) (lf 8523833403) (lf 8523833403))) (node (node (lf 1279072873654468628) (lf 918833290969448500) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 12953526433) (lf 954873077803057180) (lf 12953526433) (lf 12953526433)) (node (lf 1826975) (lf 1099000913752653832) (lf 1826975) (lf 1826975)) (node (lf 3424537) (lf 107763280150566) (lf 3424537) (lf 3424537))))) (node (node (node (node (lf 1204363) (lf 3162407) (lf 1044936275599491120) (lf 1204363)) (node (lf 8191210140627843104910) (lf 10939531322) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 125908377215173) (lf 6641584558137745408030) (lf 125908377215173) (lf 125908377215173)) (node (lf 1990891) (lf 1728672) (lf 1990891) (lf 1990891))) (node (node (lf 110512261111941) (lf 3375445) (lf 110512261111941) (lf 110512261111941)) (node (lf 31339370061833) (lf 7822131135164449013776) (lf 31339370061833) (lf 31339370061833)) (node (lf 15772278987) (lf 810740298346299432) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 1098994320709419076) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3441023) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 7718002739) (lf 711652310450946072) (lf 7718002739) (lf 7718002739)) (node (lf 679955) (lf 927840484519788596) (lf 679955) (lf 679955)) (node (lf 16846348531) (lf 134149948997646) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671546515) (lf 139651063988252) (lf 10671546515) (lf 10671546515)) (node (lf 4362543145) (lf 864783491727163420) (lf 4362543145) (lf 4362543145)) (node (lf 680011) (lf 9298077853035035983936) (lf 680011) (lf 680011)) (node (lf 1720444884832075870) (lf 16375873652) (lf 1720444884832075870) (lf 1720444884832075870)))) (node (node (node (lf 13221568645) (lf 3326257) (lf 114361155321906) (lf 13221568645)) (node (lf 417827) (lf 105559559241763) (lf 417827) (lf 417827)) (node (lf 13893181639) (lf 7084360459103108497438) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 122606686961702) (lf 6778560549) (lf 6778560549))) (node (node (lf 1171595) (lf 3408225) (lf 1171595) (lf 1171595)) (node (lf 1044936279962468516) (lf 810727101656629264) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 14832771277) (lf 7527172394363048755240) (lf 14832771277) (lf 14832771277)) (node (lf 13429788191944442740780) (lf 738665108900970504) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 10805715081) (lf 107212048171024) (lf 10805715081) (lf 10805715081)) (node (lf 64325255864357) (lf 7084360455804573614104) (lf 64325255864357) (lf 64325255864357)) (node (lf 134705007206549) (lf 9371846808334429126708) (lf 134705007206549) (lf 134705007206549)) (node (lf 139104664576181) (lf 9002812830075578630164) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 101715094462601) (lf 1144021518340046878) (lf 101715094462601) (lf 101715094462601)) (node (lf 94905178124557991190806554) (lf 1135001672419213340) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 2056403) (lf 9372081006510169096264) (lf 2056403) (lf 2056403)) (node (lf 17047716032) (lf 882795691481890852) (lf 17047716032) (lf 17047716032)))) (node (node (node (lf 13355786375) (lf 3359035) (lf 127556100358206) (lf 13355786375)) (node (lf 99517413499013) (lf 1144027568137027662) (lf 99517413499013) (lf 99517413499013)) (node (lf 57729796874249) (lf 7379562407478526738462) (lf 57729796874249) (lf 57729796874249)) (node (lf 7449927751) (lf 1728560) (lf 7449927751) (lf 7449927751))) (node (node (lf 94567664795780) (lf 3178861) (lf 94567664795780) (lf 94567664795780)) (node (lf 11611234469) (lf 864770299735310352) (lf 11611234469) (lf 11611234469)) (node (lf 8191291231262545068174) (lf 7822230229749414133804) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 1957999) (lf 104462731952136) (lf 1957999) (lf 1957999))) (node (node (lf 15944596496403) (lf 83569326448664) (lf 15944596496403) (lf 15944596496403)) (node (lf 1098979476296319140) (lf 7379562404179991855128) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 1777863) (lf 105559559241786) (lf 1777863) (lf 1777863)) (node (lf 206715971502168) (lf 1062939682751217700) (lf 206715971502168) (lf 206715971502168))) (node (node (lf 7969822190145161560200) (lf 864785690951942188) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 17114325151) (lf 6442926108) (lf 17114325151) (lf 17114325151)) (node (lf 8389369885) (lf 122606285029384) (lf 8389369885) (lf 8389369885)) (node (lf 3326217) (lf 129753378816036) (lf 3326217) (lf 3326217)))) (node (node (node (lf 79791760533807327459983364) (lf 3227973) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 26940786663461) (lf 711647907975233552) (lf 26940786663461) (lf 26940786663461)) (node (lf 119311039013001) (lf 9298113863140357341214) (lf 119311039013001) (lf 119311039013001)) (node (lf 7047258185) (lf 12751462462) (lf 7047258185) (lf 7047258185))) (node (node (lf 87420906365067) (lf 3424633) (lf 87420906365067) (lf 87420906365067)) (node (lf 130853293572238) (lf 774702701744455704) (lf 130853293572238) (lf 130853293572238)) (node (lf 12396644407632502292496) (lf 9371810775139363586092) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16040960233) (lf 1044923084010487822) (lf 16040960233) (lf 16040960233))) (node (node (lf 117110136316053) (lf 4496769052) (lf 117110136316053) (lf 117110136316053)) (node (lf 1515577) (lf 9372080980121890029592) (lf 1515577) (lf 1515577)) (node (lf 729173) (lf 1144027563506122810) (lf 729173) (lf 729173)) (node (lf 17114816755) (lf 114359947362352) (lf 17114816755) (lf 17114816755))) (node (node (lf 156136825397268) (lf 954862082686738484) (lf 156136825397268) (lf 156136825397268)) (node (lf 1614019) (lf 927853678659469340) (lf 1614019) (lf 1614019)) (node (lf 1585320401457348688) (lf 14966439950) (lf 1585320401457348688) (lf 1585320401457348688)) (node (lf 3391773) (lf 130853024677926) (lf 3391773) (lf 3391773)))))) (node (node (node (node (node (lf 90117) (lf 3408159) (lf 101166478721066) (lf 90117)) (node (lf 10551960982613777367054) (lf 1144013272338382900) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 55530505183301) (lf 954876376337989660) (lf 55530505183301) (lf 55530505183301)) (node (lf 843843) (lf 1004396185324437524) (lf 843843) (lf 843843))) (node (node (lf 84122371432583) (lf 3342663) (lf 84122371432583) (lf 84122371432583)) (node (lf 26940786663433) (lf 864770297587531792) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560226109437932765320) (lf 774711498777133096) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 15638257833) (lf 14161674320) (lf 15638257833) (lf 15638257833))) (node (node (lf 113809185431687) (lf 3187075) (lf 113809185431687) (lf 113809185431687)) (node (lf 35737416605713) (lf 918817891967795224) (lf 35737416605713) (lf 35737416605713)) (node (lf 14027448521) (lf 9298077842039919706156) (lf 14027448521) (lf 14027448521)) (node (lf 1958097) (lf 91268994875406) (lf 1958097) (lf 1958097))) (node (node (lf 954862087049461892) (lf 112161125400604) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 4362543145) (lf 864777994168942620) (lf 4362543145) (lf 4362543145)) (node (lf 729161) (lf 139646433230906) (lf 729161) (lf 729161)) (node (lf 1711436586065756268) (lf 1098976176351641650) (lf 1711436586065756268) (lf 1711436586065756268)))) (node (node (node (lf 7158066364012550996100) (lf 3457321) (lf 15838576688) (lf 7158066364012550996100)) (node (lf 106113677910161) (lf 138551552344122) (lf 106113677910161) (lf 106113677910161)) (node (lf 125907840311429) (lf 756691605259616286) (lf 125907840311429) (lf 125907840311429)) (node (lf 8929278100447367282850) (lf 114359947386960) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 6198790635083801870468) (lf 3359063) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 101716168335525) (lf 7379454313390888255504) (lf 101716168335525) (lf 101716168335525)) (node (lf 59928820162629) (lf 927833887450021928) (lf 59928820162629) (lf 59928820162629)) (node (lf 16040943787) (lf 720654014831771656) (lf 16040943787) (lf 16040943787))) (node (node (lf 44533509398537) (lf 107212047613968) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089970077883973778) (lf 756688304174596120) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 1744981) (lf 7379562419573154644020) (lf 1744981) (lf 1744981)) (node (lf 8389566579) (lf 1044923084413141012) (lf 8389566579) (lf 8389566579))) (node (node (lf 31337759285257) (lf 864780749256523806) (lf 31337759285257) (lf 31337759285257)) (node (lf 101716973658265) (lf 92365419511836) (lf 101716973658265) (lf 101716973658265)) (node (lf 1007643) (lf 954868680561950784) (lf 1007643) (lf 1007643)) (node (lf 17114816751) (lf 1071971071261786192) (lf 17114816751) (lf 17114816751)))) (node (node (node (lf 13221666949) (lf 3309875) (lf 114361557975096) (lf 13221666949)) (node (lf 1351717) (lf 1135014321366990912) (lf 1351717) (lf 1351717)) (node (lf 15503777927) (lf 810734800788160542) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 1004407181648838694) (lf 16443613413) (lf 16443613413))) (node (node (lf 11476787339) (lf 3539297) (lf 11476787339) (lf 11476787339)) (node (lf 10994736881380184383522) (lf 864770297587777552) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 15906611405) (lf 9371864816135868874792) (lf 15906611405) (lf 15906611405)) (node (lf 130307900154029) (lf 6789149491433807593480) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 1204243) (lf 774708756306296856) (lf 1204243) (lf 1204243)) (node (lf 101716973740197) (lf 810731502253277208) (lf 101716973740197) (lf 101716973740197)) (node (lf 9002984002601856041108) (lf 9371873829932193398836) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 134705544077493) (lf 114359142055956) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 119307280490633) (lf 878307491728326696) (lf 119307280490633) (lf 119307280490633)) (node (lf 4362592287) (lf 918833285130780700) (lf 4362592287) (lf 4362592287)) (node (lf 9224371956932425629850) (lf 1144026463994642508) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 3252619) (lf 97867541135396) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13356032135) (lf 3244351) (lf 127556503011396) (lf 13356032135)) (node (lf 8412526037914533249156) (lf 139648916504672) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 99135754527527676485861384) (lf 9298023791147809767454) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15638257863) (lf 114354779979824) (lf 15638257863) (lf 15638257863))) (node (node (lf 112161729937540) (lf 3211631) (lf 112161729937540) (lf 112161729937540)) (node (lf 11476983951) (lf 918813495263854608) (lf 11476983951) (lf 11476983951)) (node (lf 44535523156041) (lf 900814488306401324) (lf 44535523156041) (lf 44535523156041)) (node (lf 1648386740300103758) (lf 130851011411976) (lf 1648386740300103758) (lf 1648386740300103758))) (node (node (lf 46732801155093) (lf 107212987154460) (lf 46732801155093) (lf 46732801155093)) (node (lf 4228325427) (lf 9371810764144247308312) (lf 4228325427) (lf 4228325427)) (node (lf 1728663) (lf 109957605818426) (lf 1728663) (lf 1728663)) (node (lf 2056315) (lf 936839992696242214) (lf 2056315) (lf 2056315))) (node (node (lf 3959660571) (lf 1135001672419401772) (lf 3959660571) (lf 3959660571)) (node (lf 1441187619047669808) (lf 927847081589604380) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 1826911) (lf 9127485448) (lf 1826911) (lf 1826911)) (node (lf 3457297) (lf 828753594659766310) (lf 3457297) (lf 3457297))))) (node (node (node (node (lf 1138821) (lf 3522847) (lf 127554758180906) (lf 1138821)) (node (lf 105014166282395) (lf 105557613084730) (lf 105014166282395) (lf 105014166282395)) (node (lf 97926681115943860034904130) (lf 116554675683356) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1990885) (lf 1062972117538930708) (lf 1990885) (lf 1990885))) (node (node (lf 110511187370119) (lf 3391821) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112241161) (lf 954842291477118992) (lf 57727112241161) (lf 57727112241161)) (node (lf 1663051) (lf 7822194198753371848744) (lf 1663051) (lf 1663051)) (node (lf 1049465172316979368) (lf 15839420524) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 10671480971) (lf 3416479) (lf 10671480971) (lf 10671480971)) (node (lf 1369121227708629008) (lf 1134990677302804504) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 114912724066449) (lf 9371900847131911159852) (lf 114912724066449) (lf 114912724066449)) (node (lf 1908945) (lf 7674674275065304383502) (lf 1908945) (lf 1908945))) (node (node (lf 204823) (lf 116559171977244) (lf 204823) (lf 204823)) (node (lf 466985) (lf 954849988058529820) (lf 466985) (lf 466985)) (node (lf 14564368537) (lf 7822320312737077985344) (lf 14564368537) (lf 14564368537)) (node (lf 16980599029) (lf 1098979474886524984) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 4630585349) (lf 3309867) (lf 1062957271447273520) (lf 4630585349)) (node (lf 105563922088088) (lf 139651063988282) (lf 105563922088088) (lf 105563922088088)) (node (lf 8412670170696942895236) (lf 774706001218994206) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7047258181) (lf 1004393987374891044) (lf 7047258181) (lf 7047258181))) (node (node (lf 7379454317793767399558) (lf 3359067) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 128105521160359) (lf 9371702673355143708688) (lf 128105521160359) (lf 128105521160359)) (node (lf 12249124504285802504266) (lf 1144006672785031208) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 1941613) (lf 87970057420808) (lf 1941613) (lf 1941613))) (node (node (lf 1225023082331250696) (lf 79169333968912) (lf 1225023082331250696) (lf 1225023082331250696)) (node (lf 31339638579237) (lf 774702702684110872) (lf 31339638579237) (lf 31339638579237)) (node (lf 102762974726248130400632852) (lf 864790090944610356) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 8389566549) (lf 90169885884436) (lf 8389566549) (lf 8389566549))) (node (node (lf 84628054252196339615170568) (lf 927848736225869854) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 105565532881048) (lf 94561892663324) (lf 105565532881048) (lf 105565532881048)) (node (lf 1810635) (lf 1144019866924875840) (lf 1810635) (lf 1810635)) (node (lf 17114718399) (lf 6789149506826970382372) (lf 17114718399) (lf 17114718399)))) (node (node (node (lf 2617319431) (lf 3506485) (lf 134152767569976) (lf 2617319431)) (node (lf 88255274378863047984037892) (lf 109964249792584) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 57729259987013) (lf 900806791725006878) (lf 57729259987013) (lf 57729259987013)) (node (lf 16443547813) (lf 14966669354) (lf 16443547813) (lf 16443547813))) (node (node (lf 11611021451) (lf 3260771) (lf 11611021451) (lf 11611021451)) (node (lf 1053936882281627786) (lf 954842291477364752) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 61028197556239) (lf 1134999473396383784) (lf 61028197556239) (lf 61028197556239)) (node (lf 16980484301) (lf 828737101985349640) (lf 16980484301) (lf 16980484301))) (node (node (lf 10403094675) (lf 83566776311832) (lf 10403094675) (lf 10403094675)) (node (lf 134702322573477) (lf 900803493190123544) (lf 134702322573477) (lf 134702322573477)) (node (lf 729111) (lf 1135006070466150452) (lf 729111) (lf 729111)) (node (lf 1103514964915290292) (lf 765702107344224292) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 119309428072601) (lf 92365419733032) (lf 119309428072601) (lf 119309428072601)) (node (lf 8523341883) (lf 1135006070465789980) (lf 8523341883) (lf 8523341883)) (node (lf 8389402717) (lf 1144027563506270286) (lf 8389402717) (lf 8389402717)) (node (lf 3326211) (lf 7674674287159932289060) (lf 3326211) (lf 3326211)))) (node (node (node (lf 13745036271621) (lf 3440961) (lf 129756331606096) (lf 13745036271621)) (node (lf 10847144904496058220550) (lf 5829855753602429288464) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 128106595147913) (lf 9298059819944828796958) (lf 128106595147913) (lf 128106595147913)) (node (lf 16040911015) (lf 12348710968) (lf 16040911015) (lf 16040911015))) (node (node (lf 43432789811215) (lf 3482023) (lf 43432789811215) (lf 43432789811215)) (node (lf 16040419471) (lf 9298113855443775946768) (lf 16040419471) (lf 16040419471)) (node (lf 44535523123217) (lf 1144008871808286764) (lf 44535523123217) (lf 44535523123217)) (node (lf 17114718439) (lf 720657313769357326) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 107213926793244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 4228276263) (lf 9371864807339775852568) (lf 4228276263) (lf 4228276263)) (node (lf 2023623) (lf 954875276826345530) (lf 2023623) (lf 2023623)) (node (lf 8389615675) (lf 828755800662409258) (lf 8389615675) (lf 8389615675))) (node (node (lf 10671579275) (lf 107214463778868) (lf 10671579275) (lf 10671579275)) (node (lf 175926222979120) (lf 1144019866924613660) (lf 175926222979120) (lf 175926222979120)) (node (lf 778271) (lf 1004417075240370184) (lf 778271) (lf 778271)) (node (lf 3277077) (lf 101166210285606) (lf 3277077) (lf 3277077))))) (node (node (node (node (lf 1138823) (lf 3260709) (lf 11945787440) (lf 1138823)) (node (lf 105014032031887) (lf 113262784528442) (lf 105014032031887) (lf 105014032031887)) (node (lf 117111747322053) (lf 139646433230876) (lf 117111747322053) (lf 117111747322053)) (node (lf 1990887) (lf 101165807853624) (lf 1990887) (lf 1990887))) (node (node (lf 110510650499205) (lf 3211601) (lf 110510650499205) (lf 110510650499205)) (node (lf 31338833158153) (lf 6198817656675055681552) (lf 31338833158153) (lf 31338833158153)) (node (lf 13893214411) (lf 7084360464600666636328) (lf 13893214411) (lf 13893214411)) (node (lf 7449960491) (lf 16376389748) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 3359103) (lf 113810124955783) (lf 113810124955783)) (node (lf 1466419) (lf 711652307900809240) (lf 1466419) (lf 1466419)) (node (lf 696403) (lf 864790088797077556) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 127552879132686) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893331) (lf 138549404860444) (lf 10268893331) (lf 10268893331)) (node (lf 3825639465) (lf 774711497837576220) (lf 3825639465) (lf 3825639465)) (node (lf 761931) (lf 7600977398250670227520) (lf 761931) (lf 761931)) (node (lf 16980484317) (lf 15570567272) (lf 16980484317) (lf 16980484317)))) (node (node (node (lf 1122437) (lf 3211569) (lf 101167015591986) (lf 1122437)) (node (lf 303139) (lf 927848738507571264) (lf 303139) (lf 303139)) (node (lf 6912811079) (lf 9297933719155262193694) (lf 6912811079) (lf 6912811079)) (node (lf 7315693605) (lf 14966620196) (lf 7315693605) (lf 7315693605))) (node (node (lf 5033287691) (lf 3490139) (lf 5033287691) (lf 5033287691)) (node (lf 128104447385737) (lf 774698307187736592) (lf 128104447385737) (lf 128104447385737)) (node (lf 15906480331) (lf 864783493874843688) (lf 15906480331) (lf 15906480331)) (node (lf 13429788191944845590572) (lf 1044923083607834632) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 88520417992841) (lf 954870333050617872) (lf 88520417992841) (lf 88520417992841)) (node (lf 64324987412517) (lf 9297933715856727310360) (lf 64324987412517) (lf 64324987412517)) (node (lf 134704738771093) (lf 7822320306140008218676) (lf 134704738771093) (lf 134704738771093)) (node (lf 68727329169461) (lf 9932505108) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 101715094462613) (lf 86867861594142) (lf 101715094462613) (lf 101715094462613)) (node (lf 34638576115755) (lf 927836086473162780) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056415) (lf 954873078608461896) (lf 2056415) (lf 2056415)) (node (lf 17114833089) (lf 93469494558756) (lf 17114833089) (lf 17114833089)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 8781587028970692018232) (lf 9597689991)) (node (lf 125905692598437) (lf 954876383787122766) (lf 125905692598437) (lf 125905692598437)) (node (lf 44535120437257) (lf 86867861520414) (lf 44535120437257) (lf 44535120437257)) (node (lf 7449944167) (lf 1099000916034355242) (lf 7449944167) (lf 7449944167))) (node (node (lf 13758505093) (lf 3211625) (lf 13758505093) (lf 13758505093)) (node (lf 59926403964965) (lf 7379562399781945344016) (lf 59926403964965) (lf 59926403964965)) (node (lf 131405532717199) (lf 7084360466799689891884) (lf 131405532717199) (lf 131405532717199)) (node (lf 130307497500845) (lf 97865662087176) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 12013756563) (lf 864780748853870616) (lf 12013756563) (lf 12013756563)) (node (lf 134702591025301) (lf 83569326637080) (lf 134702591025301) (lf 134702591025301)) (node (lf 12617996333166321254422) (lf 918839882200645690) (lf 12617996333166321254422) (lf 12617996333166321254422)) (node (lf 17114783975) (lf 855774099891798052) (lf 17114783975) (lf 17114783975))) (node (node (lf 7969822190145161576596) (lf 94562496757804) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 12953575583) (lf 112155286781980) (lf 12953575583) (lf 12953575583)) (node (lf 6241820701) (lf 1144052852273938528) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 107763145932836) (lf 3211529) (lf 3211529)))) (node (node (node (lf 40134926016521) (lf 3547567) (lf 130857453863016) (lf 40134926016521)) (node (lf 15503515783) (lf 7822104113566684741648) (lf 15503515783) (lf 15503515783)) (node (lf 119310502109321) (lf 927828391100006430) (lf 119310502109321) (lf 119310502109321)) (node (lf 1908841) (lf 936849883133509688) (lf 1908841) (lf 1908841))) (node (node (lf 9961593089371192508422) (lf 3252619) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040583311) (lf 9372080975723843518480) (lf 16040583311) (lf 16040583311)) (node (lf 53331750395921) (lf 7822284272944942678060) (lf 53331750395921) (lf 53331750395921)) (node (lf 2089199) (lf 855771899660582926) (lf 2089199) (lf 2089199))) (node (node (lf 117110136283283) (lf 107214463729692) (lf 117110136283283) (lf 117110136283283)) (node (lf 1396146674166186006) (lf 9371900836136794882072) (lf 1396146674166186006) (lf 1396146674166186006)) (node (lf 1777753) (lf 954876376337989690) (lf 1777753) (lf 1777753)) (node (lf 17114833147) (lf 1310768) (lf 17114833147) (lf 17114833147))) (node (node (lf 1279072873654468628) (lf 927840490224205876) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 106115624272032) (lf 109957605818396) (lf 106115624272032) (lf 106115624272032)) (node (lf 12986944728738600517712) (lf 950360685974847502) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3490073) (lf 114360350015526) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 1335435) (lf 3211559) (lf 12751192112) (lf 1335435)) (node (lf 8191210140627843072142) (lf 13087014970) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 117111478853765) (lf 756691602709479454) (lf 117111478853765) (lf 117111478853765)) (node (lf 1925283) (lf 1826976) (lf 1925283) (lf 1925283))) (node (node (lf 92919001391241) (lf 3391829) (lf 92919001391241) (lf 92919001391241)) (node (lf 57728186064937) (lf 9297870661063897497616) (lf 57728186064937) (lf 57728186064937)) (node (lf 13893197963) (lf 9297969753449839362088) (lf 13893197963) (lf 13893197963)) (node (lf 15906726091) (lf 1062977070374420584) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3473791) (lf 1187857) (lf 1187857)) (node (lf 92487031319405306755432466) (lf 9297870665461944008728) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1745107) (lf 954862082686664756) (lf 1745107) (lf 1745107)) (node (lf 16577880243) (lf 747685509006147604) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 810737553727979550) (lf 10671546503) (lf 10671546503)) (node (lf 4362543129) (lf 900812289282998300) (lf 4362543129) (lf 4362543129)) (node (lf 1007699) (lf 9371864829330008408128) (lf 1007699) (lf 1007699)) (node (lf 1720444884831944766) (lf 1044942876427747396) (lf 1720444884831944766) (lf 1720444884831944766)))) (node (node (node (lf 1220741) (lf 3162419) (lf 129754318340146) (lf 1220741)) (node (lf 1351843) (lf 105564055797824) (lf 1351843) (lf 1351843)) (node (lf 15503794375) (lf 7379508364282998194206) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 950360687585460262) (lf 15906709733) (lf 15906709733))) (node (node (lf 1269899) (lf 3440993) (lf 1269899) (lf 1269899)) (node (lf 1044928033423917192) (lf 7084360451406527102992) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 15906513101) (lf 7600959370658021179432) (lf 15906513101) (lf 15906513101)) (node (lf 16980484331) (lf 6789140484234552836104) (lf 16980484331) (lf 16980484331))) (node (node (lf 14026940553) (lf 1144021517400522768) (lf 14026940553) (lf 14026940553)) (node (lf 64325255864341) (lf 7379508360984463310872) (lf 64325255864341) (lf 64325255864341)) (node (lf 134704470204565) (lf 7822338320538517733428) (lf 134704470204565) (lf 134704470204565)) (node (lf 134706483601589) (lf 101165002326036) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 88520954912905) (lf 810740302842593320) (lf 88520954912905) (lf 88520954912905)) (node (lf 1564735) (lf 1144008871808172060) (lf 1564735) (lf 1564735)) (node (lf 1728667) (lf 927853679867445324) (lf 1728667) (lf 1728667)) (node (lf 3162371) (lf 936838887815643172) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10134610055) (lf 3391803) (lf 129755123646526) (lf 10134610055)) (node (lf 125906229502117) (lf 116561319559252) (lf 125906229502117) (lf 125906229502117)) (node (lf 99135754527527676485877828) (lf 7527136360068471586846) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449927719) (lf 778288) (lf 7449927719) (lf 7449927719))) (node (node (lf 112159850840196) (lf 3195245) (lf 112159850840196) (lf 112159850840196)) (node (lf 15906218155) (lf 9298023783451228373008) (lf 15906218155) (lf 15906218155)) (node (lf 8781650092566125297806) (lf 810742497369554988) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 69826438324303) (lf 107761266884616) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 46731190509587) (lf 83569326710808) (lf 46731190509587) (lf 46731190509587)) (node (lf 1098979476296319124) (lf 7527136356769936703512) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 2023641) (lf 1135012667535654970) (lf 2023641) (lf 2023641)) (node (lf 206715971502136) (lf 1071946882005975076) (lf 206715971502136) (lf 206715971502136))) (node (node (lf 1269787) (lf 94568939520044) (lf 1269787) (lf 1269787)) (node (lf 139650863194270) (lf 138546787074076) (lf 139650863194270) (lf 139650863194270)) (node (lf 14832804045) (lf 1004392885984198664) (lf 14832804045) (lf 14832804045)) (node (lf 3162383) (lf 130852890460196) (lf 3162383) (lf 3162383)))) (node (node (node (lf 79791760605864921497911300) (lf 3260741) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31338833174565) (lf 756683904920027152) (lf 31338833174565) (lf 31338833174565)) (node (lf 128107132035209) (lf 9371900839435329765406) (lf 128107132035209) (lf 128107132035209)) (node (lf 7047258153) (lf 14966833214) (lf 7047258153) (lf 7047258153))) (node (node (lf 9731956875) (lf 3449251) (lf 9731956875) (lf 9731956875)) (node (lf 130854635782286) (lf 810731499300290584) (lf 130854635782286) (lf 130854635782286)) (node (lf 12396644407632502259728) (lf 900814489917128748) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 1958125) (lf 1062937482520002574) (lf 1958125) (lf 1958125))) (node (node (lf 117110136283269) (lf 13086703644) (lf 117110136283269) (lf 117110136283269)) (node (lf 4362543157) (lf 756691601501437980) (lf 4362543157) (lf 4362543157)) (node (lf 5973385241) (lf 116554675683386) (lf 5973385241) (lf 5973385241)) (node (lf 17114816747) (lf 127554087092272) (lf 17114816747) (lf 17114816747))) (node (node (lf 1302559) (lf 954870335466537012) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 954875276826345500) (lf 1630403) (lf 1630403)) (node (lf 1585320401457315920) (lf 1004410478573158414) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3440925) (lf 134151559610406) (lf 3440925) (lf 3440925)))))) (node (node (node (node (node (lf 90119) (lf 3440927) (lf 104465013653546) (lf 90119)) (node (lf 86441664369572064459407374) (lf 1144021519816441908) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 42336097181701) (lf 113256140750876) (lf 42336097181701) (lf 42336097181701)) (node (lf 106994141370981130044981282) (lf 14161182740) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 92918464454791) (lf 3424585) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128487) (lf 900799095143366672) (lf 57727649128487) (lf 57727649128487)) (node (lf 8560262138234951729288) (lf 7084324435803647606824) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 15638241481) (lf 14966980688) (lf 15638241481) (lf 15638241481))) (node (node (lf 10671497359) (lf 3219847) (lf 10671497359) (lf 10671497359)) (node (lf 35737416572945) (lf 927825091356753944) (lf 35737416572945) (lf 35737416572945)) (node (lf 114912858284177) (lf 927836087681400876) (lf 114912858284177) (lf 114912858284177)) (node (lf 1941737) (lf 93468018163726) (lf 1941737) (lf 1941737))) (node (node (lf 954862087250813060) (lf 112155286855708) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 4362543129) (lf 900806791724777500) (lf 4362543129) (lf 4362543129)) (node (lf 5973286937) (lf 1144052852273938490) (lf 5973286937) (lf 5973286937)) (node (lf 1711436586065756252) (lf 12349341752) (lf 1711436586065756252) (lf 1711436586065756252)))) (node (node (node (lf 1089541) (lf 3162411) (lf 15972810800) (lf 1089541)) (node (lf 106113677861009) (lf 139646432919587) (lf 106113677861009) (lf 106113677861009)) (node (lf 8412670172896167502018) (lf 9297915704756752678942) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1876069) (lf 116012436684880) (lf 1876069) (lf 1876069))) (node (node (lf 7379382255801213173892) (lf 3408215) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 92919941079177) (lf 7600815242275805528080) (lf 92919941079177) (lf 92919941079177)) (node (lf 59929625501773) (lf 954855485616898088) (lf 59929625501773) (lf 59929625501773)) (node (lf 16846250155) (lf 78074452492296) (lf 16846250155) (lf 16846250155))) (node (node (lf 1225005488064806920) (lf 711647910458277904) (lf 1225005488064806920) (lf 1225005488064806920)) (node (lf 1089970077883973778) (lf 7084306412609045069848) (lf 1089970077883973778) (lf 1089970077883973778)) (node (lf 64327135043605) (lf 7527136372163099492404) (lf 64327135043605) (lf 64327135043605)) (node (lf 7852679253) (lf 1098966279941685268) (lf 7852679253) (lf 7852679253))) (node (node (lf 10330428896601853558792) (lf 878307491057238046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 106115288604825) (lf 1134999473395925020) (lf 106115288604825) (lf 106115288604825)) (node (lf 104576584825608356753915930) (lf 9298113881832055013440) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17114816703) (lf 1062977066146562152) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 13221798021) (lf 3326259) (lf 127555697705016) (lf 13221798021)) (node (lf 29140078370853) (lf 1144019869408149568) (lf 29140078370853) (lf 29140078370853)) (node (lf 8486430125394151096454) (lf 9297969747952281223198) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 1004417077253636134) (lf 15906676933) (lf 15906676933))) (node (node (lf 13624270987) (lf 3162467) (lf 13624270987) (lf 13624270987)) (node (lf 10994736873683535806474) (lf 900799095143612432) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8707854109071898132676) (lf 927833888658145320) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16980484325) (lf 91268592222216) (lf 16980484325) (lf 16980484325))) (node (node (lf 3422724115) (lf 774702703288090648) (lf 3422724115) (lf 3422724115)) (node (lf 101716973740181) (lf 9297969744653746339864) (lf 101716973740181) (lf 101716973740181)) (node (lf 9003002017000365523092) (lf 954862083492184116) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 1135041812513980628) (lf 129752305074196) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 119309428007061) (lf 900812295390167080) (lf 119309428007061) (lf 119309428007061)) (node (lf 8523358271) (lf 927840484519739420) (lf 8523358271) (lf 8523358271)) (node (lf 1810525) (lf 9372081008709192351820) (lf 1810525) (lf 1810525)) (node (lf 3260675) (lf 9002812838871671652388) (lf 3260675) (lf 3260675)))) (node (node (node (lf 7305658333200028598407) (lf 3350935) (lf 129755526299716) (lf 7305658333200028598407)) (node (lf 8412526040113556504708) (lf 139651063988320) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 128106595147973) (lf 9371810767442782191646) (lf 128106595147973) (lf 128106595147973)) (node (lf 15638257831) (lf 116012436029488) (lf 15638257831) (lf 15638257831))) (node (node (lf 1171471) (lf 3244399) (lf 1171471) (lf 1171471)) (node (lf 16040419495) (lf 7822347307946563190800) (lf 16040419495) (lf 16040419495)) (node (lf 53331750412365) (lf 954857684640153644) (lf 53331750412365) (lf 53331750412365)) (node (lf 1648386740300070990) (lf 134149546344456) (lf 1648386740300070990) (lf 1648386740300070990))) (node (node (lf 46731190509573) (lf 92369915805724) (lf 46731190509573) (lf 46731190509573)) (node (lf 3825623079) (lf 9371846792941266337816) (lf 3825623079) (lf 3825623079)) (node (lf 1827015) (lf 1135017065582231610) (lf 1827015) (lf 1827015)) (node (lf 8523849851) (lf 1044926383753330726) (lf 8523849851) (lf 8523849851))) (node (node (lf 2080595987) (lf 1135014320024813612) (lf 2080595987) (lf 2080595987)) (node (lf 175926223028280) (lf 954868679756480540) (lf 175926223028280) (lf 175926223028280)) (node (lf 794719) (lf 14161084424) (lf 794719) (lf 794719)) (node (lf 3522833) (lf 11140464678) (lf 3522833) (lf 3522833))))) (node (node (node (node (lf 1204357) (lf 3178789) (lf 129753781469226) (lf 1204357)) (node (lf 88521357582479) (lf 107215269134394) (lf 88521357582479) (lf 88521357582479)) (node (lf 97926681079912863791333380) (lf 1135023662652096540) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1876163) (lf 122606553661476) (lf 1876163) (lf 1876163))) (node (node (lf 110512261111943) (lf 3359055) (lf 110512261111943) (lf 110512261111943)) (node (lf 31339370061861) (lf 79171279880208) (lf 31339370061861) (lf 31339370061861)) (node (lf 5302231115) (lf 774711501327269928) (lf 5302231115) (lf 5302231115)) (node (lf 1925227) (lf 15839518828) (lf 1925227) (lf 1925227))) (node (node (lf 113810124955787) (lf 3441021) (lf 113810124955787) (lf 113810124955787)) (node (lf 1369129474381414416) (lf 1143997876691763224) (lf 1369129474381414416) (lf 1369129474381414416)) (node (lf 14027432081) (lf 1135001672419639340) (lf 14027432081) (lf 14027432081)) (node (lf 130857723298000) (lf 104463134605326) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 188435) (lf 116561319460892) (lf 188435) (lf 188435)) (node (lf 466969) (lf 86867861291036) (lf 466969) (lf 466969)) (node (lf 14564270233) (lf 900825485033406528) (lf 14564270233) (lf 14564270233)) (node (lf 16980599021) (lf 12751994942) (lf 16980599021) (lf 16980599021)))) (node (node (node (lf 2483200005) (lf 3326251) (lf 1044949469739221040) (lf 2483200005)) (node (lf 105563922088080) (lf 900827140743299136) (lf 105563922088080) (lf 105563922088080)) (node (lf 8412670172895966150788) (lf 7084324430306089467934) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7047258149) (lf 122606552743972) (lf 7047258149) (lf 7047258149))) (node (node (lf 7379454317793767399556) (lf 3391835) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 128104447402121) (lf 774698304637599760) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432139) (lf 7527136365566029725736) (lf 14027432139) (lf 14027432139)) (node (lf 68726792478797) (lf 10738532360) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 9731956873) (lf 107212047859728) (lf 9731956873) (lf 9731956873)) (node (lf 31339638579221) (lf 7084324427007554584600) (lf 31339638579221) (lf 31339638579221)) (node (lf 134705007239381) (lf 9298023803242437673012) (lf 134705007239381) (lf 134705007239381)) (node (lf 8389566517) (lf 9002749779680795328532) (lf 8389566517) (lf 8389566517))) (node (node (lf 10330573028832560988168) (lf 954870333990141982) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 101716906541208) (lf 864785690750451740) (lf 101716906541208) (lf 101716906541208)) (node (lf 2056413) (lf 9372081002112122585152) (lf 2056413) (lf 2056413)) (node (lf 140204578889919) (lf 91270471270436) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 4764803079) (lf 3522869) (lf 8707718987882426777656) (lf 4764803079)) (node (lf 88255274414891845003001860) (lf 1144024269602144328) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 40136939708425) (lf 918821190502924318) (lf 40136939708425) (lf 40136939708425)) (node (lf 15369543845) (lf 1004410480452206634) (lf 15369543845) (lf 15369543845))) (node (node (lf 13758505099) (lf 3309923) (lf 13758505099) (lf 13758505099)) (node (lf 1417261) (lf 79171280125968) (lf 1417261) (lf 1417261)) (node (lf 100949364644900102929465414) (lf 1144006672785342504) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16980484269) (lf 9127198728) (lf 16980484269) (lf 16980484269))) (node (node (lf 12013707411) (lf 89620398686232) (lf 12013707411) (lf 12013707411)) (node (lf 134702322573461) (lf 918817891968040984) (lf 134702322573461) (lf 134702322573461)) (node (lf 680007) (lf 1144013269855109172) (lf 680007) (lf 680007)) (node (lf 9298262528114529304756) (lf 90170691289124) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 119309428007049) (lf 107213658783784) (lf 119309428007049) (lf 119309428007049)) (node (lf 69823216705567) (lf 1144013269854748700) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 1135023662652194900) (lf 6510321693) (lf 6510321693)) (node (lf 3350935) (lf 8560118002699601379364) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133315338245) (lf 3473729) (lf 130855843250256) (lf 40133315338245)) (node (lf 11342766215) (lf 6641512492847125954576) (lf 11342766215) (lf 11342766215)) (node (lf 128107132035269) (lf 9371846796239801221150) (lf 128107132035269) (lf 128107132035269)) (node (lf 16577781927) (lf 14161477688) (lf 16577781927) (lf 16577781927))) (node (node (lf 43432789794827) (lf 3359091) (lf 43432789794827) (lf 43432789794827)) (node (lf 12819161231) (lf 9371900831738748370960) (lf 12819161231) (lf 12819161231)) (node (lf 53331750412305) (lf 7379562415175108132908) (lf 53331750412305) (lf 53331750412305)) (node (lf 16040911055) (lf 738678309348737038) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371454885892) (lf 98959536447516) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 3422871575) (lf 927825092565123096) (lf 3422871575) (lf 3422871575)) (node (lf 1630359) (lf 112156629106746) (lf 1630359) (lf 1630359)) (node (lf 8523833459) (lf 11409817642) (lf 8523833459) (lf 8523833459))) (node (node (lf 86871821664394) (lf 864790095440904244) (lf 86871821664394) (lf 86871821664394)) (node (lf 12953575609) (lf 918844280247222300) (lf 12953575609) (lf 12953575609)) (node (lf 1827023) (lf 1044957718224109576) (lf 1827023) (lf 1827023)) (node (lf 3375385) (lf 7674674288259443916838) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 1204359) (lf 3309861) (lf 12348489776) (lf 1204359)) (node (lf 8191075032088930599054) (lf 116559171977274) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 125907840344261) (lf 1144052852273938460) (lf 125907840344261) (lf 125907840344261)) (node (lf 1892547) (lf 122607895838776) (lf 1892547) (lf 1892547))) (node (node (lf 92919001325701) (lf 3244369) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999397) (lf 711647909854298128) (lf 57728185999397) (lf 57728185999397)) (node (lf 15772262603) (lf 7379508369780556333096) (lf 15772262603) (lf 15772262603)) (node (lf 7181262891) (lf 1044957721847988286) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3383707) (lf 13892706439) (lf 13892706439)) (node (lf 3959857203) (lf 7084261376612771282968) (lf 3959857203) (lf 3959857203)) (node (lf 680003) (lf 900818886352912436) (lf 680003) (lf 680003)) (node (lf 16846332147) (lf 129751902421006) (lf 16846332147) (lf 16846332147))) (node (node (lf 10671562903) (lf 138551552344092) (lf 10671562903) (lf 10671562903)) (node (lf 3825639449) (lf 810740295393411100) (lf 3825639449) (lf 3825639449)) (node (lf 1007709) (lf 7822338327135587500096) (lf 1007709) (lf 1007709)) (node (lf 1139548161054703836) (lf 15839002732) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 10000343173) (lf 3244337) (lf 9002839868166017318962) (lf 10000343173)) (node (lf 319523) (lf 954868685058244672) (lf 319523) (lf 319523)) (node (lf 5302181895) (lf 9371720695450234617886) (lf 5302181895) (lf 5302181895)) (node (lf 7852564549) (lf 1004407181514620964) (lf 7852564549) (lf 7852564549))) (node (node (lf 2885902347) (lf 3318163) (lf 2885902347) (lf 2885902347)) (node (lf 128105521160329) (lf 9297933711458680799248) (lf 128105521160329) (lf 128105521160329)) (node (lf 130306155323589) (lf 9298023796645367906344) (lf 130306155323589) (lf 130306155323589)) (node (lf 13429720636300764741676) (lf 1098966279136378888) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 114908697059465) (lf 89619862126608) (lf 114908697059465) (lf 114908697059465)) (node (lf 64324987412501) (lf 9371720692151699734552) (lf 64324987412501) (lf 64324987412501)) (node (lf 134705007206597) (lf 900818887963639860) (lf 134705007206597) (lf 134705007206597)) (node (lf 112434676543674628493180980) (lf 6789203541226405904404) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 88520954929289) (lf 107212987695134) (lf 88520954929289) (lf 88520954929289)) (node (lf 11585104751532957909018) (lf 954857684640038940) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1826971) (lf 1135017065582428232) (lf 1826971) (lf 1826971)) (node (lf 2089153) (lf 828752495148138532) (lf 2089153) (lf 2089153)))) (node (node (node (lf 10134560903) (lf 3506487) (lf 107764890763326) (lf 10134560903)) (node (lf 99517145063557) (lf 113262784675918) (lf 99517145063557) (lf 99517145063557)) (node (lf 48933166948361) (lf 1134993975837933598) (lf 48933166948361) (lf 48933166948361)) (node (lf 7047274567) (lf 122607894986800) (lf 7047274567) (lf 7047274567))) (node (node (lf 13758734481) (lf 3309929) (lf 13758734481) (lf 13758734481)) (node (lf 59926672416805) (lf 7600923328666862616592) (lf 59926672416805) (lf 59926672416805)) (node (lf 131405532684431) (lf 7379508371979579588652) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104127393965) (lf 101164197019656) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 7748434236364146507923) (lf 878307490654584856) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 134702322458773) (lf 1134990677303050264) (lf 134702322458773) (lf 134702322458773)) (node (lf 1777875) (lf 927847081589604410) (lf 1777875) (lf 1777875)) (node (lf 139654554599654) (lf 936838893184614436) (lf 139654554599654) (lf 139654554599654))) (node (node (lf 7969822186296669536392) (lf 107213926907948) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 17114341567) (lf 113254932627484) (lf 17114341567) (lf 17114341567)) (node (lf 8389369933) (lf 122605076635662) (lf 8389369933) (lf 8389369933)) (node (lf 3227913) (lf 114360215797796) (lf 3227913) (lf 3227913)))) (node (node (node (lf 40134926082057) (lf 3178821) (lf 130857722298476) (lf 40134926082057)) (node (lf 1035920284480454790) (lf 684626314640162832) (lf 1035920284480454790) (lf 1035920284480454790)) (node (lf 128106595131529) (lf 9298086841542593069086) (lf 128106595131529) (lf 128106595131529)) (node (lf 7047274569) (lf 1044957721445335096) (lf 7047274569) (lf 7047274569))) (node (node (lf 9961593097067841052682) (lf 3375481) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 104465014505614) (lf 711652306021744664) (lf 104465014505614) (lf 104465014505614)) (node (lf 53331750363153) (lf 864785692898099244) (lf 53331750363153) (lf 53331750363153)) (node (lf 1958095) (lf 882793497424855054) (lf 1958095) (lf 1958095))) (node (node (lf 99516071190661) (lf 3892600860) (lf 99516071190661) (lf 99516071190661)) (node (lf 1396149973103722518) (lf 1134990677303361560) (lf 1396149973103722518) (lf 1396149973103722518)) (node (lf 6510288981) (lf 113256140750906) (lf 6510288981) (lf 6510288981)) (node (lf 16980599027) (lf 104464342564912) (lf 16980599027) (lf 16980599027))) (node (node (lf 156136825397274) (lf 927848737702264884) (lf 156136825397274) (lf 156136825397274)) (node (lf 565315) (lf 1135017065582231580) (lf 565315) (lf 565315)) (node (lf 12986944728738600517712) (lf 1004403881503293454) (lf 12986944728738600517712) (lf 12986944728738600517712)) (node (lf 3522841) (lf 127554489745446) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 1597579) (lf 3227943) (lf 13153894448) (lf 1597579)) (node (lf 8191210140077751713934) (lf 138546787074083) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 125907571875973) (lf 7084306415907579953182) (lf 125907571875973) (lf 125907571875973)) (node (lf 1990851) (lf 116011228725310) (lf 1990851) (lf 1990851))) (node (node (lf 110511187435657) (lf 3424597) (lf 110511187435657) (lf 110511187435657)) (node (lf 57727649128457) (lf 6346436645261274316816) (lf 57727649128457) (lf 57727649128457)) (node (lf 8634004080183119200394) (lf 864783491727310888) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15906726059) (lf 1099005867393450088) (lf 15906726059) (lf 15906726059))) (node (node (lf 26939175854089) (lf 3506559) (lf 26939175854089) (lf 26939175854089)) (node (lf 133602810945683) (lf 9371657641756916432920) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728707) (lf 98962489425972) (lf 1728707) (lf 1728707)) (node (lf 16846315699) (lf 87970862727188) (lf 16846315699) (lf 16846315699))) (node (node (lf 711652314142883974) (lf 86865915363358) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3825541145) (lf 918826688060915740) (lf 3825541145) (lf 3825541145)) (node (lf 679963) (lf 927847082797678656) (lf 679963) (lf 679963)) (node (lf 1720444884026638398) (lf 1062957274937262148) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1351813) (lf 3195187) (lf 134152364916786) (lf 1351813)) (node (lf 1368227) (lf 105559559266368) (lf 1368227) (lf 1368227)) (node (lf 13490512007) (lf 7527082316872943042590) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 1004403883113906214) (lf 16443580645) (lf 16443580645))) (node (node (lf 1400971) (lf 3473761) (lf 1400971) (lf 1400971)) (node (lf 1044936279962468488) (lf 7822230214356251344912) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 130306960629957) (lf 9298059825442386935848) (lf 130306960629957) (lf 130306960629957)) (node (lf 15906726093) (lf 90169080578056) (lf 15906726093) (lf 15906726093))) (node (node (lf 14027071633) (lf 89620398440472) (lf 14027071633) (lf 14027071633)) (node (lf 64324987297813) (lf 7527082313574408159256) (lf 64324987297813) (lf 64324987297813)) (node (lf 9003002018649834406084) (lf 9298077846437966217268) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 139104664461525) (lf 9002839851673342902292) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 101715631349909) (lf 92363473502248) (lf 101715631349909) (lf 101715631349909)) (node (lf 4362592315) (lf 98959939239964) (lf 4362592315) (lf 4362592315)) (node (lf 2056395) (lf 954875277631717452) (lf 2056395) (lf 2056395)) (node (lf 3187075) (lf 1044925280483147812) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11208351879) (lf 3440955) (lf 130854635290686) (lf 11208351879)) (node (lf 6641602578041397330052) (lf 1135023667417153620) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 99135164195684672269221896) (lf 7600923336363444011038) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 6912794663) (lf 1826864) (lf 6912794663) (lf 6912794663))) (node (node (lf 918828891648376964) (lf 3244397) (lf 918828891648376964) (lf 918828891648376964)) (node (lf 15906218149) (lf 9371810759746200797200) (lf 15906218149) (lf 15906218149)) (node (lf 8781650092566125265038) (lf 9297969755648862617644) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 69826438291535) (lf 114358336749576) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 15944596496389) (lf 107212585041944) (lf 15944596496389) (lf 15944596496389)) (node (lf 9002839869819446395028) (lf 7822284261949826400280) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 1777815) (lf 1144019866924613690) (lf 1777815) (lf 1777815)) (node (lf 206715971371064) (lf 91270202916902) (lf 206715971371064) (lf 206715971371064))) (node (node (lf 2080612379) (lf 107213927219244) (lf 2080612379) (lf 2080612379)) (node (lf 1581121) (lf 139646432919580) (lf 1581121) (lf 1581121)) (node (lf 16980353237) (lf 1004393985495842824) (lf 16980353237) (lf 16980353237)) (node (lf 3244303) (lf 134151425392676) (lf 3244303) (lf 3244303)))) (node (node (node (lf 79791760605869319544422404) (lf 3293509) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 22542605918217) (lf 774698303697944592) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107668906121) (lf 1134993975838244894) (lf 128107668906121) (lf 128107668906121)) (node (lf 7047028777) (lf 14161576004) (lf 7047028777) (lf 7047028777))) (node (node (lf 113809185431691) (lf 3473785) (lf 113809185431691) (lf 113809185431691)) (node (lf 130854635749518) (lf 83566776254488) (lf 130854635749518) (lf 130854635749518)) (node (lf 114912858317001) (lf 9298059827641410191404) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040960209) (lf 1098966279539032078) (lf 16040960209) (lf 16040960209))) (node (node (lf 810731505810817156) (lf 105564055535644) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3825639465) (lf 774706000279355420) (lf 3825639465) (lf 3825639465)) (node (lf 6510288969) (lf 1135023662652096570) (lf 6510288969) (lf 6510288969)) (node (lf 1144052860663513322) (lf 129753110380592) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 10551960965571011592206) (lf 98966986031156) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 112156629106716) (lf 1663171) (lf 1663171)) (node (lf 843877) (lf 1004417075643023374) (lf 843877) (lf 843877)) (node (lf 3490077) (lf 8560226090190170095654) (lf 3490077) (lf 3490077)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3473695) (lf 107763548586026) (lf 77978150488493595035746308)) (node (lf 88521357615255) (lf 105557411708963) (lf 88521357615255) (lf 88521357615255)) (node (lf 55531042054213) (lf 1135020364117164060) (lf 55531042054213) (lf 55531042054213)) (node (lf 1892581) (lf 14966489108) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499207) (lf 3457353) (lf 110510650499207) (lf 110510650499207)) (node (lf 31338833174537) (lf 918813493921284112) (lf 31338833174537) (lf 31338833174537)) (node (lf 8560262142083443769480) (lf 7379472340983537303592) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15638241449) (lf 15570985064) (lf 15638241449) (lf 15638241449))) (node (node (lf 113810124972175) (lf 3375485) (lf 113810124972175) (lf 113810124972175)) (node (lf 11215908654132547092496) (lf 954846689523630104) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 14027448465) (lf 954857685445673004) (lf 14027448465) (lf 14027448465)) (node (lf 15906709713) (lf 9529851918) (lf 15906709713) (lf 15906709713))) (node (node (lf 1237015) (lf 112163272884252) (lf 1237015) (lf 1237015)) (node (lf 532537) (lf 918821190502694940) (lf 532537) (lf 532537)) (node (lf 729113) (lf 7527172407557188288576) (lf 729113) (lf 729113)) (node (lf 1711436586065690716) (lf 1044936279357980728) (lf 1711436586065690716) (lf 1711436586065690716)))) (node (node (node (lf 1409359877) (lf 3195179) (lf 16375513136) (lf 1409359877)) (node (lf 864779649745617040) (lf 139648916504634) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 7822338331541218279556) (lf 9371702681051725103134) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315726437) (lf 127558315409512) (lf 7315726437) (lf 7315726437))) (node (node (lf 7379454313395251101828) (lf 3424599) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 128104447402149) (lf 756683908678221840) (lf 128104447402149) (lf 128104447402149)) (node (lf 100344827939109294114947140) (lf 92365419659304) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 15772246187) (lf 81372987424776) (lf 15772246187) (lf 15772246187))) (node (node (lf 1225023080250851336) (lf 756694357259911184) (lf 1225023080250851336) (lf 1225023080250851336)) (node (lf 133052920774802) (lf 756688306724732952) (lf 133052920774802) (lf 133052920774802)) (node (lf 102762974726248130400632900) (lf 7600923348458071916596) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679221) (lf 6567779561946705330196) (lf 7852679221) (lf 7852679221))) (node (node (lf 10330573011789929414664) (lf 900827138461597726) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 864792845361676440) (lf 1144006672784883740) (lf 864792845361676440) (lf 864792845361676440)) (node (lf 1827037) (lf 9371900858127027437632) (lf 1827037) (lf 1827037)) (node (lf 17114783983) (lf 1071984265401319528) (lf 17114783983) (lf 17114783983)))) (node (node (node (lf 1105927) (lf 3391797) (lf 129754720993336) (lf 1105927)) (node (lf 88253503491431971867082756) (lf 1144021520621748288) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 1646665) (lf 9371756724247253647390) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 1044957720237375526) (lf 15906676901) (lf 15906676901))) (node (node (lf 11476885643) (lf 3195235) (lf 11476885643) (lf 11476885643)) (node (lf 11611234443) (lf 918813493921529872) (lf 11611234443) (lf 11611234443)) (node (lf 1695823) (lf 9371873823335123632168) (lf 1695823) (lf 1695823)) (node (lf 15906676941) (lf 8560036922513145774088) (lf 15906676941) (lf 15906676941))) (node (node (lf 3422740499) (lf 810737553325326360) (lf 3422740499) (lf 3422740499)) (node (lf 134702591025331) (lf 9371756720948718764056) (lf 134702591025331) (lf 134702591025331)) (node (lf 729171) (lf 9298113875234985246772) (lf 729171) (lf 729171)) (node (lf 1135041812513980596) (lf 134150351650836) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 101715631349897) (lf 92365419511843) (lf 101715631349897) (lf 101715631349897)) (node (lf 69823350956063) (lf 954862082686615580) (lf 69823350956063) (lf 69823350956063)) (node (lf 6510321749) (lf 954876377143345230) (lf 6510321749) (lf 6510321749)) (node (lf 3285391) (lf 101166076067876) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1122313) (lf 3375425) (lf 130855037943876) (lf 1122313)) (node (lf 1368103) (lf 1144052856904466556) (lf 1368103) (lf 1368103)) (node (lf 110514274869385) (lf 7822320294045380313118) (lf 110514274869385) (lf 110514274869385)) (node (lf 16577847527) (lf 127558314950704) (lf 16577847527) (lf 16577847527))) (node (node (lf 17043571204107) (lf 3285391) (lf 17043571204107) (lf 17043571204107)) (node (lf 12819193999) (lf 927820694518611984) (lf 12819193999) (lf 12819193999)) (node (lf 44535523155985) (lf 94564442914860) (lf 44535523155985) (lf 44535523155985)) (node (lf 17114718443) (lf 7674728314962298044424) (lf 17114718443) (lf 17114718443))) (node (node (lf 46732801187861) (lf 107213658325020) (lf 46732801187861) (lf 46732801187861)) (node (lf 4228325415) (lf 918817893310365720) (lf 4228325415) (lf 4228325415)) (node (lf 2023647) (lf 1144024264971190330) (lf 2023647) (lf 2023647)) (node (lf 8389615731) (lf 1062940782262845478) (lf 8389615731) (lf 8389615731))) (node (node (lf 3959676955) (lf 1144008874291871788) (lf 3959676955) (lf 3959676955)) (node (lf 175926223028272) (lf 105559559241756) (lf 175926223028272) (lf 175926223028272)) (node (lf 778319) (lf 14966390792) (lf 778319) (lf 778319)) (node (lf 3178773) (lf 936839987327270950) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1335429) (lf 3195173) (lf 130853293113386) (lf 1335429)) (node (lf 105014166282391) (lf 109964249595962) (lf 105014166282391) (lf 105014166282391)) (node (lf 97926681115941660810297348) (lf 1144030862041055260) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876131) (lf 122606687879206) (lf 1876131) (lf 1876131))) (node (node (lf 84122371432581) (lf 3408207) (lf 84122371432581) (lf 84122371432581)) (node (lf 26940786647049) (lf 1134986279256293392) (lf 26940786647049) (lf 26940786647049)) (node (lf 7181279307) (lf 9371720700947792756776) (lf 7181279307) (lf 7181279307)) (node (lf 7449976939) (lf 15973736558) (lf 7449976939) (lf 7449976939))) (node (node (lf 13892706443) (lf 3506557) (lf 13892706443) (lf 13892706443)) (node (lf 1369129474381381648) (lf 6346391613663047041048) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 14027399313) (lf 1144008871808598060) (lf 14027399313) (lf 14027399313)) (node (lf 7852679219) (lf 107761669537806) (lf 7852679219) (lf 7852679219))) (node (node (lf 253975) (lf 10939531292) (lf 253975) (lf 253975)) (node (lf 35737953542169) (lf 1134993975837704220) (lf 35737953542169) (lf 35737953542169)) (node (lf 119311240331416) (lf 9298059838636526469184) (lf 119311240331416) (lf 119311240331416)) (node (lf 16980549869) (lf 13154648132) (lf 16980549869) (lf 16980549869)))) (node (node (node (lf 4630683653) (lf 3506477) (lf 1062977062656868400) (lf 4630683653)) (node (lf 864779649745617040) (lf 918839888039215168) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 1630279) (lf 7822194193255813709854) (lf 1630279) (lf 1630279)) (node (lf 7852630117) (lf 1004403882979688484) (lf 7852630117) (lf 7852630117))) (node (node (lf 1138699) (lf 3440987) (lf 1138699) (lf 1138699)) (node (lf 101716168319113) (lf 7084324422609508073488) (lf 101716168319113) (lf 101716168319113)) (node (lf 130305886871749) (lf 7600923341861002149928) (lf 130305886871749) (lf 130305886871749)) (node (lf 68726792233005) (lf 855771899257929736) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 10805715087) (lf 878307490117713936) (lf 10805715087) (lf 10805715087)) (node (lf 64325255864371) (lf 7822194189957278826520) (lf 64325255864371) (lf 64325255864371)) (node (lf 134704738771141) (lf 9371810779537410097204) (lf 134704738771141) (lf 134704738771141)) (node (lf 7852564565) (lf 91269397528596) (lf 7852564565) (lf 7852564565))) (node (node (lf 10330573028832560971784) (lf 86867861331998) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 105565532782744) (lf 900814488306286620) (lf 105565532782744) (lf 105565532782744)) (node (lf 1810587) (lf 927851480844189768) (lf 1810587) (lf 1810587)) (node (lf 9408965512754617893054) (lf 7674593222366639472676) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2617368583) (lf 3359031) (lf 8781505964177399201848) (lf 2617368583)) (node (lf 88255274414894044026257412) (lf 927853686511222860) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 57729259986953) (lf 927828389891883038) (lf 57729259986953) (lf 57729259986953)) (node (lf 9003074085041038983332) (lf 1004417077522071594) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 13758734475) (lf 3342691) (lf 13758734475) (lf 13758734475)) (node (lf 26941055131685) (lf 1134986279256539152) (lf 26941055131685) (lf 26941055131685)) (node (lf 100948774286038799349235726) (lf 9372080988917983051816) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 15906480301) (lf 1044909887320358920) (lf 15906480301) (lf 15906480301))) (node (node (lf 10403111059) (lf 83567380480024) (lf 10403111059) (lf 10403111059)) (node (lf 101716973625493) (lf 927825091356999704) (lf 101716973625493) (lf 101716973625493)) (node (lf 679959) (lf 9372080995515052818484) (lf 679959) (lf 679959)) (node (lf 1135041811574325428) (lf 828752502127525924) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 6789122479188201341064) (lf 1134999476013858856) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8523341855) (lf 105557411708956) (lf 8523341855) (lf 8523341855)) (node (lf 6241820749) (lf 1144030862041153620) (lf 6241820749) (lf 6241820749)) (node (lf 3547567) (lf 9002839860469435924516) (lf 3547567) (lf 3547567)))) (node (node (node (lf 22541666230281) (lf 3506497) (lf 134154378182736) (lf 22541666230281)) (node (lf 15503532199) (lf 684626312090026000) (lf 15503532199) (lf 15503532199)) (node (lf 114912455598217) (lf 918821191845249054) (lf 114912455598217) (lf 114912455598217)) (node (lf 15503777959) (lf 14966784056) (lf 15503777959) (lf 15503777959))) (node (node (lf 43432789794823) (lf 3178869) (lf 43432789794823) (lf 43432789794823)) (node (lf 16040583335) (lf 1134986279256850448) (lf 16040583335) (lf 16040583335)) (node (lf 53331750395977) (lf 7527136367765052981292) (lf 53331750395977) (lf 53331750395977)) (node (lf 1958119) (lf 87970460073998) (lf 1958119) (lf 1958119))) (node (node (lf 99516071190675) (lf 98966985670684) (lf 99516071190675) (lf 99516071190675)) (node (lf 1396149973103820838) (lf 954846690329395224) (lf 1396149973103820838) (lf 1396149973103820838)) (node (lf 2023575) (lf 1135019264605519930) (lf 2023575) (lf 2023575)) (node (lf 8523833451) (lf 1044928582776586282) (lf 8523833451) (lf 8523833451))) (node (node (lf 156132597514260) (lf 878307492533633076) (lf 156132597514260) (lf 156132597514260)) (node (lf 12953575585) (lf 927851479636181020) (lf 12953575585) (lf 12953575585)) (node (lf 2089183) (lf 1062972116733624328) (lf 2089183) (lf 2089183)) (node (lf 3408153) (lf 8560118003799113007142) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 1597575) (lf 3326245) (lf 936849882931986480) (lf 1597575)) (node (lf 8191210140627843104918) (lf 116561319460922) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 112713432342661) (lf 6346436652957855711262) (lf 112713432342661) (lf 112713432342661)) (node (lf 1892515) (lf 1310803) (lf 1892515) (lf 1892515))) (node (node (lf 110511187370117) (lf 3342673) (lf 110511187370117) (lf 110511187370117)) (node (lf 57727112224777) (lf 7084261372214724771856) (lf 57727112224777) (lf 57727112224777)) (node (lf 13758980235) (lf 7527082322370501181480) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 1062972120760156228) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892837519) (lf 3408255) (lf 13892837519) (lf 13892837519)) (node (lf 7717953587) (lf 7526983234382605828120) (lf 7717953587) (lf 7717953587)) (node (lf 942163) (lf 918833285130829876) (lf 942163) (lf 942163)) (node (lf 16443662515) (lf 130851414065166) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893319) (lf 139648916504604) (lf 10268893319) (lf 10268893319)) (node (lf 35737953443865) (lf 92362869375004) (lf 35737953443865) (lf 35737953443865)) (node (lf 761883) (lf 918839883542921280) (lf 761883) (lf 761883)) (node (lf 2089087) (lf 15973220462) (lf 2089087) (lf 2089087)))) (node (node (node (lf 11074084997) (lf 3309873) (lf 104465550524466) (lf 11074084997)) (node (lf 352291) (lf 954870336271843392) (lf 352291) (lf 352291)) (node (lf 98531217785703672605851654) (lf 810734798238023710) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 7852564517) (lf 1044957720103157796) (lf 7852564517) (lf 7852564517))) (node (node (lf 5033517067) (lf 3375457) (lf 5033517067) (lf 5033517067)) (node (lf 828755251310133384) (lf 9371720687753653223440) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 14027432133) (lf 9371810772940340330536) (lf 14027432133) (lf 14027432133)) (node (lf 13429788191944845393964) (lf 6125057697579801018376) (lf 13429788191944845393964) (lf 13429788191944845393964))) (node (node (lf 114909770817679) (lf 79171280199696) (lf 114909770817679) (lf 114909770817679)) (node (lf 31339638464533) (lf 810731499703140376) (lf 31339638464533) (lf 31339638464533)) (node (lf 121510330671253) (lf 9298059832039456702516) (lf 121510330671253) (lf 121510330671253)) (node (lf 139104664576213) (lf 97866467393556) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 101715631349911) (lf 1135014319085289502) (lf 101715631349911) (lf 101715631349911)) (node (lf 11585104751532957843482) (lf 94564442800156) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 1728715) (lf 1144024264971386952) (lf 1728715) (lf 1728715)) (node (lf 2072769) (lf 11006246948) (lf 2072769) (lf 2072769)))) (node (node (node (lf 11208302727) (lf 3522871) (lf 114361960628286) (lf 11208302727)) (node (lf 125906229469349) (lf 1135020368882270286) (lf 125906229469349) (lf 125906229469349)) (node (lf 57729259970569) (lf 1144001175226892318) (lf 57729259970569) (lf 57729259970569)) (node (lf 7047274535) (lf 679984) (lf 7047274535) (lf 7047274535))) (node (node (lf 13758734469) (lf 3342697) (lf 13758734469) (lf 13758734469)) (node (lf 1351139264859291684) (lf 7822284257551779889168) (lf 1351139264859291684) (lf 1351139264859291684)) (node (lf 8781650092566125297862) (lf 7527082324569524437036) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 9298226494919463764140) (lf 8560117987306438590472) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 1220629) (lf 927848735823216664) (lf 1220629) (lf 1220629)) (node (lf 828761849185206420) (lf 1143997876692008984) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 1827033) (lf 954868679756480570) (lf 1827033) (lf 1827033)) (node (lf 7852597305) (lf 1044925284241702948) (lf 7852597305) (lf 7852597305))) (node (node (lf 7969822190145161576584) (lf 864785690750451747) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 140200686117023) (lf 116553870163996) (lf 140200686117023) (lf 140200686117023)) (node (lf 6241755165) (lf 1004384089891045384) (lf 6241755165) (lf 6241755165)) (node (lf 3293449) (lf 127554355527716) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3195205) (lf 134156257230956) (lf 79790579942186610048679940)) (node (lf 1384489) (lf 9371630615761105649680) (lf 1384489) (lf 1384489)) (node (lf 128107668971721) (lf 954849988864278558) (lf 128107668971721) (lf 128107668971721)) (node (lf 7047274537) (lf 12751364158) (lf 7047274537) (lf 7047274537))) (node (node (lf 9961593097067841052678) (lf 3408249) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 130854635782310) (lf 756688302966538264) (lf 130854635782310) (lf 130854635782310)) (node (lf 12396576851988690042896) (lf 9298023798844391161900) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 17114718415) (lf 936836692953399310) (lf 17114718415) (lf 17114718415))) (node (node (lf 117108257235077) (lf 10939219996) (lf 117108257235077) (lf 117108257235077)) (node (lf 1396149972701069334) (lf 1143997876692320280) (lf 1396149972701069334) (lf 1396149972701069334)) (node (lf 5973385289) (lf 1135020364117164090) (lf 5973385289) (lf 5973385289)) (node (lf 16980599019) (lf 107762877497392) (lf 16980599019) (lf 16980599019))) (node (node (lf 1279072873654468628) (lf 954862082686615587) (lf 1279072873654468628) (lf 1279072873654468628)) (node (lf 581699) (lf 1144024264971190300) (lf 581699) (lf 581699)) (node (lf 1585320401457348696) (lf 14161133582) (lf 1585320401457348696) (lf 1585320401457348696)) (node (lf 3375389) (lf 129753513033766) (lf 3375389) (lf 3375389))))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 13959299120) (lf 1335443)) (node (lf 88521357598865) (lf 138549404860474) (lf 88521357598865) (lf 88521357598865)) (node (lf 125908377247941) (lf 7527028273677414498334) (lf 125908377247941) (lf 125908377247941)) (node (lf 1990819) (lf 122608298491966) (lf 1990819) (lf 1990819))) (node (node (lf 110512261177481) (lf 3490133) (lf 110512261177481) (lf 110512261177481)) (node (lf 57728185999369) (lf 756683906128085008) (lf 57728185999369) (lf 57728185999369)) (node (lf 1679437) (lf 900812289283145768) (lf 1679437) (lf 1679437)) (node (lf 16846282987) (lf 1099008065611399276) (lf 16846282987) (lf 16846282987))) (node (node (lf 44531361898505) (lf 3539327) (lf 44531361898505) (lf 44531361898505)) (node (lf 98968060313746) (lf 6346436649659320827928) (lf 98968060313746) (lf 98968060313746)) (node (lf 1990867) (lf 1135006070465839156) (lf 1990867) (lf 1990867)) (node (lf 9224480056519836713138) (lf 10738630676) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1253401) (lf 107212987383838) (lf 1253401) (lf 1253401)) (node (lf 106115288703145) (lf 927833887449874460) (lf 106115288703145) (lf 106115288703145)) (node (lf 1007691) (lf 9298086860234290741312) (lf 1007691) (lf 1007691)) (node (lf 14093884496544365527102) (lf 1071964474192019524) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 1613957) (lf 3227955) (lf 104465953177656) (lf 1613957)) (node (lf 1400995) (lf 107215269396544) (lf 1400995) (lf 1400995)) (node (lf 15503843527) (lf 7600869293167915466782) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 14161330214) (lf 15638241477) (lf 15638241477))) (node (node (lf 1663115) (lf 3490145) (lf 1663115) (lf 1663115)) (node (lf 1044936279962452104) (lf 810727104206766096) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 14832738501) (lf 9371846801737359360040) (lf 14832738501) (lf 14832738501)) (node (lf 15906726061) (lf 8560027915313891016712) (lf 15906726061) (lf 15906726061))) (node (node (lf 114909770817673) (lf 107212584484888) (lf 114909770817673) (lf 114909770817673)) (node (lf 11363716797751741530132) (lf 7600869289869380583448) (lf 11363716797751741530132) (lf 11363716797751741530132)) (node (lf 8117540287063797563540) (lf 9371864822732938641460) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 139104664461493) (lf 104463537258516) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 119307817394325) (lf 107213658472488) (lf 119307817394325) (lf 119307817394325)) (node (lf 35738356244511) (lf 864790088797028380) (lf 35738356244511) (lf 35738356244511)) (node (lf 1663131) (lf 9371900864724097204300) (lf 1663131) (lf 1663131)) (node (lf 3195139) (lf 1071946878650023972) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13355835527) (lf 3506491) (lf 134153170223166) (lf 13355835527)) (node (lf 8412526040113757855906) (lf 138546787385379) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 99135754527523827993837576) (lf 7822284265248361283614) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 16040927463) (lf 104459175182384) (lf 16040927463) (lf 16040927463))) (node (node (lf 112161729937546) (lf 3342701) (lf 112161729937546) (lf 112161729937546)) (node (lf 129753983303844) (lf 7822320286348798918672) (lf 129753983303844) (lf 129753983303844)) (node (lf 8781650092016033906830) (lf 9371756731943835041836) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1648386740300103782) (lf 127552476479496) (lf 1648386740300103782) (lf 1648386740300103782))) (node (node (lf 29139004497941) (lf 1135014318682636312) (lf 29139004497941) (lf 29139004497941)) (node (lf 1098977826827436180) (lf 864774697781821464) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1728711) (lf 918844280247222330) (lf 1728711) (lf 1728711)) (node (lf 206715166064696) (lf 11141382182) (lf 206715166064696) (lf 206715166064696))) (node (node (lf 1946378259) (lf 1135001672419213347) (lf 1946378259) (lf 1946378259)) (node (lf 35738356228145) (lf 900825483422728220) (lf 35738356228145) (lf 35738356228145)) (node (lf 16980353229) (lf 1004396184519131144) (lf 16980353229) (lf 16980353229)) (node (lf 3293455) (lf 8560226089090658467876) (lf 3293455) (lf 3293455)))) (node (node (node (lf 79791760605869320014209030) (lf 3342661) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 57727112241189) (lf 810727101253779472) (lf 57727112241189) (lf 57727112241189)) (node (lf 8560262142083443769540) (lf 1144001175227203614) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 13282128667113555558440) (lf 14966882372) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 87420906365063) (lf 3506553) (lf 87420906365063) (lf 87420906365063)) (node (lf 35737416605737) (lf 864774695634042904) (lf 35737416605737) (lf 35737416605737)) (node (lf 14027448525) (lf 9371846803936382615596) (lf 14027448525) (lf 14027448525)) (node (lf 1958121) (lf 738668407435853838) (lf 1958121) (lf 1958121))) (node (node (lf 954846693886673028) (lf 107215269134364) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 3825639449) (lf 810734797835190300) (lf 3825639449) (lf 3825639449)) (node (lf 794713) (lf 1144030862041055290) (lf 794713) (lf 794713)) (node (lf 2072701) (lf 134151156957232) (lf 2072701) (lf 2072701))) (node (node (lf 10551960982613777399830) (lf 107214464090164) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 1613893) (lf 1135019264605519900) (lf 1613893) (lf 1613893)) (node (lf 876645) (lf 1062972117136277518) (lf 876645) (lf 876645)) (node (lf 3522845) (lf 11408900138) (lf 3522845) (lf 3522845)))))))
set_option maxRecDepth 524288 in
private def p40940 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x487e2f2857f0b9a17dc45f88c110de320c90ec3bd07c9486e64685e90afe17342fb88b7122a244c90d83cb1905486e2f4879b0ee2320a8e8c387078a17a42bf85cd23a1051e1b78375028e0c6a90cc1790a81485e8408022a42b141c26e52138eca467a908c15f03e5483e1e5879aa3eb1d948fa9086a41b15f427a85f4a41717742a05209922a244c8d052078b9a4672902c1050461470e433886f122a230440088bf238607fa901d19d0312230c0ff880b90e6202a900cf851f320ce47a851ff86e2214e47d8852a3fb17342c0919d23f706a48fcc8bb23ef23ec3f851b1922a46c28fad0a3233d47ce3b891eca3e3219c43789151182200445f81ff0b2e17da8f7d16f03fd47b61e2919ba33646828b5d16b1225474e2f485cd23a547ae37884d6a36b46d440051e98ef61de431151e7807605f400c80e0a3cb147c3bc871ea3c7179427785f4a3c3041c26c51df8a36176c2a051dd8a3615028edc4130a7947660c79192a3af146c29e51d5918222fa8e9c58123a346a42fb51cf831606a28e6c1e303e5472e0f991c9a2ee1fba8b3c1dd0312459c0ff50a9a15206a2056c19b087a15c2055c0ab001202b28e3c38507c94716400891510ce0f9a8e1c54b0bed47060b0917d8a2645f28dfc3c9190546f63b58784a3770c5481b46eb8dce1bac31151b98bca422445b89151002421a8dbc5e9236546d648a88b6a36317a48d851b38bee22dc48a91b192261e6a8d7c1eb01f208528d6c31503b1460e2bd85132305215e4398856a35742248d4c3e5234f22fc460886ea30b461444d51a5916e468e48a8912a34317a41e2879aa33f17a41e7879aa33b16042fb519b9226245443383e4a333079c3b591978bd6063c18a83c9076a216c485880303fd46564858908a32717ac1df81e703fd4646486889d0a55463e44f88c1121e1e128c6c785217a42228c5c3150769227647d889ca313144c2ba852b218a42228c3c909230b242c48b51838a5606a48c0c89b12161fba8bfc5e90eca45a4484890b122e1e6a8bec52b113a23ec3fd81f2a2f71e142fb90bda17a24228bcc5a30f0920264608808a2ef242c3fc51758eba45ce45f88c111fd45c61e186d122df0f948b6c80122d7245443351698eca1e128b3c1f322cb200448a87f6849700c412551638bb6104c29f51618736161c0d6515f80f6206640c89030fa14576337866d0ae1432e11e866f2195453611f914ca2b700ec07051598c661ad28abc8ff22ab23043f94827817a0362186c827120a20cc18651538c9214ec3a750d38c7e434c3455151901e2414419830aa29f239436f514d8d3a02f416d82caa21f0c1c071d10f101d037e06f800b01c50c9e120871b064e09d21a6c2410699452e3248746a2931a4c8a2514780b615c21a6c14d069a0c928a2c0b10589450e2e19081096203828a0c241068e0c9243ec8b510f944fe886880ca27b038489dc4b30986170a89cc43b090d44de0a69135807605f2899c4bf0b8544c621e8022a25f0fd4292840e864f0054193512d829a0c7a83ec24120f944ae2c48570a2531afc31150cb80c609d2478c04321951f363e688f0a24f1e5c1ed47bb8f76001a3dfc7bf000d449601e84c101c1448e47988dca243441c187442d87f21304216511f87ea18d42928410a23b16242a0511b897a12bc2e1483b920620ea3fac1ad0f9f1f3c3fa51198d1e194c359860511b2240c462511780be15c288ac3f90859444e0318570a223236c887c9051065237e3e688dea21b240c40c510b847601143268262903b236435a47c38f862072412c82d0cd318143e688ce89ab0fec02f84d50cd211123dec8250f7a20c4184469b8d321a6c2e151098612441e40c890310614416418830aa2071c5c3a351019036210648288268f8f1f1c42050ff87f201143268428a1fb0fe4022864d085543ee4818824a1f3206c41ec905107943de2ed84c4a1eb163424350f391e621e2192c717064943c611d80450c9a0982877c8dd102323cc40850ed8c6600b412740c98d4e032416548c98f86232430250eb846e013c13550e9922a2002873c553100a23ec45350e58e2e0d2c3a550e3867a3a9a870c04b0cae09aa86fc7170c7a1d1286ec3e921b723e447d886aa1b323f4443c8eb110d435e14282791d7d43562f690aea1a711c42328570a1a3090419350cfa1360874866c1eb0045122624485590905432e1fc853b0c9210b2350c6a10d3e170a864c58d03a9431e2c681d6a18b22e4861c90b113543062e681f10bea42fe3fc90bd921622e285dc48d095142e62f785710f42170a3d6c5ef0ae21eb42e150b787b232aa85ac3d91afd42ce1d1817903a942c62f68439092613f426c50af88721372856c493098942ae7608ecb05123b3a854c801122a1fb2853c5eb03ce1dc410090a58f36428e40488c1123907660f183b4839f07642ae81cea143031c165489390ee2414449509f8d221aca84ec6530d261b8284dc19903d2087284cc39107c91b462f581dd21191b0636086d10c45425e1bd83bd212b0c541b850938ad6156c848c0a109090cfe18a833ea11f161c1c6875ca11b0f0c843508b83a2074c04d83a8a11317942ba85c70bed421e0c781fea10b172427984a8a10717242f284f30be716042f95081817602fc2e1507f8c3618240208264a0fb0534191507b8466092a83cc03b01b5) (q (ReplayFast.packedGroup 6 0x17da3fcc14719ee15fc2f285d90bee22e448587f919c24be60f181f4a5ef17948ba85f6a5eb42ec67852ef8a1e02740e8856d090d4b3e2bf92cea5db1dac91852e992161fe40fc47f38b0e0e7403a867d0fe606b2971c7650bb21cb4967c75d11ee242648589090f094a3e47b8758a4fb161c3af520b8bd606240ff516b8ba605848e64ce389d24afa55bc8bf118221bc1cc83ea955b055c0d249d382ae47724e8d16b07c5244e33e875e91371ddc3ba8622910b16bc2e08794909f23ec44247ffa3f2069233dd28f0359120e0c585850359051e9678a9d028e1ec42b985590cf616342c4839909064bb42f285cd25c62cd4685921b02c21fc646191cd0a5321cc3ff448387322cac6738ce50b9a144c0b09089117222fc45d890b118223ec44d88ff0fe214a43af81a507fe19cc033806f0906143c556467ba4fa338c93e8ce6828f4b3c54e8ab70f620e6497783990bca482c4e889d319d615fc90d88b7117e2454460884f122621bc47f875f0cf6051a905c3990b9a179490d91f311722cd448587f9239a48440ab816119be482c6854ce3a5d233ea55bd2cf19c61ec455b52f1832a087c04e81d0956f2a741cc8ab725de2a741cc85e50afe486c45b88bf122a2304400886f25e233ac61592f383ba421a55bc399156d42be37a90aea5e34b8c1f283bf18692ade55b92ef99ce4bb68f98d0e956f0e642f2857f243622fc460886f07d60c149758ab725c62ab2975c21f013a4b962878cff820a0502671c7b1153a4b3c97292eb19fe338c1cc91f2a5d74b3c54e8ce725d3343c33e858307321dc41e092e78ebe46c447a52e58f6249f693e8cff19c615fc971c5cd25c317943b885f7241222da41fc8f3107d49f62be85e50732486c33e927ca5bf179490388b7122a244c907c771241d46de2e6877103c60f348db854b21494b763b883cb23594b6e10f81950be204140a082150106023c96cc1e921994b5e10f81950be2041c28382150b7e1bd426d527da4fa22fa96ac57f0ee20f348db52cfa59e1ec467c51e18be210e428291e0a5a722fc46088ff25394b4633e80730802118a855c58b21554b3e67092cb19e942be2f890aea59b034c01152cb8afe173464750af822e42ba964c5130a514b1e0ca821f0be20eec082821aa58b45dc43447f3a4fa1fca961c5d324e54b0603a92bf8862118295ec5d703e14aee11d8358a573059c0f9529f86b24a7c1ad517d82ce45f295bc85306e91f2600388b50f914ad62e681dd240717ac90150ab8e8242aa959c1890351305e28d85dd182d4ac604e92af8a1e0502956c06f03594aae67c90878bd60f3c84352a987161d72953c51302ae14aa952c8b92547242c3fc81f4a54319f494e529f8082098294ec38b0ebd4a6e1d481cea3d710e48f552998b1a02740a080b901c200fc01d929789024a562b681d0913f230444f47e590e61f92446c915111906be01980d8834b06bc2a581a4a527168c2ca81f2a5230cd40f9528fa3ee21aa946c54b06e94a2e289857902ce1cc42e9852aa3b7146c8ed528989ce04a28b1c51b22c54a1e33e858300e610c42758460a50b00fc06c5283878a0f92940c5e52436469c84c527f84fa3b2a29ec4190a79447628d85dd0e82447293ec8c111fe1d7a914c15703b607ca90cc57b245142ae28d85dd243119de7f4829f2155051e33b8399078a468484c83e90eda1dbc0a348cf860a0faa0a3c2850c0a051c4678865108949ee28190d4a4f3062c1b9828b035949de36592758bbe1e52939c16103e547be2f591eea4e3146c90c526fa2d2493e3ae9193a49e24228b6c3bf03120f948b69192a4db4264925919510d149ae8e481a8a4d31dc4933c3cd214b17a485252558b0e4952932c5870bb2144c0b0872b0a56498e91c875ca4c31d9492e52438a260584921525f82f605cc011525d8e5a48c2908c1e32421496e2ee8794a4b3124c2e152578afe42243989174a36717942e58765236549560d491570eb9494e3fb81f4a4a3059c2e9873122f9493e48588f6a49b1ff4460890ea4971dac924c72d0f09429685281fea48f162c0e952458a26490e395852a8a83146c3a08540a48304040a051c18bb2161c39591c0a47f055c0f9523d8b16477a91dc09d218d48e686188f6a46f023c0418022a46b1cc43ae523383ce46fa918c5e50afe172c8bd51bf86e20ed4428c85110b7242c42d5183806603728b7c915109d32368d188f4991710c4451c9151146154a644c7510ea6188a643c3c322de4762642c31306e1320e2d1919e982f162c2a04b938e421d72438c87310e122464758890953b2e4c6418c85153a305c8df8c8c963f05843959182953b088c1108a9d191a2c7c2f2857f0b9a17dc0c5838d117222fc45d91fd1216230447d815702c21fe444588ff0fe2322c3ae81ad0a361c840388c870b12458c2a18c89245f0ffc842d085245b16840fa521f80e206b2642cc8d190a0e1c90f8b92a45715ac24252278bca486c45f88c110de0e1c1f24c839906489c60b522982c206a2913d227191947d62f583cf23e9489e5c991bf83ba17ac2bf85cd0bee22dc48a8801237e421a912c3a1039d488e396875ca417146c3a0920aa12b0e0484a5221870e45c290dc57f0b9a17da907c5e9241d323e2f28771079646ca641cb931906486c3da8c8e99072e4c90d8c8f190a320c1de83d91f19) (ReplayFast.packedGroup 6 0x4dce8628526a6e317349b7c5f703ba22dc87481fca2cb45940fe536da3461e629b5d2c926d3430c45c85f6a6cf08642b793658b821eba9b1d16f21294d862e3873126754d7e964935da1864d6e45c85f4a6b30e340d453578332008a9aac7650f354d4e2df84dea6a34a4c3c2534f8aa624643cf534d8c9210a291cd2390a4d1d3e24984d68e931d3c3058748a69715ec9a4c72b0ba24d1e931852aa68b05845d6510fa21e41ea9a1c48d099d4d062d084cea67f18b483d533d8b8e1cac99dc5f5218a14aa98bc19902a91f36596838d0f9a2eb45968cf50b9a4c5a3e6cb2d071a1f32999c3bb04391f36596818b165a2eb467a921b1176229c45c888b116e17342f287cd0b0e1d7c2878ced089e115c451850d0b3212a467753298f9222ba3e6cb2d19ea0e345968bad0b9a1f3498b531b871a48623e6cb2d071a2cb40c591fd26524ccc6798b2d175a33d490d88bb23ee229c45b85cd0bca019c3bf8587023609dc0d4815702be4c6c3e68ceca673113c45147cd8b0e423c3af8629089e228c28b8e630e6a0c443e68838a66f18fc21453358b124772999cb2d175a33d490d88bb23ee22e486188b70b9a1794033858723fa144c0b092c907fe4ccc0d088a3089a33b43448488a6672cb40c59218a6630e3493ec8a724f94ca6596838d26514cbe2ec91bca6534ca45d68cf70bb22cb498b8cf4a6532cb41c69328a65b02f40705329965a062c8fe8bad19ee17640338b2d265233cc67a921b117647dc2c381a902ae4c6c676921b1176229c45c9177116e17942ec85870ebe113c451932b8b3a07d298dc8b911161624344931b22c612246788cef07fe42ea994d243218622e490d8cf4a6331c8484752ef8d460b2a968c72b211d4b3e3559318a50701143268264a4f343a445b85faa4a71234266521b8b9a4c9290ac4a70b3e1e1a906c265057d47f63fc8baca3e310e423f51eb82ae477a8e1c389262d463601a80390a7d462602c8570a2cf1c840ab8542a28b01042a15125871249e2876c58b24a543862e592cea1af172c8c650cf8bca47f2860c5e523e142ce2f59166a14f17948e1491585ba4492485c5f1219d24162f290c09207163497748fb8aee4b4247cc5c7231123ce1c3928291db15fc64748eb879a429a474c50323d5239e2f6921491c31794906424b8c72092a46dc5e5243502b62f880ac91af08d48a248cd8506435a465c28b21c1230611990ec90e7162c85942018bd608022fdc5e50bf50c6e11c831a84d708d413542c5846e0b12161c237058510361fa840c881f0fd4207440b87ea102a208c3f5082109261198248849f08cc12744cf8bce133a295c5130a55149e28985268bf317942fc479b8bd21e6a102c5eb040907f62f581fc840717ac10147998bd21e623cfc5e90f3d13362f384cc89a3179c268424d84660932123c233048d21864398860909b21cc42648a9918222a2441c8c111051ff646087fc8f8323cc3e047e991e61fa23eac8f30fa922b648288ac8f7f24143df4877920a21da407c905101d231e48288da8fc723ac3f1482391d6208a2a9c8fb0aa5229e47d88f8909323ec42448a592162292445c90b1115211e48588468e2324543884865922a229a42cc91510b11f2e43287ca918b219447448b590ca235a44bc865112d21fe432887e886f22d421b47df916a1f7a3ebc8b50fad1fae47387ea9163240c45847bb92061eea459c90311c11f6e48187da8e2323b4388460591961812458c8c50c0922be4668604915b231c30245a591621692455c8af0b4922a645985a4914f22ac2d248a5915a16922a9c8a70aa5220e4548552910322942a94437910210da3e5c883086d001e3e580068f8b1f1400347c18f82001a933c77103ce499a993c18f03ff17ac0ff53258b0217d62f285f4a647006419151db8b12176c8ed5321832a085a3cec5e90f3942362f5908c8a7b177429e52f18b1a4bc2857c503215d44b6120912c864f19b4193511f805e447a8a4c2372291439632590e4864b0904192426584760992131c23b04c510961fc842488570fe4215471f8a3e1c7a850c23f21410556290815484bf08ec12f42618476098212ec23b04b909d611e82748a8b146c2a2453f8a3614fa2a1c51b0a8512761fe849c884f0fe4213442987f210a226cc5ed09b111161fd8444859708fc16544db8bda136a26bc5ed09ad13762f684dc89bf17b426f47af8bde1eba191c24106450c7e120831e86430904190421b8be2086a10ac5f10429085e2f88216843317c410c51e58ea24792064c23f0191426e2f8909aa63f064c0e852d189e24b4298ec039014508762f8821ca63710e42828486a63312342535317831617ce2c085e5035a47e42f953158b0242243fac7f511854c4e646875ca62300cc05152f589c2142428192f519dd4c3e2e58765259d4c360c583748a7b146c39e853ca6171984345530986760cf47e3525383a6075c0b89236a35f17c48d751918e664642400c801122a494a983c67308fd4c169078ce0a2471ad443cd12310f14c0e2ec91cca2fb1ccc8be530183ba47d28c8c5130bb2464297fc89f121d4bf60ee81f2a33b1d942ec8784a2f717948bd51918f0a059c8c848bf8bca467445f88c111fe244a903c5e5240d4bee07c80ff0045490e2c385d92485244e2c3839d122545f62ec917c8ff31fe467a45f78bca))) (q (ReplayFast.packedGroup 6 0x43a4955453d99ea2eb42e6857f0a7a1c84a0c453d8f9a101c6708cd302ee33bc67a857f0bba162c8eb853d175a17342fb88b7234650449824cd399ea1f342038ce10afe42ac66985dd0b164774390940719ea2eb42e6857f281133be67a840723fa15fc0a38bad0b9a33dc2fb88bb114e33bc390853b19e133be67a8bad0b9a1f342038ce123fa15fc0a38cf70bee22e40ab85dd0b16476c8eb8cef27ce0ffc27093b699ef33d45d685cd23fa1f34050840719c215fc2ee81470b1614fc8ee9163039e0ffc39093e727f223dc44592f499c3051c3e684070b1633d467b85cb23fa5074676857d175a506c2fb88b7117243a48bb8ce1282a074aa0fd0bf0bed50768fe8cf7028e1f342038cf50142506c0e7817919a60e047c2541b8b961f341d18cd30afe1cb4a0cd3f9281323fc916d1d50bed483638a8746828f50245d68cf50b9a051c676857d0bee22e48bb815703f11b1631f82be8a7b1b2c3628428828f1f34a0481bd0376101c0bb922d175a051c855858b0a7a1a24906540999ea2eb42e6922d0f9a101c8558cd30bba162c8ee87210afe50242fb5417817203629f4c8a70eb948b62038cf50f9a33dc2e593e919da15f42fb88b7117243a48bb8bad19c248b4a0ac15702f2334c949925c99c31f340c38195185a07740ff83c919c148b667b91fd27d233b467a857d0b9617dc45d88a7282a2eb445c9195111645dc3e684070b16075404d8aaf09ea48b49978ce0a45b1f342c5872123be150c67783ff245a12a2a0ac7cd07464fe43968cd2a7d347f467a85cb0f9a101c2c58689014215fc2fb88b9117645dc4538bad27d221cc669872d24ba4fe4949815703a9504e2b5848699e34fe43e6858b014233c486354118ee61e52a07c43909ad50368d790eca81702240cb81d0a81322ec453940787021d729a8d177232a4d42a02d1df28071c843ac54018b3e12aa9ffd1d50bf14da62468864a6bf156c2b781d0a4a700fc21350ad807e19242154cf98862494a679c09b057d27662e3857509de10049af49d7a6d214aa40ec21d0ff3042c08880228ed313fc2499376880f33cc67a85c7080e33843d888ed19f11d9e27f90ac880f33d43fc8ced19e6422445d88a7117246542e3857513b2275c67b872b27124dd420387590cea48c43c487670ed222c440e53fd914e1d629fdc67d0eb14fe61bc875ca7ef1bd447353f584da01929f9d1b50be94fc604d81cea7df17c42b5855f26b94dae0ed821ca6bb1ebc10585c2a5d315642b681d48ff333d46798bad0ff24ba49ae815726d64f9c28780dea7cf4df406f535d8d121f34050858d0b8e15d40e781d1074615b46698487251613849ae52e9975a1fe434487cd014233d467985c70aea4fa49f38157037a4dac67793ed155e13cc2fa92e911714fb6344850f09120afc02193eb8c9a44529b5c6890f9a02842e385750a1212241ff936aa7cf1f3405093e721914fa62c6856d032a121c287822ca7cf1f341bc83a324ae334a9f2c35721be0d829f1c89111794f860ca81d699e315b467853dd8792079c99353d1842a30b2678c4850ce61d62596c05705711f365968cf50b021f345578bad27a2486c45d91f719e233b498cc071270d33c667a87cd27a2037c5968bad19ea486c45d88a719e233cc98c91da99e333d43e68aaf27ba4f8427084f509da037c6768cf10d96177c8588493098a02e420b80d8a7c32eb4596921b27bf22ec8fb931b83164c6a9eecbad165a058467a85cd0b0233dc9e8921b11724f6e8619244a7b31b2c28484c527af16f43ca53d5807e10a29e9c5e90316220c48e8798a7a313843e68aaf09ea13cc2768ced19de33c421c8493279f1bd426b53cda31a0afa9e5c0b901b94e2e281938aa793213c22e538f82ae14fa231c5850e4215141ff8463271e11729e3c0e504394f1602980a4a78700540be53c19122201a9dfc89b0b854ef625d80dca54f1c8495353bb872a1d729dcc0e5024d4a1626280b925094ede2eb9177111607c42d084a8a76b00ec06c53b3a30206929d8d28b0e62498a9d7c49509894eb62d1879a813302649d5c41b0901421e87491a31907320c84353a9872a1cc40b19254a74f1c848ee53a5922e465499753a38b0e0e5497153a18d6a231c46953458eca154c4418919121a23fc9a2539f8eca1e629ced19f191a423a9cdc513090e122421783ff1102430c2935157a70e455c9c6539982c20e349a55397803205f29cac7cf123d4e4e3098744a7234e1c8ab908ea71f15443ab81ac93a71dc43cd46a18e42274a269c6a109a612729c6c38d0ebd4e2e21c84d8a71310049ba538783160e340d653858862133a456c8ad11a54e0e01c8426a703157410e5305a60a33e29bfc3d904394df604f86890282122401f9379817203829a2c7990eb21e0436c86730d561c328f0c10909b51f363e684e123fa33d49a28cef09de13946768cf1013e47849b7c109028147863e68cf5268a33bc2778ced09c247f404f868909121394678822b23c2126c01f80e0a68b33d43e684e1165a4d1467684e919e2124c9bc8bad26de04b49bb537b831207740fe536f8b9a16040a080e5020e30b40c4936ea6f31f3467a934519da13a4678849309c208ac08393778dea136a9a2d1fd19ea1f342708b2d013e1a2424483ff082633cc2e38581211222e4861934525914dd62e3872b2112) (q (ReplayFast.packedGroup 6 0xde47118d3b09de17d445b88b9111653f627785cb0b0217942f9844f08ae228c2cc84a89c4716042f283790bee22dc45d91f7035a01c42278459157a228c28683f11c4553ee9f390891176229c96893e70f6e33d41cf837903164d2c5e554f9813e0502a7bc67f29eb22d440b53e7873e1edc67a83a506f22d0c5a08b4508ee1cac9f354f384465322a78c771292553be2de84c4a9db15742b68484a9d7142c24454e9a11e45cc90354e78882040c26c4c3f987a139461f52f78c5a41ec89f826a99eb33d497b837924ad539630c874aa963027ca5840078caa001aa71cf811e3e0cc47a853b1831e51d297bc3a527622c1c0c592f7181e2f5ca3ad20f28f251d297bc7b3074a11dc67a837929c61cb42e592f6a9c74ec460654d783d2066410b48f98e6623e24ebc5c713ad33be677840ca62f07a498b54d18792063ca5b81e710aa20241024cf5a7620e9458493b119ea302aa5dc5d31b9951ce0c493d0a76352ec1d2839f07e253449d887b30e9251cc7cc53b186f20e949d884770f6e535a935c18b24d50cfe9458167067d538633f807b29bf1f5c46a537d8a1e4df2a6ec18b27a149ae0af85cd24d5536e0f485c2a4d749ac90854d98066036a268c48d09a14ec623b93b0a9af2dc49718b72a9ab1cc47a354d38e424952928c57924a152f6a5b94bd27b953460af8f1ea6af066c9ab54cf820a0862854c1dd215153360b385d329971cc49a352dda5ba216c48b920ea68f15e49a354c987a6531e082821a8f9b1f343af4b2f8b0e2cbaa62c3d30435322e2f38c8aa4c71cac93154c383ba482aa60c5d703e94c662c39318a97f161c0339386a4c7498c29354b7831e52daa5ec80910a952ee1d2839f030152e639692eca96f0f2484a54b58b96493a77ec11d1df952ce16582eb0ef61eba425c6af0f0d0cfe425833ea9631a24a57c50f0911493e396924ea95b1cb498754ab8b9623b2a54c72d0e563512a53c2cf05aa4032169c2d320455296309874aa9470104a50c64b04c911de2bf8476a93f1b3416f50a9831242a4905549d80864452a4dc0710be54d3e218934ea93316542fb44778af2161c5b7446988ee11a42b854978cc619842b854958b8e14aaa3ed47d1f31524e8d885f4a923191c16e8264a91f062c84a51fba3f6420aa46d1f90bed522e1f68f8ca91315e42e78731268d521e20092c8a90b4bfc8b4539d8eca1cb49ce54838e5a4c4e3b293130f3552063ae947fa2e617d2558c587156151f67c083331ea151ee2cb8595214951e642b891ea69315e49a4547783164952425c89f109551d61e59094a8e71cc43968b70a8e3423c646cc8d241d493e927924aa3ff47fc48c485183160c541e592dd10a20dc2a37c841106551aea3588f728db1cac2bc875ca8d74654395932ea8d3078ca32c5d903e94bf621c8503090d4aae2e690c18afe507a67bc5cd25f930be1e1818f21820f92558c5cb0e5a50442fb4711828e4aac3888ab0965f47dc9c34ab1965e33dc6839465156230ba9e8c15f219d342e46f86b49563088c55885cd07e21ed43db85f71a1634249d18cd9117647dc453818b071a4e3484792ad0ce61c849e854659a0e51945975467879e4ad2a32d2b507923392a1fc15f287d518e3658766a30f1d941e6932f230e1e6aa30c6f10e9d49a60c481dd24d1517e8e581a6a31f490c3b2872b231d511e87493dd19d146c68d888b6a18b43149455375873a01bc0d241858bbe1b2c2624181830a00340c0490589e624129a5c161219d2cd60c590ce928b174ca2390888e23051c3db871092831cac3c2471199ee4aac2e98513028e4d2c4a0894516622ccc2f290890f6a22dc45c88bb166a468c8ca88a726ea1cac3b2879b0f321d643ae92a90f020da41b186530c561a3c2a987111162112c468867ea8bb07843e4534b83160e340b0934b219e3432a2dd32f232a200aa2cc7211211515e0af837f219d515601e80d8a8a7030c01153dfa7be4222a28c161071a433aa27c11709bd513684488b92186490aa25c7652321512685f9206a88f22e48bb92fca5574aac5db8bb50b8e2eac47687b1177551162798cf0a8871c5c3a5544184ce0af2a1fc37f03514ab61ce92aca87b1c84a0c543ba11250e684388b6a86f45bc3f6543589fe136aa19c3fd0b8550c63959230a85f192c3a2542da84617daa15c3cf236550a62e385f4a84f1bc426b50a3a1461e72a12c56f0439508e1e481e7116e43a4993542190aa214c4048c839232320aa0ec6470f9700f413240078f96001aa0dc26d056d5066453908ea82b1a5c3115411a2e6423a9f3d17521114aae5da92ab17714f468e18a9ca75303ac0fe51c3917647dc45b916f031606a40d6815700ce470a955d2ab15f14c168ca85d10f094bd6879840ca5572edc8fed0891176229c96851c386b60af4189826706e533de67b8b2f0b02341a67bc57b0aea2cc267ac18b275133c603791c299df21fc40b4ced8c8a10a2670c1eb021a0852669c1dd03fd30b62228570975b063c933486190c2149a557c76b10c9220e0f5810b04292186861928e8f9b220c47f453d8c261d1a203c3b510c224420a3c7cd080e162c67a814723fa15fc6778ced175a173466981570a7a30b40eb806701362abc27a85f711861f94482812703b6077407293d0985b33d45d685cd0f9a33842bf8195185a07742fb88b70f62) (ReplayFast.packedGroup 6 0x554e349830b2aa351bc162554f809e195c883c30b220e09aaaa6c5fd0c021ad288fc02708a6447c03d954b90fe1f62428c37f10a1533e1e994cea4f303ac27692790401552621884e9099d533e11194ceaa5f00cc096952eaa8f1bb421f84d6aa8b176c24984ff0d8e107c26253bf8bbe4efaaa1c4750c7e00e42155541813a240c0e886850ada4454240553f8afa13a42fa40c182960304011553d8afa5472a9dc57d0bf544663139118aa73162c047817703a154de2e691a90bed54d601c863f08ea10a2a99c2d9007a0382760c5dd0bbe445275bc00f0036036259ecb3d05220a1414e8eb6967b2cf414b827f1d812cf659e8eb8aa5b192c1a8874aaa4f003406d5525a0163f5c1679020aa430d84a48c14d21a151fe13f82851f6d4d6e0f685c2a677406c7e882d520b549ae3238260a3c715d499d4fc58fca230a7e0c221042d097e325825e909b1cc44264f39807a097279ac9f707593c9e02683ac9a874fcc0fe4d37a1024ed261ed17726b521369458167114221341a04b45a142170a59fd47f0ebd2cf61458fa894db00640c149718afe49aa4b6d08127ce03623f3c7e712da3f1419d8f2692db0ce419b8f388fcf40d479a833d1f8107e6323825e83df00ec0c1409983de165c0fc404d93ee0e941cf83792922350c0268b110afe0fc41f687b5168e1f9c04c87210eba548447a47e7809a0e941cf87b5168e1edc5a287652922172c2bf949307962cda04cc949128e138404c8b3d23b62cec27a84e914da2cfc97d81070122050204cc4e11292251c27284ef09e62cfc59d8a6d0872162404c92fa8f77010c01144378b96044e2bf85f6809b30f41ff83f902260fc4a4885811a8627dc291839f06f209dc0268b7f12de25c44b68a7f2a52062ca928bc1116e22e445d858922c6106c8b788a723ee54645e1908f271a4e1c0d485af0b8a1774279806b00d22f2c391843706e60dd40a283bb02da535c10c82170fce016c3dd80af004530f608994910b0227dc1cf8379187a046ca94818b2a4a2f0445d8589114e47dc8479167035130f60899526916317242fa459187ae4bea28bc5c923c5044ea48804d073e164413b9207117647dc2c0938706f2062c86785170f6a2b02086c113021a008a2c8d4910b020de490388bb23ee062c0d68071219e055c45c91771a8627dc1cf94e90e4222c4a9685911a6e150a458d4e90b02481c45d91f7031606b403890cf02ae22e44459177187616248b188b118791646a4894e90e4227dc1bc818b219e055c2c8855d23ba16bc8ef83f1009a0fb410c9531807e54ba2c8c379073e27dca4883f10b02481c45d91f7031606b4038952d29d21c848678157117245dc69b91dd0b5e164410b552f8172036a69bc5891a6e51a468a552d8316481c45d85cd0bba54642c48d1511da1ecc69c552b9172222c8bb90858b9a4212917c0bd01b522c62e68721245e150a21bc88b0bca18a432b84370cfe129c46886ad116154a62c084f500e217ec8fc9386aa4f0e7c0268a7e915b22b433f55258b02481c2fb85fb14fe172427a8bc322c62f02979c23d04760aea708c0410a8901363da804c8b230eeca4545198082011429f448f8e4253a2026d4910b020e7c1bc827725e6123c026938723ee22ec9038e10891f062ca8d90cf23ee3842026c11b0b020de428b8e11114e1d7c429818b06f201342c8851911da123a708c919241e2ef2026c027031616042f288a70aa61d7432a804d089e18a4a704517804e062c2c085e506f21734a74920702b223b445b88bb22de229c3af8629091e154c32a804d089e5382247c37928560f7428b8e11061e20d441f87c3091d38461f88e10a5e7350c4fb839f188e281450183ed25e5548e20994b0a8f7063c2bf83cf28f6547aa90d1a3241e2cdaa8fd4390bed34f62e585c91a79546645391f72a31458e2c491db22c61c840ab9476a85708d411c83729a8752444fb83a5073e15fc6a187b70f6a2d14a158b469a870fc41bc87b70f6a350c6a794671795350e0c7857f0b9617dc45b88b9117643a48d1888b114e47dc909938d035a19cc0338bcd03ba07f40728d4315820504286850f1a7e53f469c4d4380ce01c40758d391a86162497e551d8b9617d2a8dc587035154662c3908f0d4206a2a8bc7172a27190c3a3550ba3ae544c8ee549187e2542c7c6839f1a3a0f2ca4855158e8e192429f5513808605f2a48c7b51a994bce1119490a1470f3c85192f2aa23143c3448486aa1f09bc338550d91364832a48d49125f5542e1cf83d307aa310ca84cd4d2a0f2eb468e55058ada066c26c95038936008aa80c4dd09b615b42df821ca9f716248b154c98b12121aa4dc6730ebd52461e98105299208642ae85af27cf00ec01f853ea5f7535c97d90cda9ae086c10c819b2199351e07d8101004535060488085004533d601e949093ef33d41cf89f706f24f9c6a287b71a9649945e44d3b89ea526a699d2830575123e18d88cb06e510de2cc848d091e228c457804d086d27de9f3858129f634cc45d88a7211e27dc9c64d3399ea0e7c3db8d470b964f9c4fcc5810bed27de1cf8cf529f61edc6a393e70b0209dc39187291a7627dc3da8d4893ef172c2fb88b7234634cc4fc89f724261d943cc8c410ca619fc85788d11a8253fe36d88b09c47182c1904d3b99ea0e7c3db94fb1a8e172c9f3818b0b02)))) (q (q (ReplayFast.packedGroup 6 0x393c7204e038b6616c437486a89bd3386c6dd85ef0be237a41ed8e609bd3391c6dd80af04ee16cc2b385ef0be2390c11e8e03038e0f6c7058de90cca0a3c13a8e35002e017412d834306a21c7c31182c90dd20bea728c1bd0455390e7238dbb0bde17c41ed80af1c860a0c6f481c71c05391e6dd80af1c8e09dc2f785f107b63984738828105323942723ce5d1cde0a6c7444e3d9c8e38f41428e749c8f0a0414d8e469bb337641478e0c9d1f185413980229d0b199413a4e7f8aca155c332870709021a2a729c05700a60be2717c2c905bd38b636687949b7717bc2f88dbb15272a4c2528c649c5738ac72a8e2d04f638e2715ce2f1c560a3471e4e2f850209e47174e519c8637a4727c6651c9b015c13a4e458d220b126edc29d1bb5382e6f4829d1d2937866ee8e391bc209f47164ddd9bba09e41418dda9bbb37741478e2a9c131a3c35a4e0789924272701c5f1045537f601a80a69bf337e46fe8e2b0522391a6fec28504f238da6fcce2d1cce09fc71c4df1a21a37522a0c04f0a8137ae89f8dd49bbf090413694910c3a008a6ebc26f0571362e2be8d8a9b770f142f785f1077a0f0c62b4daf8afa547a662c0170c452a4e1e783cb189119660258cb8894b0f246ae44a181620b12057c4a11526397405784a506520b340148247101e20cc6628658998f116433f4cc5861604746fc82eb1d1d196616f8e8f059a0c2c09186fd1d0912960578e5d1526128419484a505be0b3432c8e8e816f17b42f880b68cb3196437c8e888cb3379c2f685f10dfa196405bc0b9016d19663168249101e20cc6d7830a894b0b6c0578e5d15260b341948659101e20cc2524659849218cc74644a5859a37c41668309094a3a3c1748e7a894b0f742f88659198a379a057ce5d15260b3419485ed0be2331c05780bd094a37c46dd811900a6379a6ddc3291526397466382cd015e0b6c2528df106120f742f88dbb1bce375c32c8cc5998a386a6ebce4105c239ea6ddce8d1bf218cc6ea913f049136be6fc81211d0933160e3822e8cb30f7c73744a586520b3405e8cc71be20ca40148247101a44342f685f1061604746fc811905c6011c66240b58d1e4562057c3291526397466384a1059a0b7c6eb880d102a443487d88b310fa377c05780b50bda17c4252830b023604740918dfd01720464023805d197239122f1c693058912966f885e2816b019c2b2855709021c1c24240af859a39fc01886390d56331c05a82cd094a103416684a50bda0c2c08d85e3015e13ac27a86cf1b75178e2f684bb0a2102be2f685f1015d12962f685f1093e0c2c08d8511094a02be7278deb0d2645241628dfd015e5592252c5ed09e6139c2788dae816f04b4ab240b59cfe111c207840d0a26173c24f8e4b0d26452416182c5016e02d42f185650aae0c2c32c84e1094a11fa32cc4ab1112223443287710dc61b7c32c84ce894b13cc34484a49bbf375c194803f0982191421484471bfe377a6ebc329048e375c1244ddf8c8a00fc26084291bbe1a4c40690fb058a02bc06d8df182360c2a6efce511be2377a6ffc62d0ca653dc1244dfb8ca619fa6f8c46d1c9e048c1854def8236036a6efcddf08ea39426ebc6370c5a18e43128025005200b473f84c10852375c4788e9d2a6a37c26ebcdd708ea3822663c233059a20d4418881121f6092c1238249000600a401686250bfe18b431b8633198e0b6c1628e4d1c06394c260853b2939331e6638e9a9bab013c65c4cc79bde382c7508e970a76550a662ccb91c81330e027826a998317bc2f883da9973196c1354c218162554a361c6c30c45307e05c81189527128471947bd809e195c13544a185b212822a0c65b220d12962f68cc509ce3302250ce5d1c3609443de8cb909421294a3d8540894b17b42f78cc7155604f406a812f094a330a2a0c5ed0be23084549813d01aa04bc60f84a589ca37f2250ccb90f7a0b7470d825104b609642f185ef0be2169c2ab8ccd18462a9c09e80d5025e33045d18dff1baa37f425184a1094a07746fd9115079e4c9c4019177114a07c43b281570a82332a65cc7bd04a232e470381e72ade0f34100880b123e483aab7c5ef199a079c1e4857f0bde33342f69279198d50a62ba94289c0f09442f78cab04a2329c16e8251079e17b465184ed1c0e32a4aa8c5cb0eca46c68d885f89c0f17b465184ed0b66169c3ca8741194a15fc2e392790b46524a65cc2510be2306c2f88251184617b461084ed2add1ef67258e1b04a217c43de81391972048470395512adf2dec2f88c232adb078c2e692a50bf155462f685ef01d6331c66291b7173d447e2f8822c9d2703ac6574e078bda17c460d80eb194532e616e85f11c0e08b23dece1b1c9632e41ee80b105ba0b34703811d1bde1a443de82c49c0f0f7405882cd2aa21a447464cb98be208b416e825104b609642f885a70aae046c09e80d5045632e41a8834f23ba44547468de71d0a3a4c73f8e070092128c88f4cb98aca15a42ab81d502f252742408e8d1bce3a1473f8453094632e2ab5c7d5106955a633f9567916a2082ab2c05302315546aa88306aac3558473a8e55052238ba1bbc18f079e50841bb5563866e3f72ab0d5611cce0a547165561851a0a6c71b555f85220a5c765555d805241eaaadc06300ba1362aacd0ef0d69555e87f842900720afaaaac46f21fd) (q (ReplayFast.packedGroup 6 0x55f2b1cc6090c321d12b1bc03f22294ea60c493a8aafb55f49aa56358e2e57e2b19c6430c8a1512b18c55b0f5d2abe2f58aae9b6715e42c18db2ac5f4664653562d887a121ab15c4e1028158a61dd9492abff1cb4aff562780ce0502b12c4e511614fb604f93ecac470e04a4156218c8e0992b0fc0bd01b958763258262ac371fcc6345419a8322432b0cc50709b51976321874481030dc41ba831b0cba0202641c8051905585e1c688a710a6423c1b8872106260d6ab0ac44109bd584e28391e18dea4782b08c67d0b9e10043b0560f8dea1372061c0c305f9583608a8022965b2cb415f560b8afe17243989372ac1342f48de5607abee241ab02c76b10952cb659680a4ac070f344e95601873e0fcaad3c5032b4d47ee0c591faabff15fc2fb88bb114e4eeaafec765292557ee02b80a6a6e713bc20093730be957e63258746abef468c9aa55f589de524aaf9c4f31161539630494e4abe308ec1ab55ef8702495aaf6c587035a1d7c0338673057957ae2e489f8abd3192c3ca55e7879a53c2af2d2b323f227e2af1d18d03a157868c9875aabbf062493355dd878a0ef462b55db87ca47bc43485a32bb3465492455d786060faaa00c595280157563cd85a324154eb687491a3275a0802ae9c58707361d7aae8d1930f01573e341868723d15736ae6872d0e5634a2ae6cd2d0e623692ae5d05b201a0ecc81d55c98596182413255c387f614742b84befab8613945f755c78bde146c2ee87732101571606580d100454c7e2c58171263d570e27184ef18091d862bc8760ab831824308868aab7f064c0aa55bd832e0192addc43d27e956e63828cf5057d4dbe283936eab6f1c0c17d55b5a03a409c2928f32a52b156494a55b3887a0192ac1c09d2b0655e2ad8c487090218fc88a523580a600cc0534df58af248d26f9cdf51be615c2ad7c91710b60ed2ad6c5130b9e2292ad5c98b131a008aad4c1792b4918163978725063602063e3860480ff01fc0008080ab4f1bd4a0752398e5a45fa3b0d2390ec12abe0f38aaeab4b0e8c9f855a386c20d5cad0c71721a1567e0cb808b03a156761e085cf0e5645faacdc5d50802498aaccc1090dee1372acbc50f29f156562f491a31146166c3cd55938b9e521a6ffc2911bfd553e142954eab231734a8f519783ce465aa59c0c3296550fe0c5943eaac7161c95653918b0e4e429c4c57d2711455e2c39156a7b3177c9ec53618afe4d8286bc73321ad53de1cf94f69d1f08f4747555f852a557a8f1c5c723c554ce19d956285a70b3c169538d8b0e4e329c3c587270d4cf6324933c9f8306547e048e9817a54ca125c5ef11d108ce119824aa9470d54a51558f8ee20f043cd4b1f8bb22c7aa81c57922f925160b38944a257137426d84412a05134e28d912a818b170c06284d2ab1b15b42ae86890e06121aac5c05908ce1112725ce4b06c145f68be85a32321562610f819503ae46bc91b5587a0ae0f7c8215585a08e41dc19c8fd8ab03411c197907693f756044fd872b1401560e30a860d167a1a2aac0c7310e5a2972abfc3a107e555f648b91950f0155ee08484d8aae70fe430e860d0b1614fc8eb81790e8d55be2e3953e9e5b1f9c79e832b1e592cf62879572919b2cf4ab788cd1f620a3c763557987f20fec2c68484aaef14340c250918b1a0fe41fd8689212155d627f818587f20ff40c2557387f20fec04e858d090155c62839570aa831634aa0557187fa0feca13556f967a3b3c7de827d1fd1484690d90bf242153de12882bea9230e6ca8d541b84a20d6207ec0fd093613628f8c50323e14cf629d842a8f13197c34f86228f071e0c2ca8788a4d715fc99e515999d647d4674509d8be208a2750c5cb1d3b50e42fc4e9b8b2a168c9014c8d8b0e32349c64e978856131274ac3610c86392e1ab87170e8938ce72e8e331c9510b601f864508593a26042941a9cff1bbc37486229cf7291c51f947b134936ee2f785f107b636ea658ccb10e5632d273ac3c915a139c635486229cdf013c88348cb846a232a733c0570145398609d80d89c670b3c7194e55801e0382727ce8d1cba0b547194e47807a49aa721c2ab0e1939063208e3d807a098271bc1390459383e41d831a9c171a4c1614e038e1e0c6a6ddcdbb1cf537b631e868a9bd3079c9054de78c820acc40a4dd98f2a1ee240ac03704c1169e1568e4e816f01ec3eb8814815f02bc6f48e0b016e169c1a88e5d07e237622d3c5a71cb9331616482c71d1e33126eecb8f182251ec60a45a7816e382c05785a71bb608ec12d834305b2379c14e8ddd050639026eec5670b661c7c05782771d12199413a80171c06188a662ccc504e9376e719828f1bcd169e05b8e0b015e09dc2d985670b4e155c16e8ddd047a376c332863b04ea002400b8e7f0d7e1b3c31191150e3e0d148ee4ddb9bb637b41478e369bb70a446ed40b7816e3972706cbd70796303a05bc0af04ee37a47058e0d07da02da706ce0d1c160fb46f44e0d9c1a02bc74482851bd2382c1d080af04ee16d42b48e331c8208ec12c8343069e015c0aa82751c1e0b1c7474e278cd609d2707c05704ea028c3358e8f01f60bea706c0af1bd2382c12183f104ee383413c82911c1e393c71340b79c9e1bfc05b82fc9c17382c0574e3988f6029a71ace3d1caa38e41448e669c1709dc72e8e6f05360a641408e891bce) (ReplayFast.packedGroup 6 0x59b29c4c58b0bb6146ca7d8413013a5af40b884810aca42048984b599b3221545ae88551b322bfc0ee8b5f0b964e245ac85832b374a94b5b5389884a366442a94fb02ae2d7c57f857f2d6e22e48bb8cf68ec34a540e7848106f21d82774c0fb028118169098bea884b181442a93891b4615e439585132bd617646cc8b5f0bd6063c212850f013a16349cd86730eb2218447a83ff114610bc24044259b4615e439585131b2e3634200959b0a4e21841bc8381071622643398d2b1966228cad2809b089e0afc21283551dd14e262bf860510aa5bd49c496f117c14e262bf96f10b9615fc2f58be527121cac287809d0b1a4a5e0c7939b252e1a24b8ac38b17315c4e02e8274ae234a8494e8d8d0ce6240ab87c6450c86475ab84c15719ed1816302970910aa5bcc69594bd1ab15c3669192a119255bfe0ee81f48c0b366442a86052dfe2d7cad4838b19655bfeb8486050afe5adc45b90e91b322154b8695a927ba0e2c64e4605ae12077442a970f2b525bfc0ee857f2d6e22dc45d90e9114e063c9ee81fd0ebe3274072867d25621812b87cd9910aa2d7cb86cb492e1715fcb7c96b6ae13366442a95eb15fe15fcb5b88bb114e15fcb768bbf2e0f1cb4a0356edab5205e45cc929d254219cc4818bde9b332154b768d991b515c1601d817eae07472495957018b0e0e343e656ffadfe4f746ac56ff8bb22002b76d6ed1b3221546ac96fda7ba5bdc40156ed9b3257aab13d4fb06a6476aaf5c85517cd366642a96fd2bd63664b7681dd0312481c45b90e903fa039445d91f70a1a589c9c355ebadfa2154af58d5aadfb067cb7a56ed90aa5bb45f455eba84657aab76c855033e5bb45e756f5ade65bd2b7dc7210a855be645c96f7a2ee51a2b7ac855179e2154b76538997ca4e245ef56f38afe5bc6b5b96ef917245dc0ee85cb03e95bb60f38aff2dd70f249015449a89251a2b74d6e511fd4a5e2c685cb0afe4d24931948102ae0ffc2709296adcf144c39685cb0afe17acb7353fda7fa2462b63c3932d8d5b9e1c0818f280e520493188f50892228a8c2d355230a5922b72d1d5086d584636c939eabcb1cac976514780be451a484c909122d480e2e59202a90f172caf24605a7ba3542219c5cf0af2144c0c785eb0cfa584495096590f9a23d447b843322de468c86183710f36521c3b78604adc7014c01156e18a1e1202950c58325415b7e1f392c5a58a07d2b6ec7f703e15b6ea4c879a90ab5b141c38854adb302540ba81ce90ab45c442a8bdaad87020cae251ef8ba243e639591bc90ab488442a96c517b121568f7832903cb5b142bf96b7118621c445d88a7116e45bc87483870786063c42a96c3211a0dd43af83e904061c8c0f2804f0cae0a1418d90f904d55b5e3f69160adab1d0c20fc41f0a895b4e39d871e915322a442f56d190e223ca3b0c3ff0ec15b3e18183e6ad9b00540f656cba1021272b64d67b100947169f380da83ff47140ff4cf989c633e2b24c5d12c915b1e33e875aa9d7104c04e94eaace3124cb3851efa3de5b149108bbcad8b0e1c64356c1a3525ada9e4d3c9117521560c7837110aa475440496c0a3df5a948f7839122e23042b61d68111ea23fc87491d52d834234b5fc5970bed5aee3a485bd0b5a483420f96baad7b16f42d691db08264834b5dc64309895ae63b19230ad6f172c2fb56b584661b7cb59c8c5102d5ac62e594818afe5202aedc8a70eb547be1e1872d07220f9443588a72d5e576c2cb91eead5f152c3ae56ada3e62f6a8a5c53f22964772a00c6af28025a72b55c38707d548562ea9214a49b49340fa53e98a964fa2a48d1cb29215aa61cc830507d15a9e1d4923aa68713949a156a58afe0e1c6174605828a1812267c48d099d5a6e1d1964ea9535a6ca548d4aad47373c8558d4cad430b64b0f5697a2de5a5ab4fc4390a0a56c2b4ec5d510955a6e19494a90e623732b4cc73f0e72188ab4bc8f51be95a561c881e7077e5a542a591eead2b0efc1c8909927d221aa430c57910c15a4e0f383cd0ee259643cd89171232216c4538759065e0ed2b48c39123e5500e3399402a1bb43743ae568f89ce42ea267c4e7099d5a3612883aead17096c16f513187f644c2b30c72d2cc15a2643583e8abb3576447b56878dea1c32b42c6890e195a0e3b2876b1ab95a061c3875cacff1bcc17c567d891a56b2b02c5d52c0959ee1cd88a723ee214c9c6908f292245841b883750e1e051418d90f9119520f640d883d063559e637987aeacef1f2440f41a98b0e219c435916f114e47dc1b8908f066a06a2b3ac44100c9499e9338daaace7027c24345a591221692b38c6f12c3159be307966d8c3e1d1ab35c075035959a601e961c8a7b181c29e56679f8e40cc1988f3a880f101c8de56658cd60af2b31d15d04e9185630a861d0eaa570ab30c72b1a91597e26f870309b1597617082b8a7d7468c3ce46c5808a4faa212c427084a43fc01c86c49157154c455565b8cfa59663b883cd25cd595e1a796558082098ab29c31305820ee2b28d421079e0dc2aead0e923465752b10c0412c41593e1288360aa4354841ac564d8c12182c3be533787920f3c6c1446d88da4cdab25c14d068a0c8ab24c5792489591e1c0838d168d59163238262ac871c543be564184da0aeab1fc6090c321d1ab1ec0eb099d39d61e78e74ac77014c051557d8eca))) (q (ReplayFast.packedGroup 6 0x12940818be703ba42ac6d185d30a26063c48187b12e6a36ac65983cf2b4a113c0ab96dc82074fdc21287b12e6210cc06980cd27ee1094252850d030a42ac48185830bd62f944be818f0a26171c94d816f004605040818be308625c94a9f529ba7ee129421287b117d6240c2c195a5039e2e641bc867d2cb22f3a929c4d91b3932de2e6941f19ed240e9298433094a10942868185196e02742c692fd253652c4acb86892a224bcc20b84150962240c2af8565087610f406093bea537163404e83a9253648ec2b681930902105c0c152fd894a32dc2c6809d084a10cc286818524a64fdc9c592fd0f6252dc51d9540a96f4fdcb9852fd894a32dc2c6809d27161094219850d030a494c9fb897d2a81499e1d196d8a4a712942c58425215610cc2868cb7013a104c240856d2a465a9a65bc42527ee1ec46c68d910afe32da219d3f708665a4a90bc563032e485a773c2670db20be244cc18f2e364bf46d5444f8b065cb2219d3f7113210cc22795ef1b29113e219889924ce4fdc27785c92c1615fc2fa88b722de52dc6ab44339132499c22384330afe12949fb85eb1a4a34a427785c90a262764200818f0bea055c45b88bb1146229c218970d1a4e026c9f883790ebe113c28392531dcd431686290889b3719f41c9875e913315fc9fb842511322f843d895911b352266933857f27ee13bc2e485f5117222ec8bb88a72e465c6cb9c8425094a162c2bf973711315ce62bf951f17d55cde3909406ae474fdc21988b721d24f746895267a7ee499cb49d71b1b5610cc695818f25fb51d46ac5267ae36499c2bf93f72e4610cc97e48998bba226297ed3f72e62129404e858d27ee2fac5df8bcf0b9215fcaf392fd2d25499e2bf93f71b2232deac88bde91335c248ee4433894a4fdc21283292156499cb8d8cb7147228f46cb8da31b56226404d8cb3079e0e2c2194899a7ee32dc5f381dd2e3636ac25284252156368c2898d9724ce160c0c783cf2e6a32ccad281572b262264b96d0e923465654102879d085e10c407286d911ce367265bd71b24ce160c9fb8cb72e47366cac88be0996f160c252842521564fdc27785c90bea22ec45392a1196e56940ab972313b25cb265bccb72b222e62b9ac18f0b064fdc2f5867d07161f34218936f1b395cce9508b98ae47055c5f089d917c9499e252842521564fdcb919267013a163451d8a3f27165502933c42527ee129485592672e365c8c04e858d271615fcac88a45148e5502b98c57f0b9a17dc45b90e92b224f746ae5723ae36499c9fb8d8d1b2256b62bf9590a717064c0b781d0a4cf10949fb84a524ce15e4b8d938b17d54bf633984e525fa2f8a9c5d2670bd62f7c5f08be7179e173c0f387712bce483c272891717c656b4084848b2715499e8558be4894b1294b9193f7084a2d7c3d88b63236e2d22252d71b03124fdc933971b2e464fdc25292b4ae5f003c00f817cae5b56446d3572ba1020382b94c3c91aad499e9338d58ae4f05844ec5331a66222eab92c553117522f639088bcae474fdcb8d8beb28f62f9ab90d1dd0a8a162487f571f88421512b8ec645222912961e784a4ae371ec421257198b16502c29f842100455c5e3909680ae23466ca3083e4adeb18cc12456f180ce0af299ec04326795bb66c194bd1a99478627084e91802302424991e0adcf231441056db82ae4732b62c53f269a4772b5ec709028148b6916886ea8134b9c3af859528115a5e1e3966dab320f92471c8c711c5550604e850f255e550407d8101259a4a62aa0c09d255e040428780d52b8a03440b79540ab3315fcacc55eb8b1a4f9aacdd23f23b95666433886f23464754b6d54ebad2e52da9fbd6a52d8a4fdaa30c86922ee4a4a9fbd22117b14f6e8da88daa14f429c1f2539ba35217ea9c4c2830cb14cd61d78f84a4b70eac7c2524587be3dca617c3910afe30ba6ccc4392b3122f62ee933490c31d0492d476197aa13945e9460582124fda224c8871179109642a84251b522fa42e6857f0bee22dc87493dd1ab5109622484251b3218142bc872b0ba2144c42a850d0ec2218494b938911ea22649509407248a32cc69581572b494e260c785eb2346228c909842f086251846d5529783ba174495290888ec310942868d990c0a15e439585d10bd602742c6818f273619cc3ac876111ee055c9ed486188922154b364449884a3664af5860510aa4a5c5ef84492dce2efa224c50d12fe25f439585d10bd6063c22486730cfa2e6404d83a32b4a050415e96d902de033402e8022889315e4289875910c223d447f88a323aa11242fa53058ed64c1294bc4250a1a3664af588550c0a02742c685790e5617442f592969b3318146cc885515fe07742bc85d12b362d7a5acc1572605181642a8b590c0a2f940ee8da30b9653aa302c42510aa17ac28693890c0a1764b3685832d7a5bb4695872d07024b8c0c794071b5623d447b91950f0a166c451842f08625186a308d9caddb5bcc30256bd90aa109428693890c0a59b42c185db0b1656a40bc91dd0e425af4659971111ee46549978d58ad7b1c842c188552d6e4bb445d96710cfa3272b38c8a70b061d62b36c5d903ba3634a75c57f2b351816212850d27122154af58bdf0c0a2efc8cc8bce8c0b172c2bf96ed11ea23fc8d191d50c0a54fc5f181092ce14e26a7d817702f2476ca7593890c7a) (q (ReplayFast.packedGroup 6 0x31d6637948918ed30fe0a581ec93e7266c112809d218e064c0cb89f32b0657124f9c225013a073c06a850527d91d862828225013a03543b089f727da073a3b0c99b2b061d840cb89f1832657123b0c0d10ec21b244f88225013a48ec1d0850f25621c3424482eb22160b7a4f8c6850ec3089491d83a104c61d8416f809d0b1a074428280d5293a02744d8c705295d1d86112923b0742027406a858d03a21414a4e8183003214840a5969f02ae0de428795b10912159433987b70bc20fb43da94d7059212742e18763136215fc3af88ff23aa27c4bc98761269252d45e349f18afe22c4bca49b18b9a15fc65b8b3f0afe30fc63a872d261e464463d499b8a0a089404e80d50b1a183c007801f222a26c41d0899b030607424cdc09d0b1a266a4d8c09d0b1a431c4cdc56d2dc11416112809d2f224ac407289b10a0a431c0e79763030e055c0bc94d1133645944b745059362089495880e52f2203541d0977f29a2266c4f8896f031e350ca3d84e5140614144f954d18c3e08fc11d860f04820b7c366874728f926c611292b101ca0274bc8979d074227f4a68977f13615e760e7976302f226c44fe94d1a9a22862bcdc23b047a0e9415b5791967a5e42bccca1b14c227fc8cc89b4af2f175c2ec8dc0967f15fc59f579597fe5e345e1579397fe1394603516583ba459467b5791813a089498f80d12f2131d663a84e518e15e461128d4725615e3e88582630c8212126a1c1dd0afe17346a1578d8e5a5ac2912c57f26e13f16112809d24493e1ebb081299f8a04a27b8cf711f0d5e2e315845700fe552c2065789a17e4c0a060c1d703a6014c01a80c0af0f00dcbc2c64104c55e0e290851b030553160ca82212989578e2c581772bc55e0638b8320aeff0654a79565581a64bea102c1e7031e0f241024c3d8baa30f4a34435586aa5952663c6270cae331abbec62b1196103443b881aaea718e440788772ea60932ba5c4ed2e9511869458167114214a404c40c381860b2a0d0c5850aa2068423052718b1649c2bbdc58927cd5de6294891122d15dde35282caaeeb40f47ee832b20955dce823977186ca40eabb7d76d234a563abb6c57f0bf55dae2c3839b0eb954562c585db2a2a477abb4c3512c395d9e7da8fcd050a3eaa7c3cf4d1e9e0a6c7ab4f299e520cd47e74f719ee20a441468f869ee33dec14a8f70aecb45746165763832a088486357618b9213cc2fc53698bce17249b4575f829605f2baec105043a426cbadc19b2b893c9e79383aaaeb315b410a560d8dea5832babc8b72346563c45d818b078a59eabaac00d00120c8c3098274aea7058c207575188ae103202fc05b00be15c40e283aa83ff0f0c0c781dd03fd52d62bf94b4ae9f0624a2b51b5a7ba46d421b542fa85e0d6aba6c5cd0bed4eb61e393aca90f0454a43574b8b9617e2100c4ed040622dc1004f359e6a0eaaaddc08d2b7557761e195dca92b15d4a4a55238aea548a6d9c57f1b65564e2bb9592a46b04b491a559f8b1a567a9a2c5e9268950162c19404998b08f46625519871a54624b6c51b12d94fee2c193faa777161c9dd4ddf829a377a8b1c38d22c554160cc9504ae8f172c470563d892a1aa2b04c5cb2c125ada9e0d1a32c0542960c790a4840303ac27697470bf6165c2c9854904024f04b1e574989ea54eaba3c4ed0bf2080c45b57458b6215c23a6c64b0e995d0e3b2837b23d95d06320804104c95cfea5196210f29107ea50841f04c958563b28786a4171fb48fb90e91176482aa43c4932c29482e4fc859724153a6e2c08189079e547c74d859721494ffe2c09486a6834ffc48e4203911a43a40758203040215449a0573d8312080ab9dc5812d6d5ce631f870ca9db0284a765735871a0e0459c51a7a34e17ea6ccd5c10e1914162828d98a1930e8c86457339d0a0bf2b91c6852e455a8601e96a0a9db1634a7681d4ae631bfc17c572da7ca0afab92c5cb24955c8e3408622a8671474a19571b8de24962b86c1bb057950bea178356a7d74fac45b56dd89da3622b6cd07720220b4481356a78b9645a2b49c6cb0a121312b2cc51f0e9557c612095f0ac1b042428095ef8926136aacbc6d50f2955ee3989406aa8342f43c3487b8fd621eaa91c5c70a4d534e290851f21a130be13695bc83cb30bc0f252238722488a864c0a1219152de03381d4a86b14243865427872a52b292cc493286917b62f692588843108429f541f8926569aa07d4fb23b6055ca6953f7897612cc26b410f821e58329e4d47b1acd4bf62b58064a4a721dc4694903a71a0e3444cc6732385213624984fd281d117e249824a8867141ca134425887e239a0c2c4390c09040e21293f7094a10cc2ef8903020622640c28d2b013632cc1c9867d147628fc03380d5019a04ec0968be7028e48dc122884d1b46162c0b891df0a7e1c841ff84b108be10bc2189252830b12940c28898a54b112495f529b89d24f24a9f445f8b061d6c86c845e91334fdc081929b113234aa8b9c731285245ccb63529b9206160c94d93f7086614340a080e502062efca688bce8207240c2c184a508664fdc21285eb2156040c04d92a51b4632cc0c785130cfa0e2c3e6842f0862367428084932af54a962528103030b109448193f7030a1ec4b98529b83ba113e2e692a50bed061604d973311ea468c5e7920f0f622faa081d3f7084a) (ReplayFast.packedGroup 6 0x60c613d828d1fcd47268e481a6b05f3b2c76182791d75425e8b7909692e30dfc4b8582d817241e2c15c731067f0e0419f47bb813a48ecbdc81cf03261eeac14c385304f062c8b5d16b23924862c12c75106415d460159750b0471b9c35458219fde0a447f1581f95d23b12956c5810ec3062c95641c58a1e1d820d9c1c5036615c2c0ec80927b9606e2c585f1032a5314af186150ff150ce00e802103da50cac0cc6130d1546ee1de91baa4670c549195817a3f2473ac0ac7d500ed604e25b846ca28700fc8a158118c7e4f52ab4c1a3004e01f2875c65721d5559e3299568a1d719fcab390eab01f196c26480f30dc223143f04079809200ac31884532f4a047c03c580d8b16475ac05cf6d05a23dcaab4d569119544be017912eb0134434477487980aa06e405146b190f21ac2701c1451c05601e43f87d900f95d4e46988d52ea61f5c03e580586ca3d7ac01c7d13003443446557ff9f4a115c7ce57fd8c321b5abfdc2cd01bd5fe622380a4835306a4b3d57f791b622ec8fb8587239d5fd61f297f390d647dc8e741a9831606a2bf7cc011b86236c45c91770b9a5fbabf8c7f912155fbe97c8d70afdb0f743dc57eb870e5ba4a3657e9a1e2150abf3c1a12d5d5f960c59518afc7162405557e182ae0262708c0451c215f7e9ab85708b2715fc27485932a92223444888b7123617d42ca879aaedf13b4bb745938afe167c2c99492a62715e43959312a8235044089484b8bb2212a094c5cd060604a2964c1612591129611584a4a7d74fac90357dda7ce4beabedc39b27d15a76a6085a32d3957fe2ec95feafb3170490257d789d64e12beac5d72d1d118e2e08214834b05842e685810fe217d20d0c46302ae06940d3875703415f4e2ee85c2abef57dc3fb4cb782ae32da04ac09503a92ade55b88da825304a42fc57d1830e5abc1bc81d2af9f026c0ea57cd854e0be2b44d1f72d115f2e1dd881ca407079c90157bf896e54c21aac64b06a95d463159750a913196c3499488ae5b0e6433e8b3ead97176c20984c489bf0f6408b87af0b7a170426f856d0439532e1c894caa94f0e8c863c0a1218d31d63fc82e729ad0e5e1cb816100ea31d23ffc7ff0bed2d16064869d16894fa68d49206a6c7160490388bb23ee50fa984c0bb01b537f602b8dfca5ff436494351bf832a085242ec76b0e5a0e4418a885d0b2e492492789070a964d8a42ec3b5237e4fa442e407990fe1f6403c52b9ad96170a90bc23d047e0be27d9c193242d0b4e7d994a705a63ffa7d9cfb71fb20b447d94fc38e564cbc97f964895db00348684ae985260a1c7d64adf95be3cea572cae5065e0ce47e14ae59f8e0ccc8194adfa612412a56bc37b22e12b2e2e992b8957b0aac7424a99839606dc2b84a8b8b0246ca539c09502ea0954b96493387e23dca498cae912622bb4bdf87b515ad24c6565920f123a475455e97bf15ae24c41d097cb14e524c6565920f123a47541e587712f7e2b5c4998931151646dc2e69207153229cc1e98221032a3f0410d80c1022e15cc2c68ae5292613a456f57cba40e2a2aad7c67d15d713a459f4abd957a2b2c54581e315d20e04bdf8ad7296a2bac3d98aed0ee20f2c18a95af241d50b62e6942c83b31dac0ec57bf95162ba446d97bf15da5b46b6888c2af7f1ec4bdf57c98afe46ca8a7c38723d92326464914eaf7f2bacbdf8aca86bb4cbc0ab83130e420d72be3c7652f6d5f161c7815f078a5c42be1c9012f8321c4bde57bf95d25b96b7297bd870e4872bddc5cb0b0248b49a456e5adca21ba203c76b080d4b862bf92e0af73065c04590c6a6b3062c9ac57b7870a47b2bdac39b23354e6e1c7858127355096a1287aeaf670e6c8f957b18f9220aabd7d17729815eb62c0943eaf5702f4a2a56c58d8e188a94dc57d08624a6a8c6d18d2d895ea606780d700454da627288b126d222da902c217240a0872922cf8d248a3e12b19d6330a8a4774260858927a939c628e851f0b6e16e4738433b9e3e3e6419d8f84af4f18fc21544a18d221282bd2c4a308a61032bd1c4c9295d5e8626484f69c3f1574bca4e1d9c3e38742b8579f9f1a0ecc7b656378c7e58dabaad75504c55e763329795a19609d40308570849f43bc127579188ea4c3a6f5cdeb04995b8606c969f81760852af5cd8d09d63672ad8c0130016029a81ecf511ee609e47af4f379e6e3cac7ee83351f853cde81e8f3706663d1a81ec33d066240f2ac9c0130016028a0b5c02f02d53d06ac9802d00623d02ac9cf2b005e3f4aa75c7130e360d7aa68c1cd08fa02aa31bc637067a00b412654af8162452407987df10555276410882d291309ac00282c4a7db54c4a978480a7670f6437b81172a014d261c2921ca39f0e148e74761844a1d8494c530f8c7e1a2a90fc585243d46462c691310046022c2405165831e079c3b88315237d350e0f4821498eb4eccac9487b813a16342ed841329f6142caf5848102e20334898416b82d621ec20849f3828a05a24f8c64927a9266e31e87468a0b27cc1d295830ec2266c282822513e2055c63a83a106f235149a487b71a9531d6112899b13e60e94ac189f102ae0354282876101a20de41f68c7525f631bc6b694eb1b7927c604e858d2b3e27c40e84c75844a0e94ac1837907da4bec63a87b32912350c63b4c7598ea52246bd93b11b9d350e6e691991af5))))) (q (q (q (ReplayFast.packedGroup 6 0x4b4627484e5145a28c4abb8a4325da579439091db146d291e52c8a46a4230f2ca494aeb834a255c4e18aeb145a560c2878955073a1ec4516857f07f20fec52185cb2bca28dc2c4848100ce4bb48b387fe95d7270c27487b11486611ca9e41a592ae4b4449781a512aa28fc1fc94b1145a13a42bf9211116e2bac8d1920f148d48469a085f495d70fe4a588a2d09d22bac4d28195013622e48ca93730b9625fc925932f13de1cac4398a3695d715fca1185fa834b4b44497895715d628fc1fc94b1145a13a49828a3107f252c451684e9034a17241fc94b1145a13a4a1485dd12fe078c90d9211117227bc8bb8741247e1512a14ca4312fe153e274953d1172222c45b876b0b0e078c97693690eae153ca7e5305aaee25fc52196f924352bae968892f07f252c45168957071a4c14518957712fe290c2ec8aeb147d4c1698285c9147d4c16271838d167e28fa947c785232a4a3a968d2d126091c9e3939118a60b291c4bf92cb147d4b4651f895709da4d049689091145a4c149b9c7b114854c16a9e88b9232a492c4f7897f07f24cbcaf2872128a228da968d34112ae13b41fc83fb12aa4c9498288bb00ce01c44538a2d0d1212142c48a370f624b4452153418b9a25fa982c95512ae13b499292b3965e22ea796c7730bde177ca194f298aea4dca3f3cf2d0fce0cbc1998f28a39f150c51b41a5834a25fa7e7c8b72c4906960d28a3695cb2b94bba4a6787920f2c4dc4a59a682483a2a3c5471149295e9f98cd294ab079c0f1896294a70f4c7e04a4f8ee21dac5334a498b0e5fccbde4a3383ba472c9594a1382c2473a4abc95714a92626a36872b260a23da4abc9571466262446d88c310e25ef450949f58b1614fa4d5c57f0eb9255e5098a5914ae255c4d591b514a9255e4c48a5914ae3f3c4fa8a13149e255c1d081950442340c52985790e563f0c9978157121e24340e991d5113e229c52a858d2852548c3ac84511491293e52c8a57142626243b5838d0316293c8678a54949f4994529858707f2055c52a90e1240e1c8445b88b9117615142a1888b114e176c2c4875f149e53f45244a5994aa284c3d98a5911da17344c4548f8e4251462c5984a9f9f284c1c08a55296a295c3d9945114b13cb63f38f2d065a0cc47e7547985665e1aa28d2dd1311338e2be8ce2a1df1a3c31986b321de5572372c1f5024e1b8e0ed93c68c031b8c30086e4a88f5c0c04c53a58bba475a894c6c922514ce6462882ca5df1a3cc0752e78c52115c89752bb855e5da294fc4b701b5491e0bc94faa3f757dc0fb4e2383160e34a8d91f90225384e1d08d029a1b4d5439593a49a130e2c7c24d0382f2491a67ec5cd19d31dc43cd91a50225220627184310a26173c2008881111642ea66ed2bb253d30ce33e92e69773388c1314b339d7a0a0c7d64ab58aea524a4f2c3d30be20414a6794f313ca16ec0f5855d0ade5e54308866b05960bea4f2c105299e0bd417e81eb25dd278e11f823d020a0f4c17a49df87962eaa4b5c9df000e2eec286896912d61edc0a38bab2f664b6c57c406b879601aa4f0d20f175501ae035920e93bf2edc5dd8bab176217242bf87710796524c27284ef176606145d7494583165ecc1e288f3035321ac1c381a88be7045c3b4459984f64062248c5bf0989001e4a28b331a1a001c6198ce907926102003cd0d128a2ccc0038cdd06fe062cc21448faa3222ea035d479291d001e5dc89451666001c0358223028e0e142488d0c80d72ee400389451666123c6869207116e230c8d1887100d6051c1c2984c891f34344a28b33091e051c1c28bb90923481c46188713099123e2488bb9128a2ccc6869207116e05ec4a28b330b9a481c45d88a723ee166467e85890836123c2a14599928a2ccc2c085e506520e3445f8591153a0134709459183164e3499c938689232ee44a28b3303163424a288d0c80d727944f08591288d001e4a28b331a1a16042f28ab50316278c4ef838d2a5233f4be08d0922c6162468185c9210613cc8fd88b711722cfc2f9948102ae222c03580690e42150c1ff8bb92faa056425485990922001c45157c1928a2ccc686838d03164d2c5dc4d1187fe5f524a2d7c1028e33a46868945211222dc8d1920f0f6a3442be0cce9128a34348448cb7af82230a4a2cd0d128a2ad46848bb919d2078c65b8d032db760ccbb04cb79a1a173465b8cfd29f6055c3f888db1a1942febb090bf013132de4a28ab51a1a5d2445c9177177232dc6199847153a5b6cc248146b09b487467456db832a34342e6858b04420e9467496db03a5612e0bc8542a88f33a49078d10996f511c45b4945977261446198d0d128a33f42be984b028e6134ba688bb114e4a8454e83a5196e4fc24a2d8511866612c0a38d0d128a33747e28bb902f2077468491b9079233a24a2d84b028e34344f08bb9128a342443d81c4928b614461989451a196146c25977f028d6136112984cb09f0e1c3af584d828e612e5dc8d0d11b6612646188712f7a33a2c23c8bb308b229c9505843a7a22ee2c20d2b5177160fe0ca8105042960f63b8914eb0770e6c93248ad8e5e1c9445658398aba53cac1bc519294160d611e823b05715d968899764a9b71484a6d57a781a65e9ac19d0bf2981518e2ef9462a467063c91958318b5a1aa280bd831202e3fb413c8fcab06360c47dd82811f5d) (q (ReplayFast.packedGroup 6 0x255e17f8ab6925b0e8cbe747ff8e421caca288930891f0e047c5444f84a24f920bec3f90e421cb4395897328a22632095c17d089e04ac515947b1435113e3da817d02562834910897a825705f450d899f0256123c2bf817d07a63f044bd81db089d123e0be89570ffe254450784e9136e062ca94892d299e53cc4bd85af0aba123c90d49b782fa26dc4a849bf82c2275a3ffc17d12a21ffc4dbca17136e05f450b9089117647dc4a8857f26b11ffe4a8857f07f216244bd92071176229c8fb8a4c825715fc0be895707f20fec506812b12a20e6c4df87ff00ce27542fb88bb1422285c2c484850ce649f2508c17d12a215fc4ea85f7117647dc98d897a93ab17344bd47ff92f60e6c2bf83f90b9a236c3ff88bb02ae058445391f7142e45842c496fb2d5d26fe5078a0d12a22754274953b1176229c2bf968112f6173427489512a7622e4861857f137e115c9648a17117647dc1fc8721142215140ab935894231734274953b1172430c2bf84572592285c44585db217628424eac4e9266254ea4dfc4e9256654ea095c99f02fa28344bd88db118621c409589d5137e283c1c383eb06062cf449649bf82fa25ec506812b13aa255c4df8a2b11b622e48bb85cd032a13a41ec8a23125a04a4072936b03e9288e0ca9372825705f4506838702fa28344bd88db1176229c2bf968102fa28344bd88db1176229c2bf875f0e420fe409589eb0e5a495c5118a170bba6032095c8db11861f9430e812a937f47444bd412b825626fc1d182512a4104ae33983f907f619f4507858d2af211fc59e806709c224b4182812a94ab53f445d4a518aba4812527c76528612936847916726b1292e2b79204933f05f44cf4a01870e0f14b3649ff85360a5475c49fb80ce19cc95f49cd8afa33e44468fce9373055ca5b49b782c225ea4d4c385269525762be85c92a3d24ee2928f4492730c4c1b948818b9a49ca101c57f285906960ab8721286505f6101888113220694008801d02fa24ec52880d9135224e44ae81e307fa4704a348a5b0ff6270c8fb9319149524ee8e7817d910226440d2817d14c224ec3da8a6526aa257eb7b891692770f2c49d417d834a080c44087b314ca257c4da83cb044625744c88011004205f40bf8a5b02c20f4c790417db07205f24afc881034a080c4ae87b314ca49a44c848818406069444087b7135a5c2c4af49ada40e17344d3c8b9130f45dc97c417d8bba0fe4008802102fa14fa440c1a51102172c3db89949103069447687b51331080e0d2895704062cf4440857f134e260427487b51332261caf3977f12c5261e2e485cb130e55dc4ca49a79102080c0d289570f6a26b42e6857f167a269c4dc8a4d27ba13a49f949a78b9a15fc3b891b7134e13a45339492935b0694bbf82029103069410189571322220449dc7b514c92206bbf89b5031e0f2459e8a4b0b06179c49d8a511102296c4d694bd215627fa4d6c9b507f22984bcc948f230d24eeabb92bd14c2343452d4203834a24ec10182210f6a0f4c7e085af14ca2644010862130360f2c52d8d0d13531edc530493b8406473c528893912ae007400b8119136a03ac49d88eb14c924ee30e860d1e5a4af45308a5b0e8a1cac78c4203a39e06944ab893b139a080c4d487b3079226b24d4ca67040713b42bf89b70b9a17d445b8203135226b479694f1137126de52a857f24f2258a4d6c9a9136e4af4af289ac939b255c49d84ed034a004430e80210c1a08843da89cd1f8216bc3db95730e8a293cabf818313f64bb47928a5d02ce2802527d573149e15fc4c689990b8e484249dc1a50f6a24ec9658922a1f30f5c7e050918562595a523c5ad0f5d27361e981a492cf546487c41a5948e06944ab9409139a2cbc2bf8387077a259c49f97bb260e1ec44ca4967a1222cf44b3892309da469cb5449cd9322078ca9195830ba625741c383bd21222cf44e68939060a0f8696283e0ab07078c1fc83fd12ba296c1c383bd21222cf44e68939060a0f844349177298229442ed96932579548ea0483f93052548c52d54098b1a1624a048991070e2574c138a5aa8130044010801d002e2cbc49f95ab07360ef48d553078afe0fe41fd89992b060f04a04850f260d57de1828ab6ab07248cbb78998aa472924bde815710d650f42a15429843e0654a14523b832a48eaa8cd19328d953f64539680a98f0ef4b6f54338bb24c0c2948911237905f60be91d6a8530f64a635373843e531a9a4c18b2e0105f63a0817ca6833e3c7c984511f214c1620097d4948f06945238981165e292a87bc0731db9291e4ab81a5148e13a42be8cb70bf52cbe65b88da948f291c5288b2f0a1a55dc530899121ee176498250f78bb21dac1fc83fd265e1e1c39586ab21ee296a982c1e324994b461ec810505f52cbe52881a512722cbcbde886710d6468c453958f14ca0e1c3d88a61257a51b452d4b2f92ba01c49688b2f10d54b469a4895ca57b176cab94a47948e06928e7c49f0022007406d4aebaf7a436c9504a479322175c0f192c52f79270e28486cf2d95069651f8957148e24bc27681a513864d045758cf112a92bae523892f034a270c4ab8a3f0afe13b49a085f51176213c9438a2d114e22e41fc83fb0b1a4a74954867308fe1424518897f0e42222c8bb83f903c64af4bea81570a4a473a523ca3f12ae2bac9689341148d) (ReplayFast.packedGroup 6 0x542a565c19f12ce1de43b981810e920c8479a8cf70e5a0e545659035062a2f5a67bc9670ec62f1c1c6872b21c12b2e1ca81630e623cf24b3c77312ce07943da8be8944352f45c749678b82288456590f915960f644b381e50ee6356c56583150ef20c8451081950b8216b410b8f47070206f48194acb9596259c3b9876322d52b2e3b98acb03ca1ed46314acb9442259c95587790ee61d8c2d681dd19ee2b2c0ab8ab1286128868cb896703ca1ed43b98d5b0ef20c841bf8a20a32f07943b987b516c145ae6c0919718f93d1e5588da502ce1d247a350d7872a546a7a3d5cd1e8d287600680a692cf1dcc0f287b51a5923862e688e0841b16041c283bd2a6d07963b981e5041a352c3b9820d03ca2f2c5978d1e83cb45acb7281e521ae17043d29321041a2f242ec81e3077a0e1cbde8967143a21a46a281cb10bd45ae2e081e5141e04ac86b81950f4a4c8410f85ad041a1de43b9876313d22ef468e8ab91a321764ba588b9232a1e143958d1b156220060bb8171103907961068317041a07944009227188520060ee85d910021b420f2c20d179207945bf50d7870e08342d687630b82435c92d916b15f62d0c0f19537243a46ac2b9886910be2d028b5c20d0b5a1d8c2e090d724b60f74bdd818b22da2f24621916b03c60f649028d45243a157442f8868a4b72ef459b97db1a39435e1ee83bb07860ef45de8c37166e34742ec838503164814903934b0aba066445c8d1b28b2542a18bc3bd078630da106d25b041a0c5c3b987790ec616b41c8872d07ca21a48ca92490ba2176450e9409037a072c8a590d6a8130f741068391075628729ddd23703a1496e1069408a2fb1cb4924890d114e4eea86bd23118152ac62c5914a841b0eec3bc83212376435c558877907761dcc1ee85c10b5a45f4106821d213606548a583ab02ae5052106c37b1562435c8be925b0ef20c841dd877307ba17042d6820d288a099ca19914b037a4812a22c37b1562435c8be925b041a0eec3b983dd0ef217042d685ef0f42570c106914b240a06f40b881771fd608f43fc525b8776170410b819524b550ce819836b1fd5496e1ee925aa2fb0f0c18b876324ba314a86bc3170ec645f486b950317b145f63b19432956317041ee831707862ac43b1917d17b2435c5eb517d8ae645f4a19d25d1af52ac62ae83bb0b1648145898ab118a54fce396904a90bf17643b185ad22ee46540f986a10f090c5e18b877310be0f0c1de8c5490bf217c18b93f325021dcc3b191971b0150c68cb8d7ca8131e947c653f38ee64a0463e4a2187564daa50ec7a5207d0c5e1ec8779064246ec3bc832127e6217c3b99409043e360456785cd062e072c0de837b0b9a1dcc2d689d71aee13b492b9481274e35f218bc77306f6288450e9033062e275c3798d772092405427694810606561c59f87210e124464ac0540987ba1704902885f0ee62d540af8199281250561bd91351e7550261ee83aaa7e70f742e0837b07b2085c0ca925a90bf1dcc3bc8bdb06420ef418a903710be0f645c753e590b2219a42fc77317b60c541de876303ce0ed4c0e885ea6e70a2c810536b862a40ca127c633049e1ad2460c6332ab22302454c76b03c622a41db5359842204dc1165353838e02aa998c04f2ced4c1e2e39480a5930a143de52c5985e008a95fc29b06114aee1b28e3ea567146c29085630aaa060c0ea527d85625e1293cc0392e3949ce316827f0cae19fa28ec65f0a39232632988c8a39f115c8e7451d8a3e147431d9414a4d3012408e807a9127146c29080351125498e019851d0a4202e4b714893837605fa27bc40d112613da44ac11f09462252920c65b1baa486eb7386e0a203013c26491011ba91efe0a287bea203207c3ef80f29227229c4894adf95be54cc79583391e8d0b16349865922020b1244acffd08a643cc44a97a0a42305340bf51a5a34a4e7a70fc56f1c3d473e015977ca34f00acbc551658792459261ec4f318793ebe2e88fae96d700c45b549bf8aea26fa8b3c58726b145863bd9822a25f1724a224c2f811230ba816c57b25913ff631897a49e53172479444a185a21282701c3351c053fbe09897be9fd30ad4a6846358c6a44ba4cdc71313353f9e2e6979690ab1dfc42a4fdf806e4aea723c2dd1c8d3f3eab8812a8aa355d409540818aa202027ddc5db2e313ec60c596169f5f15e4931441f8bb6107a6cdc5831b353ea60c796509f0f15e4abd4f2d8bbe5a4a792c09f2a213c8604292409e335c8c284870d098a105473f4ecb8572071c15d4ec7a8b64f7252bc5cd14ad3b0e2798f869d730654a9c92fa9cc300cca0b4cef806602f47304ced85625da25b5c63919de08ca59ec03f085a1304a648cec956f18cc83d4a6785060a04c1744218bb6108233bc67714ce3eec1428fde94cf09fc13c902c8cef3ff47f382911f5d0a1e1438a670cee0a6c14c8ec694cf0a1c7618fe3053a3fba143c28714ce0a0c1428ed694cf0a1c765828b20310a1e1408289050e3b3a2ccca670b325d9c14082891f79299e5339821051a0a547f44a679f563ea414d8fb08b3309e413f859894b72c0c5a692dd16d51ac6319955c882318c435884109423041417e4445888e111226fc6f709bd283e1ec86f7022e137c3d0942493af1bdc0ca83d9022e137c10e89d58ad64d4a4dbd1d52e91267e12883a3056d))) (q (ReplayFast.packedGroup 6 0x1564220843f1bda0ec4a85818115be5c041cb823f2b8a03221cbc2d305be336454e8b29175233541cb8cd693cf00f4bc24943adc204e4b70822325ae041c668823d047608fc15b8dd905a60b7c1bc894313ce276c4b491d3028d3346083850708661a1ca818cd1054e59d43e54cd199a2376628393b299a3334408385072dc2088c37a84db0b5616f46ec4cd1820e141c21986870d065b8411192d72a064ecc9bb86f5093244ac19286230f7200ec06887371e6a03241698147070e599c6685703848208ec79b5701977e2ce46928d2b1a465c9c69444338a0e5a1a0b1c43302c62bfab7cc4ef2a755bae0198140add3540c6a08140adc70dec1bf8b24aceb041c06895c52a0a59d28e9c23f047a474c1dd82f4adc31bd4b5cc1070a0e136c47385bf2eb146362c581c12319325e28d93e72e55325664c8c9509de325aacbd5971fa95a4e3898754acfb389c17a56778c1660629f8c225074a4fc2b28ce47073e33d23dec2850f7958be004801301c15386025865729c11ef689087bcaa070ff4a815619854e585e3329712ab871f743f08811118a09342fec5fd0bfe1b82acbd009059e407aac3cf512b073db41678f72ab030fec1fe84d7025555ee1588e40a79f0fec1fe812b0a0e4f3aabcd33718a655de1e58c7eaaeb2eb46875573a8f62bd2a47c0bd291d55c661a92dd185554e605e82caaa6708fc73f55279f8e400c1679014aa070feca81812a9cff1bd40958e7e9cab006c72a55238bce59f252bc4ef14ad546e2de95471135546600c800d01c1544628d97d2aa07141c26c41838b0e42a200fc00f003e060a94cc50f253153f600a8009030553463fc90cca88f162ca235491a21a1962a47c03301c13846708841ea8df041cb0c545b80663984b7054598926551aa23c5dd250660dc9d254458bba1512860c5cd218150ce0a981eca27b00340a9913ca863525c34553938032003406c50c1a18207d2536c00b14d94c8e304860b26460b2a900c64b0f9546b601b825ca0330e540af8587288d3f3602682be9a1b0f2c6864fbd8c0e4e4a6f4c35104bd33260e981932b45107620e8488993705e40e74c918ef21c4c3d749cb8032549a196c32d139648041a68c189397272c196cf851f020cac197832d1f323d441aa8f1e98333e147a883371e3d2abe2ef95969397272c19d8325001a49724e5c04120fa182c1314339a07e3f444e58339066e417c1a68f3e939740fc7e8832b206d271e19483a1009a02aa44fc225011e073a3e4c7c905260a647de47c9a0320a3c7e647c787024b8a028c0511846306cb858b7a8f8b0ef48d693e521311a561e591b280a301445cb81dd23ea32ac91087b519391956a74838d271a05649c380490f8a1f243e3881f080f380c465837280a31dfc0fd91b51746014460c415b82f2056a028d221196617644e389cb07920144664840721662c9c0bc8ec70e424f7405988030626216c0ec4407a44232cc1e481571d8e1c8420387f728d1101e87488591bd20764593815b862602ce1d0835a80a317641e481e70ed6063c2f585130af21cac7e1932f251e101c0b2815b120e243c18c90e910b22abc451889f040a0edc34a80b300a21954293862b2651306660c94311931306660c9035195252f46124c199832326c8da8c90a863332cb178c22a82b08941e99654825317340fa96cf0252076c0729332a81307540e7819504594f0e45c9760a72f1764a48536ba3ee3ec40ab91668fe317343f89088a6a32e846528b2f199148460c0921106b1429e840915a99a333445d48b2f19b502561d18094877f079c1df90a6a55717649a8525d86965872751d25d0242048c751525d9d56047c777525b871a0e1c592481980ee206432c52558c5a0a5c83d51c18daa49e28cbc31d0e3d45ae2ed85eca297114c5b54cf785a20474250946f06152b2e1c096669577078c2ec924d265d27be56f907d15c9259ebcf8f80922308f411f82f690bf4c0c3fd91f722cd153e00493c283cb1ed40f2445babc24cba219c16702be2d7219fc00b272d079656589672296078c0f2843308b60cfc2c5885f1172465a19fc7730ec60cfa22dc7790ee6078c2ec87630b5a45ac19f44339596259c8a581e30bb207943b1843324aa2442219c1e51596259c8a581e31672470469489ed13de1e8c2ec85bd0ec616b46959197246222e445d872122ee465442f88a7109e47dc98187870ab216240ab86ab1a46151445f83ff1926573c219823115763e4c3ab8cf68867161c2198d270e1a13a4218850d08b6153c692525582be49745af433fab9a0cfc9768d2a867f0cfc92e8da29e7b3cf45725197886e34aa8b5cab102ae24460f985291222492a8a5c96703ca1d8c3da8d1324ba3562565c96715962ef45ec90358afe1cb4b749406959740d45e48acb236a259a81acacb2332259a565c5c1206a2b2c87c896716fe52e45c64acb9596259c57d94b9161140d64b381e5179e2efca5c8be69e7b06f479b4d3b86fe4daa565c7b5159607945f3416382c62f92565c96703ca2b2c5e794b9177d33de2c08d3b00e213d4bf34acb92ce3cf45de8acb0b9616b40c5838d1e8e2dfc67b8223086e29fc45d8d3b2fca16245e04f4783ce5baa67bc38d0316067c56587790ee617042d683d719ee085c390855d2296055c92a4f3d92ce1cb4b5c4cf78b8216b410b94d70aba) (q (ReplayFast.packedGroup 6 0x133a0e2c7b71ac207146288d7d0f6a47d46bf41c598f61e5c2de88e71516071449894690fee45dc9e088b92ec231da0e2cc7b0f2e2a2c6b081c4951731e46e641c5909608943b885bd11ce175c54591b7038a319c6d984ef2a7a524c45c83bb232a55fcb928c409517175c63b8a8b079a580c8c389170e4252a48bb885b03b20c4c8b64c7b8f6a31ec6e74807900e1f8c09351d3a3ee4c626b0c1dd03c631423b0d1f70ec128568ca91772d39212e50a884b0f6e35f250ac84b142a2dc63db8c0c942b285442587b50f6e2dc496f8dd09a93078ca604a1590961edc6e6484b9096474c23b87b51c1a46cc607484ba3a61dfc4258b250f6a2852425d1d30b7a239c2ea8d4916a2481c45c88bb232a229c8fb87b51afe1d944258ce5271a4e1ca33867300ce3144a7b8ca5225e22fc4988d6104464b926a4d1d30f6a51246a451d98de25ae28e9c5bd11ce302c6bd81e30f6a373c90797af122d33862ec96ff0e5a5de22dec5bd093e00d46bd4b59a08e0b547e345bd8f6a127c01a8c0b1b9e16f45458ce116b2263463b516da47e0d6a5acc7b71b9a2a2c1e691872c061c84a54891722ee216c0ec831316b13386110822518ee24c447580e501d61da46e34a8b87424b746a245bd8b7a127c01a8b6f0f6a373c1c683cb151516f624f80350f6a16f46e74c0387de406a545d48b1f0916f65b7838d0b7a0f2c1e983f1207d26361e983f28b7b2dbcaef8c76806b239c2de90970069262e1de831522da0f8a01ac03517ca262c3d896e51819262e5458b07006a2f946078771234224748ea880923b22e2c4c589312eda13b42f98c029317262c4c68f18951700d45f297bb181a5ecc3d88c0e806b2a2c3db8c0d0ed6172c8e98b8b0afe52e45e387b5074208840ca8c0f1c1a524c8fc893109da13d46018bf119c21634bb197b903a600d40b795aaa3f3262c4c69414a3a71edc8da8c0ca363079c8fa4a8b960e1ed43db8c0d181e383454551718f66303a8b6d3e50769269e4d38436a1af535c3fc821aa16b1dc48d847ab8f563e5a63ccdd1236e31e284bc5bd20a717344d388da98f74b2c1018c7aa0a34b7c1068da69fdb062cab14fcb8ee21dac6e84e0f87e23e326a4d2cb16e52d665ac835a942f2cbc5ae4a15942a285a5a0c1072e35285e6a4897116e5285696f92dd168116f65eb85bd11ce285c50a85cd1f9635fc2bf8fed1aae236c1c388b7117222ec46190e922ee229c43887e50da21d7c6288673032a3c6485a87b1126235f47078129206a33941f58d1b060a3294372c25107460afc03386e49fdb3f2c3da8d7e9f9751ec6288f0b1402355a79ad59911e53c6628692da9e1708841e987b71afa40d4abf8d1a9c1f13d42768d6108be35ca6ecc6bd2d8936fe18196aa9b7b14343864d958d96177c28697a7098935ae2849684992b0c041c5901497f7188c369968a96530e5479d45bd91ce2fec5948b51192a35f45eb8d570b96062c90383852f8e22e445d917127d235fc8bb919523ee31441dd8bd70b7a48140ed81f48b7b1bcc50b8a150ade066c0cc87af19a216b43b185bd0ef61de44988787243e1aac78c8d6099a303349664c9596a20ca41ee8d7d17ae062c90388b7117645bc45391f71ad631441e98d95194a27dc64a94e9071a459c39195ed02b2099c668903e992b481c45d91f71ad631446ca8ca5240e22dc8d187650f3227dc1e988bb23ee229c50b8a15271a4e1c64a867300ce24c415f8223020a09548664d9587a6285c50a92ad1262088cb2a4d6badde481a44cd2071176229c2c0889899b30e34af64cd782ba195266ac2232c0133461b983d1063620fc4314c95a40e22ec8fb92ad2f5a062c45388b722de53a41c6938d22ce54a439187292bda194c33f815904ce2344707837297f71edc5fd4499878a0e142c0849897f72d446ab8b210f6235fa590c385164120f63b68283107a1962590c3c50b020f9459097b6913353a41c6938d0e422262594cbd716a24d8c68d4b259afa2f5c5a895ff1a35239e4738dbf1b7a2fec9658d6a893312641f48b218b2a48b24e8d1f9255927261c68f84938b46548de49bb91ea501a473c7b51b2a36f44738bfa928f01d433e91569287057c0c583bd212a50dc86b492786f60ef4a9b921d0a96425c43348e7965e35aa37cc0a1057d1bb61e297c88c7745b4b644499a3420e144e843a7aeca45743aa43978a324f32107c23b047a4bcc24488cd124e271427a89c883f3041c96b96e104460e5c0fc913519ea083c1d386f5020e141ca81925909b644ac24c80d10c761b5c3c783ab15bd18ee3058643087f0c8c79b43a7ae0604e400792f30df24964b3786cd01c1083e1cb8cf5041e4b5cb7082230755083e0fc8107072e4b5ca81820f047a3504adc420f85720adc33980671a82455c4a341f9872e5b8496b843f0dea141c083913504460e9ca8192592a0249ec473820f219607e431d89430dda26ec64a8b21070a44ac7e590511e163fb482980250c5a37aa376c3a715be5b8c19296668c77141c08388e70ab2136c2db927b0be218ea0fcc23b03f25912212c6ed084907e60fc80372ce910fe96b96e1072e088c08387050df6239c220843f074e09d44a18c93164a2e6465996e329b9250e2cc8287006e591231dc63b28610e5eb7092d70866250c11181072a06141c4f386f524b2136c93d88e70b56) (ReplayFast.packedGroup 6 0x15fc1ee82310de647e64888a51219d45c60bd85db2e3d29461ec83dd077a5a045aa87210e5600d40bd953714a21eba425cb7516a61b4e42597bc866b0f74b44838707561b4c0f2823122e215fc2e688db117222ec4619177114e21c41f283bb020a1bcc84d9425063e076c81981f30eba0cd490e8b36a2e32dd45a9885d1685453e5ab8b2f16ed1b4e58c8b1b206a2c420ffc30303fd112e369818b0fda45c48b783f52856112a20ec09308390f8618183e0a1bb5b0c0a048ad8ba623cc8a788690b464a8a225c1610736174c9a397b30af20f148fc931b031659ec3f687cf2b2a45c448c916f120246843ce83750ebe1dbc3298285089514ae2bc872b0a55112e22588aca12b0e1c86e47c5af7a219c435916f114e0e441de87c5212a055c9d396aead9756ecbf841a9878a23cc0c581a8a1b70f9486d976a9d73087c75c529f807e4a7a919c3c924651b8632d86e0a257560489552db8c1a4b6a953c21f254d529630394a4912b00ac44a56c9825e505a70fc5631c3d331e1458cc6a9670b9ca59460d87f6183244fc3a1113d495601492549cc304b47305635869658d2816c5d320593ff60158ffc97cb07145f244218b161082b62c03f302559ee0c5967aad730884c0d45918b0e1642b55c4e3217506862c181a0949b161c5264a73874629ca977c04f25dd5a2e0169752aacf0a2cab347bb87f21eea919c76b24653ece2b48fb298eb08fc63a485d877a21728e2c0bd23895a261ee83ab070e3e12b42c0e501d61da46bb5675a262121ab37d0812389599e2649240ac8b1a2c2cc55eda442312aadcc6d118a94aae8b18c6a90fb0e6c396887d02be168c955939711ee5abaacdc10526065f72a80c6cb277714248c896ca8c3b087c0ca91af21da162c0bc92710c3a0d1c98b5191892e53ec209850902e24642904c48d2a0118760ca821f235e4eea306c60d0c3a4822968c6f325a1422e0ca821f211529462d685c114a24772a9bc55b0ade4f34902552b877a40faa0dd41b155e090444d51eb8e4247aaa80c4e32709531e5d68d80884305dc21046c38bb658f43619836a9174c046a6420d9636083462a5485afee08340ab91df189951862e0881ca2f345dc8ca9179298146068c08d80a7a30e149e884988f8b0ef43e294612131513ebb090bf2db650dc45c81570b460ffc8ca96fb0f0950dea959760a82b479437551a9a3525d829f5c17102ee1fe29f2c41b0a8520f65a992dd1685126690388bb23ee22dc8d1916f0b020f141c2818b09325fdc1ba91a127d60dc40d6815910794f362d781db2b3507e620d848881fb03f40fc53b3843e60fa8ddcd812376352a9bbc4d9025545169419144a6a310642a141a5a9f606948ed4927924e26e6bfb815f1371249e5ab8927168d4c0e11e823f05e926e61068d20824b26e409252e7ab4a05bc1d1809b24ce284c9b7814125af04ac6a352a78746026c9f0527b9a8607e2716c5af0b8238b290cd21906b148fe173905aa45f13bc52c4383999a360c1de8383245d482673f83fd289e04aa1f3c3c52dbe48241f3523b93b236e2467c383119d48be0f183e08cd31b6c36e866885ff343c17f8ccca45b1bfcb99521f85f60bf41638ddea4334a9c1ab520990ce168c90451f9878a1b4c1c29688a363045caf75181a5ba352a8bec6d118ad1f7e3ef80f0942708f411d82b68a57521429546d38af6284a1aed17710b60d72361c6d30d8502560ba8094a2e3174c90c91812059433e1ec90cf29ae04aca6850cf87b2137c08b856f0435423678f8f8f0a4a3e62842cf8f1e3e18d47cc505187b21eba7e5c2a71ebb0f6417e4f0b87b20bea706cf5d1ef60a2c7554dc79c3236ce25684b90b8535864f382de985b00540c98c2c98f759a416f446988d25d92375c6f702561baa1aed19506b90a4e1498fb686d740cc7f5836b207d31e62dd821493170dec4c54c7780a2332a633c051184923e60b388f8978f1b445354b73877a0d725b7d8291b0126a60c589a896bb0e14bfa435d83b20d749814b2588b24e1a50bc6f10a0e041ca80487d8bb245f201ac87d006a285c46d88c310e22c944798b72964b21f401a8a1711b622ec8fb81c520a25eb4bab8d7e942f2f1c5b7487d806a07145ae8da320a2355a01ac1c50f62285c23b8c67070a062c63b803511b62cbca749457219e22dc45c88bb11862c946be872302b245bc8bb888b142a229c8fb887119ca574c9c383eb0ce6019c620935104a20aec13383730636210c41d887d10624b9c842830a98ef35ec5b88dcc98cf07146d18da52e16355a50bcb6f142e2d42607c16f2b892b5e0f194c691df0c6431488ee8c77077431d4735b0121cd231dc38503162b5c84683c30c752f1e6bd97b31b9d23be39a980111dd2dc61cd921d10975bdc43445bd90fa18d20e2c1c516e207144258c6717162f5c11085bd11ce17543b58c0b0afe52e45e383a10f6a303c706949309e613bc498923b17e1319e0e28bd7038a319c60585bd11ce172496a917098cf07145eb81c5181a46c43da8c0e98830a7494e4a8ba45e0b7a2a6c19703ad07162a6884b038a3c2c6bd454d8f6e153442581c50f6a16f44738a8b2efe24c244fc175113d2a2ebb092cb11725bdc6e8454d8b7a239c42585d7038a078c3da8fcb2efe531408b893101ca37346e78dc70bd20f2c2469355122e246c45288910a9a)))) (q (q (ReplayFast.packedGroup 6 0x13465328a63276617042dd85af1b0617c41ee8d4d3056373c2c5908b1e32429a1f0c4d106520e1c2a496a30ba6360c0f183bd07c115261818dd30bb22b5c6c144d19a9a11846e7858b09a217743e28d8289a335346e9885d1b0511760ff845d0a921ec42a4880107b2275ca1488db1176229c45c9195111645dc45b888d0b9a15fc0ca8387165e5a043af87210c521b94564892b12522b3c39587ff0e4624c41ff858b02f24f348ef821d158e0394272921509a21ab446446e593ae0f6442588db1176229c2bf83870ebe19cc59788c30fca22e48bb85cd032a57dc467946d000e35dc3728ca8919f17340ca8d7319ca3294372c4ed0dc9212e46d88bb114e15fcb408721165e17340ca858b02f251448ef83ff2bee50dc6b48ca110e64324033929b1abd20061ec89d72852236c45d88a71172430c44591770afe2cbcb4087211096200455c9707159d212e4258d1f0e56346a425d28b2e0e35f2400c12b0b9a06542c593cd043a200481a89e91a324fac2a191df07fe5f5468b48018b1604ac50f8d7727d6150c8ef83ff2faa35ba2a4c8db1176229c2bf91ed2fda15248a793b32e2e38b22a4d7ed11b622e4861854910024a2c78688db1176229c2bf8195165e5a045158a270e42212c0ab817502de233c40e81db0b82241455797ee919f236c45d88a70afe0e1c3af8673165e230c43883bb2d5232ac12883a32cba527a425c8db1176229c2bf96810e422cbcb4d95f7195520065978d7e8a935fb40ca85f10b1642ac2ee86151e1a4a041dd858b11b622ec45388b922ee17342bf8195165e5a045138721279a20048ee445d909607fc4eb812b07b250a42a4845d159a2b9c20d87b115dd106e1de8387131224c420d97bc911f16bcaf1441b82f2162c2ec8935032a219c4348859111a46540ec91bd06261c843ff931724e2477c2d78ae3043a2074072841b24122b8222ec7b103fe15241ec845d19ce001c1c383bd2f7a262481f886910d60e8c8bb88a7111d11760ff8549129a5ef41ec89d7032a28646ba8d81070e233c2ec8ca70de611746b68b6d1af651b4395917911ed2db609581950b1621cc04a80892a5e242a22ec5d9070e1b3c6b58d6309d610c422e8d7b28da1cac4c3c8f722ee46543c285a303e911762c1858b02f221cc2ed91df00ce14fc39083ff2d02436422e494d83fe15241ec89d72852219c434886b10b245dc8ca88a7109e1b8c0f194c1070e25341d1825104ee0ca41de8b731f9237246e086f30d9e413c6b5904d21de36d4347858309d610c4127803108b925360f194c1111e15e48f78ccb1b824a8494e8db50ce61bcc479c6cf2869223e0f194c103fe51a46e68ccb16da3702371c86b109e229c0ca8d751b020e1ca368d7b02f21b8c65388732192019c6b1858309d610c43ae845d0e4221b61ff94508dc721b43f1886b114e21a48bb83052542358ca7d8d6d178e1b8ca604549a85215245668abf115260ac4a689308a930e1c1ec854919b6339cc15885d077a40fc7c68d07000e072c479454987b2275c4c387b123f20e1c1f581e502561bcc3d789110ea61d4489497bd1aea34746c094cd0e5a49246bd88f7111e488c3ad85490b0619cc6b19093014235ac20c8d6d0e8e133c08e8ee4930f0f643d881e52cf21d4419091bb10d6229c43483870bb251b44c392498bb246548bb8d1d1af64924396929322f2055ca8a8d6ca3f30e1c1ee83a9202a0c148fc8ca69097360c0f181ff2f7a21a48bb884b27f65a8c2e981f4a7f75ef4434917728d2374a425c1e32f7a21a48bb94c12fde465442592511ba6373c2ef858b0f8904960928098a74f1a4c951c04b2513196c13596e70dbd489e16682cf283a3d4290ec7572041409e4b687492952409a4b6c0df0bb625b2454c8a9157d47e6665885d193147b65978ceaa29f2cbc5684f0d965e348273cc5db24e139de0de970c978f2b346ba92891ad92db62c5817929f6477c6da872127f525462c18d62929b162c479c5dd0f8922a6566885d15dd212e2ec924a87cf477c87f43358a1a1b2c38641ff83fe0f7419a822b07ce040c5b643e787ba0cd411581ff02062c6219ac33523a22d4cc1e833587ce0cd48a783d903fe041484d88db1172255c5978951164625343d886f316aa3d7450a826d19a22d3219ac1ff066a2ddc5a983bd020a0f643d886f325a22dd482e82c10192176473c8e771e1a584c42588a887cf0cd45988b2f165507fe0ff91d1066a2cc453a8303070e47b42ca83e683ff23cc0ff88db116e230c8748871178e0cd41c386d12bae2c3a0ffc335166229d40ff8b1891e70f7411888f30afe173446d88b9117645dc453914f07b21ec4379968923f2489a479c33516ee2cc453a87b106062dd42ec8ad716a50cd690e88db118621c44798334a43b0cd45a981e32d221dc4ac783c123e62d0c48b839922ee216c59383b704a20b04a34949f16e93f3e1ee8a5184565a2219ad22114a20cd25b6cb2f162529463d8914e9097132c5b64335a29e0cd4425921d11b6230c43892a3244e236c45d88a7117245dc2e6857f1f9e0eec1ee83bd2d022d544a687210e56041437992d1006a426c52882c72a6e4d5ca3087aea43b212c58c8b7516a6078c3b597bd077a219c42c83b705824b42425c3351096236c4618871243a4a8ebde8b12a43b173446d83d9244e22ec45388b922ee) (q (ReplayFast.packedGroup 6 0x26a401a88db117647dc45388b70bca2cbca4285910b1257b2034c129035201a45978c2a825306a409441ff83fe04941cd93e9035257720ffc1250352251463f41a9849207fc3d881a911b622ec8fb88a7117245dc45b85cd0bca07fc1948125033e2cbcbfb84992636055c01a911d1ace4cac2c841a983fe1ec43bf8329024a0e6c0cf818b03525eccc1483bd2f7a292401a90db10ce21ac0ab916f114e47dc88e837106ea574c9c38db70632232c33c873483ff07fc2a497ec83ff18ec0ff8125033e1b4422580348da30494c1d8b6e88971bcc092839b033e0f7436883bd1492436c0ab872108951b461ee8125033e1bcc36986d11b011b4e1ec855b0aba5f643d746d19436286437983dd024a067c1ec86ad07361b44902856f03361ebc2d697e510d61fec48695d72d3a2b346688d6c8da3176409285af03b65f943fd81f48c7701a40928ce716e2001a0ffc12503fe06a60d48d82849304940cf83dd049218ec2a48a508c770924092839b27d20f144dc4249824a0e6c0cf863b0492310c68e83d907ba0eaca954249824a057c31d83dd0736067c1d582491e760f6435691348c77049431d8d4d2f66347231dc12512860494be28d82862f0e6c86d406980d22cbc31d83168d5b06640f49204862f0c5c034463b8efe01a409285870736250c0c598292f7a0ef486d886710d645bc45391f706e20dd4c2788ef270d0c5e09285870736250c0c597bd077a219c435916f114e47dc1ba984f270e099c145867300ce0c5c1f0812516e2332a1f0c25105750c5e0928b711a9507fe09297b316e2374a034c1ff0f6207fc16681250b0e0e6c0cf818b0c760f8446d97f729d2515c9a588b71176230c0ab815902ba1c8401a916f114e47dcb3d88712856613c9c3867300ce0c5c2a4899d07d631040348c668a9304940cf839b03164d2c01a94e90e425fdc0ab83dd0a910c5e092819f07ba0c5c2a4c6f308950f86092863b0316360450c8a1b18a621f468e83e1024a067cc1d803507b20f74379844b02ae05ec0b993970ff2076c17d821d058e4d5a225c3d9089648142ae856f148e4772225c5af0b8258c48ee43e1824a17642c38721130e5a02124c125033e3f3a0ffc1ff024a0e6c0cf83dd0316092446d94e928ae4d2c9e888b711761c8401a90e92cf617741dd97e50aba45f47169204849304941cd819f1b065f141e2844b1a3a59ec01a891923421d8c366886083ff0b3409285870736067c0c581ff11b65fdca7493d1116e22ec461815902ba45bc45391f710e250acae993870ce6019c4938a2907d63104655806984a20aec13383731c06210c41d8069220907fe0928d812f8e360a034c8db117245dc2e6812500d251740fa412587c22cbc09287b10da504961f088db116e43a409295b90da209240ff854907c2236c45d88a7117246548bb857f024a30ac1c396812d3a1ab43908e79189909260ff86e307c215fc46d88bb114e09242a483a304a233cc339984e8dc70f8446d88b721d21b4412486d307c2236c45d88a71172222c2e6812503fe306c4ab8c2b0afe4a8494e8c4b0ce61bcc0c288f30a1e02742448c4f189a1c341ff84e5259d09261f08b2f07c2236c45b90e90da209241f088db118621c40928a951b7e30aa124c3e111b622dc87486d1059a04941ee822d0da61e5c2a4832907c2236c45d88a70b9a15fc0ff8a950dc6306c1d18251070e5a043af8f4f0e4219cc31482bf0492019c050880d0de61ec462588b31f123154300946d253621b462846e3abee0f82369c387024a0f8446d88c310e257741f246ad91b622ec45388b9232a45dcb4e946d212d15261f088db116e43a4368812507c2236c4618871070e0f94aee83170f620f840928b2f206a31521f0d22107c20494c1e8c5289a304bc09e82f908bb0a9c386441b8f1e38bcb4c43e1a44204941f087b118fd0f869108125025331f43698c52824b04948e8812885ff177c3659463109a42b43ca4129824a07fc1c38129078a47cc8cd8765115a36048558d7a82530f141c391f307ca466cb888d1d10d221ac2d1876502ae4604a669177114e35eca60858b0bba477429f8d6d0e42104c4a8875c824b07fc22e82ff024a1ec41f081292852236c45d88a7117215fc5979681159e1c8450a872b158e39e449843e18f622002094c8db118621c46df412591b622e48bb89570b9a049409483e1229e087c9d992292b490f865558a23165e42da094d14f1e1a4b1c940412591b6230c3f28871117245dc2e6819502520c0c0fa96cf09da13d41f581db07760de410e80e5022e04942c68db085ff11740ff82ff07c21ec4268942913ae2b9c09583d915de106c56644d189a250a455f8391299a24c42c585dd0f8a2b32268d42911510f860ff845d05fe0f843d883d913ae50a4166854909a20e1c35644d1874613422a4c3d913ae50a41c385490d5b0c0c1f588690dc645dc97c94692975152637982cd07b206542f8851b0b1615242e0821d02160444bbb966305ed15262c594290be225b2268c1790b16275c09583d9285206542f881d52be24e4c4b6803328c10f860ff845d05fe0c0c16687b107b250a42f881e50de61ebc2ad902685ff0b345318a6507c22bc426882ff07074ecc0f48105043e06548d792a724ce156496242ff87c22bc453193b30b5e299416684d10c3a373c2e982ff0705) (ReplayFast.packedGroup 6 0x3b740908ea4949329247784b338e3a434212fc25f057d2cbe01b8e66965b1dfc3594b2980a22e9202dc11900b6445a583cffb1fe214947974ae78d1e599a570c2851d89016e02d811895af048c7c84ac7842208ba55fce911cfa14947024a61a1f65222528d1092711292608e8eac948f291c76f82992089291e14e829b1da928f616a907088f3015c019813b08f128e651c8ebd053a3f5a51cc291051e3b7a515cb33051e09e47624a279ea20b547ca4a1f8ca6196c7fa49bb838e3e524dcd4f5046526a631995590d61267622384289143115c45049878246047478849578cb6486c32c4951827a3e52071c0e310f9234e024811f01e5103646f8e0884d7195c33f88d111a6443443b826b000210324a6c451119e10324a2c58d0326598a4a1c057054a389a09ac053026924d63488d0b2939249e0908e6f06164444aa648ef84f20b543198e0911b2237488688111972000455b48cfa4a637ea464c1c7046122b62518bec915318b432b927311a2234c886880f04d6000483d48a1805618ac93494df1bf511e643c80a708f2598a44ec033027638e2444c6570cfe22d4a4e487d823a0c2a09ac135014d21b632293d490d7111c288484b813e52c43448d32907720ec5834849a21a4412421c0332c7520f641e83bd078a2f7241ecbcf07962faa41dcb0d26262c2a39ac06b16fd1b8e6098b8d175a2f6231dcbd90c2b2eb460945338e562f92294c72b2bc1129e2ea96148897483c62a42498d4a1df2122c103189107de2e9964911422274294890d03ee168c4a041ff9aae1cac6ad4125824a083403487b71a55060e16687952eee0b4a092c245030607fc092820d0f6e092219fd80b1f2909260cf82cd00d228fc12486cb23cd09260c085dd2e5e153c19f82cd23ce00ec2868cd12ebe0524124928329de5cfa124c5dd059a393c16982492eee1e52124c51b0a661cf439b878b2a221254253424583060494106815f08963ccc0af819f006a0924122444b8bba3ccc31d82cd05aa3cac9419201288909161668f4505aa0b447958f31007a02f4ae441ff824a057c106819f030609140ff81810c2a07120ffc183024a067c10682cd03fe17740af8f33089618ee7a2878f2c651856799844b04923d12225c2cd05aa0b4479597ab1e6109263c794d4841b04941248d4d1a961764106918f1a8908360c181250492112c106819f067e126616693b488970924225820d841a060c12480691a560b34111849907e601344f2449980d20f4c695444b83060494124820d157e5feca7d8d3500e2067c166844b1d5a516c019873488975fec0348d2b07e253ec2ed82cd08964804708444b957e34d4038819f071a32548ab8ed5193219cc12fc03316590926124844b024a097c24c83950a560eec31d803b14c2067cb9792fb0c2918ee1118615a03231f224cc6d30249097e124812502be097a225c249024a057c0c1819f059a07fc12fcf1f07e22ca2124c6e30249091616682311e3e07fe19f93b4824b07fc092844b16865dfc3db8125041b18ec62141a9a35a097402081ce824b06a422581ff041a060c1668249024a0de41d294cd10760714122858b04be0fb430a8fd1266e1262092c225059a20f49f8912d07e60eec09291811086528cb10944720fe071453682cb0e625b62421c22507e6026c15b8ae50f1e0b84169483d859a0e04a6681c50b1620ec1228fc704bf097c8a2825c8c2b162c2f881950c2a3ae241dd2dd194d1be61e7852a8da3182cbfe444b88961edc0ff444b83065fec10691810352083436881ff0df2112c62146f983fe08340c182cd107a11840e285db10761be241ec44b03fd1be639687c7070246742c1890d18d2212445394fb0eb6055c3398341048a308c1d286f89077162c941983730191b46670863a894f188c73f9497066907fe0348d2b03fe0832195cfd9065640ea106d6ed04190c6621093ba841b01a46d5820d06320712106cb7700d236ac63f8221032a299453184a70bba0832060c0c10435129e0348dab089631fa106d5e30da1060e10684a70306541a253cd4d03070834253815f072a4cdc0c14801858e59f417d47ffa9823402295c7ff0a55129e253820d10024cdc3ff4801aa124cdc1c0852a8fff0fb4707463ba916352a295cf8507de40fa253c0691a5608340ee863b041a01a46d58b5f0ffe34ac2c583810bba1dfc0348a39147a051c0ee87fb210e428c7d485950b3e1db447a87f711121b64949929102ae14ac3ad853f0b0619cc88c83ff1b1a53ec6cb84a709c21b3438647ff80d236a49808daa8ff70f3c85246e58a3659ba295d08713750836106852b0dca1fec62187ff033e3c9a3ffcd4d07a634741e5838d207d1fee29587fb2302374a3fdd3a30bb2161c1ca924f1b051f168b181c48e6b066c05246e58a561b8e0348da91a564e8c6d546d386fe057c39694768a5714ac106c7b704191b461e990d68c7749446d14549a5fe5b1a295c20d0896310c63f8499a5ba314a225c1a914a616bc0f482492d72071418c91810896343468e41298e5604a2225c5d902ce14aa18ccd8330563532124ca1914c64b744fe420d80d234ac6d581ffa5ba35620d4c83d16ed04a62ec917e824b176491c4069a44201a43d881fe80d304a4092839b11b622ec45388b9033e0f740d4822b0b0e01a41068a151c2e2e4c092819f0352))) (q (ReplayFast.packedGroup 6 0x45dc42d919503b14bfe1cf889899b3062c66c52fd8e42055c1b049039176229c48148658bb221928c4c5cb231138461c38e1094a30a0c5284d01850a3402707c0bb1c1d11e61548478915309fc454516987fa45a2858c55121614b366df9504a50b0e349865191870e5cd26bdc1311af5228614e88a0a2db189c6fd40b585aa02d25c5c1c517152cbe1528b2e908704b44214e1fa156511a436c5691c3d1886260886c8c1b188430646558caa459a361c6110d8502061fb8080a27b006489e516988424642858c4212a0130b62908c2c85170a2ca70420f89c2083a78cc60d1e310cb6194832c816705e40594a6784ce299a3fcc11702561fe22f6cdbf2dd64bea0ecc1e303b245a4189872122d91406249850129ce17b40f581e9259913f624984fd250a42c28e5c15723954b3e0ca90c902de05d43fc96ca985f06542ad856b012a1fe461797f09a931ec46ae48819a92220283dc5dd0b125f92816c5cd20f633a20d3c51302c240b4451844d034d4b1e2c08c8ea58b5894581504f975a31f2475c835061d08065478b8f079a4b5410088eb0b92301c072876917fd33c68978cf11ade13b42f98d7699fb2d548278cfd16154a468298b0aa2f3161c8bc4577a6de584c30281090dea026c06490cb05f1132e2bb84ca92bf257c90740c1832a03049904a3f932201a451f44cb831e144c2f484cb269d31965c8806918c94a062e5918924621abc73c8c4ca4df01a45ee4b518e562d42709c2211c25496e65b96b6a4a709d42cc4ce389da364a224c4e919c61124992507b878241ea928c2f30e191a562c0869481230ca411189e3020a279430690cd2dd6024412a870b1f9949262ba924898c34f7463f48ab98c201a45c644cb831e144c0f385770862154c4558805099608126d6cdad00d23052924c16124735e24b5b52218afe45ec390922103fd384e0ca8e129b1715d46c552298a1a58ba8bdc5cb22f536962d7855d2b3526fe90389bf1172369450a90969103425c0f18880a4370e1c8d551cba396459a526d207117647dc8b38157114e4c646a8858929f6486c526522182f2162ca2891df24370ffca1b8d52a42b05e42c5945123be0ffcbea8d52a3f30f6410c821b0b8215bcb3c51ef87b216248ee85ad0b5e1bcca1251eda8324cba8f3c0692d4a2e3a8e9d6a516f547465f388551719472628794c8a37728549e14ec782f24602252c1fb094939e6390872b1cf11ffe76393dd0e421cac40181c522ee49c42ed87fe9f87055c0bc8fc3038939e673c81c4a2e31c843959171038946e60bd919d8b124f928c9d5e50389463e0ee83c923714626aa08436a30716249a849a79fce2d9c5a689a716d146062ed96d491c323848e988ba834310dc97684f500e222ec42791f7034145f6a5e8b8290cb1dac0f18864a2f30e24b3551578eca1dc45ed50e78bd6063c87393dca29f079c5e75145914e613a6cfcc0700d2367a631cc6300d22e3a899c03518192a4eaee8a92a24346645e6457b83ba06242bd48e78ba2239a88bc771076d444602b82fca21305bcadf51058b2a1fea2bdc57b258605848e44d47ab16313a400d3031002008a517cd4721b9260e517806913052e2e62f8069171543be0348b8098b32b0c0348a8094f32a5c0348a7895a731640348b84950b2b4c0348a84a1b70e3458550d79f12071285bc10316290dfe1bf8bbea15b0dfc57f50a583ba3122849c38d07022bea845c38116fd3dee1c08bca8a5314a44a04f4d9d563dec14b8f4ca0f70f2c5a4504f96aa0f3458d504d95fe2fac5df806b179d409e8ca8940a03301ac5854ffba9ae5342423c17928090d0642383409fd30f3cb114df5870237d27e7c7652bb2488a473c5d511cd37d63b28df5232625027e4c38b24b53ea601a8be4928317444a04f898ba21cac2bc926e8d17111c3454e07831216049b84c6798ce381a798c6071e613d3e32382dd0dad3cee02b96629e63184436b4f0d82e644726c4c83111661802628cc5109de13946c444f7899213da733c20b045538e627384f31b3937366e6898e9c5f01a45504e11871a2d7a707d39303d938268038f310a4a4042703d0691dba115c8304dcf806e098a6e6c0691475350e0cc8d429b7f0fec1fe93769b63003418f4d7f817a460a6bec37f00ed35ee16e80b9277935d61408285208931466c684e31b3928ae6288a2b1fc9291e38995f89473291c8109015053e3b324c3ca391f6e3b3414b9020823f261c08f8ecc9ae70a9c23d80372bf535b61168f948d7308ac7ca46b7a672381a06cc009002603622ffc6b70bfe1ae26b4c68f2511357e2b792fc9a8b3c541688f049a6b04e4a6c4d33a2424e22663c627198e1a449d04d1b817a0b64a2a4a578afa295a5a1c38d168534360388eac9a1718c425186b4823f047c80f4a4994923dca683c0552311340688492c899e73fa443c949699cb04e47ca4ce1859a0362248c5af092131465158c511f6d336e84681c4994b442c3a086c49943065410e4ae9896244ca13ed521064109ee13d981f1fd509ee13d827d15d23f1a13dcebd04f63b52633cc6720c6116476d4c6788a2114c76f4c5184fa3b323e0c1450f81047e08f8f06989f07240da857098870d0c38f4bed8a662fa25e3d0391faa0cc47a14b93845e0cfa5b9c5f12fbd2dc69ab821c96df27dc1cf841e96db43cc31a4987930e) (q (ReplayFast.packedGroup 6 0x74c2c581c502ce347c6908765128126fe01a89ad044206542e681e32596236c45c917703e6055c0e9858b038a059caf28d4e935b00d411083a11319253e81a8d8491032b3c4408ab892730f4c7fd48818f8e2b42432c8b71176468c453920f199e4a846dc45ed83a61634053800d006e568a2ded5e30389122e120860f0476187c3a2835881235dfc01ac48b0b7a057c01a809123222cd22dec0910b7a122c03490350f622d822dec0350122464424594dd00d202442de448b806a02440348b390916344c3d894491a59122e04880350bd902463da848b0b02481c45d91f7287e173401a8091091616044759207117647dc4328881129e24e2440d207117647dca94931b110234e24a7c5cd258e122a4a4ccd904ce4a1249cd52926363454440d07b03892196245803510ca481c45d91f70b0250fc2c085cd1a3e323c6a748658916481c45d91f70b0250fc432848b240e22ec8fb8035110251340e291670b9a00d490388b91116055c96f818b2a520e34a088d150e421624857940f0a86346468b83ff2d1d2196432848b0b02024401a85cd11d72ae46478ac0910357fc90388b922ee51a46904865a6c6122a36dc51b22d510d681a800683231b6c9948191086a154a431c8db0fe3409c45c448b8f6a1fc45ab848b0f8e1edc5aa47f18f6e122ca5c92dd16f11e7e0b387f089171ed401a8b3725962d1a048c48b0f3e00d48c894dd0f3e01a42458b4929722d843d8809089171e7c03480351672481c45b80910bca46441d588631a4e1bc43d8946f09162192431c069240e22dc2f288631a4a12343d8886580d2344c6968e6b10c9218e0349207117647dc98d8d290a1a458c69184e920851e7e3da8091806a02442f6936300d22d8c96e8b488bdb01a459c8d2f25be344a0d3c5cd0f3d02460489363006a024490388bb23ee22e486188b70b02088c07e812b0f6e17941e9810513c653cc6d288810bda061c0e2850f25be069c68a4091806a088c07e812b10c60f4c08289e31b4a17b40e2850f0a1a059c04889d914b51f1e2bf87c681fb141c475856d033203f2475c107235e49ea431c0350b9a218c5a3479f83e64a4c0ed93330f3d22066a78d21140a369492481c490c7088c4f183d3020a17b42708949166e36941e58771156a07120b0cda50389024659d8b6525ba2d2a01ac161012201a401a8b490b02481c0c5838d29d222dc45d8b350e4245bc45391f702ae4e349c3867300ce0f441898373224a099c1f08c9c87a30d7cb46835a806b26b43d883d1240e22ec8fb88a7116e45bc0b08091006a08c40c59167071a53a49c6938702ae1c84339806710c64cd201ac09107a24f7c01a9207117647dc45388b722de26b40b080692892062c8b3838d29d24e349c381570e4219cc033810523de363c4898cb510c70f84128826712720d7a1e8c3d10f6226b21e8c09100d25c2c5b0416182c21ec44759207117245dc03480910b9a0f4497c8d5a87a305841ec809100d2051c4758881240e22e48ca91770b0217341e88231129e47e48bd87870e42602ca9b94b287a3058437988eb0f2e07ec0828f5d04ce512490388bb23ee229c45b916f00d2062c1c694e9271a459c9c39285080e218c1e8494f8b465192440d207117245dc034888103fe26fa475c0690122414c5a44161929e2a7c4d6809100d24f7c01a9207117647dc45388b9116e45bc2e685e502c2354445f818b071a4e1c8b394110b2229349c68e57080e23aa4d6c9ad129d2a7e04887b8929f01a404885bd969240b45b14161a2ee058401a97e1223905868bb8161013102462e685bd01221ed43db92ff129d26f684d95a2929f2de42bf8c8f16a902463db809114de16f454f89bd14de17344a74a9f8b7a2a7c4d34a6f93c629ba54fc5bd25962d52537c60d07a6088c99749bd8f6a481c66789d115e5269e3da8b7881231edc04885bd0f6a36144d68b7892531edc003409187a602442de87b70b9a24a44a7d2df159e33c46544929a5222d52334c7290e4619a2203c83f0f86101a422d38700ce4e34339932b050e0fc4706412789e615fc7618c41024d16f63da860d0b7a512421b88b91176222c8619243038a36944228ad112524bfc6554929a3ee229c1ce89132ac64dd46b396af02ae42bc2c494fb0e4235e42a18d111ae1211630684371172430c92181c51b4a173497f84371176229c422908f086e22dc8d1939f117647dc453916f0e521c8c0c5838d271a4ab4a94942b0ca626f464f867f215e2344a7f8ca2908b10dc45b91a3273e22ec8fb88a722de160454f892928224e348b388451c0644924a5c25506c124a64538a9f125224ac1ce89130eba2b143948723215e19a456445bdae1616f45ab48af8f321c843c087590d5619cc992825e8f3309441ac8361029a05ec3fc921e8b7b18341e9857f086e22ec453934b14de1d9445b91a30f321b6442788b9232a45dc446877f231248c4355862f0d1e1c845a887230b7a2c8c1cf930d165646eca3289a70132076c2d085f31ad6055c5a78b4b23be55242ae93c68b7b1c842bf894b129e4a8494e93390ca62d3445794370b7a42fa9a5c3d319aa36945918b5125514ce62f991db169e4a1c5a54da584460f4ca798da5299d4cbe0688ffaa65731049c3532584a20b7c05e8d6b0d125364a7b530d84a25a9c39097e106c107663b5879b122e) (ReplayFast.packedGroup 6 0x19cc60d804d2385168e01a83690afe2c4c3da85a286d31c9490388b721d24f743978725240e22dc8d1803506d11cbea248725806a1c9467e89a68e4b46d42bf80350b9a323c3da8b1c8db758248f592388ceb0894210858b1d8e0e840bc8d032b5233240c98a2f04c118763db81f28b4756445ab459f802a2872225d51f19bd10263da8d2083e707142ba81f3089610242c9d5910a271ed46c24409881207ca225c1f3252e0712204d18f038907ce2e681c50aea17dc45b91a3006a07cc1b4c44b03ff1ed464041f3838a00d48c988630321078601a94650b464a020efc80322ee4b0a0c8c7b518ad04360868c80824f00d458d89711889043696e8c44806b414c0488069021a357401a81270f62356a093d053012201a481a8d12806b414c0348091032200d485581df024e275c6aa4127a0a602440348191006a42ac6ad85cd03be049c21b88bb114e22e444588b7111a15fc0bc858b032a485439092a9193a21cc86480671aa24a6c1ff853f0b5e176c6a9920901ca4dfa093ca0d1412162c0ca81271586354410f91af23b243b49538d5506f256bc64e4191832201a40489053021a35220efc10d012201a452287f0832304348298091006a01a46ae89d720a602440348d5b032210dc45d88a71aae23e4689857f03fe04346ae8a0d141200d40ca81df0de60f6484d821d0b824aa43d78c2f1939077e829809100d22b0c6aa84ed086e22ec45388b9218622dc446857f006a173407283691aa25f5c2cf861c8323414c0488069021a06446ae41a782ea252a0c8d4290069063636d844125b1049e504879f158504363cb9053012200d42f885cd00d22824093857f11d6046c08988b91176229c086818d1aae42ac68981f31aa613cc0d3418d821a414c0488069031a42bc6aa418da0a6024403485cd11d6044c45c90c30a26043445d88a7111622dc2bf8a090f2e049c5068a0b140e00d42f284ed06d21c843978725031a354cbea84090a4a24142d181e103be4db436e819086d315fc3ac91e329024aa4293867302ae0de464e83ff29d9063636585090bbe4f643ca84150eee1dd4b9181659cfe1c32086d053012201a42e688eb022622ec45388b9023615fc5048797024e283401a8d5109ea05948558d131b3632740c6810d1aa6069eb9b858b182e4e940ab83ff276d04362c5851b032a17c421084932a8a13fcaa3951b277e25b406781e90046043404484412ab601920c6d053012201a42e6803511d6044c45d88a702ca28243cb81271aa2162c27a88b91116046c2bf8d55031a354c28897d5091a27341ff84ab0db24e9435594030e190636829809100d2173401a88eb022622ec453816514121e5c09385dd2156344c6a88d550b1613d445c9177116e468c2bf8a0d032a1b2c0c6815727d60e04a03875f0e4219cc9d281a70db222020c6c58b23be14fc39083ff111e52020b2c8eb20a602440348d510b9a044c45d884f1172430c08d80351aae4a2c68981650be6354c47d8f2913b2327439081572d36037a0b2c09120a601a46ab8d510b9a23ac08988b9111635540b293051aa50596829809100d200d42e688eb022622e48618d572516344c50688bb109e35446aa9287193a0e8c5048797024e22dc8d1811b1416281c0ca85df0d960594a4a87210f2a22144d6876302ea05bcbe5879a82cb173408988b70afe144c645818d09ea22ec45391a3023617940ab8165135a1c843ac94810cea19e41b4879b0f3a164c3b680e9032126b62ef879506b6593c3ba939321a123ae829809100d228243cb8127006a173456188eb0f3e28340ca821f141246bc87683790b1642ac6a880fd1aaa54fc2748f19117252046a9888b0e425aac1ff93a491d723ac829809100d2355c2308d1291d7414c0488035032a17340348a0d18b2355c10f91af25d635444758107042a16bc2dd85bf0b8207a428092371aa627640ab92952cbd23ae6aa8a0d1aa254fc1c188bb308a32723f8c09100d2049c8298d5c824f049c0489053006a01a46ad968324c24884689461d8b9a1fc42fb4127a0a602440348d5d024e414c048803500d228346ad8c59276616bc30e87c71a2507ce92388ea824f024482980691aba414c048803503e6049a431c76510c507ce0348d5b18b2355c51192f10776055c8c24127a0a6024403481f3141a049a0f9c12b012201a46c59053006a17340ff8c591aae35444d68f1907063ca40f94127a0a6024401a819500d207fc62c8d571aa2087c0838f29042a354c2d785bb024d270e2e6944e937f13bca9e49ad80d2356ca258d1291d71634858850923b645a4b5d89c312d9223e1bc94b72535220625b870c8bdb17b40e747e5a1fa4cf41ac479f8a1e4b6a0f9ccad0716361c65695af1b25059e0ab973723bd049e2e0850081231ed43db81f3006a059c1d28379135a0244440857f11b622e445d88c32186229c3f2879f251607144a7875d25c61d7c3908ca90cfa35948ed8d6f024e0394a62479f844206544f58d1f13d251b40e28939111e294a0f9c7b703c600d44d68221032a173446d88b922ee07cc0ab860d14a616bc475879f038a2ac4af1861f127123ae30688db1176229c2bf89ad006a059c0f18379012208842e688eb0eba5b6c6478d4f140634fcb3084211271059e3db89ad006a08840ca85cd137e294c0ed88db117245dc8ca81f302ae)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf2c3da8ccc948b1a54517c7b7015d1a5650e81870d2a2e8c0268bd90f6a289234ac7b70d2a013450e8a2900d61ed4a5c8c14945340d45ed4695943a061c3db8b97174a1ed434a8ba6943b1edc0c38a1d015e28bc1cf8a28945f28740578b27074228a63da820c943b28741cf83a115ed28960358c1292e325c46c04a1d8ec22c2c5848afb29722bf23b0c3a5172e2e945ca94b9174511de0378761241e15cc23b89190bba1d048fb8aad23b9281630e8124940700d4092459395ea2c041e68592830f1edc0c346158c2a2e324f5cbdd17b251ec5c047618ec2483a4c7c3cb241e062c646898f203527a600d800f047608fc06d86cf05bd274657a923315f527368908b908e6b1cd45c8498f92320a1495b454b879651d42a5948292e32d4c3698d1c830f061c4b887b5024a0e844c789c39b02374c5778b75135b483c2c387618ec224624c7c3f106f20e844c789ad0c1a51ac0e2895f14c62ddc49c818b23da1fcc0bd8721233a36da4d6c52b266e55da4d3c8f915e1263e1d083791b062d4c50c8a1b159a4994037818b27221fcc0e293010e42358c62991b907a60fc47fd4971830e2f645468c1104ee0de43da8c13241e0f2c48c9313114e47dc0e292a117e616244b883a11fda2c224b8c37918222f641e59313038a483c48c88a7131e264444c8bc9075a5314110872d28ea4facbe8494f95fa2f74a138bbc830f02bc0c383a10b7a1ed44a78c15151e2c2c90793952559253e05781870f6a0e842de894f0b9652ac3f8494f815e252e2de94ab1521241660a9019179523ee57d92c7179923e61e5852a8fe32c342c0948d255916f657e8a810fe22f6a0c3c7b5015e09dc1bc83ad11f223ec60a89951796264c907947b28ea24645c78187114e0f4c1108fc11f0e3fec2d785bc91f702bc47c85cb0afe52d46478bcc91f302bc475cbdb206a2ef2470cbdb17ba52b45de4899971a30445ec91991791223e2df85af05ba13121f3cf4d07ce3aa414e8f5691032e545d18b9d2c162e6a431c34f2e41211600a83228fe3274421b47c7a34a236a3cfcc15171e3a6c585472f8eca1cacae8946c8e4b063c1e791ff24251b6e81a8bcc8ceb2c74a6e8c468b4715fca4145938b0630ca289cba715ee3a6c5bd4425999a308c5d19301199510262bf85f7086e165c2ca87fb18290f9e7a68291051e3aca1b4cc99164e2e8c3698cca83ff3f44198903683c3304c584939d1821069601a94dd206a2c6a0d0c58b0a8654d40e7419186462b92086c361021a0d6a0b3c361024f0d241f38542821b0d24bf440af815e014401a810d0b9a23b40ff410d840602ba076c0a1288102be028803518aa51ec2894051ae1602bc028803502cd014601a80af021a313430e85cd086e22e445d8a15114e30ac0768b130b1605e402889c3152901467e293f118964a8402840ed886e22ec8fb88a70afe062c9c693870ce6019ca7b8051117e558c4228c4b152a432c8e440afa36a02bc21b88b7206a1022057d1b50f6a02bc0ee810d0b9a15fc07681272db61c92093c3a10c3a05e41128fc51a060fcc9e48187024d03b68fa8d70815f1ed4b8581a111b622dc45c88bb114e47dc0c885a3256a39d40ee8a1522b243a49bd80e5031200d42bf85cd015e0de41cf81ad00a2019c45f93c907e24aba057d0e926f6039495a83bb2606540c01a91a30c3a17340f082fb05fa0b2416380af01da0da430284252196188c3a181a4815f02bc309873b034a01448658275117e0e7403093c927fe134c0ab871b06b50696128826d03490da69808d7881db43a49bd818922de03b49808a29144a335c8b341e18db21bd4381939f1af20e342729042834b497c1b041a1821a4c046b841278776295a086c7b5024e0684086412783420694930894e821b3614093810d0b9a564474e90a30afa13b436c8d65109a35da0d2c1a1024e07849808d2083431ed436d812703c246dca5e8d4e824f078401a812718aa059e81a8c36824f078401a81a1188a18742e681270b1615fc46d88b9117645dc4538167239906860d086750c3906860f0810d0c3a176c01a81a5297230ec0d08b1083c307841b4872f0afe164a397c20306d3078430e836902f253ec01a810d18aa31ac27a956c83c30da4b79861d02f2176c2c5853f29f649c439d87211d8e00d49768c4b11b622e445d967122ee19cc33e81e1183630ac12886cf05be12dca99870c86d304341b4872f04062d540c4968524491cbe1b480350c3a043458d952925550da60868369236a1ed42d1c8db117647dc01a811b0452064495a81890776168a1b4c035021a1874b858b1311c20da22d1d5632c0201421b4d163189506469808b56821b15fc08681910b2615fc0c8810d06d217342d18725aa3e1ed456845a38afe5d3445d88a7116e168cb8384088b4708942bf974d1176229c45b90e90c3a162c73c81792fa2334c1dd957e8323043430e8369257a00d454a8c550b4630dc3e38190821b15fca16861d06d24af401a86db1536168c3da810c8db718741b486758b1615fc36d45a38a1a0e840bc95f10ce90da62bf803506d2168c2c98c548b47168c1b488db116e57fc392872f0813421c204472f8e4a1ed4aff861d006a173439788bf00a2013444c472fa8f6458c6b34725abfe236c45d91f7114e15fc30e8035186e458c847838d270e4e34625872100ea) (q (ReplayFast.packedGroup 6 0xdc41c5857f131a1cd42828850931b2f6c5de8bdd1fd22e024b8c06f0b0e160c584850517e50da63db8c110f6a0da460945a3971e2dfc2d18b9092bf30545e68bdd17ee30042e5924b217a26fa4a5c52324d6252a4adcb0d17222f74402895987960f245c8494f8bb660324a5cdc524763742457ce9b17ba0f24457494995fa2bd496a8b0c920b2ddc8598c7e9207042496b4809a6aa076448e8c531012530a475c95916a5235e5ba8b792b5a2c6a457cbdd161a480c5c848058afe4dac40288bb2d7e4c9a3e2c0d5178506961ca974f034914664cc861d14c911865e680351a990806543803515c503062c5910b0a325874c06409196ee0244586406f8f6e01ba059ce9b188901be100806f018202cc0c380af1b022dd43da8dd30ee20f2c3cd420180de02cc0578d810f6a23ac8278dd280df02cc6088a8f018201bc0c3820108c22c2a100c0b318222f6c3da88eb040111862c3952907122fd484190890f8a2ffa100c2011829030605987b511ae1ed423080b3030e0eb42c58993132a377411080c088c302cc0e288af08c230447bd925691af235c05788fb920a2f6a46bc125182122be5e581f31a9514967958fd30a4a3f723f8cae5225a2b7a3ccc38d15f51cce1e78b7e8a9b0234b164409811215321aed1850ba22f341c08733268d02ce05987f1015e1ed41ae806f0f3223ac1288187115e10223ccc7b5016602bc3f8835d00de061c5668a191b0623ac5a98615071a0eec93281c511ae4e1c9c887ed0e42468cb08879891af019c03894f70d12358a457c85f25fa47b21aec0b3015e01bc3f88251030e1ed4abc859306ba07644018c608fe314ac0594615a6aa246445391f710a62522059c7b500de02cc12881870c2a1fc46098bd916120f2c907818b071a51c448c872110a632141ac47f18c2a1ed4059806f030e152c3f883d3030e152c3b285cb13d209442bf8113116e22e445d91a3232a229c9cf86d9149e22bc0e247f1a95627aa30ac7b511d627ac30a87b511d6172c46b87f091d7061c110898c91af23b44f547f18f6a061c3f8898d11ad1fc611088d68a971fc458640b38f6a02cc6098bc906d30e042a58bd881db581cb9240b38f6a03b4037818706d202cc11088fa8167172c05988ea91f71b6c2e58195218e49845de8bc10afe0f2c27a94f091af256c5c841e192e2253a076c7b500de061c46b8b8d18262f2490983cf1fd207841c089190b06214c5f9928d0d1203b246bc7b511ad168e84585a291af172c81a857f179a547c5bf436986d22a3241dc361029a0d623f8c5870c7710dc1c4c8bb287a240a1b4ca81297229fa037c06f06d22e940578cca86d320ec037863b0f6a061c3f882210712024466683690eca1e6c5268ca68f371e6c9b589188fe301bc1b8463b80de1ed45d38ba30b9623b45cb43898442024459340b3a97223ea055d4b9170101be1c480b3012220ec11087b513861ed405981870712024441d822108120e7493281c50c7601bc76a80ab2b26458ca6c463b934e2b32204cb5312be2dda059c389107608a405787b5024a061c0598c7f18fa314c1e581d881670e2c092818f266e300c6698805114e214c05943898f6a10241c488d68b7b0f2c5ec438988121ed43f885bd161601bc0c58389225e54a498a8bff0f8a2fd22dec63b0b9623b42de47f192962a3a31dca91182a172c3f844098f6a20ec1108409171a2e445c785cb11da2e02204c83b0f6a088431d840913d5256e60a91b517b920ee0c3895b10760fca4c7c0af172e2e94a5c8b9492b7061c684495996ee07645ba48d796122f6454689ad182522960c383d507e520ee1e9837081830f4c06048258f6a04921b8cc77015e2ca2059c37106ea0c4c142929d0eb615e439080b3038907662ec81d88813508c204476198fa18745c747238e564ff49aa46958926597a0f3c5c919d1061e0c381e713ee0e7c02687b70a561edc2ea8da5113228a4a5c8a208bab26444bd94b91329079e3db81e6840b36c45dc41e7830e079c1028a6f015e31da102c7b503ce061c1028a6f015e36046e98c7d0baa0e84aef8b748bab02bc6c0837922ca352a102c7b503ce061c1668a6f040914ae3da83ac840b02bc1d683a10b260de4102826918fe0fb44c74269a66e14aa102c1e30bb225644ad8b1916ee4cdc0c791872782580c3948723120e245c48c891d2c2a216c4298809222e0dd4102869104d2209446b459398a64c046c143ad815e04920f3c18714de0eb41d08695030e2ca43da81e71616304460a8e9b171d079e1d083790ed6164c6098b09171a0f2c2f48c8d233e079c989867d122e24640e28bf310a6589c0c2928517fa301414285d5091a22941f68e5e8b27164c2c383791e8e2e4464683cb13a619f4989891d170a07148ea81852c4e2e24b128b868b271dac1d08379161a2bd42c983cb278215fc0c2883b116e2c14b1392c48e6b24144e88735144a2f2239ac9d10e6a172c96a89cc875b1d841d649718b9652e45e692d516fd1d8634a818706f214143b087b52efe214644c857f10a252d460a93b1171d21465e68b7f2cb62f0234ac18717b21a541d08afd0f6a2f7474d8a6f17011a565ec8bdb075a2ef40c383790a0a2f44bc684ef01aa2f4a0c3c187143a1a5452287b714a60e7c026815f12e221443da885f1ba525c60cf897094a70de4653852b149b) (ReplayFast.packedGroup 6 0x1c034814718624c0427e410d80a201340348147015e01a40a380350f6604345878c3525be30aa086c069028e1ecc46d88b721d215fcac893dd19d501460268069028e01441c4810d0b2a01340348147071208844ee89db24ce24e22cac051009a01a40a38389186255d40268069028e16543d980068b2b01440268069028e0e242fd87250ed616544a045fb809a01a40a3838903c642ac0038e130ffe30c21c4c0af21561872086c069028e0e841c487250b1642ac0bc8007021a176439091bd0b2b241c8d1920f09fb1ed4687438980d2051c54e838b28d624a2028c04d00d2051c028800721560e22028c04d0efe01a40a3805119cd0e2630e8ce6809b0e240a3804d077a2eaa1c4c7b51776277c02641ab9f624a149c6815704ce19ccb7881aa809b01345db87b7000e5f243da8bba809b2edc5d5838909c2051c02689692d4a2df427e97bb25b62be227ec04d2d4a2df400387b112d50e261c485810bf6230c43891c7028d0ed62cb859507690e260a3838917762be427e96a516f913f6a14804c871301343cb838916fa55444b5438987123a6c57c438989fa0e247508006871342ac1c444fd9752051c026896927362be427e85750afa1c945d7887b176217243cb804d2e863a744b58b7c89fb1e5c02684fd12d617eca1c8b7c89fb172cafe4389a8761c92026cbb707122df4a3d8bbb009a1ed41164389809a2edc06f87250b8e0e245dd88ed17550e2602687f107120f744eb8230809b2edc2bf8a7d009a2ec427988b1116e468c27e89e1177513f639a8bb714fa01345d884f30afe22c446188710f8901365db87f114fa013427e8baf09ea13fc7c844fd87ba1fc442686f10bbe1b2c27e46f18de21ee2026c7f1009a507c5d7404d976e051c53e84f51252051c2bf85cb2a3a22ec45392a12e0e2a7402687b517760fcc3b296288fe32edc3f88bb314fa13b44024389828e08841c44805976e2eac39a8bbb241e24748ea976c8fe32ecc53e8bb709da1fc45dd96d12ed91fc653e8bb3176e2eac3d88007196e5d2a1c4c71101bf037c5db87f114fa0e2411890ab000e10dc4618871028e1f16bde8baa87130ca42bf82210f8a2be45d89083225e2a7402683888fe3037c5db857f14fa2ea44028bb12ec222ec45391f70fe2088457c9167206a54a4a038157000e22f45d747f181be2edc53e880517625d8445d88a704622ea42bf9035280e001c3908e1f182e06f43f8480581be2ea453e8bb70f8a051c5d5969129722eec3d880068f8b088457c95290f89037e402803500d2051c1108b3122c6037a404c035071a01a40a388f919cd201606f8069028e0fc401a88050be63412402c03519f601a40a3822116622acc2c3818b26320e343f68e6b19151f168b18bae8e6b1ed40a34725838a051c0348bb48e470b4480590110eae400a371cd9700d22ff22eac06917f114ae51d8527806a25f2282c9ed00d225ba1e6c9c100d225921b4c0b125dd0d7660e806916f509a6727914d1c65076661f913a830f0fc40c341a192060bea0c3ca271265056e5ac9014824f1d948c440ed904e0b4a055c34b024d01be03787b701da02ac3da8dd314de531c63e40ab82b603b4055806f030e29bc3da95790342202463f838d04d1068603787b7015603b40ad87b514de55e40c388eb034207642c941a180de141411280ed0f6a1edc055815b14de061c6c18db71f8656941b8838b0cfa51ac22d9045038a1c8473c81a082b701bc53787b50dc603b60378a6f02b61edc0578b8f17b602ac0c383c901da201458540ed80de1edc0ad80af171e2f6c1e48995132602ac0c382250a0a22945fa8c1513a603b448c41e18aea172c39581e10eca1c8c9aa957d2926245c861852708a222b20f0cbf71e5230020adc7b7015e172c055818702b61ed42bf895b129246cc45789591701056e0f08765015601bc112957f07761edc28280af0b9615fc9aa94931232138445392e716524a845c293551232229c1c592a926261c94390815b03890786055806f044a22943db8505015e172c0c38999132e2fdc2bf88250bea22ec076c8a725422ca412893f11d12303a055c0ab0f6e03b42958bc881db1ed405587b7041a0da2055c7b7015603b407ec0af179503b63db80af0b9602ac3da8bcd0eca02ac1ae8afb0b0201bc74d8b7f044603f45e28bbd0796524c27287c481571edc05780ab0f6a0d7447d40ab80de0d743db80af0f6a0784055822301fa04ac36d80ed0776535c4f1975b29e503b62bf80ed29060e5457e41e18f6e02bc3da835d03f607821aec06f0e6a026c06a87b706ba34f4282979b27e2055c3da80af177a257c5e08bcb12e62f0c2ea89d907760f340e28eb916fd17565e08bcd178615fc3b295f486bb01bc3db80af0e6a08940c3809b0a0a5e6c06a87b512be0d745ed8bf517fe26542bf85c92c1613bc0e295e710a22e3a1aec06f0f6e035428280af0f6a257c2ea88e106ba0eec51183cb17010d7603787b70e6a08940c3809b0f6a5e6c9f881570b460d7442881c491c3257c9d8838111c125c60928bc8904b13bc8f0473592e2209439a4971945e1cd2428c19528191cd639a806f0f6e26446088ba3179225c43da83930e5a304c3ae88f523462f647c49603038a36945c6473580de1edc3da87350c1a5dfc6d288fb038a263c36d838b1f111cd603787b70f6a))) (q (ReplayFast.packedGroup 6 0x47dc453838d035503763db804d01ba27245ba40dd8bb201bc00383f3077601341e9859303c61dac07e8129237a1e1c39086ab025606a40ab80dc83530fcc037800706c2379c0a082e7067d04ae2ec85930ed6078c09487870d561c34174833e8253176492640fd87e601bc00387090e1604ec15e82e1067d03762ec91fb12090136112804d27e2026c0ab81290f6e1ed4bbf936f01fa25c4ad4960125ce07141dd850f0a1a06a47f381f701b903f63db812903c203f42e5804d044a0e9404d87b527e201bc095977f015e2ef41f98595179a0bb4b1590b483c3089402687b70f6a4fc40ab95a92c024b9c0f981c507761384287850d0ae906a66089185182504a602683a50f6e026c9f8806f065204ac112977f0f6a0fcc1dd82ed2562050428683ad0652226447085a2809b1ed40f087b7035215dc0e285fb009a0de47c4404d844a01341dd83f2809b04a40f081a90f6e15dc2fd81c526aa28145d1804d172904a60d487b70aee17ec0f081c50ba204a4112957f077639e48bf45fb974e07cc66641e182521edc0d48ccb139e333c5d281f30b9a00d443d8c251b5e32f2094c577035208940379299038a04a4abf87b5140a2202094c5770f6e0714112806f253206a41dd87b503c207cc6658129199907865d281e1174515de2fd82250b161edc0d4857703a606541b84577802217ec2c58179003e05c4ac487b70aed17ee00887b703520e8400f83ed1d720dc22bbc1a906e10a1e31f83f883873f5c51e9020835309dc112806f035255fc44f83a10386098432086070c8e0a1c177827524521c322bac5c70aea252c8ab9492850f004403781a9044a55fc1d087b504ee070c44f82610c82191c143813b0e1a0ba404e80831c6a15dc4f287b72c9a182c32590f128a208ec1dd8007038a18148688cd1285e17848538e910bf607140f98fe70e560372302d451038a0e840b795b51aea2c1a06ec1c51b021d846e98db501ba37222fdc2770bf62f6c6088bf5180e2194ab745fb8e565b622cac733179906a613b806f1e7206a43db827700de001c3da83ed13ca165499d9579015e25642bf898c8b2b453437d870503520fb417d812d130d06a613b822500de06a41f981c38b2a02740e1860f0c2e08f4b224595844a165416985fb0e160b842cc45fb844a17b617381408b2b1c14384859905da05020e1c011013a020c3db822500de04ec2ca80190a42064c87681c305a60b2c3518d98838748d403780070c421bec382914d2a4a1664ab095272b2e0a5414d90cb04ea598c7dc8fbf1dfe137430386131f7a070c22884c900420c843f38d308b2b0044041923719a202f416987051e62494a2a8cc630d5e149e62d8069170d14662ed95130a8910d698b87f885bf1b34003401f803e10d416f89ed0a32254c1ca897d006a51cc4d14519803e10d416f8527086a007c4d1851914820b7c2bf89ed12fa431446d8a35117222ec8bb88a72e6e5c2460b4519803e10d44f6903505bd14162e5857f1f9d132ea4f8006886b0ff416f801f021a14121fec06912ed0b7e00f8dcc85a70b7c1698006803f08fc11d806f000e0b4c307861b0f6e1b5c26083fd0c3e544cb81972f129e007a1fec7b712de02bc4fe43fb81d6201c9d443f98b5a53ba125c011047e514a0bec34d20fa1c743ca40fd81fa34b40348bca81fb03f46a5412b857a5d0415b40dd8ee2132a010d52119ba2bb4130401d8b0206241e18385241606b200bc009032a0e849338175113e17b2008c3fb02561814008801d002e154406d401781ba005c52180691329005e9e780dd025600441fe80170bf628fc2bf85cb004201a44bd92e12c1226640be824b0de208c42ca402181ba28fc2bf93cf0bf60084518897f187a2832010c3f901ba28fc01092bd0de2161c09583fb09764fdc6df86d901ca10d44ca96b7116e468c9cf86f7133110d603480351c0e26921fcc0210bb604ac1fc87668043146409583fd01ba183421a8021148628dc518872b1e52569c516402180d2008409586f50c1a1c442bf958109c229542fa47118a32171c2e58a5c804314640088021003a005c4ca872b2b55183651f80dda79e01bc008801d086a037228cc71100d218343d88e7b0e2218343d885190c3a26d45d68a1a8e2318343d8899912c651ec4c846f99da2115c81546f192aa01a449f45fb924601a44974595814a34344c044779f0a0cbc7cc444b87b62a4c7ba4435825613fc37a9580876b0b6c9964389b0163e547b692271ee5051e24a869b098904362bf80df877a5ef418a886710de21648ea83b50bed01462bf8a55086d01363b287310b8e2422003c04d00a2001c06f820d009a01a439a40df809a01a40a387b3009a001c0288124800f01440268035000e30a421a957100d21ecc0a34007809a15fcba688b721d201a40a3947b27ba001c3d98cea800f013402885cd0afe5d3445d88a7000e5c1c03481470f6a112a028c04d00d2051c028810d16620e341c480df18621ecc37c8d0e81bf0e24086805116620134034814701be1c4423b84fd87a6580223bc069028e1ecc6878b31071a2a744f28ab308ee339a06fc04d00d2051c0c589db13ba1d0406f8595153a1fcc67d83d323723fea1c4c10d00a22cc4026838900d2051c40484fc81bf013403481470446037a2cac04d00d2051c1e9960119aa037a1c4c10d009a) (q (ReplayFast.packedGroup 6 0x3b616680ec800f223c00347338e66001a398c731000d25a6545800692cb267c003406f80de001a1e8c3d1000d258e1668f3092bf0b349e541af859a06ba366c6cd000d256e166948e92ab0b3475b40d9859a03624a9c2cd1afd2056166881492970b3471e4949859a383a425c2cd1095251e1668b6e927f0b3464b493b859a25b220dc41b000d0f861f08006927338b400348f391e6001a499d69b000d1abe35780068c47188c003492f9ac2001a494cc7b000d248e166937892270b348d6490b859a5462484c2cd1ca9241e166962e920b0b34abd48f9859a4c8a476c2cd214d23ae1668d3691c30b3490048bf859a515245ec2cd1cc122be1669392915b0b3489e48a5a382001a451c2cd1689227e16696c8889f113c003489b859a33ba2d1c5a3000d2266166914291030b3494147cb859a1f2a432c2cd2eed152e2a5800681870b34061441f859a107a428c2cd294121361669620904f0b34b0f446388c6001a412c2cd1bcd20761668e40901333140034807859a505a402c2cd29452006166937c8fff0b348ad47f1859a43c2064c2cd019106960d280068fdb0b3483f42dd85ba001a12cc259000d0996166826485b30b6400342db85b6001a06bc0d7000d1f9e16690a085930b2400342c7858e001a067c0cf000d0946128800684c30b34130425d859a097235fc6bf000d1b3e36780068daf0b3436b40e1859a0382165c2cd0595094e12980068d931b24003425b84b6001a065c0cb000d034606880068f8f2abc00346d58daa001a3e2c90305f1035606a80068f1316ec2da85c1017634dc0d781ce8edf030c17b40178442005c392476d832a0e8c04a81d3081205bc3fc8761ad3e008a39ace491cb20b3c7184183830602f41694723ab6a3824168893b20c9185630a96d90e4619a6823875720e11856b6c921d202905668868a608253054cad1831e821f01bc059800681bb41ac7ea82d5203d02de05b824c81673e547a882d51ee501ae07e80b3021e04a430a804d163205641c69265038a01ac611818b22c6586a035c04d0252185458c815901ba043c1c69265038a062c2c389b3135e17643b2806b07ba046c13b839f202a39ac8b1850d18d20c3cb06883918e610c49e98669268918560878159260203720acc06b009a2c2406e810f02522e340ac8ba3073a06243f98bf3281e435a0acc04d16120e7c1e78614825304a4035410f80d604a40268b7514be3044035832901ba020663e95df03ba06242c385e9071a0f3c3fd908719065084854859b0ede1db447a81590aa61d743af862901010046008810e831b00440c6473380225ea2398c01117f51c9600889388e23004496746f1802230ba36dc0111ff51b3600888008d8700445b946c180222dc220dc01108350c660088318870700441c146af8022437233ac0110d85188e008941a8c1b0044bf84605802233422fdc0111bb117ae008881c8b4700448944595802235022c9c0112d31164600893568aef004463a457580223eca2a5c0112eb9144e00897228a0300447dd44fd8022573a231c0112b89101e008878887a700449df43a580225432112c01125f5083600890cc83ef004444d41f38022497a0f0c011191106ae00891e88353004448541a580221b020b0c0110c45008e008802280d70374026812516122f240358bd8816702cc07e816107a6013401a88fb009a037401a81a524c22bea0d2c0dd04460134a138f2707e505860598129844601bc27e89e4816702bc02680fd01ba55cc07e80dd016604a40b0838d0316172c2f483dd023610dc8fe88ed282222dc45d81c522de229c8fb9163271a459c9c38b85080e22fc2c884590a1a20d41878e6282c303743b292070f8e462445d86d90d56229c9c686731b7904a607e8e9b01b902ce026812901ba1e7c059838d11b622ec8fb88a7116e17340f9857f0bd21d743af872123b63a6c63588bf0b224e1c2868c2508b20e7c739412981ba0134a1381a50f3d037606e8dd3182a00d4640804d16f207ccba7920722c6353c45d8db912264bfc66740dd8252304c10680dd044601345bb8c7f031217ac6099399038a14340d494fb1b6e58346e58431182601345bb9399038a53ec6db858702c20e34666839f1cd6410c45193490fda2c920d4cc7f03ba01345bb85d9239503760088129182608342ec804d16ee161c53181a902ae037401d8ccd073a28cc49c8c7e835304a4609820d01ba33340b0c04d16ee0e746099265038a53ec0b08db681bb0e7c06e4161809a251c5bb4129809a04a40578b0c825317940948161035207cc9038035116e22ec45391f7071a458c9c68c6d0cfa1644613839f1cd506a60088161132e2e44111838d03522f743b5898921c2071439091710a36176c8ed8bf70a1a06ac2748c090a02041c966846283570fb482141a98022088c4cb965482c30134b2386db006a19d2094c129015e1b6a094c5cb13f222ec8fb81fb009a02bc8b391fd02ae0714a7d8bf7117e144c1cf854a81fb03f46e180af180103f609481611b822ffc01a80fc82c304a40d48bfd02c24c04637416180222ff41c6926502c106a60948e9b03522e1c527812b038906a674d81f3025602bc5c3412b80223692094c04d16ce2da4581803526022c5a07ecdc117fe519c63840dd87e60eec02687b701ba2c246088c130b0e4d5448c818b10a6) (ReplayFast.packedGroup 6 0x14f438295970f6a1cd47198229041d097e14f89fe841f01bc06c88af033a097c98883e7041d097e1cf82b904be16248ae420f983e109498884891d462a942748aa281fb0b4c3da81d90c861e3c03787351c661d1453e871522762acc4a4408180de0b4c3da81d90f1e1cd4719820f09ae24fc55982d300de38cc39a81d90f1e083c26b893f009a1ed432187210d561b5c34d85c501fa14b4abc808116ee304c6e98c7f142a200ca614081865255f452f8c1101022dd2296c2d303b21e3c3da806f1c661cd410784d7127e190c36b80fd12161a6c29a852d0a72171402687210d5615fc4a7879f0eca1e0448688a727f2568a3cfc5c50f3e504446b494f80de0b4c384959709ca13bc38287b503b21e3c0578bf723e2302249fc06f2ff61cec03789550bf5135e3219513241a44ec368420f80de0b4c38495970e0a076439a8e330b5e170426b88eb150613044fa820f04520e22107c6430d7a24d4a7d873b06ae17ec4e3820e89af01bc16987092b2e1c143da81d90c861bec3c78e33129e1b5cb1f80fd14da13bc2728329017617042df85af00de0384483893f00665dec2ac8fcd09ae09d44668cba94db0b4c0ec878f00de190c36b963f065202ec38287b501c2241c0198fcd04ea2334212494f8f6a0b4c0ec878f15650b3eb8282ce83b301bc4a783f10712253c1f882d303b201bc06c87050f6e0e841cf931107ce0dc24a7c2d303b201bcbfd86bd0982130c3db87b50e6a38cc4a7836106b22764475494faff60eb45568adf129e29b424c4aaf86c22b7c1d64525810e163c68341d983b20b4c55784c30a492abe03782d30f6e2abc0ec835f0da2242c86841d9955e01bc39a8e3305a62ac41f683590f6a1edc0ec86d12a41076606686bd03b12ac601d82d300de1ed437d87b715622ace24f806a9563242448581a083b327640ec4aaf955e0eb2292d633059f01bc0e2842d2b6a38241678524955f01340378329155a0fc41c44aad86522b9489b8ade953f07ccad14a9d88ae5d4401598069537054c86844418a42052c88d41158882045426c4a959a0e028a010c2cb0c1218640104a8b8c663d7c7cb8deb1de128be2b1855f0a4228ba543c5590aba0192541d7fb00dd29fe323804104c129f6368865c94df27a45df4a658d3a2932531c4bb2ff52986019803b039d0eb653087b714c21ed453083ad08c22ef45bf8bad17991186531803514c21ed43db8461179615fc2e58c8f1779298e53087b512e129864d289e91a562efc01a8c390b9a4b5469787b1236a34b21e2c3c507d2219c43791a323aa52648d04a5d8b02605cb9d49e980d227a45e683dd307a26924f4c06907ba1ec45e589a5070e27a45e44553831e154a1e9c60907a527be19489ee928f251c0374973805625ca52dc18b22f11cbe2e8872e94af03240374a5580de33021d2c01f0749294e097982c93fb08f44fe41a78746069a527c03d1af52936165806e948b57c400f493584821c5c0b046758c3619d2456c2d11269222614288888ff71ec441e45e9856a33ca2cec5211159166e0c483c72baa5b5a2a9c5530b3a166c3fd45538bd2154c6414a4382ae0c4c1af4a3f870e40fa51ec3872d5928de01f8ce0946b3924519ce5905a23a2a518c8bf05a528be0328022909b0d24426448b8916007a516c96b0192182474b4a299c623a2c16a8e58944f014c1254a259d463de477b811d1d61288e7bc8f7d09463dda510c3ab057d28767708ecd05aa3af250dc5a302c21a1c3864a19a1a20d7a4ccc6471331283601a8b9893fb02e402e8022929b00ac4a649f78096457c9c449ed855e244a4f4c57f13cb0ef4b6049e380d2474c5d149e195b200d454149df90ca170a4eec811156d276e31e94308cd719acbca49d98e3a1df24e8c4470151273e0d587ae939b0ea41d581c1057527061468ece852f1f244e082971f69272603490971b45270e2ab856903a104fe0e3813f045d197e32f866505ed270614e87c8936b01a4b488c12877f17241df49b38de60bea4d7c06914d126b60b88022934f01a458649a5977a01a468949a38d460b2a4cfcd5900d22f624cbd05b200a0b4480d437f870e0dfc57f498d8b2208524bfc069070a2c221e9c611092a0f4a02ac05501a90cd617486c080ab015411d850d0d9600f4138898d0c9a25fc3ba81f70d0639fc19a497f80aa2634440850d0d96041401e8271096208ec06685910bbe25fc43095bb21f9263628680550d9600f4138823b019a16444cb81390bbe13141fc84950f2a08ec47083510b261a0c4c6833484e3177c3f8826107f257a202ac1050a1a08ec13882231a86050402a89978a1a041401e823b132e08543f8898f0921015602a8604932f1434066899693331904386427184e21ee24cbcd432dd109c6286810504e21bcc3868fcb103909c606980cd098612cc37d823b0c8e1af40f0898f0b2204144cb82710f4a0414286823b12fe0054042806527de5ba2138c1050a1a08ec2f882a50282082c3d2897f0b8609c428f85fa932f4d9436049958ce205824c8c069006a36a24c7c64704c21b3a4c6c6832cc9260628680d5110213124bfc5f129b608ec302497b869e0d0c98b494d8c5625324b9c62b08ae0a2a4b7c70305f11e26b8786d6859b0b343c4476f859a1dba4b6c2cd1bd125ae166953880430b3401046d1859a1b42447c2cd1e71)))) (q (q (ReplayFast.packedGroup 6 0x2bf43978e9b038a04ac5c0406b97b21edc5ee947b1702127c0358a8112ee2f6c2e885cb206a10841d68721158901ae3db806a8b2f3a742cb91048ba307145ed8bdd17b227ac6fa83ad038a2f6c39585d112ee2b1600b941115f910864bb91db17a254a457e842104421c92561c57f2e920e448ba433585d60cd2560caff006a2d7a55cc2e1213526b64d681e3214926b68a78b8282ef05dc4d64ab78136536255ac03d0c820992558d17d179d07be0a581ee954707843d74aa1832a0f6a54bc39121592a0ec1287ae94ff01340c044118d1e104253ed07505aa3f6a53dc5910bd504de09b8ac694ef3e3c7cb8ead1f263dcc4508ef094eb005429081492cc529c66598069174529b634c877c94d73af476983331dc929a680a832f2025297e11d823f05a5293e1af94eb21a129061528e4c94671dfc519454d95b22b744f0854c8e5f0e34395872f1f5e128c9834a3395862b6c56c89e1236a2a5a506ce53014508be11789ff875e3f247c2416b960e3fc40b58f2e8023004489549f3807a257a4e3cacb135f0d5c1d649938f161df24a7ce390dc524fe7178a7a926f0ea40c8492b8dea045c26e4191887e06441d649258ab615ac240930a8887110cade49219c961d22486c5ab306123ce5cb867d17a109c601e827091af0d641d64893845a21fe5068cb2878757ac27a96dc86bb0d741e18aa107863a4a3e5d071239e41921cfc03d073d1e7e7da927f1fc51e0680e8ecd2042473c7f246978d461a5c169469b932601a452046358c6a29d453480af0c6a1a6c3d98a768d371a6c535947b14e91a6e53a803514d118d64d78a708aab014c011454da8f629e228ac3cb15990fde2aa89370a2a0fdc2bf854c8aab24dc492803512411536873892a8a5b39f46f28e871c7e012c54e451d8c4e195c456450b8a361474326851f0a5a142c2aa854d0e89155634d851c8a9b147428d86c50c9a08ec16c86d50f01142e296879f0a3a146c362823b0a42157c2aa87cb090e142c03787330a9a022c7e48e6c8a17147428d86c50fe2142c68d86348f97147428d84b70d891e7e28d851f2a5914b628d851d0a5a1e7c15887f10c9a0b64216823b0f03147c73f87808f3f1474022864d0a5a0e7c28d86c50f3e22043f883a30a1608c470c479f8a3a193428d86c50476147c73f88f28d371a243f846358a3610b451a452da9a614b2285c55f0aaa142cb39452d9cda14b428d851d0d8a16e43e3806f1d2239a419783ad04a21e7a296c51d008a146c362823b0a4215543f8852d146a39b473484b7017a008c2a682a7257514b628e851b0859147672c869b0a3a0d3c736852d05360a641408e871c7e169c6f2452d8a5a147431a87cb1c320b6443f8a531c9233dc6fb487f9bca224c70c482b85be1e523e5c63505ba3a2a3cfc387071632c231ac51d008214b411d855f0aaa18d451a96a1017a235c098813b145e1214380c2a7103918d6296855f0aaa18d4242847f02765fea31ac51d0d1229fa28ece590d3618d41a8834b0652111c11d85210a3a1f2c72492630e0228cc3cf882b08f6381473e8df71d163a0c01786310942128c97a882890571c0411d92631466381473e8e871cda39a46fb8e8b005e189c14d84a10d22222441490fb1c7e1fa44188b2f0612067c03489f28e0308ec931823705ba391c41282a51c0a39f47438e691bee38fc01783f5028a02c499892c88a3b1f2c31a85550abe1204242864b04761c0451a894b0a3a293cbe647018c9608ec16e87008fbf128408e80490fbe20aa31ac6351d211bf611b80b109420124bd846359cb239f42238e05157e18d4017887510fe43ec3ec86fd11ae04f470c48d7847614842af8555090211fc412879e8dfb08ec28d855f0aaa24c437e84811d06498c0908df68dfb146c49887cb007a1a6c29684470ac6235c51a895f0602391c37e8df724d2432417c8b2f1bc9235e724869b0476157c2aa82dd04b63a2c25087011bee498c24247cb8a5a23a23cfc08708c51c0638087818d0239c234dc52d0abe155434d806f111e1f2c3208485013e5fea34dc03d0abe155434d84850d125e3a34dccf50a5a111c11d851f0a36157c2aa947924c611fc09d96a11c925fec34d827704a60abc152874b0b72146c2af85610ac616a42aa87951d0e39643c086292b9a27a41c88df321d638ea3c0ce991d3e18c43c0469b8abe1554a3c847f027614b401e96a11c9208ec931844704c6181c72c8e4d007a098c312869b1bed1e06700869b9c7e3a1c14290ea8a5b14242db855f0b521554262848108fe209416e44d78a36596221fcaaf1076053457283ac873f01bc132839f04c10a7e037829f117a256c37d843f1c8e0a9417c443f80de5fec14f8139121200cc4ad872501010a7e14f87b71e9e1a5c03797fb007a038449188e90e123ba4212c3ef05f50a7e0378909053e1edc4b186d1084a1a741da81610076190c557442580de1edcbfd829f121638cc39a80810e12088c77483f302821ffc1098aaf2b46135a14fc06f0f6e1094b2886430dae1a7414f442580de5fec212803b12460fc4b5e44258f6e01bc36896511216083a14fc3f12b0d083e50c81d9887e0eb207ec35f1e6e0eb2040c06f05a607643c787b501fa02044b1853d093e130c260822900d6083a114c17913e9083e07e808105a61c240ec878f00de258c25995470982) (q (ReplayFast.packedGroup 6 0x1bc1ee812f02720b5c78a8ee1105e012414c87fd061e026441a802703466052079c11b01d20fc4823902300de0f74806812f027a04e478a906b1dc202c40248299061e20d441887d50fb603cc26490750dfe41c422c956906c718544028f4486a70fc43db87b500de043c16989c7017a00ec55980e0802f03a41f7905b07e2411c3db87b5079a03a41f7905b07e2411c8118a5f0f6e1ed4037801706a6304c5488437060222e45d3836306ce465481d8ff70f06043c153866886a71ed43db8a5f07e2411c07483ef20b6005c093835304420e34584435381d20fbc82d87b50f6e297c1f8904706a6005e60a8f7b21b60f3c00b8b8e879b088c02683cd06a6436a1e6c38d16190d4e3b29189079e2e320b9d09914dd0206402878f104e38cc39a835302e602021a9c78f0c86186434c86bd11da14e43a24081904e1c1440284b3003e25541a98081079912ce3c786430dae130c40288270e6a38cc0b0871511d612cc040c081044603a2259c78f104e201432186d709661cd42618e3302c21c542e188eb21021ee49688c3e879b08f4c1a8599079905ce4b184c30c26184437d8805104e1cd4719865d0a7a05cc42686170076126474787c4909b02e484082fb0f4a1df2413c69d12d51fb66dd95108abf15842af47df9a8a3c1a3e3c03d100d097655a888120c633d4838803d04ba09dc81087c720d21f7c210812f02723c4c6338edf00563ff4aa592688fbf33d455a907120420b4468d900a8f8f2ad467a907120420b448058d1b156a04f47c94421807a097413b8881156a238467a823b071202f47c98f8f1f2a0eb43e38f911e42128c011842113da0cec23b814d1f0110867c8811b02823ab417582e3084225347b447c79f1e3e4c08d8131027629dc75682e508423d7a3ccc79905a51efe11680b28f3302f424c80fd115e1c923a6cb3301f91cf657288d687e30fc40744725a1a2186416546b78bde032454d85c28d4f162c9f385748c3b0a3c5338faa852f0a5c489460581621f7a2f6d3e32df1179ebc093168aab00cc05c85548b4b1adc8a4430d861a12822cec2af1b9d151617582e90435146653f849889a308ac02a8230899f0654990821d05c63b2a24ac3810716324a020c04124f91096309860b03ee1f1a1f9c55b28250fb625b803f104d06860cb81b1036e29140c9860511d200f410f804d03420f6c37984d08343265c54986f303410f5e628806917dd0f4e2f384cf091a16921d0c36115250e7e5f583cf17050d8641e8069006a36ac1e5899e869b3e547a88f4115150d1606489de81eb03d400280f6859f1cdc39e8160859b18244a5429f85a6252c40e864b0c2909a61af801e846b09b413440e99ee60a7c8a680e9053e02f403780b31c3223a445f804d00aa386c16682cf07e6293411a86a50d4e0d14b82814b1b6617b21a2c5db02e64d6a167c06f017a22fc02688e9069e06042ed8a5713010b3614f806f016623a401e82cd128e0e7c3f8825d12da460466d42cd80de02cc14f80bd07e62934304894b117e03a417082e7057a1c2c0a0423580de299452687ed016503a603780e90166453414f40e9853e01bc074839f0c1225aa074c06f017a0fcc526860912960a9413b88250d4600cc132868d07ba3e4c7c28f971ebe08d41738ef10f7a4b240279667248203a43ab811b10363e447cc8827096e20141a58f8f1e3e3e041fa802f0f7d0a7e037833f053e04a426084bb093e560c7a88f811f1e391cb2883f31f0a0b3475682a530090b367c8980504ee0a9c7c9894d05de3e5a134ce53057904a6087806f053e04a442684c32c66071401e8269100e04bc1664269a29a1bec13442cd853e1304846426980de043c14f8129109a130cb1984c1084a336a0c3cba5006a332a094c8050e2e0d2c3c7874d11021462087c1870e2e01bc094810f0f1e0b341f98269229a02041eb90d114da1672166c78f068e545a087c10f0253061c094806f1216568213ec495059904a613e82d3017a01bc5148e4f07e2061c38b8241019225ac1a6886502520b3630485c307a6176c3a2427d830e01bc3c784c3098212ec8a68e330e6a09f489d81470f6a590a13ed14d01021bec1f7820905f5061e0c3829f00de0b3c28d85db04fa0fbc16685f104461304b19803b11d6475c40385c127010b360c382cd09820a7a166c187053e0b3c2ed8545029a2ccc1678187053e176c8eb855700de020428d88a284fb061c14f82cf0bb6146c166806f06c2020426091d7068a155c13e871d11450d162ed8545029a0d1489a4361853e176c120963300761c92167c2cd030e01bc1678aad229a549c13e861d063a5c141b042cf830e0b3c8a68080859f0fb40c383a1059a535c8a682ce8743061c8a683a08c3b2d0c30e879887430b340c3806f0102088c45782ce859b061c14f84c3030e453414f84bb09820b340378e3301021cd40a390f922761e344ec42cd809a01bc2d78153159e020411082cd07420c7a567c5c10b6a16ec562c5af1145061e037818715892b2630c896a958f056c14c8292958b0b4c037896b0c3209f2540c1770b1610224f5c0270515265634888888abf157c28f89948937126c01149139dae557c75d472f837a44da2e8c09b1225108602584570056600c03d412b80d62f3c5ee883d1e6901ae3da806f00d65fec0358bd317b22f743db804d17b6) (ReplayFast.packedGroup 6 0xa2e7218aa481eb41ac264811d009203d20b4cf1520460294770811d1fb20a3c014804902d2067c03b87d3101e0b5c0ad41699e2a408c0528ee105a601841458168834701840d184991e890b5e8118f15014a3b8403082d305170fb483288a10e1641c20b4c06100de08c47ca415ba4aa08cc83896c520c902967ec9023014a015c7fb8279008e32e440d880f02b600cc16980bd00c24a7c83280ed046502960ad803305a602f478a902314be3f64030802302861c2c83882910ca60a2c052929f033e41944578233101e20cc18480691f2a05a40dd8f4485170a443168061088e14242378dfb12a626e48324169805a3a2c746880d102644343f58cc302d23fdc19b825d88f2411a0adc2d320463c5436c806120d60484264825d2bde005c0ad425d817a130a0adcad500d22a2207bc447267903c640e82d881c718f449a40b7a04641c4142830b12e6419425b83950fe101fe141804b103101868118ce51dc20184832895120d6114c01580b700fe046c2598f1501c63b84024906520d6114c015907109121c3414e926905de0b9437987d120b6403465f87db01620f741e380f081c7012437f90750992038c93487d10fb21f5c3ed88b3112e20dc07b88d30c0213ec18780b12d2e0f7c1c7900c80c70a741479071103a3f62030cce51dc2097405b807f02b6046c746828b00c601844a8832b1fb20b5c169432ba1fe1b141f984d2851700fc71382750e1a181c287842884bb02dc03f8e850e1600fc81186ff20ea41ac6728ee1016e08f403f811b002a011c02e912b1e2a050426480e304ba411c1c38017195d09761f883af195e087c4f140e385320a3c8238fd9120a0b64a57900c816f3fdc1b180b70506408a05bc07f01c602dc223825d20ca0a2c838845912a241aa145c15b3021097608d897308a641c4385906a81c700ac014802720ca3f647a2864d2216595c1a49772816f012c03f811b00f61f6445a80b720e225cc939828b20ca3f643148045221641dc1a8925d2ee502de08d902313ee097203fc15b023609dc811807f1fb2038c83886870d121c2c9ea906b20ca18e40188ce51dc2114c7ca812f1e2a012493480b70fa21f4c8868877081e148c19582ab1fee4e2412e432b8652411cac294430655038e67280e2879b0aa47fb40e38ce612cc78a807f05a602f4811815b1dc20aec07182e520ea22848328311807e0382071c4b31e2a01fc7ec8029204609dc071933e80ff408c08d831104a201fc1d68ce51dc20f341c89046879b09dc15882a320e23fdc32b804b220d0c46188836399ca3b82188c31120e2046c1b1906512e613e47fb4363879a0c440ad811b21fe111c287870d06c612cc78a4363a0e2408c13b87bd1fee0a8c17283dd004e0d8a27cc31120e2408c29c81311e2a1c0c27c453980560c448388457079a408c13b811b0e1a0f741788f14879b0c44811815b02360e547fb82a3208e0f7c7ca905b027a0bbc386439580ce41c413b82670cae25cc46582bd20ca208487f8881116a111c1a8867f0c5241da188d02304ee056c08d8689104a0a9cc088ee11fee4194025802b0dfe1c2c83a906b2712114c8af425d8dfe41d203fc15b079a408c13b811b0622094441a83ad0faa01fc34482b3054e0ac4c088ee11fee411c832804b005635f203fd023023609dc18888350faa0f3412883ad0196094c01e801702b641c42618ee10a7201fc0cf839504b914e6223845708524192261cd351f290f368118a5f04ee056c08d8fd905a602f426190710c5a14e488780291dc2026c2ca812d1a6a350c1e64539898641c416980bd2046056c4ad80e109663b8415d803f1e2a0b9483284f9914241d2261c2d31fb2408c13b815b02361a1c34493d520ca18e4018910f12b63b842598f150e1641ac22983dd861e55ac934425d8756411a0adc11b0a1a41ac12e8fd919ca3b84014815b079a067c81182d3051e0b5c37f83dd096704bc7ca43dda0ea3c5402484c901eb01dc3e887d7221a1f6c45988371baa03d4300830f1fee0f1c1c7c2e120b5056e0fd825d1fb23394770802901aa1434835849f0236408c16983dd051e04bc78a804905ae1bfc83a9259099203d43ee87e10fb6570c3e187d5112e20c46ea807709f20c3c7fb838f006a056c1558b9e85af00a483590710e1a1164316828b05ad0f762868cfe84bb035402a849f02363394770825d0fe2419440e83cd20e2067c8d3829d204509766728ee100aa1434835849f023609dc81183cd033e09740d0906508a6469c03f90710fa21bfc153910d20ea4e247fb41a18a1a08ec06980cd09660f740d090fc896735ac344958d21ea43240b791308343068443943dd874608ecad28c9b0f760d243f243cf9fee21249c4425d81aa067c24f811b1102174444790651dc209dc8d3825c879b005c35c4127802e27846b640f3806e2904152860704c1005e3da83f101d21edc82383ef01e6005c77083cd204601bc45e81af006602f4076882520e20bd414d82a5024d0f3600b8ee101e603a41f7902300de22f40d78f15017a0484adb906a802f03cc811806f002e048c08e906b1e2a5fec3858fef0172127c3e583531461005e07980170f6e1ed40578aef15e21764b0a890f0ffa51a4566435385c63fda093caab1552049c55342d785ca3fda079c35301d2408c1f89047002e090c07982c10236))) (q (ReplayFast.packedGroup 6 0x4842648d890615013e0278d6880f71ed437982fd04da1ec416980bd14be01ec11682312136328401185af0b8200fc01d87af13ea1d44378874903b101ee16980bd14be1bcc012807b0f5e13f40f288650e1a0ca40318f971ea23e3c53b868f0062536424f824e80f71ed437982fd04de0b4c52f82770f2e00942b7875104361efc1648a1b1f2e3d4438580630d1e3e4c7c786532d69018e25b803f12d1018631995592de900de0348ba1172e26245d24025802e3e5401b8061024e009483a86f300d200dc0308a8d00d200dc012907500c2018c31a87030dea41ac548822d00d2297c54484e909ca2a1410083191262171c970812a80c701840cf8230806f009483a8703006d00a601e8028806f009483a902320d6048478a81231dc23e54179905b002e01844648231045a411c1ef86ff20e20a6c43f80a109aa24ac1e1402985d60b4a012c02500f602dc01486d90e021c32012c02500f600a403087c6804b00947708ff7014a02dc835807b00c63c54b3391010d26000c07a900c804b3fdc012807b005200dc41282af20e205a482340a5a04601ec05b906b00520184090803d100e3c52012d023016e41ac03d8063005201843f89065004a04840918f151dc2252c4f99235103a189424f844704d641c2012c02900f61fc483280b720d6408c03186d90e1a266441282611dc2009422989f680f702dc835806300520b64811900d00f63c540908c2080f700a416c80b70db201ec770870d005202dc15980a480f700a481182d9201a02dc83580630246554c1858003000a20d441887d502b201ec7fb84592c3241c205bc0292046030c77080b7023a3c5409a815b1fee0a8c15382ed208e41c482d83df046e094416c92bf201a20c434990fb0eae0b0c83b97812b9508de014813502b63fdc153907101863b8481180b7023a3c54031806113e60a2c24f90652ea218ac22b88ce82b7030c7709023016e047478a8029007a018440380c31dc2408c05b811d1e2a3e540ad801726b1056e13386d9049a00a209ac0c31dc2408c05b811d1e2a00a436c81351fee056c11b824d85b20bda0adc0610fe220740ad89f2846f030c7709023016e047478a82e7201a3e5410881351fee005c0319127274d04d609a8f95002e018c0308892826b030c7709023016e047478a80611f2a0bb482d805d002e3a2c74683df208e08c40db81cb2cc502de00b806300c224fc03081270e16408c05b904707be416c0618ee100c600a40309071057a0bb478a88a120ca12dcb50900d01625fecaa940b781863b848118029026a0ac41518ff72712443441880b6826b018c0308017127d030e014902300c6030c806824d1fee04d415982af20e2411c11b815904a220c41d68391257d08de014823700c200dc4034135849a3fdc11b80532046030c8068693005200dc0318061026a2274223846f20e24194315826b1112127c4f9424d805208ec11b855500a600dc0308e8b1d1a0a9459789452bf508de061900d005200dc03180611e2a02c47738ff7054a57ec6b9844708de41c4832862b1bf6234487d80f30bc5030e01482d9005200dc412907101860abc15290471fee05a6014875720ee21441a5977081871b64014882520e200dc811806300c2098430486250c9641dc7ca80c31e2a05a47fb92c9104219a445a9353088e37ea0b4c0f30051030e17182e70185056e24f87ca80c7056c78a8277005201848118169208e09747708049023a0a7403183f720e20b644978641212240341a18f45046e02c48a4903b004e093212ec029007a408c13b86d900c209745978ff7050a41c40788a0c84bb00a40308d1b02d2411c0e6827700c200a401e887920463a2c746900d04ba41c41428f3b1fed09760b4904703823d140e6827700c200a401e88792ed241dc0ad8f151d163a34320881d0bd24524bc89431105241942238b6c82d3408c14d8299050241c477085a71fed056e0ad81691dc109363e0882882d3408c13b829d050641c4b0b8ff682b709dc014823b00c2014c01b80a70aaa408c0ad907108f600a413b9023047615540ad907101e202920adc06104ee00dcb1d819300a6029c2c68e8b1d1a0a14b318ff6814b00a403080372c7608ec2aa819300a6029c2c686d91d163a3432089e708d611d4a4b816f0ae24fb424883f92b7e58f438d816080533f6405281690052056c770805304ee3a2c746889d20e209fc14a825d1fed056e1479022805305a40528fd900c20b4c7ca82cb1fee0b9c82d80291dc200cc44d8fef2a5e419424f8b6b088e4f141b381c7208d00a61658ff7014a02e481181691fb20184014938902b6206c1458499101e41947a286370c7241dc1268329066240ec45783248597029417182d282b7408c0b48fd9271244fc0ad428b896e00fc4af4169814a05a4770828b05960f3405281691dc20a2c16b8fd920e200cc03089bb278a111c07688a885af0ad4165c9bb10850a2e052904705a60b8c7fb8367247d05a681180a505a60d4c0b480a51fb20a3c8358123005201844fb845320ca068e01f880682d30b4c7ec828f20d6048c05282e3079d02967ec8f1520460b4c0528ee100520a3c0b4906b099203d443e88351062204445985fd2ab903d6811906b1e2a02f407a81a3208e0a2c7fb96670d1a0b2a145d02320d63c54264811d0db2018414595ef2ff5) (q (ReplayFast.packedGroup 6 0x2f9a087c26707c103a611d823f02550326a52844302ed02be723833e812309bc17a406f837e39dc0d8915c80d7400c1689014809b0b344b540178f6e01340b480e9025201bc0648997007a227c3da8017015e55e411182f505f603cc381811f0a2a2bc200bc7b5002e0eb4094806f02d203244cb87b701d20fc4035816b079608840488c15182615fc31d829e819301340748169025201bc01e889f1a3625ac09e86090d46252c22e82fc809b05a41f88017025201bc1698e4f021e4cec064896b0d4a01341ab81870f6625c40e2806b07962f320e2ca052a22076c860404d85a601bc4b586a50c3202f47278a2914be03a41f8803b09321ffc0268223187e0d1413e85db2421061e09482d3017a043c1f8806f030e12644e3418782520b4c05e806f12d6043c52f80e907e2005c09c8223143a2b1c1b883ad1d120d641ab81f32c71005e0948329003e01bc1f880e9002e0b4c5148e4f021e2b2c57280bd12d61ffc24c851910ca186413e813d0a76124200bc3f1002e0ca40378881007a0994428860b030e41f419188f900325b640708723083e07120c3c329007a0994304885112d65b6453482d120060cbc800412980de061c19483f1025233d4565808115c9061e0748169030e1bec037914d007a227c17d418782520fc403788d70102271a0b5c95900d505a61f780e882b7363401a8bde828701a401a8d9c827f08acac341358326008a095c6cb05a5049e2499547059e0bfa07ac4bb05a503661208268816f07fc79f40b587320e7457f40a5993a01a45cb406394de27a401a8d2a80b741247f580a51da9013e027805b053a2b8202dc05b05061bfc7fa405b8dfe3b7a027cfe51d9a1bfc9b940378b165f8a016d47f204209e47eb400180021e5c01286f314be0b4c0278063016a036402d82e7006e210c51580b7005a3f6c75e80a58d1e4a8a016c02d0d6203d44069491204900b67718ea70d1e196c01680a50dbd03d603786b1101a203c88688330cb2232c185905d20e60d9c091870b075e410a05bca2b1ff23f947d68ec50d1e1ac44d4880d101e22cc41986010dbe0c2c50f84e70e163fca02dc7a505f900de0128a5f05a602f40278063000202d406c87730ef21d8c164806f0de600dc55789c70e422ccc00680b700b6049c116405b84f61664289859e806f1bcc012804f00020364037879707520ca401b8f971ea240f47af868f0cb61b7cb5996f4806f013c03782d30002009452f8063016a0ea41bc82e70ee61de42e085b90b5a0b242f781c7039606dc07a805b01ae08b42f59317068e477401b8513292e1e846164037930e00dc449405b85a6009452f80bd009e018c00080b50ee61de43b185b90b5a01bc2f787a100b6272c8e28b3301fa1c843a2863d130e049e5389231030d03d6027806f13ae08b206cc06303ca0b4c17082e3004a000452f804f00c602d403780d9045e0ebc4de40d985a60b8c03185c105c2328437980250002297c02780b5017a01bc11680b7001200fc0198e8514ed02d62e0806f017a1bcc01d80b505c20b8c36081e501b205bc0119079045a015ca438f731ea23e347788ead051e0d7206cc06f045d02d6379803b0b8201bc0f290790652127c05a822d046206c41ec80c382de17aa05acf971ea240f4347806080c70b4c027806f017a297c2f780b500c6030c83c803b01b203d48678c3f1b8d03d624f86f30bde08b411881bb037a3d740cf827b0e1608242968db281b302d416980bd018641e4256850909721ec402780630de60b240378a5f000217bc17090cb1bfa1ebc385855b0ade15840f0898714ea42e43278a7103da1c8401a818725da2e5a061c04f016a018c37982d3059201bc05e8a5f000217bc01280c305c21ec43d7870b0ab615bc2b0875303c20c9cb318e4d0c9e271c004898706f20ea405b88930e8600da061c04f016a018c37982d300de02f4000802501b253644b480f5018627fa07ac6f3045a08c41ec89d70f5e1c2c288855b2455036603785ef01ae02dc11683d91eba1ebc10485611b6502d637982d3009e0b240378a5f00021e5c012870d016a08b411883d9033e1ebc3a881e10c4a18f431f89370652548446481bd149e03f40a189cb064e127c0b580d9204a3f6c8338ee320da09e48a540d98d1e196c35a88e30dbd02d616980bd0f2e009406c9079093e3e5c7b98f511f2223bc05a8f5f11b20b8c4598ef10992180206cc06f13fe0b4c05e8025016e002474280c3806600fc1698a6126be0ea43d7832905ce40f41a640b780de036c24f8f971ea23c7c34788c106520ea4196404f85a6000451487b5009e02dc1ec87be816f1bcc05e88650bde0bf43d7855b0ade0364b31404f8de60b4c05e88650f3217bc17182e70f621ebc2ad893b2c721dba000c5ef0de60b4c05e800105c60b9c3d8804f0f32219464887af0ab602dc343893b0e8902de45e82ba809f0b4c17382e314be1bcc03782c900f60aec15c804f00662324867407b8d0e13f4551404f85a60b8c05e86f30e1a0aecab284ff29b1000616986f30f2e009403d83d507b20b8400090251e2e3fe453e804f0e1a0aec15c813f0f55013e13b86890d0e1c2c8368927093e128c9ea9066800309dc347804f1e0e3c0478182d50cb64a2436f8001014b2774472404f84ee013c7f28fad05aa02947f9870b05760ae409f8f5e814b) (ReplayFast.packedGroup 6 0x186435e86e70d5235ac06386b700aa00fc21580ed000207b461f80ab029e1d1c297892d0425015603286e70d7a0d342e085bf0d52031c6b5888121fa0154000894880ab005c13b879703b6143402a870d03da241415982a7029e0094439805b094a0e1c70890c11705084e11580b28157005c39e80fd1ca202ca032c0650d8e193412e40658de6005c1a687e709820b4c44080bb096e00fc0f085c10b5e1c346b587af05660a9c34190fd02c21cecb69919724e202ac01185590aba0194109890317250d7600b878b0f710d361a6835d047619341b5837f83ee06ac1b8c0170f710dae377835d0fe21a0c25b836389821c321aec34d09820b4c05e8864869b13041a68a2906a7146c28590fc869b12c425f85c3068b005c6dd433d9f323d4419e8f1e866f0e2405984212d41058e00b81631e463bac78e8d011e350cc600b852a865f005c5f580351b550cb604e815a861f1c5438e835a8587221439f87392a650a5663382358912056a118c0170e1a1bcc3dc40d98c1e08ec30f874501b106c600b8bd500d235520b3c0a102b5050e2c480932755040e2cc80a480c7005c0814001852a056c0b380a515d6005c0b380a50f62056c13d80010b9619f41c58b3f09ea13a427789e102862d040d84001802e059c052815b0b0619f494e88ff22aa000452d8ac08003005c14a87b104f62f9c2ec876b02b6160c0b380a50cfa4a7447b91950f0e1aac1c585291b464a3c390806324e251442ed90ff28520002031c0170f6209ec0b380a5052a056c03184950cfa52e4396845b17cd059e00b87b1052a056c0b380630b060e04118827b2972493c2ec8be68463005c0b3806302b6160c3d8829501be066e034885d1821059e1ec816682ff094415f4167802e1ec42f781670746066c37986ad240a24442dd85c10f5e1d443a990d104620bf450882f702221fe412a817f158a0002118c0170de60e8c90285c10f5e1d4c3a8855b0b5e244435682a304da05fc30693e7007603f432e963904b9066e0cc819b0ade15b40b3815b0de624443d7877b0ef213f4a8781ab04ae05fc3b7825d055218840c8c70918cd05fe2d184630001059e0b3856d0ade06640ca86f312221ebc3bc84fd21a2543c0d5825703220afc4e38743006605fa0b3c0170f620a54118983502ce1bcc35692050b821ebc2ad875121a20cac00b81a7207e40cc1d99003240a16bc13d898906d63ea4171826d072e06a20d3c017070e0c3a0b3c7b1052a08c4c1a8167034e29cc3798383219e3244197942f0cba0b0a0d3c7b1046260d40d386f3219e0cb4128832f06b608d444f81a8846b004c00a872504690cbe0b78e7704da1832196c2bf03762aba0b3c15b0b06162c0bc832d0e42059c1ad432d802e0cac13d960915762f9a195c3bd147d08c600b82311b9a1a6c2458a45006a055c0bc897d14ba24f2118c68709fa1bfc38287af0ab61d44118819105a600043a292a7017a005c74486ad153d08c600b825505660a9c86782fd14221fe40b58230864f5704b3b86650c820582192c5fb2ff50c6618f8d3a861f0e3456042f3af86613a14ac2f300d20a5417fc7b117b5050e00b814317c50bce00b8bcf006a267a16bc07301490a5600b8295133d0b368a288ba852b005c01a8bcf052a056c2c1925a852b045c0348bd5002e01a40ad86f3052a0e1c3a8855b0b9613a4a9f978d167e5ac445d8a6f11e61c843958bd70f420b341d1927128a206442ed90fe859b01a457e82650b5e5f9214ac01707b2172c03484df0f5e2f542d687630b820794a9f88b9117646543c289410e422f5c9388afd240a1574bf24173ab461d341794117822e0b5a0adc15b00d205cc14a8bf482e71ec40b982cd02b50bce1ec87af05fa0a8c52742d789be283c37b89d482e705cc0ad42cb860a029214fc25105a5056e00b82cb02b62b4ca3d8d910f62363c8da8d5082e7005c14f806917a22fd41e0958f123e21c40b982cb00d22f443b883c105ae5ed458042d780d22f44ac7891d23aa42ac8448bf0853f01a414f42cd80d22fda165c0171b1a01a45f942c3ac6a000214fc6ed17e50a560348bf3086e230c43897bd17a10a0600b8230814b005c1408069053e2e9c53880a516422bda052c017014a005c140806914e20a7c5d3920f123a4754b48908913d22e848558ba5002e0a54140429f8f62005c1408069174a0a5653883870afe27940524281802e327400b8b9910fe29c446d88b721d24f7460e427da03e3b34229901c84f7005c4c88be882b7005c0ad426ba042405451c8289052a3f940798fb684d300b47f282911f59099600b83d914961eba09fc01705520eba040c90b0da2434404080170da2434439e80fd027e0ea41d583ad05523cf43ff97fb0e123ba209fc6d121a203f439e8017007627f44b197fb120e09d415483a30f721c24968822b0281020600b89630102544c4e397fb120e1ee413a92d1074604fa0c8d52103210986097958684bb25ac169424d802e38da11bc017025e294ca04422f802e413447d883d06fe0f94433886910de468c8ca91d5045e2ff42538c12845f5cec9aa8b0c84470b842674221908a09d2100c2f904220bda0ffc2b903b30b9416941c5802e253c2798ce28363005c5f080350dc5061e0cb911282d7064c0b781d482d3082c9f04129802e04a44cf801723e62f9a094c017070e))))) (q (q (q (ReplayFast.packedGroup 6 0x107c14289431ebd089601285bb1d5a04ec7c8803314be029437f8f970c5603c4059903d01aa0b84a9a82251f1e128c03185268c570094347813b1f2204b4778833f1eda03548a49535105a3e3c46f8d0a8b773dcc0528067051e0a741418f511f263d7c38596190281153601080e08a97065418b44e780c62e2a26fca1d0386115c7e944899aea3fd223fc2d3017a0382144c29b05123f9222dd045202a0a147f5445185063fe221cc12d1a8600cc2f880cb08c6164463c8d0684d3115c80e402d805a09a47fa441f9ea20a447c9441da082410c22890448833407c810845120390646382819086b73b8c833845720e50cc67628ff108ae3fd218cc50f02b50c5e6a1876085ff0c9c12883aa848343d40ad408d811a056a0fcc43902b500de28d8033006e2a520d6c0210d9d04ce099854d00d22a445008a8c826704cc31587b108b504ce0348a8d02665a9426f41438e220292099c62d00d22a3427387b10afe18b4034925b151d03e620f806917110316803900908a61144764900b104a1c1416940ad80020f6412080c500d2167c07c821f1612161c1c38bd902661ec41de832b18222d7418b83ab064e26240ab87210d12027c60594fb230602b2099c0690b0e0e1c5ec87b1077a30445ae83171312055c390919d181503e6034859f044a50a40688bd90cba0caa062c2410b3e0ec43d8827b0bb20314112942907ba069c2c392650bd23ea48f6924f0e4246e41d640c58482167c17f87b104f60ec4287821f07ba069c2c386d324ca0eb47d4916308ba031433986ff0d121a043af81ab11ee1ebc50a856b0ea2050c50897132136202496840c5843e1ec413d81a724ca3ea428780c5012607e2062c21f0f6209ec0d392651f52458c2c3818b015a019c043809f026606b484d87ef142a1b32056c5890a3617bc28783f30912121c89c80ad0ada06ac0d487af01f2082406286eb004614d48cb42ff84820ec42cf850f0d0a0bfc20e83f1044a087c1ee81a703162c7c3d8827a85ff162420c848908fe021c049856d044a04cc0d44241806a090418c821f0f620e5c31a803523fa3ea421b88bb0b125f942d79163075e22e48ca833107aa58142a542418482087c0d380350afe285c287844705fe1ec41de96c1180e2c2c1ad8bff22c646ac899435b89ca415a17fc1a7006a15fc08d8afd06b60c4c17f818b086e014452e88b711761ca48b788a723ee0dccc2789eb03590d6e01a8afd0de604143d88f5d17b6014452e90350e42055c1d6835b01fa0a8c1934241806a16ec120823f12ce25da2ddc22501264b9218cd4d706620894a14803507aa18d40d385bb075a0eac18c45bb87aa1ec41cb876b21c21c848dc85ba8cbb0c9c069880087bf2c0c03483de884330240348420826f0ad41934017802e04da05ac01701690e8600b83a089a3005c268465b802e1fb21ebc01707ad196600b8ab08ca7005c4d6464b802e399a321c017154118ee00b89c88c73005c54b439f802e0e7a31bc0172e2918d600b8ac08c67005c49b462d802e27822a6c0170a9918ae00b8a328c53005c34d4625802e29ba30fc0171b59183e00b8fc88c13005c5104601802e27322fec017209917a600b899e8a4f005c29345d1802e22aa2ddc01717d916d600b89a48aa3005c2a8444b802e112a2cfc0171b99158600b86e28a73005c88f43d1802e0f42296c0170ff514ae00b8c648a53005c8e84519802e367a252c0170949145600b8c6289fb005c85b44fb802e2a4a27cc0172321139e00b8c5889bf005c53c44d5802e260a122c0170489133e00b86ac8987005c902405f802e017a259c0172e510ea600b83a8845b005c11644a7802e268224ac01712f9122e00b8a3a8457005c1154227802e089a1d5c017075511ee00b8d9288bb005c6cb445b802e2b6a221c01717c5108600b8da0883f005c62e440f802e36721fbc0171b4d0fc600b8da287df005c6d443df802e2d6a1eec01716bd0f6e00b8b6287ab005c5e743cf802e282a1e6c017140d0f2e00b8d528787005c5a443b3802e28221d8c01717cd0ebe00b8be0874f005c57f4397802e2fa21cac01717d50e3e00b83b08717005c6954389802e2e0a1c1c01718bd0dae00b8c4886c3005c61c434d802e2c52193c017075d097600b8d2e8427005c6d541ed802e35720d0c0171ab5060e1538326829f0acc15a8aaf056a0acc86f89c6818f24d44e340ab919a0aec052406582e21cca010c01700ca1b2c01087b880cb00841a684b700aa0194055814f03061c340d0825d0c225e4408280170282082c06341a1802e084a0a7c06500b63c640a7418383060b4a0a7c055004203b400b8a93267503b600b83da8157005c1a6806500aa0b4c01080ab01da087c0c183db029d060e05d89a2829f005c02a806501560d3401085bf025e03b402d85af0b8200fc2ba84b70b6a16ec38684db0f7235ac0c18d950e6e14bc1d382fc81db005c1158e67018f0d8499d40ab80aa02ca032c34d017628da02ac34d017600fc67087f111020d3425b80210b8216fc02a86e912d6005c3f88881067e04e40d084d080ab005c38687b91ad621846ca40218f620d3402d80550fe2130416984b701761f9c30886e70e1a5e44ae084132c721e6400b80a50c3224dc0108a2b075e3a1478c96cc80b7130452f4055802e1ec41a685c10b7e16ec2d780650c12) (q (ReplayFast.packedGroup 6 0x47c05c8025203e3b7406e830105a212648048f4305d641b41718ff300964e2440f88210fae22d4ab4916d208624148344129805604cc08f80b902b604a445f80dc825300ac0948133023e02e409188bf143904a6099811f034609f2062c635069901fe0fb9274805701fc0108027296200aa03fc0c500fe04a43868689004d04a609482d300fe0b94515822529620292112c0bd062104a603f80c5007a04a436287f11102162413b86891e4a000c386856d10e61624792856d1002248c070822b01760bbc10e41319d9a0b447644129852a52c440e40c58a1a143c03fc02b007e43fc23f402b82b6009c13b8025018a143414a827d0dfe0b54112802505aa056c13b811b0252114c015906d01ba241415390431fe634cc1cd807e8253056c13b811b20c2419c7e9868f054e3fc40258d3312ae4a2403484e9025103160ad802704ee0094098870b0dfe09f416a82d1018a0c34198906120ce3f4c3478905054e41047f883672cce41541738f0e8663114c47480dc861b0b5413b82259d7a0a9c112812f1d5904c614a8131027a1c0c53b42f58d02056a162c5ad0d3207dc3c442bb8bbe21943ca427f804a287416896a11d91005e08d82952ff6298c284802502b60b54168801709bd09a6284815a800b046cbfd400385ea000c287850d004e0aec87f813d04d1000e05582f50006001425b850904d3056c0accead1f26115c7c7400585ea04cc0018a49007a1c2401287032d42257c1a7844706ca3d7c7c9831b1f2d000e17a8003096e14240ad800500fb3b341349020800b0bd400184b70a12056c0028017802e346c76440179a36402c22b9006800b0bd425b850902b60cc4381835b143e127c384802505820b44456830d063618c48314003807a0bd438480250e065a841a7844706ca000c7f28ff91fea3f8413f868f143e45b41688a5311a2235445a8f2f21f622cc3eb88391c8a382c36f8309000a1dc41e095692335000e0019021204a189cab340038266047400b86910005005e099811d2016403c782895f0635000e02582d106d241cc78993891ad20b140ac8a511036000c3e8884100fa382c0cf83c1002e41621b4c2d106d10d967668ec51dbe3b2431382d113290d3e0ad90ff0a220cc41ad84c70d1e287c4ab8ecd1d921b8446282d129390c6e34786270096232c6b4881b0f2e231c596837085eb0c6c14a82f50042035217ac027057a0aec14a90ff0d8a1624243856d05ea33d448a834f21924474774822b015a0dc217ac295004e0aec36290ff0c9a0af4979870d06ca212c06582f486cb0d441a78343223a50541b842f5804e0aec474836502821c3414a82bd007e038437982f505fe087c07643658e1a04bc1b243698c4e22221b2c1050de6494427d8f8c86370a54099811f015654c414a811f01722454012849f00420b64186831b20423f9480f8cc71ffd0c6e0918ff320d21474804430d9d9a3b1476f851d1d9109fe7f28f0319ee3f82127c35110c508967628ee31dba2b9c752418386ca404a0b6c3272a4102be32b827f25ed01d60579586804f046c0528225025e04e409e85bb004a01d40138a39103a03c40b686ff049e060c1868ecd1e0e0c6c7ff41839daa3c240248182861b0e6414c8ea5061a3b22127cee3204a0a64824416d82da407a0c1cf0920065e8c824416d9dba0a6482141458aba5e72017c075044a04e40528027147203c40979731004e01d41128139014a28e44f3881d01aa03c432085bb14be04f433281830dfe05b4017856f028a24920b6c225027202940138a3900ea04bc2dd86ff14be060c078881d004a04f408d858d08e2183c76a904302da4122017c3450a165e72013c075014a089409c85bb027a009c14a87f106a603541a2870d21fe1b1402783f30b1219aa013c075007a5da40528225027216ec09e812f023619044f3881d01e2595c1a180d5005e1bfc1948a5f004a0294013824f1dc61144812424f8c820094127816d21fe1b14238868123ba05141bf890d0ade5b4c0b0424f9d4a3b241b48ec4805f0d0c19486412cae297c0128665030621b437f8447004e05140178ee320ce403c348824e805f05b476d8ea51d4e18c4251802f09ed05b6347816d049e3c3c18dc0492f45093e31884a322463ff20b6d007112a3c120a2c50b068a190436290d308e2477488e890d00f307841b84027a03e3c44804906d1dba41bc7a190390d221284186862f0e1e009c0a28829105a01a437e883f0fd2237c4628603130a0c6c0b6909f2b3a1b7a03ac0a5044a04e4315812f0b760b4c51582e5027a15344c38293145619942dd802502b637b4987824f051e01d47ea8f0100f23f4a127c0251d7a3b7450e8ee31dca3b6c34784a30062093c1948a6b0e5e438a2a6c0a5044a04e43158ddb025e16ec1698a2b130e0a4c172866514be009409e86850a9a379450e82c902c20c9c1d490cb037a53ac54c454d8cca21b417080bd014a0a3c7ea8f011c623f6c44a8fd3007e1532315c225025e029409c85bb05a628ac4c38293017a0b94332886d05c2009409e8e5d1cb2407c7668f07204a225480e803f0c7e15368698327245a0ea40de801529d6153440445bb9c8e1c144c342938b7618ac1498ecc8c570a641468ebc8b773b547e3828f202908960528f73044a391c382841e844b3dcc05285bb1d5a04ec112870d1f26) (ReplayFast.packedGroup 6 0x50e2db8353098904de02597fa81a7081c104404b834204dc025833e819b46fc31a404b826e012c47480b28097005c09b81430096034c066813b04e2027c19f818510ca2184516414381a604dc066814304fe0aea0a1c137030a0b4c47088810f2a050c1fc427f90a202ca09bc6cb002e00cc07083b50516191c723809f104a04dcaab834504fe02ec05f8907121622f414481850f1a1e3c840865b0ac65c1418b8abf09cd0a2e0c28e330e6a1e34840428981d2242213fc09b10290826104820b035109f62ea847a84f30ebc27983b0830b1e4c2ef8185002e09e44748139067d09ee412801684f3177cbfd426189ea13c42b041858f261e443cc8185034304e400b41858f2602ca0a1c13b002d02b60348c012b1e2f4a000c00100d20fbc9ed800100d209ec28a93dd034100061cb81850a2a098430f80ad0266304413c8b0b00022ffc5ed8385077a46a2000c14304c2187c0c2851500023044056813308be142428c84ed1f2109e60a182610c3e061428a8001182202b40998397032a2f6c2bf83bd01be1894a5380a52d520c14437909523aa1c8484495f3181a476c5ff4261947a0e5a0c2c2791821050e0a1861f04c218a413e8515210e22dc608822d0b2e4224606827f02b6061443d979284ff5be42748bff2c1a146213ec1430c3e09841cb821f026630445ed9691241e189448e91d521125d84ba48c0d17fe491c0ad4143872e30448f38c1104c218a41cb821f13ae0f6409980010a3213b4bb688c310e22f6c2bf83bd01be5aa40a1862484f35a941cb42619616062c1cb838517b60ef4130801700ce0e5c60883e50b0219ea130cbdb1616304411582810b0202b430f8c8f0b9203545ff425f90ae1f3c9428283270d091682f8fd1066640da040c2c9010108460978245042208b2122c245054e0b6437f82f6848b0adc17182d3048a1b3c529424594260adc17682e3007627f40a686db248a097c4b3824484bf0b4c05c86cf20f1031e3418687018e10fa118c45b051212248104225833e1294a948132841f10f4ade83aa83873ad477e8f7e83470b7c12886830246164a0c1c58d02b504de1578e468263096c36482d28253261c55e8a2a81030b4c308861b0c32168c04082610251020634b82f90c32186c30882d30bf61aec04082d282530b4c30c861b0c220c9435f412385a6012c16440dd857e029414b825f0f92270475f40a980d22bd2031c0dd0dfe012c06a80dd2a6a018ca97813b05a602f469a811b14be1294054827729f21654156815b1a86149c2e88a2309de3e8c77b85411ec502a6031813b094a012c06a80dd2a6a19cca9782d3017a34d403380d114be0d1409487210c7a02a400a808722564c2c091878b10c2163c29284391c4238a471284a30a4d02a605284a501aa54bc09d82d3017a34d40688a5f08c602a46a190d50a4e174407c8a230afe1394b128f5511760a34aed4129814a19cc06a952f027634d4068812908c604dc21f4129894a019c00a80872256056c0918885131a149c2e880f90b9200bc224972d09f9048e0ad858306e2000429385d101f214544df802f2549037602580d502760b4c05e8d3501a2297c386812301b9040e15c8102824716442a240dd8276018c252870d00960354a9782d3017a34d408d80dd1dee3e847bc954f05ca3d8a06ec5d10096035429384e5086603e2031c04b01aa54bc09d82d3017a34d452f86af013a05bc06e80632a6a4e0c4f88c170461037616980bd0096035469a952f0276297c357816f0a422adc06880830a96064c04e834528660d5c1af81cd13b61c3416186f306e1018e02580d52a5e0b4c05e8d350276297c357816f2b7e0c74031870d0d2e54cc37786f30c9e01f62c9837080c70354a9782d3017a34d452f80d10106152c55b8e85013a056c16980bd156e029409d8d3500c6149c2e884ef14463d8c13c8f5480970b4c03e8a1d017a012c0d7407d80ce005a035c61d0f3d012e09c80b2805f111c1eb84e3005500a62bf85791815009e37c902e802f005c014803f09821884322842d0a361624bfd8909120e242c0708923017602fc02580271dd215b42b2843b058a2264a8885350a6e1b44017820f19ea24b4115837107b206a2013c01700521304bfd8621085a1624792802680971c2400b4049890a056a015c40f00d23012014c029002e06444d8815a8053005c0148705052900a65318017802e00a4024834501ba01ac380807d0096056a014c029005612dcbfd401780920d1406e806b0e0200a40158133002e0a2c25b83ed0fbe047413f40dd809200ac68d8a3480d7012401e802900565fec45f8d1b100e12e48408025005212dc098802b02661f7c08e8049093e037455a890500d63f943208a5f02460c3c20382f882470d240c140dd802e1e02024c029005604cc16983ed00921c2c00b404985a603741729025005200ac1f6901d1f6e02f450e802509320b8c7998f070092048c03e81c3130e5a2c8b641238e1600a206ec02900560b4c1f6901d017a2874515804b02b601f422b8455089a5fec24c80a509720adc3cc812315920372091c9f5050202ca06ecfe50c7a0de472b8e5b0e960d1c809836d0f99012e014802b0a125fea014c02b0266009408f80b9009622fc4038a31143a00fc0148123203a40947fe82e310ea28aca488fe4809704a4223802b0266))) (q (ReplayFast.packedGroup 6 0x242047c2690e1a06b411a405180a2023a05fc4930755023e1ea808f0bd200d41038185034a067c05f4209820a0f3c1ec93668363015c053408f8bd2082402883d5006a0dac0c78653011e489407280eb03621da4b6d820e8767341c2b880a705fd0e1618c8234811f023c10f80510ca60f5486085e8836f07e4b07408f8bd2023c103803500a20f52047c08f0bd20ecc1c281b70b2e13842728133021206c21d9c08f002e035410743858bd207ec3d8800110aa0f5432990c08597012c06a408f865a026c052805107aa17a42be98472e99020e041808f032a041418b42158c920d220d0c27f0ae103fe0ca83ce8123060c19681d080a301a42f4838700a200043d8852d2cda06da028c5e901fe0e1c2bf83cd01225adc81a8051118616d4390887102f2575c1f58933059503fe1eb8091032a087c07f83cf000217a41d097c9036d03fe04883d7043e17a42bf83cd034206542ee95e3042a07a40f5836500461c8407f80832d0204cc47f84e107364754458820e812308242f483850316160459081b70f620004b9d8a5d026e0ecc81a8051116e22ec0ab80670b6a1c848b788a723ee0f44c2783130ce602421edc7a901d90f5e2f496a5040d0f360348bd7079a486c2f44215832a041410a43cf87b2041410d43cd80d217a429697eb00010f2e1968132878707e426e43b58b22008c13f93f48767005c0338136875707e426c411b82365fe2053c11b014d0e9608d886a8503046c67040a38236028a08cc11b023108b608d822c844f046c14041418236089a099c1410265024e049813286330c64099409f813e04ca043c08702650cb6196813281ab0354099439b8a1a04ca1cbc507026504f609e8132825f04bc099413b827604ca084c109026504160828132810b0214099412d825a04ca07fc0ff026504060808132820f041c09940cb819604ca068c0d1026504e609c81328107020c099421f843e04ca047c08f026503ee07d81328347012c0d14335847e0cd21b9c3bd231501fe1a6807e86db1c544c94369809615421b2c04b1271050e2d48142809b013416c435f809610921adc04b09950d5e02588a4869f012c36b434d80961b52053c447014d0d26223842a868f111c213415b890e056a199c48102b50cc6281815a864b11bc0ad43118826056a187c41702b50c36238815a8127024c0ad42ff88ce056a16fc46502b50b56344815a813f027c0ad42c5882a056a15dc68502b50ab6235815a852f11f40ad428d88ea056a145c47302b5021e043815a8117022c0ad4097812e056a144c58902b509fe21e815a84e310ec0ad4263803e0582054c0a90699083e1e5806917a508261e1806915f9081e877836a83db269c1ed41b7a4de07b20d7c4a700d225820d2c3cd00d225d20d0c3fd076506161e7806912f105f630c867482e3012c20d41658096188a09bd73b0b02062c1c287f4821f09dc7c282af01cf0a8c06dc2b10005030638583e6817f481c45d91f7114e22dc8b78e07031e173471184a502ba04cc07386548143168c386409b813604ca037c06f2632056a04ec67304ce02aa048d12506e6043c052406f80d2161c8b3931b287e055c1f8911d0715018e02581f700dd0106031804b00820bfa037c1a50f29018e87f806300de1a24652406f808a1934760806f009620aa037d0ff00c608ec3bb87750a25018e11d864d0d8a018c39b878f02ca018c36287410c9a011476090ff008213e43c585890a1e0a0470a86e480c71b14022864d1d8243fc020803700960b7cb90823b0b121e540fb91390a1e04ccc1682811491010601b80450d8a43fc3268ec100825c842c4823b00c607543c586a680c700dc022864d0d8a43fc760804100c601bc05c812f01b501be0db90ab01820a8cb908ced00aa08ecad9806f0032024416789cb027a1ba438640918b1244e409e80da80df012c0118463261202fc29c878b2a21018e01b80450d8a43fc3268ec10082162485580c12e4208ec025959f263e074401182d9019654c435395c70c8602441d240418d8a42ac022864d1d82030487f868900821b1447890ab008a193476080c1008a193476083530476012c16f87950b6601bc0fb40418d8a05c485580450c9a3b0406090ff0b1208ec01b80630026102402082a3041e3fbcb3a40638d8a08ec01b804b02ee032ca988a49026500de01c803700c6193436290ff1d8242ac05080c080c700dc01c804b00c64d3416f804b0139018e01b803900c642ac213804b24f20272031c04b05be00dc01c804b00c6027604e896880c700dc9c185dd231a305c0be873c806f018c01b9535026e061409c80a5071e3dc20c2c137014a018c01b9535263a015c1c78598826f015401b8039009625a4031801f006e00e4025809f010a10a49a684630c1604e41d6843f28fa592c19e406380aa00dc01c804b00c625a202ac04b05bd00de02582df21fe1b14326823b0072012c01b809f010e098c7868462806f43fc01c864d1d821b1401b80550f1642742c486e480ab43fc01b86c50b1200e43268ec10f16386c3724037a1fe119c01c864d1d825554362823b2a6a012c3ca97210b6607dc02a858909a600dc0a482512a150156333870c8097015405e8017009606ba02ac017026e00cc025818505a628d441283452ff6338402a84971e5a4204ad8878b055e185209bc6cb026d) (q (ReplayFast.packedGroup 6 0x1cac0094097832a220c0c1809703a205d46f74097832a220c04b8dee80e306549bf40358f6200d2034c22d065900d6028800900d2422445b90e9006a174c1d093dd00e101fe2d593d680df0ba4169406980d2084c028877103c600242bc848b013a012c03785d30742483c48b891922ee216c86188a700aa02fc05292a925424a743908673018a096c08a870d2d0e1bbc207807f2a46117208ac26906621174a91840e818b078c1ad82c10772290c0f840bf80960e8c12892192ca60d6a04ec125001215e42e98069006a422445c90c325160d84a8f825c80130024037c06900de0f74062820300a102560cb81a0801301a405f83f1001202542e8809d022a049204ec0950ba201a48558001260204541094095813a42ac1b890ab000201443b581e30bb2065443981670112026c034858b012a0e8c24583d9022e06a420780e5086213ac0908e8120ae410c1e9836708ba3fcc2ed82e3054a05c41144121874a176c0b9409d80d20e2c50187b100021cb4009cabb00a1002603480bf07e204842e8800900d20e2c052837d00a2280c18a83d90de607941d48a832065002605280b100d2122c094821f014a002400b81c71929002637983d9043e0654052815d038e057c04e8009002604442f5811f0b5e37bc0b9c4b70451027630682590139057e00a897b013905760bc81950be2162c28d81d502ba005400693172cc6029c11882f7051a525c15d82c9126a150a0aed5a304b21fe4888860c825342ac1b8412180d202fc0288115175a084a08ac0510f625bf400040bf817e060c2c5863b2df222dc8748069006a0e0c0ee84b3264d02fe46d88b922ee02fc000946900a102fe028803500d202fc1c187b1236e0fda05fc8db116e43a42ee90ab27ba236c45d88a7117245dc2bf85cd006a01a41b091cd0d42501a037c06f240e22e48bb80350b9a01a432981f480e3014467487b10a5501be08a80bf00e21744082858700de00042ec819f06e20f6437984cf034e3d74028924f10be47b423081570e42048412882a5002d048608286f302e5045605f806f000201c42e880690916067c11393990da60fc4230837107b21bcc86784cf00a209540bd91ed0e42293c3a687ae817f067c05280bf01d7089c05840bf833e01a403885d100de0414052839d064e062c78483710fe6045c3798319081e41242649042813b04a4149406f8f6201bc03480710ba2014419787711406067c1d083270f3501be03480710ba20144501832f0096094403783a10133483c48c8853191a0274942406f813201bc09c409980d201c42e8805114060cbc907891923ee52fc03885d100d201bc0828d430096094424581ad01a2032c011870b2c8101be03480710ba201443d8832f241e24648fb806e80e301c40cf81fb045602647b981850e12226c19f409980d201c4033819f03f608ac0c481dd0162029404c809f0b0a02fc0e2945e817f067c0fd822b016201a47b98099060e20d440880a502ba057c1c5824704a23d4204cc19f03f608ac7b9806900e2019c2bd83f1031207740758f91017e048402981fd100600cca9791770236176c04c828906224e3a075c4e100d201c403381dd07f6103c07580690bae13fc22e4071833e07ec115818903ba01a47568f73022a01c408e8a4915ae07f47f7880322ee4b0c0fa809907e217140ab82890a7d071606a85d708b90456034801703ba035422e85d701d707d43fb90e929860f2402840bf80d2138405f8261036e071205fc19f03f608ac75184e1006602c405281dd00d2127c05f840f09d603ac9d482d51dde3be40ef86cf06120fc477d88350622189c879840b1de902fe05f8493022a046a14bc1bd044d0a4627a802a851f09c40ad4285896a2672141c6f500210a0619e814d28f9095e068899c84430ebc2718442841f041c099417189820b4a0b1c721047e1bbc0288171075a06040b196912d2a14aa0c2c18503a6005c04f88bd1f2204847784207817a0a020c2c1d3040e083cac380b30d3a0d3c3438184841f081c0e98221066e083c01e8257133908861038647007a26741074207840e0084107c27b2681081e05984c10e0a4d020e9c0b101490616322934081633dcc0c280b105063d7a0c2cead01e309dc07880b1030a1bfc03a884305f104b652f837f2c7a1cc40f0871306be0dc203ac18501e209dc03a8705125e0b4c0198a5f0dfe02c41a282f705f2394c096855524c6029c0c9816f052e0ab40e9857112f60f6a078c0f1016240f2102c0bd1bdd03c60c2827701e102c60c285a71ee603040c2827701e23ab414c8f85040a02c2060c1850182081c2d381ac840f061413b961681830614060870705a5030613b818505c6199472680c1035b289409941859ee6107c070c2771c8e03840d6818504ee0b6405840e1835a3dcc13b830100ea0b9405e870d007a0e6c07041ad835a3dca102c343040e5d520c2c185068609dc10242078c16181c11041ad9ebe0a147c941859ee63e1414d8f92816306941768ef1034a0bbc03a8a551ee606b4756811d05320a7414780d1026602c47b78f4b030a3daa058c0b11f0a3e4c7cb8f510bc61994b6286412cae33b4414868b21e642120d6c5a71f260a6c1488f850b4e0bbc03a81ad1c323e5c23c85a51f2106b67a58e491c8e11e438641a592ce01420c2c6650c82595c43683270d16) (ReplayFast.packedGroup 6 0x5d2434a802a825b12fc326804502fe094411d812d0692096412a816b0e6504b613c8251008a19340bf834506a608ec134812d0dfe056c2b6827f01aa2ba412e80d3045904b613c8251008a263c25f83450c9a0d4c11d808f05ea0b642ba812d21a50a462c9927684f30114326817f04760354148834904f2023c17a837e84f3011413482d90c9a05fc11d87a30dfe1a7c13c828f06da0d7c398429184a205e412c81cf03aa065411642798b82011425f864d02fe0d141a9823b0d3e1e8c4ec96430efa44249388719069202543994263aed2310a12ec1d12cae075a12cd7692cae477a12ac0450c9a05fc0cb927102f20d440ea4211870e0842124c1830455088638c8248801300241104029801200a2129c00904f108be004822e816b002405a42478012196211cc0090c71084e004839e8423002431b4203801217f2100c0090b7907f6004852c83eb002429441f1801214ca0f7c0090929078e004844283bf002460541dd80122c220e2c009076106d600483ae836700245f2418180120e9a071c009072903260048c1280c700241c44049874a1c2c02440278302184c00f86830a7a279c319401f804e018ca2c834d003e0bd40c0401f804e018c1a6804b01ae035430385df0f62007c09480e3294a135c1ae80c90aea162c377870d0d061994a4b89e7014a0ea471540e38096035c0318607004e0d3493b83f90692038c885868303031bbc38640e3a4ee16cc2dc80630c26181c1d68027069a04ac4f795330e1a1a0c3318661071e06cc91e4063804e177c1a6804b003e038c1af9277110a018c1fc82cb0846193431f80cf058a04ac386968702fb0cd40b1c129021f08b47c840e3804e0d34071870d0dd20d3401380e30096035c06780d5021e007c167821509221ec41d6968702520144bc082150b06007c0be8391052a10747ef818103822f1a071c01f0c7a07dc37f80e3069a012c093c2c92c79038e00f863d03ee1bfc087868b0ce6012c06b80d50e42177c3d883ad004e0d3407182cf024e098c1a48713098a12442d88163036a089c0e28129178e06ec14b8211023d071615382d9040106d602580d7019e1b6c4c6838105ce10d43ad812b02ae23dc121834082c7002431e84d70d160eb4025816303020e0429680ed016e53f422281b3207d058e15382d901da0bda094c4eb0521043e1a6804b003e04a415d82d509ae043c07182cf04c624bc38982d901aa06041a685df004e0b540c1801f057607dc02580d70aea058c06780d5125e06d416f86c3045a074a0dac183014a035416c8491066609fc39995bf03a60a5c1494163af220ab4ba284c48253009c1a6804b003e1c3437482cf025259a449480a505ca00b2094c04b01ae033c1a680270e1a1ec400f812902560b9417582e9015600d40b3824d02c504a602580d701aa0d34013878b0bbe007c0a182d90252059c0c18575046a056c258856504fe170c39981ef03d208b40e84129801243941d68639044e3e140d28fdf24a206b2087c0270bbe0d34a728311275d03261138f90804f002401380a5021e1c84312839304d20e6c27f867d0eb6152447f89b70055009e00486250252177c013839b096e03240da89f5031106d606480270096035c385839b04d2007c0da854f023618220dac04b019e05dc04496408193002408787b1073609a4312872109c203220c0c0090c4a06040c441a1a63e14020c4c22729c5038600480e082ff060c2c5834882f7061c38582bc82e711142b8410f84d2002408780a50c4a19f4004839b09fe1c2c810830508864a1c86c8d9a821f0024312834d003e0d7c09485df004e3cdc57284b7003e1c2c327806304de1802013c04b05b2002409484e1069a012c3bf801f025609a401381730f622214028803d02f6094c1a480cf0c4a1c2c3818583021e05f41c89047208a40cc8259041209208e438783f5223105f600483b117ca0e542e392d526c253c41c4815707764c5c53d410f821e04aa0bdc009025600f4013826909c2012cbc280d50c4a0294004867d20420c141d8917317c905ce0048625004e0b2c390826909c21ec4064c0090b060e04064875d158623d460991a302bf563c028410f84ee0a8c157800281c3424c7c240c980120ec49838be480db089c7c240278012009c2c5812b075a0e6c38582270c72038408780a4804f009c25b93a4804f177c025815f019e12dc29f806d0e16009a036c01f02ee177c9f3812b04da5872013c0270256057c025801f0bbe4f9cb0e80cf096e14fc0bb80890f160324167870302f9009e28d815f0096007c2ef80cf096e14fc0bb805d004e451c3818a5505ed009e2ef812b02be007c13493e72c3a012c06784b70a7e05dc044805d057a0de473b87370f16011c2c182cb04ee1c843ae88fd0fc6009c16787550f4e05f2013c19f0a4613841a6804b0efe127c3288667004e4ee454e97ff1ec20c6c7cf40279d6601b40138f651f363dbc7d286311159009e0139029082240c20afc2cb0012177c9f386250c7204acb0e810f844e043a094d781003e04a20aec0730cfa3b7a094c35f064104561d18114824b15b40da815a8243598c865808b02b504560b3817e818b09441d1844f1d2a0afc16980bd156d027604f81d2806b164484d81a9011a0ed200dc2c71bdd003e00d800f1bdd004e08f810b1bdd002601a80010012)))) (q (q (ReplayFast.packedGroup 6 0x2674a97809f00360be2009c041024a009c040823d002600fc01a82e101ba05c428d899d051202dc729803705fe02940b3809f028237bc00c8079033a01b205bc03f006a004c0c380a505da009c01f82e1010209bc1368041004e02dc06580b9845a06b205bc125047a05840b8899d078603741698023093a02dc59e856d0ad6159405c816100a203b40d580bb0b5e054cb1996d3059e0eb400082472972066a05dc1ab00a2058428d81550b86544418e85c500020eb493682468173053429d91e501d902de0b880a1933a0b5201ac187047a0104092802701020294137826d02c2147c10280a1058e0b6c011870d055600d40a4814b016e2ba42ab85670aca063470e40b7a22a0ce40f983ac8143049411e816102e20bec05c89fd1bde04bc0d28935063a0a041d64035955e24d405b89ae8027061c11e8041024a009c04080a504de09b40b0803505da0b841ec82d301ba05c4355803f133a0f0c07b80cb00261c5410a401385da0b8401f812502e226741e180dd047a09bc0b0851f0be202ec00980a0842b08f413781610e3a1cf4009c2a9002503de01f899d004e020411e81610a3e17c40208def0046127412c81e9043e03dc10a853703e6170c0fb822e842b2674144931723ba0c74760822e81ef14ec39d85e6806b01040928027010208f413781610472085438b803f04da08f40118231262e03dc01a4215804e01040928081047a09bc0b08205042a08e41368221006a00fc118c23d0db6034c118423982160b1c17d4231847a1b046f78104806b08f40138171061e0b1c171803484430104092802704420aac55780431bbe267416381708443010438681250d9e00fc4ce421584da17c411e8125048a1c7c1d6855b0ade15aca758359157a010c154870d0c1a056c220899c840b0104013871d0e2a09141d6835905560aa480d905d1db241647e8905708b237fa0c3c23d0082049401380810776029413783a102d307844e741258c8a5ce205dc03f1bde02ec95c40a18a6a14dc557406981fa293c38d83228083028403482db008104767ba8eaf023a3bca06ec42d05a50286013870905a501b670d857080d30c64005813d007e0282005c4b7007e0374005806d004e01a4020899d0c9203f418983470a3611b411f84e107fe0e5c7f7813b0156099c170820d024a162c4e1935f263e061c0114125824a07d42e8837700021ec40644125824a5db445c888b2d4a149c07c85c9217504960e28063044a060206ec027007e01a4169400b80160372036c06d0086037606580a180d20102036c04300d201b4020c027096e0102036c04300d203dc01384b72d8a04ec1a3899d14be0374305964b00da59040e9406d83e651f41d640698c8a0a12022c649042a26743a0801e80830b4c01f8204804f011403483ad004e0104885864d047201b4881812520660c54028406d875a08e413b80e700024fcc1d6404580d2009c27c864d00d21674013806d0c9a01a48858045013e03544ce4097838a13a40f1408f8ae2170c3d6822080cb08b42f880d30b85009e05084b7014201a40208001075a1934022817f22160d4c11d8097049e1cb40478349247a019404480270e1a0dc42f787a7228e061c06a8e770385009e034910b01421934022808f069208ec1278097247a01940448041004e05fc1a9927d081206341b8837f0dfe0b6406a84b115d24584116816900f5023e034910b05aa01a488581670142093c01380970c9a01140bf804106a608ec0ad856504fe023c1b8837f0dd647941188ae8849f1b3c050409781421b3c034864d0082454c3a4920d148e58d403480a1004e025c326804502fe442c1a9824f281606348a3811f823e03520c6c5f1045a035204bc0692216026c04b818d0be208b2127c23b01aa033c39981a1262e08b20c6c0a100d2442c02283530476026c04b8c4f1a8e0634116423182a61cca092c2b1054609dc001412194b20142050c0a100d2442c3268045133a059c0208001075a05fc13b872d02420e4416a812504620a8c0014231a09623c40ea4125832a04941168318824301a40208001075a40d40e240a180d2442c3268045133a059c0208001075a09dc1c080e70e5a073c4788f8a8083007c020409780d20eb4326804522160ffc033809b02ce16744ce801f0002025c05097490afa172c45d929b114e488c27f81e2814307141bd8f84812f026c0b382b31f2204a4367968680e30e64182901480d30954034823b00b21934022899d0d8a05e404b804104a206541448345014207541a1824f086a16bc038837081430294362864d008a267414483532a6a55540e381210461025e0ca8097012101a612881d300b21b1412a81790c9a01144ce82890082094411d8069045a09e43398319051e056c2b592e9049e16b41318e7f014109e60008251014a09741cc82790ba2321c02842798afe0b3421b425d838a15fc969843684b304140658d430266021c011425584a2022c02c804104a202941b8816b020a0f6416c89b282d708ac058405980b2134412881d2825b0d541a59316811703ac0524059847604b402c808b051a0cb4192825105ba1ccc326804502fe0d141a9819307661c34333864d04760dfc3d383712d2649da02cc4bf0c9a01141a492710e42094409680d5014a011433e8583014e014c02c875911fa23fc44391d5250e) (q (ReplayFast.packedGroup 6 0x414202dc04704ee039c01f80d70976297c0678013008e01140188025095a12e402092b3045a16442f88057037e014cc068177148e05ea029d4fd00a5015e2f881d50ab60dc438181e526b9011e022803f006212ec52f8025095a12e406b80cf002602240118521008e014e03281e506e1011e022803f019e12ec06b8031004a12e40208a5f0112008c1d68001008e0abc396805313ea1d2419d4053950205343a484771f05011e140804718322a043a44047838227d43a44045807e00c41d6826901ae004c11380450236015c00a854f008e014c0c491410679011e11382af01c10116009822704d201043858158806309a40208013008a00c4385822702b100c601f8013008a089c06b802509760944194826904ee127c08d8057008e014c15a83710e061e5c030805b00623e9c7b28d691f4900c633c803080c33d647ad8d691e9100c60188233015e205c7b4840d1ecd014e38582b8808b00fc12880f50976297c01284b901ae01040098229074601141168053011206ec069814f0446040a029c03f074609440294045874600fc1288053007e033c06b80250976297c12880f5008a0e8c000805101121dac011883b0e4248c40fa40538e160afa022c5770db61db42a582e10ab20224ade4025803e09dc1948053004a016c1d1870b0089016e25d803f0082004c24f82271f3a1c0c030868f1f3d014e01f801f04a203d43bf82770976004c24f870b008a07f41d182271eb23d4c38185ff05ce0b847ad88d91dda37c47a44025807e09dc119881711be00fc3bf84bb093e17fc0124045897600fc00f8251024603a40208dd70b26193c0b24041807e0102016c02d0e16004c0ae8268805b09a401f804504ee035c00981b10e1600b2022c277008a00fc06b801305b209a40d8896e808b00fc06b801300a6029c13440439a0e029a01fc017113603d445e889b01e625ba009c39b002500e604e80168027035401c80170026008401f81d32682027a01fc24d002d00e6082801301aa012c1b886f31e16209c386403783060cb41994019814a0d2c096910902d5004e38280d50026005c09c80b2802709ec06a4011807e0104009870d0022009c0408019006e19bc59e80270022004c00c8081006e0d1413982770082049401c828b02fe274201cc0410026049400882770032184c0138081006e00e433682730cde185c2b880430046032c0518c4f0181010e0c9814902a204fc4e34039804e148428d880901b900de0208027119a00e438680370c2e049403c4037869a00da01cc0410e1a049433882710d9e267200cc04100261c340088277024a009c04080191bf223342cc8039064e05fc0e081b90086146c2af835701b1010e2b883b305fe562c4ce81092bdd00e609283a9064e0704a758161242e016ca97401980820494009870d002209dc3678055222a26741448039003217bc1b840398ad639340ad40198082004c38686cf0032049488a899d0512009c040823d02c2147c008857105fe261a00cc041024a44544ce8289004e020411e81610a3e004413b85690ade5e52009c01104ee01040928027010200fc0099535222a267428d8019007208f40b08043008a15a40a240458a3609dc1a290d280871c6c38980fd0e7a14dc1939271075100e616f830d004e02046f0870514be0b4c0b0837f058e00e42b880790e263b043ca40399bc215bc01c8095026900e613b860f006b0c9c00dc06b1da9006601f8041024a004c4ce82f4802700fc00882770082049401380130d160d24332866128b2146c06a8345025201cc07590171dba05fc0dc83b28027009c0b8805b007e0044020812501020c3414682df00260bd40b086cf01aa12c425f837f01d615d400c85f11bc20b8c05c40198ae2170c03c87131109004e28f82f502c10046013808100322444052801b00f6029402081250036004401f834905a900460528041024a006c01a8011001a0284188804506e10046009804100320bdc16382fd12220bdc01f87f904960044036810102c60c4201ac013014a009c040804100320bdc48882fd003600d415b82c70072010c047830d0b1600fc3fc824b002208ac05d81008087010c3fc824b0022040405b806d062202ee0948f90816f06f40a0408f858e477c01f806d849637bc0804039804e0104092801300320bdc48882fd014a006c163800d0072028400a85db23ba48f42ac84cf0e9e046406a4039802a07cc0a683ad0742091201ac0392a860ad4513843f0a76031a00dc013003224440208125004e020438680ab00720154367899d05fe0dc40f0867102d1006600d80130082009c0528019016e006401f80270156010409280a0803301b400c851b007217c40208125004e02040b8805b23620b1c2c8808f056a00d4a4b958b02c21b0c389871b0e79023e020808d8d9e1c32036c0390be20104092802701020374aa18349222a08fc163870d0abe0a2c17f808d097a12bc1a68591004607a4047401b80260104092801b00da00e4aa18363222901b601380dd05ce0104055811f2c6d006e0098041004e029400d806d016f05c4173811e80db009c00d80410156049401f80a0803701040928027010200640b884c109620b9c38684db056a006c01ac52f0a622aba00dc31100b600e428d80ed01aa17bc0f08d070e66046c0c9949702e5006601c8041024a) (ReplayFast.packedGroup 6 0x22dc44684ef0b9212340188cf90956039436c86ab026627ec3864035838a002401a81ef0012041c00f83ab1a8600cc043849a807f483c0284035802a3e42018c5ed241100862728f90803f00241cb820e802b000c00f400980a2002409c80168013005437f8008802b04e400a401f836a13940f14015803e04f400a80ab0df6076200fc13d0272009c14a401ba7ba018a00ac011052900260088009057604e418c82d5124a0bd43398345002e1c1452f812f002a39fc0b0812305920dfc1218e7105f20bec35483bb0b7e099c05282112f2a15cc0c1824904ca1d7c47a88fd1202468c41189d30542097c0f64015800604e400b800906320b54382812f019606dc00f80d114be029433983450a3e186424e801506261c7418e8211004609fc1998037006215cc1448249064e099c00d81fd0ebe23d48b7836e8037000c00085e104ba170c105832a802b186409c801700120c6416a82f50e0a04bc00f80d114be02943398021002a006c169803502de03f4742803f00f900d6052822b016a2ae401a40218006005c065802304fe0ccc01b8289016a5c141e887210b261d6c00088f711ce271200dc13905aa04bc02680a5002a3a1402782f8801304e40c88139002e032c068812f0ce6007c52f8009002a006c010821f12ca02940978139007e03b4916403f800659fc4748a2a8043000c2c1822b0b2206a41dd83d9034e1d7c47a88ff234647544e997ef0a2e032200dc01514be007c09c801b045616440d482e1053e3a1200dc665002a05bc0c9801b0d16094449988730556068c490401b8cca1a1c13a400994be04e400b80cb01a204bc00f8023007e0024136868b0c16096c31e9521008205b2004c139025e005c06880cb14be00fc09e82830b06007c1a28a2f0012006c34582510102000c003822b0ce61bfc1bf82fd1eba0eec32592b90ebe171447a88ff234647544e980208037005c305825b0d0e18f40b640098006005c4b280a50d16182c12d863d0082405c00d8399001101060de8a188063357c018403f8dde198c332866105f2000c0368023006328bc54395bd0d8608aa00fc051003e0eb400c8025021a080a012c9b5038900661d687b1000252e400c40218bee032200fc21f00a20eb400f80010f62000c0108213036a038c0f381c48043000c1c896912fde03241df852a803f52e439681c52d2a174200cc19b0389001e1c3838d0301000e00383710de6000a009c103038e02aa001c0190006023400f80030042006411a80310026071c0b380a5004a09aa018c01f0006008400c82350026059c07880a48027009400982271ee5009600180210032007c11a8013060202940b382270309007e01080190006106400f80130606071427a974711724654028801f00260c0c0e285cb00061dac00b878700660b441039008803f001c0004019804a007c19380250032071c00f807501490066003837100320f640018705002e00c4003837114be1bfc00f80a500263b7403982f505760dfc093816880631c1452f80190dfe001c1b880130be60f6409482f505760dfc0b4963d002e0b22016c18110aa02a2012c007000219cc009801f014a01c40e285cb0afe009496985f4804b071400c801309da17cc0f1401f8032004c16a801f0be604a200fc013004a089c16a858300a219cc00f82d50b06001c00080510ce652e4a9e83ad1176229c016984f000207c4b04402d8b16211a012c2d500a2160c339800300263e4427a801f85e6071200cc0070002000c009810f045a02c405282d509ea07d2003c04b00060d34067801f01ae03a400980070e1a5a1c37486ef0b260a440fb836507f204c40be82c4800f00640258003069a1ec400f83450bbe03a4009802500b2094416c80070116050c1fc8767014a42ac0a38291060a00a432f82f5012e07140d980e300a20eec2e394f0804b012c001834d01ae0d142ef80130246009437786830cc2199417a9459002202940398129098a03ac76e90170b6e00b2012c34d01d2007c001803e8033012c001834d003e035c1a280e9004a00640918031007f0a4414381f68063000c00986830cc2199417a9459014a01cc09480eb1dba399480b802d839a010a00cc0250f62012c001834d019e007c06b83450bbe03a402c825105b2001c0a184c5028e01fc37f85930032197c332802301da044417c40258f62012c001834d019e007c06b80e900261c3401282510256012c12881ff00de0bac16183a30d82089c225402580060d34386804b01d2007c00980a52d0e1ba4377829103ee0fe412d8131058a0b9409486768007000c01680a4800700fc012800104ee12ec06b80cf0026297c01883ad008a011c029805700c2292402081a10e92016c011800329ad016e1d68277002a017418f80db1e6d010601f80d70976297c0678013004a000401883ad00a60114023805700c212e4020805b263e603402f817680c340d40fa405faf0617c452489fd00be266c523860080b7004c01f80cf01ae009427f84bb14be00c40238053075a0004396827729fa1d240e181190db6000e38582ed0005015e1d68001039e2a043a4872d091d014e0238045006212ec01f8a5f09fe009425684b901ae033c0208013045a17c42c8805b00c20afc15b92b300ae06fc029846913366032030c3ad037a27d43a48f3706e21c0c19081e50ea2))) (q (ReplayFast.packedGroup 6 0x526c007857f00160f140038303060a0294006c251075a5a44028400b800615fc00380052fde13ccbb088b9111646540058011060a0294128800d0759004600283a10021003e00789aa8023000c003800507d221bcacc91d52ec25fba007c7210afe000c003800507425b040008055110a0d6c05e8def006602ac17082e3023a08b46508226801b037c028400b80965004000400985aa0452002c7b1000200140fa8437116e230c874887100a25ef400d4005800a0064028400580060f64003800f0de60024002856f032a06643d780eb044e1de43bd80a5219e0864868807b034a002c171803307c1002600183d9022e001c00786f30b8207ac0f487af0ab615ac3a88753001600442d18def006600f401d8049010201a4386863d02c100160018007001e0f64261800d000a0022006c1750185002600186f30022001c3d8811707b2085c261800d043a0024a97800307b2045c003800f0de607541d18013074a01242b58271139d004e00180a507b2045c003800f0de6004c11a892505ea273a009c12921ed003600181c9037e060c2c5801702520e9406282d71db90026001810b000e002c12d800914a637bc0e5800d2b45002e00180048013000c30580070262096c69a8def05c608dc00680130c7a0102003c003002a001c005806700121ec400081f510aa172c293801d026e00b200ec32d013613bcb9680a48013001c1ec800300160024a97803326060832005c0090016007416a81d2803b005c0058009070a009c0588f731d5a3e4c7a8915124a9002e00b801f003a0084013800b0155008600f80091f1d00760048f8f000618fc12b400b8012002c00e82f10265007e00483ff003e19cc0ac401f8012007c7c8870b1f25007e00484531d590076001812504ad001e001801f002a001c0648561003a0394084802b2412224448d815e803f007c049801701a1007e0018015000e032400f85d1078e167c00e80e501f60404011802103ba05acb9e80a52a5e248c40582d5123e0e143ce86d90021008600180070ac20054004832d0306064c98f938b0122077c1d681570b9e532a00fc105003b001c0648003000e005400485610b3e0074100801f00561234028920f122e246448d891f109e47dc429889110e200842708319270a33e436c86dd005e00d40418030806b000c00a800900a2483c48b8919109e47dc42980210632246c44885610b3e007c015848d09c24e1467c86d90dba00bc48f88710ee2080400b80d10022032c4c685af03b6548c4c581df075a08a4018c97f07c500be001831909c2216c00480510ee200542cf801f005608042b0802f002e034400880cb131a16bc0ed952306e6077c1d6822903ba25fc0c5858506ea553c9608e6e805f167c033808303ba25fc2414021800600242cf801f0ac200840178f908043002409980330072096200fc009072e011200ec0070ba2005400480b1014a007401583970266019c04d859b03b9007600480b1014a008421885830aa5001e001801f000e007413e97ef001202c4052802109d254ec45b91a3007d00860048319013e04ca00fc1050006001c00a96a50a4d00760848003072e001c26a8015001204cc01980670162029404d808507be007c00e8526803f4b3418b40078012001c1cb801f026602c47c880a509de027a00fc109000f007c00385c9002a03e4210802101ca4eb445b811280432574010401f800e17240828051003e10849178020803f00240828d43072e007c37a8033242e44aa010c319001202740994007806200d4272848d0b9200540048021063204ecb7c8431116e22e4446888b099a42ec2558403080a1a3c0038037015200b4077804e806f468c112815f0a55001e0fd848d0b9213940048015006a00c4072802106325be445c888b09561aac52f88b710b215f409d8051077a005c06880cb131a076c02b8001110a1c840039480806313940048031008d00d627285c9006a039401883190bf200c427285c9116e22e4446888b268642ec21783ff006d00d6272848d0b92005400480350afa5be40188431116e22e445d8859111a222c45384cd008642ec25583f508021aac09d8053009a06548df821b00a2076c1dd805700025c5c44240578ed64da41db8de30c0a395a029c009006a010c00a84e52df222dc45c888b0b9242ec24684ab027610c444684cd0d1e10142018031033e03bc42a804f801202c4000804b0d66237446f87d5107201dc1858eaa809b000c3558a5f002a00240d7852b17160da498f858b01a2032c011819703ae07441bc8179075a14143af87270eb9010e2be8042806b002418c83ca802b000c00481b5038a17942e48035033e01340f18015091a013c031805301c6041402880cd007e0e843b881db122e151ca784053806a002402780ff00c5013e00181b5009a078c0e280150012063c2bf96251f2222dc18c8e17191501360018397006a07140da800901623e4405284ef01360b540fc8240806b000c0da81c50b9200240c089f9117647dc9c38067006a0e5c0848132806b00d40e2818100c6002400a8225008f0c647c84035800607140c08581036a002401a84e1072e0c6445881e3116e1234218888d2346133436c803f0412038a01ac003038a06042c081ef036a002401a804303c6041c022c01f1a8600cc1414043adf222ec42788b91116) (q (ReplayFast.packedGroup 2 0x12c003835b00a20b1c01283c11bde0eb4933803301320772004c0030016158400280c90096001c1138051004a1dc41e089d3075a245c48f90ab10b6222c86188710052077cb5485cf014a02fc00485a104c21004254400f8efe00141b8400b870e000c0038005001623d447f91a323aa5d84056400b8afe) (ReplayFast.packedGroup 1 0xc00081b5000a038c00381c50b920482003c0030002094c0034001801e000400480b1014a002c00280c90096003400180090162029400580050192)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40940 : (runProg 6 (evenMask 217) (s40940,get4 s40940 0) p40940).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H1_R1_H3_R1_H4_R1_H1_R1_H3_R1.H2 := by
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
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
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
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
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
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
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1120 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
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
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1366 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1386 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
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
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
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
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1744 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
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
  have Z1776 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1838 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1957 := (m.upC 37 0 [39, 45, 53] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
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
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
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
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2058 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2073 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 0 [42, 44, 32] (by decide))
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
  have Z2193 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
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
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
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
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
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
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4061 := (m.poolC true [11, 21] [16] 0 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4077 := (m.poolC true [11, 28] [16] 0 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4101 := (m.poolC true [11, 47] [16] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 47] [32] 0 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4121 := (m.poolC true [13, 14] [16] 0 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4137 := (m.poolC true [13, 25] [16] 0 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4145 := (m.poolC true [13, 28] [16] 0 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4159 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4278 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4293 := (m.poolC true [19, 47] [16] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4295 := (m.poolC true [19, 47] [32] 0 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4325 := (m.poolC true [21, 28] [16] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4361 := (m.poolC true [21, 61] [16] 0 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4438 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4445 := (m.poolC true [25, 41] [16] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4545 := (m.poolC true [28, 61] [16] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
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
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 47] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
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
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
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
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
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
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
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
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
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
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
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
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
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
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [38, 47, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [40, 46] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 20] [46] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5993 := (m.poolC false [3, 29] [40] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 57] [46] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 51] [46] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6245 := (m.poolC false [15, 23] [40] 0 0 (by decide))
  have Z6253 := (m.poolC false [15, 27] [40] 0 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6257 := (m.poolC false [15, 29] [40] 0 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6260 := (m.poolC false [15, 29] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6266 := (m.poolC false [15, 33] [40] 1 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6432 := (m.poolC false [20, 51] [46] 0 1 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6459 := (m.poolC false [23, 29] [46] 0 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6461 := (m.poolC false [23, 30] [40] 0 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6533 := (m.poolC false [27, 29] [40] 0 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6545 := (m.poolC false [27, 39] [40] 0 0 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6571 := (m.poolC false [29, 30] [46] 0 0 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6684 := (m.poolC false [51, 57] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 15, 33] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 27, 39] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 29, 57] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [15, 29, 30] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  intro h16 h27 h30 h60 h64 h70 h78 h87 h88 h91 h93 h94 h112 h120 h124 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := posOk (f:=f) (i:=70) ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mpr h70)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := (R u70 Z247 70)
  have u23 := (R u87 Z1148 87)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have u59 := (R u60 (R u43 (R u27 Z3009 27) 43) 60)
  have good : Claims4 f s40940 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3460,(R (R Z7579 u30 30) u94 94),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4464,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨Z1742,(R Z5171 u78 78),Z1742,Z1742⟩,⟨(R u49 Z2495 49),Z6162,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z167,Z3649,Z167,Z167⟩,⟨Z994,(R (R Z4757 u78 78) u93 93),Z994,Z994⟩,⟨Z1885,Z5312,Z1885,Z1885⟩,⟨(R u120 Z2660 120),(R (R Z6577 u30 30) u94 94),(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R u87 Z332 87),Z3864,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1213,(R Z4912 u78 78),Z1213,Z1213⟩,⟨Z2079,(R Z5483 u112 112),Z2079,Z2079⟩,⟨(R u120 Z2872 120),(R (R Z7073 u30 30) u94 94),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4156 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u60 (R u27 Z1417 27) 60),(R (R Z5062 u78 78) u93 93),(R u60 (R u27 Z1417 27) 60),(R u60 (R u27 Z1417 27) 60)⟩,⟨(R u43 Z2249 43),(R (R Z5745 u93 93) u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R Z3179 u64 64),(R (R (R Z7344 u16 16) u30 30) u94 94),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R (R (R Z7655 u30 30) u88 88) u94 94),(R u65 Z32 65)⟩,⟨Z809,(R Z4547 u93 93),Z809,Z809⟩,⟨Z1775,Z5201,Z1775,Z1775⟩,⟨(R u113 Z2520 113),(R Z6266 u16 16),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z187,Z3715,Z187,Z187⟩,⟨Z1011,Z4789,Z1011,Z1011⟩,⟨Z1946,(R Z5365 u93 93),Z1946,Z1946⟩,⟨(R u113 Z2719 113),Z6696,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z363,(R Z3979 u78 78),Z363,Z363⟩,⟨(R (R Z1302 u91 91) u93 93),Z4939,(R (R Z1302 u91 91) u93 93),(R (R Z1302 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5607 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2946,(R Z7180 u16 16),Z2946,Z2946⟩⟩,⟨⟨Z573,Z4213,Z573,Z573⟩,⟨Z1451,(R Z5082 u78 78),Z1451,Z1451⟩,⟨(R u45 Z2310 45),Z5773,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u128 Z3238 128),(R Z7383 u16 16),(R u128 Z3238 128),(R u128 Z3238 128)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3559,(R (R Z7734 u30 30) u94 94),(R u65 Z69 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4582,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u107 Z1828 107),Z5241,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),(R (R Z6368 u30 30) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3763,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1042,Z4837,Z1042,Z1042⟩,⟨(R u70 Z1988 70),(R Z5392 u112 112),(R u70 Z1988 70),(R u70 Z1988 70)⟩,⟨Z2769,(R Z6794 u88 88),Z2769,Z2769⟩⟩,⟨⟨(R Z404 u88 88),Z4061,(R Z404 u88 88),(R Z404 u88 88)⟩,⟨(R Z1333 u30 30),Z4985,(R Z1333 u30 30),(R Z1333 u30 30)⟩,⟨Z2204,Z5632,Z2204,Z2204⟩,⟨Z2991,(R (R Z7258 u30 30) u94 94),Z2991,Z2991⟩⟩,⟨⟨Z605,Z4274,Z605,Z605⟩,⟨Z1576,(R Z5118 u78 78),Z1576,Z1576⟩,⟨(R u109 Z2327 109),(R Z5830 u112 112),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3321,Z7434,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3596,(R (R Z7776 u30 30) u94 94),(R u65 Z128 65)⟩,⟨Z932,(R Z4704 u112 112),Z932,Z932⟩,⟨Z1862,(R Z5272 u112 112),Z1862,Z1862⟩,⟨(R u113 Z2603 113),(R Z6464 u88 88),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R (R u70 Z298 70) u78 78),Z3818,(R (R u70 Z298 70) u78 78),(R (R u70 Z298 70) u78 78)⟩,⟨(R u87 Z1185 87),(R Z4871 u112 112),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z2049,(R Z5454 u93 93),Z2049,Z2049⟩,⟨(R (R Z2810 u23 23) u56 56),(R (R Z6852 u30 30) u94 94),(R (R Z2810 u23 23) u56 56),(R (R Z2810 u23 23) u56 56)⟩⟩,⟨⟨Z472,(R Z4121 u78 78),Z472,Z472⟩,⟨(R Z1359 u94 94),Z5019,(R Z1359 u94 94),(R Z1359 u94 94)⟩,⟨(R u107 Z2233 107),(R Z5719 u93 93),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R (R u60 Z3078 60) u64 64),(R Z7313 u16 16),(R (R u60 Z3078 60) u64 64),(R (R u60 Z3078 60) u64 64)⟩⟩,⟨⟨(R u45 Z627 45),Z4362,(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5149 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5984 u88 88),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3390,(R (R Z7492 u30 30) u94 94),Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3465,(R (R Z7599 u30 30) u94 94),(R u65 Z19 65)⟩,⟨Z752,(R Z4514 u93 93),Z752,Z752⟩,⟨Z1749,(R Z5177 u78 78),Z1749,Z1749⟩,⟨(R u113 Z2507 113),Z6216,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z175,Z3671,Z175,Z175⟩,⟨Z998,(R Z4761 u78 78),Z998,Z998⟩,⟨Z1889,Z5319,Z1889,Z1889⟩,⟨(R u120 Z2673 120),(R (R Z6584 u30 30) u94 94),(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u87 Z336 87),Z3874,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R (R Z4916 u78 78) u112 112),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R u120 Z2087 120),Z5497,(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u128 (R u120 Z2880 120) 128),(R (R Z7128 u30 30) u94 94),(R u128 (R u120 Z2880 120) 128),(R u128 (R u120 Z2880 120) 128)⟩⟩,⟨⟨(R u43 Z519 43),(R Z4164 u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u27 Z1421 27),(R Z5066 u78 78),(R u27 Z1421 27),(R u27 Z1421 27)⟩,⟨(R u107 Z2270 107),Z5754,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R (R Z3184 u30 30) u64 64),(R Z7359 u16 16),(R (R Z3184 u30 30) u64 64),(R (R Z3184 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3521,(R Z7668 u88 88),(R u1 Z38 1)⟩,⟨(R (R Z825 u78 78) u112 112),(R Z4551 u93 93),(R (R Z825 u78 78) u112 112),(R (R Z825 u78 78) u112 112)⟩,⟨Z1780,Z5209,Z1780,Z1780⟩,⟨(R u49 Z2524 49),(R Z6278 u16 16),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z191,Z3722,Z191,Z191⟩,⟨Z1023,Z4797,Z1023,Z1023⟩,⟨(R Z1965 u6 6),(R Z5371 u93 93),(R Z1965 u6 6),(R Z1965 u6 6)⟩,⟨Z2731,(R Z6764 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R (R Z377 u6 6) u16 16),(R Z4005 u93 93),(R (R Z377 u6 6) u16 16),(R (R Z377 u6 6) u16 16)⟩,⟨Z1307,Z4953,Z1307,Z1307⟩,⟨Z2177,Z5611,Z2177,Z2177⟩,⟨(R u60 Z2957 60),Z7192,(R u60 Z2957 60),(R u60 Z2957 60)⟩⟩,⟨⟨(R Z588 u16 16),Z4224,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨(R (R Z1461 u91 91) u124 124),(R Z5089 u78 78),(R (R Z1461 u91 91) u124 124),(R (R Z1461 u91 91) u124 124)⟩,⟨(R u109 Z2314 109),(R Z5781 u112 112),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u128 Z3244 128),(R Z7399 u88 88),(R u128 Z3244 128),(R u128 Z3244 128)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3566,(R (R Z7738 u30 30) u94 94),(R u1 Z89 1)⟩,⟨Z905,Z4596,Z905,Z905⟩,⟨Z1838,(R Z5258 u93 93),Z1838,Z1838⟩,⟨(R u113 Z2556 113),(R (R Z6414 u30 30) u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3769,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1072 87),(R Z4852 u93 93),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z2006,(R Z5403 u112 112),Z2006,Z2006⟩,⟨(R u120 Z2773 120),(R (R Z6809 u30 30) u94 94),(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4072,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1341,(R Z5002 u93 93),Z1341,Z1341⟩,⟨(R u43 Z2212 43),Z5642,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2995 u124 124),(R Z7293 u16 16),(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z609,(R Z4294 u112 112),Z609,Z609⟩,⟨(R u27 Z1584 27),(R (R Z5122 u78 78) u112 112),(R u27 Z1584 27),(R u27 Z1584 27)⟩,⟨(R u45 Z2331 45),(R Z5845 u112 112),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3325,Z7445,Z3325,Z3325⟩⟩⟩,⟨⟨⟨Z146,Z3615,(R (R Z7782 u30 30) u94 94),Z146⟩,⟨(R u27 Z945 27),(R Z4733 u78 78),(R u27 Z945 27),(R u27 Z945 27)⟩,⟨Z1869,(R Z5280 u112 112),Z1869,Z1869⟩,⟨(R u113 Z2613 113),(R (R Z6498 u30 30) u94 94),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z304,Z3825,Z304,Z304⟩,⟨(R u87 Z1189 87),(R Z4889 u112 112),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2054,(R Z5462 u93 93),Z2054,Z2054⟩,⟨(R u120 (R u87 Z2817 87) 120),Z6867,(R u120 (R u87 Z2817 87) 120),(R u120 (R u87 Z2817 87) 120)⟩⟩,⟨⟨Z480,(R Z4130 u78 78),Z480,Z480⟩,⟨(R u27 Z1366 27),Z5034,(R u27 Z1366 27),(R u27 Z1366 27)⟩,⟨(R u107 Z2237 107),(R Z5725 u93 93),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u45 Z3113 45),(R Z7317 u16 16),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4426 u93 93),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R (R Z1650 u16 16) u64 64),(R Z5155 u78 78),(R (R Z1650 u16 16) u64 64),(R (R Z1650 u16 16) u64 64)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6000,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3415,(R Z7507 u88 88),Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3491,(R (R Z7603 u30 30) u94 94),(R u65 Z23 65)⟩,⟨Z758,(R Z4524 u93 93),Z758,Z758⟩,⟨Z1756,(R (R Z5185 u78 78) u112 112),Z1756,Z1756⟩,⟨(R u113 Z2511 113),(R (R Z6245 u16 16) u88 88),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z179,Z3684,Z179,Z179⟩,⟨Z1002,(R Z4767 u78 78),Z1002,Z1002⟩,⟨(R u45 Z1899 45),(R Z5341 u93 93),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2688 49),(R (R Z6594 u30 30) u94 94),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3879,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1227 u56 56),Z4924,(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R Z2097 u112 112),Z5508,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R Z2916 u59 59),(R (R Z7139 u30 30) u94 94),(R Z2916 u59 59),(R Z2916 u59 59)⟩⟩,⟨⟨(R u43 (R u27 Z532 27) 43),(R (R Z4172 u78 78) u112 112),(R u43 (R u27 Z532 27) 43),(R u43 (R u27 Z532 27) 43)⟩,⟨(R u60 Z1426 60),(R Z5072 u78 78),(R u60 Z1426 60),(R u60 Z1426 60)⟩,⟨(R u45 Z2298 45),Z5760,(R u45 Z2298 45),(R u45 Z2298 45)⟩,⟨(R u128 Z3196 128),(R (R (R Z7364 u16 16) u30 30) u94 94),(R u128 Z3196 128),(R u128 Z3196 128)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3545,(R Z7679 u88 88),(R u1 Z45 1)⟩,⟨(R (R Z829 u78 78) u112 112),Z4560,(R (R Z829 u78 78) u112 112),(R (R Z829 u78 78) u112 112)⟩,⟨(R u43 Z1789 43),(R Z5217 u112 112),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2528 49),(R (R Z6314 u30 30) u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3738,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1030,Z4807,Z1030,Z1030⟩,⟨(R u70 Z1976 70),Z5376,(R u70 Z1976 70),(R u70 Z1976 70)⟩,⟨(R Z2755 u56 56),(R Z6773 u16 16),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨(R u70 Z383 70),Z4026,(R u70 Z383 70),(R u70 Z383 70)⟩,⟨Z1315,(R Z4961 u112 112),Z1315,Z1315⟩,⟨Z2196,Z5618,Z2196,Z2196⟩,⟨(R u60 Z2962 60),(R (R Z7218 u30 30) u94 94),(R u60 Z2962 60),(R u60 Z2962 60)⟩⟩,⟨⟨Z592,(R Z4234 u112 112),Z592,Z592⟩,⟨(R Z1465 u124 124),(R Z5094 u78 78),(R Z1465 u124 124),(R Z1465 u124 124)⟩,⟨(R u109 Z2319 109),Z5801,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R u128 (R u120 Z3292 120) 128),Z7406,(R u128 (R u120 Z3292 120) 128),(R u128 (R u120 Z3292 120) 128)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z3574,Z7754,(R u1 Z101 1)⟩,⟨Z920,(R Z4632 u112 112),Z920,Z920⟩,⟨Z1849,(R Z5262 u93 93),Z1849,Z1849⟩,⟨Z2575,Z6432,Z2575,Z2575⟩⟩,⟨⟨(R u70 Z285 70),Z3793,(R u70 Z285 70),(R u70 Z285 70)⟩,⟨Z1099,(R Z4858 u93 93),Z1099,Z1099⟩,⟨Z2020,(R Z5432 u93 93),Z2020,Z2020⟩,⟨Z2778,(R Z6825 u88 88),Z2778,Z2778⟩⟩,⟨⟨(R u65 Z446 65),(R Z4080 u93 93),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1348,(R Z5006 u93 93),Z1348,Z1348⟩,⟨(R u43 Z2223 43),(R Z5708 u93 93),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3037 107),(R (R (R Z7298 u16 16) u30 30) u94 94),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z613,(R Z4325 u93 93),Z613,Z613⟩,⟨(R Z1596 u23 23),(R (R Z5139 u78 78) u93 93),(R Z1596 u23 23),(R Z1596 u23 23)⟩,⟨(R u45 Z2335 45),Z5862,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3351,(R (R Z7453 u30 30) u94 94),Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z159,Z3619,(R (R Z7787 u30 30) u94 94),Z159⟩,⟨Z972,Z4741,Z972,Z972⟩,⟨Z1877,Z5290,Z1877,Z1877⟩,⟨Z2626,Z6540,Z2626,Z2626⟩⟩,⟨⟨(R Z321 u23 23),Z3849,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1193 87),(R Z4897 u112 112),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2062,Z5466,Z2062,Z2062⟩,⟨(R u120 Z2821 120),(R (R (R Z7059 u16 16) u30 30) u94 94),(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨Z489,(R Z4139 u78 78),Z489,Z489⟩,⟨(R (R u27 Z1383 27) u59 59),Z5045,(R (R u27 Z1383 27) u59 59),(R (R u27 Z1383 27) u59 59)⟩,⟨(R u107 Z2241 107),(R Z5731 u93 93),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),(R (R Z7333 u16 16) u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R (R Z693 u6 6) u16 16),Z4438,(R (R Z693 u6 6) u16 16),(R (R Z693 u6 6) u16 16)⟩,⟨(R u128 Z1670 128),(R Z5159 u78 78),(R u128 Z1670 128),(R u128 Z1670 128)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z6024,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3434,(R (R Z7532 u30 30) u94 94),Z3434,Z3434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3498,(R Z7647 u88 88),(R u65 Z28 65)⟩,⟨Z774,(R (R Z4534 u93 93) u112 112),Z774,Z774⟩,⟨Z1771,Z5195,Z1771,Z1771⟩,⟨(R u113 Z2515 113),(R (R (R Z6258 u16 16) u30 30) u94 94),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z183,Z3707,Z183,Z183⟩,⟨Z1006,Z4778,Z1006,Z1006⟩,⟨(R u109 Z1930 109),(R Z5347 u112 112),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),Z6646,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z3883,Z348,Z348⟩,⟨(R u27 Z1267 27),(R Z4932 u112 112),(R u27 Z1267 27),(R u27 Z1267 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z5601 u93 93),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R u113 Z2930 113),(R (R Z7143 u30 30) u94 94),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4188 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u60 Z1431 60),(R Z5078 u78 78),(R u60 Z1431 60),(R u60 Z1431 60)⟩,⟨(R u45 Z2306 45),Z5766,(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R Z3232 u59 59) u64 64),(R (R (R Z7368 u16 16) u30 30) u94 94),(R (R Z3232 u59 59) u64 64),(R (R Z3232 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3551,(R (R Z7699 u30 30) u94 94),(R u65 Z65 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4569 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R u107 Z1815 107),Z5237,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),(R Z6356 u88 88),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u70 (R u65 Z221 65) 70),Z3759,(R u70 (R u65 Z221 65) 70),(R u70 (R u65 Z221 65) 70)⟩,⟨(R Z1037 u88 88),(R Z4827 u93 93),(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨(R u70 Z1984 70),Z5382,(R u70 Z1984 70),(R u70 Z1984 70)⟩,⟨(R Z2760 u56 56),(R Z6781 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R u70 Z390 70),(R Z4032 u112 112),(R u70 Z390 70),(R u70 Z390 70)⟩,⟨Z1322,Z4981,Z1322,Z1322⟩,⟨Z2200,Z5624,Z2200,Z2200⟩,⟨Z2979,Z7246,Z2979,Z2979⟩⟩,⟨⟨Z599,Z4252,Z599,Z599⟩,⟨Z1492,(R Z5100 u78 78),Z1492,Z1492⟩,⟨(R u109 Z2323 109),Z5816,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u128 (R (R Z3313 u112 112) u124 124) 128),(R Z7427 u88 88),(R u128 (R (R Z3313 u112 112) u124 124) 128),(R u128 (R (R Z3313 u112 112) u124 124) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3589,(R (R Z7771 u30 30) u94 94),(R u65 Z118 65)⟩,⟨Z926,Z4672,Z926,Z926⟩,⟨Z1856,Z5268,Z1856,Z1856⟩,⟨(R u49 Z2587 49),(R (R (R Z6458 u30 30) u88 88) u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨(R (R u70 Z294 70) u78 78),Z3810,(R (R u70 Z294 70) u78 78),(R (R u70 Z294 70) u78 78)⟩,⟨(R u70 Z1127 70),(R Z4863 u112 112),(R u70 Z1127 70),(R u70 Z1127 70)⟩,⟨Z2044,Z5437,Z2044,Z2044⟩,⟨Z2787,(R (R Z6848 u30 30) u94 94),Z2787,Z2787⟩⟩,⟨⟨Z460,(R Z4101 u112 112),Z460,Z460⟩,⟨(R Z1355 u94 94),Z5012,(R Z1355 u94 94),(R Z1355 u94 94)⟩,⟨(R u107 Z2228 107),(R (R Z5712 u93 93) u112 112),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R (R u60 (R Z3073 u59 59) 60) u64 64),(R Z7303 u16 16),(R (R u60 (R Z3073 u59 59) 60) u64 64),(R (R u60 (R Z3073 u59 59) 60) u64 64)⟩⟩,⟨⟨Z617,Z4331,Z617,Z617⟩,⟨(R u87 Z1618 87),(R (R (R Z5143 u78 78) u93 93) u112 112),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 Z2339 45),(R Z5968 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨Z3359,(R (R Z7457 u30 30) u94 94),Z3359,Z3359⟩⟩⟩,⟨⟨⟨Z163,Z3635,Z163,Z163⟩,⟨Z990,(R Z4751 u78 78),Z990,Z990⟩,⟨Z1881,Z5301,Z1881,Z1881⟩,⟨(R u60 Z2642 60),(R (R Z6571 u30 30) u94 94),(R u60 Z2642 60),(R u60 Z2642 60)⟩⟩,⟨⟨Z328,Z3860,Z328,Z328⟩,⟨(R (R u87 Z1197 87) u88 88),(R Z4906 u78 78),(R (R u87 Z1197 87) u88 88),(R (R u87 Z1197 87) u88 88)⟩,⟨(R Z2073 u56 56),Z5472,(R Z2073 u56 56),(R Z2073 u56 56)⟩,⟨(R u120 Z2867 120),(R Z7063 u16 16),(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z501,(R (R Z4147 u78 78) u93 93),Z501,Z501⟩,⟨Z1413,Z5056,Z1413,Z1413⟩,⟨(R u60 (R u43 Z2245 43) 60),(R Z5737 u93 93),(R u60 (R u43 Z2245 43) 60),(R u60 (R u43 Z2245 43) 60)⟩,⟨(R u109 Z3143 109),(R (R Z7337 u16 16) u88 88),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R (R (R Z697 u6 6) u16 16) u30 30),Z4447,(R (R (R Z697 u6 6) u16 16) u30 30),(R (R (R Z697 u6 6) u16 16) u30 30)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5165 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R (R Z2459 u16 16) u64 64),(R (R Z6136 u30 30) u94 94),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩,⟨Z3452,(R (R Z7536 u30 30) u94 94),Z3452,Z3452⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3462,(R (R Z7588 u30 30) u94 94),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),Z4466,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1743,(R Z5172 u78 78),Z1743,Z1743⟩,⟨(R u49 Z2497 49),Z6184,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨Z172,Z3651,Z172,Z172⟩,⟨Z995,(R Z4758 u78 78),Z995,Z995⟩,⟨Z1886,(R Z5316 u93 93),Z1886,Z1886⟩,⟨(R u120 Z2661 120),(R (R Z6578 u30 30) u94 94),(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨Z333,Z3866,Z333,Z333⟩,⟨Z1215,(R Z4913 u78 78),Z1215,Z1215⟩,⟨(R u120 Z2081 120),Z5486,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u128 (R u120 Z2874 120) 128),(R (R Z7086 u30 30) u94 94),(R u128 (R u120 Z2874 120) 128),(R u128 (R u120 Z2874 120) 128)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4158 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u27 Z1418 27),(R Z5063 u78 78),(R u27 Z1418 27),(R u27 Z1418 27)⟩,⟨(R u60 (R u43 Z2250 43) 60),(R (R Z5746 u93 93) u112 112),(R u60 (R u43 Z2250 43) 60),(R u60 (R u43 Z2250 43) 60)⟩,⟨(R (R Z3180 u30 30) u64 64),(R Z7351 u16 16),(R (R Z3180 u30 30) u64 64),(R (R Z3180 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3512,(R (R (R Z7656 u30 30) u88 88) u94 94),(R u65 Z34 65)⟩,⟨Z811,(R Z4548 u93 93),Z811,Z811⟩,⟨Z1776,(R Z5203 u112 112),Z1776,Z1776⟩,⟨(R u113 Z2521 113),(R Z6269 u16 16),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z188,Z3716,Z188,Z188⟩,⟨Z1017,Z4790,Z1017,Z1017⟩,⟨Z1955,(R Z5366 u93 93),Z1955,Z1955⟩,⟨(R u113 Z2720 113),(R Z6732 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z372,(R Z3980 u78 78),Z372,Z372⟩,⟨(R Z1304 u91 91),(R Z4941 u93 93),(R Z1304 u91 91),(R Z1304 u91 91)⟩,⟨Z2155,Z5608,Z2155,Z2155⟩,⟨(R u60 Z2947 60),(R Z7183 u16 16),(R u60 Z2947 60),(R u60 Z2947 60)⟩⟩,⟨⟨Z579,Z4214,Z579,Z579⟩,⟨Z1453,(R (R Z5083 u78 78) u112 112),Z1453,Z1453⟩,⟨(R u45 Z2311 45),(R Z5774 u112 112),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u128 Z3239 128),(R Z7385 u16 16),(R u128 Z3239 128),(R u128 Z3239 128)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3560,(R (R Z7735 u30 30) u94 94),(R u65 Z70 65)⟩,⟨Z883,Z4584,Z883,Z883⟩,⟨(R u107 Z1830 107),(R Z5242 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z6372,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3764,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1064 u23 23),(R Z4849 u93 93),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨(R u70 Z1989 70),Z5396,(R u70 Z1989 70),(R u70 Z1989 70)⟩,⟨Z2770,Z6796,Z2770,Z2770⟩⟩,⟨⟨Z406,Z4062,Z406,Z406⟩,⟨Z1335,(R Z4986 u112 112),Z1335,Z1335⟩,⟨Z2205,Z5637,Z2205,Z2205⟩,⟨Z2992,(R (R Z7259 u30 30) u94 94),Z2992,Z2992⟩⟩,⟨⟨Z606,Z4276,Z606,Z606⟩,⟨(R u27 Z1578 27),(R Z5119 u78 78),(R u27 Z1578 27),(R u27 Z1578 27)⟩,⟨(R u109 Z2328 109),(R Z5831 u112 112),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3322,(R (R Z7435 u30 30) u94 94),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3609,(R (R Z7777 u30 30) u94 94),(R u65 Z130 65)⟩,⟨Z933,(R Z4706 u112 112),Z933,Z933⟩,⟨Z1863,Z5275,Z1863,Z1863⟩,⟨(R u113 Z2604 113),(R Z6469 u88 88),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R (R u70 Z299 70) u78 78),Z3820,(R (R u70 Z299 70) u78 78),(R (R u70 Z299 70) u78 78)⟩,⟨(R u87 Z1186 87),(R Z4878 u112 112),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2050,(R Z5455 u93 93),Z2050,Z2050⟩,⟨(R (R Z2811 u23 23) u56 56),(R (R Z6853 u30 30) u94 94),(R (R Z2811 u23 23) u56 56),(R (R Z2811 u23 23) u56 56)⟩⟩,⟨⟨Z475,(R Z4124 u78 78),Z475,Z475⟩,⟨(R u27 Z1361 27),Z5020,(R u27 Z1361 27),(R u27 Z1361 27)⟩,⟨(R u107 Z2234 107),(R (R Z5720 u93 93) u112 112),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3105,(R Z7314 u16 16),Z3105,Z3105⟩⟩,⟨⟨(R u45 Z628 45),Z4363,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R (R Z1647 u30 30) u64 64),(R Z5150 u78 78),(R (R Z1647 u30 30) u64 64),(R (R Z1647 u30 30) u64 64)⟩,⟨Z2382,(R (R Z5993 u30 30) u94 94),Z2382,Z2382⟩,⟨Z3395,(R Z7502 u88 88),Z3395,Z3395⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3467,(R (R Z7600 u30 30) u94 94),(R u65 Z20 65)⟩,⟨Z753,(R Z4515 u93 93),Z753,Z753⟩,⟨Z1752,(R (R Z5178 u78 78) u112 112),Z1752,Z1752⟩,⟨(R u113 Z2508 113),Z6220,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z176,Z3672,Z176,Z176⟩,⟨Z999,(R Z4762 u78 78),Z999,Z999⟩,⟨Z1890,Z5321,Z1890,Z1890⟩,⟨(R Z2678 u124 124),(R (R Z6586 u30 30) u94 94),(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u87 Z340 87),Z3875,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z4919 u78 78),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨Z2088,Z5498,Z2088,Z2088⟩,⟨(R u128 (R u120 Z2883 120) 128),Z7131,(R u128 (R u120 Z2883 120) 128),(R u128 (R u120 Z2883 120) 128)⟩⟩,⟨⟨(R u43 (R u27 Z522 27) 43),(R Z4166 u78 78),(R u43 (R u27 Z522 27) 43),(R u43 (R u27 Z522 27) 43)⟩,⟨(R u60 (R u27 Z1422 27) 60),(R Z5067 u78 78),(R u60 (R u27 Z1422 27) 60),(R u60 (R u27 Z1422 27) 60)⟩,⟨(R u107 Z2272 107),Z5755,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u128 Z3185 128),(R Z7360 u16 16),(R u128 Z3185 128),(R u128 Z3185 128)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3524,(R Z7669 u88 88),(R u1 Z39 1)⟩,⟨(R (R Z826 u78 78) u112 112),(R Z4552 u93 93),(R (R Z826 u78 78) u112 112),(R (R Z826 u78 78) u112 112)⟩,⟨Z1781,(R Z5211 u93 93),Z1781,Z1781⟩,⟨(R u49 Z2525 49),Z6296,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z192,Z3733,Z192,Z192⟩,⟨Z1024,Z4798,Z1024,Z1024⟩,⟨(R Z1967 u6 6),(R Z5372 u93 93),(R Z1967 u6 6),(R Z1967 u6 6)⟩,⟨Z2734,(R (R Z6767 u16 16) u88 88),Z2734,Z2734⟩⟩,⟨⟨(R (R Z379 u6 6) u16 16),(R Z4007 u93 93),(R (R Z379 u6 6) u16 16),(R (R Z379 u6 6) u16 16)⟩,⟨Z1309,(R Z4955 u93 93),Z1309,Z1309⟩,⟨Z2178,(R Z5612 u112 112),Z2178,Z2178⟩,⟨(R u60 Z2958 60),(R (R Z7193 u30 30) u94 94),(R u60 Z2958 60),(R u60 Z2958 60)⟩⟩,⟨⟨Z589,Z4228,Z589,Z589⟩,⟨(R (R Z1462 u91 91) u124 124),(R (R Z5091 u78 78) u93 93),(R (R Z1462 u91 91) u124 124),(R (R Z1462 u91 91) u124 124)⟩,⟨(R u109 Z2315 109),(R Z5782 u112 112),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u128 Z3246 128),Z7401,(R u128 Z3246 128),(R u128 Z3246 128)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3569,(R (R Z7739 u30 30) u94 94),(R u1 Z91 1)⟩,⟨Z906,(R Z4604 u112 112),Z906,Z906⟩,⟨Z1840,(R Z5259 u93 93),Z1840,Z1840⟩,⟨(R u113 Z2557 113),(R (R Z6416 u30 30) u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u70 Z276 70),Z3771,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z1093 u93 93),(R Z4853 u93 93),(R Z1093 u93 93),(R Z1093 u93 93)⟩,⟨Z2012,(R Z5410 u112 112),Z2012,Z2012⟩,⟨(R u120 Z2774 120),(R Z6819 u88 88),(R u120 Z2774 120),(R u120 Z2774 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4077 u93 93),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1342,(R Z5003 u93 93),Z1342,Z1342⟩,⟨(R u43 Z2214 43),(R Z5645 u112 112),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2996 u124 124),(R Z7294 u16 16),(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z610,(R Z4295 u112 112),Z610,Z610⟩,⟨(R u27 Z1585 27),(R Z5125 u78 78),(R u27 Z1585 27),(R u27 Z1585 27)⟩,⟨(R u45 Z2332 45),(R Z5846 u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3327,Z7447,Z3327,Z3327⟩⟩⟩,⟨⟨⟨Z152,Z3616,(R (R Z7783 u30 30) u94 94),Z152⟩,⟨(R Z959 u23 23),Z4734,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1873,Z5283,Z1873,Z1873⟩,⟨(R u113 Z2614 113),(R (R Z6533 u30 30) u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z309,Z3830,Z309,Z309⟩,⟨(R u87 Z1190 87),Z4892,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2056,(R Z5463 u93 93),Z2056,Z2056⟩,⟨(R u120 Z2818 120),(R Z7037 u16 16),(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z483,(R Z4132 u78 78),Z483,Z483⟩,⟨(R u27 Z1371 27),Z5035,(R u27 Z1371 27),(R u27 Z1371 27)⟩,⟨(R u107 Z2238 107),(R Z5726 u93 93),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u45 Z3115 45),(R Z7322 u16 16),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4428 u93 93),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5156 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6008,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3417,(R (R Z7522 u30 30) u94 94),Z3417,Z3417⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3493,(R (R (R Z7634 u30 30) u88 88) u94 94),(R u65 Z24 65)⟩,⟨Z764,(R Z4528 u93 93),Z764,Z764⟩,⟨Z1768,(R (R Z5186 u78 78) u112 112),Z1768,Z1768⟩,⟨(R u113 Z2512 113),(R Z6253 u16 16),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z180,Z3690,Z180,Z180⟩,⟨Z1003,Z4768,Z1003,Z1003⟩,⟨(R u109 Z1918 109),Z5342,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2694 49),(R (R Z6596 u30 30) u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,Z3880,Z344,Z344⟩,⟨Z1254,(R Z4926 u93 93),Z1254,Z1254⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5598 u93 93),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R (R Z7140 u30 30) u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4182 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u60 Z1428 60),(R Z5073 u78 78),(R u60 Z1428 60),(R u60 Z1428 60)⟩,⟨(R u45 Z2299 45),Z5761,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u128 Z3198 128),(R (R (R Z7365 u16 16) u30 30) u94 94),(R u128 Z3198 128),(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3546,(R (R Z7688 u30 30) u94 94),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4564,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u43 Z1792 43),Z5220,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u49 Z2529 49),(R (R Z6316 u30 30) u94 94),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u1 Z207 1),Z3739,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1031,(R Z4808 u112 112),Z1031,Z1031⟩,⟨(R u70 Z1979 70),(R Z5377 u112 112),(R u70 Z1979 70),(R u70 Z1979 70)⟩,⟨(R Z2756 u56 56),(R Z6774 u16 16),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨Z384,Z4028,Z384,Z384⟩,⟨Z1316,Z4964,Z1316,Z1316⟩,⟨Z2197,Z5619,Z2197,Z2197⟩,⟨Z2965,(R (R (R Z7229 u30 30) u88 88) u94 94),Z2965,Z2965⟩⟩,⟨⟨Z594,(R Z4235 u112 112),Z594,Z594⟩,⟨Z1477,(R Z5095 u78 78),Z1477,Z1477⟩,⟨(R u109 Z2320 109),(R Z5802 u112 112),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u128 Z3294 128),(R (R Z7414 u30 30) u94 94),(R u128 Z3294 128),(R u128 Z3294 128)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,Z7756,(R u65 Z115 65)⟩,⟨Z922,Z4652,Z922,Z922⟩,⟨Z1850,(R (R Z5263 u93 93) u112 112),Z1850,Z1850⟩,⟨(R u49 Z2576 49),Z6444,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u70 Z286 70),Z3794,(R u70 Z286 70),(R u70 Z286 70)⟩,⟨Z1102,Z4859,Z1102,Z1102⟩,⟨Z2038,Z5433,Z2038,Z2038⟩,⟨Z2779,(R (R Z6830 u30 30) u94 94),Z2779,Z2779⟩⟩,⟨⟨(R u65 Z449 65),Z4082,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1349,(R (R Z5007 u93 93) u112 112),Z1349,Z1349⟩,⟨(R (R u43 Z2225 43) u59 59),(R Z5709 u93 93),(R (R u43 Z2225 43) u59 59),(R (R u43 Z2225 43) u59 59)⟩,⟨(R u107 Z3042 107),(R Z7299 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨Z614,(R Z4327 u93 93),Z614,Z614⟩,⟨(R u87 Z1606 87),(R (R Z5140 u78 78) u93 93),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u45 Z2336 45),(R Z5868 u112 112),(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3352,(R (R Z7454 u30 30) u94 94),Z3352,Z3352⟩⟩⟩,⟨⟨⟨Z160,Z3620,(R (R Z7788 u30 30) u94 94),Z160⟩,⟨(R u87 Z981 87),Z4745,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1878,(R Z5293 u112 112),Z1878,Z1878⟩,⟨Z2628,Z6545,Z2628,Z2628⟩⟩,⟨⟨(R Z323 u23 23),Z3854,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1194 87),Z4903,(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2064,Z5467,Z2064,Z2064⟩,⟨(R u120 (R u87 Z2822 87) 120),(R Z7060 u16 16),(R u120 (R u87 Z2822 87) 120),(R u120 (R u87 Z2822 87) 120)⟩⟩,⟨⟨Z495,(R Z4140 u78 78),Z495,Z495⟩,⟨(R (R u27 Z1384 27) u59 59),Z5046,(R (R u27 Z1384 27) u59 59),(R (R u27 Z1384 27) u59 59)⟩,⟨Z2242,(R Z5732 u93 93),Z2242,Z2242⟩,⟨(R u109 Z3134 109),(R (R (R (R Z7334 u16 16) u30 30) u88 88) u94 94),(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R (R Z694 u16 16) u30 30),Z4442,(R (R Z694 u16 16) u30 30),(R (R Z694 u16 16) u30 30)⟩,⟨(R (R Z1672 u88 88) u94 94),(R (R Z5160 u78 78) u112 112),(R (R Z1672 u88 88) u94 94),(R (R Z1672 u88 88) u94 94)⟩,⟨(R Z2456 u64 64),Z6130,(R Z2456 u64 64),(R Z2456 u64 64)⟩,⟨Z3437,(R (R Z7533 u30 30) u94 94),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3500,(R (R (R Z7652 u30 30) u88 88) u94 94),(R u65 Z29 65)⟩,⟨Z775,(R (R Z4536 u93 93) u112 112),Z775,Z775⟩,⟨Z1772,(R Z5197 u93 93),Z1772,Z1772⟩,⟨(R u113 Z2517 113),(R (R (R Z6260 u16 16) u30 30) u94 94),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨Z184,Z3708,Z184,Z184⟩,⟨Z1007,Z4782,Z1007,Z1007⟩,⟨(R u109 Z1931 109),Z5350,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2713 113),Z6676,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3884,Z353,Z353⟩,⟨Z1279,Z4935,Z1279,Z1279⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5602 u93 93),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2934 113),(R Z7174 u16 16),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),Z4202,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u60 Z1432 60),(R Z5079 u78 78),(R u60 Z1432 60),(R u60 Z1432 60)⟩,⟨(R u45 Z2307 45),Z5767,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R (R Z3234 u59 59) u64 64),(R Z7378 u16 16),(R (R Z3234 u59 59) u64 64),(R (R Z3234 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3553,(R (R Z7701 u30 30) u94 94),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4570 u112 112),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u107 Z1818 107),Z5238,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z6362,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u70 (R u65 Z225 65) 70),Z3760,(R u70 (R u65 Z225 65) 70),(R u70 (R u65 Z225 65) 70)⟩,⟨(R Z1038 u88 88),Z4828,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨(R u70 Z1985 70),Z5383,(R u70 Z1985 70),(R u70 Z1985 70)⟩,⟨(R u120 Z2762 120),Z6783,(R u120 Z2762 120),(R u120 Z2762 120)⟩⟩,⟨⟨(R u70 Z392 70),Z4048,(R u70 Z392 70),(R u70 Z392 70)⟩,⟨Z1323,Z4982,Z1323,Z1323⟩,⟨Z2201,Z5626,Z2201,Z2201⟩,⟨Z2982,(R (R Z7248 u30 30) u94 94),Z2982,Z2982⟩⟩,⟨⟨Z602,Z4262,Z602,Z602⟩,⟨Z1572,(R Z5101 u78 78),Z1572,Z1572⟩,⟨(R u109 Z2324 109),(R Z5818 u112 112),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3317,(R Z7428 u88 88),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3591,(R (R Z7772 u30 30) u94 94),(R u65 Z125 65)⟩,⟨Z927,(R Z4676 u112 112),Z927,Z927⟩,⟨Z1858,Z5269,Z1858,Z1858⟩,⟨(R u49 Z2588 49),(R (R (R Z6459 u30 30) u88 88) u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R (R u70 Z295 70) u78 78),Z3811,(R (R u70 Z295 70) u78 78),(R (R u70 Z295 70) u78 78)⟩,⟨(R u70 Z1131 70),Z4866,(R u70 Z1131 70),(R u70 Z1131 70)⟩,⟨Z2046,(R Z5438 u112 112),Z2046,Z2046⟩,⟨Z2801,(R (R Z6849 u30 30) u94 94),Z2801,Z2801⟩⟩,⟨⟨Z466,(R Z4103 u112 112),Z466,Z466⟩,⟨(R Z1356 u94 94),Z5013,(R Z1356 u94 94),(R Z1356 u94 94)⟩,⟨(R u107 Z2229 107),(R Z5715 u93 93),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R (R u60 (R Z3074 u59 59) 60) u64 64),(R Z7304 u16 16),(R (R u60 (R Z3074 u59 59) 60) u64 64),(R (R u60 (R Z3074 u59 59) 60) u64 64)⟩⟩,⟨⟨Z618,(R Z4350 u112 112),Z618,Z618⟩,⟨(R (R Z1621 u91 91) u93 93),(R (R Z5146 u78 78) u93 93),(R (R Z1621 u91 91) u93 93),(R (R Z1621 u91 91) u93 93)⟩,⟨(R u109 Z2360 109),Z5972,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3382,(R (R Z7458 u30 30) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨Z164,Z3637,Z164,Z164⟩,⟨Z991,(R Z4752 u78 78),Z991,Z991⟩,⟨Z1882,Z5302,Z1882,Z1882⟩,⟨(R u60 Z2643 60),(R (R Z6572 u30 30) u94 94),(R u60 Z2643 60),(R u60 Z2643 60)⟩⟩,⟨⟨(R u87 Z329 87),Z3861,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R (R u87 Z1198 87) u88 88),(R Z4908 u78 78),(R (R u87 Z1198 87) u88 88),(R (R u87 Z1198 87) u88 88)⟩,⟨(R Z2074 u56 56),(R Z5476 u112 112),(R Z2074 u56 56),(R Z2074 u56 56)⟩,⟨(R u128 (R u120 Z2868 120) 128),(R Z7064 u16 16),(R u128 (R u120 Z2868 120) 128),(R u128 (R u120 Z2868 120) 128)⟩⟩,⟨⟨Z505,(R (R Z4148 u78 78) u93 93),Z505,Z505⟩,⟨(R u27 Z1414 27),(R Z5057 u78 78),(R u27 Z1414 27),(R u27 Z1414 27)⟩,⟨(R u43 Z2246 43),(R (R Z5738 u93 93) u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3145 109),(R (R Z7338 u16 16) u88 88),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z724,Z4448,Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5166 u78 78),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R (R Z2460 u16 16) u64 64),Z6144,(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩,⟨Z3454,(R (R Z7537 u30 30) u94 94),Z3454,Z3454⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3463,(R (R Z7597 u30 30) u94 94),(R u1 Z8 1)⟩,⟨Z750,Z4468,Z750,Z750⟩,⟨Z1744,(R (R Z5173 u78 78) u112 112),Z1744,Z1744⟩,⟨(R u49 Z2505 49),(R (R Z6198 u30 30) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z173,Z3654,Z173,Z173⟩,⟨Z996,(R Z4759 u78 78),Z996,Z996⟩,⟨Z1887,Z5317,Z1887,Z1887⟩,⟨(R u120 Z2666 120),(R (R Z6580 u30 30) u94 94),(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R u87 Z334 87),Z3868,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1218,(R Z4914 u78 78),Z1218,Z1218⟩,⟨Z2082,(R Z5489 u112 112),Z2082,Z2082⟩,⟨(R u128 (R u120 Z2877 120) 128),(R (R Z7098 u30 30) u94 94),(R u128 (R u120 Z2877 120) 128),(R u128 (R u120 Z2877 120) 128)⟩⟩,⟨⟨(R Z511 u78 78),(R Z4159 u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u27 Z1419 27),(R Z5064 u78 78),(R u27 Z1419 27),(R u27 Z1419 27)⟩,⟨(R u43 Z2251 43),(R Z5752 u93 93),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R (R Z3181 u30 30) u64 64),(R (R (R Z7353 u16 16) u30 30) u94 94),(R (R Z3181 u30 30) u64 64),(R (R Z3181 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨Z35,Z3517,(R (R (R Z7657 u30 30) u88 88) u94 94),Z35⟩,⟨Z820,(R Z4549 u93 93),Z820,Z820⟩,⟨Z1778,Z5206,Z1778,Z1778⟩,⟨Z2522,(R Z6270 u16 16),Z2522,Z2522⟩⟩,⟨⟨Z189,Z3718,Z189,Z189⟩,⟨Z1018,Z4792,Z1018,Z1018⟩,⟨Z1957,(R Z5367 u93 93),Z1957,Z1957⟩,⟨(R u113 Z2725 113),(R (R Z6739 u30 30) u94 94),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z374 u6 6) u16 16),Z3983,(R (R Z374 u6 6) u16 16),(R (R Z374 u6 6) u16 16)⟩,⟨(R Z1305 u93 93),Z4942,(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2175,Z5609,Z2175,Z2175⟩,⟨(R u60 Z2949 60),(R Z7186 u16 16),(R u60 Z2949 60),(R u60 Z2949 60)⟩⟩,⟨⟨(R Z586 u16 16),Z4216,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1456,(R Z5086 u78 78),Z1456,Z1456⟩,⟨(R u45 Z2312 45),Z5777,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u128 Z3241 128),(R Z7388 u16 16),(R u128 Z3241 128),(R u128 Z3241 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3561,(R (R Z7736 u30 30) u94 94),(R u65 Z71 65)⟩,⟨Z894,Z4586,Z894,Z894⟩,⟨Z1833,Z5245,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z6380,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3765,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R Z1065 u23 23),(R Z4850 u93 93),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1990,(R Z5398 u112 112),Z1990,Z1990⟩,⟨(R u120 Z2771 120),(R (R Z6797 u30 30) u94 94),(R u120 Z2771 120),(R u120 Z2771 120)⟩⟩,⟨⟨(R u1 Z414 1),Z4063,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1336,Z4989,Z1336,Z1336⟩,⟨Z2206,(R Z5638 u112 112),Z2206,Z2206⟩,⟨(R Z2993 u124 124),(R (R Z7261 u30 30) u94 94),(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z607,Z4278,Z607,Z607⟩,⟨(R u27 Z1579 27),(R Z5120 u78 78),(R u27 Z1579 27),(R u27 Z1579 27)⟩,⟨Z2329,Z5837,Z2329,Z2329⟩,⟨Z3323,Z7442,Z3323,Z3323⟩⟩⟩,⟨⟨⟨Z139,Z3613,(R (R Z7778 u30 30) u94 94),Z139⟩,⟨Z934,(R Z4708 u112 112),Z934,Z934⟩,⟨Z1866,Z5276,Z1866,Z1866⟩,⟨(R u113 Z2605 113),(R Z6470 u88 88),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z300,Z3821,Z300,Z300⟩,⟨(R u87 Z1187 87),Z4883,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2051,(R Z5458 u93 93),Z2051,Z2051⟩,⟨(R (R Z2812 u23 23) u56 56),(R (R Z6854 u30 30) u94 94),(R (R Z2812 u23 23) u56 56),(R (R Z2812 u23 23) u56 56)⟩⟩,⟨⟨Z477,(R Z4126 u78 78),Z477,Z477⟩,⟨(R u27 Z1362 27),Z5028,(R u27 Z1362 27),(R u27 Z1362 27)⟩,⟨(R u107 Z2235 107),(R Z5723 u93 93),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3108 45),(R Z7315 u16 16),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u45 Z631 45),Z4364,(R u45 Z631 45),(R u45 Z631 45)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5151 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R (R Z5994 u30 30) u94 94),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3399,(R (R (R Z7503 u30 30) u88 88) u94 94),Z3399,Z3399⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3488,(R (R Z7601 u30 30) u94 94),(R u65 Z21 65)⟩,⟨Z755,(R Z4516 u93 93),Z755,Z755⟩,⟨Z1754,(R Z5181 u78 78),Z1754,Z1754⟩,⟨(R u113 Z2509 113),(R Z6236 u16 16),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z177,Z3680,Z177,Z177⟩,⟨Z1000,(R (R Z4763 u78 78) u112 112),Z1000,Z1000⟩,⟨(R u45 Z1892 45),(R Z5322 u112 112),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2681,(R (R Z6588 u30 30) u94 94),Z2681,Z2681⟩⟩,⟨⟨Z341,Z3876,Z341,Z341⟩,⟨(R (R Z1225 u23 23) u56 56),(R Z4920 u78 78),(R (R Z1225 u23 23) u56 56),(R (R Z1225 u23 23) u56 56)⟩,⟨(R u120 Z2091 120),(R Z5501 u112 112),(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u120 (R Z2889 u88 88) 120),(R (R Z7137 u30 30) u94 94),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨(R u43 (R u27 Z528 27) 43),(R Z4168 u78 78),(R u43 (R u27 Z528 27) 43),(R u43 (R u27 Z528 27) 43)⟩,⟨(R u60 (R u27 Z1423 27) 60),(R (R Z5068 u78 78) u112 112),(R u60 (R u27 Z1423 27) 60),(R u60 (R u27 Z1423 27) 60)⟩,⟨(R u107 Z2277 107),(R Z5756 u112 112),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u128 Z3186 128),(R (R (R Z7362 u16 16) u30 30) u94 94),(R u128 Z3186 128),(R u128 Z3186 128)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3525,(R Z7673 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z827 u78 78) u112 112),Z4556,(R (R Z827 u78 78) u112 112),(R (R Z827 u78 78) u112 112)⟩,⟨Z1782,Z5212,Z1782,Z1782⟩,⟨(R u49 Z2526 49),(R Z6304 u88 88),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z193,Z3735,Z193,Z193⟩,⟨Z1025,(R Z4802 u93 93),Z1025,Z1025⟩,⟨(R u70 Z1973 70),Z5374,(R u70 Z1973 70),(R u70 Z1973 70)⟩,⟨Z2742,(R (R (R Z6770 u16 16) u30 30) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u70 Z380 70),(R Z4008 u93 93),(R u70 Z380 70),(R u70 Z380 70)⟩,⟨Z1310,Z4956,Z1310,Z1310⟩,⟨Z2193,Z5615,Z2193,Z2193⟩,⟨(R u60 Z2959 60),Z7200,(R u60 Z2959 60),(R u60 Z2959 60)⟩⟩,⟨⟨(R Z590 u16 16),Z4232,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R (R Z1463 u91 91) u124 124),(R Z5092 u78 78),(R (R Z1463 u91 91) u124 124),(R (R Z1463 u91 91) u124 124)⟩,⟨(R u109 Z2316 109),Z5788,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3250,(R (R Z7402 u30 30) u94 94),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3570,Z7744,(R u1 Z92 1)⟩,⟨Z907,Z4620,Z907,Z907⟩,⟨Z1841,(R Z5260 u93 93),Z1841,Z1841⟩,⟨(R u113 Z2558 113),Z6424,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u70 Z277 70),Z3773,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1095,(R (R Z4854 u93 93) u112 112),Z1095,Z1095⟩,⟨Z2017,(R Z5411 u112 112),Z2017,Z2017⟩,⟨(R u120 Z2775 120),(R (R (R Z6820 u30 30) u88 88) u94 94),(R u120 Z2775 120),(R u120 Z2775 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4078 u93 93),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1343,(R Z5004 u93 93),Z1343,Z1343⟩,⟨(R u43 Z2216 43),(R Z5646 u112 112),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨Z2997,(R (R Z7295 u16 16) u88 88),Z2997,Z2997⟩⟩,⟨⟨Z611,(R Z4296 u112 112),Z611,Z611⟩,⟨Z1588,(R Z5126 u78 78),Z1588,Z1588⟩,⟨(R u45 Z2333 45),(R Z5855 u112 112),(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3328,Z7448,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z154,Z3617,(R (R Z7784 u30 30) u94 94),Z154⟩,⟨(R u87 Z968 87),Z4738,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1875,Z5284,Z1875,Z1875⟩,⟨(R u113 Z2616 113),(R (R Z6534 u30 30) u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z315,Z3833,Z315,Z315⟩,⟨(R u87 Z1191 87),Z4893,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2058,Z5464,Z2058,Z2058⟩,⟨(R u120 Z2819 120),(R Z7053 u16 16),(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z484,(R Z4137 u78 78),Z484,Z484⟩,⟨(R u27 Z1374 27),(R Z5037 u112 112),(R u27 Z1374 27),(R u27 Z1374 27)⟩,⟨(R u107 Z2239 107),(R (R Z5727 u93 93) u112 112),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3117 45),(R (R (R Z7323 u16 16) u30 30) u94 94),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4430,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R u128 Z1658 128),(R Z5157 u78 78),(R u128 Z1658 128),(R u128 Z1658 128)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z6012,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3432,Z7525,Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3495,(R (R (R Z7643 u30 30) u88 88) u94 94),(R u65 Z25 65)⟩,⟨Z772,(R Z4530 u93 93),Z772,Z772⟩,⟨Z1769,(R Z5192 u78 78),Z1769,Z1769⟩,⟨(R u113 Z2513 113),(R Z6256 u16 16),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z181,Z3691,Z181,Z181⟩,⟨Z1004,(R Z4773 u93 93),Z1004,Z1004⟩,⟨(R u109 Z1924 109),Z5343,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2700 49),Z6612,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3881,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u27 Z1255 27),Z4927,(R u27 Z1255 27),(R u27 Z1255 27)⟩,⟨(R u45 (R u43 Z2113 43) 45),(R Z5599 u93 93),(R u45 (R u43 Z2113 43) 45),(R u45 (R u43 Z2113 43) 45)⟩,⟨(R u113 Z2924 113),(R (R Z7141 u30 30) u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4184 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u60 Z1429 60),(R Z5075 u78 78),(R u60 Z1429 60),(R u60 Z1429 60)⟩,⟨(R u45 Z2300 45),Z5762,(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R Z3209 u94 94),(R (R (R Z7366 u16 16) u30 30) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3547,Z7695,(R u65 Z63 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4566,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u43 Z1802 43),Z5221,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u49 Z2530 49),Z6320,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u1 Z211 1),Z3756,(R u1 Z211 1),(R u1 Z211 1)⟩,⟨Z1035,Z4811,Z1035,Z1035⟩,⟨Z1981,Z5380,Z1981,Z1981⟩,⟨(R Z2757 u56 56),(R Z6777 u16 16),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨Z386,(R Z4030 u112 112),Z386,Z386⟩,⟨Z1317,Z4965,Z1317,Z1317⟩,⟨Z2198,(R Z5620 u112 112),Z2198,Z2198⟩,⟨Z2971,Z7238,Z2971,Z2971⟩⟩,⟨⟨Z596,(R Z4236 u112 112),Z596,Z596⟩,⟨(R Z1489 u30 30),(R Z5096 u78 78),(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u109 Z2321 109),(R Z5809 u112 112),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u128 (R u120 Z3299 120) 128),(R Z7424 u88 88),(R u128 (R u120 Z3299 120) 128),(R u128 (R u120 Z3299 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3578,(R (R Z7769 u30 30) u94 94),(R u65 Z116 65)⟩,⟨Z923,(R Z4656 u112 112),Z923,Z923⟩,⟨Z1852,(R Z5266 u93 93),Z1852,Z1852⟩,⟨(R u49 Z2578 49),(R Z6456 u88 88),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u70 Z289 70),Z3799,(R u70 Z289 70),(R u70 Z289 70)⟩,⟨Z1108,Z4861,Z1108,Z1108⟩,⟨Z2041,Z5434,Z2041,Z2041⟩,⟨Z2780,(R (R Z6839 u30 30) u94 94),Z2780,Z2780⟩⟩,⟨⟨Z455,Z4084,Z455,Z455⟩,⟨Z1353,(R Z5010 u93 93),Z1353,Z1353⟩,⟨(R u107 Z2226 107),(R Z5710 u93 93),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R (R Z3047 u91 91) u124 124),(R Z7301 u16 16),(R (R Z3047 u91 91) u124 124),(R (R Z3047 u91 91) u124 124)⟩⟩,⟨⟨Z615,(R Z4328 u93 93),Z615,Z615⟩,⟨(R u87 Z1607 87),(R (R Z5141 u78 78) u93 93),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u45 Z2337 45),Z5882,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3353,(R (R Z7455 u30 30) u94 94),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z161,Z3632,(R (R Z7791 u30 30) u94 94),Z161⟩,⟨(R Z986 u91 91),(R Z4746 u112 112),(R Z986 u91 91),(R Z986 u91 91)⟩,⟨Z1879,Z5296,Z1879,Z1879⟩,⟨(R u60 Z2636 60),Z6552,(R u60 Z2636 60),(R u60 Z2636 60)⟩⟩,⟨⟨(R Z324 u23 23),Z3858,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨(R (R u87 Z1195 87) u88 88),(R Z4904 u78 78),(R (R u87 Z1195 87) u88 88),(R (R u87 Z1195 87) u88 88)⟩,⟨Z2067,(R Z5468 u112 112),Z2067,Z2067⟩,⟨(R u120 (R u87 Z2823 87) 120),(R Z7061 u16 16),(R u120 (R u87 Z2823 87) 120),(R u120 (R u87 Z2823 87) 120)⟩⟩,⟨⟨Z499,(R (R Z4145 u78 78) u93 93),Z499,Z499⟩,⟨(R (R u27 Z1385 27) u59 59),(R Z5049 u112 112),(R (R u27 Z1385 27) u59 59),(R (R u27 Z1385 27) u59 59)⟩,⟨(R u43 Z2243 43),(R (R Z5733 u93 93) u112 112),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3137 109),(R (R Z7335 u16 16) u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R (R (R Z695 u6 6) u16 16) u30 30),Z4444,(R (R (R Z695 u6 6) u16 16) u30 30),(R (R (R Z695 u6 6) u16 16) u30 30)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5163 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R Z2457 u16 16),Z6132,(R Z2457 u16 16),(R Z2457 u16 16)⟩,⟨Z3439,(R (R Z7534 u30 30) u94 94),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3501,(R (R (R Z7653 u30 30) u88 88) u94 94),(R u65 Z30 65)⟩,⟨Z776,(R Z4545 u93 93),Z776,Z776⟩,⟨Z1773,Z5198,Z1773,Z1773⟩,⟨(R u113 Z2518 113),(R Z6262 u16 16),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z185,Z3710,Z185,Z185⟩,⟨Z1008,Z4784,Z1008,Z1008⟩,⟨Z1939,(R Z5363 u93 93),Z1939,Z1939⟩,⟨(R u113 Z2714 113),Z6684,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z359,Z3885,Z359,Z359⟩,⟨Z1290,Z4936,Z1290,Z1290⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5603 u93 93) u112 112),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2937 113),(R (R Z7176 u16 16) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z559 u91 91),(R Z4211 u93 93),(R Z559 u91 91),(R Z559 u91 91)⟩,⟨(R u60 Z1433 60),(R Z5080 u78 78),(R u60 Z1433 60),(R u60 Z1433 60)⟩,⟨(R u45 Z2308 45),(R Z5769 u112 112),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R (R Z3236 u59 59) u64 64),(R Z7379 u16 16),(R (R Z3236 u59 59) u64 64),(R (R Z3236 u59 59) u64 64)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3555,(R (R Z7703 u30 30) u94 94),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4571 u112 112),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u107 Z1819 107),Z5239,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z6364,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u70 (R u65 Z226 65) 70),Z3761,(R u70 (R u65 Z226 65) 70),(R u70 (R u65 Z226 65) 70)⟩,⟨(R Z1040 u88 88),Z4832,(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1986,Z5388,Z1986,Z1986⟩,⟨(R u120 Z2763 120),(R (R Z6784 u30 30) u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R u70 Z394 70),(R Z4050 u78 78),(R u70 Z394 70),(R u70 Z394 70)⟩,⟨Z1327,Z4983,Z1327,Z1327⟩,⟨Z2202,Z5630,Z2202,Z2202⟩,⟨Z2989,Z7255,Z2989,Z2989⟩⟩,⟨⟨Z603,(R Z4271 u93 93),Z603,Z603⟩,⟨(R u27 Z1573 27),(R (R Z5116 u78 78) u93 93),(R u27 Z1573 27),(R u27 Z1573 27)⟩,⟨(R u109 Z2325 109),(R Z5823 u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3318,(R Z7429 u88 88),Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3593,(R (R Z7773 u30 30) u94 94),(R u65 Z126 65)⟩,⟨Z930,Z4688,Z930,Z930⟩,⟨Z1859,Z5270,Z1859,Z1859⟩,⟨(R u49 Z2591 49),(R (R (R Z6460 u30 30) u88 88) u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u70 Z296 70),Z3813,(R u70 Z296 70),(R u70 Z296 70)⟩,⟨(R u70 Z1140 70),Z4867,(R u70 Z1140 70),(R u70 Z1140 70)⟩,⟨Z2047,Z5441,Z2047,Z2047⟩,⟨Z2804,(R (R Z6850 u30 30) u94 94),Z2804,Z2804⟩⟩,⟨⟨Z470,(R Z4104 u112 112),Z470,Z470⟩,⟨Z1357,Z5015,Z1357,Z1357⟩,⟨(R u107 Z2230 107),(R Z5716 u93 93),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R Z7308 u16 16) u88 88),(R (R u60 (R Z3075 u59 59) 60) u64 64),(R (R u60 (R Z3075 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z622 45),(R Z4352 u112 112),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1625,(R (R Z5147 u78 78) u93 93),Z1625,Z1625⟩,⟨(R u109 Z2361 109),Z5976,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3385,(R (R Z7459 u30 30) u94 94),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z165,Z3639,Z165,Z165⟩,⟨Z992,(R Z4753 u78 78),Z992,Z992⟩,⟨Z1883,(R Z5305 u112 112),Z1883,Z1883⟩,⟨(R u60 Z2648 60),(R (R Z6574 u30 30) u94 94),(R u60 Z2648 60),(R u60 Z2648 60)⟩⟩,⟨⟨Z330,Z3862,Z330,Z330⟩,⟨(R (R u87 Z1199 87) u88 88),(R (R Z4910 u78 78) u93 93),(R (R u87 Z1199 87) u88 88),(R (R u87 Z1199 87) u88 88)⟩,⟨Z2076,Z5479,Z2076,Z2076⟩,⟨(R u120 Z2869 120),(R Z7066 u16 16),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4150 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u27 Z1415 27),(R Z5058 u78 78),(R u27 Z1415 27),(R u27 Z1415 27)⟩,⟨(R u43 Z2247 43),(R Z5741 u93 93),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R Z3153 u93 93),(R (R Z7339 u16 16) u88 88),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4450 u112 112),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z5167 u78 78) u112 112),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u49 Z2490 49),Z6148,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3456,Z7552,Z3456,Z3456⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3464,(R (R Z7598 u30 30) u94 94),(R u1 Z18 1)⟩,⟨Z751,(R Z4513 u93 93),Z751,Z751⟩,⟨Z1745,(R Z5176 u78 78),Z1745,Z1745⟩,⟨(R u113 Z2506 113),(R (R Z6200 u30 30) u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z174,Z3656,Z174,Z174⟩,⟨Z997,(R Z4760 u78 78),Z997,Z997⟩,⟨Z1888,Z5318,Z1888,Z1888⟩,⟨(R u120 Z2667 120),(R (R Z6582 u30 30) u94 94),(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z335,Z3873,Z335,Z335⟩,⟨(R Z1222 u23 23),(R Z4915 u78 78),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R u120 Z2085 120),(R Z5494 u112 112),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 Z2878 120),(R (R (R Z7109 u30 30) u88 88) u94 94),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z512,(R Z4160 u78 78),Z512,Z512⟩,⟨(R u60 (R u27 Z1420 27) 60),(R Z5065 u78 78),(R u60 (R u27 Z1420 27) 60),(R u60 (R u27 Z1420 27) 60)⟩,⟨(R u60 (R u43 Z2252 43) 60),Z5753,(R u60 (R u43 Z2252 43) 60),(R u60 (R u43 Z2252 43) 60)⟩,⟨(R (R Z3182 u30 30) u64 64),(R Z7357 u16 16),(R (R Z3182 u30 30) u64 64),(R (R Z3182 u30 30) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3519,(R (R (R Z7658 u30 30) u88 88) u94 94),(R u1 Z37 1)⟩,⟨(R Z824 u78 78),(R Z4550 u93 93),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1779,Z5207,Z1779,Z1779⟩,⟨(R u49 Z2523 49),(R Z6276 u16 16),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z190,Z3719,Z190,Z190⟩,⟨Z1019,(R Z4794 u112 112),Z1019,Z1019⟩,⟨Z1964,(R (R Z5368 u93 93) u112 112),Z1964,Z1964⟩,⟨(R u113 Z2726 113),(R (R Z6755 u30 30) u94 94),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z375 u6 6) u16 16),Z3986,(R (R Z375 u6 6) u16 16),(R (R Z375 u6 6) u16 16)⟩,⟨(R (R Z1306 u91 91) u93 93),(R Z4947 u112 112),(R (R Z1306 u91 91) u93 93),(R (R Z1306 u91 91) u93 93)⟩,⟨Z2176,Z5610,Z2176,Z2176⟩,⟨(R u60 Z2950 60),Z7191,(R u60 Z2950 60),(R u60 Z2950 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4220,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R Z1460 u91 91),(R Z5087 u78 78),(R Z1460 u91 91),(R Z1460 u91 91)⟩,⟨(R u109 Z2313 109),Z5778,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u128 Z3242 128),(R Z7389 u16 16),(R u128 Z3242 128),(R u128 Z3242 128)⟩⟩⟩,⟨⟨⟨Z88,Z3564,(R (R Z7737 u30 30) u94 94),Z88⟩,⟨Z904,Z4588,Z904,Z904⟩,⟨Z1837,Z5246,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z6384,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3767,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1071 87),(R Z4851 u93 93),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1996,Z5402,Z1996,Z1996⟩,⟨(R u120 Z2772 120),Z6801,(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u1 Z420 1),Z4070,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1337,Z4990,Z1337,Z1337⟩,⟨(R u43 Z2210 43),Z5641,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R Z2994 u124 124),(R (R Z7263 u30 30) u94 94),(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z608,(R Z4293 u112 112),Z608,Z608⟩,⟨Z1582,(R Z5121 u78 78),Z1582,Z1582⟩,⟨(R u45 Z2330 45),(R Z5838 u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3324,(R (R Z7444 u30 30) u94 94),Z3324,Z3324⟩⟩⟩,⟨⟨⟨Z141,Z3614,(R (R Z7779 u30 30) u94 94),Z141⟩,⟨Z936,Z4732,Z936,Z936⟩,⟨Z1867,Z5279,Z1867,Z1867⟩,⟨(R u113 Z2612 113),(R Z6476 u88 88),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z302,Z3823,Z302,Z302⟩,⟨(R u87 Z1188 87),(R Z4884 u112 112),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z2053,(R (R Z5459 u93 93) u112 112),Z2053,Z2053⟩,⟨(R u120 Z2815 120),Z6863,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z478,(R Z4128 u78 78),Z478,Z478⟩,⟨(R u27 Z1365 27),(R Z5031 u112 112),(R u27 Z1365 27),(R u27 Z1365 27)⟩,⟨(R u107 Z2236 107),(R Z5724 u93 93),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u45 Z3111 45),(R Z7316 u16 16),(R u45 Z3111 45),(R u45 Z3111 45)⟩⟩,⟨⟨(R u45 Z634 45),Z4366,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R Z5152 u78 78) u112 112),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R (R Z5996 u30 30) u94 94),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3412,(R Z7506 u88 88),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3489,(R (R Z7602 u30 30) u94 94),(R u65 Z22 65)⟩,⟨Z756,(R Z4520 u93 93),Z756,Z756⟩,⟨Z1755,(R Z5182 u78 78),Z1755,Z1755⟩,⟨(R u113 Z2510 113),(R Z6240 u16 16),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z178,Z3682,Z178,Z178⟩,⟨Z1001,(R Z4766 u78 78),Z1001,Z1001⟩,⟨(R u45 Z1898 45),Z5326,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨(R u49 Z2682 49),(R (R Z6592 u30 30) u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3878,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R (R Z1226 u23 23) u56 56),Z4922,(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R u120 Z2094 120),(R Z5502 u112 112),(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u49 Z2902 49),(R (R Z7138 u30 30) u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 (R u27 Z531 27) 43),(R (R Z4170 u78 78) u112 112),(R u43 (R u27 Z531 27) 43),(R u43 (R u27 Z531 27) 43)⟩,⟨Z1425,(R Z5071 u78 78),Z1425,Z1425⟩,⟨(R (R Z2294 u112 112) u124 124),Z5759,(R (R Z2294 u112 112) u124 124),(R (R Z2294 u112 112) u124 124)⟩,⟨(R u128 Z3195 128),(R (R (R Z7363 u16 16) u30 30) u94 94),(R u128 Z3195 128),(R u128 Z3195 128)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3533,(R Z7678 u88 88),(R u1 Z44 1)⟩,⟨(R Z828 u112 112),Z4558,(R Z828 u112 112),(R Z828 u112 112)⟩,⟨Z1784,Z5216,Z1784,Z1784⟩,⟨(R u49 Z2527 49),Z6312,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z194,Z3737,Z194,Z194⟩,⟨Z1029,Z4803,Z1029,Z1029⟩,⟨Z1975,Z5375,Z1975,Z1975⟩,⟨Z2754,(R Z6771 u16 16),Z2754,Z2754⟩⟩,⟨⟨(R u70 Z381 70),Z4012,(R u70 Z381 70),(R u70 Z381 70)⟩,⟨Z1311,Z4960,Z1311,Z1311⟩,⟨Z2195,Z5616,Z2195,Z2195⟩,⟨(R u60 Z2960 60),(R (R Z7206 u30 30) u94 94),(R u60 Z2960 60),(R u60 Z2960 60)⟩⟩,⟨⟨(R Z591 u16 16),(R Z4233 u112 112),(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1464 u91 91) u124 124),(R Z5093 u78 78),(R (R Z1464 u91 91) u124 124),(R (R Z1464 u91 91) u124 124)⟩,⟨(R u109 Z2317 109),(R Z5797 u112 112),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3263,Z7405,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3572,Z7745,(R u1 Z100 1)⟩,⟨Z908,Z4624,Z908,Z908⟩,⟨Z1847,(R Z5261 u93 93),Z1847,Z1847⟩,⟨Z2574,Z6428,Z2574,Z2574⟩⟩,⟨⟨(R u70 Z283 70),Z3774,(R u70 Z283 70),(R u70 Z283 70)⟩,⟨Z1096,(R Z4857 u93 93),Z1096,Z1096⟩,⟨Z2018,Z5417,Z2018,Z2018⟩,⟨(R u120 Z2776 120),(R Z6824 u88 88),(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R u65 Z443 65),(R Z4079 u93 93),(R u65 Z443 65),(R u65 Z443 65)⟩,⟨Z1347,(R Z5005 u93 93),Z1347,Z1347⟩,⟨(R u43 Z2218 43),Z5652,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R Z2998 u124 124),(R Z7297 u16 16),(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z612,Z4306,Z612,Z612⟩,⟨(R u27 Z1591 27),(R (R Z5138 u78 78) u93 93),(R u27 Z1591 27),(R u27 Z1591 27)⟩,⟨(R u45 Z2334 45),(R Z5856 u112 112),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3339,Z7451,Z3339,Z3339⟩⟩⟩,⟨⟨⟨Z158,Z3618,(R (R Z7785 u30 30) u94 94),Z158⟩,⟨(R u87 Z969 87),(R Z4740 u93 93),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1876,(R Z5287 u112 112),Z1876,Z1876⟩,⟨(R u113 Z2617 113),(R (R Z6536 u30 30) u94 94),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z318,Z3842,Z318,Z318⟩,⟨(R u87 Z1192 87),(R Z4896 u112 112),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2060,Z5465,Z2060,Z2060⟩,⟨(R u120 (R u87 Z2820 87) 120),(R (R Z7056 u16 16) u88 88),(R u120 (R u87 Z2820 87) 120),(R u120 (R u87 Z2820 87) 120)⟩⟩,⟨⟨Z488,(R Z4138 u78 78),Z488,Z488⟩,⟨(R (R u27 Z1382 27) u59 59),(R Z5042 u112 112),(R (R u27 Z1382 27) u59 59),(R (R u27 Z1382 27) u59 59)⟩,⟨(R u107 Z2240 107),(R Z5730 u93 93),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3119 45),(R Z7327 u16 16),(R u45 Z3119 45),(R u45 Z3119 45)⟩⟩,⟨⟨(R (R (R Z692 u6 6) u16 16) u30 30),Z4432,(R (R (R Z692 u6 6) u16 16) u30 30),(R (R (R Z692 u6 6) u16 16) u30 30)⟩,⟨(R u128 Z1661 128),(R Z5158 u78 78),(R u128 Z1661 128),(R u128 Z1661 128)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z6016,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3433,Z7526,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3496,(R Z7646 u88 88),(R u65 Z27 65)⟩,⟨Z773,(R Z4532 u93 93),Z773,Z773⟩,⟨Z1770,Z5193,Z1770,Z1770⟩,⟨(R u113 Z2514 113),(R (R (R Z6257 u16 16) u30 30) u94 94),(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z182,Z3696,Z182,Z182⟩,⟨Z1005,Z4774,Z1005,Z1005⟩,⟨(R u109 Z1925 109),Z5344,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z6640,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3882,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u27 Z1258 27),Z4929,(R u27 Z1258 27),(R u27 Z1258 27)⟩,⟨(R u45 (R u43 Z2114 43) 45),(R Z5600 u93 93),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R u113 Z2928 113),(R (R Z7142 u30 30) u94 94),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4186 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1430,(R (R Z5077 u78 78) u93 93),Z1430,Z1430⟩,⟨(R u45 Z2301 45),(R Z5763 u112 112),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨Z3211,(R (R (R Z7367 u16 16) u30 30) u94 94),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3550,(R (R Z7697 u30 30) u94 94),(R u65 Z64 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4568,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1807,(R Z5236 u93 93),Z1807,Z1807⟩,⟨(R u49 Z2531 49),Z6332,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u1 Z213 1),Z3758,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨(R Z1036 u88 88),Z4812,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨(R u70 Z1982 70),Z5381,(R u70 Z1982 70),(R u70 Z1982 70)⟩,⟨(R Z2758 u56 56),Z6779,(R Z2758 u56 56),(R Z2758 u56 56)⟩⟩,⟨⟨Z388,(R Z4031 u112 112),Z388,Z388⟩,⟨Z1321,(R Z4980 u93 93),Z1321,Z1321⟩,⟨Z2199,Z5623,Z2199,Z2199⟩,⟨Z2978,(R (R Z7239 u30 30) u94 94),Z2978,Z2978⟩⟩,⟨⟨Z597,Z4248,Z597,Z597⟩,⟨(R Z1490 u30 30),(R (R Z5097 u78 78) u112 112),(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u109 Z2322 109),(R Z5810 u112 112),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R u128 (R u120 Z3305 120) 128),(R (R (R Z7425 u30 30) u88 88) u94 94),(R u128 (R u120 Z3305 120) 128),(R u128 (R u120 Z3305 120) 128)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3579,(R (R Z7770 u30 30) u94 94),(R u65 Z117 65)⟩,⟨Z924,Z4668,Z924,Z924⟩,⟨Z1853,(R Z5267 u93 93),Z1853,Z1853⟩,⟨(R u49 Z2579 49),(R (R (R Z6457 u30 30) u88 88) u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u70 Z292 70),Z3800,(R u70 Z292 70),(R u70 Z292 70)⟩,⟨(R (R Z1120 u6 6) u30 30),Z4862,(R (R Z1120 u6 6) u30 30),(R (R Z1120 u6 6) u30 30)⟩,⟨Z2043,Z5435,Z2043,Z2043⟩,⟨Z2785,Z6843,Z2785,Z2785⟩⟩,⟨⟨Z459,Z4096,Z459,Z459⟩,⟨(R Z1354 u94 94),(R Z5011 u93 93),(R Z1354 u94 94),(R Z1354 u94 94)⟩,⟨(R u107 Z2227 107),(R Z5711 u93 93),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u60 Z3067 60),(R Z7302 u16 16),(R u60 Z3067 60),(R u60 Z3067 60)⟩⟩,⟨⟨Z616,Z4329,Z616,Z616⟩,⟨Z1608,(R (R Z5142 u78 78) u93 93),Z1608,Z1608⟩,⟨(R u45 Z2338 45),Z5964,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3357,(R (R Z7456 u30 30) u94 94),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3633,(R (R Z7792 u30 30) u94 94),Z162⟩,⟨Z989,Z4750,Z989,Z989⟩,⟨Z1880,(R Z5298 u112 112),Z1880,Z1880⟩,⟨(R u60 Z2637 60),(R (R Z6569 u30 30) u94 94),(R u60 Z2637 60),(R u60 Z2637 60)⟩⟩,⟨⟨(R Z325 u23 23),Z3859,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨(R (R u87 Z1196 87) u88 88),(R Z4905 u78 78),(R (R u87 Z1196 87) u88 88),(R (R u87 Z1196 87) u88 88)⟩,⟨(R Z2072 u56 56),Z5471,(R Z2072 u56 56),(R Z2072 u56 56)⟩,⟨(R u87 Z2833 87),(R Z7062 u16 16),(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z500,(R (R Z4146 u78 78) u93 93),Z500,Z500⟩,⟨(R (R u27 Z1386 27) u59 59),(R Z5050 u112 112),(R (R u27 Z1386 27) u59 59),(R (R u27 Z1386 27) u59 59)⟩,⟨(R u43 Z2244 43),(R Z5736 u93 93),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3139 109),(R (R Z7336 u16 16) u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R (R Z696 u6 6) u30 30),Z4445,(R (R Z696 u6 6) u30 30),(R (R Z696 u6 6) u30 30)⟩,⟨(R u49 (R u1 Z1694 1) 49),(R Z5164 u78 78),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R (R Z2458 u16 16) u64 64),(R (R Z6134 u30 30) u94 94),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩,⟨Z3451,(R (R Z7535 u30 30) u94 94),Z3451,Z3451⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R (R (R Z7654 u30 30) u88 88) u94 94),(R u65 Z31 65)⟩,⟨Z808,(R Z4546 u93 93),Z808,Z808⟩,⟨Z1774,Z5200,Z1774,Z1774⟩,⟨(R u113 Z2519 113),(R Z6264 u16 16),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z186,Z3713,Z186,Z186⟩,⟨Z1009,(R Z4788 u93 93),Z1009,Z1009⟩,⟨Z1943,(R Z5364 u93 93),Z1943,Z1943⟩,⟨(R u113 Z2718 113),Z6694,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z360,Z3886,Z360,Z360⟩,⟨(R (R Z1301 u91 91) u93 93),Z4937,(R (R Z1301 u91 91) u93 93),(R (R Z1301 u91 91) u93 93)⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5606 u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2942,(R (R (R Z7179 u16 16) u30 30) u94 94),Z2942,Z2942⟩⟩,⟨⟨Z565,(R Z4212 u93 93),Z565,Z565⟩,⟨Z1450,(R Z5081 u78 78),Z1450,Z1450⟩,⟨(R u45 Z2309 45),Z5772,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3237 u59 59),(R Z7380 u16 16),(R Z3237 u59 59),(R Z3237 u59 59)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3557,(R (R Z7733 u30 30) u94 94),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4572 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u107 Z1827 107),Z5240,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),(R (R Z6366 u30 30) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u70 (R u65 Z227 65) 70),Z3762,(R u70 (R u65 Z227 65) 70),(R u70 (R u65 Z227 65) 70)⟩,⟨(R Z1041 u88 88),(R Z4833 u112 112),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨(R u70 Z1987 70),Z5389,(R u70 Z1987 70),(R u70 Z1987 70)⟩,⟨(R u120 Z2764 120),Z6788,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z397,(R Z4052 u78 78),Z397,Z397⟩,⟨(R Z1330 u30 30),Z4984,(R Z1330 u30 30),(R Z1330 u30 30)⟩,⟨Z2203,Z5631,Z2203,Z2203⟩,⟨Z2990,(R (R Z7257 u30 30) u94 94),Z2990,Z2990⟩⟩,⟨⟨Z604,(R Z4272 u93 93),Z604,Z604⟩,⟨Z1575,(R Z5117 u78 78),Z1575,Z1575⟩,⟨(R u109 Z2326 109),Z5827,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3319,(R Z7431 u88 88),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3595,(R (R Z7774 u30 30) u94 94),(R u65 Z127 65)⟩,⟨Z931,(R Z4701 u112 112),Z931,Z931⟩,⟨Z1861,Z5271,Z1861,Z1861⟩,⟨(R u113 Z2602 113),(R Z6461 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R (R u70 Z297 70) u78 78),Z3817,(R (R u70 Z297 70) u78 78),(R (R u70 Z297 70) u78 78)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4870,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨Z2048,Z5442,Z2048,Z2048⟩,⟨(R (R Z2809 u23 23) u56 56),(R (R Z6851 u30 30) u94 94),(R (R Z2809 u23 23) u56 56),(R (R Z2809 u23 23) u56 56)⟩⟩,⟨⟨Z471,Z4116,Z471,Z471⟩,⟨(R Z1358 u94 94),(R Z5016 u112 112),(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u107 Z2232 107),(R Z5717 u93 93),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R (R Z7311 u16 16) u30 30) u94 94),(R (R u60 (R Z3077 u59 59) 60) u64 64),(R (R u60 (R Z3077 u59 59) 60) u64 64)⟩⟩,⟨⟨(R u45 Z625 45),Z4361,(R u45 Z625 45),(R u45 Z625 45)⟩,⟨Z1630,(R Z5148 u78 78),Z1630,Z1630⟩,⟨(R u109 Z2363 109),Z5980,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3388,Z7474,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z166,Z3641,Z166,Z166⟩,⟨Z993,(R Z4755 u78 78),Z993,Z993⟩,⟨Z1884,(R Z5306 u112 112),Z1884,Z1884⟩,⟨(R Z2651 u56 56),(R (R Z6576 u30 30) u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z331,Z3863,Z331,Z331⟩,⟨Z1212,(R Z4911 u78 78),Z1212,Z1212⟩,⟨(R u120 Z2078 120),Z5480,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u128 (R u120 Z2871 120) 128),(R Z7070 u88 88),(R u128 (R u120 Z2871 120) 128),(R u128 (R u120 Z2871 120) 128)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4152 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R u27 Z1416 27),(R Z5060 u78 78),(R u27 Z1416 27),(R u27 Z1416 27)⟩,⟨(R u60 (R u43 Z2248 43) 60),(R Z5742 u93 93),(R u60 (R u43 Z2248 43) 60),(R u60 (R u43 Z2248 43) 60)⟩,⟨Z3158,(R (R Z7341 u16 16) u88 88),Z3158,Z3158⟩⟩,⟨⟨(R Z747 u16 16),(R Z4452 u112 112),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨Z1731,(R Z5170 u78 78),Z1731,Z1731⟩,⟨(R u49 Z2491 49),Z6156,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3458,(R (R (R Z7569 u30 30) u88 88) u94 94),Z3458,Z3458⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40940 ok40940)
