import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s38069 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3522857) (lf 9076545764274534137878) (lf 57349)) (node (lf 3557105669) (lf 1135024764781297750) (lf 3557105669) (lf 3557105669)) (node (lf 181424653697099) (lf 7822338313941447966760) (lf 181424653697099) (lf 181424653697099)) (node (lf 2105567) (lf 945866983227408458) (lf 2105567) (lf 2105567))) (node (node (lf 24740152582149) (lf 3514795) (lf 945866977925742642) (lf 24740152582149)) (node (lf 12819226791) (lf 7822122132363240767512) (lf 12819226791) (lf 12819226791)) (node (lf 14027448525) (lf 900822192135667764) (lf 14027448525) (lf 14027448525)) (node (lf 16846348531) (lf 747672311913824264) (lf 16846348531) (lf 16846348531))) (node (node (lf 79724190736521) (lf 900809545872900120) (lf 79724190736521) (lf 79724190736521)) (node (lf 135801968320663) (lf 6641584557038233780252) (lf 135801968320663) (lf 135801968320663)) (node (lf 1761367) (lf 1117024661466447984) (lf 1761367) (lf 1761367)) (node (lf 1153058410315284664) (lf 9224119711366920847372) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 963870386017198226) (lf 1116987276527599660) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 17114325175) (lf 7379481342685233922078) (lf 17114325175) (lf 17114325175)) (node (lf 9224371956933029675210) (lf 747686058761961492) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3260675) (lf 909805197034340366) (lf 3260675) (lf 3260675)))) (node (node (node (lf 4630618117) (lf 3359031) (lf 909809595080851478) (lf 4630618117)) (node (lf 3691307015) (lf 7895891089861657165840) (lf 3691307015) (lf 3691307015)) (node (lf 14027432139) (lf 9298239969427482083368) (lf 14027432139) (lf 14027432139)) (node (lf 16443547845) (lf 1126015366369067090) (lf 16443547845) (lf 16443547845))) (node (node (lf 112711552868493) (lf 3506553) (lf 909834883848290372) (lf 112711552868493)) (node (lf 11879702697) (lf 6715389545532692463640) (lf 11879702697) (lf 11879702697)) (node (lf 185823505596499) (lf 9371864822732938641460) (lf 185823505596499) (lf 185823505596499)) (node (lf 139104933028053) (lf 7748542312855034740744) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 29139004497941) (lf 102265521405980) (lf 29139004497941) (lf 29139004497941)) (node (lf 8120639513) (lf 7822194192156302082076) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 8855392031758801862734) (lf 122609976631447) (lf 122609976631447)) (node (lf 140204578660539) (lf 9002920912068589207564) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 7969714099905612644488) (lf 918833290969448500) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1564849) (lf 963872585442574366) (lf 1564849) (lf 1564849)) (node (lf 8389369885) (lf 1098959681596850196) (lf 8389369885) (lf 8389369885)) (node (lf 3293453) (lf 7231799298206673846292) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9666265043505212620807) (lf 3490121) (lf 945847186716246054) (lf 9666265043505212620807)) (node (lf 89464347826477860678582280) (lf 7895963147455695224848) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 1695823) (lf 918836590108311596) (lf 1695823) (lf 1695823)) (node (lf 16175112365) (lf 9076428662987640897544) (lf 16175112365) (lf 16175112365))) (node (node (lf 43433863553039) (lf 3383707) (lf 9076743951245441122378) (lf 43433863553039)) (node (lf 64325524299827) (lf 837769596450029592) (lf 64325524299827) (lf 64325524299827)) (node (lf 64327403610195) (lf 981886985562701878) (lf 64327403610195) (lf 64327403610195)) (node (lf 8121147447) (lf 7231763265011608305676) (lf 8121147447) (lf 8121147447))) (node (node (lf 7822122132367603810436) (lf 900809546275553310) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16778756283) (lf 7527091322972686172188) (lf 16778756283) (lf 16778756283)) (node (lf 5973385241) (lf 747686057956655112) (lf 5973385241) (lf 5973385241)) (node (lf 16980599005) (lf 9002677718788222386190) (lf 16980599005) (lf 16980599005))) (node (node (lf 103914386137229) (lf 1116992774085738550) (lf 103914386137229) (lf 103914386137229)) (node (lf 46734412128261) (lf 7527046293573482151976) (lf 46734412128261) (lf 46734412128261)) (node (lf 6376087583) (lf 909818394999078950) (lf 6376087583) (lf 6376087583)) (node (lf 3277079) (lf 945837291111596052) (lf 3277079) (lf 3277079)))) (node (node (node (lf 110512261111941) (lf 3277139) (lf 945847188192903206) (lf 110512261111941)) (node (lf 3288702989) (lf 7600959357463881646096) (lf 3288702989) (lf 3288702989)) (node (lf 122609439694991) (lf 8043744281021662281772) (lf 122609439694991) (lf 122609439694991)) (node (lf 17047617742) (lf 7748299118475156291592) (lf 17047617742) (lf 17047617742))) (node (node (lf 113811198697611) (lf 918823943845543952) (lf 9224480056511715786868) (lf 113811198697611)) (node (lf 31339772796951) (lf 9298059816646293913624) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319301) (lf 981897980947415118) (lf 134704470319301) (lf 134704470319301)) (node (lf 1144050661371822262) (lf 6124994649384040972300) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 10256632915856673923078) (lf 927833893154439208) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 12684992669) (lf 7896125283639350624284) (lf 12684992669) (lf 12684992669)) (node (lf 6241869899) (lf 88520082128908) (lf 6241869899) (lf 6241869899)) (node (lf 17114816703) (lf 9002758783581515202574) (lf 17114816703) (lf 17114816703))) (node (node (lf 999887088878010510) (lf 1117002669690388552) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 1753294) (lf 7896026211044618059816) (lf 1753294) (lf 1753294)) (node (lf 14966972575) (lf 134151224066098) (lf 14966972575) (lf 14966972575)) (node (lf 3473693) (lf 945837292588253204) (lf 3473693) (lf 3473693))))) (node (node (node (node (lf 1335429) (lf 3260715) (lf 945838390623223830) (lf 1335429)) (node (lf 160532187643908) (lf 1135026963804553306) (lf 160532187643908) (lf 160532187643908)) (node (lf 120410282221707) (lf 8855364989270316662824) (lf 120410282221707) (lf 120410282221707)) (node (lf 2105565) (lf 1098989367538040865) (lf 2105565) (lf 2105565))) (node (node (lf 24740957888517) (lf 3482023) (lf 1126010965704917042) (lf 24740957888517)) (node (lf 1450033) (lf 6715326495137909162008) (lf 1450033) (lf 1450033)) (node (lf 14027432137) (lf 963872586918969396) (lf 14027432137) (lf 14027432137)) (node (lf 2007157) (lf 882780298319118344) (lf 2007157) (lf 2007157))) (node (node (lf 114908697043081) (lf 963859940656201752) (lf 114908697043081) (lf 114908697043081)) (node (lf 1107986675685179542) (lf 7527028272577902870556) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 12618104422856315822162) (lf 1144050657277231224) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 2056315) (lf 76972793675788) (lf 2056315) (lf 2056315))) (node (node (lf 13745439023113) (lf 102266259660846) (lf 13745439023113) (lf 13745439023113)) (node (lf 516157) (lf 7822230222052832739358) (lf 516157) (lf 516157)) (node (lf 1126020867820241098) (lf 882786895388745748) (lf 1126020867820241098) (lf 1126020867820241098)) (node (lf 3326211) (lf 945833994053369870) (lf 3326211) (lf 3326211)))) (node (node (node (lf 9463472261) (lf 3440961) (lf 945838392099880982) (lf 9463472261)) (node (lf 100066833784994) (lf 6641530507245635469328) (lf 100066833784994) (lf 100066833784994)) (node (lf 112713566560397) (lf 837768498280562732) (lf 112713566560397) (lf 112713566560397)) (node (lf 8121098345) (lf 141304022384744) (lf 8121098345) (lf 8121098345))) (node (node (lf 6346382602072256233604) (lf 3244411) (lf 945863680867319876) (lf 6346382602072256233604)) (node (lf 11879686289) (lf 7895981166252251250712) (lf 11879686289) (lf 11879686289)) (node (lf 120410819158163) (lf 9150539922645040398388) (lf 120410819158163) (lf 120410819158163)) (node (lf 139104664330421) (lf 9224281838754483224584) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 46732801187861) (lf 954852741669879836) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622839) (lf 837765198671888412) (lf 16711622839) (lf 16711622839)) (node (lf 16577716439) (lf 9298140911126400680014) (lf 16577716439) (lf 16577716439)) (node (lf 1135045111048782010) (lf 9076743917160580661260) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 6107160605) (lf 981883685752750132) (lf 6107160605) (lf 6107160605)) (node (lf 1548465) (lf 1135009371282964510) (lf 1548465) (lf 1548465)) (node (lf 14832853149) (lf 747686058896179222) (lf 14832853149) (lf 14832853149)) (node (lf 3293455) (lf 9002686729286012026900) (lf 3293455) (lf 3293455)))) (node (node (node (lf 22541666164743) (lf 3260747) (lf 1125991174495420454) (lf 22541666164743)) (node (lf 101166882300070) (lf 8855211853688846254096) (lf 101166882300070) (lf 101166882300070)) (node (lf 12322848423588720623630) (lf 1135009372222488620) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 16980418733) (lf 6124958618387998687240) (lf 16980418733) (lf 16980418733))) (node (node (lf 43433863667727) (lf 3506559) (lf 9076897073632771997770) (lf 43433863667727)) (node (lf 3825639445) (lf 918836588766134296) (lf 3825639445) (lf 3825639445)) (node (lf 46734814781461) (lf 7896107283534492270646) (lf 46734814781461) (lf 46734814781461)) (node (lf 69826975031351) (lf 9002650696090946486284) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 7822230220957885309060) (lf 981874339568369694) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 4094074909) (lf 954865386053599260) (lf 4094074909) (lf 4094074909)) (node (lf 14564384981) (lf 88519813693448) (lf 14564384981) (lf 14564384981)) (node (lf 16980353213) (lf 675618012786769934) (lf 16980353213) (lf 16980353213))) (node (node (lf 990895282853224596) (lf 112162669617228) (lf 990895282853224596) (lf 990895282853224596)) (node (lf 1459212463857246212) (lf 7527055300772736909352) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 8523604047) (lf 1157559255793827878) (lf 8523604047) (lf 8523604047)) (node (lf 3424537) (lf 1125981278890770452) (lf 3424537) (lf 3424537)))) (node (node (node (lf 110512261243017) (lf 3424597) (lf 1098969576328986662) (lf 110512261243017)) (node (lf 11879686285) (lf 8855337954478412857360) (lf 11879686285) (lf 11879686285)) (node (lf 1695887) (lf 981886985025830958) (lf 1695887) (lf 1695887)) (node (lf 1974385) (lf 6124994647185017716744) (lf 1974385) (lf 1974385))) (node (node (lf 927837190414786698) (lf 1080953530431176720) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 30239992635415) (lf 8855364980474223640600) (lf 30239992635415) (lf 30239992635415)) (node (lf 119311307415701) (lf 963886880972783700) (lf 119311307415701) (lf 119311307415701)) (node (lf 2039929) (lf 7748308127873434304524) (lf 2039929) (lf 2039929))) (node (node (lf 87421443301523) (lf 1116985077504344104) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309039) (lf 8043735265026314502172) (lf 4228309039) (lf 4228309039)) (node (lf 6376087627) (lf 725162012908371982) (lf 6376087627) (lf 6376087627)) (node (lf 1056895) (lf 909805195020877838) (lf 1056895) (lf 1056895))) (node (node (lf 1318945) (lf 954875282128011340) (lf 1318945) (lf 1318945)) (node (lf 12101460473106039078920) (lf 981886984623177768) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 778329) (lf 909834887673495620) (lf 778329) (lf 778329)) (node (lf 3440927) (lf 1098959680724336660) (lf 3440927) (lf 3440927))))) (node (node (node (node (lf 89070240874628) (lf 3522863) (lf 1125982378402398230) (lf 89070240874628)) (node (lf 25841275035655) (lf 1135043456478969976) (lf 25841275035655) (lf 25841275035655)) (node (lf 119860593516682) (lf 9298113868637915480104) (lf 119860593516682) (lf 119860593516682)) (node (lf 1712289) (lf 1126010968322555978) (lf 1712289) (lf 1712289))) (node (node (lf 9887797121271134789636) (lf 3277173) (lf 1126015363751493682) (lf 9887797121271134789636)) (node (lf 7583703087) (lf 6346436649659320827928) (lf 7583703087) (lf 7583703087)) (node (lf 14027399313) (lf 1135009372759359540) (lf 14027399313) (lf 14027399313)) (node (lf 68727329169461) (lf 1098953083654127624) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 7674638256168252850312) (lf 1134996726496591896) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3825655849) (lf 8043537106642709839900) (lf 3825655849) (lf 3825655849)) (node (lf 14564384979) (lf 8855392028460266979400) (lf 14564384979) (lf 14564384979)) (node (lf 140204713140467) (lf 7453367388276404027404) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 84628054252200188107210760) (lf 963865988708352046) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 499761) (lf 7379517371482252951582) (lf 499761) (lf 499761)) (node (lf 6241869901) (lf 909808497246945300) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1098956382189453326) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 1098960780235964438) (lf 13221601413)) (node (lf 3825541159) (lf 6346391609265000529936) (lf 3825541159) (lf 3825541159)) (node (lf 14027432133) (lf 9150395803058917769260) (lf 14027432133) (lf 14027432133)) (node (lf 8121032745) (lf 5239505895649074839560) (lf 8121032745) (lf 8121032745))) (node (node (lf 7527046286980775231620) (lf 3375485) (lf 1098986069003403332) (lf 7527046286980775231620)) (node (lf 16174686353) (lf 6715425574329711493144) (lf 16174686353) (lf 16174686353)) (node (lf 133605361344659) (lf 9371927873127721943092) (lf 133605361344659) (lf 133605361344659)) (node (lf 9150688575524852891828) (lf 9224317867551502254088) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 99516339626131) (lf 1116982328255512604) (lf 99516339626131) (lf 99516339626131)) (node (lf 12416524441) (lf 7379508363183486566428) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571222) (lf 9298239994716249522262) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 14020102025499227619420) (lf 9224470992137856385036) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 18925436958) (lf 1144013272338382900) (lf 18925436958) (lf 18925436958)) (node (lf 1515681) (lf 7896107270340352737310) (lf 1515681) (lf 1515681)) (node (lf 16980353229) (lf 945844442500841494) (lf 16980353229) (lf 16980353229)) (node (lf 3457297) (lf 7453232284685629177876) (lf 3457297) (lf 3457297)))) (node (node (node (lf 40133852274697) (lf 3440973) (lf 9002893904764476096550) (lf 40133852274697)) (node (lf 101166882300040) (lf 7822230214356251344912) (lf 101166882300040) (lf 101166882300040)) (node (lf 14027448523) (lf 7896125292435443646508) (lf 14027448523) (lf 14027448523)) (node (lf 138554573095084) (lf 7748272096877392019464) (lf 138554573095084) (lf 138554573095084))) (node (node (lf 9961593105864873598982) (lf 734173610343907344) (lf 1108000964973756498) (lf 9961593105864873598982)) (node (lf 103366442524820) (lf 1080966175351767064) (lf 103366442524820) (lf 103366442524820)) (node (lf 102762974726248130400632852) (lf 981894682412531784) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 136905775538359) (lf 666609714020384780) (lf 136905775538359) (lf 136905775538359))) (node (node (lf 47830836387863) (lf 1144003926154002462) (lf 47830836387863) (lf 47830836387863)) (node (lf 8389107741) (lf 1135009371148746780) (lf 8389107741) (lf 8389107741)) (node (lf 14564368585) (lf 725160913262510092) (lf 14564368585) (lf 14564368585)) (node (lf 14093889002893577470014) (lf 9002686725987477143566) (lf 14093889002893577470014) (lf 14093889002893577470014))) (node (node (lf 2080563215) (lf 119859251011674) (lf 2080563215) (lf 2080563215)) (node (lf 954875284611965060) (lf 7822230227550390878248) (lf 954875284611965060) (lf 954875284611965060)) (node (lf 14967070935) (lf 107762944606258) (lf 14967070935) (lf 14967070935)) (node (lf 3195163) (lf 9002893894868871446548) (lf 3195163) (lf 3195163)))) (node (node (node (lf 900812294652502148) (lf 3473751) (lf 9224471006431507546150) (lf 900812294652502148)) (node (lf 3288719399) (lf 8855391997673941401616) (lf 3288719399) (lf 3288719399)) (node (lf 5436465225) (lf 8855337970971087274030) (lf 5436465225) (lf 5436465225)) (node (lf 13577380161131920359472) (lf 7748308125674411048968) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 9346855575561) (lf 734172511369134104) (lf 9346855575561) (lf 9346855575561)) (node (lf 65424633159703) (lf 8855401009271242670104) (lf 65424633159703) (lf 65424633159703)) (node (lf 134705007206549) (lf 1135023666813173844) (lf 134705007206549) (lf 134705007206549)) (node (lf 113643749955258445950812216) (lf 9224047653772882788364) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 118208171548823) (lf 810742501865848876) (lf 118208171548823) (lf 118208171548823)) (node (lf 8523341871) (lf 6715371534432717832222) (lf 8523341871) (lf 8523341871)) (node (lf 8255135819) (lf 1157532865903755278) (lf 8255135819) (lf 8255135819)) (node (lf 2105599) (lf 1107963581577969678) (lf 2105599) (lf 2105599))) (node (node (lf 270353) (lf 1080977171206242382) (lf 270353) (lf 270353)) (node (lf 13490495625) (lf 7600959370658021179432) (lf 13490495625) (lf 13490495625)) (node (lf 761889) (lf 945863682545041476) (lf 761889) (lf 761889)) (node (lf 3178789) (lf 9224470996535902896148) (lf 3178789) (lf 3178789))))) (node (node (node (node (lf 73733) (lf 3277107) (lf 9002893895968383074326) (lf 73733)) (node (lf 2751782919) (lf 6346364587667236257808) (lf 2751782919) (lf 2751782919)) (node (lf 42336231399437) (lf 9298122875837170237480) (lf 42336231399437) (lf 42336231399437)) (node (lf 1990819) (lf 1098993765584617505) (lf 1990819) (lf 1990819))) (node (node (lf 112710479093899) (lf 3375481) (lf 1108019656671526962) (lf 112710479093899)) (node (lf 3288670225) (lf 7822176175558769311768) (lf 3288670225) (lf 3288670225)) (node (lf 50033618231379) (lf 8855337974269622157364) (lf 50033618231379) (lf 50033618231379)) (node (lf 1675407238955171892) (lf 7748515291257270468616) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 14161207443) (lf 774708756574732316) (lf 14161207443) (lf 14161207443)) (node (lf 3825639449) (lf 6715389547731715719196) (lf 3825639449) (lf 3825639449)) (node (lf 14564384919) (lf 9298239987019668127816) (lf 14564384919) (lf 14564384919)) (node (lf 139105067229371) (lf 9076680866765797359628) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 119307280507029) (lf 1144009973803499566) (lf 119307280507029) (lf 119307280507029)) (node (lf 1056817) (lf 900822190659272734) (lf 1056817) (lf 1056817)) (node (lf 8389369941) (lf 88520618999828) (lf 8389369941) (lf 8389369941)) (node (lf 3178761) (lf 9224470993237368012814) (lf 3178761) (lf 3178761)))) (node (node (node (lf 2617319431) (lf 3293509) (lf 9224470997635414523926) (lf 2617319431)) (node (lf 3288670217) (lf 6641584550441164013584) (lf 3288670217) (lf 3288670217)) (node (lf 121509793800333) (lf 7822239236948668891180) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129453998121) (lf 7453115184498247565320) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 25839664226311) (lf 3473789) (lf 9224471022924181962820) (lf 25839664226311)) (node (lf 20535754803) (lf 7822230218754297856024) (lf 20535754803) (lf 20535754803)) (node (lf 1089990970819895442) (lf 918836590779400246) (lf 1089990970819895442) (lf 1089990970819895442)) (node (lf 8523817079) (lf 9224479997138087886856) (lf 8523817079) (lf 8523817079))) (node (node (lf 117110136316053) (lf 783715955963707422) (lf 117110136316053) (lf 117110136316053)) (node (lf 12752224443) (lf 8043591149838238384156) (lf 12752224443) (lf 12752224443)) (node (lf 8120901719) (lf 630578723279699976) (lf 8120901719) (lf 8120901719)) (node (lf 14020102025498824769596) (lf 7231790287708884205582) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 6241361941) (lf 954863187500105782) (lf 6241361941) (lf 6241361941)) (node (lf 9445588753034933305504) (lf 9150666011339979096094) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1826911) (lf 1107967980363235350) (lf 1826911) (lf 1826911)) (node (lf 3277077) (lf 9076545763175022510100) (lf 3277077) (lf 3277077)))) (node (node (node (lf 79791760605869319544422404) (lf 3457359) (lf 909818391173873702) (lf 79791760605869319544422404)) (node (lf 2441260) (lf 954865385248292880) (lf 2441260) (lf 2441260)) (node (lf 14966972619) (lf 8043735273822407524396) (lf 14966972619) (lf 14966972619)) (node (lf 17114734799) (lf 6124985639985762959368) (lf 17114734799) (lf 17114734799))) (node (node (lf 96217938927759) (lf 810737552788455440) (lf 9224480037820018114642) (lf 96217938927759)) (node (lf 134153036538004) (lf 7822320290746845429784) (lf 134153036538004) (lf 134153036538004)) (node (lf 119311307530389) (lf 981896881435787340) (lf 119311307530389) (lf 119311307530389)) (node (lf 140204310421719) (lf 666609717644263436) (lf 140204310421719) (lf 140204310421719))) (node (node (lf 30238650327047) (lf 819747502097350696) (lf 30238650327047) (lf 30238650327047)) (node (lf 16980091067) (lf 7896107269240841109532) (lf 16980091067) (lf 16980091067)) (node (lf 14564270233) (lf 88520081686540) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 7231871352502177021966) (lf 17114816759) (lf 17114816759))) (node (node (lf 6375596047) (lf 139650460311678) (lf 6375596047) (lf 6375596047)) (node (lf 14430101705) (lf 837769597523771432) (lf 14430101705) (lf 14430101705)) (node (lf 14967038159) (lf 115459526115378) (lf 14967038159) (lf 14967038159)) (node (lf 3326235) (lf 909808495569223700) (lf 3326235) (lf 3326235)))) (node (node (node (lf 13624270987) (lf 3408225) (lf 107759119401010) (lf 13624270987)) (node (lf 97318524477583) (lf 6641530511643681980440) (lf 97318524477583) (lf 97318524477583)) (node (lf 5436448785) (lf 7527091336166825705524) (lf 5436448785) (lf 5436448785)) (node (lf 16174948529) (lf 747672308289945608) (lf 16174948529) (lf 16174948529))) (node (node (lf 82209907356971112272592904) (lf 783715955561054232) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 135802102669479) (lf 837756402578735132) (lf 135802102669479) (lf 135802102669479)) (node (lf 9003002018649834406036) (lf 1080983769819512922) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905775554745) (lf 7748380185467472363532) (lf 136905775554745) (lf 136905775554745))) (node (node (lf 118209782145171) (lf 918828892922937388) (lf 118209782145171) (lf 118209782145171)) (node (lf 12819325087) (lf 837764099294461982) (lf 12819325087) (lf 12819325087)) (node (lf 122610245066955) (lf 141296774479886) (lf 122610245066955) (lf 122610245066955)) (node (lf 3162371) (lf 882783599270068238) (lf 3162371) (lf 3162371))) (node (node (lf 1319057) (lf 1117009266760155220) (lf 1319057) (lf 1319057)) (node (lf 972891882211803272) (lf 9150485872852442087464) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 106390194915959185433296928) (lf 1098986072023400516) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309861) (lf 7453232285785140805654) (lf 3309861) (lf 3309861)))))) (node (node (node (node (node (lf 17314136068) (lf 3162411) (lf 9224119716864478986262) (lf 17314136068)) (node (lf 3557138437) (lf 1144031964036055126) (lf 3557138437) (lf 3557138437)) (node (lf 181425459003467) (lf 7896125290236420390952) (lf 181425459003467) (lf 181425459003467)) (node (lf 1826977) (lf 1157540566511796298) (lf 1826977) (lf 1826977))) (node (node (lf 24740957921293) (lf 3539297) (lf 111057654333490) (lf 24740957921293)) (node (lf 11745419407) (lf 7895909108658213191704) (lf 11745419407) (lf 11745419407)) (node (lf 14027448521) (lf 918836590645182516) (lf 14027448521) (lf 14027448521)) (node (lf 16577880275) (lf 9002758780282980319240) (lf 16577880275) (lf 16577880275))) (node (node (lf 114908697059469) (lf 918823944382414872) (lf 114908697059469) (lf 114908697059469)) (node (lf 855785096552431766) (lf 6715371533333206204444) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 48934106587159) (lf 1135039059975962736) (lf 48934106587159) (lf 48934106587159)) (node (lf 9445854497302812229816) (lf 882782497342373900) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 963870386419859607) (lf 1144008874291871788) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 12819226783) (lf 837768497341038622) (lf 12819226783) (lf 12819226783)) (node (lf 999920078253867210) (lf 747678910661312532) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 3285391) (lf 9002920913168100835342) (lf 3285391) (lf 3285391)))) (node (node (node (lf 172037) (lf 3350935) (lf 9002920917566147346454) (lf 172037)) (node (lf 10846928735012546469894) (lf 9297843639466133225488) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 114912724082829) (lf 9372062974519473537064) (lf 114912724082829) (lf 114912724082829)) (node (lf 974953) (lf 1157562557281550418) (lf 974953) (lf 974953))) (node (node (lf 112710479093893) (lf 3539321) (lf 9002920942854914785348) (lf 112710479093893)) (node (lf 11879702673) (lf 7379472332187444281368) (lf 11879702673) (lf 11879702673)) (node (lf 120410953392339) (lf 7822347327737772490804) (lf 120410953392339) (lf 120410953392339)) (node (lf 139104933028021) (lf 909801898499457032) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 46731190542357) (lf 900809546141335580) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416639157) (lf 7895981168451274506268) (lf 12416639157) (lf 12416639157)) (node (lf 16577650899) (lf 9150539936938691559502) (lf 16577650899) (lf 16577650899)) (node (lf 1144052860663513306) (lf 9076707888363561631756) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 7969822190145161576596) (lf 927840490224205876) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1564833) (lf 981886983952089118) (lf 1564833) (lf 1564833)) (node (lf 14832853205) (lf 1107974028952256532) (lf 14832853205) (lf 14832853205)) (node (lf 3326221) (lf 7453160227091591118868) (lf 3326221) (lf 3326221)))) (node (node (node (lf 1122313) (lf 3539273) (lf 91266444836902) (lf 1122313)) (node (lf 97318121824393) (lf 9297915697060171284496) (lf 97318121824393) (lf 97318121824393)) (node (lf 44535523139599) (lf 963872586382098476) (lf 44535523139599) (lf 44535523139599)) (node (lf 16980517069) (lf 9224002615577585745928) (lf 16980517069) (lf 16980517069))) (node (node (lf 25840603750407) (lf 3408255) (lf 1098989367538286666) (lf 25840603750407)) (node (lf 3557187605) (lf 7379517368183718068248) (lf 3557187605) (lf 3557187605)) (node (lf 51132995625029) (lf 1080966177365033014) (lf 51132995625029) (lf 51132995625029)) (node (lf 66528440148023) (lf 7453124193896525578252) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 7822230220957885309074) (lf 927831144039825438) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16778772667) (lf 900822190525055004) (lf 16778772667) (lf 16778772667)) (node (lf 8120901705) (lf 88519813251080) (lf 8120901705) (lf 8120901705)) (node (lf 16980598973) (lf 9076464695083194810382) (lf 16980598973) (lf 16980598973))) (node (node (lf 121506572181645) (lf 1135007172595253302) (lf 121506572181645) (lf 121506572181645)) (node (lf 11953868503918762827780) (lf 7822194198753371848744) (lf 11953868503918762827780) (lf 11953868503918762827780)) (node (lf 6376054863) (lf 1157536166049300518) (lf 6376054863) (lf 6376054863)) (node (lf 3293463) (lf 81370840186900) (lf 3293463) (lf 3293463)))) (node (node (node (lf 92919001391241) (lf 3293523) (lf 9002956955159259398182) (lf 92919001391241)) (node (lf 499757) (lf 7822320286348798918672) (lf 499757) (lf 499757)) (node (lf 13893197967) (lf 9371909854331165917228) (lf 13893197967) (lf 13893197967)) (node (lf 17047617710) (lf 666607518621007880) (lf 17047617710) (lf 17047617710))) (node (node (lf 113811198828687) (lf 927831143100301328) (lf 113811198828687) (lf 113811198828687)) (node (lf 65424767508503) (lf 9371846792941266337816) (lf 65424767508503) (lf 65424767508503)) (node (lf 117112149942421) (lf 1080977172749746254) (lf 117112149942421) (lf 117112149942421)) (node (lf 1117028513516011702) (lf 675616913275142156) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 10256777031044749778950) (lf 954855490918711336) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 16980091053) (lf 8043699236229295472668) (lf 16980091053) (lf 16980091053)) (node (lf 8255152219) (lf 1098966829160628236) (lf 8255152219) (lf 8255152219)) (node (lf 17114783967) (lf 9076545759876487626766) (lf 17114783967) (lf 17114783967))) (node (node (lf 999903581619609750) (lf 1135017068199903304) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 1646665) (lf 9150404808059149271080) (lf 1646665) (lf 1646665)) (node (lf 17114587295) (lf 135247849472033) (lf 17114587295) (lf 17114587295)) (node (lf 3490077) (lf 9002956945263654748180) (lf 3490077) (lf 3490077))))) (node (node (node (node (lf 1204363) (lf 3309867) (lf 82470351814678) (lf 1204363)) (node (lf 160532187676676) (lf 1144034163059310682) (lf 160532187676676) (lf 160532187676676)) (node (lf 119860593524939) (lf 9298086847040151207976) (lf 119860593524939) (lf 119860593524939)) (node (lf 1810593) (lf 1098989370558283850) (lf 1810593) (lf 1810593))) (node (node (lf 42334217805837) (lf 3506545) (lf 115455700910130) (lf 42334217805837)) (node (lf 3288719405) (lf 837756402310299672) (lf 3288719405) (lf 3288719405)) (node (lf 16174948557) (lf 981886985428484148) (lf 16174948557) (lf 16174948557)) (node (lf 68727597867093) (lf 909801896485994504) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 6493974569610265067656) (lf 981874339165716504) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107989974220062870) (lf 7600815248872875294748) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 12617996333166656897046) (lf 7822347338732888768584) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 69827377979483) (lf 1098955282677383180) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 84626873552489231146975240) (lf 900815593925050414) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 516153) (lf 8043591150937750011934) (lf 516153) (lf 516153)) (node (lf 1126021967331868874) (lf 882794047583322132) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3350935) (lf 9002956941965119864846) (lf 3350935) (lf 3350935)))) (node (node (node (lf 10000343173) (lf 3473729) (lf 9002956946363166375958) (lf 10000343173)) (node (lf 100067236438178) (lf 837755302261784592) (lf 100067236438178) (lf 100067236438178)) (node (lf 14832738507) (lf 7527082324569524437036) (lf 14832738507) (lf 14832738507)) (node (lf 7584161865) (lf 1108019656671526945) (lf 7584161865) (lf 7584161865))) (node (node (lf 7526974222789667537028) (lf 3277179) (lf 9002956971651933814852) (lf 7526974222789667537028)) (node (lf 16174686381) (lf 8043555118842196099096) (lf 16174686381) (lf 16174686381)) (node (lf 133605361377491) (lf 9371900851529957670964) (lf 133605361377491) (lf 133605361377491)) (node (lf 9298276040563618513108) (lf 945830695518486536) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 10182981059645284720644) (lf 963859940924637212) (lf 10182981059645284720644) (lf 10182981059645284720644)) (node (lf 12416622761) (lf 7379481341585722294300) (lf 12416622761) (lf 12416622761)) (node (lf 14967038103) (lf 9298239990318203011150) (lf 14967038103) (lf 14967038103)) (node (lf 1144052310303523002) (lf 1098955282677825548) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 18924945436) (lf 1080962877555081268) (lf 18924945436) (lf 18924945436)) (node (lf 1548449) (lf 1144016570537721886) (lf 1548449) (lf 1548449)) (node (lf 14832804045) (lf 88520752775190) (lf 14832804045) (lf 14832804045)) (node (lf 3375377) (lf 9076473705580984451092) (lf 3375377) (lf 3375377)))) (node (node (node (lf 40133852209159) (lf 3293515) (lf 7453367402570055188518) (lf 40133852209159)) (node (lf 96768366002312) (lf 7379481334988652527632) (lf 96768366002312) (lf 96768366002312)) (node (lf 12322848423588720623630) (lf 1144016571477245996) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 15369609389) (lf 639585917232857096) (lf 15369609389) (lf 15369609389))) (node (node (lf 9961448981879765196806) (lf 3539327) (lf 9224471026222716846154) (lf 9961448981879765196806)) (node (lf 7852171285) (lf 954865385785163800) (lf 7852171285) (lf 7852171285)) (node (lf 64327135158293) (lf 9371846809433940754486) (lf 64327135158293) (lf 64327135158293)) (node (lf 7986667575) (lf 9076437672385918910476) (lf 7986667575) (lf 7986667575))) (node (node (lf 1237015) (lf 1080953531370700830) (lf 1237015) (lf 1237015)) (node (lf 8389107765) (lf 981886983817871388) (lf 8389107765) (lf 8389107765)) (node (lf 14564384969) (lf 1098966828892192776) (lf 14564384969) (lf 14564384969)) (node (lf 9445872513900345000124) (lf 7453160223793056235534) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 990895282853224588) (lf 113262181245006) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 117111747322053) (lf 6715425583125804515368) (lf 117111747322053) (lf 117111747322053)) (node (lf 6375989279) (lf 1107976778603741222) (lf 6375989279) (lf 6375989279)) (node (lf 3473689) (lf 7453367392674450538516) (lf 3473689) (lf 3473689)))) (node (node (node (lf 756688309946753156) (lf 3539285) (lf 1107976775717945382) (lf 756688309946753156)) (node (lf 12684992653) (lf 9150485859658302554128) (lf 12684992653) (lf 12684992653)) (node (lf 14966972559) (lf 1080966176828162094) (lf 14966972559) (lf 14966972559)) (node (lf 62129454063665) (lf 675614714251886600) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 927837191354318991) (lf 1116982327450206224) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 65424633258023) (lf 7896161310237346398232) (lf 65424633258023) (lf 65424633258023)) (node (lf 134704738771093) (lf 981901279482298452) (lf 134704738771093) (lf 134704738771093)) (node (lf 66528440393833) (lf 675616916899020812) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 100615582834835) (lf 1134999476013858856) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228309023) (lf 8855392004271011168284) (lf 4228309023) (lf 4228309023)) (node (lf 67626072694859) (lf 747686058359308302) (lf 67626072694859) (lf 67626072694859)) (node (lf 1056893) (lf 945833992576712718) (lf 1056893) (lf 1056893))) (node (node (lf 270367) (lf 1080976071694614604) (lf 270367) (lf 270367)) (node (lf 12101532535098593320968) (lf 1080966176425508904) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 778321) (lf 1157536168062566468) (lf 778321) (lf 778321)) (node (lf 3473695) (lf 1107966880113295380) (lf 3473695) (lf 3473695))))) (node (node (node (node (lf 1089541) (lf 3162419) (lf 7453367393773962166294) (lf 1089541)) (node (lf 3154452519) (lf 1144050655733727352) (lf 3154452519) (lf 3154452519)) (node (lf 1679437) (lf 9371900844932887904296) (lf 1679437) (lf 1679437)) (node (lf 9445732885817342951584) (lf 1157562556744679498) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 86321394720907) (lf 3309941) (lf 134148204068914) (lf 86321394720907)) (node (lf 3288703017) (lf 6641584554839210524696) (lf 3288703017) (lf 3288703017)) (node (lf 16174948497) (lf 1144016572014116916) (lf 16174948497) (lf 16174948497)) (node (lf 1675407239156768852) (lf 1107960283043086344) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 7674638256168252833928) (lf 1144003925751349272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 3825655833) (lf 9297915703657241051164) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 9298113886230101524552) (lf 135804250415315) (lf 135804250415315)) (node (lf 140204713140443) (lf 7748515293456293724172) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 84628054252200188107194376) (lf 981880387217866798) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 466993) (lf 7822239229252087496734) (lf 466993) (lf 466993)) (node (lf 8389369947) (lf 945837291111456788) (lf 8389369947) (lf 8389369947)) (node (lf 3547567) (lf 1107963581578412046) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221666949) (lf 3178821) (lf 1107967979624923158) (lf 13221666949)) (node (lf 2751782921) (lf 837756401773428752) (lf 2751782921) (lf 2751782921)) (node (lf 114912724033677) (lf 9297969755648862617644) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047028777) (lf 6124949611188743929864) (lf 7047028777) (lf 7047028777))) (node (node (lf 7527046286980976582788) (lf 3391869) (lf 1107993268392362052) (lf 7527046286980976582788)) (node (lf 168228903354419) (lf 837768496938385432) (lf 168228903354419) (lf 168228903354419)) (node (lf 1089990970954121427) (lf 9150666023434607001652) (lf 1089990970954121427) (lf 1089990970954121427)) (node (lf 9298262528114529304756) (lf 1098953083654569992) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 117108525670547) (lf 1134996726765027356) (lf 117108525670547) (lf 117108525670547)) (node (lf 16711622825) (lf 7527082315773431414812) (lf 16711622825) (lf 16711622825)) (node (lf 1777753) (lf 9298276037806919712880) (lf 1777753) (lf 1777753)) (node (lf 14020102025499227619388) (lf 5534689832924518449166) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 1286173) (lf 102266796531766) (lf 1286173) (lf 1286173)) (node (lf 2105529) (lf 8855337962174994251806) (lf 2105529) (lf 2105529)) (node (lf 14832738461) (lf 88520753217558) (lf 14832738461) (lf 14832738461)) (node (lf 3490065) (lf 7748380189865518874644) (lf 3490065) (lf 3490065)))) (node (node (node (lf 40134926016521) (lf 3457357) (lf 9076680881059448520742) (lf 40134926016521)) (node (lf 19998818348) (lf 8855247882485865283600) (lf 19998818348) (lf 19998818348)) (node (lf 1712335) (lf 8043699245025388494892) (lf 1712335) (lf 1712335)) (node (lf 131956697825452) (lf 639585920856735752) (lf 131956697825452) (lf 131956697825452))) (node (node (lf 87420906365067) (lf 756694357259911184) (lf 1126015363751673938) (lf 87420906365067)) (node (lf 134153036562613) (lf 1116994972370796568) (lf 134153036562613) (lf 134153036562613)) (node (lf 102762974726246480931749908) (lf 1080973874214862920) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 140204444672215) (lf 7231790286609372577804) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 30238247673863) (lf 774711505823563816) (lf 30238247673863) (lf 30238247673863)) (node (lf 12685107381) (lf 1144016570403504156) (lf 12685107381) (lf 12685107381)) (node (lf 16711885013) (lf 666609719321985036) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 9076473702282449567758) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 4228112407) (lf 131953878917232) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878649892996) (lf 7896017203845363302440) (lf 1026932878649892996) (lf 1026932878649892996)) (node (lf 14967070927) (lf 107760797122610) (lf 14967070927) (lf 14967070927)) (node (lf 3244315) (lf 9076680871163843870740) (lf 3244315) (lf 3244315)))) (node (node (node (lf 900812294652559497) (lf 3244383) (lf 9224480013630762303526) (lf 900812294652559497)) (node (lf 4228243495) (lf 9298239956233342550032) (lf 4228243495) (lf 4228243495)) (node (lf 7583965263) (lf 9150485876150976970798) (lf 7583965263) (lf 7583965263)) (node (lf 13577380161131920359472) (lf 675614717875765256) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 44531361882121) (lf 734173610880778264) (lf 44531361882121) (lf 44531361882121)) (node (lf 93694038668630720082395158) (lf 9298239960631389061144) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 134704470204565) (lf 981902378993926230) (lf 134704470204565) (lf 134704470204565)) (node (lf 113643749955258445145505848) (lf 747674507313201164) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 118209782161559) (lf 819749701120606252) (lf 118209782161559) (lf 118209782161559)) (node (lf 8523341855) (lf 7379454321087469649950) (lf 8523341855) (lf 8523341855)) (node (lf 121510733439179) (lf 909815644944941070) (lf 121510733439179) (lf 121510733439179)) (node (lf 2105597) (lf 1125977980355887118) (lf 2105597) (lf 2105597))) (node (node (lf 1319071) (lf 963886879429279828) (lf 1319071) (lf 1319071)) (node (lf 14027399305) (lf 7822320299542938452008) (lf 14027399305) (lf 14027399305)) (node (lf 729169) (lf 107762944901188) (lf 729169) (lf 729169)) (node (lf 3195173) (lf 9224480003735157653524) (lf 3195173) (lf 3195173))))) (node (node (node (node (lf 4630585349) (lf 3309875) (lf 9076680872263355498518) (lf 4630585349)) (node (lf 30239724199943) (lf 7379382255796850196496) (lf 30239724199943) (lf 30239724199943)) (node (lf 12249052440094493458444) (lf 9371909852132142661672) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16242213026) (lf 1098993766457311314) (lf 16242213026) (lf 16242213026))) (node (node (lf 112711552835723) (lf 3408249) (lf 1126034055449444402) (lf 112711552835723)) (node (lf 7583703081) (lf 7895963151853741735960) (lf 7583703081) (lf 7583703081)) (node (lf 1522266157846528083) (lf 9371846808334429126708) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 139104933028083) (lf 882780300735184904) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 115458788458643) (lf 783715955829489692) (lf 115458788458643) (lf 115458788458643)) (node (lf 8120639541) (lf 837764099160244252) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415255) (lf 8043735291414593568844) (lf 135804250415255) (lf 135804250415255)) (node (lf 139105067032763) (lf 9224254819355742208012) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 119307280507017) (lf 819754099167117364) (lf 119307280507017) (lf 119307280507017)) (node (lf 96718788214909369626001440) (lf 918836589168787486) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 6241820701) (lf 141297177133076) (lf 6241820701) (lf 6241820701)) (node (lf 3211529) (lf 9224480000436622770190) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1543626759) (lf 3342661) (lf 9224480004834669281302) (lf 1543626759)) (node (lf 7046832169) (lf 7379454313390888255504) (lf 7046832169) (lf 7046832169)) (node (lf 13758931085) (lf 7896026213243641315372) (lf 13758931085) (lf 13758931085)) (node (lf 66527500509225) (lf 7748263089678137262088) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 43431850270727) (lf 3506557) (lf 9224480030123436720196) (lf 43431850270727)) (node (lf 1482805) (lf 7896017195049270280216) (lf 1482805) (lf 1482805)) (node (lf 1089990970954113170) (lf 927843790034157622) (lf 1089990970954113170) (lf 1089990970954113170)) (node (lf 69827109511255) (lf 5460875833932270125068) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 117108525670533) (lf 810737553727979550) (lf 117108525670533) (lf 117108525670533)) (node (lf 137451705696443) (lf 9371756723147742019612) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973401625) (lf 725157614459142152) (lf 5973401625) (lf 5973401625)) (node (lf 16980599029) (lf 7453151216593801478158) (lf 16980599029) (lf 16980599029))) (node (node (lf 4093878285) (lf 963870386754863158) (lf 4093878285) (lf 4093878285)) (node (lf 1613893) (lf 9372062969021915398174) (lf 1613893) (lf 1613893)) (node (lf 6376087639) (lf 91262820859937) (lf 6376087639) (lf 6376087639)) (node (lf 3293461) (lf 9224119715764967358484) (lf 3293461) (lf 3293461)))) (node (node (node (lf 84122371432581) (lf 3162451) (lf 9002920926362240368678) (lf 84122371432581)) (node (lf 2441262) (lf 981886983012565008) (lf 2441262) (lf 2441262)) (node (lf 1695947) (lf 9150539918246993887276) (lf 1695947) (lf 1695947)) (node (lf 17114734767) (lf 666607514997129224) (lf 17114734767) (lf 17114734767))) (node (node (lf 113810124972175) (lf 819744752043212816) (lf 1108019656671527016) (lf 113810124972175)) (node (lf 1098981675520925844) (lf 7896107267041817853976) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 121510330785989) (lf 1080976073238118476) (lf 121510330785989) (lf 121510330785989)) (node (lf 135805995245751) (lf 9002677717688710758412) (lf 135805995245751) (lf 135805995245751))) (node (node (lf 47830836371463) (lf 102265857007656) (lf 47830836371463) (lf 47830836371463)) (node (lf 12685058221) (lf 8855337961075482624028) (lf 12685058221) (lf 12685058221)) (node (lf 16711884953) (lf 882794047046451212) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889951) (lf 7453232281387094294542) (lf 140204578889951) (lf 140204578889951))) (node (node (lf 6375858207) (lf 927851485340483656) (lf 6375858207) (lf 6375858207)) (node (lf 14362984648) (lf 7379517376979811090472) (lf 14362984648) (lf 14362984648)) (node (lf 17114587351) (lf 141301337702450) (lf 17114587351) (lf 17114587351)) (node (lf 3375389) (lf 9002920916466635718676) (lf 3375389) (lf 3375389)))) (node (node (node (lf 111060205011083) (lf 3440993) (lf 1098986069003108402) (lf 111060205011083)) (node (lf 11879702695) (lf 837755302798655512) (lf 11879702695) (lf 11879702695)) (node (lf 7583965257) (lf 7822239241346715402292) (lf 7583965257) (lf 7583965257)) (node (lf 16577896691) (lf 7231871349203642138632) (lf 16577896691) (lf 16577896691))) (node (node (lf 82209907429036952849072140) (lf 810737553325326360) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 135802102669463) (lf 7379409283991684235292) (lf 135802102669463) (lf 135802102669463)) (node (lf 9002984002601856041108) (lf 1117012566838542426) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 136905775325369) (lf 747674510937079820) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 118209782210711) (lf 954857689941966892) (lf 118209782210711) (lf 118209782210711)) (node (lf 17114325179) (lf 7527046288075924013086) (lf 17114325179) (lf 17114325179)) (node (lf 138003676356819) (lf 1098966829294845966) (lf 138003676356819) (lf 138003676356819)) (node (lf 3195139) (lf 9076680867865308987406) (lf 3195139) (lf 3195139))) (node (node (lf 1368227) (lf 1135023665269669972) (lf 1368227) (lf 1368227)) (node (lf 1663051) (lf 9298059825442386935848) (lf 1663051) (lf 1663051)) (node (lf 1827037) (lf 1107993268392067105) (lf 1827037) (lf 1827037)) (node (lf 3326245) (lf 7748380190965030502422) (lf 3326245) (lf 3326245)))))) (node (node (node (node (node (lf 1138821) (lf 3195179) (lf 882787994900512790) (lf 1138821)) (node (lf 160532187676712) (lf 1080983768276009050) (lf 160532187676712) (lf 160532187676712)) (node (lf 181425459019851) (lf 8043699242826365239336) (lf 181425459019851) (lf 181425459019851)) (node (lf 1810649) (lf 111061479784522) (lf 1810649) (lf 1810649))) (node (node (lf 42333143965709) (lf 3285391) (lf 1098989367538040882) (lf 42333143965709)) (node (lf 12819226767) (lf 6198817661073102192664) (lf 12819226767) (lf 12819226767)) (node (lf 16174948559) (lf 927843789899939892) (lf 16174948559) (lf 16174948559)) (node (lf 16846315731) (lf 9076545756577952743432) (lf 16846315731) (lf 16846315731))) (node (node (lf 114908697059465) (lf 927831143637172248) (lf 114908697059465) (lf 114908697059465)) (node (lf 1107989974287311014) (lf 837761900136955932) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 65426781003799) (lf 1144046259230720112) (lf 65426781003799) (lf 65426781003799)) (node (lf 1153058410315055288) (lf 909804095509250060) (lf 1153058410315055288) (lf 1153058410315055288))) (node (node (lf 963870386419851410) (lf 810743601377476654) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 17114325167) (lf 7379508364282998194206) (lf 17114325167) (lf 17114325167)) (node (lf 1126021967399051474) (lf 1157516373631746068) (lf 1126021967399051474) (lf 1126021967399051474)) (node (lf 3293443) (lf 9076707889463073259534) (lf 3293443) (lf 3293443)))) (node (node (node (lf 4630683653) (lf 3375425) (lf 9076707893861119770646) (lf 4630683653)) (node (lf 100617059377319) (lf 5829873768000938803216) (lf 100617059377319) (lf 100617059377319)) (node (lf 121509793849541) (lf 7600842279266732589100) (lf 121509793849541) (lf 121509793849541)) (node (lf 860199) (lf 134151224066152) (lf 860199) (lf 860199))) (node (node (lf 112711552835717) (lf 3187075) (lf 9076707919149887209540) (lf 112711552835717)) (node (lf 16174686383) (lf 7527046284777389129752) (lf 16174686383) (lf 16174686383)) (node (lf 133605092925651) (lf 7896161325630509187124) (lf 133605092925651) (lf 133605092925651)) (node (lf 136905641205973) (lf 9002920909869565952008) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 29138736029701) (lf 918823944650850332) (lf 29138736029701) (lf 29138736029701)) (node (lf 12416639145) (lf 8043555121041219354652) (lf 12416639145) (lf 12416639145)) (node (lf 14430134423) (lf 9298113889528636407886) (lf 14430134423) (lf 14430134423)) (node (lf 1144052860663513274) (lf 945832894541742092) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 7969822190145161576584) (lf 954862087988478004) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 2105535) (lf 1080966175754420254) (lf 2105535) (lf 2105535)) (node (lf 14832853197) (lf 1107966880851607572) (lf 14832853197) (lf 14832853197)) (node (lf 3211535) (lf 7748308132271480815636) (lf 3211535) (lf 3211535)))) (node (node (node (lf 13745036271623) (lf 3162443) (lf 1098969576328544294) (lf 13745036271623)) (node (lf 101716168335497) (lf 837764098354937872) (lf 101716168335497) (lf 101716168335497)) (node (lf 52232104534031) (lf 981886984891613228) (lf 52232104534031) (lf 52232104534031)) (node (lf 16980517037) (lf 5460875831733246869512) (lf 16980517037) (lf 16980517037))) (node (node (lf 43432789794823) (lf 3441023) (lf 1107996566927245386) (lf 43432789794823)) (node (lf 7852171315) (lf 7896026202248525037592) (lf 7852171315) (lf 7852171315)) (node (lf 64327672045651) (lf 1116994974384062518) (lf 64327672045651) (lf 64327672045651)) (node (lf 8523800663) (lf 7748272099076415275020) (lf 8523800663) (lf 8523800663))) (node (node (lf 7822230218758660702340) (lf 954852741804097566) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1548349) (lf 918836589034569756) (lf 1548349) (lf 1548349)) (node (lf 5973286937) (lf 882794046778015752) (lf 5973286937) (lf 5973286937)) (node (lf 16980549853) (lf 9224038647673139658766) (lf 16980549853) (lf 16980549853))) (node (node (lf 121508719730837) (lf 1144014371850010678) (lf 121508719730837) (lf 121508719730837)) (node (lf 1459208065542299652) (lf 7895981175048344272936) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 8523604055) (lf 945847192018108454) (lf 8523604055) (lf 8523604055)) (node (lf 3375385) (lf 1098959680723894292) (lf 3375385) (lf 3375385)))) (node (node (node (lf 110511187435657) (lf 3342675) (lf 9076743931454231822374) (lf 110511187435657)) (node (lf 368653) (lf 7896107262643771342864) (lf 368653) (lf 368653)) (node (lf 1827023) (lf 9298276000423524368428) (lf 1827023) (lf 1827023)) (node (lf 16107815086) (lf 9002677715489687502856) (lf 16107815086) (lf 16107815086))) (node (node (lf 783713206245908618) (lf 954852740864573456) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 34638307680295) (lf 7822347312344609701912) (lf 34638307680295) (lf 34638307680295)) (node (lf 134704470319253) (lf 1117005969768775758) (lf 134704470319253) (lf 134704470319253)) (node (lf 1144050661371592886) (lf 7231799293808627335180) (lf 1144050661371592886) (lf 1144050661371592886))) (node (node (lf 10256777044238889312262) (lf 981877088682983464) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091037) (lf 9371864809538799108124) (lf 16980091037) (lf 16980091037)) (node (lf 67626341195859) (lf 1107974028415385612) (lf 67626341195859) (lf 67626341195859)) (node (lf 17114783935) (lf 9224119712466432475150) (lf 17114783935) (lf 17114783935))) (node (node (lf 999903581619609742) (lf 1144024267454660680) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 57729259970569) (lf 900822191330361384) (lf 57729259970569) (lf 57729259970569)) (node (lf 9371950412022486253726) (lf 135250735710258) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3359007) (lf 9076743921558627172372) (lf 3359007) (lf 3359007))))) (node (node (node (node (lf 1335435) (lf 3326251) (lf 1098960780235522070) (lf 1335435)) (node (lf 1368103) (lf 1117024659922944112) (lf 1368103) (lf 1368103)) (node (lf 113263389532298) (lf 7896161319033439420456) (lf 113263389532298) (lf 113263389532298)) (node (lf 1777873) (lf 1157559258209747018) (lf 1777873) (lf 1777873))) (node (node (lf 9887797112474236461060) (lf 3539313) (lf 1098993765584617522) (lf 9887797112474236461060)) (node (lf 3288719401) (lf 7379409281792660979736) (lf 3288719401) (lf 3288719401)) (node (lf 14027432081) (lf 1080966177230815284) (lf 14027432081) (lf 14027432081)) (node (lf 68727597867061) (lf 945830694041829384) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7674566190327676371080) (lf 1080953530968047640) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 1515577) (lf 7822176177757792567324) (lf 1515577) (lf 1515577)) (node (lf 103367511432038939215151126) (lf 8855365006862502707272) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 207816020156506) (lf 1107962482066341900) (lf 207816020156506) (lf 207816020156506))) (node (node (lf 84628054144109948558278664) (lf 927837191689322542) (lf 84628054144109948558278664) (lf 84628054144109948558278664)) (node (lf 516145) (lf 9150395795362336374814) (lf 516145) (lf 516145)) (node (lf 1810525) (lf 909808493555621908) (lf 1810525) (lf 1810525)) (node (lf 3449251) (lf 9076743918260092289038) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 3506497) (lf 9076743922658138800150) (lf 13221568645)) (node (lf 1384489) (lf 7379400270195359711248) (lf 1384489) (lf 1384489)) (node (lf 121509793849485) (lf 7822230229749414133804) (lf 121509793849485) (lf 121509793849485)) (node (lf 7584161833) (lf 1157562559563251828) (lf 7584161833) (lf 7584161833))) (node (node (lf 7527046280383705464964) (lf 3309947) (lf 9076743947946906239044) (lf 7527046280383705464964)) (node (lf 11879653521) (lf 9371720692151699734552) (lf 11879653521) (lf 11879653521)) (node (lf 120410953375891) (lf 9371909858729212428340) (lf 120410953375891) (lf 120410953375891)) (node (lf 9298276040563618513076) (lf 9002956938666584981512) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 10182981059645553156100) (lf 981874339434151964) (lf 10182981059645553156100) (lf 10182981059645553156100)) (node (lf 12416622745) (lf 6715425576528734748700) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068439) (lf 8855401042256591503444) (lf 135804653068439) (lf 135804653068439)) (node (lf 2072701) (lf 1107962482066784268) (lf 2072701) (lf 2072701))) (node (node (lf 155037179559964) (lf 1116991674574110772) (lf 155037179559964) (lf 155037179559964)) (node (lf 2105533) (lf 7600959365160463040542) (lf 2105533) (lf 2105533)) (node (lf 16980353237) (lf 882794047717539862) (lf 16980353237) (lf 16980353237)) (node (lf 3408145) (lf 747678905359712276) (lf 3408145) (lf 3408145)))) (node (node (node (lf 13745036271621) (lf 3342667) (lf 7748515307749944885286) (lf 13745036271621)) (node (lf 101166412513416) (lf 837768496401514512) (lf 101166412513416) (lf 101166412513416)) (node (lf 1504253957957607438) (lf 9371846803936382615596) (lf 1504253957957607438) (lf 1504253957957607438)) (node (lf 16980222125) (lf 7231763262812585050120) (lf 16980222125) (lf 16980222125))) (node (node (lf 9961593097067841052678) (lf 734170311808974864) (lf 9224480033421971603530) (lf 9961593097067841052678)) (node (lf 93091568025198314593337364) (lf 963872585039921176) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 64327135043605) (lf 7822338321638029361206) (lf 64327135043605) (lf 64327135043605)) (node (lf 140204444672243) (lf 5534689831825006821388) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 17044108140551) (lf 1116982328389730334) (lf 17044108140551) (lf 17044108140551)) (node (lf 4094009373) (lf 1080966175620202524) (lf 4094009373) (lf 4094009373)) (node (lf 16711885015) (lf 1107974028146950152) (lf 16711885015) (lf 16711885015)) (node (lf 2089087) (lf 7748308128972945932302) (lf 2089087) (lf 2089087))) (node (node (lf 8117414157133615890572) (lf 116560716128340) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 125908377247941) (lf 7379508369780556333096) (lf 125908377247941) (lf 125908377247941)) (node (lf 8523603999) (lf 1125991177113255974) (lf 8523603999) (lf 8523603999)) (node (lf 3490073) (lf 7748515297854340235284) (lf 3490073) (lf 3490073)))) (node (node (node (lf 900803498022609028) (lf 3359063) (lf 1125991174495862822) (lf 900803498022609028)) (node (lf 103365905588364) (lf 9371846788543219826704) (lf 103365905588364) (lf 103365905588364)) (node (lf 1712209) (lf 7600959373956556062766) (lf 1712209) (lf 1712209)) (node (lf 1657395039200673840) (lf 7231799291609604079624) (lf 1657395039200673840) (lf 1657395039200673840))) (node (node (lf 927837191354310794) (lf 1134996725959720976) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 65424633258007) (lf 8855392002071987912728) (lf 65424633258007) (lf 65424633258007)) (node (lf 134705007206597) (lf 1080980471284629588) (lf 134705007206597) (lf 134705007206597)) (node (lf 66528440393817) (lf 9002686724887965515788) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 118207768879251) (lf 1144006675268616232) (lf 118207768879251) (lf 118207768879251)) (node (lf 8523341879) (lf 8855401011470265925660) (lf 8523341879) (lf 8523341879)) (node (lf 6107586635) (lf 88520215904270) (lf 6107586635) (lf 6107586635)) (node (lf 1056889) (lf 78072305303566) (lf 1056889) (lf 1056889))) (node (node (lf 270365) (lf 1117004868713644108) (lf 270365) (lf 270365)) (node (lf 14027399365) (lf 1135009371954053160) (lf 14027399365) (lf 14027399365)) (node (lf 761945) (lf 945863679390810145) (lf 761945) (lf 761945)) (node (lf 3490079) (lf 1125981278891212820) (lf 3490079) (lf 3490079))))) (node (node (node (node (lf 872488965) (lf 3195187) (lf 7748515298953851863062) (lf 872488965)) (node (lf 30239321546759) (lf 1144052854756982908) (lf 30239321546759) (lf 30239321546759)) (node (lf 44535388921925) (lf 8043744278822639026216) (lf 44535388921925) (lf 44535388921925)) (node (lf 1990885) (lf 115459526295634) (lf 1990885) (lf 1990885))) (node (node (lf 112709673787531) (lf 3342709) (lf 135247849914418) (lf 112709673787531)) (node (lf 3288702993) (lf 6715371531134182948888) (lf 3288702993) (lf 3288702993)) (node (lf 8855378520966094717072) (lf 7822320306140008218676) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 1675407239156768820) (lf 1125974681821003784) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 10134659219) (lf 734173611149213724) (lf 10134659219) (lf 10134659219)) (node (lf 8120639543) (lf 9371702679952213475356) (lf 8120639543) (lf 8120639543)) (node (lf 119311441748119) (lf 8855401035659521736776) (lf 119311441748119) (lf 119311441748119)) (node (lf 140204713140411) (lf 882782499758440460) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 84122774184073) (lf 1116988376039227438) (lf 84122774184073) (lf 84122774184073)) (node (lf 1056825) (lf 8043600158137004769310) (lf 1056825) (lf 1056825)) (node (lf 6241869853) (lf 945844442366623764) (lf 6241869853) (lf 6241869853)) (node (lf 3358983) (lf 1125977980356329486) (lf 3358983) (lf 3358983)))) (node (node (node (lf 1006706695) (lf 3227973) (lf 1125982378402840598) (lf 1006706695)) (node (lf 7046766631) (lf 7379409277394614468624) (lf 7046766631) (lf 7046766631)) (node (lf 14027432077) (lf 9371756731943835041836) (lf 14027432077) (lf 14027432077)) (node (lf 66528037642313) (lf 630578717978099720) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1171471) (lf 3416479) (lf 1126007667170279492) (lf 1171471)) (node (lf 168228903354419) (lf 7379508360984463310872) (lf 168228903354419) (lf 168228903354419)) (node (lf 981902380739747986) (lf 9298276004821570879540) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 9298276040562678857908) (lf 1107960283043528712) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 99516339658901) (lf 756694358199435294) (lf 99516339658901) (lf 99516339658901)) (node (lf 16711622809) (lf 7822230220953321111580) (lf 16711622809) (lf 16711622809)) (node (lf 5973401685) (lf 88520619204628) (lf 5973401685) (lf 5973401685)) (node (lf 114852675792889672658288700) (lf 6124985643284297842702) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1946329101) (lf 900819991971561526) (lf 1946329101) (lf 1946329101)) (node (lf 1450145) (lf 9150485867354883948574) (lf 1450145) (lf 1450145)) (node (lf 16980353181) (lf 141297311350806) (lf 16980353181) (lf 16980353181)) (node (lf 3522833) (lf 747678908983590932) (lf 3522833) (lf 3522833)))) (node (node (node (lf 40134926082057) (lf 3359055) (lf 9224254833649393369126) (lf 40134926082057)) (node (lf 19998818348) (lf 7379517363785671557136) (lf 19998818348) (lf 19998818348)) (node (lf 14027448463) (lf 9371864818334892130348) (lf 14027448463) (lf 14027448463)) (node (lf 138554572898476) (lf 9002650693891923230728) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 96216999387275) (lf 774708755769425936) (lf 9076897078030818508882) (lf 96216999387275)) (node (lf 1098981675520925844) (lf 1144016570135068696) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 102762974726248130400518164) (lf 954875283671515212) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 140204444672183) (lf 7453151215494289850380) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 47830433718279) (lf 783718705078321192) (lf 47830433718279) (lf 47830433718279)) (node (lf 12685107373) (lf 7600959364060951412764) (lf 12685107373) (lf 12685107373)) (node (lf 14564368537) (lf 725162012774154252) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 9224047654872394416142) (lf 14093889002893577273406) (lf 14093889002893577273406))) (node (node (lf 6375596055) (lf 136351925428344) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276696404100) (lf 8043591156435308150824) (lf 1026937276696404100) (lf 1026937276696404100)) (node (lf 17114587355) (lf 111061479538738) (lf 17114587355) (lf 17114587355)) (node (lf 3277083) (lf 9224254823753788719124) (lf 3277083) (lf 3277083)))) (node (node (node (lf 9597722763) (lf 3318163) (lf 909834881834975282) (lf 9597722763)) (node (lf 3154436111) (lf 6198808653873847435288) (lf 3154436111) (lf 3154436111)) (node (lf 5436465169) (lf 9298239972726016966702) (lf 5436465169) (lf 5436465169)) (node (lf 1974481) (lf 9076473698983914684424) (lf 1974481) (lf 1974481))) (node (node (lf 44533509398537) (lf 756694357796782104) (lf 44533509398537) (lf 44533509398537)) (node (lf 93696104730989123407757334) (lf 6346391615862070296604) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 9003002018649834406084) (lf 1080981570796257366) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 113643749955257345633878072) (lf 7231871351402665394188) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 100615985488019) (lf 102266125443116) (lf 100615985488019) (lf 100615985488019)) (node (lf 12819325111) (lf 7895963155152276619294) (lf 12819325111) (lf 12819325111)) (node (lf 138003542139091) (lf 945844441963970574) (lf 138003542139091) (lf 138003542139091)) (node (lf 2105593) (lf 7453367389375915655182) (lf 2105593) (lf 2105593))) (node (node (lf 1319069) (lf 981901277938794580) (lf 1319069) (lf 1319069)) (node (lf 14564270217) (lf 7896107275837910876200) (lf 14564270217) (lf 14564270217)) (node (lf 1056857) (lf 141300398358596) (lf 1056857) (lf 1056857)) (node (lf 3227941) (lf 747680004871340054) (lf 3227941) (lf 3227941))))) (node (node (node (node (lf 1409392645) (lf 3326259) (lf 9224254824853300346902) (lf 1409392645)) (node (lf 3691372583) (lf 7600743184681767469072) (lf 3691372583) (lf 3691372583)) (node (lf 12249052440094493409292) (lf 9371927866530652176424) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 2007269) (lf 1108000967859552338) (lf 2007269) (lf 2007269))) (node (node (lf 95118293082253) (lf 3424633) (lf 1126035154961088562) (lf 95118293082253)) (node (lf 7583703057) (lf 9371702677753190219800) (lf 7583703057) (lf 7583703057)) (node (lf 185823237144659) (lf 7822338320538517733428) (lf 185823237144659) (lf 185823237144659)) (node (lf 134706483601589) (lf 9076680864566774104072) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 1220629) (lf 810737553593761820) (lf 1220629) (lf 1220629)) (node (lf 3825541145) (lf 7379472334386467536924) (lf 3825541145) (lf 3825541145)) (node (lf 14967038163) (lf 9371900864724097204300) (lf 14967038163) (lf 14967038163)) (node (lf 140204578857179) (lf 7748542315054057996300) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 101715094446217) (lf 102266662314036) (lf 101715094446217) (lf 101715094446217)) (node (lf 1564861) (lf 927843788423544862) (lf 1564861) (lf 1564861)) (node (lf 8389369933) (lf 1098959680723755028) (lf 8389369933) (lf 8389369933)) (node (lf 3178765) (lf 6124994653782087483412) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3424585) (lf 882796790993535014) (lf 2617368583)) (node (lf 7046766601) (lf 7527028265980833103888) (lf 7046766601) (lf 7046766601)) (node (lf 14832738445) (lf 8043600165833586163756) (lf 14832738445) (lf 14832738445)) (node (lf 16980517093) (lf 630578721601978376) (lf 16980517093) (lf 16980517093))) (node (node (lf 25840603766799) (lf 3539325) (lf 945866979402203210) (lf 25840603766799)) (node (lf 3825639475) (lf 8043591147639215128600) (lf 3825639475) (lf 3825639475)) (node (lf 1744981) (lf 954865387798429750) (lf 1744981) (lf 1744981)) (node (lf 69827109511223) (lf 6124958620587021942796) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 117110136348821) (lf 819744752982736926) (lf 117110136348821) (lf 117110136348821)) (node (lf 137451705696443) (lf 837769596718465052) (lf 137451705696443) (lf 137451705696443)) (node (lf 5973385289) (lf 725160912994074632) (lf 5973385289) (lf 5973385289)) (node (lf 139105067245789) (lf 7748299121773691174926) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 6241361933) (lf 981884785264377910) (lf 6241361933) (lf 6241361933)) (node (lf 46734412161093) (lf 6641602578033813061672) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376087631) (lf 91268122558502) (lf 6376087631) (lf 6376087631)) (node (lf 3326229) (lf 882786895388885012) (lf 3326229) (lf 3326229)))) (node (node (node (lf 92918464454789) (lf 3195219) (lf 9076707902657212792870) (lf 92918464454789)) (node (lf 1417261) (lf 1080966174814896144) (lf 1417261) (lf 1417261)) (node (lf 13893197967) (lf 9298113870836938735660) (lf 13893197967) (lf 13893197967)) (node (lf 16174932143) (lf 7231790284410349322248) (lf 16174932143) (lf 16174932143))) (node (node (lf 113811198713999) (lf 102265521307664) (lf 1126034055449444456) (lf 113811198713999)) (node (lf 1499191) (lf 8043681219631762702360) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 1144026468021420108) (lf 134705007206611) (lf 134705007206611)) (node (lf 140204310192311) (lf 9076464693983683182604) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 47832447049751) (lf 900812295390167080) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 9298059818845317169180) (lf 12685058205) (lf 12685058205)) (node (lf 1794139) (lf 909815644810723340) (lf 1794139) (lf 1794139)) (node (lf 140204578889919) (lf 7748380186566983991310) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 86441664369572614550765582) (lf 981894680869027912) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 1687752) (lf 7527091329569755938856) (lf 1687752) (lf 1687752)) (node (lf 14967038111) (lf 6979731489) (lf 14967038111) (lf 14967038111)) (node (lf 3391773) (lf 9076707892761608142868) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1155085) (lf 3473761) (lf 1107993268392067122) (lf 1155085)) (node (lf 11879702671) (lf 7379400274593406222360) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 7896026217641687826484) (lf 5436416017) (lf 5436416017)) (node (lf 16846332147) (lf 7453232278088559411208) (lf 16846332147) (lf 16846332147))) (node (node (lf 82209907429036952849072136) (lf 819744752580083736) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 105015642742935) (lf 7526983236581629083676) (lf 105015642742935) (lf 105015642742935)) (node (lf 9003002017000365523092) (lf 1135026965348057178) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905641107641) (lf 9002758782482003574796) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 819742003801809042) (lf 963864889196724268) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 12819292335) (lf 7600833264370896437278) (lf 12819292335) (lf 12819292335)) (node (lf 138003676356811) (lf 1107974028549603342) (lf 138003676356811) (lf 138003676356811)) (node (lf 3227907) (lf 9224254820455253835790) (lf 3227907) (lf 3227907))) (node (node (lf 3557138473) (lf 981902377450422358) (lf 3557138473) (lf 3557138473)) (node (lf 50033081294923) (lf 9371846801737359360040) (lf 50033081294923) (lf 50033081294923)) (node (lf 1827033) (lf 1107993271278157892) (lf 1827033) (lf 1827033)) (node (lf 3162407) (lf 747680008495218710) (lf 3162407) (lf 3162407)))))) (node (node (node (node (node (lf 1204357) (lf 3244331) (lf 909809593067388950) (lf 1204357)) (node (lf 160531650772996) (lf 1117012565295038554) (lf 160531650772996) (lf 160531650772996)) (node (lf 120410416455883) (lf 9371864816135868874792) (lf 120410416455883) (lf 120410416455883)) (node (lf 1810641) (lf 141300801011786) (lf 1810641) (lf 1810641))) (node (node (lf 42334217707533) (lf 3457393) (lf 1107996566926999602) (lf 42334217707533)) (node (lf 855780697969049742) (lf 6641539518842936737816) (lf 855780697969049742) (lf 855780697969049742)) (node (lf 14027448465) (lf 954865387664212020) (lf 14027448465) (lf 14027448465)) (node (lf 1126035163149394130) (lf 9224119709167897591816) (lf 1126035163149394130) (lf 1126035163149394130))) (node (node (lf 114910844559503) (lf 954852741401444376) (lf 114910844559503) (lf 114910844559503)) (node (lf 1107989974287310998) (lf 7379454319987958022172) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 65427317907479) (lf 1135043458022473848) (lf 65427317907479) (lf 65427317907479)) (node (lf 1153058410180837560) (lf 945832893065084940) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1253401) (lf 819750800632234030) (lf 1253401) (lf 1253401)) (node (lf 17114325151) (lf 7527082316872943042590) (lf 17114325151) (lf 17114325151)) (node (lf 1126021967399051466) (lf 88520618557460) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 3318163) (lf 9224281842053018107918) (lf 3318163) (lf 3318163)))) (node (node (node (lf 565253) (lf 3408193) (lf 9224281846451064619030) (lf 565253)) (node (lf 95668787273890) (lf 6198808649475800924176) (lf 95668787273890) (lf 95668787273890)) (node (lf 13758980293) (lf 6715425585324827770924) (lf 13758980293) (lf 13758980293)) (node (lf 974887) (lf 141303619682408) (lf 974887) (lf 974887))) (node (node (lf 112711552966797) (lf 3219847) (lf 9224281871739832057924) (lf 112711552966797)) (node (lf 11879686313) (lf 7822194189957278826520) (lf 11879686313) (lf 11879686313)) (node (lf 118211795902611) (lf 8043735278220454035508) (lf 118211795902611) (lf 118211795902611)) (node (lf 136905641074869) (lf 9076707886164538376200) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 46732801155093) (lf 927831143905607708) (lf 46732801155093) (lf 46732801155093)) (node (lf 12416639129) (lf 9371720694350722990108) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 9150566958536455831630) (lf 135804116164759) (lf 135804116164759)) (node (lf 1144052860663316666) (lf 9002956940865608237068) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 7969822190145161560200) (lf 963869287243235380) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1548473) (lf 1116994972773449758) (lf 1548473) (lf 1548473)) (node (lf 16980353243) (lf 1125988427461771284) (lf 16980353243) (lf 16980353243)) (node (lf 3244303) (lf 675621314945531924) (lf 3244303) (lf 3244303)))) (node (node (node (lf 22541129293831) (lf 3244363) (lf 1107976775717503014) (lf 22541129293831)) (node (lf 828759099802173576) (lf 7895981161854204739600) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 1504253957957607498) (lf 1080966176693944364) (lf 1504253957957607498) (lf 1504253957957607498)) (node (lf 16174915757) (lf 5534662808028219293704) (lf 16174915757) (lf 16174915757))) (node (node (lf 43433863536647) (lf 3473791) (lf 1126010965705162826) (lf 43433863536647)) (node (lf 64324987412501) (lf 900822190256619544) (lf 64324987412501) (lf 64324987412501)) (node (lf 64327135158341) (lf 1135009372893577270) (lf 64327135158341) (lf 64327135158341)) (node (lf 8523800631) (lf 639588119879991308) (lf 8523800631) (lf 8523800631))) (node (node (lf 7822230220957683957892) (lf 963859941058854942) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4094074925) (lf 927843788289327132) (lf 4094074925) (lf 4094074925)) (node (lf 8120901657) (lf 909815644542287880) (lf 8120901657) (lf 8120901657)) (node (lf 16980549821) (lf 6124994650483552600078) (lf 16980549821) (lf 16980549821))) (node (node (lf 990879889489035404) (lf 109963646361672) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 1459212463588810756) (lf 9371720700947792756776) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 6376054815) (lf 91270270484518) (lf 6376054815) (lf 6376054815)) (node (lf 3408153) (lf 1107966880112853012) (lf 3408153) (lf 3408153)))) (node (node (node (lf 110512261177481) (lf 3391829) (lf 9224317884044176670758) (lf 110512261177481)) (node (lf 3288702989) (lf 8043681215233716191248) (lf 3288702989) (lf 3288702989)) (node (lf 14966972559) (lf 7379508373079091216430) (lf 14966972559) (lf 14966972559)) (node (lf 17047339182) (lf 9076464691784659927048) (lf 17047339182) (lf 17047339182))) (node (node (lf 927828394321764490) (lf 981874338628845584) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 65425170161715) (lf 7896134288639582126104) (lf 65425170161715) (lf 65425170161715)) (node (lf 134704738771141) (lf 1135020368278290510) (lf 134704738771141) (lf 134704738771141)) (node (lf 1144050111280234678) (lf 7453160222693544607756) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 10256777044239291965446) (lf 1080956280485314600) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 1564735) (lf 8855364982673246896156) (lf 1564735) (lf 1564735)) (node (lf 6376087635) (lf 725160913396727822) (lf 6376087635) (lf 6376087635)) (node (lf 9445881521099733975230) (lf 882783596854001678) (lf 9445881521099733975230) (lf 9445881521099733975230))) (node (node (lf 8191210140627843072142) (lf 927853684363739212) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729796874249) (lf 963872586113663016) (lf 57729796874249) (lf 57729796874249)) (node (lf 778333) (lf 141304022384690) (lf 778333) (lf 778333)) (node (lf 3408159) (lf 9224317874148572020756) (lf 3408159) (lf 3408159))))) (node (node (node (node (lf 1335443) (lf 3457327) (lf 1107967979624480790) (lf 1335443)) (node (lf 30239724216359) (lf 1135039058432458864) (lf 30239724216359) (lf 30239724216359)) (node (lf 119860459298954) (lf 8043735271623384268840) (lf 119860459298954) (lf 119860459298954)) (node (lf 1777825) (lf 1157560357721391178) (lf 1777825) (lf 1777825))) (node (node (lf 9887797121270329483268) (lf 3178869) (lf 1108000964973576242) (lf 9887797121270329483268)) (node (lf 3288719377) (lf 7895918115857467949080) (lf 3288719377) (lf 3288719377)) (node (lf 16174948553) (lf 1116994974249844788) (lf 16174948553) (lf 16174948553)) (node (lf 66528305913909) (lf 74773770420232) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 7674638256168252850316) (lf 1116982327987077144) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3825655861) (lf 7895963154052764991516) (lf 3825655861) (lf 3825655861)) (node (lf 12618104422856315822102) (lf 7896161336625625464904) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 207816154374234) (lf 1125976880844259340) (lf 207816154374234) (lf 207816154374234))) (node (node (lf 84628054252200188107210772) (lf 954858789453594670) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 499769) (lf 837769596852682782) (lf 499769) (lf 499769)) (node (lf 6241869909) (lf 909815645347594260) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 9224317870850037137422) (lf 3482023) (lf 3482023)))) (node (node (node (lf 10000375941) (lf 3522881) (lf 9224317875248083648534) (lf 10000375941)) (node (lf 3288670247) (lf 7822122127965194256400) (lf 3288670247) (lf 3288670247)) (node (lf 13758980237) (lf 7896017206044386557996) (lf 13758980237) (lf 13758980237)) (node (lf 8121032777) (lf 1157562559697469558) (lf 8121032777) (lf 8121032777))) (node (node (lf 7527046286980976582794) (lf 3342715) (lf 9224317900536851087428) (lf 7527046286980976582794)) (node (lf 16174686377) (lf 7379481339386699038744) (lf 16174686377) (lf 16174686377)) (node (lf 133605092909203) (lf 9150566944242804670516) (lf 133605092909203) (lf 133605092909203)) (node (lf 9298276040563618382004) (lf 9076743914961557405704) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 117108257235091) (lf 1080953531236483100) (lf 117108257235091) (lf 117108257235091)) (node (lf 16711622837) (lf 837768497206820892) (lf 16711622837) (lf 16711622837)) (node (lf 16577650839) (lf 9298239993616737894484) (lf 16577650839) (lf 16577650839)) (node (lf 68727732084797) (lf 9076897039547911536652) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 18925436956) (lf 1135006073083625524) (lf 18925436956) (lf 18925436956)) (node (lf 1515697) (lf 7822320294045380313118) (lf 1515697) (lf 1515697)) (node (lf 14832803997) (lf 909815645481811990) (lf 14832803997) (lf 14832803997)) (node (lf 3440913) (lf 7231871355800711905300) (lf 3440913) (lf 3440913)))) (node (node (node (lf 22541666230281) (lf 3391821) (lf 882796793409601574) (lf 22541666230281)) (node (lf 828759099802173576) (lf 7379508356586416799760) (lf 828759099802173576) (lf 828759099802173576)) (node (lf 14027448523) (lf 7822338316140471222316) (lf 14027448523) (lf 14027448523)) (node (lf 138554573095116) (lf 7453124191697502322696) (lf 138554573095116) (lf 138554573095116))) (node (node (lf 9961593105863934074886) (lf 734172510832263184) (lf 1098993765584797778) (lf 9961593105863934074886)) (node (lf 134702859460757) (lf 981886983549435928) (lf 134702859460757) (lf 134702859460757)) (node (lf 102762089264516544363790356) (lf 963880283903017032) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905775538391) (lf 6124985642184786214924) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 30238650343447) (lf 1134996726899245086) (lf 30238650343447) (lf 30238650343447)) (node (lf 8389107757) (lf 1116994972639232028) (lf 8389107757) (lf 8389107757)) (node (lf 14564384921) (lf 725157614727577612) (lf 14564384921) (lf 14564384921)) (node (lf 69827243728959) (lf 675618016410648590) (lf 69827243728959) (lf 69827243728959))) (node (node (lf 1302559) (lf 117660227756118) (lf 1302559) (lf 1302559)) (node (lf 1026937276964864197) (lf 7527082322370501181480) (lf 1026937276964864197) (lf 1026937276964864197)) (node (lf 105785658223678075989245982) (lf 107756703334433) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (node (lf 3522841) (lf 882786897804951572) (lf 3522841) (lf 3522841)))) (node (node (node (lf 900812294115631236) (lf 3424599) (lf 9076897053841562697766) (lf 900812294115631236)) (node (lf 1433647) (lf 8043735258429244735504) (lf 1433647) (lf 1433647)) (node (lf 5436465229) (lf 7822320302841473335342) (lf 5436465229) (lf 5436465229)) (node (lf 1657395039200477232) (lf 7453160220494521352200) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 1187857) (lf 1144003925214478352) (lf 1187857) (lf 1187857)) (node (lf 65425170161687) (lf 9298113859841822457880) (lf 65425170161687) (lf 65425170161687)) (node (lf 121510330671253) (lf 1117009268303659092) (lf 121510330671253) (lf 121510330671253)) (node (lf 66528440393785) (lf 9076473701182937939980) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 100615985504407) (lf 783720904101576748) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228243487) (lf 9298239962830412316700) (lf 4228243487) (lf 4228243487)) (node (lf 8255135827) (lf 882794047180668942) (lf 8255135827) (lf 8255135827)) (node (lf 1056881) (lf 1098956382189010958) (lf 1056881) (lf 1056881))) (node (node (lf 270361) (lf 1135019267223158860) (lf 270361) (lf 270361)) (node (lf 14564270277) (lf 1144016571208810536) (lf 14564270277) (lf 14564270277)) (node (lf 761937) (lf 945863684692525124) (lf 761937) (lf 761937)) (node (lf 3522847) (lf 9076897043945958047764) (lf 3522847) (lf 3522847))))) (node (node (node (node (lf 1409359877) (lf 3227955) (lf 882787997316579350) (lf 1409359877)) (node (lf 3691323431) (lf 5756068777307456864272) (lf 3691323431) (lf 3691323431)) (node (lf 51132458688581) (lf 8855401018067335692328) (lf 51132458688581) (lf 51132458688581)) (node (lf 1876131) (lf 141301337882706) (lf 1876131) (lf 1876131))) (node (node (lf 95118293049483) (lf 3252619) (lf 137447141605426) (lf 95118293049483)) (node (lf 7583703085) (lf 7379454317788934766616) (lf 7583703085) (lf 7583703085)) (node (lf 1728595) (lf 7896107282434980642868) (lf 1728595) (lf 1728595)) (node (lf 1675405039931916340) (lf 7453367386077380771848) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 14161191059) (lf 756694358065217564) (lf 14161191059) (lf 14161191059)) (node (lf 3825639465) (lf 6641602571436743295004) (lf 3825639465) (lf 3825639465)) (node (lf 16577667287) (lf 9298122893429356281928) (lf 16577667287) (lf 16577667287)) (node (lf 139105067229403) (lf 9002893890470824935436) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 101715094462613) (lf 1135002774548742190) (lf 101715094462613) (lf 101715094462613)) (node (lf 401441) (lf 9150404802561591132190) (lf 401441) (lf 401441)) (node (lf 6241820749) (lf 945837294265974804) (lf 6241820749) (lf 6241820749)) (node (lf 3424519) (lf 9076897040647423164430) (lf 3424519) (lf 3424519)))) (node (node (node (lf 1543577607) (lf 3260741) (lf 9076897045045469675542) (lf 1543577607)) (node (lf 57727112241161) (lf 7526983229984559317008) (lf 57727112241161) (lf 57727112241161)) (node (lf 14832738501) (lf 7527091331768779194412) (lf 14832738501) (lf 14832738501)) (node (lf 66528037642281) (lf 7231754255613330292744) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 17043571204103) (lf 3441021) (lf 9076897070334237114436) (lf 17043571204103)) (node (lf 20535738419) (lf 7527082313574408159256) (lf 20535738419) (lf 20535738419)) (node (lf 1089988771796639890) (lf 900822192269885494) (lf 1089988771796639890) (lf 1089988771796639890)) (node (lf 2023543) (lf 1125974681821446152) (lf 2023543) (lf 2023543))) (node (node (lf 117108525703317) (lf 774708756708950046) (lf 117108525703317) (lf 117108525703317)) (node (lf 9150418326558640242840) (lf 7896017197248293535772) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 5973401673) (lf 725156514947497992) (lf 5973401673) (lf 5973401673)) (node (lf 14020102025499227422780) (lf 666610813532012558) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 4093878293) (lf 918834390481076278) (lf 4093878293) (lf 4093878293)) (node (lf 2105521) (lf 8043735266125826129950) (lf 2105521) (lf 2105521)) (node (lf 9298154428528259072156) (lf 1098966829831716886) (lf 9298154428528259072156) (lf 9298154428528259072156)) (node (lf 3178773) (lf 9002758786880050085908) (lf 3178773) (lf 3178773)))) (node (node (node (lf 79791760605864921497911300) (lf 3408207) (lf 7748542329347709157414) (lf 79791760605864921497911300)) (node (lf 19998818348) (lf 900822189719748624) (lf 19998818348) (lf 19998818348)) (node (lf 14027448463) (lf 7896161321232462676012) (lf 14027448463) (lf 14027448463)) (node (lf 138553767592108) (lf 9076437670186895654920) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 113809185431691) (lf 783715955024183312) (lf 9224471030620763357266) (lf 113809185431691)) (node (lf 134152768102548) (lf 7600959361861928157208) (lf 134152768102548) (lf 134152768102548)) (node (lf 119311307530437) (lf 963882482926272588) (lf 119311307530437) (lf 119311307530437)) (node (lf 136905775308983) (lf 7748299120674179547148) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 47832447000599) (lf 810740302842593320) (lf 47832447000599) (lf 47832447000599)) (node (lf 12685107357) (lf 7822320292945868685340) (lf 12685107357) (lf 12685107357)) (node (lf 16711885001) (lf 747686058225090572) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 747675606824828942) (lf 14093889002893308837950) (lf 14093889002893308837950))) (node (node (lf 4228112399) (lf 138550948683900) (lf 4228112399) (lf 4228112399)) (node (lf 1026937276964839556) (lf 9371756729744811786280) (lf 1026937276964839556) (lf 1026937276964839556)) (node (lf 14967070879) (lf 141300800766002) (lf 14967070879) (lf 14967070879)) (node (lf 3293467) (lf 7748542319452104507412) (lf 3293467) (lf 3293467)))) (node (node (node (lf 13624254603) (lf 3375457) (lf 945863679390810162) (lf 13624254603)) (node (lf 11142112670088899641358) (lf 6346382606463792283672) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436448841) (lf 837769598329077812) (lf 5436448841) (lf 5436448841)) (node (lf 1974449) (lf 9224047651573859532808) (lf 1974449) (lf 1974449))) (node (node (lf 82208726765350394861289480) (lf 774708756306296856) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (node (lf 101717107859607) (lf 6715326497336932417564) (lf 101717107859607) (lf 101717107859607)) (node (lf 8117540287063797563540) (lf 1117010367815286870) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905775554777) (lf 7453232280287582666764) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 118208171532435) (lf 900814494413422636) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819325103) (lf 6420241643651337650206) (lf 12819325103) (lf 12819325103)) (node (lf 138003542139083) (lf 88520216346638) (lf 138003542139083) (lf 138003542139083)) (node (lf 2105585) (lf 7748515294555805351950) (lf 2105585) (lf 2105585))) (node (node (lf 1319065) (lf 1080980469741125716) (lf 1319065) (lf 1319065)) (node (lf 119310502109321) (lf 8855337967672552390696) (lf 119310502109321) (lf 119310502109321)) (node (lf 663585) (lf 1098986069003108385) (lf 663585) (lf 663585)) (node (lf 3260709) (lf 7231871356900223533078) (lf 3260709) (lf 3260709))))) (node (node (node (node (lf 106501) (lf 3391797) (lf 7748542320551616135190) (lf 106501)) (node (lf 3154436103) (lf 7822104113566684741648) (lf 3154436103) (lf 3154436103)) (node (lf 114912724082885) (lf 9150666016837537234984) (lf 114912724082885) (lf 114912724082885)) (node (lf 1876165) (lf 1157560358258262098) (lf 1876165) (lf 1876165))) (node (node (lf 112710479126669) (lf 3449251) (lf 7748542345840383574084) (lf 112710479126669)) (node (lf 11879702701) (lf 6641602569237720039448) (lf 11879702701) (lf 11879702701)) (node (lf 185823505580115) (lf 7896125296833490157620) (lf 185823505580115) (lf 185823505580115)) (node (lf 139104933028069) (lf 9224254817156718952456) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 15944596496389) (lf 819744752848519196) (lf 15944596496389) (lf 15944596496389)) (node (lf 8120639529) (lf 7527046286976412385308) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 8043735292514105196622) (lf 135804653068499) (lf 135804653068499)) (node (lf 140204578857147) (lf 909804097522712588) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 119307280490633) (lf 900818892459933748) (lf 119307280490633) (lf 119307280490633)) (node (lf 1564857) (lf 954865386187816990) (lf 1564857) (lf 1564857)) (node (lf 6241755165) (lf 1098966829697499156) (lf 6241755165) (lf 6241755165)) (node (lf 3244301) (lf 675621311321653268) (lf 3244301) (lf 3244301)))) (node (node (node (lf 2617434119) (lf 3457353) (lf 909818389160411174) (lf 2617434119)) (node (lf 57727649128457) (lf 7600815242275805528080) (lf 57727649128457) (lf 57727649128457)) (node (lf 8117504253868195217548) (lf 900822191598796844) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175112397) (lf 9002641686692668473352) (lf 16175112397) (lf 16175112397))) (node (node (lf 43432789811215) (lf 3359103) (lf 9002956974950468698186) (lf 43432789811215)) (node (lf 4094074931) (lf 9371756720948718764056) (lf 4094074931) (lf 4094074931)) (node (lf 48933972369477) (lf 963872587053187126) (lf 48933972369477) (lf 48933972369477)) (node (lf 8121147479) (lf 639588116256112652) (lf 8121147479) (lf 8121147479))) (node (node (lf 6641530511650192507012) (lf 102265521422366) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 137451705696443) (lf 7379517370382741323804) (lf 137451705696443) (lf 137451705696443)) (node (lf 8120901717) (lf 725162012505718792) (lf 8120901717) (lf 8120901717)) (node (lf 139105067245757) (lf 666610817155891214) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 85837127663781805736230924) (lf 1080963977066709046) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 46734143692805) (lf 6715389554328785485864) (lf 46734143692805) (lf 46734143692805)) (node (lf 8523604059) (lf 882796797234806822) (lf 8523604059) (lf 8523604059)) (node (lf 3211543) (lf 909808493555761172) (lf 3211543) (lf 3211543)))) (node (node (node (lf 110511187370117) (lf 3227987) (lf 9224281855247157641254) (lf 110511187370117)) (node (lf 401453) (lf 1116994971833925648) (lf 401453) (lf 401453)) (node (lf 14966972619) (lf 9371900847131911159852) (lf 14966972619) (lf 14966972619)) (node (lf 17114456239) (lf 7453151213295266594824) (lf 17114456239) (lf 17114456239))) (node (node (lf 113810124955787) (lf 900809545336029200) (lf 1126035154961088616) (lf 113810124955787)) (node (lf 31339772796967) (lf 8855337958876459368472) (lf 31339772796967) (lf 31339772796967)) (node (lf 121510330785941) (lf 954876383183142990) (lf 121510330785941) (lf 121510330785941)) (node (lf 1144050661371822294) (lf 9224038646573628030988) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 47832446984199) (lf 918826693899681832) (lf 47832446984199) (lf 47832446984199)) (node (lf 16980091061) (lf 7822338307344378200092) (lf 16980091061) (lf 16980091061)) (node (lf 6241869907) (lf 945844441829752844) (lf 6241869907) (lf 6241869907)) (node (lf 17114816735) (lf 747675610448707598) (lf 17114816735) (lf 17114816735))) (node (node (lf 855771900802154638) (lf 1080973872671359048) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 1753288) (lf 7822239234749645635624) (lf 1753288) (lf 1753288)) (node (lf 17114587343) (lf 10805379122) (lf 17114587343) (lf 17114587343)) (node (lf 3440925) (lf 9224281845351552991252) (lf 3440925) (lf 3440925)))) (node (node (node (lf 15944059559941) (lf 3490145) (lf 1126007667169984562) (lf 15944059559941)) (node (lf 105015105872015) (lf 7526974227183351070744) (lf 105015105872015) (lf 105015105872015)) (node (lf 7583965201) (lf 9371765743541136310324) (lf 7583965201) (lf 7583965201)) (node (lf 16443662547) (lf 7748380183268449107976) (lf 16443662547) (lf 16443662547))) (node (node (lf 82209907429036952849055752) (lf 102265521373208) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 135802505322663) (lf 6346436651858344083484) (lf 135802505322663) (lf 135802505322663)) (node (lf 9003002018649834291348) (lf 1144034164602814554) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 1153058410315284696) (lf 9076545758776975998988) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 963857191877664914) (lf 1080958479508570156) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 12819292319) (lf 837765198806106142) (lf 12819292319) (lf 12819292319)) (node (lf 138003407855819) (lf 725162013311025172) (lf 138003407855819) (lf 138003407855819)) (node (lf 3252619) (lf 7748542316153569624078) (lf 3252619) (lf 3252619))) (node (node (lf 3020234757) (lf 1117010366271782998) (lf 3020234757) (lf 3020234757)) (node (lf 1486237360290627659) (lf 7600977385056530694184) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 1827025) (lf 1126007669787672644) (lf 1827025) (lf 1827025)) (node (lf 3309863) (lf 9002758787979561713686) (lf 3309863) (lf 3309863)))))))
set_option maxRecDepth 524288 in
private def p38069 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x482e2fc920b03b9499e29d8151031d49960f880850b3e06fa931c1ed069a020c0df526187560ea4246809f0225497e3b585990d221ce288bc003222e06aa92ec67f022e139425c47b18642151c2fc87b1031d496e2a781a2a4b31a0439252578066004292ac61f07a9494e1f88250910f221c1e350f78d0643da928c42900ee02aa421c8311085493e091859b2405493644587b391021eca925c29d08fe03ea924c1ed06a249162d09215248a1ce28fec52502fd0ece1d983ad05a247f2923c02d07e20f4a922c8bb0fc722043f152438cf6186a920c3f100e148fe1d683a5067148f6310861a99ff33fc5a9523b823219fc87347ef8ee61dc430486010b0e160c34287248f271e4c3f74cff99fe06a45d55239a4421dd43b88d090c6e2fba91bc3f100d948d60158010a467128c27b5231863607b42a38121031d48be0f785a102424852913c87b244d480e0f79202a45b010c128519d8eea1dc48ce48298736064441487c9913e1f22915c829073548a62348660a38b47141cd51c38eee470a913c59d0bf148960f7819301fe488e3e4889f0f5d48863bb8771075a0e94910482191822082910c3391a09487e45087cd91021f3290ec0790021486e3bb87710506198a90cc17322c1485e20991dea42b0d440df5213822e12da8f5c68d23d548463bb8773241f1874328520d8bf203ec3c7887ca4171f9443b52098bf21ec63e4889f10f51e3e3c787b08fcb23043f251e3a3c621a2903c61f240b00cc1eb520383261f740df52018eea1dcc3b8867b0dbe1b84356850105ba0aec88cc49d22320ad28ffc195022a06028fec7750ee6185c30c86aca3f707ec12451f98ad6446a8fbc3c923cb479410447b58f261ed28fac3c5110f479410347dd8fba22d43e3483f8f1e221a35ac889107d1abe35a86150d5d47ce014801090031e4c40051f1822e47be0178010a3db01dc0084673853a11fc33951eb86961ce2459c8b5116547a6345853f0b321bd426888671135479e41d87fb041547963fc883990ea20e28f1c89f116d47863c987cea3bf1ddc3b9864ea3bb1284430c00310c222143c051db8eee1dc433051d984b643a442f51d7800601643bc8799914a1e628eac1d11745474e29283e0a1d70b2c87551d18ad6127a8e7c633078d47363b885df0c25472e2d481caa3930de40f251c796360d3c5a851c58f1a20a28c9d193037d470e3b88662a37f17e48df8752a38317e48a391bf917e21da0e4c35d03ea04c40e451ad83ea16a48d651bd854246ee112824ea3730d5c8dbc1f50391463e1be918ea36b468c2c150e5875e0e7c87251b3874e0e7c19c51b18cfa186a8d7c353067146b62e98612a357154427c51a58ba6469c8d251a9879616ac21f51a78b4616941eb4827904e0e6a8d2c48307de184a8d1c4b5096e31b63428586975b2eb406080bf17012eb65d680bd18d946861508250a31b46341cd519f83f6091a8cec67b0dc107860f981e0a3373ebc3138fd2a3330ba47dc51978d021b7a8cac7931105463e112830298471da43b68c22913b0db48c7478d8f1a22728c9c5f90fba22d443c44cf8b1e16ec2675191874e0ce243fc1f50b66029c0e544cf8a6a12642fc84cf10f2219e45a88668f231e4443f85f8a31f0c3c364839b228e463641288bf918222fa8c5c4070b051f463e887bf914e1efa8c4c247045707ec115481f916a207a8c3c5570e09461624f91838362217c3e9c8970fa546063c78853083945fe27982d2a2fb0a9c1ad826ca2f71a0430d5179813600428bbc35b05a545d60fd861aa2e7187430d517186b60a9c1dc41df83e6077a8b7c48922db0f2c1fc4d859b0236141dc516b83e607dc542516986ea0ce28b3c4a1225344a43df5165910a202287fd0ff04b1458e30f861a834b07dc2ac81a4a2c307dc0d2515f83e60de40ef515d802600428adc49f22b3100c8abc84710bd455643a88aca28b0d448a25153912e1e9a3abc7690b8a1d5a8a8c45b0821453e3ac86e6a29b1d64330514b90a622243f051498ed217243ab51478ed21d5a8a2c76b0b420e6c0df8827228722d43ee51418ede44fe338839b110e2224415478383621f543c18849080944f642f88a9912e22a289dc441227314041f0486d918221b242ac8c110a944de12b90ff08051f0644287c0a22b1a0c88a5135a20a1012899c78704b51df63be8002a26309d412d5117a2061f4a406c075222d1e2e3c5880c8f0f202c3c2c0030f0e1e12897c405225b43fc12d47a5914e1e92895c525030944a6453885c908f225c4234807804e082a3bfc807040e1dfc3fa47fb8f161fea893c7f110054496419885aa1df000c877820a8f6f22943db5123836a06ba890c2b72232127a431c87510c5447e4428860a23b0454008511b89420ae488cc86310ea206a88bc031002144563ba877107660e9436f86e10a4e0c0a889c1b5003a04b2888c2eb0571443e40987f1914a1fc2886c2c5056d1e76452879ca2171dd43b984e50d5544264428818a20f100c882c003108e440e44b877ca203009c10350f9a1f20f1287fc80b21fb21d442550fb846a389a87cc8451067229441950f78eea1dc429186dea1eb01d408080e8a1e70824878c00321df1fc44528778a1db01d400850eb8046082a874c897100d439e29284baa1cb07ec143447b88f60a6c31c8670a1c70edc1d982250491) (ReplayFast.packedGroup 6 0xee29b3c72d26cd4dae2638698a6d30bac15a53678dd61a529b2c4c71f6d4d8e2aa81a2a6c306540a2535f84ba0962984c50526114b4601c92d0a31b46343aa535d908e100a9adc49d26b30f8c9abc50107bd4c0e981884ca4b349641155355803600dc3be53538efa4c6c42392a4a6a30ae4059d1090f0102be0598005015d4d3e34284b9096e1444997534d88a64bfa9a5c3290e054d2617682b8a62f0f7498b83dea68f1fd49a2d0e904b14d0e162881984b2206415b53418c46433a185c3f107bd0c26185839f06114cfe2ae84b9267b12f499dd2e707914ce608b84df09714cde342811709c6484c25c83d10a220fb499752a5a54a100299ac2eb1cd54cce98f84b8a66308d471e532f8aea15ec309532d80463eba995c03107a54ca631393278c46413a992c62107a54c8e3119060a643138425b931f800e0f5a98ec68509754c6e97383c4a63300dc00b8780a2af10148ab849ea62f1194298531589961272989d109056d4c462b692b6a61f455c20247a98f52202a986c2ed25d14c2e25e849ea6130bc401f81668f470f1404787a310754c1e1f083df08820f8c982d0f908014c0e3c58256a60300b41f883d4a5ff0fb41ee52c184664b0297ec01925614bee3df8166a5f3447c25052f78fda0e6a97ac441039e03b2979c85910e54bc62a68702a24f449c12b52ef832a4bb60158070a5d7009c00c8e7aa5d30b1415a52e79066000a972c32702fd4b8e00e8784a5c309d412b52dfa4821d5296ec22d04514b6e3758696a5b300d43c452d782ca1f043c052d5806a1e12969c78510360ad2968c0170f114b3e2ad8144a59b1d7c33052cb913622cc39a52c990ee204a963c43907ad4b1600b8784a58708f4960c019040d4afe16e822aa57b463c89d8404a57711041f052b98ada0f741ef84410a024ade2029157231d4ad62b69159a2b2463a959c441108e1012958c0370f094abe43187f8a55b0a0c11352ab88d20f72950c22b045209bc11692a0a55315b48c7885f223643a416e92a784b609bc11552a587c64a8e22083dca5431dfc12b529f8cfa1cf4394529d806a03c400a877d0f3e023a94dc78524fb1fe4405927ca5330ad494bd10f04154a562009281908a21343f8878b24fb081c939c25724d308b41378226a4cf007c103523d8cfa48f2927c4c7093949160ca8140a4831e44464521584ee203c3ca51eb8d220ada8f4c56d080a464e15c881d1099463e2b684a0a2e319bc8a2c83f10e523062798621240922d62d28584914f07b48c948a588fa4a023d8c1ef0f61227e0f69244912f0c948c748918a82493a447c76b23d122260f69144908715044214885805649f2441c02d248122060f7926690fb165c934487b8ed649ca43ac76d23d521060f6921490630cac8b846f58eda1bd2379c76d0de506fe0f681be8ea71da43a947558ed21d523a8c7690ea103de0f880f681f307c407c46f18eda1bc2399c76b0e6503fe0f880fe81f707c407d466d8ede19b20c9c1ef032506360f7818c831f07bc0c7418b83de062a0c8c1ef03211cd63b587348e731dac39c47318ed61cc239bc76b0e6d19be3b7866e902320c44084823910221023f6c8810fd91e264118788903b208c40e47d990461f623dec8230f791e8e41187a28faf21d43eb47c390ea1f0a3ddc8750f751e8643a87a090b3222442c48539112214a407c889101d1de644f877890df227c4374869913e21a241ec89f1079213e45a884e808323040204879910a22423eac8850fa91ee644287b88b9f225c2e7479f912e1e7a3cdc8a70f3521de452888e8bf3220c2fc487390fa17e2416c87b0bf120ae43c85f88f2f21dc2fc45cf90e6173a1cdc82d07351e56415839a80831e5402047798f2e0102001c77900051e263c480028ef71dec00140fd83e203f20eec1eb03b949e60fa9278a30f1dd48c3527f83f249fa93ac1f924e949460189250a4b707dc92d525f8696497a925c1f1249519ce3b78672a39707d48e551c983e647228d4c48923514a4e1959176822707e4089410d83f20432085c1f9021504460fc8110821f07e408741c783ea071a0e5c1f50395079e0f981e683c707cc0f1447b8ede11ea0d3c1f7034d06860fb81a0834707dc0d1422783f6089a885c67f22151c1e3ba8706845307ec11447058eea1c12381c7750e051c063ba87008dff1dd437f41e583e607923b3c7710ecd1d2e3b9874aa4f707e493d527183ee49c20e4c5a9039121fe1b0887ea32b0ae440c8258905f0e6c2fc9195105d2096412839aa5230e6c418882ea2cb0ae412d8819a2ca2062947c46907c14a3603a810101594a2e08080e4a4b30b7415c5155858e132c651484b8e1e455442547818f02000a639c7730ee249625dac2c504091ea643a87a890e321644448870915722144554a6b976a31cc05e8a6aa51318243008586a50f1ddc67c52859c0e4a0e2b88404a27b1c3c89e84a0a2071c2c8974a4598822c6c0428a448f4f074401d80d10006440c3d3484383da048c18e81928f9f0fac42187cea503014414a8083244949fe154810ea4fb06740a2527b89260ac40885279805200ac0e352778912169430946718ede19c293ac491021d07360fa81cca4e70d4439b41498fca1f120a1c149000e050a938c173064e496a937c61f07a549b630f83d6a4d7152c2ec84830c2549a61de84770839)) (q (ReplayFast.packedGroup 6 0x1c1294ac549094614c2946c1190a4e1a0c25b528986661c1a943c1210a76063a942c16f03454a0618d868d0de149ae2ed926aa4ef03ac0bdc5dd02f60dfc0f1526b87021b743b3523f884e103291cc55b066a069a910c54b0ab2060290dc55b0345485e29783e0a4231f740c752018ab61c1a8faca9317a2048c58051e5833e0fdc03651df8afe1a14207800b0971476e21d932aa38716942d584b8a37f18140e184df028e05041969160a35b00ec3d287bf01a244ec0b3425584aa4db28d2c255266d467612a934ea26f0954997512d84aa49da88ac25524d520c612a91a48c2709548d643b984aa20c21a1c2550c250d0612a83b885b30d041ce834285af0b641d382d682db05b492d510b885e3bf2881d2e7078d43fe0d48b50a1ef207415b50e3804e38be8f283c69c5317341b991be9c4f0dcc3aa4e238b9a0dcc4174e1f917e1d5270bc4a30b05384e080806c9c1f09bc92c4e0d8882211c2004e0790c6127a701c671249a03f26facb7117c2054454a4deb85d20ad26f3c839078d376e29783049baf15c48974dc980524a326e1c0230c1136d62b6849e9b37009c1e24d79a2120ad2639d0ff0805307e0178bed8c2e44723f7c4130aba102a3e8c56f22351ea613780ec8eef074401d81b10fa2059a3bac0270f0d1dce3d480d08ee32e845c781571515180603b8429081916060289224876f1a0429843a580660f4a12ad3b3076e381c1d291c30eee1dd43b886230c5e18ac319862504aa383c60f87ef1b85095630a93b3076e381c1d287770eea18bc3158633250e307c33d8ddb1bae095470643b7a386476c2348441276609bc3bb87730b020edc41a8bed0c2a187c30e8c731b3637d47148d791c4e009c30083c90826195412e92812509366e8ed844117da470c137861518e60edc1d287770eea1dcc3b886230c5e18ac3199221183e34cc11291030dc238ba684c027079131ce3b987710e4615748974beda38609bc3bb877323b648e48ef4609859608221d9d0fd08050e968ed8441074a182430f91c304de1ddc3b9884d0f160ecc12b43a5a7660e9470386090c3e485c2004609a2164ecc1d28e070b0220d43fa83b71bea1ddc3ba8773243635e401383c5078e104c25e865504ba082c15d86010d5e3722300c4bd004e4ecc70391c304de1a2494a86151c2e13346cd92130a4a1e9c6da4581a38609bc3bb877321d2211c12b93ab08010ece12e8650875b009c8fa43a59a124ecc304860107660e9491f8c73075a384c706825517da43dc2c04255a766470c3ba877104aa380c34191150fdf08943704255a38609bc3bb87750ee61dc43f786e10dca1854280865104ba0954405880910c6442424e82b70d221a3c68347efa766470c11286251b850eb668483a5238609bc9bc87770eea1dcc3b886e10c2a1944327825d0826470c1378257101643f48858400874b34241d683a50fde0cfc3b987710d021c8c2ae93b3238609bc9818dd69bb7470c3ba8771075a0e9419d868121c61b823f7cd0918e6379c3f793b323861dd43b886090c02476c1db90f7044a16046ed86e51bae15ac1ec8cd08fdf4ecc3f78bec87671dd430e87730cf61aac25e919d2766470c13787770c1218041d9864f0826438c6f5855d0b02387c9008dd7225a100a70fd3b3226e380a6f5c7750ee619ec35584bd0ee20eb41d2872306762fb471192011bcd342670f8d09092e4ecc8e1826f0ee61dc494391db0c2a187c30e84410e46157412d8deb1015342668492109c3f342470f92118c4638ba70fd2890c46387a89bd1c304de1ddc3b987710c3a19f4908864f0e460974209855d226d4a263b987710d0a1c8c2ae9289238609bc981d12f221711048ed43b38c3a442c1d9861aa5134ecc9dd5287a766470c13787770ee61dc4311866123be383c91cc6510882104c12e9229a6061002684c70927664a249de9229244218a46845229a4524a1c31493bea4531ddc3ba87730e16340c3148d0697db2fb491c4deba1fa10147068deb1c06009c9d643b7a3861ddc3b883b7074a48a41434bed8eee1dd43b993c10e16340c683863717d94f0694393bf0c6e2fa29dfc77519f534263ba87711a114ef61d683a5067d4a563bb87730ca2193c12e841325294eee3118e0e9b931ddc3b98027078a104c6e4865504ba081a9dcc1fb22f5479e8f383c4a76f009c8fb53b5845a44029d9c7770ee2116c33052f9a5f220da9d8c81b05714eb6431883927594ebe263849aa75b131c1e3935909354eae12e90faa75311cc9d3c8b310554e96339924d24954e8e2b584a09c2f385c2638e26a4cf09943f89266a1f7104c32a4e2d80ee10bc20648c790b2231a6e4c22d21f637248ed822704de38b422d8e0c9c5b11043bb87730826195412e877123be185412b880b21fa10142ae87230ae238b29d0c3290e094e7e0f88873105a1e3c3e480fd0726064a9cec1c703960d740a2539b8b46161a9ccc0e327294e5e0f181e5022a48729cac38303c94e4e0348331034d4e462a8854907b535c66b78d710c254e3e1be938d864e0c129c5c0ed01ce4e261518112a57f09bc95f538787c60f7a9c2cdb51b660ee29c1c8b3104d4e068749354a6ff0b74114537d8f0e09629bdc26f26f30b748b2537786f20ce2962c03725894dd601d9352a6e711048e953718f021f540d6536f83c603b29b6c35b053e) (q (ReplayFast.packedGroup 6 0x7e40fa931b0416104c561c25d015d03de6a280f714aa36b496280371036000c3cc8059045a08cc6df822905ba3744557c2c3056529560fb81f514fa0ec40f983ab02fe48cc56c81290fff0b4455a40f783ee07cc54681f517b629f2020c2230052293c00380130082351402281891b5a03dc1618dd081ef07dc0f9817d05ba4b4c6e84041800a001c111802f0052004c52a87ff02422bec55781f3044600bc1d883ab008202dc5614041809e0a6407b87ab0432010257dc223005e1ffc0908013076207cc1d58aaf029a2b0e1688b848fff004c0028007044600bc0148a55009e0ec40fa83ab0ffe350a557c1f903ea1e24001931b10761fc420983c7015e049c12e820a94ab0ec40f981f507560ed40fb8e2f15f62c1c1238a55044a05f459f814f05a207d459882c31b5529560fa81f315f60ec40fc83ab01ca2cac05e8d6d0fff0b441618b308447293c00981f903e607d46ad8aaf044628d457d8ac31c5e07e40f98223146a07d457d87ff14aa2e445578ac316e608945c0800501ca353c05c8a4f1ab6004c6a881f503ee1e24001883b284d088e5578007000a07e40f981f503ee088c0a68d5502fa359451687ff1bce35440158d37006a01246a78a3b044a03926f3c007155e088c0a68d5503ea07e46b28a2d1ab207dc0f9817d05ba0ae440d8839149e356c0098123078d35960f98223000a07e405b8d4f18cf11a40734223a6ae2abc5278d5b002607e40fa8223145a29540918d591aca1ff66f3881a84474d5c5578a4f1ab6004ca128ac318ce355c3ff942105ba088c96b87fc98cf2abc5619357149e356c00981f903ee46ec69b80731c5e319c1129420a3774d5c55780132376295405992dca6af004c6a8802b1a6e46ec52a93511ab14b766b28d58a5af20cc3f883c7024e08226b2c12105652b0e0fc81f7045a013c0398d36955f07e40f981f503ee286c53e8a8d0ffe2954a128ac3155e08940398a971a6e011c6b283011aaa4d5c00992d69acb07dc0fa8a7d03e629545618d592846157400383b107460c1c0bf8501223614946af4a558ffe001c0f981f705ba05f46aa8d6525ba29526b2c1f303ee05640a98a8c94ab001c0fb81f305ba05f46aa8a4f1ab6004c52a8d37005635447178a8d2846057456d923315b204a48794a55876a0ec400381f703e60b740be8d55245a07cc0fb8b73029e2a5a3ffca4f1ab6001c00981f903e607dc6ab8d6500e634dc01c8a551aa208cc51d8b73152e50943ff822305ba053c0be8d548fff07d40fb87ff0ffa20e4a13c7f1078e082425e82bb0285509600281f903e6509a52ac1f903ee35940398d371aae295454b82371ac148ce307860b2465508e0fb81f3151a2f6e0d48adc94ab35940fc81f700e634dc6ab8a4f023a508c52a80070c1e07cc3058123031235540bf8bdb009e2fcc29284f697b7183c1d881f90c160e8c53184f70a4e0c1252ac1f903ee2f6c561804f14a9508e00381f303ee50926b2cd57000e07cc0fb94231aa23594a12c2dd02fa35541748d589acb08b400281f903e607dca128a1b151a3594a13c26f017a03946a74d65949e356c0099427044600fc3138d5507be14bc6b254278ffe1ff441c87f1078e04a41045425845a293c6ad80131c5f048c0908e2ea8470ec41da802b048d46ee02183b103f207d41da81f7145a29f40278b0718ce46eca10c1f703ea29f40f98afb000e05f459f814f1aa9319e0fa81f315f607e4516800518cd293e0038005076207e40f981f5076a07dc01680310066354469b8a4f145a2bec53e8189009e3554583817d048e0894633c0e5284a2caa527c02d006234dc527822d2841293e01680311a6e00cc6a88007000a0ec40fc81f307560ed40fb9423031204846aa817d05a2293c5c28bcd048e08940728c67284b02f46a75423806200cca115421806200cca10823d1ac1508e6a883b1075607dc1688d5905862ad2a10cd5107620eac0fb8a9702420b445e653f7890e4fdaa0fc32b064608a2a0ec61506b60d7c32b404b8f7620e43c2812b00960f1a70bc5a30ba2385aa0dc56f09411e8e20c87a2a83301c4035854b09220d0aa0bc3210a8e0644911d22301f946f619291bca82b0c8437854138bc6079aa08d15f06f2079429085d70975503e2b7849ea81b15442a483dea81716242c385d30a3a0f82a04c49d224b44941e3427f80ea09fc072837f0455501603c9404a80f0f741f0854b07f15016231840ca807153437f42fd85fa08aaa00c7bd10754ffe2488110a7fb0c9c11453fb87f20f7a9fcc3870bc607929fbc2a301ba043a9fac4c727814fce2ea87210ecd4fc62ef93ef87021d9a9f6c3dd07c244b62e8912ca7d717749ca53e98ad6455a9f3d3a70e694f963ec884ca7c703c402b53e188760fe29efc28304554f762d58342a7b714bc0c053d980c6069a9ebc6e10dce4f562a68706a7a7062402c52b78ad64ada9e8c5d30bb212ea9e7c57f263944b62a5912ca7430ca49d087070da245ca9e6c42507de0d0a9e5c5e10bc6199a9e4c5710e1d4f1e26683c6a78b06d46c053c3836a34f29e0c3c9277f449424f53bd9066366a9ddc1f903e603929d9c03302814eb62ee81e0a75715242ec8342a6f31d6436f536d8afe103a443c027110d4d3e03a8101005237240558361236d4cde33080dd0cc54cbe1948706a6571b5c9a553038a9a) (ReplayFast.packedGroup 6 0x322c3449460a8471a2430783b10e0d075634481bb03f2296c0fb8acf03e62e8c30783b107564b7467e876b0b4249941c9829d19f21c1c3238cfb19b21a342a38479010a322c16d811d037e229c3ef81d50f92063a932d2dd19fa07e452d81f31746508c67c864719b211e404292650f1e03ec05e80bf287549960fc8a5b25ba33f4a118cf90c8e336404281bb03ee2b3c1d883ab0fc24994917811d05aa322aa11c76b03f2296c0fb8acf03e62e8c30783b103d2508c3838cfaa5bb06ec0fc8a5b03ee2b3c322864d19f23364042859f25ba1f840df811d28c20484645546187620eac16a52dd83f2296c337c47f053a0e3e41f866e83770e3c1c8834d03760d240db8351188a322c67e864519f251840fc8a5b08fe07dc567860f244a15042a38ceb25ba33eaa30c1f914b607dc56783b1076a010c027825117d1517e39c8479274d44fe14e847f227d517630183a324861d9a8a2c5930e61387e321883090d711fc8a2867281e72a2c717868903f207cc0f481f503ee24845158af928ba170467f87691c3e1a84351814316922cbc2c785410632049c6d385710ade363c268944910d6219c6a891e1105603cc0c94e1f83e607d457c83730b82180441885930e62387c4585433a48650caa2ec603074648cc3b3545b8c1e0ec41d5860b023a048c09082d509f2321aa2cd1130f6e000aa2bc1f303ea33045c781a91679515617589b2a8a707cc0fb800702fd51463ac872aa89f28e40428b00a89b1a0c29184baa8970a743375171853a11fc8b8544980ee10bc2075445a88a095a52bc07914ad511e3c38256a85b0c74a164a6d80ea29b2a22c26f01c950be8f087b5285d510e0f983d908b62e6431a8e04a8831a24383543f8eb21c12a1ec37306de33fc32d8c68a877338432e8c689c4f173471352cba5961bd2a1cc043009e46f45f441db83b611fc14e882f073606e40de87b30f9a492c0e8818e83b70a740ed5423853a151c19083512872076e0ed81d903aa0e6c3d987cd284550e61a885a108fe0a742a38321105e17e40eb81d30f6a492c0da87b0a86f07cc5d181f506e60dac67f9431198150d63698704a867183c1d88704a863183c1d886d50e0950be0c981b501fd48b69168192a85b013c14c8ac3032550ae03e80fea85320b4437850ca84f07e40f98a33053a2e925a7c1f303ea2e9c0d48b4e8c0307cc0fa8600a84b07e40f98a3308fe11d45d2865917392a2e0f981f503ee29ec0d48a8aa847492c0da818ea5ef1e3c3ca50ff829e0c4c97b81dc906307cc0fa870b0c0343fc5d44429885200c4300840f10620f4aa10c5a5253d4fee1ee83e107c61404a0453af87f2123c2448654a75709941035357a58e4fea989c555034d378e1628de2a5bb0cbc353870689db0aa408944e789ce13b41a152c787be120c1f0529786b60b42919c67b22e548461b1829f04d947f6340872a8ee71dcc12d5183a83615bc8c151e78fa606c28ddc40f09021042717c67d0e761ca26f3c02d07a1376e98987809b2b205c42f82b7093e0aec25e81469b0b178c3b34d7180624b1a6b2c3ef07a934d6240868523861a1498e93ab09712f6e264849e970b148c1f04b8184ca444c10587b90fed2dce01490ec967f48fc2e9840e833b06740354b2b800e02aa57dc3b103e60e8c0fb817d1bb605fa56ec4c7224a4eba563c505223529f626493c094db07e40f980e694cf118c0754a5783f207cc22e80e694ab08b40354a4f84660eb23ffd297056d1f9e01780aa87170b0c15b423983e607dc08c91fc8447183c30186110c1635c42648d7481ef009c8f3404183f207cc0fa81f70026001c5278223005e00a40208a2d143628d407b812314c608e49198a66847307e40f98a3503ee286c0fa8a2d07620eac1da83a302fe29940a88d3f1b5a38bc11e938481ef07e40f9804103ee286c0fa8a2d044600a40178a4f000e004c69e8d351b1603dc53e923314aa298c6bf859b0a8205f41c487e703f207cc51a81f7143607d451681e90746295c1c58a6d0b9a077401a87ff15f60c7411c8349031e2b0e3e4922a8fcf1f9c3f491430f9206fc1c7818e87171b749f9438987120e2c546d211037d29f60fc81f3146a07d45168a678352299a52ac3b1044600bc1d583a3076a00a469e80130082293c6c58a5504663614116822704de07e40f98a3503ee286c0a6877d15f643a40fe825294ab07e40f98a3503ee286c0a687fe81ef07e40f98a3503ee286c0bf8a6502a235fa020c223005e00a40208d3d01ee013c0228a4f1b16004c3ffc1f903ea000c98d87f108262b0c10340f7844600bc5278041005234f4003801303e607d40fb8a7d151a06a456e87ff0b3603da3ffcd8b03e607dc56c83c7246620ec0bf8789006e35fa07bc223005e01045278d8b03ee07cc54681f514fa06a456387ff15ba2954595871b01ee2b8445d87e310812cae0fb8ac7152f0eac1d1833e94ab0ec41d5860b03ee1a2426382db1b2a2ad42bf86910e962b823ffc1f715ba07cc54681f514fa180c30585870e121c8438d8ae315c217341b988411c3e1f6a07bc7090e362b84023c3510e6901061118a4f0082004c003802f005207dc0f98a8d03ea29f45ed80f703ee07cc54681f514fa29543ff812915b248cc56d8b2b152e440c0ad80471a7d2cae1d883b504a11ffe1d883ab03ee1ffa57dc0030fe2)))) (q (q (ReplayFast.packedGroup 6 0x75c5a440f5837607cc0fa8af903f228ac54581d30c3a38bc490945d19fe0dcc2e0868901e60c842a3876d03d203d431488a111461e44948847908fe2d145a686470c86471a314c54703ab1ae4a0a40f583ea07e451581bb151604940278b0503e62be40e9861d1c5e2484a2e8cff06e6170407985470eda07a414e8295051e03d45a68b1b16521e5c3c88645104222ec300887503a904960f981f503a61874717892128ba33fc0dd8af90b8207e4515868901e62a2c19085470eda07a40928629169a1aa41c882951636191c3228b4528be1802354c1f503d22a2c0fc8a2b03e62be42e08629169a0dcc44f84790f62387c5a24629853a11fc44f412583e607d457c81d30c3a38bc490945d19fe0dcc0dd81f914562a2c079876d03d2164c2c8858f0ac2158c2af8b7f0c022d145a48e111c422d3432686a9084e497414e8b1b165e37fc6d38347024a0f24414883b029a1e220e9c1f503761dc40d48a8b0c5216442c78b490f6a06ec3148771035207d42c88b450b1e2d240fc8a2b03a62d3423f829d01e62a2c1908547106207440c8838f0f951ed60fa87b5168920c60fc81f5145611fc14e83210a8e183c30580fd0f5e1ecc3e4888b032619cc08e863509fe0f2c5a147b583f207d4515860f0c22010c028916d168518a60fc81f503761dc40d48a2b03a62d342e080f31516151c3b681e90c5221aa0eac1f5037606a40fc8a2b01e62a2c19083b1076a010c0268045049e46f43c2820d28ae206c0a782b705e5074e0fc81f503761dc40d48a2b0b8203cc54583210a8e1db40f981e916fe074c58281d50bf221cc3c887b523c2214c45d8b4716360a545678b450c8620c430091c70e1620bc67f836f0cb62ca25a3cb7f03ea2a2c190854707620eac1da86450c0221d459782db023a48b2567c1f903ea28ac3078611052a021c07f841d008601441dd83f9168520c65bf81f50c8e190c8e387370c0107560dd8771035207d40fc8a2b01e62a2c190876d03e611e423a8b45168e191c58d8659052a33fc1b988310f61074e0dd81a916fe07e40fa8a2b0b8203cc54583210a8e1db40f981e9159e11e423a8b45168e190c30081d30e1607520e9c1a903ea07e451581e9151617045bf8acf08f22d1432186010c8e471c02782990f621cdc0e988b70f9206425bfc1f50b261644300864316892b3e0278299113f227c2fc87b501f91ec60fc81f5145607a42f78479168a191c32191c70c024a4445e87368ee307cc0fc8a330f62509c14a828f16f22dfc3238b9b08f2196c3b847b1837607cc0fa8af90b2a07e451980f315160c843b681e9159e33fc418877108f211fc23a8b9b174a2e7432386430cba2de43008b7f069a1cdc1b893828ee306ec0f981f519fe20c42df8af90b2a03cc54585470eda183c30183b103d20eac30583a303ee1e4445d887b0c021d2c8fe872b0d0a516c3d8814b060e14c43b848318756182c384874b10612e86028847d169f50bc2fc4acf837607cc0fa8af90b2a03cc54585470eda2b3c0f981f9146607a45a78ba50cb2509432d8b9d0f2e2dfc42a80c108992d3e0f49170959f07cc0dd80f30ad216f42dd8b9d17421964a218ba481e706ec30783b103e603cc0d48ba7159e1c1a5a5c7530d6e1c12567c0f3037606a40f98ba70c3a07cc49f943281e706ec30783b1169e03cc38348a58a5e0f7a0ddc1f503762d2a44fc1d103b248240c848298a8e0c8441443898c461bd20edc63d0c35075e1e58dfe83ab196467f41bd88fe512a0ddc3b103f207cc0f481f5074607dc4e88ba3159e296c0dd8389113e33ec3b6854703ae1874717945d19fe0dcc2e681db19f206f4670865d18d248cc14780bd0f2a43fc407945704ee083418241bd83d207cc5d181f914b607dc567889f19f61db42a38389037607d40eb861d13a238bca2e8cff06e6076c67c85cd03aa11d405f81bd052a31143228cfd0b421e4445d8738837b1e54417878f037a03ea0ebc1f7159e227c67d85470eda0e240dd81f914b607cc5d181e9114a33e414e847f03b6075c0e9836f06d6505c634943928ad22960f98ba303ea50f444f8cfb0eda0e240ea81bb03f2296c0f481f5114a4a4493288bd188a020c6b180af0c8633f466cc5a10e7122960fb8acf113e33ec2a3876d03aa06ec0fc8a5b03e62e8c0f481f5052a0a3c6228c6925ba191c32d8cfd19b233fc2d0873908f217349d3489f8c1e0ec4383861d13a250ca1c4c1d5037607e452d81f7159e07cc5d181e903ea0e5418983210632515c67d8c8b286233fc2e683890d461a9c67e8ceb0b4215040918739113e22ec04180850f22311466c847f0c8e33e21c4c1f7159e0c8467d831328ae183c99741d583ee2b3c307868903aa0c4c1909457265e33ea0eac3ab0c161a241c48cfd0e9607dc56789d10c1e075408e812319d613fc27c861f0beb1a1430d41d583f2296c0ea8c45052a06ec0fb8acf03d222942fa85ed0a8e498c67d87e3286e0e6a452c1f914b607546228083052a07dc567860f0c22229466894230bde167c2cd922519b233ac021916ca84707e452d81f7159e07546228083052a1a240dd81f31746183c0f4926324061f7c3f1804f0f922fa40c7928903a633ec3b6839a871307e452d81d5188a020c14a81f7159e07cc5d185a1284633ec2a383212876047444481d3071150eea118cfb0d1a) (ReplayFast.packedGroup 6 0x1992a45c1f72915526e7cb82c51ee1522e0fa813ea877045c30a921307c24b1c25d84df281a174c309834303ee04faa1cd28d237a0eec30a943b28725284a45949f023214945bf84b7281a526aa4fd439004e0ad416e8229045a082487187f710f2527c7c88f4f261a3e4aa45c0271036204c41c88771a120f1c20983e3293e0f74a458f90a9433db43118f70a93f188c31786971f2d50e6a1c86231f220b2c79f5439a8723e5aa1dc52307be0f8c0139485078e438c41d8837045a207443c822905ba0ad47b7943b1ed952761518110a90b52147a082c31edd1dc61048771290a3dbaa4dc5a309fd35f6292851d068635f46bd8d69261a35b2a4cc7f5292f43a412d5495841235e66bc87f6a92706cc058549184d609a41a047fd8ffa44328ded28d237a3e2c0138f891ed60b14886881b102620e43f883c70c660822a46c7fb103a51ca8dec027237a52347c1856d2572127c1f19124a91b46f4a46883b106e207488f910d290f521c24f548d804e34241e3841307c60f7c1ee850129220b14a465491a5723da2a47c0271a120f1c20983e307be0f74280948da916216c24e548b8fe221dc104820b0d3208b412e872d044e522632e8654a90f15b47b45485858a0b2c79b51bd804e46f2a41c2c528e552069bf90e2a77f4efc1e3547f8fe220cc43b8209078e18ec34b52c9a5921a62a3ec56d224151ee40d910ca8f31d6437054778ada100aa3ac7f9103651ce9bf8208a39f009c3f88833239e370a9bfc22d26fe0ad2a38c52f25ba485aa37c07723b551b630a83010eb22d1c11486e10a364a22a35c3f307b947c603b861723e151a63fc8608a8cf168c2d5840ea8cb1e24432918ea51b4a34a3054638ada1012a30d4610c4e188c7af54619ec6517e3128f92a75712f46bd84cd27554da61629368a8bb061ca214f338232045c7995443805e0512a1ec515096d47ce30b91f2a8730b2c7a154138afe4db469a8410a51b18548fe9439251a504c31284bd1f123e4429184cd24263cfaa09c4bd1ec21334a09528da87250f431280270c2a3e246bb8523270e510c8e9928d16fe4b1ca06846528b7168c1a1538790764e1aa25d2dd07c150f6a1c80271ec23d742919387107620748868f56a87718c434b5439a87650f4a1994390c4a009ca2588a51eda0f8c16283c71076515e40e878904420ad2a25c027288621946da54439e9e00fc3c4543d804e3d6ca1e9387106e447c30b849f0ad60f7c7b28b47168a155c9d0543d804e140424e885b10660f1c1f192b8a877131c7b094398c4a3e42a1bcf5b286718947c05431858a0824a17c7f1285b204c886542788ca0d0aa12cf6b2847148c25b4c1f9e7a307c7a654139eba504c79a51078ada441a9c3d387078d505610b82b49bd70b146f544fd90c2503a27dc4fd0c0a13eaa09c52324254fce3128f6ca79b02cc88653ab83ee07d40a18d66a7270b7437353798a020b7437486e2a6570ba48b2532185721c3c16e874d0dcd4b7632f86e6a5af10b41a152958b0a0132943c2c5250b15bc89052659e7a13347c5412580ee185c2068125015d06968b081a52437153c1ed5201854a0a1a8fec45b1c59479626384c91e812e1622d8b84a34b15748d251db88b6471e20691bfa7da10428dec45b27f54696209840ea2e304b487581b304ba02c28b6c861093d388e3b48e22a1ff07bc87f489d8ed22272414c1ef105144fe0f8913ea29f07c48b850e783e250b25c0c01d170138a60f58e2881eb0c4407a442980ee10a2710c02725ad387e1f693cc9c2700bc8df4e118066469238cc4810e31162e14e858a9bff007c9d54b3f884e2cfa6c2c115246933fe01991e4988b0c649434ba18052384a5cdc62126411ec630f87b08ac71a8c2b140f38a8e03ca023c5a1008d0936310803309e60f52125c24d075e092a5ccc54728292dfe08c90e696f30c9c9424b4f8ba24a525a3c681229d2d16340937890f7168443d48418b422102594c3871b092c6e1c39412960b155c9444af9866a4802567c54d26552a2e30f91da94570cd490d489f86f64fca44dc559272521ae00d83e5078d20c619881a28f6b121c08747b1884e491a3b8c209058a0b0c7a047198c0e183424183d307a2188427c46a987420ebc181458b88fe03ec926944a8b13162c2fd85888d3b09ec1154629860208aa300c5430c6a1bca2b1c35f065e0e463a586050e0d0bd62d3874a83af0a7c14341d586b21c643a541d383de0c6441341bb875e0ea41684125890e04448f9810e81eb0dc429d81570d92083c0c882f510421f12079c3210de50136079876d037607e40f981e903ea2a2c2a3832103a61a2430e8e2f01ea06a42ca8a33127e517467f85bf009a014423e8ba1024a1e441c8829511761ce45bc86450c0101360dd81f303ea074c30e8e2f01ea06a449f945d19fe16fc0fc8a330b2a1a240798a8b0a8e1db40f4804d08f21e4445081d4809b06ec07a81a903e607d40e9861d1c5e24fca2e8cff0b7e07e451985950d1203cc54583210a8e1db45cd804d024a191c5bc834d0106480c0908b831122186c34e8b9e824b07cc0fc8a3303d22e94a13847f169d01360f98b9b173207e451985470c1e1844021804d008a4c6c31483f911360f2c4338b9f0246135207ac1d31c5e06ec54581f903ea28ac0928051009a01145a180f50b22163c2b18b452636)) (q (ReplayFast.packedGroup 6 0x557630e8fe2aab740a408a8fe0aab318748495557803e099487755558c3a3caaaa9c61d0c3e42aaaa8c61d20f5553e2f081e2aa9b1fc4a8e55158c3e5452aa5d0cf0c4242a2aa4c61d219d551e13290eaaa8b132426394faaa870b2ca2c5541aa82008400e8fd4aa833c6c0128edeaa7f01ac93a8070aa7b13242638fe8aa77157420755398296046a3ffc2c504ca1ffa887d10f056d54de8f088bcaa6b18747ff55338c3a542aa98c61d1f6d49ce1618eda911b49cc6ff4801858a51d2120c24110022232a97d077022e5492a96c1b10fae206aa95c2c7056d54a63c29474a67b104c99e5527804e4f32a92c0231f79548e0118fd0aa43104c8b8551fa6761e043fc84130f7245c2a8ec02305860822707ce0f04b5546e9399100aa33202c12c52e190164b82a8bc2c72241545630e90b0aa27008c1619474aa2308ac1928226aa1f0ab4a7e52fba5f62052a7dd4fb1f89543608080a8aa173fa408a9030aa13047408d537b84524dec113550785760822a82c7bf02c6059c1898192aa07146c5a25501830e04aaa7fd00b022a3f0aa7ec22704560c9412854fb822a40329dfc4c7277d53e6036806b07c608b41d654f782b2446aa7ac301045153ce01384c9058647daa78c2c7025553be04b8f76a9db207445754eb809204aa5d0c101000e2e828b6c56d22d953a62b6913497432e84418c83100dd539e01182cb099a04aca008d08a9cb00640118e5ca737002c9cd5171800e002c1659170a99f08f402b548984ba3722a43c86b006e4b9a9cdc10121ea039c9aec38303c54a360058411081a157420993c09afb4d7441a469f8d3e1c92092c54909ed025e04b82bb251a507c09291bd297a0b5c017939b0a46149416994c5073a0d741af826b060e08ac114822d004e08243fb9109290e12f40a08063015e10d421e8d7ca90f009c87191f707c6104ca4483dca73752f415d83bb0c2a0f7c1f084b709764b1c9ab83e3097a137c09c85d3068607e4035822d21c5479621e8342906f188c7cd41c98ba64e6a092c2bb004e04940e48005001620dc8f294d727420d74a6794871f16538e886948f9026205c3f890e9041249a412d54878ada4aa42808d95285b4acc1f04837824a0aec41b8f8b1f123dac9d5942c906f20dc409885b056e521a8f7cf89183f188c7c64837804e1fc44198209291e0f1c3198f908393185c8f781c923ca4e841d58c1e8393001c092802705760b5c9d0813104d602c42098d0923ee20ec41b822d103a447c11482dd056a521c7b54125a83e185c03b81c9024a004401782da839351242178077000e07249d0826b016153863fc92a5907243f49528d9aa9bf20e443194dda6b60f1aa2fc62728bd536e29283dea2af11048ab54d980ee108c1a1844f0819535e7c184c71efd22d6208840d0ba222d2a6acf61098e3d72a69c45908455326169835d028152ee017854f0a960504049806ca94f0cbc38354a587ca08f4871547f83ea07e405451efa3de0b5aa37c1b3035d049621783a906ba09ac09254278a9213faa12c35305a54eae013947ea743507c1695265865a0502711c1eb1c4547c60e18140a37b045c16b47718c2a51e204bc6170c2a4a348de84bd27561dc40179265022e529490991f1297a12e40a380110a3a502c04c809706864d9e22986750cc21c4c32a5265897a4eac3b8802f28de307c0a39443038649947c58f83257215649b3850107c24b1ca1353679f164aa4a6752bb8c463e5a932c4bd27561dc40178c1f028e510c0e1926507be0f849638559284d49969d58771097a51bc2638c1f1f1200bc0a386170022026430a84bd2886153c2638f7f005e051c0e081c32756188c7c694250a5252ec16285830686320c645845307fa321260fd46f004e002c08a94cf183e3e2c7c18f510ada49947a1c50107c211042028f43109949969548f8a983f009c017811d0c2e185426382c51f12307c886881b102620e497e87f110ee3944105820904ba08b4114822724ca4aeca5383df07c20f8c1fa865d239a366c9d086df08263e349b38654a94f188c7c685170a520d0a95dc435021202b2932c02f087a070c0584f43903a1e240af82b88ee3479425e86150ee212dc2918f43294e13343118f3e8ee34794a378027097a1854a64877121fa49947c18f9129aa157425692bb0809499601391e529921dc487e84bd0c2a133479f8f331e764bf493294d329ab12cc29186231e85534e25683df07c24b1c1fa8441226e4a0c7a24771a90a1fe440d937f0ee1534695082dd2329533e7b584c71edd3d0e7cb84cd1e8553361ac9168a9970d6419c52d786ea0d02211c42325ad53267b784cd1e6d499672284cd1ca947968f29264a98f0fcc03654b986ea52e2a62c39d07520e9c18394c384a208a2a5ec615297953065978c8b03522e0aa5fc3f507bd52f6288940d096d065e0ca819702e608a48d0d1a1045552ee8b4833929730ddc11554b7850208ac1c08666a96b181c30684fea9671d6439154b1848a08a2a57c6150cc218f439154ad90760f1aa55c3830ccd52a63758c8ea93732245c18151156552062eb81e0a8771b9c9d086dea8730c9c0d151bda37a4a34a1c802f022e50ec291851d0a22522c01394a50686114c1ee83e3078e20ec40e94a129025284a4d82c5294f188c7c854a5822e00bc26f81c3028d528e229949f8cea) (q (ReplayFast.packedGroup 6 0x1c005803b03a21e143be877b28ee1fe48a987d3045a44046ff825d1e0e473c840935324fb104c8f3c0ad016203bc0d980cd07fa06b28e7cdd92b61054e20b80272a36105c16280271bd6052ca93803b006e49f408b93d3221a206c40987bb0fe2054c10595db04ba0994ae892a5082657f426691cf23cd57f672c8dc91d9d57461628fb12ac2416293ed27d1eba39fc83086232686419413295d71df15686291928ea9071fec40e9482aa3700fc9e653d3804e49f616294e2955f1fc4104822d26f5054e16286891e6a13348898097058a1a2401395d11d8e1334abe8152882f052c20b8117155e4f4caac95a12912546c31295db2bc2045c013861d208a3a44afe92a12bfe49f478555ff800e040413f95e7044a01bc03583f5287157f630e825d04ca3c2c0808dc904fe104c952880b2bce57ee137825aabcf040400590f501ca119c0f1527d88324a9493e551b804e00dc1f28189047a475aa44c61d1edd4f4e55795590c4a009c01d87850ff21dec0e88aaf000e002c9e995e10c3a4114a3b822d26ea546c6ff841304ba3c2c05881b3222d4f4e557800b0c3a37848ed510b87ca4f4a557c41722160ba401f8117004e1e1440d8625155e55aa885c417022e442caff95752a6257f416195db2bce57ec30e8e83056e009c40d8813254a1fc420984190416522477e55ff882e442cada81172bfe553616182b726f6204c116954cabff18747a055fd8c3a3d82a9dc61d1f21524e11e951ca217045c0138007001600ec0e880030ef61fc4afe82c32a3a43bc116825d28ee442caf3861d2aae4d4c88b94931df9442e01387810faa002c30e95570362442ca9d55fd804e00ec00187f10ef60744003800b2a6251dcafe822d2ace440412e861d1bfe4d4c88b8edb2927104ca4955fd80161874ad755f99b060e6aa3bc229044e0b74a3b55138f0a544a20bcdeb082e18748464417882e1894afe51518a02357e22d83e0882f052c08d811d1bd6454420b8d5eabef119c22a8342aaf314a423383e09abf187483195b51f15105e013803b0f0a202c3c091090faa07446f595f9000e002c9ba8413082e106420a8259036206ac9a4825d04c615742b485710366229c05895f70a66357c9468f28a2a337acabc95bd0076009c3c087d503a2002c0d8855d22a157f66f59548abf74bf411e87f92a3957e630e8e1aabef187486b55cd80761e12adec61d217e576c7c554d59fae576c79e51e79df645c47da4deb9bd6131c01395f69e87009cae64deb804e56f47a1861d1bd653547b091e72b9953562b6803f2be1479e6f5856d004e56f47a1861d092e5354822928f0a0212848ee911b10be05648f355f58b4e160a9f2c40327ca06c2ae3d5c70f013d0e0138f432bea57de9fd84412be637aaafac4c71e87009c30e8deb2b7a3d0cada8f6e9e8715b47a192a8ab7b009c01d877d0fa656f46f5552daa5a0ae23d4c7a904b535f66be83c8abe715b4987d30f1b6957c63c48865109a4af2af7c56d261e2f6a0a9c12b02a60ad2af6c7892bd72194426856d257957a629495bf88ca0f82adec56d29af07440d84deb804e37aa946c6150eb252bc391846508a61d041a14debab7e4a346f5861d2b9a131cab295b52b7937ae24b8f690c3a535c7c195b9058a1fec40e8209056a37ac11682dd04523d6a0cec007048a0672adfd28d2b7d579e30e905aab7f56fc01d81d10ef61efc3be87d3098e1324ab387852aca12f4312861d210a416ca3a91170362579615d81b30932050c0c38162a51b4a3425e84970296002c08d861d23b6578e0fb83ab03ea0ec41698142abc31874842528d88b64a32a68c26529a1577e81f95dd8c4a420a970c78525c1576e00591beabb3476c7df55d7a51e11a4294939aabab572c7b454d98c4a40faa69d4d30afa15dca6c55d3812e3afaae8c0971d75573e01d931aab9b11a49fd550f8a024a3a93bd28f08d20a0c9ef92ad2b96543c93b55cba51e11a414193df255a49dc03383dcab9306c40ae82b8ab8f1f540d8547784de46b29ded477257221141f193bcab8b11a487a54d38822534c20755c3850e1992ae0c37d050d56fe01d95baab7b189482d51bf94ae46faaddc7892b73219441d94dcab6f132401294deab6b002c947828327be11a40bd80ecaa37009c01d80030efa1fc4874951aab6700ec3c455b18016476aad7cd9f23b556b628b83deab57145ca5f51bfa80a11748df55a9a00a04547de55a7a0ee045c7de55a5a00a046483b55a38c4642b2ad0c61d1f89567e265849eab3b0094266933aab37403408c908cab33401c08a8fbeab2f0de40f14b1b8c2a2c6aacad08b022e3f0aac9d08b0232402aab1d5630232045c7cf559188263722ac7c85310e5563630e9018ab17562c08c81151f99562e80a81171f415626ac48119022a3ecaac4cffb022e3e72aadd55b0232045c7d355878c3a414297ac26f25e9561640e910c963752048af8b1b0e55560e81581171f515606aa481192aff1874818557da756204aabdd569023255e630e90beaaef03cc90f8190aaeb1874834555d8c3a557408c8fa8aae755cc08b8115203d55ce7eb81191f4555c681181151fb555be7ec8115204155b643484d0aad718747f455698c3a408aab3c61d1fb5559630e90c29b6b131c6da5401a22650041e45563a01204547e05561899a4eaaaafd42f0415) (ReplayFast.packedGroup 6 0x56de81981151fd556be7ee81152049566e7dc8115200155163e08166a6bf43a49af4d81801e002c8ed9545022a3602ac9ce73022a398aac8c50523b9539ea738fb4ab07006ca4351d585b24752ac0d1470f2707743c988caaac7009426493faaa8b116c8ed83e10c360e8c1da86030c1e295c14385310db2199a1dbc45b23b60f8430d88b50c06183c1db52e1801e551408a917b25c155163139544aabb003c8bd9086aa8b45ec812553588d23e1aa90c4691f0953be3409088a9ab189c8435449807a4d4a9c3c62721a11cf635886ad0e7a13da970c6271fb912be257861aa3ef06c40ac82b8a217507c12a4aaf8dbe0e04181477988d20a0c3324609806e442a0dcc6b30d5606de1979302833b00ec7ae4153a9aa18a4a2492170bc24e52095c52f0a46046a024c19d02a60124ab1861d2a8a009c9fd812b033a054c02495630c3a551401394fb27f61104af9412b88b65662024d1f70ef213245578119023a009c0ce81530776556434482cb0c120b5c27d95d12b6e56ec3de8893025a04ac9b58697037206dc18e80490a8e06443e388b30e6e321c38482d8a3ef1de4264802727f6116c97087790992009c0ce8aaf023a47dc05a938727f61104adb88932bde578484382cb25b54b868fb877909922abc08e819d25c2576ca449387059656dc7b8889325b54b868fb92e11ea21de2a24d21729aa038c31452e1833a49dc7b451f78ef213240ce86250c3a411416595d127561ef442d911317b636d4779855d289240fa799c52f251d1de65578119033a422c0ce8aaf0232376400591db155e04640ce8153023a1874acd92e11d1a0b2c26683bb09f60b5c84091cf1e0e3ccc312904123ee10543bc80b5270e51a6311908ea70f185429794d5060256423bcd4ef0ef204043d780f914a14b46264886b25a220ea304c0270c124c1e3fd95d0a5c30b2c2668027009608f4a345171807a4b82799c4cd004e45c2557c19d02a6002c6d58f33023a046c24b819d02a61874acd9593239e3b8c2668027033a054c5579387260e1ef43fd95209e67476c8034aaf8c46148c80747cf8c2a14bc371419d9e661f3c162819d098e51f20cec0270f9e06740a9955b058a0adc3128aaeaa6715b4959cdb5098e217c95993fa8f9f067479981530f9e54cc31292a92a620454a9a52a98ada4aa428083e1088247a495f912e8f9f054caae419d9e66054c012819d099a0b1c15b881b10261eec41c804b10ee04ac1e483c70d2e0c842a28191082a18bc3e7419dab06054cac0954d0c4a067408c9534ab234fe437355839e663d4601284c927f61104af74f339e663d44ab3c4c7004e52c616290f72b713d460a98f512ace001c005861d29622fb4ad754b182a63d44ab3861d0016564217bc2f72961559e003800b2ad22fb4ab34f339ea2054cab995db1e66009caae82c5279a443401e8aaf90262abcac4555d8c3a557408a95829ea3054c20d8f512b7b5744abdc81d0715106e01284cd058e0adc40d88130f7620e40258877222604ac09683c707921a5c0dc854508ee106a7a8c02502a655ecaed82c31ea2187415b881b0f0a00f4ade81192a9a418aaded54d1ffd3d46ade81190c3a3d4220dc3210322106caecc8530f951e1e3c39130a9ab0c0429795d911493cce79994d5022a3d32af3cfb1022a3fe2aecc2291136060aae9c03d0f11574601295b1899256e2acac65f07c156466db91daaa4f0ba4969551f8c4a3f0aa8dc2e926a14dd600d9374a9cf188c7dc5477a0d2188c8375401a0864e6e3119046a6eb0f9401b931aa537021459a527d83a21dca8e7c027239d479621a91e4a3cf1d8439251cf85961334a0051718f0a547a79bc625217937ae3128f889743104c003800b23cd105e20995ce833b18748314153882e054c0ce803f22e206740a98deb26e906768e7819d022e054c20b802702961854003800b24fa3cdc16584cd22e200dca00929b2b6a3bcc73c810128ee104c9a780ab0bf618142d485af27362e841ec84b2a3ef009c8fb92a5045a202ca67d5fb044d500620c9400a8ef13341658027000e539c8fb818714a94a6e34495d29e6f473c0ce811702a63cdcada8faca4fb473c0ce811702a6105c013814b25360b2c2669171006e49f47b4903f1d162e0478295ff04524a84116825d2b2247da93ec00b2bb635b48ed5171899a009caa184cd0596009c00387850f12000c99d87f910761edc2098609078e04ac8b8822d07c6061c0c4927ca5373cdcaed8fbea39f054c20b80271bd600ecad9883b239e4a6c9bac6252b294a6e01380030f6e1e143fc800705961334aa1860926760f1c095822d0466104c1f1818722e249f60388e34a39f009c01d877d0fa6454c3c287f90ef607440ce811702a6001c005929b1f5a51dc116910104ba473c6ff8ed124fa4dd28e7d29b033a045c0a991cea53700ec01380030f6e1e143fc877b2b6620ec0e88153082e001c16584cd0c120f1c095822d07c6061c0c4947700e239e28e7c00b1b0e57620cec19d1bd6054c13fc625211506766f58153208237640a5811b239e3dacaed9081253600dc746819d1e0e09e61328419254a1fe4405888c833b001c005810104fe0674af3949104f202a40e08340a537576c8408027000e002c3bd929b26a61e6c12e826508263c1c6e480ad1d1a03bc84583e5299d473e6f58153004e))))) (q (q (q (ReplayFast.packedGroup 6 0x1e48df56038e76195aa04c02728114bee97d9348abe7152437155c591661ce2a77c0210f11067636586c5033a0ae2563c2ed158d53b612e8656876f125c1db54a38e76193a97cc6231f01455e26391569b030ab408843b79b02052c005800f00920edc09892f929da53646c0814b0016003c02483b702624be430d83bb1ea23da401d81d12946421c28294ef10ca558e0138788a9df0124a0d849d2112131c8d89084a947002c00783b722f657a4a7782d90b1207842b78ba2a5f3360409880272bd6003ca9987892b6600fc97c95b5208641143119233208d4be60078f6f246652827a8c469251e0a0cae583dd0a96528c1fc4d8182623604ab1845b1ea24be4803903f02a6566684394fb8c46420aa76c00b1bbe476c84152f9804a558cae8845b2c1d3606098800f25f2009cacc94ff2a66188ca7d92332be50676a76870e826306746c081310c4e56ba0cecd812b8a55340ce5323a6464192304c0250c1157168308d81026250563119064833b009ca0a942d282a580c013934910364bf41768d810c4645948ca826f04ca1e1401d9605033a39fcae28ef8ac0b49dc7c45603804e50546c0813120ca383c3c2803b2b6a3e32ad7c62521a150566c081312c0a188caad4d81ab5e360416195d10ff62074a0a951cac030c9418255af9b0256bcadec027285956be6c086271b0204c410695af2b6d55ce038806d055a0922a84c78122124d22a5fc2ed0a0a1f4289dc519297d3606ab9814b2a1255ccade80272ace3604176850522761f44aa2960120be576c7b2560180925804aed91b11ec158068d8905a9b03559cab995bd004e04c4024906f23620b646c090730ade052c184858920ba3304af8815f2b9305648c155bda906009c0a58049001e002c95495bd05da14149a487d12a8a206c97e95c9076e579e75495cb1f0d57260a58049001e002c1db80492b6a46c47c155bda552009c0a581310092003c00583b72b6a3e1401d94dca363003c8d85573ab7a55caacdc8631c1d55ceab992f98016116c208840d0aba104c97c557382620124007861b2ae6579cacd856d004e44eca9996010cfa162416c86c70d96572489e9602a907009c26394832b7158861bd8338ac3b1cec35956158c06183c2989356a35b07448d65609a0ba575e3119058aba7188c82e513b8ada47a489d911aab930c248018cc10d8e1b2c89e55af8c4a188cacd55898b060132ab9c1312c2a188c95495aeaae300d4af6551b85860ad440e95d08437183ca8d41318436052c024800f00160edc098419da85a06743c2551b8c1613d4af152b180364ac2098c0270261435e79b9056a06b18947924c8b903a47da098c21b0296046c86b8049000e002cb0e858905b252c4a16903520c6419c82b93cd26860b142b8803b006e09741328c8b1eba39fc77c81312a1940d6024961d2962086c70795b50f0a00ec7c58f8f1efe4d0ca41825d115e40d2a6ec7851c1d52c60079232a2b715b48ad548d881e01342158342a1af009c86b53fb8c4a3c7a9dfc6251df9435e00780490c3619ec34090d6a50f131ca5850d78436052c024800f00160edc86b93bf291a131c94393cd27f600eca9a548da85a416cada8e0f2b9a3e0a9dfd42d02964ae4af692a907c600ec8928f612bae4a3c77e850108324ad286bd42d21ae4efc82d928720bd435ea1692b921ae4aa41f191251d0550b601f951aa77f4d547548e0f0fae218cb048784a6ab4bf4707c81b1016383a987c7d32212572286bc56d21ad455e8ab93faa50b131cadc51a58ad657c2871c41904ca31ca86bc03723ba4d54280942c8ffb131ca6e421b804e086a20dc56b225d086e8d288a507c6485c2208153022a086c024800f0c361a0433d90d70ffa116c20d47fdab12418c26687fca1af0f8c8338fe721ae0b0c26690e3046a434a8d2c21b0092003c005961d205e48cc81582c5221a206c40988170fe222a4105825d206a0edc80f50358ae24a943868f4588261cb432b421b8092003c30d86810cf640d408a9217114a054c22083e31e8a4a1c94293bf08b6086cab84f4587c64c3c8d295db2b7a3d128d2d5bd2c4140d600780490c3619ec8d29035250e18948185035a34a003c024861b0d02189481a51a5801e012430d867b0d02002c8d292871ffe0edca4654ad90da143a943c4c7250d52369549022a34b002c8019039098e0b14a468865107636d424f8d09234a409a942c2c309924a1220dc41b043655ca20dc21b083642fa10dd283043621327a2cff11e8a131cae994acac433f7c8928ff0a1ef43dcae8561f8c4a40a210ec21d05715876007917aac3700f43c3421b8f1620743c482b90436096ab0cc78b2bd5585e01a8e86a77f3eec7db856f277d449626391251b694a561d1860b07560cf494a5615a55255ba987c44108b64c3ab09c56d20bd4c3e98784c92bde417c82d82c725094c3e7dd8fb11f6e15bc98751578ad6455a8e2d1c50de10846103821104ad054e08a8152ac23189c864560f88d2574c7b4560da69200ec059560b85d20bb48324d799af25472b04c56f2836056c0d8560788ba0f82b02d605022e04647d55605a05a04547f2554580760744aa28780ac0704547dd56019f6e04547ff55ff9af6476aafec56f2b8f00ec0e895c6a5f30f741f083e30a024be46cd55f39f8e045480755e1a3c2232aaddc0210f09) (ReplayFast.packedGroup 6 0xe8c25846338c8e104c1d18e0103ae1994220825d004e48a420088450fe220cc10383c50c66084c6e34e018c1618441dd83fb087e026c0fc81f301ce104c308860b07760fec21f809b04ba11049dd826f2451293e12e8dc107560e8c52781fb22ea00441db8e01096312c4702c339009937060fc81f729f1293e6a38dc1149e0f9470252bd90c643f495e5681acfe35c46b28342acff13a42778342acfb16d40e6567b8662496ab3cc5ab09f14b3e2a992ceacef15540c1433f86b20cfab3ac54f0aaa12dab24c5552c9159ce9198706958707ac0a783131586062ab38c5490b5a0d0ab37c37f03020782b36c18103c559ae3718766a64b13dc99284f8acd304dc92d48238c7211ec445882307d5599e0fd8302accb23fc0085663855209b2b30c09d04d9597e1b0826cacbb24dc008563d927e00426fbc357067137b604f963c82eb0dfc2eb85a903c649e40ba41ad8ada06b26cec3bd2c890ac624982b09b2705ac0084d899b1237b46c984cd1c3136266ce8d89099637da6cec4c709923672b2dc35d2c7505d60ba8010acb30dfcb005657807a1e12b2ad3f90ccd594e03b8d84aca31374b175219864e486296bc32325ad0bf6059911085030a0417e564f897a0512b26c13f028a16bc0e552198a9e4862b25c5a30baa0d0ab24c1390345591e7bf85711f1d5916b22856d0ade429ab22d0af0ae2427ab09d61320ce15c482b56138ade584ab21c129249143fe05f90fea2cf14148b38166a6cb4d94826905109963eba9b2d64326ca3ecab21c4cd0992418ab20c5310a960f72aa7c0e52a9e03a2b1fc5b5039558f62d981caac7704d48db56318bc2036c0f048119022232a158c2b1021d58be33f84b8ac530df41528340abff155c37f55f58cfa1acc3558557065e1c12966c4652599579e329864f06c616b43a555c98cfe138425b55bd8b4615242e88342aa7b121c1ee5465a8ca0f52a9ac365236d548e96786b0aa431064201550f891e193aa84c1c30b6d53de37e855b030205fca5fc37f060952ee2ad83350e09521e2ed872aa8cb0f5c89684b8a80f174c1a153dd87aa0f4c2a493dca61f07ec00852fb84ca45c287fc36b21fd22762e2889ca50f1524a5d514f8ede453a89fc76f227d1e8e01087a29c531da47145285804e548a709c1171c2549263b59248a46f18748d8521b805a48da5cdc67f1735012e012804aa2a3156490d4ac7865a0b4a065c02701951de60808075251e11a407390f50bba4d7234fc6251c79058628282ed25f5056e13a9164819705840ad92a90195057eafa87248197056c0af8ff301964a1c34f815b22a200eca8492848d3f4314b068f8082bf032c3bc869f02bd1de60ad80cb016a1de42b795c9158e1404a9083e08197056ca41815b03f648cc9438f832b66032cadc5287a4ee056a3bcc3bb2bce54d402183dd280e123c3bc51518c463e1234fc03b2bfa5424866415f9f0a52fc7c3415b82b61a7c0af942d2ba51fbe31290c48d3f1fbc01d95b32bfa1e0443291092c621a7c15c82dd168e140424e95bd2ba23ec27cdc5fd0b051fbe3f7869f1eb64a1c7cd962e9fdf0d5419c4f9baaf2370434083b7251e1d6423485010a2e19841ee8667091e0f8c1378343281248cc39d825b0992002439190e91f6215742d48d948fdf58c434f8f5b2a1e572234fc62502bf50b482c415b8ada056ca32877d261e1e020adc56d02b606c43e9881710be0ae40af918e82b7056ca7b41618d3e05843f795b32ba256e42638f9b1fe600eca8495bd1fdd3fce33e861d22e93e6e01d95092bfa56f47f947efac0a520c7cd850505da1f443f786231f2a19f4a9d91748fdf520c3f74f9ba90e18748ba867d22a23e6aa43d6051f2d46fe33e917282c3058434f450388b6102a0b0c1fb0a0646fc0b092330195445e22d83dc9b430f9411e93e2819700ec00187f10efa454c25f84c32b6657440e89483290e0b74115822904de08b43d380cb2202082423a82bf2b8e56f488b85671b42020c453548780764d428dfd4832c0a07ec91987efabfe01dc7648265237e219441d845b1abe0f7428083e309421fbc6cd51bf8f1658b495f82528a07520cb0281fb0a0656ccadc92332b7a54f2281c1fb24663e420b0c03b0ef61efc00187f10efa454cad9883b10ca0744a43933b0826127c24e83c70aba140c23b840b08821e9c066826f051e089c115822d05ba5474880820902c2021c15e92248d3f1a7ca169605237e1414176954528c15796006861aa37f58147b195b310ca58a426495bd1f71373631290de8d3f37348df96050c2a1a7aadec03b0f0244243e084bd03a2579234fc45b0eb2453433382a5050e0e7c1be837727ae1a7c3b851bf9b9a4544943861d2b7937366e6917b001a46fcb1cc45b0eb2476c33383a3076a0a1ab15c1b32c55589639d87229b9b5894a1691511b9a3d94ae3855d08b6490c00684109b9b373403c91daa2a34544ae4c56f0fa257248ee5625a50e50b424b962520e257f47b05637830e0512af2d5c7222e579415b5285a5521e2494290c8ac6b15b4866563383a224f2960d0f1258158c6a16905eaa4f00fca93562fa85a416a9bcc4c7058a1a5c24e9379056958b640e82b8ac570aec0a351bf801a46fab14c45b22721272aded5bd20e1589e8fb94eeac4b01e422e88b52c0d588e0e882e92a59583e23b88a6ac0b)) (q (ReplayFast.packedGroup 6 0x4ecc6b482051aaa494401880750156026ca3f4205808a446c1028d7f22f212f488987b90fee551a9d9c045040a35fc528934722f212f402282051afe4f149d98d54a78b01141028d7f004607d40fc934721de097421d80aea7670074a2c5347808a07e40fb8035252b486c69f5179a2f201141028d7f03ee36ac16393bb22fe048c559517f83ea2cba8bcd11b2776321a88dc045040a35fc528c2c71b55287e0fc81f503ee29445178121143d08160228033291636ac00582c52236443c102820904ba007ca3f8d54a23701140fc81f7045a01ac69f823d1b65446630781f50c1607dc0a1802f1c4b13d408b948a9c3b0b2c5c44dd9808a35bcae38dac9b9701141d883ab076a0e8c69f938507ca36b26e3c3b1076a09225fcc2ed1b952f365e6805697634f146ab4afb83f207d401480aa808b0114914449b846608f46e343b388260eca11cc027041101162ae804503f207d411c8dd91b7e2bec03b92511ba218cca298029005e14046a18d870026132424d8a5710ca4b646b6463383f207d4a3f863301552bee0228e1d1ba208e46ec83b715f62ec45fc4e1d808a356411c8265008a35641d583b103ea0ed40fb826d1c3a0454019948b22fe050270ec045076207d41d58d8705a206d458b89190596086c6f04e15962e29dc0938b209bfb07e40fa80af015601dc0204def87560e8c2bf8e04808b08e40224de5847a28ea6bcc4b1015d31b61618d78957b07d40fb84e3276528e600c823321e502ce8868019016519268bd8dc4808b0ec41da80451472003c6e28649176214bc91e8249000e183c0fc81f700d64d5a324c649147201141db8dc5001e48f46fe86231be528e632481f303ee05f40bf850105ba4eec026855d223528a61618d8a843748f46e240458c9207d40fb8045022a086c0198141291612f415d81f303ee05f40bf82dd0a024462022c6490c1e182c27c8a291b3e0eac1d882d503f20ed40fb82c518da131c6c5921b1a7a00646cc8251047a28e45498209008a43c2514c649058628a2543c55d1c0928a61d583b105aa182c30784f903f207d41da81f718da13242658df92436352c5438a791452013c12891f4950f180c0fc81f303ea182c0fb8123036a2a1c6b181a924a2160c55e4c6d83e607d459a8b8903524482324c649176231b26e2c603252919263248dc49993382c6c7959d1bd12ec60f981f702a614bc0bf4b91976233240a88b909763055c0a78bb098db38743118e1497f337943118dde979b1e6c3bd4b2b85d20bc46f24a978c4a394a324c6251c2912c60fc81f507560ed4136809b05b6010430f803109610b6e0fc81f500162caa020c09b076a0eac13681f903ea0b6c02084b181560034636861a80830ed41d5826d005e00a400984b100fa0974307861107f2010432483e51a7a2a5c1618d42952f004c9a3820a8c930ec41da825d07560e8c6a48d99179a082c54b87f909924b143244bcd9b320b0c6ef4a978416295602587f88c934e1411c8e1485b712c404d83b5075609b403e860f076207e40fa86110c1607dc30e87070c9202ac014802f04a20fe427f82db008229547128d491b320b2c2668ab900aa47d252ac3b107560b6c0fa81f707ca352c69e8a55059632a431d91f48c93097430e86491c4a4d0c6ef464984ba0ed41d5826d096218740028075152e183c0fc81f50c2207dc32484bd0282221c5e683f900d608b49a39100979b0ec41d582db0c1e1c1c0fc83b503ee01b41288a551a9629ae01a90f1258529562668d3d047a0f945e6868f17f1221e6bd84cd1acd192600281f903ee097425883b5075609b403a8a5500da192c32486030c1637bc44396150b0652ca443c3df03f207dc036864b0c3a192430a825d074645e429181d7110e0f943128d40910f221c11e8a6a94ab183c0fc861103ee0f8c1fc8a55110d45e60fc83b503ee01b41ee94fd088209bc32f87230aba094c897880b1b5e4ac46a34def847236fe301860b0b0648a254bc0270963026c1da83ab04da0974258800500ea192c6b792290c06182c2c18685152e18746fc93431ba12a5e1d881f9076a07dc54b80191a8a01ac8ba8248952f45c48ba8dbe896307e40fa80ab001200a40178c6d0962186a325c6030c16161c54b44b19b16351430783b103ea0eac30583b503ee18746fc84ff05b609446f980a5859608f48fa409bad0a0ed41d5826d087637a404d80a50c9637448bc8d45288a07ec008917509624aa46f75445876207e41da81f7049201aa8bcd685076a0eac136843b013609740fc81f3003256248bc8dbf007245c43c28d6f10165112ac4c0192b115a2e00c878525fa00d46b45589ad0a09741d583b504da10ec6d6803726f945e60fd86030756182c1da83a304da10bc8bc8119067256228bcc0a522f136a601e803b1b514ed601381f903ee4c6c00183e30fe24ed4039568980724b02a59c68129654e069c08258ad0f571c6aa4d4d80424c6a535c60f07621c1c0fc81f31a7635246a68d4b0dd629aab42c63329f15a0e0fc81f700d953e61da83ab04d94eee1d583a306712a5e54b804c9c030124258861a949f006c0128d3c8c67026c0528633082610bc3258a4e8c670eec308860b07f610fc32580a5013638043194c6d8c06182c9148c6d0c06182c2c1522987560e8c7024e0183f645d400883b7096204c46ec44b18756) (q (ReplayFast.packedGroup 6 0x3572075c61d2c0502de0fc81f5015e0eac1d180b71a9e2a1c07540b780820eac1d18a872b8d026e04d81f903ea12c4057804103ee357413282db029a098204dc1f903ea12c40578041007e02dc6ab841904ca026a05bcf51008200ec01b803f011207e40fb8d6b1a7635cc457800500d601b411683e31fe635ec50c8d4f0832473c6cd8d67107602dc3fd95069433002c0028dfc915f010401d803f1ad600dc69d808915f6353c7f983ab1af6473c6b3802b274202da3f3c037007634ea397d4051a9d12b62b895c684c3098450c40eb83f207cc3c49133109a09bc202844101d50b6e0fc81f303ea2dec57a80851461026e02081f303ee09645528b7b0136202a130c1f503ee29dc0428aa4843700ec0e89370813705343c240898c1e0ec41d5860b07460cec10d8dc505b6026c16a84ff04c212b40fa81f70112367c0da8b4914f6049c597408983ea02246d381b5099a2d22256c1f51bf2362c16381b5165d098616d821b03f207d41308df91ab602bc1e0c25d2685098610d860f0c16026c27f83ab07620b5416d8dc507460cec1e082611452358a130c1f903ea09821e0c1f903ea3544130c0af04ba0f0204dc2db0136086c1d583a30676192c13084ad1ac6013469f825b04de299ca3d44ad83f207d403b87e684c30b6c10d82611bf20b86132934284c337141d583a3067609941e041e980564c3a044c02100820134a16855d03ee287c1e080892b8e1dac39782610e1e07a43eb95bb035e06c40a6808b159107a602081e91016206c12d82b906e20b8490a42db87560e8c19d804d0aba01046e8864b115e322a04dc21b07560e8c19d804d07620b6c6e28117095a12a416a8abd1aaa37846ac8d87099a026c66a4d55808207cc0fb8d5529360b146cf4d55808207cc0fb82c329352af61d583b11b8a045c16a83a306760134256804103e607dc6e88df91b160b1ca4d4a29899a0b1c643421b9b8a086c1d583a30676192c55e8c8b03f207d46aa8d5b00ee02bc055825d103200bc5144d55808201340fc81f5078209740578d3f04b609bc533881b05720b74174822b1aad299e2ae804103f207cc3eb94d714ce353a69fc041009a15740fb880b10121f5c88494d703620ae48fb8d4f029e1e1403c88ff22b90f06020804d0aba07dc12c9195101620243eb9109036247dc0a7815d0f0a2b2456683c109462b2a645c64b008207e40fa8dd11ab201dc0578c7304ba4e046a14abd87560e8c19d8abc915f0084ae38a571ad9022645688af0fae1e2c40e81af04b247dc0448784957b01f41d583b504da07e40fa8a5984ca291250fc70d115a22bc3eb8c8b2b75086e30e800f0cfe186a04dc1f903ea29640428b4880830114020800f1a7e36b41db8e011b61010610d8045013636dc55e84130082188450f4041808a086c6d78abd082607e40fa8dad0832355402080ae9a7f086c022809b1b6e188455e8413143f12c4b01864a8437287c0228d3f1aaa2af4209809b1b6e0ec41d583a31b56086c52884e123be35fc19e82d1036a0b0c8bf421b808a026c6db8a1f1a7e355455e81f903ea0eac1d1821b067223740428920943f011404d8db7143e19fc33e8dc4943f011450f800d013645cc6db4a1f957a104c0228d3f1aaa36b422d8a1e9a7f2af4209804503f207d403b8afb015e34fc12e8a572d161fe49618db2957b01146e58d55157a36bc04d8db707620e8c7128d69223636b46f2929d1a7e4ed46d48dc103f6445c030822924660c1a6f2c0451b96379288dc0451b96355413280451c4a35a40228dcb1aaa07e40fb929d252937060228035268e34fc6e08daca233099412b4e25808a2af452b8dae9b97011455e8daf03f207d492880771b5a009c6398d3f14ae35a401a8dcb263531ce014911b15f52af6022809b1b6e0fec2588abd18e646fc70ec00d001251fa639ce1d277601342ae8c729c3b01146f2c2651aa92af61fd864a94ab43a412b4a51822e2af250fc045083210346d7409b81361a241d883ab05a508160438b20816f183c0fa860b03ee38940a1409b813602dc528804514aa355420982051ad21a2430783b103f207d41d5860b076a0e8c0fb8a1f028613d470e811729160014015936d1a7e1d2c078938504a24ebc6e58de49c3b2954a7c4a1f808a29546aa80b722f2026c344860f03ea182c6bf84ff05964a6c50f4a55813602dc5288413008a45e46d6868903f207d488c8077015e35fc57d825d1a7e0b2c52a90ea94a3104c0228dad03f207d46d784191aaa02bc16d8040816f01141028d6922f2026c6d686890c1e07d430581f7016e050c88c84f51aaa045c010948b079200ac41d92d91a7d02de8bc8045013636b46bf8025079220ec0228d7f22f21a24307860b013613fc50f8dad004a08146b481f30f1202dc70e4205808a026c6d69179040a00849db83c910761ef434493b31afe294488953b7808a026c6d6820508261064a028daea76701146d6860f03f207cc0fa860b03ee050c27a8117291600140738441276610642318daea767008402283c9106a211c52b84011b5d45e6022809b1b5a07d40fb84bd099a050c6bf4205808a026c3448d55223235fc1658a570409446eb42947e840b0114344809b223235fc307860b09fe36b42668a1f00ea07e40fa81f7157212c431980af0052104c69f804f276d026e02281f903ea) (ReplayFast.packedGroup 6 0x121cb1881e5073a0e7c1d0837f022247fc2438111021e06540158115148a070c09f814109e20b4a522c1950056146416a83f32a7a531a020c041096d28de00580e89463120c247914c945f18545bf8525040901060209464945301048854a2580824f7250fc0412cfd28660209670910f0104b1447e780825a023cfc0412c951cbe02095bc8c97010496b464980824792319c041238d184602095f68c1f0104946460b8082534a301c0412825108e020842289cf01048ed44b180825242255c04109cd126e02093ec885301042144417808250621e4c04122590ee60208d34876b010470f4255808209521d8c0411c210eae020919c8747010489b4343808244521a0c04123990b6e02083b885ab01041a1422380820d02102c04107c2174c96384b7297a516a0fcc041084e49b400291da83ef15ac8ac41f58ed20db491541f38082168c27b8523258e501c1f040b7864e069a052c62320e502461f894da81130f8c1ea404d805a4872022d3cf0afe002c208404183ee02240fc921b076201041da825107560e8c19c804d0012011405b83070c1e180c11482db03e614c4255916280830eac1d18e050746011405b83b1060e07dc04481f92436183c30181f50756182c1da83c90b0e160c5288705044648f416a825104520b6c0f98b4f014a01045818be3152a2f2c0908090808301045958bf883e708140f942238112180c30583c90b0629441d18045016e0ec418381f703f2486c02083b5001a07ec111919f096251fc16d8bb1165625621e4c3c90c06011430780b70afe14c46af43c994ae0e8c02280b707620c1c0fb808903f2486c30183b50ece116c33394c3050d0816102804085b7126c6a482351a8107ce02081f303ee37d2102c20502ba055c8b54205808207cc0fb8a9b029e2dd205bc0890c3e02da052c3b1076a09441d582d303ea07dc6a18ddf1bc202946c340b7840a2e1405b4223808207cc0fa81f7123e23c40a78914816f081405b8dc522f6003452b9638840b36fc02283b1074602dc18180890c060eac30586830672192c02682230a4646d4102800f2479088e1d583a3067201343258045076202dc1818e17168d081630783b10e0e1b8a05bc1fb0c92026e341861a812336646cf86eb1b45022605b8089085e295c04d80911ac235dc0108205036a366411182db00560f8cb4142db8082026c20b80888447026c02080b714ae02446bb803b011210bc6b080210efa454c0e8860f0c220fe46a480f10791024602080b7011210bc52b809b08264dd404883e304465a0c69b8d3b004208149e180b714ae02441f182232d060b6c020809b0112104c9ba80b7085e07d40fb8d3700424cec25e81411a86045c09842238082026c044841326ea02dc2178a5703ea07dc00982231a6e0b6c69d933b040a12f40da8d3d02860aecaab4223800e004c04883e3008207e40fb8073005608b46e383dd07be1104280822307ff1e9c95f95448447022405b8407085e295c04d84131a9e359c6ff87f91072342425e88872c5e088a048c09b008202dc044842f14ae104c31983ff002600acae783c51a9e359c41a81b50f3e099404846338082026c044841326ea02dc2178a571a6e0b6c6a643ff83ee0ed405b8089085e295ca9f822d0136104c02083ff000200ec1e28d4f10761fec6ff43ff8112026c209802726350f2695180cc816f026c31980b707fe293c3058611011210fc20980410e5e1334ace83c9006e0b6c41a8d471c1a29b2397c08907fe026c05b8413008234f49ba8d988c6718443058089087e192c04d96851c3a46fc04480b701360ffc52784130082382c6a5803726a50ffe04d8027016e182c3088089087e026c017863300ea0b6c0fb81f500164cf40a042db8fce010205bc0890136182c308843f076207d41d581f718e600a40058dbf016e522c0a084e505a502de3058611011210fc04d8c7303f200a40fb806d0c960f8c0358075045a026c044841300820ec41da82491fe6009c6cd931b107600ec3fd8d671b8635ea04dc09b00820ffc6ad872f1ade01d404480b7096251fc0148d45006e29b42208de91432104c16d4a1994321cbc6b74a1980260ffc6ad807528fe295c258472f8112104c02081d1016e4f946f440b7816e0ffe00f860b0c22022403e843f14ae376216dd10507fd02de6ad842f011301040fc81f501120b6c05b825d143235bc01d8a1f1ab601dc0558afb002635143c287f90e5d287e1d583a3150e007c0448dd91433501416d40b781120b6c02080b703a250146b740b7811207e40fa80af016e356a16dc4b105b50816020803b0f021f5410242db81120b6c6ad81f903ea0eac1d1826506722912457c2c52aad1cbe9618df28113009c04442db83f207d46bc408980820eac1da872f00fa02240e8826d016d026e2ae92288113022404d804105b601e46f78d75019635b216dc2db01351cbe04d88af0e5e0114914855d2d0d22be04d807705b7116c20642618576376a05bc0b705b508160e881aa829b097407540b783f207cc0fa80b715fa020c51b40b783f207cc0fa808b010e289204dc089096203ac25880b701360534130860f0c1613fc0fc81f51b1e382c66481b5099a08145174261a9de21341d583a3150e54820a6d5e3013602dca77883b097a342420c8e0b279a375205bc09b03f207d425880af016e)))) (q (q (ReplayFast.packedGroup 6 0x12ac32b825d07823eb40a381fb1f5a181c2fd800d28ce40fc50f84df207a41046da934510bd2146162899c89571a2403f8619001e00240fd85ab238610dc0a393651f5a0b144d2407f8c32214444789e300fe50841a985a52c421c8a03fcb7b04ca0b6442889d705b212ac497807f139924be50788ed85b2248203fc07f13c6169416c818d91da274203fc88f0d1201fc08e924880ff2dec16c861910a212ac30b888f0d560cbc2fd858d03760b441ce81e3029601fc1a7800f001207ec006892f0fbe06343e48043048e59944ad81230a820c740c7492f801e002400681bf024659920c6c00f001200343ef87c92cca048c2a0818c80ff17ec507861910a212ac30b888f0d560cbc168839d03ca01fc30281a717c6186442884ab0c2e223c355832f05a20e745c2800f13c6169416c91c313a215c42b7892f1e392e165bd834f13c6169416c861910a212ac30b888f0d561a242c68047116222ec43687e3037e04740918b8513a12f8e004800d2a192e160078009001a06a4b32963d145605c40a589cf0b76126429a850a96f701fc5bd82d912e92dee42889e30b4a186444794210e460d4cb104a0f90a201fc2d98b7c93df0ce416c837b0e45223e428807f0c2e223c2d98656911f223c25582d70012003c0a0832d05a60d4c4f185a513a1278e30b807f10a2195a447c4ab05ae00240078141065a0b4c1a989210c3212ac007855d09720cb4169835310a21ca40fd86070c0a00342fd948d2c260b5c1d4839d294e223a497c00d0aba10442fd846303ca23b60d4893e911f0474007800903f600340d4963d03c606540b8816f048e275c4ea89cd139e26cc4ad8499062a08d444748518956003c004835f0b6a1d1416b926505a51f8649483bd12490e3e041808512f101fe1c7874500fd0e3e1ad84ab001e002416b9177075e0cb48f8826c80ff0d6c25586190c2e1aac19782d1071e157403f9509140d01fe1ad86050bf601fc216c64904d901fe42881ed0c8e12ac1ad86190c2e1aac19782d1071e0474344807f0c0a16341d0828905520a7c15388ed085a1c143f089fb141e1dbc23f8b7b0cc61b4c50047e190821f843f1878f1176011c384833b12b6274c4e3847f00a603fa476c8ed10821f8c45d80470e120cec46e442d895601fc1ad86190c2e1aac19782d1023a0e3c3238851053e0a9c497842d05120e840f6800f0aba12e434489e310821f843f1878f1176011c384833b13a611fc5fc80fe93c712ac344858d13f6283c3b7847f16f628041ec8664925f0a9c14f82a903da1a242c68009249227ec50788ed12d61dbc23f8b7b140219941ec89e300de014c31c8e3c90a3191c2d9838f0aba1a241ad86050bf61924b31826d07420a24497438f871e21442d985a5125921461ad86190956185c355832f05a20474344807f0b1a003c004800d07ae281c0e180ab028224a44928b8510a2248a1c7c35b0c3212ac30b86ab065e0b4408e868900fe16340078009001a06cc0a0838f141227ec2d291a713de281c0558b8513c6214629e83bd10fa13544348850970b181c302806507f1281e30b8a06871f492403fc35b0b1a185c03e966304da0e8414483af05560b4c34487450c9e16cc2d2892f00fe281450488e706a211fc1c7873880ff0d6c03e917d2cc609b41d0828905560ebc16986890e8a185c32785b30b4a10ac49784ab03760024007814104ba0aec03f4b7b8b76126429a956d105901fe30c800f238617ec004800d03520ce446e963d284201fc0f1816f19a924be4968933119e24bc5d8847f228a0e3e1c788b88957185c2d585ad095601f45bd835b140f193c353c2ab04d912ae2d18b85095616bc2d685ab001a519c15d86070c0a17ec30b8be30cae1a2427886a704ba4a5c1ad839f061a0cac1968323140e24b449988f1122e24c448f8bb10a8e451445b878d0f922e6437a86b70d8618ec49589230a620fe40a58c2580860642503ccc9140e2844612811f0672282494f8cd4940f1a242fd858d06a2492439c811f116e1e3419c929f19aa26f45038b990d6e1af43b38a0a99ab07ecb0989b312b608548774cc9801e002400683392cc92f8e16b8139023a168c5c285af0b5a16ac0069467001e002430b865706b645dc949839f061a0cbc1918be318e6309448888410fc622ec43d870919170cecb324c73942221043f188bb10f61c2419d89d4984b18642a38c2518e60ce43944c738676275a612c5fb0b1a0d4442092030fbe1f8c3e488bb031e21ec0a587090676078c5fc89bd029e25225fcc70903f6584c119895a97c70ce44904bb18e120cec4904b858c32003c99c965105ad12ae30385fb0956287c16b4b7d8c2e195a5bdc6170b5a16ac32b4b7786f246ba597c1fb1f523edc1748fc4955f18640fd8aaf06111bce7408eb505d63a3a18fc31f0c6e1bca595c1111656036c06e8b7696572df406c8c2496070a7407e4041822e00cc271804095fb49ac3334afb90761fec41a90e915eb09944464abd87c24b1c2e982d48dcb00740da821a816f05fc0c28555016d0186180852f03f60f841ef822b0452004403093570aae197c3724a87822a06540bf4a7b848609141114a6d8b6a54d2533ca671d220b2c72d4a67858a0b0c7324a579d660b147474a518d025142527c5d907a6120451241c9896e072425d477f8efe0962522c5e101b6) (ReplayFast.packedGroup 6 0x97432782ab2cbe01f40e1809d04e6268446c847900120f5c0fd800f097226949b289af0c0a1a2c4d6928912ae08bc119823501fe1eb4427841d098e13347f04273801a103c30c800f0972185c00483d704e60b2c1628fc11f7a3efc2b684c713e909ce006840f0c32003c25c82f304e642341618fe284e715b413942f39fb60b0c842427384b208c640587d7035d021627882730c2e02142d585a30cae08c403f82f313390216278827305e602140fd85b7054e1f84336826c8fc301fc4d286190c2e1acc4d786050bf601f432487e1251220822dbc07f05e6269430c861709e209cc35989af010a18144b885b725120994410c8fb135a048c34592488b6f01fc17980850012003c0a3889b133e181419881a700c6236423e8043134a186430b84f104e61acc4d783510b1a25c4944826504be26b407f868b2b8a1eb21e0c35504d90bce2788273010a01fc30285fb0c32185c2db864f0ca216ac2d2864908560a9c13686b306aa0f0439482f28fc30cc4004800d016202ac1538063233d0f0603f86050bf6186400780090c2e193c32885ab23861694324842b054e09b40a383550e520f022dbc08503f60abc2db8745866209222dbc085055e07ec12484f10b6e09cc488812106320024007807f027e021430c861703f60e9c19283331386284435685470e8a3f147db82e905d648c490f86f08e8b151c09083190692163430b81fb0d1e27ec2d58657140e01f49018043049516de04282af09e209cc30b81fb04920e7c1d3833306621d143f0868d0d2227e42d586570b6e31ca3f0d24900fa0994136833912e91d160908cc88b6f01f450344df89be0b0c165909289bf137c7f444f1810a16dc27887e10b5601fc48e893306961d14157858d0c32003c004861703f60034124824b073e0c3419283330662010c32b8bb1123e24c4356813f11e2281c39b868d0a8e02ac08088b7050e52143c687c912364a040c8827505da41123f0c933055e01fc48e86050c32185c0fd86b312524a2492f8931116e0c6c29f87c90492092c198804311e21d2609381928e8b0abc0fd866c8b6f021430285fb0c2e16dc32786510c920a9c1368355124119b61d382488b6f02143a08617001216b42d883d7125201fc00781470b4e24b4006840f0c3212e448e822d03f61d243a2865326ca0974153826d2c8a02ac01387e1220203bc49187f300ce1e6c533803900ad0216042827309e31d04476427384e61d0416c807f0012003c2d681470e8216b42d8800d0b4e103c30c800f09721d1417983c187823f241628ff0878327442b8856f1fad0bce16182cb0252421484d857113e90b262b889d084e701fc4ce874105b10216042882105e508c630c835513dd021617982c912b616ac30b865700fe267427885ab0b4608bc11883c1046a17ec4eb892113a227241a58273058a24840078009001a06a4b1e81e5010a084c4c4408593922484004800d01b202ac46e80851e1109ce0f6876b0c0e16340078009001a1ce492488bd00fa02140d4929111ba58f4139927f01b22622278c5ab045e08c41e089d70b4616ac03f858d124207b41a8899d0ed608d4118822f03f60b2c39c88b1117222f442a883f252209cc4e889c91312075c05a866d13a619744e585bd095711bc1fe844a87830d9c1ce8a0700fa0f044eb89210ed601fc2c681ed06a2209c4598739059626721e0c9d711122482179c2c900fe003c0048147078212ac1798963134a08d426fc2c51f850bce25583c100fe002400781470c320bcc26f8fbd098e3f0425c857505b2275c348899c89bf002430b84dd886e0f5a179c4ab078201fc30c86170d660b2430282c5135e24744ab868b135a13744cd934b0daa26748b482d90e46169417944dd846208bc1728215115e2222255c3c100fe186430b86b3059626bc2db891c87830b2403f83c10956255c48b812912c512ae03f8009001e051c1178231046a12ac26e89af025227ea26ec1ed00fe18142c681fb0ed60d4439c88b1117a21b4948836709ba0b0c17289a51336048c47d9271064e2de4a1c89a7060a24ec0a585c70a6a1adc28744dd8c32185c3599092895708d403f86190c2e1acc48e82c321250f0603f8009001e051c16483c100fe186430b86b3046a3fa21e0c96b122e492403e826512b6254c1aa8339074209b2164c07f0592255c4b589170782258c094869109bd0f0603f82c912ae07ec00694670b4625941e084ab0586411481f84dd0ada41021e0c2cb07810b2603f84f105920b2c4d7891d111e20844ce488f8d1201fc2dbc9a50d16048c4d68af911f50b26278811d00fe18142fd86190c2e07ec16482c3123a26740da82d910421acc4d28efd0c9235c42db857526c9208616c86190c2e16ac2d1872306f60ce4179c3550cad0b2608e807f0b1a1864004861703f600346de90451b761acc35684dd28ce16ac2d19041207e195c327856d055624b450489a9069206d416481210e723bcc48588b1117a02ac5159239066a20840a5810109620d9c94882f3051a26f4ae0899289e301fc1e084ab09bf186400780090c2e07ec35981471f6d12ae1e0861703f6003425e94670b56195c12e84ab1f6e3ec426e8fb304b215b4703880a8957168c00694670782181c2fd81fb09e2287c26f905120c6416c2b6892d1412438c92443c180fe003c004861703f6)) (q (ReplayFast.packedGroup 6 0x1a24199832f066a0c341d383af07ba2e144ab896111a611d448d826d12a60d1c14a8be312be021c0e686a1176107364ab807f001e00240a28963039a15040938597122e354c4534be380fe122416a83f907960f844b183c90bba176c2a08965126a25b42c78e2292370ccc5c28961059a234c23a83dd01ea1bf45f1891b12bd2f8e03e8333065e255c07a86fd0d120e9c1cf8bb10e760cec4ad4bb18826185c3278be312d52e165c282cd074e0e7c0278bb097c70d2c2ce848f0e720fe445c83bb2301246e244891a97630ce446e4b8587ba0b3407a86fd001e002430b832f066a1e8c0a284f30d422fe41fc47a381ea1be437e8333065e0ca418683a7073e1e8c3508b8512b2255c4b18ac3024e396a5c2c96f170a2b0c5f189b9024e08d47314b8592de01fc0fd899b11b2268c5c289a508ea0a647428e590a820bb40918191123a1f2c0e6878f28551e8e30c86170d662ec427087a317f31224a874ac395862f8e0fd82c31cb12ec6006807f09ee0f2c206807f0c320f8497f872f05aa17742ed852b0e460cec3cf89b3029e24fa5c2c99b12ae08d43794ac385860bac73346f383f61bca505c2351cb1265e19c895a91bf013c02a88de8f3f39dc1648e6e859b03d437e800f00120ccc1978335074e0ebc1cf82cd028a04fc350879f0926123430b864e8f3f1864089809d0672265c394879f0e49279e2ed8722932f0cec4cb899c92df07ec4b7499792b607f44ba496f9cf208d4747493192aa07f44b742cd81ea1bf41d782cd091a246c089492985d20bac7d5492792b201544da491ba7c20f72166c2cd07b9215e42b89bb029e251a42bc15102ae24f220ec127024224a2166c0f50dfa1a2403f8619001e002430b800d065e0cd41d383af073e124416a811302220fe403e80b507c20eec1eb85d10bb61a84391833b236e275c4ce966506960b3442b891b0e7222e445d88530fc648bc492892708de107248dc5ef0b3a11344f342cd869622cc8a18739245e167449240f58dfa0ccc1978329066a0b3435080f51261207e42988b888cf037487240f580fe0024038806b09220b54021800f074e0ebc1cf87e11106207c27b811d027e06cc07a8955130e23e44cb876b069620841f085e108ce1ed449c891b06d60a4c56140f583661f8430c800d01ea17642e885dd0bb61c8c20880ed0676043c5058b7b041e256a5bdc1fb2c26274207ac1b30fc218641f085d30bbe119c3da84590e460cec07a8a0b92b207f450740f58c321c8c4ad81fb041e584c505890b01ea27f2498c07f001201c4035849105aa010c4cd88fb12ae207c4c2882107c2269c2ef80f5136120862ec8930903f185c1d383af21ca0404b02826d2352195a3d1c07f05aa1f8427b42cd866a0024199806b00861be430c800f0c2e0cbc194830d074e0e7c3598145170a1e8c08090e51042207c1664b79a64e414a4f4c8f5041e23e240fc07d001e0024006873b067626741a488912cc90b36004806b0d120b3448e809d133a03ac19d42cd801201ac02181fb13d2256447a8955122e07bc2a0812706d202740c989530f8e1f341a3828b103e0e6c1668d8305d636924f4c9e911e202745bc49e983f607bc2a0812703261f344f483471236283c10782bf1f5927a60fd81fd12360a344f48a0f92e6027448f491b92de027448d49e9841e0da4afc482180fa003c004814500d607ec4dc89a512c6241c4f4898f051a083c1b48821125202740fe897a90430d24090859f037e360c8a181d28f470cd4004833300e201ac24886fd0c2e0ca41978b85001e051403f82d510421864359830d074e0ebc1cf927504da0734a028467141e0f8406c85d10bb614ac19c872b17622dec3d189a512f607f44b14b7b923224740fe89168f475304004807107c601ac0778043001e003423c895b16f607f43d189732cba23dc0a78fa29763002430b83d72c8a27425c2c00900e201ac24883af170a49d41f8807f2c0a10fa5c2c6190c2e1acc004806b00860c341d3839f00fa028404f873b06762e144b188f512ae254c48b834711212e164e6892116f72e144488b7a970b0d341a48c2896f723ec5bcc1fd11ed283e1f085dd141e57940764a0f8d361b3caff4a09981a165c6014745855e07ec3a249fb83f658024fac5c70b9a280a4f7c5330aaa156c4dc89c113c71a3c18d86f093270dd49c6493388ca0f84499800d0bba03b41378993265626be31290949327003449985dd01da176c2e8861913261cac39183772995264e2e882d9135d24ce30c81fb07c217442ed893304de1984152828706ee1cac4c989af859214ac81d49938c321cac99582c9213924ce1f089318bb6199a497d2010cc122be30c800f115d24b603f83df0a321842491c2a1050d23b6389864e915f15442a584b6911f01fc1ef83dd0bb2222622982d4909f10ec1eb4827801e07ec0bf938f0309208630c800f096e174425c47e18c32003c28e83e10ba612ea31ac1fb2002189481945b784ca007ca2344f1893237c426744798252049c478427383f6092a117c96712d218d44ae4085acde079203fc07f0c32003c0048617001a02140d985af0b6616a42da86b307ae12e4207864f0cae0aac12e965f038609cc4d289a9045e11e427884c90ada3f6a278c56d214511e640c908c845f02142d9807f0b1a06cc2d785a90b6a186430b86b30cae) (q (ReplayFast.packedGroup 6 0x2e924d4c5b905aa07942408ba50b96338a4b2c0b5017e246e0f28ba491630e9ca1a48a3826e2b42352c3650d4a0d8432a46138bfa17fc2fd83410c2634143858cf88d4b0d5c1b28d030ed60d84623835d191a0e9c1a285b309122f8c5fc85b90bfa228c67c859312361a9467688b118e61f1c4b28cf5093226fc3858d050682178c6718ba503d620ac4d4847517d6297418b9261008601943a48ad0937f164c39a88b710d2134408e812715a2226c4d5496592361a941ab83651a062fe44518cf90b2617f45f1876b06c2311c1ae8c8d074e0d142ee85db174a34140f583730e1626a439a8beb12ca22f2458c91b06ae0d946818bf9114633e42c985fd0b722f8c1d38345137e33d42ee85db174a34141b9870b0e6a22c445f8b4a92cb0c5c149929092372fe42d98357074e340448d853f0a72151c6768cf515a20f2cb348521026e049248dc3571a020d5c48d8ced07960d946818bf9114633e42c985fd17c616cc1a2916f008625945688c8b116e1ce2645c35706ba323418d85fd074e0e743c687c90de206440c986b70296047427b851d060e33d43618cc292370d5c1ae8c8d06ca340c1b08c4718e60c6c1d383a903fa2fac128806915a2049c48d4c739166497a5fccbe3091216cc1b08357188e0d94681835d191a0d1416a85330ab215442a58ad119da33d418c81270b3207f45f5891b1166219c39a84d10e12125c24c8bb18b0a33e248dc3a707521f1c91648a386ae0f2467a83651a060d84623835d191a0e9c2dc85fd0baa175c2e98d05174a338c0f58373123633b42cc88a31a0226ac4d4cb050e0a19ec30e86b2914726fc1ab83651a061dac1b08c4706ba32341a2831b0d764a0445088a30f224a4423a829314ba2fac033926092370d941b0920f12351a962a886a5079226a2352c36106ca16cc1d385510796122416a8bb10d4a19425d8c4ff09ea2ec43814be3891216cc1ab83651a060d7464683a70d121a343488d0119da154c38183cb12360b5427f84f5176304cc341851f0975276e1b083650ca926fe1b08357188e0d7464683a70a6614d429b853b19da334c5688137034e01a44d5c1fd17d526a648283e092cb0d941ae83a7026e068c27b84ff023228bc33f923b0d5a07cc382491b8b66122416a83cb09fe13d40e08579087d241624086128df70d4c1bb82228df31c3c12d874d04de199a053c3290c32029c4ed86f90bfa177c2ec86e70dfd1be64ed807f06660ca419a86fb11fa236449386f891b3155c24182d48df30cbc19486fb13360cd447e89db120a029c03f800f00120ccc18683a7075e01c453392cf05aa11b424386f88df7276c48280a700fe002430b8333065e0ca419a86fb05aa11b42438483090a120448d89a907a6265c4b288d9135626fc31c899e937f0a640fd8e81137e083c4c2496592de01fc007800903f6259453382e9028a0d2c27a852703012b0e47d890d120218e452b499791be2b0c46646fb920a029c30c800f0012185c0fd8333065e0ca419a86fb0a9a155c2a992cf030201c41ea84b7059a17ac0e6899703122e1617691988bd707ec2f5896e93cb279499a8e7493d30a6c149897e93cb07ec2f582f11d2527764f488fc93b70cec03f89db05aa029c37f852907c1276e2a683e0932f07ec483823326c90cee19d83dd066a0cbc19989a9132e23ec194899b0c1a2414053800f091e198437f86d30302269c0ab834a937f439405a8e0293530024035849100e10cee4d48491066a241430680a7001e002400683a7073e1bfc518833b11ba013cb3249a9866a241430680a7074e0e7c37f89a900aa237c4e38493229a0cea4d4c00f00120034480966500a60cec46684932299265e00783350652265c0c081fb014e259430689050c320e9c1cf86ff12de0d2c373875905d20cec4d94997932e183405386d30dfd268e4df93a511b525964b28e78932f19d43304965858a3a0a498c5db0cc1246e30686fe9223408c16290069217124c330490586660e9c1cf89969207403c162903691df234c3d1c05112b91bf630b86528df3237c4b788db136a0a642a281fd058625cc912807d04d917ae17682e91d090d2e0fd834b1ce50b360fd82cd0de60d2e11a8e68859b07ec07ac233047a3ff2053c0a70dfa03d403f846505a903d637e80a70906223a053c6f90666029c07a89610b9216f44b68965113e256a07ac0a70df20cbc07a89a30b9216f44d889a9113e267207ac39f014e0e9c16685c901e90b3619c89ca81eb0ccc37c80a70dfa01fc2dc82d5061a0cd407a82cd0bd617a41d383af0b7a0f74248834b0f460a6408e9225032601f43e5826d0f1e03f405a80c121ca24c2166c055009e0b342e485bd069612444f289dd113e271a1a5c8ef11ce227c46e42cd93b6124447141cd846608f482140f5801e002400689050b9216f4489890b113e5992053c0f50df21bf4007800906660cbc1948335074e0ebc16681cd11fa23ec47a88cd120a11d41a58903123623dc13680a7087610d409f83f912222b0e029890092370ccc19a81cd11ea0cbc0fe88fa92232b0c4b7434b866a0ccc47a832f11f60ca447e8689074e0e7c1a5800f0012003439d8c8a8697233414c81f1061a0e9c1d789110ed60d2c2ce891b11ee09b403e8739117222f43c7929101f60da405a90e511f1246e209861729d9073616680f50dfa) (ReplayFast.packedGroup 6 0xea41ce846d091a0e240aa8cdb117605ac2ce8ba50bf24784211810b01b231ac1b4837119860fa468244238bfe010c08281910296079a0b5c8bb03d61dac1a283a906320e6c1b9836b06de34146618c6b27ee338c23883e90226010c0b543e9874e0d142ff860d091a336c2ce84d50e72340434486d50e0505ae23881eb097a1dac1a283a9021e05ac05a8cf502d205443e287c910aa21b441684490a1616748ad43cd83d6016c2d78357010229743528cd306ca340c1ae8c8d068a0ea43e683890226010c0518ad1063205a40b58cf4814716bc05143898ed611b424684230f2105ae2a482d50e5e17642ed8cf919c634142c984711c4505563b5846d091a108c41740fd8f9a063c04cc11d038d016e2d78357010229743528cd313a60e9c29985370a8a33d4568813702da069c02d80110126071a040c3570d4a334c1b08c47013201f40438cdb0b66020429e854519da2b44051c137038d02061ab8361188e02640438cdb010201f43528cd308fa0a540f883651a061dac1ae8c8d074e0d141ce816b19da028c22381550bfa0e242c9879110e622ec3c780fd079a338c2f086130bbe2e9439a8d051c521a2434686b70e0634021e6c593017e2e942f18d050e161cda1c4c5fd19b611f467c89050bae338c5d280bf07d105561d383570d4a334c0b58ced088e0e741ae8c8d06ca340c04c807d06c2311c0438cdb014616cc14a83cd02aa338c680868d12ca0e22223c051088e15545684389863611f407e87af0f1a0e249404155873a0d5c1b0836506ba32343528cd3013201f46238081010e336c2d9816b19da340c05183cd19c60a540aa896508fa0e9c2a9844707d303f43d587af10aa20f42248d7d07d1111e02888a310cd055623e81f10ed60e9c1a285930f2221cc2fc88c911761ad48f0815509aa34042238cf51162341438587350d121c0c56786b719860db43a944478ed607c423e85930f2e21b443988590f2222ec1d38345073a111ca208734888f1c243858d050ece1adc284856b088d13563b58791117622841a2839d06361a34940882f0e6a1adc3a787090ece34120aacced08fa15542a48ad119ea0c64028819102aa4cec1f443cd88fa07c4681876b09020b542aa85530a922b446808cf50d1a070467c85930f22228435f8b9883831204203843f079a1942051c5b30b72179c09d8ce309020b542a980a31a0222dc43a413b8b72274c2e185cb0b7a33d45d28cf9038e385c09d939682d70d5c1b08c470132021c66d85b30d4a334c23e829503e20d94681876b06ba32341a2839d0b320704568816b023a135492f88bb0f2216e427b81990a9e078c283ccf50b8e2e9227bc5b9074e0e744d482d5016a120407e8ce30086170c2e5916119ea05c45d241c186320144093819318e61f1a0b5c35706c2311c04c808719b616cc03e81c681330d5c3528cd306c2311c14a81f106ca340c3b5835d191a07043d687b3116616040b5809924be33b2254c1270ac905ae1d383450a6614dc2a28cf515a2068c938817119862e94187836b073505a60a8819081471f243c685550aa615245688d0119ea01443468b990632141c0c8409983821eb4459835706ca340c1ae8c8d068a05a404c82cb0e7102662d78581038e07043d7883d0f921eac43687b306ae1a94669847d06c2311c14a81f106ca340c3b5835d191a0e9c1a2839d0bce164c2ce8cf919b60264051816b073613dc43384a9092e128c37a8cf490cf010c02881a715a11bd61d3839d0a12142c35b82ef02960c1c66144f78bfa15542a48ad119ea01440c881510296078c5d244a98b5e13dc1dd83e882d7274c18783190636330c5688d011b2628aa0b4c5af0b02071c0e0878f0f660d5c3528cd308fa0d84623829503e20d94681876b13a60d7464683a7068a15945688555034e068c93c816907360c3c661816f24e205ac5d28cf50022171c04c88730847167466d416983821e3c1ab86a519a611f40f883651a061dac0b485b910e6164c67c85d50bae34141b98ba482d30e9c1ab835d191a1a946698361188e0a542b28ad10b0215540d385af24f2071c1b28d0313a60b540b485930b3a33e466d809908460044254858282d30e9c1ab835d191a1a946698361188e0a542b28ad10b02069c0d19279038e07043c7847d03e203bc1b28d030ed60e74439865513a6026424089a901ce05a4008456588fa15922c0c1c106ae1a94669847d06c2311c14a83651a060d746468345023a071426a8ced026e2b442a285658632160226ac7ad10ce22cc3c7847d03e21dac29e85990d2213444398735092e16e43848565176107061ab836106ca13540e090fb19b513561ab835d191a0d946818b4b1a020c6c3528cd30a8611f41b08c47052a03fc0288ad1008603ec05a83a7068a0e740d385fd0aaa33b42cc891b19a611f405f80bd1c46338c635865f1a0907062d9835706ba32341b28d0316963404346831b0d4a334c2a1847d06c2311c14a80ff00a22b4407d81f10ed60e7408e81c1026e33b43578599137e2f8c2dc87911056228443386f507ca13525f1c0b505aa07940cc8ba503a23bb24dfc0b5137d2d2e1ab86a519a611f41b08c47052a03fc0288ad1008603ec05a81f106ca340c3b5835d191a0e742ad9239038a04dc676853d0b3243ec66d89a90f2222ec92f49bf8bfe12040f28ce3017e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x20b45538bc30f922c9e02a819280bb30fc3b48b271552315c5e28c5118c230bc0f780550b2e11dc2df920900b92c9e3b485c5188211dc62c811d164e35a623b8769077a165c6b38aa1187a07bc2674d678b8a1da41b686c91bf6470262cd67d00fa17143b48477163a2c9e61c8aa718b20db436481ef0b22470258ec4771b1221f42cb958e96332c6458f8b1d02862c9c1e68b2316420db423b8d891ac71da42e286c923811a8e19786a305a51d4e1b987529ac30f242e88031086628926aec48b05a9356e20f82d49ab319f430e961c9aaf1d1c355941d0d5d355633e96249aa71a048cb86e70e460ca42264d5188161cbc1f04d4f89c258ba6a6c44f25fd351e1a994b90d3a351a6a5c4bb0972352628e84db05a9351ea0f82229a8b120c24880e69a871cb488f9109296615748f5849e9a831a140204d3f8f82058a69ec19502f906b60f681eb035934ee16292d29113119444449db8616276c1ee4d37800a139a581c487160534d63df81629a37453433382a52b8134162978d5e99eb188c7494ced8a220b5266dc117022a39c266cc5d10b0d33567288e470196392a669c0af14da195a664c6251cc5330e176916699170a7c716826c98e7175c9ca4c6b800e311e2918c2989762fe625b83e1258e174c2d1940d05a92fae161908d099241ea5f1c293068e0e6a5d8c31302ae063a268c73523c61342433c06510cd182e03b860a8c970d4c3254b918ba6120416a4b858aae1c0a5bac5d914492dc62a995f296d30b0ca394b638c463bfa5afc39d07520a1a5a5c025278d276e2ec89da89b31364a1e4b2b8022185ca0683d496070374a4e4ad1858a007c1329298951b0a84143839f049d2a161918305073a0b4a085c2ad021529761ee83e107de14ac16a4a2b884e40524f1c86f1189276e01983d307aa120450f49bf8aee1c7416a848f0cc126a69109356832f065c0a28141283e26a24d5d4c9028926a61ae82d292cb199439b866092530ea41d782d2830314bc180818115f21b8a48dc2350471241631190ad0a5e485c30a8625209a0c0496e8628917b148c292902491474e740a048758a9e0502082c10501cd081630a8205097521b61f092c70681219e15193fe8bdf17cc2f78a8c8fbb1f740df416b870e05aa09dc5c5027520f60b781e6903f1d6433140fd88e203f2120c47b00a618e41204811a28e204413b47c786560b4a3d7c36b0b9607723d5c051062615140c8474f87e20f723a4c929170a3e7239cc6210cfe4cca39bc3850ecd1bd62de90fe8bcf136c2fc83d90bcd1afe32792110ca51a9617592d28c2708d487945f987a20f3c00386150971179e25984b50c2a4c7a2dcd5e509cd167622d84110816579421584210c7e0e661f083dd259a152c16a40818ce649340404395a73e0e541cc8595a446064a2c0c1bd11161f340c7819300a22e422b2c67f09ca484a1a8c35119b1142e2e484710f2114260f685a1274e21ea283c36306be0d6461444f782e2078a26ac0431655129e2df92de889b1a8438344498d421c0a223c5d703c9108e1f48a9f024630b21f4c12902422a9a1e6c3cd07d22d7c2c78b6287d316442cb8b68879b166c2cf85951a350e5e29f89e283a707ac23a80bf03a50e2624c85bb2851074e2e5920a82eb187432b416b8bc6078a0b4c5ab02ab122416a41498ab60cd4381413b8d921d4a099c13302762a6c0ae8a948277053c0a88be082672dd4542815716e103f62e1844c81471b4c97840998da64c0a040c47f1605017618c874880b70d5c1ae8c8d06ca340c1b08c470d4a334c0408a5d00b633b402e85990a7a1dac4e9834507520e7492f88bb117a22cc32a85b3091a498408780990146338c23887910b72172c5d281c701a636140f140a3a7ee036c6358ba506de0a2c94881d3062e2b440318bea813307bc56880631355017603e809f19b621f440f925e80b705541ab8361188e02641458c6b07260e5c02d85af010229743528cd306ca340c3b583a9073a028c9fb8ad119c611c409d805d174a0364087810b091a108c66d87c9244d01761ce83570b5e020452e8361188e02641458c6b27ee338c09d86a519a611c41498beb071a0e5c02d83651a061dac4e9835d191a0d141d480fd19ea15240a4810f02260b5439780d500ba176c67c80111a0a164c09984a70e161e4427c88bb0d121cd20a4c3a7068a12341c48cdb119222ec2ce873910ea1a24680870311621adc8a38d0481fb0e741ab85af010229741b08c4701320a2c63593f719c604ec3528cd308e2028c5688393071a0e5c02d83651a061dac1ae8c8d074e0d141d4815101fa22ec0a4860d091a336c2ce87970e7221d443686891a02143c35b8702829305440878113016a010c0ee814902d102662d78357010229741d4839d013216e40aa813b19c6121c3da82d501b61524283415586ae020452e809f13b502661ab808114ba0d941b08099013e195204cc05b0b5e0d5c0408a5d0d4a334c1b28d0306ba32340518ad101322e941e6816a81330ea41ab808114ba0d7464683651a061a9466985af00b6028c56881550226043c18c81ef0ed6274c1a280db01a603646718c6b08e202643e687c9073620b41b48593198605d467c409986ae1a94669808114ba0ea41ae8c8d06ca340c2d7805b01462b440aa811300860c6404c819282ab0c640f7876b068a) (ReplayFast.packedGroup 6 0x1204355833b0e090e460ca83908a1b039c9ae80e887ef51b48bd419f87ee33fc0cf810f04864bb2285c01925a9141e119823d1f6913c62788fa92032132481544f189e23e9426690148a0708f426f44f18996131c7d044d583ca060a253c6c9094d133e115824888df3f4c7f28fc701963eaa1f4c58508150e46002806c867f03649f5433d8d4216b427a43198cee088a11dc35f0d45079e2a683de80bb017411d81e705eb155c1ef41e783ce01fcaf482d484cf07ec46f81d48477079c03f854d0475093e0908123134908ee29482d483fb0abc12441e7814e4c0c0edd18707bd050e23887690b92050a0eaca0b1cc506fe3b4918c82af14f42a28a988287165c29e887310a621f2099ca372cd904a6741823d20d10176094805d0c7a45ea094c05d0d6e158c0ed86150cf61a0c36786cd0da22be4321864503aa04cc1ce8345074e0d641b287070bfa14cc2a9855702860f3c0fe815703ce06fc11d8129024e2a0a11dcccf049e335a0facfc11f8a131c7de41bf9b1207d4094823b037e093e1de8fbd058a3f420dfc59b037e31345718ccb01161f745d841bf996e166c25388c3118a450c3e481bf05ea022c551423b99ba32e425388c50f920bd456441f5968607d45b28a7f1682049c11d41f58b2e11dc5a987690b8a47041b68b3c83cf36241b28359068a141c0f381f5067e328455f8c7f1936022c17a95d910f9079e64f8b371576325c2cb808b024621f48a581be82af079c0ab8ca483cf2d246748acb02420e4409081e71a3a08ec66641e782420c642cf808b037e480c3ef80430f92093c6228bb111024f7c0a581e7172507f61e783650286099c19e8c57194a07f4606433d86b20fa419e8be687d30d941a28507193e2f4c63e8b3715760fa464b426786ca050c1ac834504ce141c0ab8d8908de07d659d8b3316621da42e28acd03e911be19f8ca117ae2afc63f8c9b07d3022c188805511210cfe2cd87690b8a2b348a388c3118a450c3e4833f02460bd40df808b18f10cfe55b8ab501162c7217ac1231761055e55c8c9d166a31ec6558c9503de167c1b687690b8a055a133c14304ce2d246c4833d16122c5458385970ed217142fb815684cf050c17a833f0252166c19e8bef04ce0c3c18c8a9484cf07b43b485c50bee451c46188cb22864a4413381be867f07f46008c1315322fcc2cf808b0ed21714090960e85eb07b40a1833f08460bd41c8833d89be08d4114936485eb2a845568aa5154e2a8c3b485c506da07d62cb815788ee4702099c1d50c8a190c57c85630d6e1d2c17a858d0c0a16b42da92890e0e050c1cf830d03ea04cc19f815714ee2a7c5548aa71556108c1f4415783de055c6318b23185e315c6308c3b0ed20db41a484230a8216fc8a391c121ce2314465846f148e1f2494881a910860a3426a41578a760cf461a8b17184e129c2118156867b050c19e8b21164a38541f4c499068d0cf629d8423068e0cf41c8cc390476317a19ec33d093230f219ec53b17621f1445f833d094e312a19fcbbd178e2efc5e28aff15222f0c1f485350477129c0abd5e1176104ce321864505ea1d2c2c685ad0b6a07d4186839f028617ec35b833f02662f5c5808bd317962f448fa8a930ed20d3404585c50a6a055c11d413382662c445878b0d14ea126409383479fc60b147e04133868e022c1c88129037e1f6c3ef88bf0f9204cc54a8a9b153a129e1b68756826715040c7814b02664a3c0f3439183da303c5ef8c0d18262a642df836d02ae14ec3b481210bde470219fc6430c8a0bd43a5858d0b5a16d40fa830d05260e440fe86b7067e2ce459b8b3514f22cb42df853509320db40ab9147079b278c286433f8ed20c341cf86b703da0d34045833f037e0cf45668ab32522048c4658ca70b7e451a19fc769061a0e7c3f1839b067e2b321c8c14303fa32c46558cad16762afc63f8535093216ec1a6808b0246055c6cb823b8bde229a0fac1f5180e32840fe8c5483eb0c3411d850303e908ee0a18c2b163e313c6298bc107d2314461b81ed0692126444e823b1fc107d61c884a703ea2ccc5b08a7f16820d1c1e641f583da0d340fe8c9f18f2327455b81f50a6a048c3e48bb0894f300c5e78bdd16120d1c0f6889c8723050c1498c03179e30146008b09025212647eb85711fcd0cd69398f0a83ab0ea41d7839080bb18f402e87010d36186a02ec63d074e0c3419a832f06660ca432186450c361a6caff86ff0c0a14cc2a685530e9607541e787090e221a1438b805d094e133c64981fd180e30746098bfd18362a7423b83bd024e13c2267c1ef15a9129e58c84a70be2133c28586c91bc638aa285c1ef03fa2a52267c3470b8a1da42858293113a330465c8cbd158211dc1de8127099d142e3b485f70eaa232446592910516142c50485910b2e303a504cc050b1e3002285c7690f22142c23b8bff0cba2f222fbc36d17b117c62e28769159a1d5446485f114122f545e7859108ee1e422f8c1ef0be217dc5588ab715720ef46b34a09959a2acc02a8a08959b0db463b4a098b8a1d5446287c90322055c63b44a7894e2b3464444a78ed22f846018a09153630541b6847703de129a566c347052632fc3b4836d19e6335c56685bf0b2211dc0f7882e963332040fe8be4879b07bc44e405d989601741e68b19187e108c0f68c430ed2171462084771ad2)) (q (ReplayFast.packedGroup 6 0xba449e432f801e07ec0bf88f30612215c81b41e7801e0024006871b2c79017619781e7232e029c30c86e700fe003c02e837d2cce05fc2ad83750ba60b5422891b5001e0cec0bf43758c321b9c0f3805d06fa532c395405d865e079c8cb881f090a0172197d19703ce029c30c86e7065e1cac1ac8667110e4532197c6190dce0cbc1be8666865f079c38d9197014e186437386b703f61c24b33814b06a227d419789d886a3003c004800d2c790cee2ad80a70899079e8cb80a70c321b9c03f800f0e4a1c8c1ba966702fe156c0f38b9107c10cbe1b9875311921fb40ee80b51a350b6ea56879683cf186439286e706ea3fbc5be40fb8ede1db450640458cfa1cec6ac861d0d560cbc07d835b008a0aac11182db06f6355419d85d3090a186c03f82d511b2079a19dc0fb008a18746ac835b0cfa1cec355832f0556088c16d837b04aa199a0a1c61b04da257c4b0896312ba25b403e814285b71cec33e91e684ab0e141bb8724849b175c8e441d38e521754392413388e619c2039c3750609011639d861d0c9e356407d835b0cfa1aac19786890e1210b438294bb036e57d430685fd0a66141c12a82db049a074c217804510fe0cec039917d06a101ce43f822d00e604cc21f81ef00aa142426885950b02170c23885f3072a29ca2c0cb670b0234aa1cac1ef0b8617cc5b78c750b36048c06083948b2b2db46988581908654dc43d44d194e22dac6978d2d1a4211f43b584d08a13015418e863908f63aac7478e9b1116032c3e68190887f160423e843f15022bb45778aeb15ca1dbc268c5c30a1110fe23e81f1087e2bcc57884d115d110fe029847d104504ce43f81330b022b645708adb15be2b5c0f886cc86770aa4087822300f20e1c0764133a2ea04ca0e9cd590cfa187439d86ab065e03ec1ad824d0c1a181419d843f06f612c2099c1ef10fe1b3c0e9838727f20c1409941d38b2a34445318d0f1a16344c6378baf0ede16840e945958b36048c2ca8a691a2a34646868c7117661dac0e9c36f02a2074a2cac76f0b2a292c5308a3508e60dbc0648a6503de170c0a8920a8b2b0a6c18e804f175a11fc2ca46cf945a2d6c5aa8b5916ba2d5c366c47f09a3170c38043518e0e0d4451d8bfb17ea2fdc5f885a10d990d4626886cf08fa1dac1a88509117220fc0de8c170b863022268ca41147e1344521470796162c1c5138b0d161e2c4c2e1847103e217ca367cc111832302c610859b0d9b170c8a745819442285c50e8a1b09a2288a16dc61d0e7610b46ac867d0d5606dc32782db0e52101c19dcd5901f60d6c33e861d0e761aac19782d124261b3216dc5070cfa187439d86ab1ab20cbc21687050a6657d40db94bb0c9e03ec1ad837b05b612c411182a922e601cc91b82d103f60cec08e830529ee118c8af8581132e1b3c2f5885711f916064ac88d312ce23d418985808d9f265c1a545078cfa1cec07d87250a0e0e847f745078cfa356430e873b0d560cbc07d864f085a06dc38286050bfa1c946aa83c1085e4a5c9098582885b1cec30e864f1ab203ec1ad867d0d561bdc383842d1ab219f430e873b0d560cbc07d864f0dee141c383835b04461d743928d550af617443674507884210ac16a857d0eb635520eac50703a91c1e07d829f103d1c0629a85f28da3073c280885702ba23f22f9c76b0b3217ca367c32f0cfa088c325837b1aaa1b9c38286051f351b3639487250baa160c302943e8d4717343c987508be720ac459873084ab0e1412a43198b4a174416a424d849a0b4207dc0eb063235546ac873b0cfa1c941a980fb092e1a8a18cc0eb0c3a1cec328848b0cfa1aac6ac83190b4a175416a854d0cb20f8218cc61d0e761944197831881f7187439d86510cfa1aac6ac832f01f6355418cce2f06f60d4c18c40fb8c3a19f430d807f01f6140491b84b701d61cec6ac85f30e4a0d4c351c3390bda0ddc33345f38a0219f430e80eb0e76194424586ab0baa0bd416a45ed8b4a174c8c543cd8d920f3425344d18b8611c4167c76b0a1103ee075861d0e761944245867d0d56356419780fb059e169426882d50baa1c94269c35305a1134630e873b0cfa1aac6ac86890e1214cc2ad854d09a60d7430d89f309a22424091892a89a7356433e861d0e761aac07d832f05a10b3e1978d551c5e0dec1a981bb044503ee075861d0e761944245867d0d4614cc07d8d550ebe0b5403f861a81f71a8c2998d59059e0474075861d0e761944245867d0d56169416a85d101f627cc30d40fb891614cc2d282d50afa17442eb8b910be617b433e86890e1214f42a086cd0e6222dc45c88bb10d21e3c3f184d3077610fc03e88410d9e58ec6f68aa9151e2b9c51080bf052a03ea367c92b0c351b361978d17140245ec8c346a3823a1b3408e80eb0c3a1cec328848b0cfa1aac34487090d9e169416a854d0d451b3e6ac82cf0c3a1cec328867d0d560cbc6aa8e2f06f60c62366c6cd0ebe3552366c61d0e7619f434487090ba21a8e30d84d193e628044be834f0b32134217fce9b046a39ea17cc2ff05f2088a2bfc57f08151a6e162863da59244321d2c61f084e48fc59f83a4866b0b1419a45f791b20f7a2f8c83910c61ff21d2d205074a120c50f45ef865a59222ddc623200116d6013932c8b2f01d4080954e8ac707ec0988010867719f430b800900fe0f5421f873b0c1a) (q (ReplayFast.packedGroup 6 0x23841c7c38f01162352283c8d500a223da281c1fb055a018c12344f1810e162a269c65b01d24fe2268c637228112ae31d906a89270b9497b446189561644979444d88ae003407484930cc9041e22b800d04fa041c074410583f600341508247020a0a1a060c44d12720304468444d819202fc46b41fd814e07ec0fe443f83f624f449c85eb041e08f48354431891a0f4a1d2c00d01ca121c07642538c2e1204242864e808f4b1c02341db85460a1a023c3df03b6011c03f855904071d7c16a41db84a6080c1c0800f030a011c03f86190012185c0fd83a5014e076c3ad82d50dee2dc42ab84b707aa26ac21684f1049603d44b141db814e076a216c00903f655ca1d2c25304060e0400781850c3207ec37183a5085a092c4ac893512d223d429c86c3062a403c21887c51132063c378811d05861a2416b89568863171ca56442fa002188c7fe442d808e0d2c1ef43a58406094c1c0800f030a002411680f500e2011c1a5c07f07ea21b207ac1fb01ea0d2a1c0c6d110ae23ca101c047001e07ec1c0832702fe080a1c0c047070201fc00781fb06060c140bf875b04e20b521cac50314cd0dd611e81fb04663d7a129c9cf128e011c1bd872113fa06a419c83571255080e3ac83088277276435d89d480bb10c41e9404784a6011c02e861903f604ec18483df065e0af405382032c4a2e12197c6bb0d86271215eca130d92270209dc05d0c32003c09d818484a7011c02e800f04a606140bf832700e6273a129ca0300fe07ec18489bb0d7a27fc1ef83e108ca2362101c3df0aae0e5209ac32b2849011e023805d001e04d41018185201e215c129815d121210b4138c55907bd094e02e8047026a080c0078185201e26cc4fa8709138a1d4c462878d13761b440e88f7104a6247c0d483671379094e03f800d06ae58ec0e5833913360e7c1bb89ef25164582101c05d03f618640078309027705fc19380730e56003c1b3817e826b011c02e800f0276080c09a832f13ea1c240fd8309138a1d4c46188b306e626ec12986d11372003c30c84b703d601fc0e8837520ca3e348b2826f04e2199c15e846308d6266c8da83532c7626f40d4891e86eb1c2424c82b9137a206c38d87d7138621ec0d74135801e186409d84b7008e017403f80090c2e07ec16e8185026a18d40a7815d05d2242406581d120a63d8c1eb83d5082612242ac92b505aa41742be84610bc9080e09d804713ea1c241018351139e27644e685350ea62314437850e86ab24cc812435182ba273a101c6190e4a1cb409d805d0012185c1a8835504060dd415a881310ee1cec8648ad126d63c8c42790a486eb0d4402e820302761864395800f0012185c15d82c3058a3f74864952307290d9e1ef85590729080e384805d008e186409d83510e56080c0fd8367126600640118e851f7226cc543830886cf01fc00791b486ab003c30c84b703f656bc8324351808e0174384835103f600344d989d906120dcc0a5882706aa009c0119053074a3ee21a8c04700ba1c24101c9f503f626cc4ec82b906120dcc3a9881b0296209c464878513121fb406181dc827704ec10189b30c32080c39284bd008e017400781fb0e120c240a5882702fe0c9c182836706a20d564ec898904ea1a8a1a8c72d03f61a6c39d906e840701740078203065f0dd40c242038276011c02e870904a604ec02e81fb0612011c4dd86d10bde266c10182c3058a3ee483784e509e60cbc832433b87464c7215ec2bd057e06fa101c2b9285a205c874820304b1094e4fa81fb061227143a988c90fda0dcc80081dd016a09d416889868277011c4fa81eb00ba003c0fd82dd06d606141298a0302ba40046dc82df13b20cec4c1825f06a2098c4818825073626c43f287cd027609d40ee435184be36e438486890e7628541a793830e650cee0fd9001001a0d547f7839f07420ddc1368999041e09d44b68f532516467a129c4bd13ea18640fd87090ea623143c6833b2002094c16f8725139e1cb434d90370d42275429c86f0867707ec0a7815d05d224242f789a705860b143a4906f09ca13ccb05832f8196414a129c9f50ea623243f688c50f92232c3b4836b03d607ec80081dd05be02d413a803d02760b444c2890305860afc3a4929109e6097c80d877504a50b460fd837716be0ce209dc3530bde0ce41cf837705a2264447c811d1101011e02e81fb0e12251c4a88047128a0cbc184893d06da1b2409d88c50f920d44217833b11e6215c29d831317620644800811d04660b0c49a893b0656134a19dc05d12a2011c4a2832f085e251c0fd8309127a1b242aa85ef12760b141ca8d55067510be4a381fb061224f4364900f10ae23cc2aa842d83f6411c03f92c707c20b544998459210d0e5603f8abc865f01740078009001a06140bf832700e658f20f3c6450cc5011e4a8894700ba186400781fb097a12dc02381e70e56252424c832f06120dd69728072865f251c00781fb030a24f4364908f026b4194174902c808f25444a3805d0c32003c3848725129e0cbc0538073030a24f41b686c90276230c46288b30f92011c3448691284a24ea023c073127a253c29a84bd0c32185c19d86b306a6011c1688915023a04d45d888f280e707ec039432f929e12f44a38619001e185c0fd86ab129a1a2c35d832f0676264c0c2433ba13207ec8378309206e) (ReplayFast.packedGroup 6 0x62c32c8730883f002400686450c8602b20c5c00900da062c4cb85950de6268a133c5810929091e02e824706ca03e402385dd00fe186400780090c2e29b4133963f2886286420f83870e561cec074441f808e1774123800f00ba0d94b1f8a6d288628642a480f903ca192433a84570929091e02e80f9008e186430b81250a92091c35680a704ce50d4392426780fe0de43ad91b8848f011c2ee807f0a920b5430c80090c2e091c07487230e520e1c3ad40e98a9203a2123c0470a9201fc30c80090c2e071c8dc84ff0e5235841e94125801201b403f8619001e185c0fd81450d6646dc8dc83a9074e091c380405d81f2002402385dd0c32003c30b800d00ba02ac0548267027e107c09286b30c8e093c004800f027e11ea092c04700fe186430b854905aa10cca5a81250d5a128c05394350e45107e006800900ba02a432680aa84cf0034004805d015202ac32682668107186400780090c2e020a133c0470bba01fc30c800f0012185c5bb8729086a0b54397854d0107050435582d680bb03e402385dd00fe186400780090c2e01745bb826705ae228c2a482d501061ca4074c4a31c2e13d420f83d28107011c2ee807f0012003c02e826705ae228c2a482d501f201b407482f5047619d40c5899704ca04ca02ec0f9008e003c004813f01060174127804508f70a5423cc0a727a90176004800f027e03e402385dd00fe185c2a482d504ce017427f4267808e1774074825d0375020e004800f027e03e402385dd00fe186430b800d0106152416a8485091610341e993251c2e13fc13386ad0e7e4ddc269872a84cf011c00685dd00fe152416a848b090a103470b8619001e1a8439487230e625042041c045008e177403f80830cea0b52041c04701d2020c07c824f0012003c09f806d0a9a099c004806d03f6092c004800f027e01b43618956852b002403681fb024309cc0ea869a81d303e402385dd024203a41d081e303ca24b4390424183f607544ad4121810603e417a80470bba25cc004806d024209cc4a94121837623544bb847d0a8a0c4c283804700fe003c004829902420b5c08e88a3244a064c2a480870f960b5441f848b08f625fa0ddc04700fe185c39d804501d619442a48d5c82430024036800f03f604fc09081d481d3020c07c800900da186400781fb01d209b41e0813f074e1d0c123872503761bdc4cb88ee8377011c04c85f2810703e417a88fd1202233404188f701d223ec18781bb078223fa0ddc289054e0a7c15588f513ba090448640e9808e177403f800d06b64ddc13683a112520a7c0dd82ab03ca011471785c701d213ac5c840839202233423e88f1001201b4399808304e623d44cb83111a720a5220ec2651da10e3e17482eb2aed0a560fd834d052a020c07f8e33092638d20dec9c10c7626d20c5c1fb001201b4125895912ba23d4469822f12ce01443398e811d1e222c17487cd0f5504ce0fd838e81f304cc07c80470bba01fc2a582d5091e00341a184890c32185c0de93770e56062c9fc41bd8bba01fc2a582d50912123c1a18617001a0e740f2818b8d7e03a2099c04700fe17742a582d50912123c30b88ed026503ee25191aa81f303e4023847902e2003403f83430bba152c16a8489081a123c30c800f0012185c05580ad06c2193c07d8a6d26ee510c70b872a81f7011c2ee807f0a960b54244848f0c2e193c03e818b01f611e40b8873308da0d0c1c3871303ca02d40de85410b16283448689f1083a27aa2a0c73311d6233447188e1083b151c2de8460837b239c2c58a048317029c023854b286a04ce02385dd00fe152c16a848f0686198207cc04700fe17742a582d50912123c30b80f90476193a07cc04708f205c40a585dd00fe152c16a8489091e11b41a182f50012185c006864f0b8e194c1af82d7125245dc949811d04da0e7c186841700fa02ac0f2813d016a45340de813303161f2c3c780f911d6236c46988e90c6e1bca099c1330d9906f648788f5121a233431b93a4826715040c787cb107e04cc46981bd12cd04ce02788eb11d2238c14d86370265093e20e824f123911e602385dd00fe0d0c006850d275a011a17ac17b008f01fc963847905aa0bd402386d1168a1c1c963807f08f20b5400783df24421d4a3adc00f00120ce41ab8353027d1d5e161896e8dab0e1c2ad86d52cd91d4e30c804702d611e4acb872b03c24b1c03f82d5001e5034b0291b48e971a3c597473383e207bc46647318cb603a2390c00d05520a7c07447179dde0ba478643898b1e0e22127c41d049e23ea383c1fb297d11e602386190bae178c23c872306f2532a380c6f70dfb265c46987a311e91bde533899c8da30e9c023839f26ee11e494781e48d9f07ec9b289cc8d9b241c4b1804f11c91b0e0fd841d03aa25a44b188d3122e1a3c0418eda8d471a8c4b189f913ee18dc26f46a383f64d9426f9485046a09d44aa469b801201c447a895712ba08bc469805114ad17ce30c86170e761ab22f7c6251dfd11e630c85d70bc61caa20ec479083a241a1c7d3311c65021e043838f12f1171e30b94a2865f07ec1bf938c857b0cbc15e89fe865f0cbc50186bd137516861bf89fa8b2b1654506863913c1165631b863b13bd160624086fc8a13013ca0b4121923225c409088f6871f021c1c78918810f021c0418508810f233c04389248a13)))) (q (q (ReplayFast.packedGroup 6 0x11c0fd888f0a2e146418440fb801201c40fd824f03aa255c4ae893512da308c4b1891714ce137c1f3815703d61734713859b248103a607d80e90e5d048e2e681dc8243011c30c81fb12520c8c542864b05a61b741af872482230b2c5f5410785ae26844db874b13d9040e007854f02fa15242a78009001e050416b824f00fe07ec20b851703aa050c4ac40bd8a96124416a40ab808e18642e89486810f0034076800901620ac405e8087092902862a6854f0dc205f4b20409d85d2056a041c04700fe02ac04183430a96124416a85db063a079a041c10701560274050804700fe003c004861707a6020c0848103022210b4038832b024204fc2f994268243003c02e81110012020c038842d064a05f4055832b061a041c04e80a10c2e0f4c084810300860974023807f0c3207ec0a0824f02420b54299812328f2050e3a48fc70c4e3eb2091c07d141e26dc47e899b0b3e0d2490141218bb20f72088c1070156020c0848101008e01fc2a782d50bb2079c19f86450cc9040e023807f001e0024053854d260610b416a852d0a3e079c92d833d0476051a07cc2d501831764498408383f6092c08380ab01822c0c19f81030012028430b83d3013a011c03f800f0106245c4ae895f01f24cdc2ed82d50a9215342a7814112c608bc47a8123077a3f3a07cc107015602740608083122e07b4581833f0206028415480470c32185c322865b04d61c8c3978142810702ac581833f050a041c081809d008e01fc30c800f001207ec07c86450cb6079c258872305aa029c397854f0282020c12781d481f3041c0558103013a0284023807f001e00240fd93370bb60b542a4854f0282075412785c705ad030605580c100ba003423480ec81830aa493d8111090e1992055c05d001a030413780e5008e04842a580090a9e01b42a682730dfa03e4129822f0156199c05e87590c46395a129c2751ca503e602381210a9e152c004806d04e61bf42a6805d001a030413780e503f63a0472480bd045e02ae02381210c2e1534004854f0a92041c03f8619001e003432286590d56191c39280ab1bee46e41cf89aa8183011c090854b0012153c036854d00ba07ec00680f904e6030437e82531d0108be2ca822e81f3011c090854b0012153c036854d00ba003413980c101f2094e12982f50b2a1974073833e81f3011c090854f0a96002403682730dfa185c2fe860d144a1524299810700fa097402e800d1d36009c07c8c67053e011c090854b0012153c03682730dfa17f430b860d144a153474d80271d1e14cc02e8619001e07ec19f81d72b82197412a817d09a61cec07a8a572a4d03e637e800900da003407288d71316263c47c89551ca60a6401e84a921dd030602381210a961534004854f00da09cc02e800d0882039c19f895501820bd407c433f8c3207ec0eb82550ec20c76322866085eb262c4ca863b12a9094e4b089550cba08ba0e9c02722e10486090864500ba011c03f81fb001a094c15581d703a61992155c61101cd094e0908645008e01fc3b0866103a70d0c447418b8e2a256a090c07f03ce0b5433a81e70242041a099c6191bee1c92090c6170c92193a083c05d00fe18640fd800d020e191c32681e7024204cc16a825301ce199412a81d682670484083864d0316191c02385490a9a153c0228133010624a4b2f41338012011c2a7806d0a9a1524007814502650486154966303a6597c1ad81208317011c2a5818a8483145c16a41e7808e18642e889e683a7041c326807f0c320aa424683c103a60b52099c5f30265062e023807f0c3212241e489e705a904ce0fd824b0d361bf44b785951586299c0998eb31d020c744cf89ad15a215141c74121820e191c023800f001207ec30685490a9a153c2a58045028e093c0c584ed0241062e004842d00da0e9cb31410780ba186400681070c8a0aac50383c12cbe0e741d3835b0e4a196c0c582b10cb203b20c5c6190e4a1ca40e9800d03161964206418b80ba0034072800f008e01fc00481fb0b06385c022814703160c1433a82d5099e153c2a5953f0e01062e0078009028e01fc289852705aa496c247806d049e09cc12040bd8182250c47180bd1319041e2e386170c9e0d8c13682a70742017435f800d020e03947f7818b12b6079c123c93f11ba02f44c441e787423fbc49483751c96214472a418b808e01fc004806f0686199207cc3751ca50176023818b01f2017419f9654831703e40c5824d00ba011c2ee807f0c320024006848705aa04349d6833f03ca4fe45228515073a1c948db85ed03ce02c2086c2d50a9e04320fac1f50996133483b410d821e0434156841683b707ec0ed418b81f2011c2ee861903ca4fe41bc872a81f3011c07c854b00ba036c1ee410786c6598a07cc05d01b2011c2ee807f089a0b5202ec0470bba01fc02e854f05aa05c400693ad08ae143202ec0470bba01fc30c805d048e0d740c580f9014e153411d82d516ee1c941c393f9020e088a0c5c35d00fe04f48db40f9848e01741ae80f9073e011416940f981f2091c02e835d05ea011c2ee807f0c32124c3708b7703960794392807d016a107c0c5449381f2124c44744d383f6092c47a895912d208bc190838f1d01124e07c805d048e0d7417a804700fe124c0e5449583f63af475f82eb1d95124e2ee800d00fa078c0f2851b016a) (ReplayFast.packedGroup 6 0x93c0508761014601b4156809f050e04040e3409f810601cc08e82d7008e15242a780a90146010c127807f013e0d148db40a992e223dc093897a814709cc02a409f81421d6402a876113f6011c2a7854d00e6047416b805d013e24ec4cd89ad11f626141b5814f0eda0a2c414409f801e0174023854f01421d6402a876113f605f4039811d0a92152c2fe860d01060024533806d0a220ab408e82d7049e185cb20865908d2043c04f8652814301cc08e82d7008e15242a7824f00fe02a48db407380e60284054805500ba011c05181330162176412a40a9873a094a051c0470a96153c0508055001207ec12580a30cc210b403684670cc5028e0fd8055008e01fc125854900e6003c1578249065622148db40a180e6015402e804700fe003c00485db0ec202841d783a706620cac05182d50a9205148db40a1808e01542ed80a10a9e152c2168272814301fc16a91fb0cf20a84229866480e7015402381fb014201cc07481070ec202a42a6854b0672040c3364107808e017402a80a100e603a405580b10a96153408181fb020e0e7c124410780aa011c02e80a1015602c42a580e900e6153408181fb23220922058c07f001a0b5407d823b03f602c207dc45712160aaa074c0730142015402e804700fe07ec006854f066202a49ec82ab0e8a198c058c377124502ae02385d904cd01ce02a80a1026a011c0078009015604fc03980a980aa020c02e804700fe176c3b080fb05a901ce0068009010601541988503015201fc0078047015602c430b807301d21c6c251872f0e8a13d4518914d03820f4a074c6190e460d648b493d680e7003403f805d0012003c02380ab00aa0cc428182ab0162186403980e90e460d6419c82d10742133a074c1fb169e065412540b1801e00240a08147065a5092055c54910e90286023800f00120484099854f014215240a040a1808e0484099854b0a9e153430c872b001e01740558055010601fc004861701d2040c058812502fa041c05085110b05028602e80470c32003c0068603080e0282092c1fb021b0c9412440b1808e152c2a7854d0c1a0154041807f00120034a818513024a225c2c183250cce118c203919f016204340364133815601fc11782d4820f2734004800d016207ec18482d7020e04cc4b989810e9625c2099c1fb06120b5c20e87491336247c04583348243003c02e80ab00aa020c023807f0012185c3b0875913f603ec16a85490a9e152c1ea817d02821444367862708dd040e16b82ad055e0a5207dc617014619e415080f583da1992051c60d00fe021e0fd800d0266223a02ac08300ba011c03f8619001e002438480fb05ae04840a1805505a650941a2835d06be1ca43928759014603d42a7813905aa040c4a28935129a24f44a7853f0b321a2c1888087259618dc4a5410388da26cc043895b06d607ac081831113aa04f44f484d112fd04f60f582930f2a20fc4e986370ce1021e32c865b0916021a081c76b0eda284207ac17d169e26aa02ac0fb02860b5c08e812112520174023807f001e00240fd800d073e0c34053832d024a05f420b81030266015407a8959037a23f44938e810c4e3ad207ac1eb01060dac07a895d12a625a447a85430eda053c0c787cd027a0e6c1a7818b12d504f614b828b12ce196c4aa40f583f603d42f5814f039a243c48082ed05d212aa02ac00f065a05f449a8055127904ce1a1854b017a0b54073848f2b85015619688f3128203d402a85ea8207002407d814300fe011c1968417001e0174090817d014e049418682d7023a1c2408185e9026624d44a68951127a23cc35e85c906da1d444a188c506861f24593894082670cb42e6896d138a244c0a782cc8207002407d814300fe011c1968417001e0174090839f125207ec09e80b5050e198c333927b090a0b542a481030266107c9ce413d8e1203ec09082d7023a0c34053832d027a079c004814300fe011c20b800f00ba05f41d3839f067208bc16a85330a9606fc4b689c51226053c07a41bf86e6389c0ee88c50f9223fc0a78927032504f600480fb028601fc023832d082e003c02e812102fa029c092830d05ae047404186190e1224dc49a894d12a224f447982930d7a0db40f78547037e451c1a7834d118a253c49f89150f1a1f2438d813d063e063c25c894b03aa10fa0f3c7e90fda1f244648e2714262714489814f0a8e063a0a1c2d7008e17642ed80ab03ce199c56383770eb503ee023807f01f60d0c0a185db0156099e0f382558cce0ddc19c4143808e03ec2a5807f0106185c16a8489091e194a07dc0fb0cee095407d83af0752050c023807f01820b5402e804700fe003c00485fd0a92153c08189ab236d0956306888e81f7011c07d854f111d08ee33184850ccd08be04186170cea19840f6c4810ca5049630c947881f7050c023800f001208ec07d81ed135503ee07d81430476088c023805d03ce223c08183650c2e0024038822f01060494930865683cf079c1ac80aa84a70d94099423b814e0cda117c04703db152444740fb8286011c03f86190012185c3b081ed01f6152427f84f907a6128c321872283db002403886190cc211e4117866316061b8423d86fd0d361d5c379899a81f71d841cf81430c324f5c3b0839f073a0174023807f0e124bc48db80fa83ab1974b204157890e120424282668287)) (q (ReplayFast.packedGroup 6 0x43c4a8e40d190ee1a5a063c06100920bd2030c177009205e40b08061018e0344ad1416182f2116c03080c702c2034622d812b0526034415c82dd045609bc10440d182560a4c0e8803b0092205440d87a50fae0344a6b826f0aba5914115815f299a52ca0b0c12b052600ec02492a9214a07440b043358c46406a030c1790092002c19a811d0236018448280492552188c22d90a4866b0124129958b022a4aa422d9012841300ec93e4179866a09bc11583e102f2199c41086dd2c81031e220833504de04ac14980c7019205dc104814b04560b7402483e10a02059c3df881510ba4ba41a7861d2155082611582dd2a2201241f082090a0205e4809901523f252dc333901d0eb20c1a19ec0232a250cd619a833d06b2217c3e9820902560a4c0a5804929ae15741a6435982960d3e89c8049001612842ae8411069b591419fc3dd07c2152c19f860f2c810cf619e80490016082480980610c4642921a4c2c3221e547219ec33d06690cfe2ed85d1295d0cf69548176866b012419a890520290cd609582930092002c27383dd067a05dc344916505da4dec16e825b215a2c1440587710fae0cd219ec0492aa50cd6b2294d6863f42b40a99014825705dc19a831f02560cdeabd95ea863f0954024831f24ee413218fc11704a60b0c08c8255009256d47fb8819047606f4132831f1cf504ae0958176866b576c024823b24ee1894825412b825608ea18bc0191cd904ae095811500920c5c7a886251fed0c5e09581150092189418b82c5037a3d4473d82e1063f1de477a431780923d44ac342f58c4a4132149c23b0092002c0bb829309ce3dd2149c0490c4a3d64954954d1eee045c0954177809205dcad282f505263d9a0bbc0492aa2012417a8f6702ee047414995a8837b06f497e87f882ef012417a8f67092e094c0c5811b05960c5c24e8501258e0f7c0bb83f504763a2418ec1bd0a161fe218bc2530596008c02482f51ece002c42d886510ee1e2434b803d207a018411d86eb20f905de12982cb0d120b5c24b818b09f601240bb800b2b3e503c2ae856d20fe41d43058459081e3c0c16a81b50b662cd20bbc1770092082483a83e10a024c420bbc04905ea3d9c104907507c214046e98dcf088611140bb84cb098a1304ad4882d00761f242b6918f03a2477442e80192a0905de344804905ea3d9c104907507c2140424e8317223e125c2b6831d04a613ec16b811b00460b2c0bb8781018a2e2218ec04907ba0f842a582f51ece001c005811d17da56a4b2093ad03a217ec2e884f5176d0c5e02482f51ece485c802829380760a4a17ac23b009256d416842d38c4e41f2168c62520790a4e0a58049045e41d414982d12bd61e2400f80191e061de474442d185260124aa880492a5e1e143fc95a72b6a370c81e823504750a4e024822f20ea052c7b381d10526187483d82d12b4e54bc37282cb0f021dec3be8f0321de1f543d2884704ba2e8420142d1809208bc83a82cdabd60aa63ec94d6852b188c83e429380923d9c2b685712b4e41dca97907f163655443be88470ef61e943c087d50f0a1fe40248689059643acaa391bd04ba3c0c5d08401170e110421a863f087a0e62133c56d2b3d094e024812b1f79057e30a815e825701241298fd30c2a002c2738fcb0256562c7e6823b0a460f8494784411e7200ec0e886250ee63ebc137822b05ba54b42ae857109663f54a0687591aa504ae024800b09ce3f2c1298fd302560f8422082671faa2d1c145c2dd23d1099e024812b251e3ce41f084410016139c7e5856b08364af41378275103649647d7412b8092094c0958fd284ab189411d42538c4608ea127c2c31701027e174809e8497104c8ad415fabd21d640af8a508477012412590a9022e3f3c83c82c30476405c127904f05d20acc40d803f02b645947bc92e3258a09bc2348f1521ea3a6a127c049049642a408b8fcf2a9a41e2125c0490016139c850823b202e15b4af587d90f16535c0d88f79039e11a43d4423b8092002c08c811521523f3c83c82c3056e207427395eb214108c6ad2952b2b1508be00584e684130f7400583e108220f2420641f58ae60b520f7c2c5037907b602391be83cf14bc90b8a87032a07562f08084839b0e9cb399186838300b418583f1037e2dd41ee41bf8e324bfa0dec23d003208220ddc3711021067e29a8388831f00d46d041578906055a0c5c68903e905a6306819e828717141e6413d862e2f8a09cc3ef165504d62118e14826700bc3f341278c3a355a092c3f113b501860a980608247002c943412186e6048a087c4e10e71041e1bf883c8207045c26c40f98aa6112207ac027078d03a63418c6a816316945c840ab823228ba054c55102d1028e33e873c81430074aa140678922019c6c04087800e002c07680e7010e10c49c4409f85da414a043c00b1a8a4e2a041c25104960c94115407387060df40be405584c64a42023c055008e020c2fe81ba80bb08c412d404780aa020c075805d00aa011c03f848b06320b542ed8d5480bb011c03f80f900aa020c2ff81ba80ab020c023807f0c2e0154039809f00ba176c04382d5055e03d202ec09f00e6015402e80470266199c2ec80b0813f01cc02a805d0542021c09980ab0161021e039805d008e01fc2ed8761010d01ce039811d05ae0154023807f001207ec2a4854f0a96) (q (ReplayFast.packedGroup 6 0x61c034816505ba08ac9eb848d8cbe0f7223dc50110c612f424e85231e2511e61168895058a185430f861d0c463c6423c84bd0d321a5c39686e90dc61b7c16e92e910261fc45da825d07c20f7c2ef80a90cb2195223cc245009226ac03483de88af4b6c78c40d58026012430f80191c6e4c3c30a80231da6000430e82270452035416e837d030e0d3457c81951dca0c1c0b285012b2a1b7a0f4c1e9081e187c22b84678c4a3bd222bc1e905460b1430f947524ee3b043c281e9081e187c30e80490c2a00ec772818108a7188c78c41e9881e187422981e905ba189477e84570c3a49dc764862300763cbc12a8eec88af103c22981e90c3a189477e844385ba110c11541e988a6103c30e93bf08a6103c30e81e9019e188c79741e988a618740f48e3f24ee3b2428593b083d33c9ca8d8edb03d20aec22b84bd2c5a56e20f4c1e92929115e015804908ae05120f4c0492a363b6c0f4822d044e035422bc19501963bb2229c40f00920b14a18822d047a08d422992e91036204c9d59561097a131c22b84671dae38ec11381e901aa1e140ca8ee9007611be93b8ec488cf188c23380cf1db9119e1148049044e033c055837d1c820c1ca0f888488af3be40678b6288a7103ca188235045a0b1430e861505ba08a422b93ab2ac212f42638ecf08a6484c77c4457881e50c411a822d05ba08a430a881310b6115c1768eff019e3be42f8889326f1115e2079431046a08b411486230c3a3bfc12a8ee088a7114c17482ed1df2148c77f445385ba114c77c8ee905d60954794445381563b8417585230e2d01c60ca839100e20ab4069824908930e7c0f2444384de44ca21fc2eb02b510d6312804a886300ac9b042a38c3a187c78b40d5800a01c403580d5054649d2214d26b27e20f82211cefb083b189c7964417881e3c22067c049019d103e207910d0095103e30f8f15004e012c162881322121fc411c822d081e3b1c3c08219255a3bea207c61f1e2a009c02582c5081e1e043c292d322121fe411c821728e63bea207c61f1e2a009c02582c5007600f47758efb01563c942f894748313011c8bd40cf8a46081203ac76b0eda1a4a025c04b2a76033cab28075007600f4abf957501565564954954880eb545401391332ab201d4aba826f04560b74a8a802726a101d6025953b2a2a009c3c3404b881e55d402587f9101601d457a955480eb103caba8617009201d4008802f2ad6012c40d87f90311074e07780ae8313545401381d28097107420b80cf2aca5454024861708461064aaa8075002200bcab592c52afe5564161804b09920622211c0cf2aca4a94a8a441d881e55d406795652a2a012430b8b7304f25552207c0cf2aca54540248617081e00e420b8b732aaa10649528422881f012430b840f082e2dccaaa841d0847202c3fc8dff0426446220ed515004e1e1220dd3072a39103e11980cf2aca54540248617080e55548769515019e559411984072aaa009c017956b00061fc4a8e9558880f1064a708dfe83a72da4aac418981565522067c1892aea033caaa840704ca074ca8a40cf819e105c024807723e5062606784170092185c0c49555049f00a48f64189819e105c20d9515004e01241328189081e55fcaac80ab2a92093cadc956b097a00ac0ca81450576443c403440f8076101a0c4c2652a2a009c20e40cfaa2a009c20780cf00ee55540c49575083f099420ec0030efa1fc4874888c8313099496040cf881e545401390f12c0a54ec2079515004e1df487480cf226255d2067d515004e103c3bd87a52c0a54ec02486170c66004422081892ad600bcaaa80f11bfe49a406741898836545401381892b6255220c4c40f009202ac102957f0a02062220dc407103a1feca8a80270092185c05a841b006a00ec01e84172afe55d4aac947305760b0cab5802b032a594cb269555075237fc116953e8837558ca8a44178c3a3aca207c035080f5814a9d424faa2a13241274403806210cc1e84401a3664d8a1f3c5dd09ed0c662a78318866314dc6b140638662018c8b043cda85e07ba1e4ca7b044d0f061f293e2877b512c11541c1824a07021cdc04908510e6621582d4871f0fbc28883de831307440c48d3f26310e2635495c0870f188c860435d80460c2c280835c825704acaf5420984121fe21bcc379070e316c3488c64870f1a3c3468c5c86f330cc618868b18590d8e1f892aa84a7006400f8e348477094c01f823a84a7094c7a380391c8d094e01e803b04a50d7626582cb262a0d7442d822d0f6e5404441435f807e00f47a5435d9b864abc98a435987de56b21a7d3ad03c217841f0434d86624ff219bc337212215c484043378ada15bc84442f584565444a7e83a1060d0a4e01a9528825f04bc90d42558c2a14bcaf487cf1e661b9c57c876509a9094e01a8e68847700ec01b8e4884630fc495c42098ada4af20bbc43907a104ae00c80370f11031e2a7921a8093187c02440618a460c2a024c2550092031cac3806102ee04ac14980c7022e094c08c80492b1a00ec19e40c780c205dc08b825302560a4c063803b00464f32063c06102ee045c1298119092e04ac14980490462205c87491312a9a3fda030c23b02ee031c030804900161894273904b04120cdc129420980921894030800b09ce412c063812b052604547fb856d059905e611a802302c3) (ReplayFast.packedGroup 6 0x8bc69b845b0636103420580770aba0f746af854b0ba20fa430385a90b4607e41fc9015215e3c4c9228fcd0546448a18dc30f08b610ac51583e10a320552187c45b07c25814105830f084e3ddc01d845b1c5a3c4c18d829f104209bc2db431b8a96445a187c20b00b6116cb02840b0aba357c2e883e90b4607e47bb90af03a206c4151c7d50fae202445686f88417016c22d83dd1abe152c291851d053e102c2b9820b05a90a7e215842105a9082e2478964838f188c740419d803e3b320c8c01f1d9d016e0f6805a826b188c76c40a38c4642a202dc0a30c2a116c1ee8d5f0a96139c1f191fd045e016cb02859d00d215f42048577017a071c16a848f07e628c49b386650cc20974645826f053e227c1d3835b04a204d400f8191289e299c6ff87f30f36521401a93e28323007c1ca9127041504d609a8395190504d65e78a3d14ce03c4a4240a388b60f746af854b0a020f8c8fe822f00b6011c69b960522f616e42fa94030322102c2098489033a10ac21381c702aa0b541fc92cd1042176c33b86430c8e09bc393837706720e9c1a9925b2a7e08b415180a3026a09947858edb29e63c5a09ac135075a3f42051cf27014609941d642a386f20a8c1328f290c463c92151c2a30996131c1328ed28547476424e419188b60f746af854b0afa26fa02dc45b032258141ee840b0aee15f46af854b05aa123c33087610cca016c38982a30ca90b9e3138f2e85a3007c00c8e36854728a40eb42a19ef6189c7ac429785a241e2122c6251d5508fe3128e9a844b18948594207a09a080e31290a8834b0cb40d241c5806a475a0c8c05b08b634dc8fe83dd1abe126c2a58489033a0e642fd92cd1042176c45186770c861c9c19686fa80b734dc22d8191073a0ea41d38207028a051c8a8835706ca071402d83dd09361224101872682ab0f741f0852b02a9016e22d91512c0a102c2be83dd1abe0b5424783f314621994330916124320a1c02d8228840f116c9c883dd1abe06742bf840b1aa2168c1f68206833b0f741e5819c832334dc0c8845b07ba08946a683cb1aa1089669b819108b64e446af819d0afe102c2d1820783da13d20cec3dd2722126c05485ab0a3a176c6aa84f48323116c0a2814722a2182c0e591cb0b66102a0c5c45b01820f820c1d267100505b65678329170a0f7a0a4c56b033a15ac8fc86c72279023e00f880b10061e8441c87f1011e366c029820681330c840c8405b8cbe052402d889b07b9016e141822500b602620a4c28300b6089404c82a1032a094204ccc7302f9016e0fd8049047e016c38e861a80b70a8c11f87090232012400582a1070a088c1a2865f044a07ec208816d0a660a0c32d91b10c361c7c388818b01320524173805b082e337c6708b9d190a32ec6728ce319ce163c2e0830f06d64b2c39a93e70cd64e0a02dc4170016104417385330e120d14122831f0b96060c0d4805b08e60a5c2af8561217d016e02d8b4c852f105c1a293e71a0e2d446638d0306360d841b5882f052e31220c1cceb19fa33e42cc8182882f1dbc3b5876d1a650c7e5cf8ba3174e2ea45d285990b7a1db40c142e783d6382470c856d17450916122876d082e0b9c0f58b8285cf0b9c648831f27cd105e239847108ea32640338a52863f16642c98ca685cf172c2de8b8a848b32a46578b8d196a32cc2cc85bd03d61dac0c1d3a90e6905260c58149191e32443458c8682930524347868d19e10526683869119dd026604c81490305062e2a4967682db045408c8049000e0a84173868902da494c122416d82da0b9c3448703047e045408c814b0d1213ec02480070016197c0fd861b0e3e1c4418f84170ac6062c6918ca30d1a349220bc68909f6105c83b958b058e321220bc56d1f96455483a431f9a52347c3458d2685cf08fc08c804905420e14111865f05ce0f841ee8099082e19f439f86ac8147028c85542e7822a0464024800700160edc18f416d847e045408c8049000e002c32f816d076e0b9c18fc3e107760264051856321190b9e0b683b7047e045408c8049000e002c1508385044609bc24683e30ac6196c7e08b4b0e86194441a825d14a905b621186890e060a8c11f80490cbe0e1411281fb054209bc141865b0c361c7c08a81190296088c1a283e107ba14040b6806705ce0c7c7eb908121820b1ca5490bc863f0c7c7ee8fd91b221bac5698a5f1a0233145d38cfb053a1bd218fc049262a219440e952b29f65572173c06704460d1492984532b160c7c83b82c70c4645946468a4d191e0c54173913e88a71a2427d92a90ada062c7b38a6f017e2eda211c23f02320124150848d2362105e92990a321564aa483d42a38bc60a0c9ca424587aa59e41e9423f870a1d9c2fd81938bfa176c43640f38a8e1e343e480f3047e064a0c0c6170c2a50ea0b2c165084501a6034861d1e16105c1228069019e3c1c30f8f030546009c30e80490c2a1894779818124ee3b8c75f803b08a60f8c1ef850110c2493a229c0272205103e3128ef28547012430a84bd098e508c7834245882e01a43118f0c83d34d6c07a41658c4617ba06ac049040901a630f840f03d201a4013846680d307a401381e9081e0a8ca3d95850f86004c024861f003238dc16280231da6000430e889501aa11e40348ee5032e12f423d845680d3114c28082450f86012430a847b1356))))) (q (q (q (ReplayFast.packedGroup 6 0x11c16c807f001e002400681df092e100cb32963d019227442c384090baa273c4ec81510a76199c1c48143828626ca064c04705b2272c007800d08060024b1e840b1312032430c855d0976105c21189b3029e10961648f4a8847011c007861915fa12ea20bc9cb131203240238f55029e2bf44d9440b8aba003c006804705b2100c004963d00fe186430b81fb04de2d7c1c489b3029e0634205892120063d548db803d008244cc013901c8817100c02382d900fe186430b81fb031a0b244908ff906be46dc8998041004e404a1c4c1fb07111026023807f19b1100e30c800f29024eb425d41df879e0fe49fc94ab03bd0fe61f480470b120bc416c800f001200344e8963d07de15c42b7901f013a3dfa1f7c3ef0ada3e3c0e8902e87df3e1c0e8902687d3011c2c482d916f50e0642b82e907022b121e7c047001a0f3c45a83e0879f0034208840d0af20a7c45783dc85e30bc41e2c00d09cd0eb6023807f0ba6161a178c2f1008e16241e242f1879e0eb402382d90c32003c0fd903f16fe51348038309210e0bc44d943cf808e01fc3f08586879710ec9a743c585b20cdc4e843ad875a011c16c82c8878702140bf43ad808e07ec8248625212d05d60fd817487530704b2243a38dbe4cbc37341a1834e06841938376873b14bc0c241cd891e0b52037c1cd005a491c3a783f100de1854024848703ea0f4207bc03309c60e741e883f10066073427181170a3a14941e883d707da0f6430a8d4b05aa16a407b439d8066138c08b83d70c2a12da0c5c1cd03150dde08c912a8677011c2fa41f59a920cec0e483da839b135c1f781cd297a0f3a0c5cd4d06ee07d422c818a87330de427181170b4a174c8da439585aa15342a991a286f3138c08b84b486cb138433f84b2836f0d9428e8511036e113c1ec8d4903ea17e21b2d2ff0a3a14440db836486ef35341b2c1f508150d6e1cd803123d90d5e02484ae86a700b42a5854924a906e627182fe821f188433f81b90b62169c08742ff805a0fc492a41098a22149428e83f105ae0b54201810909c659ec90d42d78062136c0bb424189b635c210dc3ed04360f3a117c3ed1bce086e24092fe841714a412041f9a8de051a0e6c00700920f52089c50d02264e241d0936e836f10946ad418b8bce0b520bac67f22e5049e28c82d481531a1416a83a30a4212ea03bc0192d11016e22d80a907c2146429583dd1a0a062c24782d50a0201dc02d842b1aa207e410d805b00ee02a46828d37045e116c1f085190a560f740c5848f05aa10ac20585a91aa207e41fc92450a0247f4093820b2a81049e69b822f08b602a41f085190a560f74682818b091e0b54215840b0b5235440fc83f9248a169c2ae867723fa1404273800d07c601dc02d8add024e05d40db84c9281106de1058ff082eb18743578657039a09b2093c45b01520f8428c852b07ba34140c5848f05aa10ac20585a71aa219dc8fe81b705ae05d4093826c85af34dc117845b01520f8428c852b07ba34140c5848f05aa10ac20585a91aa207e41fc924505ad0ac615882fe865b189c80d40a9a3fa02a2158c233047a413a0a0c6271d3903063128f3e815301dc02d845b0152030420583dd1abe152c2808141053e14a410dc20b2176188c85a414188b6109c20540c18aba02a403b805b08b658146af85010282061c10d874f018212847be901d10ba074401d8d34854b42d4312905484370a946af41418aba02a403b849700b608bc69b845b2c0a14042e885850b52168c0a082a50e9e030478d8fd52a8203040da8f7d04364072152c077092e016c2e885850c0e181422d83dd07f2016c03b84970ba216142d1845b116a102469b926c85473fdc3129016850f3d640d2c6251ef103de0a381a5028102a622d805b00ee357c28080a901ee082e2b780c081ef008477880cb1e1d02a603b849700b6116c054840d081600342ae83dd1abe0f8c28085d12c822b7406092332072032c84d40c1a83644f442f874d21d257ec33340a98856116c05483dd0a96357a054c41308b60f746af83e309120b54410826f01820f1203bc45b05460ac4205841307ba357c1f18077097a02a4410826f004e0f0c060d497106901de1a9832d08b60ac420883dd1abe152c205848907c6104c03b82a304160eec1178d372c0a009c1fc842b053e208406082a516be0a1c0e5839f049254fc0d181470576366c07b883b04ca0d5a196c45b05620f746af854b08160cb422d82b108220f7420583e3082601dc151820b2c0a009c1e2883b15f60d5e76295b31dd10d4e22d82b107ba357c2a5840b065b14ac14f4329a1a6188c86c42b18416139c03b805b1abe17442c285a70b52116c204960506520ac432786a70cad0ac616c80690562322c3208664856319541588a588653016c273820b1abe17442c2845b07ba01dc2d385a9081258141d492750652195c03482d914b10ca615184e7004e016c6af845b001a581412e83290c361904332866116be49ac950432980b60a8c1058d5f04ba0ca4013845b2c0a1a1c36c86db0cce4a845af432980b6139c1058d5f0ba216142d385a308b60f742a5840900ee003430e864f0cae19dc13681cd024d0c863138f8c863f189c847431bac3e3fea187c30f0c4a5052187d38720c1062e02d845b0cca19840c587368547082c15141f58af207d2151c30f00b6) (ReplayFast.packedGroup 6 0x14407189cb01b2237423a80b5001e00240068099065e1c1c2d09665014e256c4ea82990a11026602382d9009e014407189cb01b22ca44ec80b500fe003c00689b30132143405f82d52442271c28c89cf094e231c07e40bf808e0b640278b2913b20db402880e31396036446e847503e217243308769016a0034247848b138e10344e4840b13a2164423083310a8a273c0b888fe8133013c02880858bba4a3a027c04705b201fc02789d9010a064c39b4085808e0b6402789d9001e0034004963d00a201fc4c480ed01ca0e94231846b0cb20d041d693ef0ece274c29989d113660e7c1d082910b82018c0a783510a9e23fa031c04705b226cc4c4836f00a202d4178800f001200340ee87e90fd61f24407827705be083c4ad850323123094b32404f801a014402780ed00ab11a4028404f801e003402382d9001258f402880b503f6018c02a89b30612052c09087e90f921fb41b9876903d60df4413827d060a27ec0b983a7014e0c8c4ad966513aa26742a38099027a48c402789751242598446e4055801e003402382d9001258f41b985cd0e9a014405a82f100fe0bb436486bd0242273c4ea87ed0a9a029c4648055055603ec06e82d50ba2104407c4063801e003402382d9001258f41b985cd00a202d4178807f03f6451c46487ed0242052c18489b3029e05641a888ff0a9e0154155826f00c644cc4ad81ff04022062041c76d058a0afc8e2407383f60c2430c816b06fe1b7c053830280ab01fc00680ed074a176416a4051878a032402a8083010a01cc02a83ad019202142418009090e01b404181fb151a1bf4028804705b207ec74382c91cf901ce00781fb00e6075c0ab405180aa020c0428483090e0eb406482f1008e0b641c4805105d226ca042c08300aa197c87283ad019201fc0048617017e0fa404293eb068617645ba8107026e0e24216827316061bf402889e5047e58cc66a4085817e0fa402380550106197c06482f105b2186400780850bc205fc1c483810dce51541aa4085817e0fa402a80830cbe0324178807f001e07ec09b808507be209c18488d907020af431a40838192015403f800f020a02fc1f48083020e07540bf41078bb2049a05fc055008e01fc30c800f017e33b40e44083808e0b6402a80c9020a020c08382f105d2003c00481fb001a59944d98309026e17642f089cf02a258f209bc07f0c32082c2fb86de820f01541d6804705b226244e882751e9615c47aa4083820a01541d680c9008e0b6403f8619001e0024006834127f205f4a0684b907d2020cb1e898913a20fbc13a84248107186402a83ad001e01fc0828341281a12e41f48659001a002409c82f1008e0b64174808324d626ca041c619001e12e4064817d00aa177c9fc82f1008e0b6403f80090c2e07ec1ef838111b20d2c3548083155e0e9c19181450d6246dc35194c0820b015403f860d11110146004806d008e0b64007800d0f3e59944e3805111b9032602a804705b201fc30c800f0012185c0fd816f01920eb408289d1090e120c24089c707a62724083818d1242050c1238b5f236e04dc25c8d9d1399050e02382d9019201541d689d102de0414243848513a6120c30b800909020f4c4e48107001e0034b1e85c1031a24842c888dd053a1dbc0f8846d00fe1864278897506c246dc0e5813700fa12e44e6920d2c8a12fcb23410780aa05bc082848527f24e5433140c982de015403f8619001e0324b3a845105a903260b7804705b201fc30c80090c2e07ec2c280c913a20b54299854f0aaa15642ad89cf139a271c1ea89d50932041c0c689212cb62674358868f1f1642ac83183bf2c35041e0b7804705b24fe40f0810713b2052c0a1416f80aa117c02382d905e201542e989d1017e177c2ec861907d205bc164856f1efe10fc0ad9393218105be02a80bf07d2003c006804705b20bc400485e12c7a174c4e885d907de061416e815b1f0e15b4b23410580fe0b542a782708193011c03f800d0bfe16148dd40bf8c32003c9e840558192003405f840d08220154210816e80ab02fc006841100aa04120b7c04700fe186400785852cea0b5202ac00d017e104420680c902de198402a848b063105be007804700fe18642ea85852cea0a7a02ac04705b2273c007800d001202fc2088c732c7a07ac0fd8b5f191625d4178861913b2077c3b4837313661b9c0c2815d0d92129c80088cb04be0b7c02a40bf819202fc2048366820b175433340bf808e0b640b780c900fe0f842a780bf0bb60b54082807f0a9e527c16a41058bb6003c00680092c7a272c02390e50cb61cdc1c289d30da6076c08289d506ea237205fc0c907c2153c02382d913a2272c007800d001205bcb1e85cb0c322764333837321ca077c33089b301f223243f680bf07f2068c25c81370352248207cc04705b227441788619001e07ec3aa91470e161adc17586bd13ae584c4ea80f9097102fe0a590e503f62d7c02382d900fe048405f81a911ba2484433927b0a064bbc8db437592b602fc1ba8637010105be1a7804705b2102c4e880c9079e4fe44ec861902e205bc4e786e713661b24201963521b1100e164856f21810f3e30c800f080605c425d40c9819205f41e786668817011c03f85d70b0d0f3e00781fb00e624ba0bec047001e4fe40bf926b02f9077e0fd8b5f21ca221c33040c9879e)) (q (ReplayFast.packedGroup 6 0x2a608c80a883b7138498041d7845e0eaa0eac02d0021072e06e81c9809247ca0dfc61f01b9065e314830102a6485c1ce85e1273101b61f883dd061600cc08a819500da065c2958487143d06ee9a68d49075502fe34280be83532134a9041a3806a57c20cfc035003253720aac43d02a9064e162801905250636ad595790c9237220bec2c302d505ee024818882e315d499c416f8ff2206c9bf823882ab22240aa416b804e05ac16e948f056505ae114822b045a09bca4c8238816700d4059415d85da00ec9694159909610120abc6210219054621d9206829f00e451c407784ca01da0a6c2c5098e4482067c0cf013505160178126801300241ab414380120d6a09fc00923d904f600492568277002488e409b8012026a09cc00907ed04de0049172809b00240264127801243b2090c0092469043e004921c821b0024921410780122dca082c009246503f6004880c8023002400840fb8012186a07cc0ed01e70864110949481db009c879821725a5039e067833a81cb0b1487940e381ee14941cc91d281bf1384ae48d4f021e336206ec02d06160fc452783dc814f002491e40998132029a06dc00922c5036620c92a481a7149404240c98826053205fc52516fe04645fc40bd897a0112038c02d07e20f7c0df8529144900ae1f8839125de00ac156810c8057002491a802b23fe34f4295807081274b9c435406b801200ac54381951b0a47fc1bf806b150a0c14069813f075e024ca9f40a786ca2e6c1c780b107c10266291851d0a221884270810f04360b52042c67f02322fe491d40838d06311a040c525251d013e25e855d009d01fe297921703ce037c54340738aea5942031c2d5111251aa02ac009049d014e3ac8b450aa60e8a028c83100d9013e29281190969011e1618dda801f0b0c7dc400d84ca007c9be400980a2011c16c807f0c32003c006804f00e601543b1876500a6113416a800913a61964076816b0a361b54b354009808e0b64027861900e601fc02a876300a2014c22682d516e2273429989b313120da435b80b505e2003c004800d0cd20a443328463075a274425c83e905d2083c4ad808111ba036c156963d0b82077403187e9014e0cac3c689d5072e2672040c04705b201cc4d982f100a2014c334866508c61864027807f00aa1d8c22682d516e2003c1d684b907d20ba44e8876f139a1d9435b800d01de07c423f954f033e146c4e74053809e01543b28763008e0b6403989b300a20bc403f8619001e003432f865b04fa274c3b780832cd6029c1118345010a1b5405f80d905aa23740f8809923f6256c188879505ca014c31c89c70912103420584bb07d1014e02382d900e6014413e804f00aa1d943b18619010659ac053865b13a6021406c88dd016a47ec4ad807f001e1b5416a86170ce6020444580530f66271c925848900fa1afa04cc04705b2014404280d911ba015432d866f13a5021602382d900aa197c4e58083139e170c02787630c3201cc3b2966b1366014405a807f001e0024006963d06d605740ee87eb10b203f44e385571a8a0b52041c04705b2015432f89cb0cb6274c239876f009e1d8c03989b30d6e014405a807f001e002400686d313aa0c54041963d01ce07ac2e580bd138e18042a18899114221543c8844b07f615842c389d08107013c02a80511e6605aa02ac04705b201cc4d9804f0d6e014430c800f001200344ec86e70dc21da402a836d014e262413e828504460d1404180d907ce038c46e9665139619848a481fd12b61ccc18988cb05324a42041c04705b2276402a898900e6186402786e10dce15344d9836d0d6e014405a82f100fe003c004800d2c7a0aac07d85cd01ba0b548a389cb0a3e232445a87ed07d20ba43d74073809e1adc02880b505e2011c16c800f001207ec0068083071a0e4c04289d500e649ac0bd89d92c7a01542e68989228e0a1446288c90f1a1fb4090814b0606225c193832312b659944ce80f3058e2e62039c083009e011c16c86190dd21b7c039865f0cb2262414889d280e7013c30c86e90dbe1d940418051008e0b640fd800d013201cc18180ed064a196c4ad829b13a5026602382d91396013c30c86e90dbe1d8c4e7853901061adc02880b500fe003c006814b05f602644e380c9017e05fc6a2855905a9032614481fb13120a34124895a817f014402382d90cb603644e9829d11b902662e180fd10e2143a041c04705b202644ec926b0105026602786b700a202d4178804705b21864007800903f600343a6876900aa2624142808513aa1b7c0bd963d03d617341b99147118a232445f878d0fda04840a58303061a0c9c19188252cca26741608b98810b013c36b8083a51e014202ac74d04de0154333404f80a20bc402382d900fe013c59489d9010a26249e5844d0cce0dc416a80db0a6623740f8828f013226cc0bd8707139e0c34053832313aa04ec041899c8133011c16c804f16522764042866700a2118c1d689d10b7e262406d88dd051e07c403f93cb089a0b5429983710cc61da417881fb01320bac16f820f228e256c46288cb03fa0abc3c6929113aa1bc416082490656267204cc04705b2013c59489d9010a199c0288463075a27442df898901b62374147844d279602d403f800f03760fa435e839513a902160278051070602640a5808503c5026602382d9009e) (q (ReplayFast.packedGroup 6 0xb14aaf41f3824e3c0a0eec4c91e85060e01c95ec824b088410c8c6c822316dc1098dfe8183087c10c81832231018601c8e5080bb0374731405380a6017403081f30032009c02980490c4a07747bc406183e60064013805b00a6018402480c10222189485480dd1d550446312856d0032009c00080490222052c0e8811b1986062475a812521650446011804903120442060c1f30032009c0298049018254bc06e8e8c818318940f9805b00a6018401194ff03a2030428293092252463a0f9c05b00a60184b0d8deb0092001c1db86251ef207c401c81dd81ba394a088c6272b6d030602980b78092062484a406180c2009c0118019009202dc0a5811b0c4a3a8c09290a0816f01249704061abba50cc024803d0f0a206c0c491b102210176024833a80a707cc02e8061016e1a140ee945f0a46014c25b40b7803208cc01c8043016e1e143fc80c12a3a00e400c87850ff208cc6e1877b0f363dbc0fe8f491eda148c30495c91ecd02de3428b7f0a4a15ec25b83c3016e4c4c1cf844680c307cc54b805d046201820fec6271ee101860f9805d0d0a0834030946083e7586c0f9805d044a08dc27183b1075610cc0fe4237804e006411f422583e608dcb0d41f380ba08c4112805d0d0a07cc3138023004e08e404e80611f5508e631280911f9d07ce112805d0d0a189c05f823900c301840f942398c4a40cc1248501185108c603a8121034b1a140d24171985214440b84225ac36009c02e822503ae08ba112c0232a3d075e27181d6834b5794a5e8685034a57920f9d44d0a4656ac0f984b6842b189c81942058a4a2a1a0d2c20502e3147403140758d0a05c202ec05d1bd6017403a81a500322a5a0d2c07500ba016c01381a5041a08c4a1b405d80ea017410a802704ea10fc12d880922121894886954b0312434210ac05d00ea006411282450046016c7e083f102424d341ee807b0616119409182d5143e0852112c02720ed07f600c801f0d3d079e3128e8e80bb079c03a8023002608940d4856d04ce09d402e8625226206cc11c81fc84cf1894125c627212908962b68027044a1a043ac822f04ea4594897862526560b74220901728e2199a112c24b004e10fc112424b804e0b4a11cd0e91b29079e02d80750032007c01381e6846f00640118cc8842b10e46f3420f8c4a3ad2101c05b0403189c3f741e78c4a05e678f90a11d460fc45454075ac3601d46f5414fa48e053c980407580ea079c0bc81a50ada07b43128f6d029a3e420f3c07503cd07c68b684bd07ae07a6209910680eb00f403a805b03d200c421d926d097a45b40f841e980b602840f441f1807a189484193cd03da430a0f4c03d0f02447c00188330c4a42840f687fd2185079e02d943281133cac78481fb1c7901d603a808903ce06a419041e7811201d40d481ed007a187c3c287f9063e037431390d121aa07bc757408980ea022410681a902c9022603a808902f306a4a2f414f897a092a044c0750c3e016c01e9657103606a40bc8271011245b425e9301036a4da416290f3029e08d475a41b58c4a0802044c03d0f02447c00187990c3e06d4133916d097a4c04312803d1d1e3f0c11980f10066022402b41b58c4a424a0bcc1a9014e05e20d4c68101b505e6b2b881b007a5354088d61126d20b1430990c480e3049403840a1807a57b203ac075040601d40d2807500b600f4af6808d8c4a428203ac075011a0284762803d1e0e07b49e68f268143016c0508179035245b401c81111c6106a625e84c7008a3b220bcc069007a07b43c0911f1b6a062417340a19e3a3b0c01e80030f0220cc88f87fd03da3c82046c075011a106402d80a103524d4c01c817883531064a2441799ca2044603d8120814315b49fa80a10c4a07b47c840a1807a441a046c05b1e6e01d402d808d007a00e41af8e4f03ce189c7c2408d80ea016c00187811066447c04687fd03da3e0a046c781223e000c41981e900061e6425e84c7008a421406590232c22011434081e7011a08dc752408daaca03ea03ac05b00ea00f40468f3d1d8a3dfc8e781ed1f15023601e805b01423afc7618ebb058615b45ed885b10ca1fc440e808c814300f4050856d083229f42b693f504ee3d02050c03d1ed23cec16184c922261ee43dd87f71036023611c8215056901d603a808d1dae3c1c0bc8f24811b016c0508789109a548402d80a108324cec25e931b00061e743c287f90ad215840d481b5239e02340f8847d008a14f470d811110e61ad413941a99f8201141a380ec814342047eb8179041d01d602d8781223e01d40d48db501422f6c0f68eda83531e0488f81a9093e13242638fda83534c2c02240a18f1206a203ac05b0f0a206c2b680751daa0e2c78240758abe159c2b68781223e000c41987b70f0a224c40d827d1a1203d423b807503da0a1203ac0a1249e01d46c68fbf0a6e032c9b482da850b3f6c179911284fb12f426484c7008a3f6a13bc0bd278109ce51c891b07d509c602284bd22d9093e16180ec84930ba4aa2424785d634ea11bc03d046e0f02117c62520f107e625e849903f1086e01394e4841f009c3c087b90586444c25e84cd008a433a0cdc51903360f0a100c62721b507fe013801f1e2907f67e18f3f087e3faa0fdc2c5029d07ae017813e83c700f49e641e1858a131ca5241df803e4bea0eec4e50089) (ReplayFast.packedGroup 6 0x1e2441d884d0c46427402784ad201d01be40090e080cb01946694057ab7e0f0a020c62b0c5a015a007c0f901ce518407c81d502ba01bc00780992079003e342862320a605643108e850082003c18e406f81f207540ae939b0c4641bc82982c5063a3a1404883f1200200ec879822d07ba01bc1ef8009071e02c41dc415da08641ac827815d013241a20ead46103aa07b407c41d583ae411c31181d483af075407c81d70a4a076c01d85ba83b71e1400187f90c4641bc0e681ef1f723a14004823083af1a140eb803b185204642dd41d78c464f3483741d581f2410c83581ed20d20576162815d017e3ff207cc0cf03aa075c839904701a603e48e9404f8a4a0f7c8e983e3088203d4027840483ab02142dd81d5010a075c8298f63208e187cae687f90132037483781ef1d09075e311808483ab02142dd81d5010a1874311906f1ec6411cae6947a83ab021407d867f2736188c8378f63058a00ecae690ef21e6224c12e863126a63d1434a41a5801606920cdc5fd033507361659560810f0124043418f8042063a03fc11500fd01be0c5806e8307135c6a441798a9a22c20acc62103b504be01382d0823b045469e4109809252f2080c4df020240c40c98e72820300eca9440b7a3264a0a044ce9f20fe064c85c4085811202dc292810107c211049bd8103045a1494042943121b9040e9418dd7109209bc8849258820302dc292808920da474c04280f9888215c49418dd7226a21243ea9109036244340618f60816f022407c81011e9e067c9bd8e73015202641858109016d0406080935526f6394c1218103071e0c2c1f8802d037204241ee87b500a1040e7bc816b058a05d47c84101807612b49e6817521b903e67fe8f5f095a41b2074ce75006a3d4a05bceeb0ffe40c2054d01702d60b140ba90308113022416c81190a4a020ca6d91d3010a110484a90972bfe15c40ac86b90d8a33da044cf6d201612b484b40818102392c01d8e6a810300d401b8f4880a7115497f402b8c4a020400c8023003e009c0158053015202dc04481790c3e350205bc0a90032008c00f80270092045c7e78ed91cc609041e540a98032008c00f80271d5642a407c8f251fc20404024812f26010206015805b0c4a02a485e8053016e00fc0409020816f02a4312805b005642f43428183022e311c10040a981d2047431280b70056014c1098219007200fcaad81cd03aa1a1403a810301521494308856507b60fcc75941d59d5601fc9c341cd823a556c73990292062075c083925d202e3bac2ae90e281d303a431280b70056084c05f81ed219d060e0748625016e014c17e8ddb05863ccc7f540e98c4a02dc074803f042607b481840e9816e18946ed82c3285a3e9a05bc0e90c4a02da0bcced9020e398a044c0891e2903e679280fd215103a631280f90056014c84580e91f8601d40a28f09007e16dc137833b25564a3c2348665297a14740e640e98056422c07c803f00a6008c00187f101d2551caac833a81d33c2409380e9049503e607c80bf045d03e601580532116402479994688183188c8074089820e3a6a02eceb5020e3cb2015c05d01820224015805300160ba42b6916523d24bd4a9640c18c4a00ac05bc627016d017631280c1011200ac02480070ada03e402e82c302c351f415b84bd10360ecc1eb405d81f201240b082130432542c01c804509e601720b0c0490032053cac940f9876e405c08a8fcf00460b0c109947d017a42c2060c02b011218941db907929fe012400380c10072053c74740c1804607c2044c6250112006400f802b076e016c0bc40898c4a0224015805300b650b41db90a12ade0b0c15b881b0f0a00e410840898c4a016c841402b8c4a03e4029823501f2014c01580fd041a089404481650c420622015c053030603e40ea8219007e041c1068125018200ac1128eea8183030476c40f981f2014c31281fe81f31894112818300a603e478a820d020e05141588e9b1f9e00e40b040f98306014c11280f9058a093c0a281ed09bd093e795867d046508de01c821883e73c240838e8e8307060c0f9862500a608d600981270032007c1b18e3c830707cc312818300a600fc3c2880b01fa3c24132825883e7014c11a8013004e007c0f942358c4a060c01f9079000620cc3c0911f0ffa07b484941ff8026049c0ff423380d203ea0c1c053041a060c009801f00460064119812700223b8c768802b1c6908ce0c1801f004e004c0f980528307014c0c18f33045f18948054183845e060a10ac625042908be312805301fa089420e421186c63a8a0c1c22f0422014c02d84c903065774119823520163b8c96881071cd508d6452921707c611041e38835108e518a119c41904ca08da0c1c053040608cc08386270c4a060c75a4233844a09c2108c22f049e014c108951f046a08cc0a284071e663b8a11ac053028a09cc11a84071dc601fc71a42739d1e01fc8054211849e547c13984190ada0994a90910704222132139c053041a05140b24271841a0592127c05300b6080c799900680ff01fc0904249804644d211fc02700463f2a11cc0230032397a079c2c301e6093a11bd33b1a12084441d4225818204463c287f9022103263c2880b008a12f412c80c9267508463fd878b042108763c4884d08324cfca9042198f0a44cc40d821c84274f3416280f283fb)))) (q (q (ReplayFast.packedGroup 6 0x2fc03e40ab80b6003c09b80ab02de3f7c0ba82c32a561334abe90c682df016c19d80bf00923e8c73780110586069415b80732042204c0e69022826f016c0c9850b02ea05bc05f8ff3122102ae02d800f0156409c754813723a505d602d902701a6432a055c05b017e02ac737416780b6404c05f90a68283016c0078027003208fc8098e9700fe474c0358137809e081209ad4d11e45039e31190c2813b0274073411f8c4a431a073c00f00b600ec08f8117047e1e1440d82b9056e0b7407382c30a461a0c1de8fb0823f003c041803b023e1e1407393b0823f016c01380f7a14a188c85040e780761e043ea87850ff2016c16e82ed20ba08a4116951d29ae4f347ee855d24ba432205bc2c31f610226013801f1e2101f60158ff880a3188c810402580320502007c05101ce003a00ec2c51f6d003e02880b1001e02dc00e807d004a3f1c3118fc280fb007405b9525001d007605b800f00fa00740128021026a3b7200ec00f016e01f404486231e2a00747e740899e3200747e9407d801e022403e80b700860144342833b017e0d3c02481c901aa069428e858d0c0e15d403983ab14324a142d787290e460dec2008339068a0e9c0bc830701ee04dc9a4811f102e189c87492a702cd04de0138136823f074408f40f7804e03da08fc2ed15ee2e5c54486ed0dde047c901413780463e8207bc0231fa502de04480ab00a102460e38e8481130144007816d0152009c01592eb017e0c5c17a826f04b620148d682ed016d0146067805101ee0244044800f02ea01ac01380231e7103de02883fb010a04dc0284089801e0144044809102ea03dc035817f004e54920bfc2750002459416e8377039e4dcc3b9406b82321494035417580a214940488119001e0f7c1f08441009e05fc102889b044e09bc6eb937b004e41fa07bc091023214942da806b840a47fc2b2965900d5022602883fb010a003c04492eb01ee02a601380a881ef009c21f80b780323a72044c00f00a2149401380a907c2013c069844106ee022416e80b681530064744405181ee02a41f8800f00260fec1ee838f01ba06e430a804900a2121c0fa82fe815302a400780271ef6188c7bc4167804e3d6207bc0a9001e05d40b383fb02da0e3c07b41758032008c72240f781ee384c219940b05aa14741bc416d804e006472641678032007c71841638c46402a0aec335202d04b60138ff68203189c6e640d9a0e6188c83640a9801e036405480270032008c8028e6b03723e7a054c0a9004600640968627020104b6013832c82033eac0dc8e748153008c00c80a9025a040473a412d82b206e40ce41018032188c73940a9804e3fdc80d8623015103b63118e8e81b3003c06c8019003e008c076810102b204b475c415987e20e3c1ee82d7111104b63118eb68203390c0dc8ede81db003c06c801307f60b641a781d10ae21e0c5d184412816126c26d926c81b3003c06c802701c741f4311907881b3036407c80e281d303a415c40e381c642ec85b910d01d3206c3eb857129ad038e176800f00020b641a781d126922e3c40a842902da1efc5d58ba70d76059a06cc027001d03062b8952c810b1494adf808481570cec0248230801f03e406780ab04ce003a055c00f041a0fec05585252b7e0214a3081b5058a00f4313862501da42ca055c00f042a549c3138625058a436a042c1190a4a02441c783c301c6068422481a680eb088c13d83c880df3d9401d9002809f178414081e4801f013c073800f009e01bc7f98085294202c404280bf018200ec3c087c100060cec06a851d0a0204240248085017e1a14311909920fa08740e68f0d1f8e0744aa28075005e058c16e8063030e08a4a628e930f8e593cac14085810a02ac058c33b269a012406a8183075502ae19d92bb0c463dec400809701b23b2a042c33b015602fc04286231206538a055c0d50a0200ec2219544810b188c81b406f801e013c7f9804f001e01bc84a8f6d017e402c01d8ddd0676012406a81090a02500c0dd907926a610541a781d12a8a0b7417186c105de1b1c11592a11776098c12f865b22822ee2037c00f009e02fc0378f931e9e3e4417682c5261a525440b822d21d2533a037c06f071e021402481bb01a9021605f8d4101ba0402037c0bf010a42c40379016810b02fc19d804b01aa0424280851d00de064c1628e7328ea1eec41c92a5082a018c02582c500921a1438486070e8215d403a83ab0e463e9c25e874d169653c431e812d221a15141678817088a15a40ec85ce80df5734400404f819e013a032c5712506212488488ab2641013e007804f010a52840ba80650c463e5c72b82c502d606fc7bd406580ca057441b40658086537401b862301d1013e00780b1009e021401a806f00ca33d4048829480cb33d417b91d30882536c1f180ab02321494982862308261064786828108ca079425883c3040a0192037c03b0181013e058800f009e021401a806f02ba188c85d80911d7101be01d8623203606fc074404f816200ec007808501f20564037883921fa188c027903a82b3188c0ac815da3a611040814159920605aa09bc5250232536c9ab85fd0ab20f0a058c00f016204dc042862320fa4d341c7841f1e1a036c30f8031087609041eb82d5094a56fa09bd4dd001d01be311806e8163003c058808481f319fc09b40b1a9ba) (q (ReplayFast.packedGroup 6 0x3c22035d09d0c46425a034c00521223dac0138069032e12b48044069800a020a032c05d001e019403580692bd6207415c8005026215b43ec81b1039e0b741ce80cb004e05343c48221013901a6007805d00ca01ac0399461004e032c2b6800502624ae4af583e30fb220743c481ad036201a415c4073801e019408080d880d7009c03580730ae2021490b88a508820f8c202805f108a212441987d5221222ac07a81af056e4434b21870c810b009c00280851eba50b47a64085804e0014256831a80e7009c0028f8f2c36419a035c005061d008695c802107c6017a032c00f00ba4aa4032406985ba073c01381d9018a4adc9f493050a021b2c26184bf082a06146dc82da80cf12c40aa865680cb0014032806727a604147c54067800a47ba032c0050b1201a40328197004e019c1a782d91746040c06294dc80cf0014ae3902e80cb01a401380050262162403284ad00d60bdc0cd870505b2019c67d90d10d82040ca6e80c50181019e16c8cfb02064deca6e862f017633440338a5a80d700140354069800a15c40328197205e009c01d877d22a61e043ea95cd10161fe40e8856100864d4c20c841507fa1e9c066826f051e03fc11387ad04b208b48a181ab2a3a498a032c00506510176002800f0b12591402e829700d201cc14395eb0fb2207415282b729ae443416182a3242e01fc29784411fa219ec0324073854201a4af587d9103a01cc15b81b105720b0c0e782dd023a466a039c34f0612057404f81d1172901a600290af1eee41dc826803d0c4e42b40349015242e01fc22082491f9901a617480e880bb001400796450b120174039819700d101ce00780050b12591402e92a901c501760028f7700ba065c1a791d52029014616c8ba280271d04a59400f8026009c042802b001e15b402895ab01463d5c0c487592b8e01cc7fa40a38026003c1db8085005615b402895ab000a032c0c495e900c6057c3a094b3029a093404e807f073a0b74a8d9530813b04147ff4013810a00ac0078051207a00ac7ac856d2b5600140c495e900c601240af8741296616a412680131fee485c1ce84410515004eae394d7002616d43e98d94810b003c2b68051032e0214013818925520274ae392b32911027601392b301330414806408580a2065c007856d00d34aa480282cd1ecd003e02895ab000a00ac0c495e90eb2057c0318741296615742d185a900d2003c7ae80272b8e3fec039c52f030101a60c48005032e01a483b8f6b2012009cae34069832e01240028073004e4f4c13c8069020a025cae3902a80e7001480a8f7703a2571ca96801300460b747e68d47028d015e0ca805680a301cc042856d004e0264a3095eb0fb21e2c3c4805104b502660398085004e4ae41f181ed0132449404dd0930c46426204cd2a900e50216071802b25522de2039c0050106001402e81ed005601cc9e99322810751a48454073a6824352035d0290c4640b202ec005014642b2007c02b209900160028525251e003a002c00f2b42001200ec02100bd0026161801c800b00140419401135e020c0028627280100160428215000a021402d80090401001630f8004801302640428073001e4a3c00482e9007e0404312857126a242cc035801b00b902663138084800b003c947851d0a224aac234934d07e2060c16a82410226001426e408580e603e4041830905b210bc00792ab2bfe026402d82ed2692575c66288171152188c35c93c920d901ce0418073005610bc00780b10d0a021404cd06f20d60b841e68eff0ef23a12042c46905da188c827906922ca4d24137881b0cce4ac43b08e8105c2165c11940738056003c05880830d0a0cec024807302e211a4955928f0a3a144416a848f0cca09bc217808505da4592042ce8520a641ac05e95828107020c007846927be02c414184290ccd020e7a8800e80fb058c807406baa42212442687d52212589a02fc41921f25482028c0c3036100a61a69160801f016c014800f00bd00a602d8029019e003c1004029805201ac028800f0052033c843809921920b140429025007602ccaab8ea702b23c8a028c02900a201ae0db818b07be0f8422c83b480a31adc014800f00d6012408b811901ba08e4028826f05ea40fcb068ff880a308e4028808122650146b06805080d700a403587090d6e003c06f8085269a53ec03e86150c46037486180b31d4501f61c78c291a9614042ae862320420bb43bb406b8d6e00a4007806b05b2021404c834f204e432c1c781d10dfe431c3758ba680d702c4014c00f00b600a406795988053003c02d802900bf033c7c2805b001e4be2027d2f91f0900a604e805b001e0504014804f0a4a04641ef80d301060f8c02f905d03c6432202fc1190106017c03e905b221a206c41c850b169639f40358fb080fb00f417e405fa146412c01e8246809f3fe401e87851036444488682b7117a408c16185651f4500a60148709013a050400782d900be14948e983df009e0ddc16e82b922ca206c1378785044e030c05c80671465017e02d90210c4622f481280d5013500a604e814100b6003c0b3807d0156001c014902702ea14941ef81932b7e3aa402f83c28053001c03e805b0d0a0cec05f8c290212147409b8e6f0052018c773807304ca07f4811407d80b601f4813817520be0464162803d01061a94866407d80b6) (ReplayFast.packedGroup 6 0x1474b8ea129063a92058c05b001d02ae84f804b20ed028601380a08147008c00c8e608143006474c409f84ba09a413582f9254101162b68045097a456c24f841310be4d7c07540999d4e188c7514095804e006474b408f88762302046c049000e0582045c45d00f201340a18112809b0374024804c811300e40f84085807257c2041c01703e101f6018813e80bf054c18093da805300a41a68301234253d2012c153114a14bc18089a880270094009804b0056017c00c80390c4a469486f405f87f6003c10740258c4e004e02f802500da41ac009804b010601f47b1408380da017c0128013009611a49478501010641bc05390730ad64e8c42f90e911521be2041c3cd20d501f600c81a3063a15ac1629073014e41ba012c025009601f4311814920d901f6012805f00960194311804b029249dc7ca402580da188c009804b004a5614af54075806a07c2039c035083d00960539068802701cc015804b0c4e009401380f3002600e48d2802b0201004e002813107f6003c75c8e67002639040a2961b1cad009603986270056012c1fd800f004a3a7485d8039234901ce02f807300da2de40b282650832023c12c407380be01b45bc804b003201cca7382c30992106cae887bd29d61e22039c0050262006402581452ae25182036d2a90095019601a80192bd9017e02583fb001e4aa4048404b8096019400c823700bd01961fd800f000a091473f405f800a0c3c83083cd020a418a025c04b00da01941fd800f000a5534707805f1cc249dc66d95cd1ca101b6025806d00cb00640328e0f25fa49dc0028f4d1f12065c60f406da6f608b41fd800f000a383c02f877f04ca38ec75580fd0c46394475795cd032e39c202fc61f000a007c0118e3b1cc23aac54586231d5e0fb4af481328097001402f81310095019e209877d0fa6454c0e895c703560ff40d981d30199019601a94dc80bf001402f802704f2383c3c280650a1611bc02f8e0f000a009c3c280650a164f4c93b8f8b1f12041431180051f1a05140be8fe480cb383c3eb93d304f20fec00780051c763ab40f68eb10ae2040c0b581b10586031473081451ca1017e002804b809649dc7bb404b800a0fec007819f1d31010e9fd81df2865007600f8110802715ac20c801d26b207da007c00f00be420ca6c801307e24aac009800f00be010c00281c10c4242141ae8fbf00da0194ad59007005a012400883f107ba11041ef85011ed20ffc00f8f05009613bc4444065805a00140e0804900220fc41ef8067262e048c0b4405f80260014032800f0402004c1f892ab00bd019e01683f1000a07041ef83dd009217641a980110a62038406b822b02e6486a02fc01300be0014032c61f00e1017e00780130086582401683f1000a07041ef83dd00921404008807b009612f4acd849c809700b41f883d10872025406388888027004c00795df0026003c0258197200e010c83a95d5004e00ecad9886510761ff484280c92bfa4222025c013001e5662009c0130096009c02ec21900a3088410f91648097004c007808c8027004c021804b2ace01440328027000a04c4021800f00ba3d6c0838ef704ca096440c880b057602dc02f94de80bb0174ae580671f0501760cb913b0c460174864406580a2003c032905b032e01ae07390c880cb02d4007806520b2019e00281310336009c17b828100ea1d1c03394d11e3d01960078105000a04c405a819b2ba6017601382f7050201d4311874700ce04d2028c0430196003c81190210c460414812404b8026003c82595cb1eea03dc0cb9013069e07449dc80050b120ea40284013801e010c009808d004e012c21a80128097131c16294572b71004e00780430026412c0658ff9009601fcb04404b9f6202dc87b40138026032ca419569032e0174311804a80bb18748644013ab9642847ba8623214a56acaf4819700c6404c02e95fd2b8e429c2ae801280bb572c7ba901303a200ec0318005011208fc0e1861d214619249a1910d04ba205440d80af0f4a1f5c07794d7019a157402e964480bf12f421840438086037430f8043800a003c840909f21ae001485e95cb1efe00141c38027000a065c80f803b279a041485f400f837e003c02f92ab2b960f8c0328297076e041c2b68043003a103c0f94065801e572c035805f80be003c002928f2b9614040328131020e032c947850100e6463c2b68865103a009c8ee8221057101ce9478501231e217c423856d2a423b84799816480cb463c42f90e90fa602d495a806500564c448c78865103a217c454856d054a1f44387918322220b9417485c92b0101962b68259265206bc12e808b20a6063477a405f801e0014ae58207000a04c4083806500be041c002903480cb001477c805f88320994952951880bb110419f4057800a081a007c005001e0174032833700be01ac013805700e6455caf5878900fa00f49f9407d820a4112039c02729420284a004057876e3dcc824803d0f1221946da909b020a42748ee8bdb2b2214047e48057202101ae0028069a082001413f405f801e0014032833700ba01a402f8197004e01ac8ab95f100e604147b7407380760262035cf73202256cc4328db5020a426a02fc00f00ba01940348005066e01ac95c95eb07c60fd4a5080272b66455c02f809b0c3a01f417b828100ea1d1c0338f0d0c46))) (q (ReplayFast.packedGroup 6 0x1482b403f8992440a01dc03b007e019e7ab80411eb2016c7ad80ab020a004a020cf5728c2016c7ad804102ae029a020c68901563d640358e49000a3d747af80ad0996518479a8019058a07bc11e94950ff20b7402092fd1e8d010601982550082019a056c06b1eae39247af80051eba518416281ef0ff21fdc431887923a21a646a18f64815701ac72480a7000a3d7400d8f5f07ca4492053cf91009e18947b0405d80ba01e2050c11507b211949ab81990a320f0a023c023008d02767998012808702840218ffd00d639a411e8019002600147fd81a9200646941a4823b1f3a0096020802480873fdc02180a72005010e0028ffb00b63fe4021809d0025029e05880051ff639a40f68fff098e0b14a528ffc8087010c05340a980c6072a053c12d22ae3fda021cffd0c4640042b58ff5008601047ce84cb2a2d028602d8ff8813f001402590568137008c0c8409787163962047d6171ec901e6312805b2106189403c808f003200e401595f10ad6425a047c005211501e602d800f03cd01d6051801d0141018601c8dda807b00f4030405580b6427a029c055001d007601580050039010e1ac95e9269a0b5200ec05b003a09fc312804b2179007630f801d021a080c0098266803b0074020861f00e9007600e808f0c3e043404b401d80f2010c02980410c3e00cc033806b041a08ec312801d234a006471e405380a601ac312909703f63ada03cc07900820544274861f0876579c33a82d5097a047c2b7809a80f301040a884e90c3e10ecaf3867505aa12f403c856b0137162407d84650d0e1d8c1059185039e179203cc033041a01ac03c823b03e2189400c8eb680a73cc40ef8f98804b014cabc8024812f0834a30803d041a00740b2408787ba11a403d406387e200cc9a683dd061611940918a1f02ee018a03cc03300ce13bc6b84075a51e03ec9a6820b0d0d019e9a68075281a3592026c03308ba043c026814300ce021c2ee960680cf00cc03c813b00cd024e02d90bc8117006c0494081800a02aa033cd4d0115005600a806680e7009c18b407180062a32036c00500e101ae1fd800e80bf0014098404fa4ee000a020c61f086e13bc9024029835e58ac15b402586b20b52005c77d0fa615bc27e81f923b9000e0358003009e016c7b98f69001e392c00c800b000a3dac8d28081004a5282005cf69001e00147b5804f1ee64694a5080290101000e035800500da010402d800f00be422c8408e8d00e641dc1f28035003208f4002809314d60c740019353179a071425e825d0576104c07781871c423f040179443001602b2039c00f000a3a3401a8019047a4204535877d04ba1f4c21d8a8b07c62f3407780af036615c40d7405f80d601b4020805b00be009c039803501360f9411e8035076e009c049831d234a071425e84c90576061ca218fbe80e7009c0078e8b1d1e455c748810519e9017e035806d0082016c02f8019006a025c039809ba34a420a04bd1a520e901ce01a8019006229ac8d2825d0c46421c9a6843b0c3e0d64af4926d0cae16b416a405f80da01ac02d800f1d163a3c2b586231d26065caf582a91cd50106036806b000a016c007825300be422c7838e8d01e200d4020405f80e6017a020c26525861fcc3fa879b21d2010412b826f044e53f408582af054e2922039c035001e094c8d290831e0a0994535405f801e094c7458e3504ca02dc9508e930602020420f402986b200a402f406d809e01ac02d9089001e3a540028065212101ae035806d00b6003c7c08e4f079a3e0c31181051f0901ae0cf806d00b6003c75186231d4e01ac08280b280d757a4007806d269a0d64014805f1cde00ec006833d1c72397c30f813280cf00d4035404f9fe6013c05a806700e63d9c13c8ebf012e4ee4a50407383525282033c0b5000a013c039809b211600141fd80ab04f23c1c0078e8d006a00641f28623211e009404f900900ce573a04dc005211600140d4946880e702d41fd800f009e01cc04d802501020fec00780a92bd9026e0d48073816a013c03983fb001e02a404d909920fa3a4c053909481370fec00780a901da00d43c4809b0c46219441d87fd20f101ce05a804f00e501d64448a5c80e7187c1fd800f00e60194749407380e600c405b801900e902de1fd800f01d901ce1fd800f04a602dc3118e9300e63c3205bc2531d1e01cc78440b5800a013c05a805b210102d6027805b001e421474580b5035204e483a9083200e131cac140b580b65662053c4c70125026625e945c812700d4049406b81e22f32027c0a700d6016c02481890026013a035c0a7246e016c007804900da062403581930131029e00280b700b6029c0258f7e814f003c0538ff300da02d2053c0a72552393c7c183cd1f0102de02d80b71fe60014025800f01723a8205bc0b700b63fcc00780bd0176142c40d87f903260064a39806d0576006401a878921460bcc86195b9005e08f41f284bd2c6e071205ec12f017600d40c980030f3201b48518f21031e430a05dc06d016502e60c990be816f016c05b806d0326029c86181a90c46432205bc06d014e02c475282c51d4602dc01881a908764434753926d10261bac25e80d0816f3a8c75282c51c720994568955705ba00ec114869d1cde094409c83a7283e0ccc753826d0dd630c205ac0051f063dd4a418f7e8167) (q (ReplayFast.packedGroup 6 0x24a000c00700b6000c31280011fb2003c01c8ea2800f000c015806b0c4a00040038eb700723fb2003c00300d6189400080c71cc6006402e40038002016c0078003001202646ed805b014e004c000800f013e000c004803f003a3964265947c8007041401d4001809e000c03c80510002009c001821900f1000e001800100b6029c00d80ba8007001400080270006410477980170052019c73c80350f1202f2001c001004e000c00f80a7013e004ca998010800700140008ef90196010c001806700b6029c007800a8007016c04e80a68003000c006903d0002000c006805b014e3bd402c805680030014006800300b6029c0358057000e011400040079cf6005c0338035005e4bac003400d8006003402d800f012a3a5cb0d80771eea005c788400d87f6003c00a800507f6003c00180170056591416c858900ba05b413a800d18d2085c0388be8802b000c097805c8023041401f4003802a000c1f8801100b6021a00ac04f0029007601a803700ce3ccc02140158042000c00e801502ca016c13280a70046188c74282092585008e00a801d00b6029c0099042802b000c00a802500b601ea010c005003a39fc002801d061e016c01180a68007001400e80030286029c0548021061e39fc011c04b0171008600e800301520084048801d0006050c053856d002e02b40334021803a000c0a180a70152005c03380650ada00cc9a695e9257a57ac50f881b0fb2008c73c40038042000a005c0270ada4ef40d184191c65001e003800a8053001c0294023800e00a200fc00703d5005e0038144802b001c09e4011800e0482000c0110002016c008801520cd004682a801120cd0056053849700423c04132961320da4aac1f88e87017e4b0a008d0490196400c00b80b4801b056c03c40018022000400f800d1e0100460118067002a3a1c008906c802b008c1f8906d002a01bc45280a4802b0fc400290670f6200b49374011800e0054780800520ce01f400880a6802b08f401a800520ce00541f1861f00b60f4c016c1e9014d008e033802d00663a1c7dd850b0ff241b4a4990488043001c07e4011800e049c0108fbb001a001c093808f00c60042010c61f029e3a1c0478082802f005c780801b8ada008200bc0171f7657bc220921701b1005e1dd800720da051495c862320e6485c03f80a0801b005c0069054802f001c0298e872092005c310906d007e006411e80e4802f3a1c0029067003200c40f880b4801b001c006806700a63a1c00290670036005c7dd84c9011641b200bc007000a419c3c481eb015d0036003800520ce03f40a2905503ba3eea003c017004600341db804f000e016c00780a71cf657ac01b92eb0f11005e0278023002e00ec0278023296200fc024806d02f6016c053804f007a008c00b800d000e0b140de80cd1d0d00f6011804f016a008c006804f008241b402483b7209e00f4835806d1d02006400380372349010601e8023009e05ec835403d8046005c35b804f0077004c05a4023801a125c003814b0192005c00382e9001a0edc0158625216a15bc3e896230a024a3c7bc401780f2005c0279042802f189400684970092013c059862301ba411c02d8e79017202aa006c005000e013c0118017007a017c04f904d0736013401d800c807b005c003942d016201d2011d539000d005e0278068800f01cc08c8007002e008cad2804b00a9008e02f80730232001c13f8022802f01cc02480230056005c03692170882016c799800700e6046408a80a3007a1df43c0884722120104840838b1fad010602592832121008e02780b5000e013c05d401780e60464003804f061d001e003804f016a008c003804f00e6018482181151f5a01ac3118e79208e005c0608035016d008e02d8007009e029c00995eb103a15b4007802300c201cc08a8f330082068c04b4023800e01840278073022a026c01180190736003c72c400780b601e40078073022a011c030800f0ada023403080070c4a0b0cac940478c4a3a8c7ec80398072011a003c049000e0064044406180e6020403c805b076e045408c802b2c8a003c10d83b700c24af4af8881b00720e2c72e406184363f2c74b82c300c102060278073023202cc1db81151f5e0b0c15b881d017901ce06180c500b601cc02f901280e7031402d80cf0102003c027856d00e639b40428042819f017c061c0c5200a0edc06140cd8ad60232064c01d0235031e0118125234903160278043003a001408d404380863fd2061c00520110306024800703e102fe95e87f8808b413c81e8045007e0f340588e7a817b016c05740bb800a012c82040b9803202e40028f33242e41040338441006a53a205cc0b902563fd205cc005208102de7998066816741041db903c8133008c00c8e58801b013c0068ef880b30994b0c8258807f51dc0599051016e3a0c00c805b014e001483183b720d204a41f280b90f121dec01f90f3263620ec3cd8fb70576106407a805901323bf205cc035006e019c7998ffe816702d406d80b71d0600640029063016641c48d28035006e019c7ff8f3328ed02ce34080b2816f01ac05ac05b014d02ce0099044815f57ac05340ad8032068a053c0a7015741640078e7d207e02ac1e6905a815702b4055904a815b416481f800f1cfa078482d8623020a4172055c1572c11002e130800a814f) (ReplayFast.packedGroup 1 0x201e4027800300b6029c0079401017239e2000c04f000a000c31280010096)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38069 : (runProg 6 (evenMask 217) (s38069,get4 s38069 0) p38069).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H4_R1_H2_R1.H2 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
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
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z473 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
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
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [23, 63] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2387 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2389 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2399 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4170 := (m.poolC true [13, 44] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4446 := (m.poolC true [25, 42] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 42] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 42, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [38, 41, 44] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [38, 44, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [42, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6035 := (m.poolC false [5, 9] [63] 0 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6183 := (m.poolC false [9, 18] [63] 0 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6193 := (m.poolC false [9, 33] [15] 0 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6201 := (m.poolC false [9, 36] [15] 0 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6203 := (m.poolC false [9, 36] [63] 0 0 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6207 := (m.poolC false [9, 40] [63] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6221 := (m.poolC false [9, 57] [15] 0 0 (by decide))
  have Z6222 := (m.poolC false [9, 57] [15] 1 0 (by decide))
  have Z6223 := (m.poolC false [9, 57] [63] 0 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6405 := (m.poolC false [18, 24] [15] 0 0 (by decide))
  have Z6407 := (m.poolC false [18, 24] [63] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6493 := (m.poolC false [24, 33] [15] 0 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6495 := (m.poolC false [24, 33] [63] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6508 := (m.poolC false [24, 40] [63] 0 1 (by decide))
  have Z6509 := (m.poolC false [24, 51] [15] 0 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6525 := (m.poolC false [24, 58] [15] 0 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6562 := (m.poolC false [33, 58] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6617 := (m.poolC false [36, 57] [15] 0 0 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6701 := (m.poolC false [57, 58] [15] 0 0 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 9, 24] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 10, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 33] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [9, 24, 40] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 58] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h29 h50 h51 h57 h67 h77 h82 h85 h89 h99 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u97 := (R u113 (R u99 (R u65 Z1701 65) 99) 113)
  have good : Claims4 f s38069 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3515,Z7330,(R u1 Z3 1)⟩,⟨(R u18 Z897 18),Z4686,(R u18 Z897 18),(R u18 Z897 18)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z5383,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2475 112),Z6602,(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z259,Z3763,(R Z7705 u89 89),Z259⟩,⟨(R u119 Z1192 119),Z4914,(R u119 Z1192 119),(R u119 Z1192 119)⟩,⟨(R u112 Z2058 112),(R Z5598 u29 29),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R u113 Z2930 113),(R Z6812 u116 116),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨Z380,Z4082,Z380,Z380⟩,⟨Z1406,Z5075,Z1406,Z1406⟩,⟨Z2189,(R Z5747 u29 29),Z2189,Z2189⟩,⟨(R Z3100 u116 116),Z6970,(R Z3100 u116 116),(R Z3100 u116 116)⟩⟩,⟨⟨(R Z562 u67 67),Z4358,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u96 Z1605 96),Z5225,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2342,Z6182,Z2342,Z2342⟩,⟨Z3323,(R Z7146 u116 116),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3572,(R Z7371 u116 116),(R u1 Z42 1)⟩,⟨(R u51 Z956 51),Z4745,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨(R u118 Z1953 118),Z5413,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u113 Z2556 113),Z6650,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z289,Z3863,(R Z7742 u116 116),Z289⟩,⟨(R u96 Z1232 96),Z4954,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z5624,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z2984,Z6856,Z2984,Z2984⟩⟩,⟨⟨Z471,(R Z4146 u29 29),Z471,Z471⟩,⟨(R u32 Z1432 32),Z5095,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z5819,Z2228,Z2228⟩,⟨Z3147,Z7013,Z3147,Z3147⟩⟩,⟨⟨Z613,Z4434,Z613,Z613⟩,⟨(R u96 Z1645 96),(R Z5262 u29 29),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2364 48),Z6223,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3378,Z7178,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R Z113 u35 35),Z3658,(R Z7581 u89 89),(R Z113 u35 35)⟩,⟨Z1014,Z4793,Z1014,Z1014⟩,⟨Z1977,(R Z5455 u29 29),Z1977,Z1977⟩,⟨(R u118 Z2773 118),Z6729,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨Z310,Z3881,Z7801,Z310⟩,⟨Z1314,(R Z4991 u29 29),Z1314,Z1314⟩,⟨Z2139,(R Z5658 u29 29),Z2139,Z2139⟩,⟨(R u51 Z3008 51),Z6891,(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z507,Z4214,Z507,Z507⟩,⟨(R (R (R Z1517 u77 77) u85 85) u89 89),Z5129,(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2255 48),Z5978,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u118 Z3192 118),Z7050,(R u118 Z3192 118),(R u118 Z3192 118)⟩⟩,⟨⟨Z714,Z4502,Z714,Z714⟩,⟨Z1730,Z5318,Z1730,Z1730⟩,⟨(R u48 Z2405 48),Z6418,(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3427,(R Z7241 u89 89),Z3427,Z3427⟩⟩⟩,⟨⟨⟨Z183,Z3703,(R Z7612 u116 116),Z183⟩,⟨(R u21 Z1098 21),Z4860,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z2018,Z5494,Z2018,Z2018⟩,⟨(R u119 (R (R Z2834 u115 115) u117 117) 119),Z6757,(R u119 (R (R Z2834 u115 115) u117 117) 119),(R u119 (R (R Z2834 u115 115) u117 117) 119)⟩⟩,⟨⟨Z342,Z4014,Z7852,Z342⟩,⟨Z1363,Z5019,Z1363,Z1363⟩,⟨Z2170,(R Z5727 u29 29),Z2170,Z2170⟩,⟨(R Z3047 u115 115),Z6919,(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z533 u9 9),Z4282,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1559 96),Z5159,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u13 Z2304 13),(R Z6078 u116 116),(R u13 Z2304 13),(R u13 Z2304 13)⟩,⟨(R u119 Z3252 119),Z7104,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩,⟨⟨(R Z772 u77 77),Z4578,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),Z5357,(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1817 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2436 112),(R Z6522 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3455,(R Z7272 u116 116),Z3455,Z3455⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3522,(R Z7346 u89 89),(R u65 Z22 65)⟩,⟨(R (R u18 (R Z907 u17 17) 18) u50 50),Z4702,(R (R u18 (R Z907 u17 17) 18) u50 50),(R (R u18 (R Z907 u17 17) 18) u50 50)⟩,⟨Z1906,Z5393,Z1906,Z1906⟩,⟨(R u112 Z2479 112),Z6617,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z264,Z3830,(R Z7711 u89 89),Z264⟩,⟨Z1201,Z4925,Z1201,Z1201⟩,⟨(R u112 Z2067 112),(R Z5602 u29 29),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2946,(R Z6829 u89 89),Z2946,Z2946⟩⟩,⟨⟨Z392,Z4098,Z392,Z392⟩,⟨(R Z1410 u89 89),Z5079,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R Z2210 u35 35),(R Z5751 u29 29),(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3105,(R (R Z6986 u89 89) u116 116),Z3105,Z3105⟩⟩,⟨⟨Z567,(R Z4378 u29 29),Z567,Z567⟩,⟨(R u32 Z1627 32),Z5240,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R Z2346 u77 77),Z6193,(R Z2346 u77 77),(R Z2346 u77 77)⟩,⟨Z3327,(R Z7152 u116 116),Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3616,(R Z7377 u116 116),(R u65 Z62 65)⟩,⟨(R (R Z986 u67 67) u115 115),Z4755,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,⟨Z1957,(R Z5432 u29 29),Z1957,Z1957⟩,⟨(R u51 Z2633 51),(R Z6672 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩⟩,⟨⟨Z294,Z3869,(R Z7748 u116 116),Z294⟩,⟨(R u96 Z1241 96),Z4960,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2116,Z5635,Z2116,Z2116⟩,⟨Z2991,Z6862,Z2991,Z2991⟩⟩,⟨⟨Z478,Z4162,Z478,Z478⟩,⟨(R u96 Z1446 96),(R Z5104 u29 29),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u99 Z2232 99),Z5830,(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R Z3156 u117 117),Z7020,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R u13 Z622 13),Z4450,(R u13 Z622 13),(R u13 Z622 13)⟩,⟨(R u96 Z1649 96),(R Z5266 u29 29),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2378 112),Z6242,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3388,Z7185,Z3388,Z3388⟩⟩⟩,⟨⟨⟨Z149,Z3666,(R Z7587 u89 89),Z149⟩,⟨(R (R Z1037 u82 82) u116 116),Z4809,(R (R Z1037 u82 82) u116 116),(R (R Z1037 u82 82) u116 116)⟩,⟨(R Z1999 u35 35),(R Z5462 u29 29),(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨(R u118 Z2778 118),Z6735,(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z320,Z3885,Z7815,Z320⟩,⟨(R u18 Z1321 18),(R Z5003 u29 29),(R u18 Z1321 18),(R u18 Z1321 18)⟩,⟨Z2145,Z5666,Z2145,Z2145⟩,⟨Z3018,Z6898,Z3018,Z3018⟩⟩,⟨⟨Z511,Z4234,Z511,Z511⟩,⟨(R u32 Z1531 32),(R Z5141 u29 29),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u112 Z2269 112),(R Z6006 u116 116),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3204 118),(R Z7057 u89 89),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩,⟨⟨(R Z720 u77 77),(R Z4518 u29 29),(R Z720 u77 77),(R Z720 u77 77)⟩,⟨(R (R Z1737 u33 33) u50 50),Z5331,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2409 48),Z6440,(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3434,(R Z7247 u89 89),Z3434,Z3434⟩⟩⟩,⟨⟨⟨Z187,Z3710,(R Z7620 u116 116),Z187⟩,⟨(R u118 Z1137 118),Z4864,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u119 (R u99 Z2022 99) 119),(R Z5537 u29 29),(R u119 (R u99 Z2022 99) 119),(R u119 (R u99 Z2022 99) 119)⟩,⟨Z2840,Z6766,Z2840,Z2840⟩⟩,⟨⟨(R Z349 u67 67),Z4034,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨Z1374,Z5032,Z1374,Z1374⟩,⟨Z2177,(R Z5732 u29 29),Z2177,Z2177⟩,⟨Z3052,Z6925,Z3052,Z3052⟩⟩,⟨⟨Z539,Z4302,Z539,Z539⟩,⟨(R u32 Z1577 32),Z5173,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u13 Z2310 13),Z6106,(R u13 Z2310 13),(R u13 Z2310 13)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z7120 u89 89),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z777,Z4594,Z777,Z777⟩,⟨(R Z1840 u35 35),(R Z5368 u29 29),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R u48 Z2457 48),Z6538,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3463,(R Z7280 u116 116),Z3463,Z3463⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u97 97),Z3543,(R Z7352 u89 89),(R (R (R u65 Z34 65) u67 67) u97 97)⟩,⟨Z942,Z4722,Z942,Z942⟩,⟨(R (R Z1923 u97 97) u117 117),Z5401,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨(R u112 Z2485 112),Z6626,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z272 u5 5),Z3847,(R Z7717 u89 89),(R Z272 u5 5)⟩,⟨(R u32 Z1210 32),Z4937,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2074 112),(R Z5606 u29 29),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2965,(R Z6836 u89 89),Z2965,Z2965⟩⟩,⟨⟨Z404,Z4114,Z404,Z404⟩,⟨(R u32 Z1418 32),Z5083,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨(R u99 Z2217 99),Z5770,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3132,Z6993,Z3132,Z3132⟩⟩,⟨⟨Z590,Z4398,Z590,Z590⟩,⟨(R u32 Z1633 32),Z5248,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2350 48),Z6203,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3337,(R Z7160 u116 116),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7385 u116 116),(R u65 Z68 65)⟩,⟨(R u18 Z991 18),Z4769,(R u18 Z991 18),(R u18 Z991 18)⟩,⟨(R u118 Z1962 118),Z5440,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u51 Z2637 51),Z6713,(R u51 Z2637 51),(R u51 Z2637 51)⟩⟩,⟨⟨Z298,Z3873,(R Z7756 u116 116),Z298⟩,⟨(R u96 Z1247 96),Z4979,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2128,Z5646,Z2128,Z2128⟩,⟨Z2996,Z6868,Z2996,Z2996⟩⟩,⟨⟨Z491,Z4178,Z491,Z491⟩,⟨(R u96 Z1456 96),Z5117,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2238,Z5858,Z2238,Z2238⟩,⟨(R Z3179 u54 54),Z7035,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),Z4466,(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z644 u5 5) u9 9) 13) u29 29)⟩,⟨(R u96 Z1653 96),Z5271,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2388 112),Z6266,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3395,Z7219,Z3395,Z3395⟩⟩⟩,⟨⟨⟨Z159,Z3674,Z7594,Z159⟩,⟨(R (R Z1041 u82 82) u116 116),Z4831,(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,⟨(R u119 Z2006 119),Z5475,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 (R Z2782 u117 117) 118),Z6741,(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩⟩,⟨⟨(R Z326 u5 5),Z3982,(R Z7821 u116 116),(R Z326 u5 5)⟩,⟨(R (R Z1354 u82 82) u89 89),(R Z5008 u29 29),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,⟨Z2159,(R Z5712 u29 29),Z2159,Z2159⟩,⟨Z3029,(R Z6906 u89 89),Z3029,Z3029⟩⟩,⟨⟨Z519,Z4250,Z519,Z519⟩,⟨(R u32 Z1535 32),(R Z5146 u29 29),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u112 Z2279 112),Z6034,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R Z3233 u55 55),Z7065,(R Z3233 u55 55),(R Z3233 u55 55)⟩⟩,⟨⟨(R u13 Z735 13),(R Z4534 u29 29),(R u13 Z735 13),(R u13 Z735 13)⟩,⟨(R Z1760 u97 97),Z5345,(R Z1760 u97 97),(R Z1760 u97 97)⟩,⟨(R u112 Z2428 112),(R Z6494 u89 89),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3443,Z7254,Z3443,Z3443⟩⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3721,Z7631,(R Z191 u67 67)⟩,⟨(R u21 Z1149 21),Z4885,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R u48 Z2035 48),Z5547,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R Z2865 u55 55),Z6772,(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z354,Z4050,Z354,Z354⟩,⟨Z1380,Z5043,Z1380,Z1380⟩,⟨Z2181,(R Z5736 u29 29),Z2181,Z2181⟩,⟨Z3075,Z6931,Z3075,Z3075⟩⟩,⟨⟨Z545,Z4318,Z545,Z545⟩,⟨(R u32 Z1581 32),Z5196,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u13 Z2315 13),Z6132,(R u13 Z2315 13),(R u13 Z2315 13)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7126 u89 89),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4634,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u99 Z1848 99),Z5374,(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨(R u48 Z2464 48),Z6543,(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3488,Z7291,Z3488,Z3488⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z38 1) 18),Z3559,Z7359,(R u18 (R u1 Z38 1) 18)⟩,⟨(R u51 Z946 51),Z4736,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1931,Z5406,Z1931,Z1931⟩,⟨(R u113 Z2519 113),Z6641,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z282,Z3858,(R Z7730 u89 89),Z282⟩,⟨(R u32 Z1218 32),Z4945,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2084,Z5613,Z2084,Z2084⟩,⟨(R (R Z2971 u50 50) u57 57),Z6841,(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z447 65),Z4130,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1425 32),Z5090,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u99 Z2224 99),Z5784,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3138,Z6999,Z3138,Z3138⟩⟩,⟨⟨Z595,Z4418,Z595,Z595⟩,⟨(R u32 Z1640 32),(R Z5258 u29 29),(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2360 48),(R Z6210 u116 116),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3351,Z7171,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3639,Z7396,(R u1 Z91 1)⟩,⟨(R u18 Z1001 18),Z4786,(R u18 Z1001 18),(R u18 Z1001 18)⟩,⟨Z1968,Z5447,Z1968,Z1968⟩,⟨Z2647,Z6723,Z2647,Z2647⟩⟩,⟨⟨Z306,Z3877,Z7767,Z306⟩,⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),Z4984,(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R Z2134 u97 97),(R Z5654 u29 29),(R Z2134 u97 97),(R Z2134 u97 97)⟩,⟨(R u51 Z3004 51),Z6883,(R u51 Z3004 51),(R u51 Z3004 51)⟩⟩,⟨⟨Z501,Z4198,Z501,Z501⟩,⟨(R (R (R Z1513 u77 77) u85 85) u89 89),Z5122,(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2248 48),Z5955,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3184 u54 54),Z7043,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R u13 Z678 13),Z4486,(R u13 Z678 13),(R u13 Z678 13)⟩,⟨(R u96 Z1658 96),Z5307,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨Z2401,Z6287,Z2401,Z2401⟩,⟨Z3417,Z7225,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z165,Z3684,(R Z7606 u116 116),Z165⟩,⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R Z4852 u29 29),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R u99 Z2014 99),Z5489,(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R u119 Z2821 119),Z6751,(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨Z334,Z3998,Z7832,Z334⟩,⟨(R (R Z1358 u82 82) u89 89),Z5014,(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,⟨Z2166,(R Z5720 u29 29),Z2166,Z2166⟩,⟨Z3037,(R Z6911 u116 116),Z3037,Z3037⟩⟩,⟨⟨Z529,Z4266,Z529,Z529⟩,⟨(R u96 Z1549 96),Z5151,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2286 112),(R Z6058 u89 89),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),Z7097,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩,⟨⟨(R u13 Z739 13),(R Z4550 u29 29),(R u13 Z739 13),(R u13 Z739 13)⟩,⟨(R u99 Z1796 99),(R Z5352 u29 29),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2432 112),(R Z6506 u89 89),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3449,(R Z7266 u116 116),Z3449,Z3449⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),Z3759,(R (R Z7691 u89 89) u116 116),(R u65 Z233 65)⟩,⟨Z1180,Z4908,Z1180,Z1180⟩,⟨(R u48 Z2045 48),Z5589,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u119 Z2876 119),(R Z6807 u89 89),(R u119 Z2876 119),(R u119 Z2876 119)⟩⟩,⟨⟨Z375,Z4066,Z375,Z375⟩,⟨Z1395,(R Z5062 u29 29),Z1395,Z1395⟩,⟨Z2185,(R Z5743 u29 29),Z2185,Z2185⟩,⟨Z3082,Z6964,Z3082,Z3082⟩⟩,⟨⟨Z554,Z4334,Z554,Z554⟩,⟨(R u96 Z1601 96),(R Z5211 u29 29),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2332,(R Z6148 u116 116),Z2332,Z2332⟩,⟨Z3317,(R Z7131 u116 116),Z3317,Z3317⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4662,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1870 u116 116),Z5379,(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R u48 Z2471 48),Z6558,(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3495,Z7324,Z3495,Z3495⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z3517,Z7331,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u18 Z900 18),Z4690,(R u18 Z900 18),(R u18 Z900 18)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),Z5384,(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2476 112),Z6604,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨Z261,Z3764,(R (R Z7706 u89 89) u116 116),Z261⟩,⟨(R u119 Z1193 119),Z4915,(R u119 Z1193 119),(R u119 Z1193 119)⟩,⟨(R u112 Z2061 112),(R Z5599 u29 29),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R u113 Z2933 113),Z6815,(R u113 Z2933 113),(R u113 Z2933 113)⟩⟩,⟨⟨Z383,Z4086,Z383,Z383⟩,⟨(R Z1407 u89 89),Z5076,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨Z2193,(R Z5748 u29 29),Z2193,Z2193⟩,⟨Z3101,(R Z6982 u89 89),Z3101,Z3101⟩⟩,⟨⟨(R Z563 u67 67),Z4366,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u96 Z1606 96),(R Z5236 u29 29),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R Z2343 u77 77),Z6183,(R Z2343 u77 77),(R Z2343 u77 77)⟩,⟨Z3324,Z7149,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z43 1) 18),Z3613,Z7374,(R u18 (R u1 Z43 1) 18)⟩,⟨(R Z957 u17 17),Z4749,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1954,Z5416,Z1954,Z1954⟩,⟨(R u51 (R u49 Z2577 49) 51),Z6652,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩⟩,⟨⟨Z291,Z3864,Z7745,Z291⟩,⟨(R u96 Z1235 96),Z4956,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2110,Z5625,Z2110,Z2110⟩,⟨Z2985,(R Z6857 u116 116),Z2985,Z2985⟩⟩,⟨⟨Z472,Z4150,Z472,Z472⟩,⟨(R u96 Z1440 96),Z5096,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u99 Z2229 99),Z5820,(R u99 Z2229 99),(R u99 Z2229 99)⟩,⟨(R Z3152 u117 117),Z7014,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z614,Z4438,Z614,Z614⟩,⟨(R u96 Z1646 96),(R Z5263 u29 29),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2375 112),Z6226,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3380,Z7180,Z3380,Z3380⟩⟩⟩,⟨⟨⟨Z141,Z3660,(R (R Z7582 u89 89) u116 116),Z141⟩,⟨Z1021,Z4797,Z1021,Z1021⟩,⟨Z1981,(R Z5458 u29 29),Z1981,Z1981⟩,⟨(R u118 Z2774 118),Z6730,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z317,Z3882,(R Z7805 u116 116),Z317⟩,⟨(R u18 Z1315 18),Z4992,(R u18 Z1315 18),(R u18 Z1315 18)⟩,⟨Z2141,(R Z5659 u29 29),Z2141,Z2141⟩,⟨Z3009,Z6893,Z3009,Z3009⟩⟩,⟨⟨Z508,Z4222,Z508,Z508⟩,⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z5138 u29 29),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,⟨(R u48 Z2259 48),(R Z5986 u89 89),(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u118 Z3193 118),Z7051,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩,⟨⟨Z715,Z4506,Z715,Z715⟩,⟨(R Z1734 u33 33),Z5320,(R Z1734 u33 33),(R Z1734 u33 33)⟩,⟨(R u48 Z2406 48),Z6420,(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3428,(R (R Z7242 u89 89) u116 116),Z3428,Z3428⟩⟩⟩,⟨⟨⟨Z184,Z3704,Z7615,Z184⟩,⟨(R u21 (R u18 Z1100 18) 21),Z4861,(R u21 (R u18 Z1100 18) 21),(R u21 (R u18 Z1100 18) 21)⟩,⟨(R u119 Z2019 119),Z5498,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u119 (R (R Z2835 u115 115) u117 117) 119),(R Z6758 u116 116),(R u119 (R (R Z2835 u115 115) u117 117) 119),(R u119 (R (R Z2835 u115 115) u117 117) 119)⟩⟩,⟨⟨Z346,Z4018,Z346,Z346⟩,⟨Z1370,Z5020,Z1370,Z1370⟩,⟨Z2171,(R Z5728 u29 29),Z2171,Z2171⟩,⟨(R Z3049 u115 115),(R Z6921 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z534 u9 9),Z4286,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1560 96),Z5160,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u13 Z2305 13),Z6090,(R u13 Z2305 13),(R u13 Z2305 13)⟩,⟨(R u119 Z3254 119),Z7105,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩,⟨⟨(R Z773 u77 77),Z4582,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨Z1818,Z5360,Z1818,Z1818⟩,⟨(R u112 Z2437 112),(R Z6525 u89 89),(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3456,Z7275,Z3456,Z3456⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3524,(R (R Z7347 u89 89) u116 116),(R u65 Z28 65)⟩,⟨(R (R u18 (R Z908 u17 17) 18) u50 50),Z4706,(R (R u18 (R Z908 u17 17) 18) u50 50),(R (R u18 (R Z908 u17 17) 18) u50 50)⟩,⟨(R (R Z1918 u97 97) u117 117),Z5395,(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R u112 Z2480 112),Z6618,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z267,Z3831,(R (R Z7712 u89 89) u116 116),Z267⟩,⟨(R u32 Z1203 32),(R Z4926 u29 29),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2070 112),(R Z5603 u29 29),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2958,(R Z6831 u89 89),Z2958,Z2958⟩⟩,⟨⟨Z400,Z4102,Z400,Z400⟩,⟨(R Z1412 u89 89),Z5080,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R Z2211 u35 35),Z5761,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3108,(R Z6989 u89 89),Z3108,Z3108⟩⟩,⟨⟨Z586,Z4382,Z586,Z586⟩,⟨(R u32 Z1628 32),Z5242,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R Z2347 u77 77),Z6194,(R Z2347 u77 77),(R Z2347 u77 77)⟩,⟨Z3328,Z7155,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3617,Z7380,(R u65 Z63 65)⟩,⟨(R (R Z988 u67 67) u115 115),(R Z4757 u29 29),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,⟨(R u118 Z1958 118),Z5434,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u51 Z2634 51),Z6701,(R u51 Z2634 51),(R u51 Z2634 51)⟩⟩,⟨⟨Z295,Z3870,Z7751,Z295⟩,⟨(R u96 Z1242 96),Z4961,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2121,Z5637,Z2121,Z2121⟩,⟨Z2993,(R Z6863 u116 116),Z2993,Z2993⟩⟩,⟨⟨(R Z483 u9 9),Z4166,(R Z483 u9 9),(R Z483 u9 9)⟩,⟨(R u96 Z1450 96),Z5105,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u99 Z2233 99),Z5833,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R Z3157 u117 117),(R Z7024 u116 116),(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),Z4454,(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z639 u5 5) u9 9) 13) u29 29)⟩,⟨(R u96 Z1650 96),(R Z5267 u29 29),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2385 112),(R Z6250 u89 89),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3392,Z7186,Z3392,Z3392⟩⟩⟩,⟨⟨⟨Z150,Z3668,Z7589,Z150⟩,⟨(R (R Z1038 u82 82) u116 116),Z4816,(R (R Z1038 u82 82) u116 116),(R (R Z1038 u82 82) u116 116)⟩,⟨(R Z2001 u55 55),(R Z5463 u29 29),(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u118 Z2779 118),(R Z6737 u89 89),(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R Z321 u5 5),Z3886,Z7816,(R Z321 u5 5)⟩,⟨(R u18 Z1327 18),(R Z5005 u29 29),(R u18 Z1327 18),(R u18 Z1327 18)⟩,⟨Z2146,Z5671,Z2146,Z2146⟩,⟨(R u51 Z3019 51),Z6899,(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z512,Z4238,Z512,Z512⟩,⟨(R u32 Z1532 32),(R Z5143 u29 29),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u112 Z2273 112),Z6018,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3207,Z7060,Z3207,Z3207⟩⟩,⟨⟨(R Z721 u77 77),(R Z4522 u29 29),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨Z1749,Z5340,Z1749,Z1749⟩,⟨(R u48 Z2410 48),Z6442,(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3436,Z7249,Z3436,Z3436⟩⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3715,(R Z7621 u116 116),(R Z188 u67 67)⟩,⟨(R u118 Z1141 118),Z4865,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u119 Z2023 119),(R Z5538 u29 29),(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨Z2859,(R Z6768 u89 89),Z2859,Z2859⟩⟩,⟨⟨(R Z351 u67 67),Z4038,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1375,Z5036,Z1375,Z1375⟩,⟨Z2178,(R Z5733 u29 29),Z2178,Z2178⟩,⟨Z3054,(R Z6926 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z541,Z4306,Z541,Z541⟩,⟨(R u32 Z1578 32),Z5174,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2312,Z6118,Z2312,Z2312⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7121 u89 89),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4606,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1843 u35 35),(R Z5369 u29 29),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R u48 Z2458 48),Z6540,(R u48 Z2458 48),(R u48 Z2458 48)⟩,⟨Z3464,(R Z7281 u116 116),Z3464,Z3464⟩⟩⟩⟩,⟨⟨⟨⟨Z35,Z3553,Z7354,Z35⟩,⟨(R u51 Z943 51),Z4726,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1924,Z5402,Z1924,Z1924⟩,⟨(R u112 Z2487 112),Z6628,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨Z275,Z3848,(R (R Z7720 u89 89) u116 116),Z275⟩,⟨(R u32 Z1212 32),Z4939,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2076 112),(R Z5607 u29 29),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z6837 u89 89),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z405,Z4118,Z405,Z405⟩,⟨(R u32 Z1419 32),Z5086,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z5772,Z2218,Z2218⟩,⟨Z3134,Z6994,Z3134,Z3134⟩⟩,⟨⟨Z591,Z4402,Z591,Z591⟩,⟨(R u32 Z1636 32),Z5251,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2351 48),Z6205,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3339,(R Z7161 u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3632,(R Z7386 u116 116),(R u65 Z70 65)⟩,⟨(R u18 Z992 18),(R Z4773 u29 29),(R u18 Z992 18),(R u18 Z992 18)⟩,⟨Z1963,Z5441,Z1963,Z1963⟩,⟨(R u51 Z2638 51),Z6718,(R u51 Z2638 51),(R u51 Z2638 51)⟩⟩,⟨⟨Z299,Z3874,(R Z7757 u116 116),Z299⟩,⟨(R (R (R Z1275 u9 9) u17 17) u29 29),(R Z4980 u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29),(R (R (R Z1275 u9 9) u17 17) u29 29)⟩,⟨(R Z2130 u97 97),Z5647,(R Z2130 u97 97),(R Z2130 u97 97)⟩,⟨Z2997,(R Z6871 u116 116),Z2997,Z2997⟩⟩,⟨⟨Z492,Z4182,Z492,Z492⟩,⟨(R u96 Z1457 96),Z5118,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2242,Z5869,Z2242,Z2242⟩,⟨(R Z3180 u54 54),Z7037,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z671,(R Z4470 u29 29),Z671,Z671⟩,⟨(R u96 Z1654 96),Z5273,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2389 112),(R Z6270 u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3397,Z7220,Z3397,Z3397⟩⟩⟩,⟨⟨⟨Z160,Z3675,Z7595,Z160⟩,⟨(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),Z4834,(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29),(R (R u21 (R (R Z1063 u5 5) u17 17) 21) u29 29)⟩,⟨(R u119 (R u99 Z2009 99) 119),Z5476,(R u119 (R u99 Z2009 99) 119),(R u119 (R u99 Z2009 99) 119)⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z6742 u116 116),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩⟩,⟨⟨Z328,Z3986,(R Z7822 u116 116),Z328⟩,⟨(R (R Z1355 u82 82) u89 89),(R Z5009 u29 29),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,⟨Z2161,(R Z5713 u29 29),Z2161,Z2161⟩,⟨Z3031,Z6907,Z3031,Z3031⟩⟩,⟨⟨Z520,Z4254,Z520,Z520⟩,⟨(R u96 Z1546 96),(R Z5147 u29 29),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u112 Z2280 112),Z6035,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z7066,Z3234,Z3234⟩⟩,⟨⟨(R u13 Z736 13),(R Z4538 u29 29),(R u13 Z736 13),(R u13 Z736 13)⟩,⟨(R Z1761 u97 97),Z5346,(R Z1761 u97 97),(R Z1761 u97 97)⟩,⟨(R u112 Z2429 112),(R Z6495 u89 89),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3445,Z7255,Z3445,Z3445⟩⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3753,Z7632,(R Z192 u67 67)⟩,⟨(R u21 Z1159 21),Z4899,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R u48 Z2038 48),Z5548,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z2866 u54 54),(R Z6773 u116 116),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z366,Z4054,Z366,Z366⟩,⟨Z1381,Z5052,Z1381,Z1381⟩,⟨Z2182,(R Z5738 u29 29),Z2182,Z2182⟩,⟨Z3077,(R Z6960 u89 89),Z3077,Z3077⟩⟩,⟨⟨Z548,Z4322,Z548,Z548⟩,⟨(R u32 Z1582 32),Z5198,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2326,Z6138,Z2326,Z2326⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7127 u89 89),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4650,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u99 Z1851 99),Z5375,(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨(R u48 Z2465 48),(R Z6546 u116 116),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3489,Z7292,Z3489,Z3489⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z3560,Z7360,(R u1 Z39 1)⟩,⟨Z953,Z4741,Z953,Z953⟩,⟨(R Z1948 u54 54),Z5407,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),Z6643,(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117),(R (R (R u113 (R Z2521 u97 97) 113) u115 115) u117 117)⟩⟩,⟨⟨Z283,Z3859,(R Z7731 u89 89),Z283⟩,⟨(R u32 Z1219 32),Z4946,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R (R Z2105 u9 9) u33 33),Z5616,(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨Z2973,(R Z6842 u116 116),Z2973,Z2973⟩⟩,⟨⟨(R (R Z455 u77 77) u89 89),Z4134,(R (R Z455 u77 77) u89 89),(R (R Z455 u77 77) u89 89)⟩,⟨(R u32 Z1426 32),(R Z5091 u29 29),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2225,Z5797,Z2225,Z2225⟩,⟨Z3141,Z7000,Z3141,Z3141⟩⟩,⟨⟨Z600,Z4422,Z600,Z600⟩,⟨(R u32 Z1642 32),(R Z5259 u29 29),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2361 48),(R Z6212 u116 116),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3352,Z7172,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z3641,Z7397,(R u1 Z99 1)⟩,⟨(R u18 Z1002 18),Z4789,(R u18 Z1002 18),(R u18 Z1002 18)⟩,⟨(R u118 Z1969 118),Z5448,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨Z2648,Z6724,Z2648,Z2648⟩⟩,⟨⟨Z307,Z3878,Z7768,Z307⟩,⟨Z1307,Z4985,Z1307,Z1307⟩,⟨(R Z2135 u97 97),(R Z5655 u29 29),(R Z2135 u97 97),(R Z2135 u97 97)⟩,⟨Z3005,Z6884,Z3005,Z3005⟩⟩,⟨⟨Z503,Z4202,Z503,Z503⟩,⟨(R (R Z1514 u85 85) u89 89),Z5126,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u48 Z2249 48),Z5958,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u118 Z3189 118),Z7045,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R u13 Z679 13),Z4490,(R u13 Z679 13),(R u13 Z679 13)⟩,⟨Z1712,Z5311,Z1712,Z1712⟩,⟨(R u48 Z2402 48),(R Z6405 u89 89),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3418,Z7226,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z178,Z3697,Z7609,Z178⟩,⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R Z4854 u29 29),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u29 29) u53 53)⟩,⟨(R u119 (R u99 Z2015 99) 119),Z5491,(R u119 (R u99 Z2015 99) 119),(R u119 (R u99 Z2015 99) 119)⟩,⟨(R u119 Z2822 119),(R Z6753 u89 89),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z335,Z4002,(R Z7840 u116 116),Z335⟩,⟨(R Z1359 u82 82),Z5015,(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2167,(R Z5721 u29 29),Z2167,Z2167⟩,⟨Z3041,Z6914,Z3041,Z3041⟩⟩,⟨⟨Z530,(R Z4270 u29 29),Z530,Z530⟩,⟨(R u96 Z1556 96),Z5153,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2287 112),Z6062,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3249,Z7099,Z3249,Z3249⟩⟩,⟨⟨(R u13 Z740 13),Z4558,(R u13 Z740 13),(R u13 Z740 13)⟩,⟨(R (R u99 (R Z1812 u97 97) 99) u115 115),Z5353,(R (R u99 (R Z1812 u97 97) 99) u115 115),(R (R u99 (R Z1812 u97 97) 99) u115 115)⟩,⟨(R u112 Z2433 112),(R Z6508 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3451,Z7269,Z3451,Z3451⟩⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z3760,(R Z7694 u89 89),(R (R Z244 u77 77) u85 85)⟩,⟨(R u119 Z1181 119),(R Z4910 u29 29),(R u119 Z1181 119),(R u119 Z1181 119)⟩,⟨(R u48 Z2047 48),Z5591,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R u113 Z2921 113),Z6808,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z377,Z4070,Z377,Z377⟩,⟨Z1396,Z5063,Z1396,Z1396⟩,⟨Z2186,(R Z5744 u29 29),Z2186,Z2186⟩,⟨Z3088,(R Z6965 u116 116),Z3088,Z3088⟩⟩,⟨⟨Z557,Z4342,Z557,Z557⟩,⟨(R u96 Z1602 96),Z5213,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2333,Z6158,Z2333,Z2333⟩,⟨Z3319,Z7135,Z3319,Z3319⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4666,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1871,Z5380,Z1871,Z1871⟩,⟨(R u112 Z2472 112),Z6561,(R u112 Z2472 112),(R u112 Z2472 112)⟩,⟨Z3496,Z7325,Z3496,Z3496⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3519,(R Z7343 u89 89),(R u65 Z20 65)⟩,⟨(R (R u18 (R Z905 u17 17) 18) u50 50),Z4694,(R (R u18 (R Z905 u17 17) 18) u50 50),(R (R u18 (R Z905 u17 17) 18) u50 50)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5385,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u112 Z2477 112),(R Z6606 u116 116),(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨Z262,Z3823,(R Z7709 u89 89),Z262⟩,⟨(R u119 Z1194 119),Z4921,(R u119 Z1194 119),(R u119 Z1194 119)⟩,⟨(R u112 Z2064 112),(R Z5600 u29 29),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R u113 Z2936 113),Z6816,(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z386,Z4090,Z386,Z386⟩,⟨(R Z1408 u89 89),(R Z5077 u29 29),(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨Z2205,(R Z5749 u29 29),Z2205,Z2205⟩,⟨(R Z3103 u116 116),(R Z6984 u89 89),(R Z3103 u116 116),(R Z3103 u116 116)⟩⟩,⟨⟨(R Z564 u67 67),Z4370,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1607 96),Z5237,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R Z2344 u77 77),Z6184,(R Z2344 u77 77),(R Z2344 u77 77)⟩,⟨Z3325,Z7150,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3614,Z7375,(R u1 Z44 1)⟩,⟨Z967,Z4751,Z967,Z967⟩,⟨Z1955,Z5423,Z1955,Z1955⟩,⟨(R u51 (R u49 Z2579 49) 51),(R Z6662 u116 116),(R u51 (R u49 Z2579 49) 51),(R u51 (R u49 Z2579 49) 51)⟩⟩,⟨⟨Z292,Z3866,Z7746,Z292⟩,⟨(R u96 Z1236 96),Z4957,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2112,Z5632,Z2112,Z2112⟩,⟨Z2986,Z6860,Z2986,Z2986⟩⟩,⟨⟨Z473,Z4154,Z473,Z473⟩,⟨(R u96 Z1444 96),Z5097,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u99 Z2230 99),Z5821,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R Z3153 u117 117),(R Z7016 u116 116),(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨Z616,Z4442,Z616,Z616⟩,⟨(R u96 Z1647 96),(R Z5264 u29 29),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2376 112),Z6227,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3384,Z7181,Z3384,Z3384⟩⟩⟩,⟨⟨⟨Z146,Z3661,(R Z7585 u89 89),Z146⟩,⟨Z1023,(R Z4802 u29 29),Z1023,Z1023⟩,⟨Z1992,(R Z5459 u29 29),Z1992,Z1992⟩,⟨(R u118 Z2775 118),Z6731,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z318,Z3883,(R Z7806 u116 116),Z318⟩,⟨(R u18 Z1316 18),Z4996,(R u18 Z1316 18),(R u18 Z1316 18)⟩,⟨Z2142,(R Z5660 u29 29),Z2142,Z2142⟩,⟨(R u51 Z3016 51),Z6894,(R u51 Z3016 51),(R u51 Z3016 51)⟩⟩,⟨⟨Z509,Z4226,Z509,Z509⟩,⟨Z1519,(R Z5139 u29 29),Z1519,Z1519⟩,⟨(R u48 Z2260 48),Z5990,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u118 Z3201 118),Z7052,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨Z716,Z4510,Z716,Z716⟩,⟨(R (R Z1735 u33 33) u50 50),Z5321,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2407 48),Z6422,(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3432,(R Z7245 u89 89),Z3432,Z3432⟩⟩⟩,⟨⟨⟨Z185,Z3706,Z7616,Z185⟩,⟨(R u21 (R u18 Z1101 18) 21),Z4862,(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,⟨(R u119 (R u99 Z2020 99) 119),Z5506,(R u119 (R u99 Z2020 99) 119),(R u119 (R u99 Z2020 99) 119)⟩,⟨(R u119 (R (R Z2836 u115 115) u117 117) 119),Z6761,(R u119 (R (R Z2836 u115 115) u117 117) 119),(R u119 (R (R Z2836 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z347 u67 67),Z4022,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨Z1371,Z5029,Z1371,Z1371⟩,⟨Z2172,(R Z5729 u29 29),Z2172,Z2172⟩,⟨(R Z3050 u115 115),Z6922,(R Z3050 u115 115),(R Z3050 u115 115)⟩⟩,⟨⟨(R Z536 u9 9),Z4294,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1561 96),Z5164,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2307,Z6094,Z2307,Z2307⟩,⟨(R u119 Z3255 119),Z7106,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩,⟨⟨(R Z774 u77 77),Z4586,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1834,(R Z5363 u29 29),Z1834,Z1834⟩,⟨Z2453,(R Z6526 u89 89),Z2453,Z2453⟩,⟨Z3460,Z7276,Z3460,Z3460⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3525,(R Z7350 u89 89),(R u65 Z29 65)⟩,⟨Z936,Z4710,Z936,Z936⟩,⟨(R (R Z1920 u97 97) u117 117),Z5397,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨(R u112 Z2481 112),Z6620,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨(R Z269 u5 5),Z3832,(R Z7715 u89 89),(R Z269 u5 5)⟩,⟨(R u32 Z1206 32),Z4927,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u112 Z2071 112),(R Z5604 u29 29),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2959,(R Z6832 u89 89),Z2959,Z2959⟩⟩,⟨⟨Z401,Z4106,Z401,Z401⟩,⟨Z1413,Z5081,Z1413,Z1413⟩,⟨Z2212,Z5764,Z2212,Z2212⟩,⟨(R (R (R Z3130 u29 29) u53 53) u57 57),(R Z6990 u89 89),(R (R (R Z3130 u29 29) u53 53) u57 57),(R (R (R Z3130 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z587,Z4390,Z587,Z587⟩,⟨(R u32 Z1629 32),Z5244,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2348,Z6201,Z2348,Z2348⟩,⟨Z3333,Z7156,Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3618,Z7381,(R u65 Z65 65)⟩,⟨Z989,Z4758,Z989,Z989⟩,⟨Z1959,Z5436,Z1959,Z1959⟩,⟨(R u51 Z2635 51),Z6708,(R u51 Z2635 51),(R u51 Z2635 51)⟩⟩,⟨⟨Z296,Z3871,Z7752,Z296⟩,⟨(R u96 Z1244 96),Z4965,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨Z2122,Z5642,Z2122,Z2122⟩,⟨Z2994,Z6866,Z2994,Z2994⟩⟩,⟨⟨(R Z484 u9 9),Z4170,(R Z484 u9 9),(R Z484 u9 9)⟩,⟨(R u96 Z1451 96),Z5115,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2234,Z5839,Z2234,Z2234⟩,⟨Z3158,(R Z7025 u116 116),Z3158,Z3158⟩⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),Z4458,(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,⟨(R u96 Z1651 96),Z5269,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2386 112),Z6254,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3393,(R Z7216 u89 89),Z3393,Z3393⟩⟩⟩,⟨⟨⟨Z152,Z3670,Z7590,Z152⟩,⟨(R (R Z1039 u82 82) u116 116),(R Z4827 u29 29),(R (R Z1039 u82 82) u116 116),(R (R Z1039 u82 82) u116 116)⟩,⟨(R (R Z2002 u35 35) u55 55),Z5472,(R (R Z2002 u35 35) u55 55),(R (R Z2002 u35 35) u55 55)⟩,⟨(R u118 Z2780 118),Z6738,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R Z322 u5 5),Z3974,Z7817,(R Z322 u5 5)⟩,⟨Z1330,(R Z5006 u29 29),Z1330,Z1330⟩,⟨Z2156,Z5673,Z2156,Z2156⟩,⟨Z3026,Z6901,Z3026,Z3026⟩⟩,⟨⟨Z517,Z4242,Z517,Z517⟩,⟨(R u32 Z1533 32),(R Z5144 u29 29),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u112 Z2274 112),Z6022,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3211,Z7061,Z3211,Z3211⟩⟩,⟨⟨Z723,(R Z4526 u29 29),Z723,Z723⟩,⟨Z1755,Z5342,Z1755,Z1755⟩,⟨(R u48 Z2411 48),Z6446,(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3437,Z7250,Z3437,Z3437⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3716,(R Z7622 u116 116),(R Z189 u67 67)⟩,⟨(R (R Z1142 u82 82) u85 85),Z4867,(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,⟨Z2030,Z5543,Z2030,Z2030⟩,⟨(R (R Z2862 u54 54) u55 55),Z6769,(R (R Z2862 u54 54) u55 55),(R (R Z2862 u54 54) u55 55)⟩⟩,⟨⟨(R Z352 u67 67),Z4042,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1376,Z5038,Z1376,Z1376⟩,⟨Z2179,(R Z5734 u29 29),Z2179,Z2179⟩,⟨Z3055,Z6929,Z3055,Z3055⟩⟩,⟨⟨Z542,Z4310,Z542,Z542⟩,⟨(R u32 Z1579 32),Z5179,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u13 Z2313 13),(R Z6126 u89 89),(R u13 Z2313 13),(R u13 Z2313 13)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R Z7122 u89 89) u116 116),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4610,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u99 Z1845 99),(R Z5371 u29 29),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨(R u48 Z2461 48),Z6541,(R u48 Z2461 48),(R u48 Z2461 48)⟩,⟨Z3465,(R Z7282 u116 116),Z3465,Z3465⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z3555,Z7355,(R u1 Z36 1)⟩,⟨Z944,Z4730,Z944,Z944⟩,⟨Z1925,Z5403,Z1925,Z1925⟩,⟨(R u113 Z2508 113),(R Z6630 u116 116),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z277,Z3849,(R (R Z7721 u89 89) u116 116),Z277⟩,⟨(R u32 Z1215 32),Z4940,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2079,Z5610,Z2079,Z2079⟩,⟨(R (R Z2968 u50 50) u57 57),(R Z6838 u89 89),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z434 65),Z4122,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u32 Z1420 32),Z5087,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2219,Z5775,Z2219,Z2219⟩,⟨Z3135,(R Z6995 u116 116),Z3135,Z3135⟩⟩,⟨⟨Z593,Z4410,Z593,Z593⟩,⟨(R u32 Z1638 32),Z5253,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2352 48),Z6206,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3340,(R Z7162 u116 116),Z3340,Z3340⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3635,(R Z7387 u116 116),(R u1 Z89 1)⟩,⟨(R u18 Z993 18),Z4774,(R u18 Z993 18),(R u18 Z993 18)⟩,⟨(R u118 Z1966 118),Z5442,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2645,(R Z6720 u89 89),Z2645,Z2645⟩⟩,⟨⟨Z300,Z3875,(R Z7758 u116 116),Z300⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z4981,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R Z2131 u97 97),Z5650,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨Z2998,(R Z6872 u116 116),Z2998,Z2998⟩⟩,⟨⟨Z497,Z4190,Z497,Z497⟩,⟨(R u96 Z1458 96),Z5120,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2243 48),Z5887,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3181,Z7040,Z3181,Z3181⟩⟩,⟨⟨(R u13 Z676 13),Z4474,(R u13 Z676 13),(R u13 Z676 13)⟩,⟨(R u96 Z1655 96),Z5274,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2390 112),(R Z6272 u116 116),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3399,(R Z7221 u116 116),Z3399,Z3399⟩⟩⟩,⟨⟨⟨Z161,Z3680,Z7596,Z161⟩,⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),Z4839,(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,⟨(R u99 Z2010 99),Z5480,(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6745,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z329,Z3990,Z7830,Z329⟩,⟨(R Z1356 u89 89),(R Z5011 u29 29),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2162,(R Z5718 u29 29),Z2162,Z2162⟩,⟨Z3032,Z6909,Z3032,Z3032⟩⟩,⟨⟨Z521,Z4258,Z521,Z521⟩,⟨(R u96 Z1547 96),Z5149,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u112 Z2281 112),Z6038,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),Z7067,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩,⟨⟨(R u13 Z737 13),(R Z4542 u29 29),(R u13 Z737 13),(R u13 Z737 13)⟩,⟨(R Z1762 u97 97),Z5347,(R Z1762 u97 97),(R Z1762 u97 97)⟩,⟨(R u112 Z2430 112),(R Z6502 u89 89),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3446,Z7256,Z3446,Z3446⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3756,(R Z7689 u89 89),(R u65 Z221 65)⟩,⟨(R u21 Z1160 21),Z4905,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R u48 Z2039 48),Z5582,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R u119 (R u118 Z2869 118) 119),Z6777,(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z372,Z4058,Z372,Z372⟩,⟨Z1385,Z5058,Z1385,Z1385⟩,⟨Z2183,(R Z5739 u29 29),Z2183,Z2183⟩,⟨Z3078,Z6961,Z3078,Z3078⟩⟩,⟨⟨Z550,(R Z4326 u29 29),Z550,Z550⟩,⟨(R u96 Z1599 96),Z5202,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2327,Z6142,Z2327,Z2327⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7129,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4654,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u99 Z1853 99),Z5376,(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨(R u48 Z2466 48),(R Z6548 u116 116),(R u48 Z2466 48),(R u48 Z2466 48)⟩,⟨Z3491,(R Z7321 u89 89),Z3491,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z3561,Z7361,(R u1 Z40 1)⟩,⟨(R u51 Z954 51),Z4743,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨(R Z1950 u54 54),Z5411,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R u113 Z2553 113) 118),Z6646,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z287,Z3860,(R Z7732 u89 89),Z287⟩,⟨(R u32 Z1221 32),Z4951,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),Z5618,(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z2982,Z6846,Z2982,Z2982⟩⟩,⟨⟨Z459,Z4138,Z459,Z459⟩,⟨(R u32 Z1430 32),Z5092,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u99 Z2226 99),Z5801,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3143,Z7009,Z3143,Z3143⟩⟩,⟨⟨Z605,(R Z4426 u29 29),Z605,Z605⟩,⟨(R u96 Z1643 96),(R Z5260 u29 29),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2362 48),Z6221,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3372,Z7175,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3654,(R Z7578 u89 89),(R u1 Z100 1)⟩,⟨(R u18 Z1005 18),Z4790,(R u18 Z1005 18),(R u18 Z1005 18)⟩,⟨(R u118 Z1970 118),Z5449,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u118 Z2771 118),(R Z6725 u116 116),(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z308,Z3879,(R Z7797 u116 116),Z308⟩,⟨(R u18 Z1309 18),Z4986,(R u18 Z1309 18),(R u18 Z1309 18)⟩,⟨Z2136,(R Z5656 u29 29),Z2136,Z2136⟩,⟨Z3006,Z6888,Z3006,Z3006⟩⟩,⟨⟨Z504,Z4206,Z504,Z504⟩,⟨(R (R Z1515 u77 77) u89 89),(R Z5127 u29 29),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,⟨(R u48 Z2253 48),Z5962,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3190,Z7046,Z3190,Z3190⟩⟩,⟨⟨(R u13 Z680 13),Z4494,(R u13 Z680 13),(R u13 Z680 13)⟩,⟨Z1723,Z5314,Z1723,Z1723⟩,⟨(R u48 Z2403 48),(R Z6407 u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3420,(R Z7238 u89 89),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z179,Z3699,Z7610,Z179⟩,⟨Z1095,(R Z4855 u29 29),Z1095,Z1095⟩,⟨(R u99 Z2016 99),Z5492,(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u119 Z2823 119),Z6754,(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨Z336,(R Z4006 u29 29),(R Z7841 u116 116),Z336⟩,⟨Z1360,Z5016,Z1360,Z1360⟩,⟨Z2168,(R Z5724 u29 29),Z2168,Z2168⟩,⟨Z3044,Z6915,Z3044,Z3044⟩⟩,⟨⟨Z531,Z4274,Z531,Z531⟩,⟨(R u96 Z1557 96),Z5155,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2295,Z6070,Z2295,Z2295⟩,⟨Z3250,Z7100,Z3250,Z3250⟩⟩,⟨⟨Z749,Z4570,Z749,Z749⟩,⟨(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),Z5354,(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1814 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2434 112),(R (R Z6509 u89 89) u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3452,Z7270,Z3452,Z3452⟩⟩⟩,⟨⟨⟨Z247,Z3761,(R Z7695 u89 89),Z247⟩,⟨(R u119 Z1184 119),Z4911,(R u119 Z1184 119),(R u119 Z1184 119)⟩,⟨(R u48 Z2048 48),Z5592,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R u113 Z2924 113),Z6810,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z378,Z4074,Z378,Z378⟩,⟨Z1403,Z5064,Z1403,Z1403⟩,⟨Z2187,(R Z5745 u29 29),Z2187,Z2187⟩,⟨Z3094,Z6968,Z3094,Z3094⟩⟩,⟨⟨(R Z559 u67 67),Z4346,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u96 Z1603 96),Z5214,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2335,Z6162,Z2335,Z2335⟩,⟨Z3321,Z7136,Z3321,Z3321⟩⟩,⟨⟨(R u18 Z894 18),Z4674,(R u18 Z894 18),(R u18 Z894 18)⟩,⟨Z1873,Z5381,Z1873,Z1873⟩,⟨(R u112 Z2473 112),Z6562,(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3498,(R Z7326 u116 116),Z3498,Z3498⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3521,(R Z7345 u89 89),(R u65 Z21 65)⟩,⟨(R (R u18 (R Z906 u17 17) 18) u50 50),Z4698,(R (R u18 (R Z906 u17 17) 18) u50 50),(R (R u18 (R Z906 u17 17) 18) u50 50)⟩,⟨Z1899,Z5389,Z1899,Z1899⟩,⟨(R u112 Z2478 112),(R Z6608 u116 116),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨Z263,Z3829,(R Z7710 u89 89),Z263⟩,⟨(R Z1195 u85 85),Z4924,(R Z1195 u85 85),(R Z1195 u85 85)⟩,⟨(R u112 Z2065 112),(R Z5601 u29 29),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z2942 u89 89),Z6817,(R Z2942 u89 89),(R Z2942 u89 89)⟩⟩,⟨⟨Z389,Z4094,Z389,Z389⟩,⟨(R Z1409 u89 89),Z5078,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨Z2208,(R Z5750 u29 29),Z2208,Z2208⟩,⟨(R Z3104 u116 116),(R Z6985 u89 89),(R Z3104 u116 116),(R Z3104 u116 116)⟩⟩,⟨⟨Z565,Z4374,Z565,Z565⟩,⟨(R u96 Z1608 96),Z5238,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R Z2345 u77 77),(R Z6190 u89 89),(R Z2345 u77 77),(R Z2345 u77 77)⟩,⟨Z3326,Z7151,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u18 (R u1 Z45 1) 18),Z3615,Z7376,(R u18 (R u1 Z45 1) 18)⟩,⟨(R (R Z985 u67 67) u115 115),Z4752,(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,⟨(R u118 Z1956 118),Z5431,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u51 (R u49 Z2590 49) 51),(R Z6664 u116 116),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩⟩,⟨⟨Z293,Z3868,Z7747,Z293⟩,⟨(R u96 Z1238 96),Z4959,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2113,Z5633,Z2113,Z2113⟩,⟨Z2988,Z6861,Z2988,Z2988⟩⟩,⟨⟨Z475,Z4158,Z475,Z475⟩,⟨(R u96 Z1445 96),Z5101,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,Z5829,Z2231,Z2231⟩,⟨(R Z3155 u117 117),Z7019,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨Z617,Z4446,Z617,Z617⟩,⟨(R u96 Z1648 96),(R Z5265 u29 29),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2377 112),Z6230,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3385,(R Z7182 u116 116),Z3385,Z3385⟩⟩⟩,⟨⟨⟨Z147,Z3665,(R Z7586 u89 89),Z147⟩,⟨(R Z1036 u82 82),Z4807,(R Z1036 u82 82),(R Z1036 u82 82)⟩,⟨(R (R Z1998 u35 35) u55 55),(R Z5460 u29 29),(R (R Z1998 u35 35) u55 55),(R (R Z1998 u35 35) u55 55)⟩,⟨(R u118 Z2776 118),Z6732,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z319,Z3884,(R Z7807 u116 116),Z319⟩,⟨Z1317,(R Z5002 u29 29),Z1317,Z1317⟩,⟨Z2144,(R Z5661 u29 29),Z2144,Z2144⟩,⟨(R u51 Z3017 51),(R Z6895 u116 116),(R u51 Z3017 51),(R u51 Z3017 51)⟩⟩,⟨⟨Z510,Z4230,Z510,Z510⟩,⟨(R u32 Z1530 32),(R Z5140 u29 29),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2261 48),Z5998,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u118 Z3202 118),Z7055,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩,⟨⟨(R Z719 u77 77),(R Z4514 u29 29),(R Z719 u77 77),(R Z719 u77 77)⟩,⟨(R (R Z1736 u33 33) u50 50),Z5326,(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2408 48),(R Z6426 u116 116),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3433,(R Z7246 u89 89),Z3433,Z3433⟩⟩⟩,⟨⟨⟨Z186,Z3708,Z7617,Z186⟩,⟨(R u18 Z1107 18),Z4863,(R u18 Z1107 18),(R u18 Z1107 18)⟩,⟨(R u99 Z2021 99),Z5511,(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u119 (R (R Z2839 u115 115) u117 117) 119),Z6762,(R u119 (R (R Z2839 u115 115) u117 117) 119),(R u119 (R (R Z2839 u115 115) u117 117) 119)⟩⟩,⟨⟨(R Z348 u67 67),Z4030,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1373,Z5030,Z1373,Z1373⟩,⟨Z2176,(R Z5730 u29 29),Z2176,Z2176⟩,⟨(R Z3051 u115 115),Z6924,(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z538 u9 9),Z4298,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1572,Z5168,Z1572,Z1572⟩,⟨(R u13 Z2308 13),Z6102,(R u13 Z2308 13),(R u13 Z2308 13)⟩,⟨Z3260,(R Z7118 u89 89),Z3260,Z3260⟩⟩,⟨⟨Z775,Z4590,Z775,Z775⟩,⟨Z1837,(R Z5367 u29 29),Z1837,Z1837⟩,⟨(R u48 Z2456 48),(R Z6532 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,⟨Z3462,Z7277,Z3462,Z3462⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3540,(R Z7351 u89 89),(R u65 Z31 65)⟩,⟨Z941,Z4714,Z941,Z941⟩,⟨(R (R Z1922 u97 97) u117 117),Z5398,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨(R u112 Z2483 112),Z6624,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨(R Z270 u5 5),Z3842,(R Z7716 u89 89),(R Z270 u5 5)⟩,⟨(R u32 Z1209 32),Z4931,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2073 112),(R Z5605 u29 29),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2962,(R (R Z6833 u89 89) u116 116),Z2962,Z2962⟩⟩,⟨⟨Z403,Z4110,Z403,Z403⟩,⟨(R u32 Z1414 32),Z5082,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2214 u35 35),Z5768,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R (R (R Z3131 u29 29) u53 53) u57 57),(R Z6991 u89 89),(R (R (R Z3131 u29 29) u53 53) u57 57),(R (R (R Z3131 u29 29) u53 53) u57 57)⟩⟩,⟨⟨Z588,Z4394,Z588,Z588⟩,⟨(R u32 Z1632 32),(R Z5247 u29 29),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2349 48),Z6202,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3335,Z7157,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3619,Z7382,(R u65 Z66 65)⟩,⟨(R u18 Z990 18),Z4761,(R u18 Z990 18),(R u18 Z990 18)⟩,⟨(R u118 Z1960 118),Z5437,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u51 Z2636 51),Z6712,(R u51 Z2636 51),(R u51 Z2636 51)⟩⟩,⟨⟨Z297,Z3872,Z7753,Z297⟩,⟨(R u96 Z1245 96),Z4969,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2125,Z5644,Z2125,Z2125⟩,⟨Z2995,Z6867,Z2995,Z2995⟩⟩,⟨⟨Z489,Z4174,Z489,Z489⟩,⟨(R u96 Z1452 96),(R Z5116 u29 29),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u99 Z2235 99),Z5848,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨Z3165,Z7034,Z3165,Z3165⟩⟩,⟨⟨(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),Z4462,(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29),(R (R u13 (R (R Z643 u5 5) u9 9) 13) u29 29)⟩,⟨(R u96 Z1652 96),Z5270,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2387 112),Z6262,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3394,Z7217,Z3394,Z3394⟩⟩⟩,⟨⟨⟨Z158,Z3672,(R Z7591 u116 116),Z158⟩,⟨(R Z1040 u116 116),Z4828,(R Z1040 u116 116),(R Z1040 u116 116)⟩,⟨(R u99 Z2004 99),Z5474,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R u118 (R Z2781 u117 117) 118),Z6740,(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩⟩,⟨⟨(R Z323 u5 5),Z3978,(R Z7820 u116 116),(R Z323 u5 5)⟩,⟨Z1352,(R Z5007 u29 29),Z1352,Z1352⟩,⟨Z2158,(R Z5711 u29 29),Z2158,Z2158⟩,⟨Z3028,Z6904,Z3028,Z3028⟩⟩,⟨⟨Z518,Z4246,Z518,Z518⟩,⟨(R u32 Z1534 32),(R Z5145 u29 29),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u112 Z2275 112),Z6030,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3224,(R Z7062 u116 116),Z3224,Z3224⟩⟩,⟨⟨Z724,(R Z4530 u29 29),Z724,Z724⟩,⟨(R Z1759 u97 97),Z5343,(R Z1759 u97 97),(R Z1759 u97 97)⟩,⟨Z2427,(R Z6493 u89 89),Z2427,Z2427⟩,⟨Z3439,(R Z7251 u116 116),Z3439,Z3439⟩⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3719,Z7630,(R Z190 u67 67)⟩,⟨Z1148,Z4884,Z1148,Z1148⟩,⟨(R u48 Z2032 48),Z5544,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R (R Z2864 u54 54) u55 55),Z6771,(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z353,Z4046,Z353,Z353⟩,⟨Z1379,Z5040,Z1379,Z1379⟩,⟨Z2180,(R Z5735 u29 29),Z2180,Z2180⟩,⟨Z3056,Z6930,Z3056,Z3056⟩⟩,⟨⟨Z544,Z4314,Z544,Z544⟩,⟨(R u32 Z1580 32),Z5188,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u13 Z2314 13),Z6130,(R u13 Z2314 13),(R u13 Z2314 13)⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7125 u89 89),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4614,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u99 Z1846 99),(R Z5372 u29 29),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨(R u48 Z2462 48),Z6542,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3467,Z7290,Z3467,Z3467⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z3557,(R Z7356 u116 116),(R u1 Z37 1)⟩,⟨(R u51 Z945 51),Z4733,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1929,Z5404,Z1929,Z1929⟩,⟨(R u113 Z2510 113),(R Z6632 u116 116),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z281,Z3854,(R (R Z7722 u89 89) u116 116),Z281⟩,⟨(R u32 Z1216 32),Z4942,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2083,Z5611,Z2083,Z2083⟩,⟨(R (R Z2970 u50 50) u57 57),Z6840,(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R u65 Z441 65),Z4126,(R u65 Z441 65),(R u65 Z441 65)⟩,⟨(R u32 Z1424 32),Z5089,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨(R u99 Z2223 99),Z5777,(R u99 Z2223 99),(R u99 Z2223 99)⟩,⟨Z3137,Z6998,Z3137,Z3137⟩⟩,⟨⟨Z594,Z4414,Z594,Z594⟩,⟨(R u32 Z1639 32),Z5255,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2359 48),Z6207,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3343,Z7170,Z3343,Z3343⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3637,Z7395,(R u1 Z90 1)⟩,⟨Z999,Z4775,Z999,Z999⟩,⟨(R u118 Z1967 118),Z5445,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2646,Z6721,Z2646,Z2646⟩⟩,⟨⟨Z305,Z3876,Z7766,Z305⟩,⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),Z4982,(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,⟨(R Z2133 u97 97),(R Z5653 u29 29),(R Z2133 u97 97),(R Z2133 u97 97)⟩,⟨Z2999,(R Z6873 u116 116),Z2999,Z2999⟩⟩,⟨⟨Z498,Z4194,Z498,Z498⟩,⟨Z1463,Z5121,Z1463,Z1463⟩,⟨(R u48 Z2247 48),Z5954,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3182 u54 54),(R Z7042 u89 89),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R u13 Z677 13),Z4478,(R u13 Z677 13),(R u13 Z677 13)⟩,⟨(R u96 Z1656 96),Z5293,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨Z2399,Z6282,Z2399,Z2399⟩,⟨Z3412,Z7224,Z3412,Z3412⟩⟩⟩,⟨⟨⟨Z164,Z3682,Z7605,Z164⟩,⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z4849 u29 29),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R u119 Z2013 119),Z5488,(R u119 Z2013 119),(R u119 Z2013 119)⟩,⟨(R u118 (R Z2785 u117 117) 118),Z6746,(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩⟩,⟨⟨Z330,Z3994,Z7831,Z330⟩,⟨(R (R Z1357 u82 82) u89 89),Z5013,(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,⟨Z2164,(R Z5719 u29 29),Z2164,Z2164⟩,⟨Z3035,Z6910,Z3035,Z3035⟩⟩,⟨⟨Z522,Z4262,Z522,Z522⟩,⟨(R u96 Z1548 96),Z5150,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2285 112),Z6050,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),(R Z7096 u89 89),(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩,⟨⟨(R u13 Z738 13),(R Z4546 u29 29),(R u13 Z738 13),(R u13 Z738 13)⟩,⟨(R Z1763 u97 97),Z5351,(R Z1763 u97 97),(R Z1763 u97 97)⟩,⟨(R u112 Z2431 112),(R Z6504 u89 89),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3447,Z7265,Z3447,Z3447⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),Z3758,(R Z7690 u89 89),(R u65 Z227 65)⟩,⟨(R Z1173 u55 55),Z4906,(R Z1173 u55 55),(R Z1173 u55 55)⟩,⟨(R u48 Z2041 48),(R Z5587 u29 29),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u119 (R u118 Z2870 118) 119),Z6778,(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z374,Z4062,Z374,Z374⟩,⟨Z1394,Z5061,Z1394,Z1394⟩,⟨Z2184,(R Z5740 u29 29),Z2184,Z2184⟩,⟨Z3081,Z6963,Z3081,Z3081⟩⟩,⟨⟨Z551,Z4330,Z551,Z551⟩,⟨(R u96 Z1600 96),Z5208,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2329,(R Z6146 u116 116),Z2329,Z2329⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7130,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4658,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1859,Z5378,Z1859,Z1859⟩,⟨(R u48 Z2469 48),Z6557,(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3493,Z7322,Z3493,Z3493⟩⟩⟩⟩,⟨⟨⟨⟨(R u18 (R u1 Z41 1) 18),Z3564,Z7370,(R u18 (R u1 Z41 1) 18)⟩,⟨(R u51 Z955 51),Z4744,(R u51 Z955 51),(R u51 Z955 51)⟩,⟨Z1951,Z5412,Z1951,Z1951⟩,⟨(R u118 (R u113 Z2554 113) 118),Z6648,(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z288,Z3861,Z7741,Z288⟩,⟨(R u96 Z1229 96),Z4953,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),Z5619,(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z2983,Z6847,Z2983,Z2983⟩⟩,⟨⟨Z470,Z4142,Z470,Z470⟩,⟨(R u32 Z1431 32),Z5093,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z5818,Z2227,Z2227⟩,⟨Z3144,(R Z7010 u116 116),Z3144,Z3144⟩⟩,⟨⟨Z606,Z4430,Z606,Z606⟩,⟨(R u96 Z1644 96),(R Z5261 u29 29),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2363 48),Z6222,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3375,(R Z7177 u89 89),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3656,(R Z7580 u89 89),(R u1 Z102 1)⟩,⟨Z1008,Z4791,Z1008,Z1008⟩,⟨Z1972,(R Z5454 u29 29),Z1972,Z1972⟩,⟨(R u118 Z2772 118),Z6728,(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨Z309,Z3880,Z7800,Z309⟩,⟨(R u18 Z1312 18),Z4990,(R u18 Z1312 18),(R u18 Z1312 18)⟩,⟨Z2138,(R Z5657 u29 29),Z2138,Z2138⟩,⟨(R u51 Z3007 51),(R Z6890 u89 89),(R u51 Z3007 51),(R u51 Z3007 51)⟩⟩,⟨⟨Z506,(R Z4210 u29 29),Z506,Z506⟩,⟨(R (R Z1516 u77 77) u85 85),Z5128,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u48 Z2254 48),Z5966,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3191,(R Z7047 u116 116),Z3191,Z3191⟩⟩,⟨⟨Z697,Z4498,Z697,Z697⟩,⟨Z1727,Z5315,Z1727,Z1727⟩,⟨(R u48 Z2404 48),Z6410,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3424,(R Z7240 u89 89),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z182,Z3701,Z7611,Z182⟩,⟨(R u21 (R u18 Z1096 18) 21),(R Z4856 u29 29),(R u21 (R u18 Z1096 18) 21),(R u21 (R u18 Z1096 18) 21)⟩,⟨(R u119 Z2017 119),Z5493,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u119 Z2833 119),Z6756,(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z341,Z4010,(R Z7842 u116 116),Z341⟩,⟨Z1362,Z5017,Z1362,Z1362⟩,⟨Z2169,(R Z5725 u29 29),Z2169,Z2169⟩,⟨(R Z3046 u115 115),Z6916,(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨Z532,Z4278,Z532,Z532⟩,⟨(R u96 Z1558 96),Z5158,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u13 Z2302 13),Z6074,(R u13 Z2302 13),(R u13 Z2302 13)⟩,⟨(R u119 Z3251 119),(R Z7101 u116 116),(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩,⟨⟨(R Z771 u77 77),Z4574,(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),Z5356,(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115),(R (R u99 (R (R Z1815 u67 67) u97 97) 99) u115 115)⟩,⟨(R u112 Z2435 112),(R (R Z6510 u89 89) u116 116),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3454,Z7271,Z3454,Z3454⟩⟩⟩,⟨⟨⟨Z258,Z3762,(R Z7696 u89 89),Z258⟩,⟨Z1191,Z4912,Z1191,Z1191⟩,⟨(R u48 Z2050 48),Z5597,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R u113 Z2927 113),Z6811,(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨Z379,(R Z4078 u29 29),Z379,Z379⟩,⟨Z1404,Z5073,Z1404,Z1404⟩,⟨Z2188,(R Z5746 u29 29),Z2188,Z2188⟩,⟨(R Z3099 u116 116),Z6969,(R Z3099 u116 116),(R Z3099 u116 116)⟩⟩,⟨⟨(R Z560 u67 67),Z4354,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u96 Z1604 96),(R Z5224 u29 29),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2338,Z6170,Z2338,Z2338⟩,⟨Z3322,Z7145,Z3322,Z3322⟩⟩,⟨⟨(R u18 Z895 18),Z4682,(R u18 Z895 18),(R u18 Z895 18)⟩,⟨(R (R Z1893 u5 5) u33 33),Z5382,(R (R Z1893 u5 5) u33 33),(R (R Z1893 u5 5) u33 33)⟩,⟨(R u112 Z2474 112),Z6566,(R u112 Z2474 112),(R u112 Z2474 112)⟩,⟨Z3505,Z7329,Z3505,Z3505⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38069 ok38069)
