import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s24038 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783705504496336912) (lf 90117) (lf 90117)) (node (lf 11879702673) (lf 8781397853597086302220) (lf 11879702673) (lf 11879702673)) (lf 14027399313) (lf 1684415537923154006)) (node (node (lf 113810124955787) (lf 1144052852273938499) (lf 113810124955787) (lf 113810124955787)) (node (lf 3825655861) (lf 137449020801046) (lf 3825655861) (lf 3825655861)) (lf 5973401673) (lf 69827243663455)) (node (node (lf 12416393367) (lf 9150395803058917769260) (lf 12416393367) (lf 12416393367)) (node (lf 17114325175) (lf 8781451909986754379812) (lf 17114325175) (lf 17114325175)) (lf 6376087583) (lf 3178789)) (node (node (lf 128104984289447) (lf 9298239993616737894484) (lf 128104984289447) (lf 128104984289447)) (node (lf 59929625469003) (lf 137452510462026) (lf 59929625469003) (lf 59929625469003)) (lf 1639371844329504812) (lf 3424597))) (node (node (node (lf 92919001391241) (lf 1116985074618228776) (lf 92919001391241) (lf 92919001391241)) (node (lf 102266662445202) (lf 9224434963340837355532) (lf 102266662445202) (lf 102266662445202)) (lf 119861130453138) (lf 13872496543863466164312)) (node (node (lf 97316511015053) (lf 7822257235954015617040) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622837) (lf 115458787917846) (lf 16711622837) (lf 16711622837)) (lf 16711885001) (lf 3162371)) (node (node (lf 1288081174635470870) (lf 8855274923874838855732) (lf 1288081174635470870) (lf 1288081174635470870)) (node (lf 680003) (lf 9224434976534976888868) (lf 680003) (lf 680003)) (lf 17114587295) (lf 3391789)) (node (node (lf 3288703013) (lf 134149546344456) (lf 3288703013) (lf 3288703013)) (node (lf 1695823) (lf 134156391448686) (lf 1695823) (lf 1695823)) (lf 1648379043718479918) (lf 3195235))) (node (node (node (lf 13624254603) (lf 1116988373153112110) (lf 13624254603) (lf 13624254603)) (node (lf 16443154611) (lf 90169483231246) (lf 16443154611) (lf 16443154611)) (lf 65427317907539) (lf 1702429936633724986)) (node (node (lf 14295441555) (lf 6862963501421172195358) (lf 14295441555) (lf 14295441555)) (node (lf 4094124061) (lf 137449960325156) (lf 4094124061) (lf 4094124061)) (lf 138003676356811) (lf 3522821)) (node (node (lf 1315079681447600132) (lf 8855274924974350483510) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12101532535098593321030) (lf 127555295051826) (lf 12101532535098593321030) (lf 12101532535098593321030)) (lf 2007273) (lf 3506487)) (node (node (lf 1433647) (lf 130851011411976) (lf 1433647) (lf 1433647)) (lf 122609439695047) (lf 13577312605488510795824) (lf 3457393))) (node (node (node (lf 112711552835723) (lf 1144024264971190339) (lf 112711552835723) (lf 112711552835723)) (node (lf 135802102669491) (lf 130851414065166) (lf 135802102669491) (lf 135802102669491)) (lf 122609976631447) (lf 139105067245805)) (node (node (lf 1252047979033067543) (lf 9150422816960100646942) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 9298010295745849426076) (lf 1720402) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 8389369933) (lf 3424537)) (node (node (lf 1384489) (lf 8855364999165921312826) (lf 1384489) (lf 1384489)) (node (lf 50033081294923) (lf 9076707909254282559538) (lf 50033081294923) (lf 50033081294923)) (lf 16175145161) (lf 3424585)) (node (node (lf 1071961176731410598) (lf 9224416946743304585224) (lf 1071961176731410598) (lf 1071961176731410598)) (lf 7583965263) (lf 1675407239156768852) (lf 3244411)))) (node (node (node (node (lf 1204363) (lf 1134986279256612880) (lf 1204363) (lf 1204363)) (node (lf 16174686381) (lf 7748434228663000907788) (lf 16174686381) (lf 16174686381)) (lf 50033618231379) (lf 140204444672215)) (node (node (lf 927828394321764490) (lf 6641602564839673528336) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825639465) (lf 8781397859094644441110) (lf 3825639465) (lf 3825639465)) (lf 8120901717) (lf 14093884496544902398014)) (node (node (lf 972878684850667656) (lf 9150404810258172526636) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 516145) (lf 115459727441956) (lf 516145) (lf 516145)) (lf 8523604047) (lf 3162407)) (node (node (lf 101716168319113) (lf 82472499068936) (lf 101716168319113) (lf 101716168319113)) (node (lf 12249124504285802504204) (lf 134154512400466) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 139104396091597) (lf 3424599))) (node (node (node (lf 92369178460297) (lf 927836086473351212) (lf 92369178460297) (lf 92369178460297)) (node (lf 64325255864371) (lf 8781325797102559870990) (lf 64325255864371) (lf 64325255864371)) (lf 12544308438262711230546) (lf 136905775554777)) (node (node (lf 97316510998665) (lf 9371783738148436525072) (lf 97316510998665) (lf 97316510998665)) (node (lf 1531963) (lf 135249997512726) (lf 1531963) (lf 1531963)) (lf 1794139) (lf 3252619)) (node (node (lf 104464276177038) (lf 7822338320538517733428) (lf 104464276177038) (lf 104464276177038)) (node (lf 1468216364308684866) (lf 115459861659686) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 761937) (lf 3162419)) (node (node (lf 7315365933) (lf 7748380183268449107976) (lf 7315365933) (lf 7315365933)) (node (lf 61028197556295) (lf 137455463252086) (lf 61028197556295) (lf 61028197556295)) (lf 132507191861423) (lf 3342691))) (node (node (node (lf 24740152582155) (lf 900822184887869498) (lf 24740152582155) (lf 24740152582155)) (node (lf 9002857885867424759972) (lf 8781388847497343172622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 65426780905495) (lf 139654890217690)) (node (node (lf 14295670937) (lf 7822230222052832739358) (lf 14295670937) (lf 14295670937)) (node (lf 8389107757) (lf 130853024677926) (lf 8389107757) (lf 8389107757)) (lf 1126021967399051474) (lf 3211535)) (node (node (lf 98967590600869) (lf 9298086854736732602422) (lf 98967590600869) (lf 98967590600869)) (node (lf 12101532535098593320968) (lf 135251876560946) (lf 12101532535098593320968) (lf 12101532535098593320968)) (lf 2007205) (lf 3350935)) (node (node (lf 3154436111) (lf 7453376393276635529224) (lf 3154436111) (lf 3154436111)) (lf 131405532717199) (lf 132507192107217) (lf 3211639))) (node (node (node (lf 918828892453707914) (lf 1080977167783411779) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 105015642841239) (lf 9076707889463073259534) (lf 105015642841239) (lf 105015642841239)) (lf 135804653068487) (lf 139105067180221)) (node (node (lf 100615985488019) (lf 8855274917277769089064) (lf 100615985488019) (lf 100615985488019)) (node (lf 8523341883) (lf 1998964) (lf 8523341883) (lf 8523341883)) (lf 16980353243) (lf 3375389)) (node (node (lf 26940786663433) (lf 9150539925943575281722) (lf 26940786663433) (lf 26940786663433)) (node (lf 12175256455500754599946) (lf 127556637229126) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 15638012073) (lf 3244363)) (node (node (lf 3288719405) (lf 78074720927756) (lf 3288719405) (lf 3288719405)) (lf 5436448785) (lf 16712114389) (lf 3416479)))) (node (node (node (node (lf 2483134469) (lf 774704902311346204) (lf 2483134469) (lf 2483134469)) (node (lf 1466419) (lf 111060070252556) (lf 1466419) (lf 1466419)) (lf 120410953392339) (lf 139654621749462)) (node (node (lf 1187857) (lf 7822230214356251344912) (lf 1187857) (lf 1187857)) (node (lf 8120639529) (lf 7453286328980669349910) (lf 8120639529) (lf 8120639529)) (lf 8120901657) (lf 140204578889951)) (node (node (lf 1279072875734867980) (lf 9150422824656682041388) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564857) (lf 134151425392676) (lf 1564857) (lf 1564857)) (lf 14967070927) (lf 3326247)) (node (node (lf 8560118009301034107016) (lf 8559964864919107715080) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 121509793849485) (lf 130857453863016) (lf 121509793849485) (lf 121509793849485)) (lf 1135039063399170220) (lf 3375457))) (node (node (node (lf 1138699) (lf 1144008871808360492) (lf 1138699) (lf 1138699)) (node (lf 11363716799950966136882) (lf 97866064740366) (lf 11363716799950966136882) (lf 11363716799950966136882)) (lf 134704738771155) (lf 1121531563521802424)) (node (node (lf 936845489248256136) (lf 9150666003643397701648) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 138001394393267) (lf 97867541135396) (lf 138001394393267) (lf 138001394393267)) (lf 67626072694859) (lf 3318163)) (node (node (lf 999903581552427150) (lf 8855364995867386429492) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 117661570236615) (lf 134151559610406) (lf 117661570236615) (lf 117661570236615)) (lf 1827033) (lf 3326259)) (node (node (lf 130304007577741) (lf 7748434226463977652232) (lf 130304007577741) (lf 130304007577741)) (node (lf 61028197523471) (lf 9224434997425697816650) (lf 61028197523471) (lf 61028197523471)) (lf 131957436039342) (lf 3178861))) (node (node (node (lf 42333143965709) (lf 963872580610580538) (lf 42333143965709) (lf 42333143965709)) (node (lf 30239992635415) (lf 7748434229762512535566) (lf 30239992635415) (lf 30239992635415)) (lf 119311441748167) (lf 139654822838458)) (node (node (lf 116560313417874) (lf 7822239229252087496734) (lf 116560313417874) (lf 116560313417874)) (node (lf 12685107357) (lf 108863597101106) (lf 12685107357) (lf 12685107357)) (lf 1810525) (lf 3457297)) (node (node (lf 161631296618535) (lf 9298276005921082507318) (lf 161631296618535) (lf 161631296618535)) (node (lf 119310502125705) (lf 8707755013380910923826) (lf 119310502125705) (lf 119310502125705)) (lf 66528037642281) (lf 3473729)) (node (node (lf 61026049777679) (lf 8560199052099731406856) (lf 61026049777679) (lf 61026049777679)) (lf 131406606491791) (lf 1085498367919390896) (lf 3408249))) (node (node (node (lf 43432789811215) (lf 1144030862041055299) (lf 43432789811215) (lf 43432789811215)) (node (lf 135801968418967) (lf 9224470993237368012814) (lf 135801968418967) (lf 135801968418967)) (lf 9076798002144061571270) (lf 1139548161054703836)) (node (node (lf 963870386017198226) (lf 6862999537914772619308) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341871) (lf 130857453863016) (lf 8523341871) (lf 8523341871)) (lf 14832803997) (lf 3490077)) (node (node (lf 57727112224777) (lf 9150666026733141884986) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410416439435) (lf 135253218738246) (lf 120410416439435) (lf 120410416439435)) (lf 1117024664621220008) (lf 3457357)) (node (node (lf 3288703017) (lf 97865930522636) (lf 3288703017) (lf 3288703017)) (lf 14027448525) (lf 139104664330421) (lf 3539325)))) (node (node (node (node (lf 22541666230281) (lf 1144001175226966046) (lf 22541666230281) (lf 22541666230281)) (node (lf 168229171806259) (lf 130851279847436) (lf 168229171806259) (lf 168229171806259)) (lf 119861130461395) (lf 2039929)) (node (node (lf 10035389090457605750796) (lf 7600878292670588829712) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 12416639129) (lf 9002812831175090257942) (lf 12416639129) (lf 12416639129)) (lf 14564384921) (lf 1148555360443678942)) (node (node (lf 120958896808076) (lf 9298113870836938735660) (lf 120958896808076) (lf 120958896808076)) (node (lf 1515697) (lf 7748542328248197529636) (lf 1515697) (lf 1515697)) (lf 17114587351) (lf 3244331)) (node (node (lf 163830319906826) (lf 1114120) (lf 163830319906826) (lf 163830319906826)) (node (lf 1062963875027697804) (lf 130857722298476) (lf 1062963875027697804) (lf 1062963875027697804)) (lf 62129856700463) (lf 3490145))) (node (node (node (lf 122891) (lf 927837185984978990) (lf 122891) (lf 122891)) (node (lf 103915996995749) (lf 130851414065166) (lf 103915996995749) (lf 103915996995749)) (lf 16443416787) (lf 69827377979483)) (node (node (lf 1728659) (lf 6641602571436743295004) (lf 1728659) (lf 1728659)) (node (lf 137451571470514) (lf 127554355527716) (lf 137451571470514) (lf 137451571470514)) (lf 138003542139091) (lf 3391749)) (node (node (lf 29139809902597) (lf 9298113875234985246772) (lf 29139809902597) (lf 29139809902597)) (node (lf 1646665) (lf 8781596026274342125606) (lf 1646665) (lf 1646665)) (lf 1777873) (lf 3473717)) (node (node (lf 1062952877965025444) (lf 111059801817096) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 131405666967755) (lf 62129856946281) (lf 3244399))) (node (node (node (lf 81000834017453136196747268) (lf 1135009369000796218) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 65424633159703) (lf 111060204470286) (lf 65424633159703) (lf 65424633159703)) (lf 119311441649815) (lf 14020088513050675347516)) (node (node (lf 47830836387863) (lf 7527109338470707314718) (lf 47830836387863) (lf 47830836387863)) (node (lf 16980091061) (lf 135251876560946) (lf 16980091061) (lf 16980091061)) (lf 6241869853) (lf 3277079)) (node (node (lf 100067236446375) (lf 7600977394952135344186) (lf 100067236446375) (lf 100067236446375)) (node (lf 1044949476249747592) (lf 9224263847445717893170) (lf 1044949476249747592) (lf 1044949476249747592)) (lf 1621361844068098088) (lf 3211591)) (node (node (lf 105015105872015) (lf 8781596009781667708936) (lf 105015105872015) (lf 105015105872015)) (lf 8781650092566125265038) (lf 68727597867093) (lf 3506553))) (node (node (node (lf 96216999387275) (lf 1117024657037197379) (lf 96216999387275) (lf 96216999387275)) (node (lf 135801968320663) (lf 127553416003606) (lf 135801968320663) (lf 135801968320663)) (lf 9076798002144061472918) (lf 1139544861982818492)) (node (node (lf 1261056277933662230) (lf 7822230229749414133804) (lf 1261056277933662230) (lf 1261056277933662230)) (node (lf 12819325087) (lf 137455463252086) (lf 12819325087) (lf 12819325087)) (lf 1826911) (lf 3440927)) (node (node (lf 101716168335525) (lf 9150539936938691559502) (lf 101716168335525) (lf 101716168335525)) (node (lf 119860459298954) (lf 129755928952906) (lf 119860459298954) (lf 119860459298954)) (lf 62129722466349) (lf 3277139)) (node (node (lf 7583703081) (lf 134149814779916) (lf 7583703081) (lf 7583703081)) (lf 14027432137) (lf 69827109511255) (lf 3441023))))) (node (node (node (node (node (lf 548869) (lf 810727102260609040) (lf 548869) (lf 548869)) (node (lf 16174686383) (lf 9224119711366920847372) (lf 16174686383) (lf 16174686383)) (lf 16174948497) (lf 1684415537923153974)) (node (node (lf 113811198697611) (lf 6641539514444890226704) (lf 113811198697611) (lf 113811198697611)) (node (lf 3825655849) (lf 90170020102166) (lf 3825655849) (lf 3825655849)) (lf 8120901719) (lf 69826975227999)) (node (node (lf 14563877015) (lf 9297969755648862617644) (lf 14563877015) (lf 14563877015)) (node (lf 12819226783) (lf 9224173767756588924964) (lf 12819226783) (lf 12819226783)) (lf 6376054863) (lf 3227941)) (node (node (lf 101716168335497) (lf 9298276037806919712880) (lf 101716168335497) (lf 101716168335497)) (node (lf 59928551710733) (lf 127557442535506) (lf 59928551710733) (lf 59928551710733)) (lf 1639378441399271468) (lf 3473749))) (node (node (node (lf 110511187435657) (lf 1144006672785104936) (lf 110511187435657) (lf 110511187435657)) (node (lf 102266796662930) (lf 82472901722126) (lf 102266796662930) (lf 102266796662930)) (lf 1744981) (lf 13872496543863466033208)) (node (node (lf 114908697059469) (lf 8855274904083629555728) (lf 114908697059469) (lf 114908697059469)) (node (lf 12416524441) (lf 127553416003606) (lf 12416524441) (lf 12416524441)) (lf 14564270233) (lf 3187075)) (node (node (lf 1288081174635470862) (lf 9297996781644673400884) (lf 1288081174635470862) (lf 1288081174635470862)) (node (lf 1630279) (lf 97867675353126) (lf 1630279) (lf 1630279)) (lf 778333) (lf 3457325)) (node (node (lf 7315267629) (lf 90169080578056) (lf 7315267629) (lf 7315267629)) (node (lf 44535523139655) (lf 135255903092846) (lf 44535523139655) (lf 44535523139655)) (lf 1648386740299874350) (lf 3228003))) (node (node (node (lf 13624270987) (lf 1135002771931029550) (lf 13624270987) (lf 13624270987)) (node (lf 12416622757) (lf 7305649321597894688782) (lf 12416622757) (lf 12416622757)) (lf 65426781003847) (lf 140204713140443)) (node (node (lf 14295474323) (lf 7600833264370896437278) (lf 14295474323) (lf 14295474323)) (node (lf 8389107771) (lf 97867675353126) (lf 8389107771) (lf 8389107771)) (lf 138003407855819) (lf 3547567)) (node (node (lf 99517413531813) (lf 9150503894947532996662) (lf 99517413531813) (lf 99517413531813)) (node (lf 12101460473106039095304) (lf 129754318340146) (lf 12101460473106039095304) (lf 12101460473106039095304)) (lf 1908901) (lf 3359035)) (node (node (lf 3288719399) (lf 134149546344456) (lf 3288719399) (lf 3288719399)) (lf 131405532717255) (lf 13577312605488242360368) (lf 3482023))) (node (node (node (lf 112710479126669) (lf 1080976068271767619) (lf 112710479126669) (lf 112710479126669)) (node (lf 101717107859607) (lf 134149948997646) (lf 101717107859607) (lf 101717107859607)) (lf 135804116164807) (lf 139105067245789)) (node (node (lf 100615985504407) (lf 9297996769550045495326) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 1900648) (lf 4228341815) (lf 4228341815)) (lf 6241755165) (lf 3473689)) (node (node (lf 31338833174565) (lf 9150512904345811009594) (lf 31338833174565) (lf 31338833174565)) (node (lf 50033081278475) (lf 8560235103986494619698) (lf 50033081278475) (lf 50033081278475)) (lf 16175145129) (lf 3457353)) (node (node (lf 1071953480082833550) (lf 5534662810227242549260) (lf 1071953480082833550) (lf 1071953480082833550)) (lf 5436465169) (lf 1675407239156768820) (lf 3277179)))) (node (node (node (node (lf 1196170) (lf 1143993478645571600) (lf 1196170) (lf 1196170)) (node (lf 11879653521) (lf 8560090967907697573900) (lf 11879653521) (lf 11879653521)) (lf 1522263958689046594) (lf 140204444672183)) (node (node (lf 927837190414786698) (lf 6862963493724590800912) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 3825639449) (lf 9002758787979561713686) (lf 3825639449) (lf 3825639449)) (lf 5973385241) (lf 14093884496544365527102)) (node (node (lf 156134677913612) (lf 7379535393577343860780) (lf 156134677913612) (lf 156134677913612)) (node (lf 466993) (lf 127554355527716) (lf 466993) (lf 466993)) (lf 6375989279) (lf 3211559)) (node (node (lf 128104984289417) (lf 6567716504954852261896) (lf 128104984289417) (lf 128104984289417)) (node (lf 130306155323595) (lf 135254024044626) (lf 130306155323595) (lf 130306155323595)) (lf 132507057627309) (lf 3359067))) (node (node (node (lf 109961364504713) (lf 981879282807103532) (lf 109961364504713) (lf 109961364504713)) (node (lf 64325524299827) (lf 9076473702282449567758) (lf 64325524299827) (lf 64325524299827)) (lf 1531274456747122770) (lf 136905775456473)) (node (node (lf 114908697043081) (lf 9371864802941729341456) (lf 114908697043081) (lf 114908697043081)) (node (lf 4094124083) (lf 137449020801046) (lf 4094124083) (lf 4094124083)) (lf 51133398278219) (lf 3260675)) (node (node (lf 122056462221454) (lf 9150503893848021368884) (lf 122056462221454) (lf 122056462221454)) (node (lf 1468220762355195970) (lf 127554489745446) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 729169) (lf 3195187)) (node (node (lf 7315234829) (lf 97865662087176) (lf 7315234829) (lf 7315234829)) (node (lf 43435743043599) (lf 9003074066341757288518) (lf 43435743043599) (lf 43435743043599)) (lf 140203773255855) (lf 3178857))) (node (node (node (lf 42333143932939) (lf 918836583665786938) (lf 42333143932939) (lf 42333143932939)) (node (lf 1499191) (lf 91268994875406) (lf 1499191) (lf 1499191)) (lf 103367511432038939215151174) (lf 139654890217658)) (node (node (lf 98966516727954) (lf 9150395795362336374814) (lf 98966516727954) (lf 98966516727954)) (node (lf 8389107741) (lf 134151559610406) (lf 8389107741) (lf 8389107741)) (lf 1126021967399051466) (lf 3293455)) (node (node (lf 1368103) (lf 9150539923744552026166) (lf 1368103) (lf 1368103)) (node (lf 128107132035271) (lf 137450899849266) (lf 128107132035271) (lf 128107132035271)) (lf 134156258181284) (lf 3375425)) (node (node (lf 7449468967) (lf 7748524298456525225992) (lf 7449468967) (lf 7449468967)) (lf 131406606491847) (lf 132507192107185) (lf 3252619))) (node (node (node (lf 918828892453732493) (lf 1135020364117164099) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 135802505322675) (lf 8560235084195285319694) (lf 135802505322675) (lf 135802505322675)) (lf 122609976533143) (lf 139105067049149)) (node (node (lf 118209782210711) (lf 6641611587432091074604) (lf 118209782210711) (lf 118209782210711)) (node (lf 4228309039) (lf 2015350) (lf 4228309039) (lf 4228309039)) (lf 14832853149) (lf 3391773)) (node (node (lf 57727649128487) (lf 9298113878533520130106) (lf 57727649128487) (lf 57727649128487)) (node (lf 120410416455883) (lf 129755660517446) (lf 120410416455883) (lf 120410416455883)) (lf 136905372803241) (lf 3260747)) (node (node (lf 3288719401) (lf 8707502790911056789516) (lf 3288719401) (lf 3288719401)) (lf 7583965257) (lf 16712114357) (lf 3441021)))) (node (node (node (node (lf 1170955695131000837) (lf 918820090991370268) (lf 1170955695131000837) (lf 1170955695131000837)) (node (lf 32439284441139) (lf 115458116829196) (lf 32439284441139) (lf 32439284441139)) (lf 118211795902611) (lf 139654621749430)) (node (node (lf 9346855575561) (lf 8855247882485865283600) (lf 9346855575561) (lf 9346855575561)) (node (lf 8120639513) (lf 7748434234160559046678) (lf 8120639513) (lf 8120639513)) (lf 14564384981) (lf 140204578824415)) (node (node (lf 12684861581) (lf 8043681230626878980140) (lf 12684861581) (lf 12684861581)) (node (lf 1564849) (lf 135250937036836) (lf 1564849) (lf 1564849)) (lf 17114587355) (lf 3506473)) (node (node (lf 3959808045) (lf 9076473698983914684424) (lf 3959808045) (lf 3959808045)) (node (lf 130306155323533) (lf 134155988795496) (lf 130306155323533) (lf 130306155323533)) (lf 1957999) (lf 3408225))) (node (node (node (lf 1006739467) (lf 837765192699297838) (lf 1006739467) (lf 1006739467)) (node (lf 11363716799950966136868) (lf 1163278) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 14564368595) (lf 1121531562716496056)) (node (node (lf 936845489248239752) (lf 9298275985030361579536) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 138001528610995) (lf 1343524) (lf 138001528610995) (lf 138001528610995)) (lf 12765696389844770185298) (lf 3326211)) (node (node (lf 1351717) (lf 9150512901047276126260) (lf 1351717) (lf 1351717)) (node (lf 13826064583) (lf 135251071254566) (lf 13826064583) (lf 13826064583)) (lf 1827025) (lf 3375413)) (node (node (lf 103915460010125) (lf 8560090965708674318344) (lf 103915460010125) (lf 103915460010125)) (node (lf 100949364644900102929465414) (lf 8781695129655400267858) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 1144046262788145326) (lf 3244397))) (node (node (node (lf 42334217707533) (lf 981886979388497978) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258023) (lf 8560090969007209201678) (lf 65424633258023) (lf 65424633258023)) (lf 135804250415315) (lf 2072701)) (node (node (lf 116560313417880) (lf 9150404802561591132190) (lf 116560313417880) (lf 116560313417880)) (node (lf 16980091067) (lf 127555295051826) (lf 16980091067) (lf 16980091067)) (lf 6241869909) (lf 3490065)) (node (node (lf 161631833489447) (lf 7600959380553625829434) (lf 161631833489447) (lf 161631833489447)) (node (lf 128106595147913) (lf 8781541989675883348018) (lf 128106595147913) (lf 128106595147913)) (lf 62129453998121) (lf 3506497)) (node (node (lf 91277957943850287122137102) (lf 9002920909869565952008) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 8781650092566125297862) (lf 1085498367650955440) (lf 3424633))) (node (node (node (lf 9961448981879765196810) (lf 1080983764853276739) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 105015642742935) (lf 97866601611286) (lf 105015642742935) (lf 105015642742935)) (lf 8191327264458147414166) (lf 1139548161054703804)) (node (node (lf 963870386419859607) (lf 7379508371979579588652) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8523341855) (lf 130857722298476) (lf 8523341855) (lf 8523341855)) (lf 16980353229) (lf 3522845)) (node (node (lf 57728185999369) (lf 9298239979323086733370) (lf 57728185999369) (lf 57728185999369)) (node (lf 119860593524939) (lf 137452242026566) (lf 119860593524939) (lf 119860593524939)) (lf 1941613) (lf 3490125)) (node (node (lf 3288702993) (lf 1146892) (lf 3288702993) (lf 3288702993)) (lf 14027448521) (lf 16443416757) (lf 3359103)))) (node (node (node (node (lf 40133852274697) (lf 837761894164414504) (lf 40133852274697) (lf 40133852274697)) (node (lf 102816619602099) (lf 134149814779916) (lf 102816619602099) (lf 102816619602099)) (lf 981902380739747986) (lf 66528440393833)) (node (node (lf 10035389090457605750792) (lf 9150404794865009737744) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 16711622839) (lf 9224173760060007530518) (lf 16711622839) (lf 16711622839)) (lf 14564368585) (lf 1148555360443547838)) (node (node (lf 1302559) (lf 9298276000423524368428) (lf 1302559) (lf 1302559)) (node (lf 104466222612656) (lf 8707773020082839044132) (lf 104466222612656) (lf 104466222612656)) (lf 14967038111) (lf 3260715)) (node (node (lf 163831125213194) (lf 108860778528776) (lf 163831125213194) (lf 163831125213194)) (node (lf 8707854109071898132620) (lf 134156257230956) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 69826438094895) (lf 3514795))) (node (node (node (lf 5033287691) (lf 963865983540813870) (lf 5033287691) (lf 5033287691)) (node (lf 12685058227) (lf 135249460641806) (lf 12685058227) (lf 12685058227)) (lf 1098999269854716114) (lf 68727731871803)) (node (node (lf 12013723795) (lf 8043618171436002656284) (lf 12013723795) (lf 12013723795)) (node (lf 137451705688242) (lf 129753378816036) (lf 137451705688242) (lf 137451705688242)) (lf 138003542139083) (lf 3449251)) (node (node (lf 1315079681447624741) (lf 9150666023434607001652) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729796874311) (lf 108863597101106) (lf 57729796874311) (lf 57729796874311)) (lf 122060556402896) (lf 3506485)) (node (node (lf 1062946280693858444) (lf 115457848393736) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 131405666967751) (lf 62129722695761) (lf 3285391))) (node (node (node (lf 95117487743115) (lf 1144016568389754938) (lf 95117487743115) (lf 95117487743115)) (node (lf 93694038668630720082395158) (lf 115458251046926) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 135804250415255) (lf 14020088513050675216444)) (node (node (lf 47832447000599) (lf 7822257243650597011486) (lf 47832447000599) (lf 47832447000599)) (node (lf 12684992669) (lf 137450899849266) (lf 12684992669) (lf 12684992669)) (lf 6241820749) (lf 3293463)) (node (node (lf 11678318759) (lf 8043699252721969889338) (lf 11678318759) (lf 11678318759)) (node (lf 1044953874296258696) (lf 7748542335944778924082) (lf 1044953874296258696) (lf 1044953874296258696)) (lf 1621357445551554600) (lf 3293511)) (node (node (lf 131404458746023) (lf 9002956938666584981512) (lf 131404458746023) (lf 131404458746023)) (lf 1712209) (lf 68727597867061) (lf 3539321))) (node (node (node (lf 96217938927759) (lf 1135039055815114819) (lf 96217938927759) (lf 96217938927759)) (node (lf 9076653869361651925158) (lf 130851950936086) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 9076798001593970114710) (lf 2089087)) (node (node (lf 10330573028832560988168) (lf 7896017206044386557996) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 17114325179) (lf 91270471270436) (lf 17114325179) (lf 17114325179)) (lf 6376087639) (lf 3473695)) (node (node (lf 92919941079177) (lf 9298113889528636407886) (lf 92919941079177) (lf 92919941079177)) (node (lf 119860593516682) (lf 130855440597066) (lf 119860593516682) (lf 119860593516682)) (lf 68726792233005) (lf 3293523)) (node (node (lf 7583703057) (lf 6125057699778824273932) (lf 7583703057) (lf 7583703057)) (lf 16174948557) (lf 69827109511223) (lf 3473791))))) (node (node (node (node (node (lf 548875) (lf 837748700024881168) (lf 548875) (lf 548875)) (node (lf 11879686313) (lf 97865930522636) (lf 11879686313) (lf 11879686313)) (lf 8855378520966094717072) (lf 1684412239320891446)) (node (node (lf 113811198828687) (lf 6715326490739862650896) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825655833) (lf 91269531746326) (lf 3825655833) (lf 3825655833)) (lf 5973401625) (lf 69826975227967)) (node (node (lf 119307280507017) (lf 9371756731943835041836) (lf 119307280507017) (lf 119307280507017)) (node (lf 17114325167) (lf 108862657576996) (lf 17114325167) (lf 17114325167)) (lf 8523604055) (lf 3309861)) (node (node (lf 128104447402121) (lf 76974940848136) (lf 128104447402121) (lf 128104447402121)) (node (lf 12249124504285802504266) (lf 129756465823826) (lf 12249124504285802504266) (lf 12249124504285802504266)) (lf 16980517101) (lf 3490133))) (node (node (node (lf 110512261177481) (lf 783720897659125804) (lf 110512261177481) (lf 110512261177481)) (node (lf 1482805) (lf 82472901722126) (lf 1482805) (lf 1482805)) (lf 64327403610195) (lf 13872496543862660726840)) (node (node (lf 97316511015049) (lf 9150422809263519252496) (lf 97316511015049) (lf 97316511015049)) (node (lf 16711622825) (lf 129752439291926) (lf 16711622825) (lf 16711622825)) (lf 16711884953) (lf 3219847)) (node (node (lf 10551960982613777367054) (lf 8855337974269622157364) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 47834058006599) (lf 108862791794726) (lf 47834058006599) (lf 47834058006599)) (lf 778329) (lf 3506477)) (node (node (lf 3020201997) (lf 8707601867903835865096) (lf 3020201997) (lf 3020201997)) (node (lf 61028331806795) (lf 137454926381166) (lf 61028331806795) (lf 61028331806795)) (lf 140203907735759) (lf 3260771))) (node (node (node (lf 111060205011083) (lf 1144009971319988270) (lf 111060205011083) (lf 111060205011083)) (node (lf 12685058213) (lf 7453223274187839537166) (lf 12685058213) (lf 12685058213)) (lf 47834326425623) (lf 139105067032763)) (node (node (lf 12147990681) (lf 8043555122140730982430) (lf 12147990681) (lf 12147990681)) (node (lf 8389107765) (lf 1359910) (lf 8389107765) (lf 8389107765)) (lf 9224371956933029675210) (lf 3244301)) (node (node (lf 11611218085) (lf 8855364996966898057270) (lf 11611218085) (lf 11611218085)) (node (lf 12101532530700077023240) (lf 130853829984306) (lf 12101532530700077023240) (lf 12101532530700077023240)) (lf 2007277) (lf 3391803)) (node (node (lf 7449485359) (lf 135249057988616) (lf 7449485359) (lf 7449485359)) (lf 113813078204559) (lf 13577312604388730732592) (lf 3506545))) (node (node (node (lf 112711552868493) (lf 1135019264605519939) (lf 112711552868493) (lf 112711552868493)) (node (lf 135802102669479) (lf 135249460641806) (lf 135802102669479) (lf 135802102669479)) (lf 118211661586583) (lf 139105067245757)) (node (node (lf 118208171548823) (lf 9371783745845017919518) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 1933420) (lf 4228341807) (lf 4228341807)) (lf 14832853205) (lf 3490073)) (node (node (lf 22542605918217) (lf 9298086856935755857978) (lf 22542605918217) (lf 22542605918217)) (node (lf 12175202411205714526218) (lf 111063962566726) (lf 12175202411205714526218) (lf 12175202411205714526218)) (lf 16712016073) (lf 3490121)) (node (node (lf 1071961176731410574) (lf 78074720927756) (lf 1071961176731410574) (lf 1071961176731410574)) (lf 5436448841) (lf 1675405039931916340) (lf 3375485)))) (node (node (node (node (lf 872488965) (lf 783709902542848024) (lf 872488965) (lf 872488965)) (node (lf 16174686377) (lf 9002812825677532119052) (lf 16174686377) (lf 16174686377)) (lf 1522266157712302146) (lf 136905775308983)) (node (node (lf 927837191354318991) (lf 8043555114444149587984) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 8120639541) (lf 9076545764274534137878) (lf 8120639541) (lf 8120639541)) (lf 8120901705) (lf 14093884494345342271550)) (node (node (lf 156136825651229) (lf 7600896322462261133356) (lf 156136825651229) (lf 156136825651229)) (node (lf 1441185969646010416) (lf 129753378816036) (lf 1441185969646010416) (lf 1441185969646010416)) (lf 8523603999) (lf 3260711)) (node (node (lf 8560118009301034123428) (lf 82472499068936) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 114912724082829) (lf 137453047332946) (lf 114912724082829) (lf 114912724082829)) (lf 16980484301) (lf 3391835))) (node (node (node (lf 109962438246537) (lf 1080958476085649452) (lf 109962438246537) (lf 109962438246537)) (node (lf 64324987412517) (lf 90169483231246) (lf 64324987412517) (lf 64324987412517)) (lf 12544308438262711230546) (lf 136905641238745)) (node (node (lf 792713258540826760) (lf 9150539902853831098384) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 8254873651) (lf 9076843001849941131286) (lf 8254873651) (lf 8254873651)) (lf 52232909905995) (lf 3285391)) (node (node (lf 122058542669974) (lf 9298077846437966217268) (lf 122058542669974) (lf 122058542669974)) (node (lf 1468220762757849154) (lf 129753513033766) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1585318752055656528) (lf 3277107)) (node (node (lf 90673421238059478307602444) (lf 7305712368694143107080) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 61029271330891) (lf 8560235117180634153034) (lf 61029271330891) (lf 61029271330891)) (lf 139654084813006) (lf 3211625))) (node (node (node (lf 24740152582149) (lf 927843783054745658) (lf 24740152582149) (lf 24740152582149)) (node (lf 31339772796951) (lf 8781397854696597929998) (lf 31339772796951) (lf 31339772796951)) (lf 103367511432038939215151126) (lf 1144052860663316666)) (node (node (lf 116558702772370) (lf 9297969747952281223198) (lf 116558702772370) (lf 116558702772370)) (node (lf 12685107381) (lf 137450094542886) (lf 12685107381) (lf 12685107381)) (lf 1126020867820241098) (lf 3408145)) (node (node (lf 30239724216359) (lf 9298113876334496874550) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455614601) (lf 7453376416366379712562) (lf 114912455614601) (lf 114912455614601)) (lf 1908841) (lf 3408193)) (node (node (lf 7449600047) (lf 8560181037701221892104) (lf 7449600047) (lf 7449600047)) (lf 122609439662223) (lf 132507192074417) (lf 3277175))) (node (node (node (lf 1171471) (lf 1144027563506122819) (lf 1171471) (lf 1171471)) (node (lf 100617327796375) (lf 8781695092272004923406) (lf 100617327796375) (lf 100617327796375)) (lf 135804653068439) (lf 139104664395965)) (node (node (lf 819742003801809042) (lf 7600842279266732589100) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309023) (lf 2048122) (lf 4228309023) (lf 4228309023)) (lf 14832804045) (lf 3440925)) (node (node (lf 31338833174537) (lf 8855401027962940342330) (lf 31338833174537) (lf 31338833174537)) (node (lf 113813212455051) (lf 130855172161606) (lf 113813212455051) (lf 113813212455051)) (lf 132506789159081) (lf 3293515)) (node (node (lf 3288719377) (lf 82472767504396) (lf 3288719377) (lf 3288719377)) (lf 5436416017) (lf 16980549845) (lf 3473789)))) (node (node (node (node (lf 1122313) (lf 783713201077731358) (lf 1122313) (lf 1122313)) (node (lf 168228903354419) (lf 127552744914956) (lf 168228903354419) (lf 168228903354419)) (lf 120410819158163) (lf 136356019486902)) (node (node (lf 26939175837705) (lf 9150395787665754980368) (lf 26939175837705) (lf 26939175837705)) (node (lf 12416639157) (lf 8560090973405255712790) (lf 12416639157) (lf 12416639157)) (lf 14564384969) (lf 140204578824383)) (node (node (lf 14832345229) (lf 8043708252224643252268) (lf 14832345229) (lf 14832345229)) (node (lf 1548473) (lf 137449960325156) (lf 1548473) (lf 1548473)) (lf 14967070879) (lf 3162411)) (node (node (lf 3959808011) (lf 91268592222216) (lf 3959808011) (lf 3959808011)) (node (lf 130306960629901) (lf 135255500439656) (lf 130306960629901) (lf 130306960629901)) (lf 69826572574799) (lf 3440993))) (node (node (node (lf 106507) (lf 900815587818102830) (lf 106507) (lf 106507)) (node (lf 12416622771) (lf 108861181181966) (lf 12416622771) (lf 12416622771)) (lf 134705007206611) (lf 1121530463204868280)) (node (node (lf 1237139) (lf 6641602569237720039448) (lf 1237139) (lf 1237139)) (node (lf 104466222637234) (lf 108862657576996) (lf 104466222637234) (lf 104466222637234)) (lf 12765696389844770185290) (lf 3350935)) (node (node (lf 29140078370853) (lf 9298086853637220974644) (lf 29140078370853) (lf 29140078370853)) (node (lf 14362935495) (lf 137450094542886) (lf 14362935495) (lf 14362935495)) (lf 1810649) (lf 3391797)) (node (node (lf 130304812884109) (lf 9002812823478508863496) (lf 130304812884109) (lf 130304812884109)) (lf 100949364644900102929432590) (lf 139654017433774) (lf 3342701))) (node (node (node (lf 42334217805837) (lf 1080966172667043898) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 9002812826777043746830) (lf 65424633258007) (lf 65424633258007)) (lf 119311441748119) (lf 68727732084845)) (node (node (lf 1237015) (lf 9297978755151535980574) (lf 1237015) (lf 1237015)) (node (lf 12685058221) (lf 129754318340146) (lf 12685058221) (lf 12685058221)) (lf 6241869901) (lf 3522833)) (node (node (lf 161631833538599) (lf 8855337977568157040698) (lf 161631833538599) (lf 161631833538599)) (node (lf 1044953874766045382) (lf 9002902918560800620594) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 66527500509225) (lf 3522881)) (node (node (lf 97318524477583) (lf 9076707886164538376200) (lf 97318524477583) (lf 97318524477583)) (lf 8191291231262545068174) (lf 1085497268139327664) (lf 3449251))) (node (node (node (lf 9961593105863934074890) (lf 1135026961187029059) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 135802505322663) (lf 1228822) (lf 135802505322663) (lf 135802505322663)) (lf 9076798002144061571222) (lf 1139548161054572732)) (node (node (lf 963870386419851410) (lf 7527082324569524437036) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 12819325111) (lf 135255903092846) (lf 12819325111) (lf 12819325111)) (lf 14832738461) (lf 3359007)) (node (node (lf 89464347826477860678565896) (lf 9372026955618059157562) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 981897982156300426) (lf 115462277578826) (lf 981897982156300426) (lf 981897982156300426)) (lf 68727060930637) (lf 3359055)) (node (node (lf 7583703085) (lf 111060070252556) (lf 7583703085) (lf 7583703085)) (lf 16174948559) (lf 1135043461982617780) (lf 3383707)))) (node (node (node (node (lf 40134926016521) (lf 900812289283219496) (lf 40134926016521) (lf 40134926016521)) (node (lf 102266796671155) (lf 135249326424076) (lf 102266796671155) (lf 102266796671155)) (lf 117661972979858) (lf 66528440295513)) (node (node (lf 10035389090457605734408) (lf 7379535378184181071888) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 12416622761) (lf 108861718052886) (lf 12416622761) (lf 12416622761)) (lf 16711885013) (lf 1148555359906676926)) (node (node (lf 52228882882575) (lf 8855274920576303972398) (lf 52228882882575) (lf 52228882882575)) (node (lf 581699) (lf 8781559996377811468324) (lf 581699) (lf 581699)) (lf 17114587343) (lf 3309867)) (node (node (lf 163831125229578) (lf 127552476479496) (lf 163831125229578) (lf 163831125229578)) (node (lf 1062970472097464460) (lf 135255768875116) (lf 1062970472097464460) (lf 1062970472097464460)) (lf 1648386740367253582) (lf 3539297))) (node (node (node (lf 614411) (lf 981880382318731310) (lf 614411) (lf 614411)) (node (lf 134702859460787) (lf 137448483930126) (lf 134702859460787) (lf 134702859460787)) (lf 1761367) (lf 69827243499579)) (node (node (lf 14161207443) (lf 6420241643651337650206) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 130852890460196) (lf 1548349) (lf 1548349)) (lf 122610245066955) (lf 3482023)) (node (node (lf 1315075283132653572) (lf 9298239976024551850036) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 57730333745223) (lf 111062620389426) (lf 57730333745223) (lf 57730333745223)) (lf 2900034) (lf 3359031)) (node (node (lf 1062952877965025420) (lf 127552476479496) (lf 1062952877965025420) (lf 1062952877965025420)) (lf 114912858267791) (lf 62129722695729) (lf 3342703))) (node (node (node (lf 112709673787531) (lf 1080973869248479299) (lf 112709673787531) (lf 112709673787531)) (node (lf 93696104730989123407757334) (lf 127552879132686) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 122609976631495) (lf 14020088513050138345532)) (node (node (lf 47832447049751) (lf 8043618172535514284062) (lf 47832447049751) (lf 47832447049751)) (node (lf 16980091053) (lf 1622086) (lf 16980091053) (lf 16980091053)) (lf 8389369941) (lf 3375385)) (node (node (lf 12215189671) (lf 8855355991966666555450) (lf 12215189671) (lf 12215189671)) (node (lf 1044953874766045320) (lf 8560199075189475590194) (lf 1044953874766045320) (lf 1044953874766045320)) (lf 1621361843598065704) (lf 3375433)) (node (node (lf 131403384938639) (lf 9076743914961557405704) (lf 131403384938639) (lf 131403384938639)) (lf 5436465229) (lf 66528305913909) (lf 3187075))) (node (node (node (lf 113810124972175) (lf 1144046255204073539) (lf 113810124972175) (lf 113810124972175)) (node (lf 9076653869361651925142) (lf 134150485868566) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1777753) (lf 69827243729007)) (node (node (lf 1261056277933662216) (lf 8043591158634331406380) (lf 1261056277933662216) (lf 1261056277933662216)) (node (lf 12819292335) (lf 7453286336677250744356) (lf 12819292335) (lf 12819292335)) (lf 6376087631) (lf 3490079)) (node (node (lf 128104447402149) (lf 9298276019115222040654) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 134153975529546) (lf 1679437) (lf 1679437)) (lf 1639378441600868428) (lf 3375445)) (node (node (lf 11879702701) (lf 90169349013516) (lf 11879702701) (lf 11879702701)) (lf 14027432081) (lf 66528440148023) (lf 3506559))))) (node (node (node (node (node (lf 141841429250052) (lf 954842291477438480) (lf 141841429250052) (lf 141841429250052)) (node (lf 11879686289) (lf 7305712370893166362636) (lf 11879686289) (lf 11879686289)) (lf 1728595) (lf 1684415537855774774)) (node (node (lf 783713206245908618) (lf 6862900443329807499280) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639543) (lf 8560036930209727168534) (lf 8120639543) (lf 8120639543)) (lf 5973385289) (lf 14093884496544902529118)) (node (node (lf 12416393353) (lf 7600878308063751618604) (lf 12416393353) (lf 12416393353)) (node (lf 17114325151) (lf 111061680865316) (lf 17114325151) (lf 17114325151)) (lf 6376054815) (lf 3326245)) (node (node (lf 97318121808009) (lf 78074452492296) (lf 97318121808009) (lf 97318121808009)) (node (lf 12249052440094493458444) (lf 130855977467986) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 16175177933) (lf 3359063))) (node (node (node (lf 110512261243017) (lf 918828887084392492) (lf 110512261243017) (lf 110512261243017)) (node (lf 31339638579237) (lf 7453160223793056235534) (lf 31339638579237) (lf 31339638579237)) (lf 64327672045651) (lf 13872496542763149099064)) (node (node (lf 114908697059465) (lf 9297996761853464100880) (lf 114908697059465) (lf 114908697059465)) (node (lf 16711622809) (lf 130851950936086) (lf 16711622809) (lf 16711622809)) (lf 9150562459341049888920) (lf 3227907)) (node (node (lf 105014031999119) (lf 9298059832039456702516) (lf 105014031999119) (lf 105014031999119)) (node (lf 12027664488512367419458) (lf 111061815083046) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 761945) (lf 3359023)) (node (node (lf 7315234853) (lf 91268592222216) (lf 7315234853) (lf 7315234853)) (node (lf 52232104534087) (lf 135256305746036) (lf 52232104534087) (lf 52232104534087)) (lf 140203907735727) (lf 3309923))) (node (node (node (lf 1155085) (lf 837769590745808950) (lf 1155085) (lf 1155085)) (node (lf 16443220149) (lf 8707601871202370748430) (lf 16443220149) (lf 16443220149)) (lf 65426781003799) (lf 140204578660539)) (node (node (lf 14295474329) (lf 7527082316872943042590) (lf 14295474329) (lf 14295474329)) (node (lf 4094009373) (lf 115459861659686) (lf 4094009373) (lf 4094009373)) (lf 999920078253867210) (lf 3293453)) (node (node (lf 12148088997) (lf 9150512902146787754038) (lf 12148088997) (lf 12148088997)) (node (lf 99135754527527676485877768) (lf 134152364916786) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 1941669) (lf 3522875)) (node (node (lf 4228243495) (lf 137448081276936) (lf 4228243495) (lf 4228243495)) (lf 131406606491851) (lf 132507192107241) (lf 3178869))) (node (node (node (lf 918828891648401546) (lf 981897974504865859) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 105015642841255) (lf 137448483930126) (lf 105015642841255) (lf 105015642841255)) (lf 135804116164759) (lf 139105067180253)) (node (node (lf 118209782161559) (lf 6641602578033813061672) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 1949806) (lf 4228341791) (lf 4228341791)) (lf 14832853197) (lf 3522841)) (node (node (lf 57727112241189) (lf 8855392020763685584954) (lf 57727112241189) (lf 57727112241189)) (node (lf 12175256454401242972170) (lf 115462009143366) (lf 12175256454401242972170) (lf 12175256454401242972170)) (lf 16712016041) (lf 3162443)) (node (node (lf 1071961176664227982) (lf 6051171644292049518604) (lf 1071961176664227982) (lf 1071961176664227982)) (lf 7583965261) (lf 139104933028053) (lf 3391869)))) (node (node (node (node (lf 2483101701) (lf 837753098071392280) (lf 2483101701) (lf 2483101701)) (node (lf 16174686353) (lf 108861046964236) (lf 16174686353) (lf 16174686353)) (lf 1522266157846519874) (lf 140204310192311)) (node (node (lf 927837191354310794) (lf 9150359758868735950864) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3825541145) (lf 97866601611286) (lf 3825541145) (lf 3825541145)) (lf 5973286937) (lf 140204578889967)) (node (node (lf 1279072875734867980) (lf 8855274919476792344620) (lf 1279072875734867980) (lf 1279072875734867980)) (node (lf 1564861) (lf 130852890460196) (lf 1564861) (lf 1564861)) (lf 14967070935) (lf 3309863)) (node (node (lf 8560118009301034123400) (lf 7748308125674411048968) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 130306960629963) (lf 129757942218856) (lf 130306960629963) (lf 130306960629963)) (lf 139104127393965) (lf 3318163))) (node (node (node (lf 109962438312073) (lf 1135001672419401772) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363464596172608782372) (lf 91268994875406) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1531287651155116117) (lf 1121531563521933528)) (node (node (lf 936845489248256140) (lf 9298113855443775946768) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 11585104751533025091634) (lf 91270471270436) (lf 11585104751533025091634) (lf 11585104751533025091634)) (lf 67626341195859) (lf 3293443)) (node (node (lf 122058542669966) (lf 7822347327737772490804) (lf 122058542669966) (lf 122058542669966)) (node (lf 118211393167559) (lf 130853024677926) (lf 118211393167559) (lf 118211393167559)) (lf 1827037) (lf 3309875)) (node (node (lf 97318390243469) (lf 7453286321284087955464) (lf 97318390243469) (lf 97318390243469)) (node (lf 61028197556239) (lf 8707809069770579001418) (lf 61028197556239) (lf 61028197556239)) (lf 139654084812974) (lf 3342697))) (node (node (node (lf 24740957921293) (lf 954865381221621818) (lf 24740957921293) (lf 24740957921293)) (node (lf 65424767508519) (lf 97866064740366) (lf 65424767508519) (lf 65424767508519)) (lf 103367511432038939215052822) (lf 138555311210682)) (node (node (lf 116560313385106) (lf 7527091324072197799966) (lf 116560313385106) (lf 116560313385106)) (node (lf 12685107373) (lf 1458226) (lf 12685107373) (lf 12685107373)) (lf 1126021967331868874) (lf 3440913)) (node (node (lf 1324087980348211239) (lf 9150666024534118629430) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 128107668906183) (lf 8560181060790966075442) (lf 128107668906183) (lf 128107668906183)) (lf 66528037642313) (lf 3440961)) (node (node (lf 7449468943) (lf 7748542312855034740744) (lf 7449468943) (lf 7449468943)) (lf 131405532684431) (lf 1085498367919587536) (lf 3375481))) (node (node (node (lf 25840603766799) (lf 1080980466318344259) (lf 25840603766799) (lf 25840603766799)) (node (lf 135801968418983) (lf 9003083042754686468110) (lf 135801968418983) (lf 135801968418983)) (lf 135804116066455) (lf 139104127525053)) (node (node (lf 963857191877664914) (lf 6715425585324827770924) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228243487) (lf 130855172161606) (lf 4228243487) (lf 4228243487)) (lf 16980353237) (lf 3473693)) (node (node (lf 57727112241161) (lf 8855419042361449857082) (lf 57727112241161) (lf 57727112241161)) (node (lf 120410282221707) (lf 134153707094086) (lf 120410282221707) (lf 120410282221707)) (lf 136904835670185) (lf 3342667)) (node (node (lf 7583703087) (lf 90169349013516) (lf 7583703087) (lf 7583703087)) (lf 7583965201) (lf 16980549813) (lf 3506557)))) (node (node (node (node (lf 40133852209157) (lf 837756396606275614) (lf 40133852209157) (lf 40133852209157)) (node (lf 168229171789875) (lf 129751768203276) (lf 168229171789875) (lf 168229171789875)) (lf 120410953375891) (lf 139654554370230)) (node (node (lf 44531361882121) (lf 9297969740255699828752) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416639145) (lf 8707664925995200561174) (lf 12416639145) (lf 12416639145)) (lf 16711885015) (lf 140204310388927)) (node (node (lf 14832607389) (lf 9150539918246993887276) (lf 14832607389) (lf 14832607389)) (node (lf 1548465) (lf 7453376408669798318116) (lf 1548465) (lf 1548465)) (lf 14967038159) (lf 3195179)) (node (node (lf 1342104577880981514) (lf 97865662087176) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 990906280989769868) (lf 137454523727976) (lf 990906280989769868) (lf 990906280989769868)) (lf 69826572574767) (lf 3473761))) (node (node (node (lf 5033271307) (lf 918829986596020270) (lf 5033271307) (lf 5033271307)) (node (lf 134702591025331) (lf 127552879132686) (lf 134702591025331) (lf 134702591025331)) (lf 14832804051) (lf 2056315)) (node (node (lf 1466515) (lf 8855274908481676066840) (lf 1466515) (lf 1466515)) (node (lf 137451705696443) (lf 115459727441956) (lf 137451705696443) (lf 137451705696443)) (lf 121510733439179) (lf 3375365)) (node (node (lf 24741763391493) (lf 8855392017465150701620) (lf 24741763391493) (lf 24741763391493)) (node (lf 14362984647) (lf 8560235097389424853030) (lf 14362984647) (lf 14362984647)) (lf 1810641) (lf 3424565)) (node (node (lf 846773498580074636) (lf 108860778528776) (lf 846773498580074636) (lf 846773498580074636)) (lf 114912858300615) (lf 1974385) (lf 3211631))) (node (node (node (lf 81000834017446539126980612) (lf 1116994970222878778) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 65425170161703) (lf 108861181181966) (lf 65425170161703) (lf 65425170161703)) (lf 135804250415303) (lf 68727732019293)) (node (node (lf 30238650343447) (lf 7379535385880762466334) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685058205) (lf 130853829984306) (lf 12685058205) (lf 12685058205)) (lf 8389369947) (lf 3211543)) (node (node (lf 100617059377319) (lf 9298059835337991585850) (lf 100617059377319) (lf 100617059377319)) (node (lf 972891882211819656) (lf 9076689894855773044786) (lf 972891882211819656) (lf 972891882211819656)) (lf 1621361844068098120) (lf 3547567)) (node (node (lf 131403519221927) (lf 8560235080896750436360) (lf 131403519221927) (lf 131403519221927)) (lf 8781650092566125297806) (lf 2007157) (lf 3473785))) (node (node (node (lf 87420906365067) (lf 1144034160575987779) (lf 87420906365067) (lf 87420906365067)) (node (lf 135802505322647) (lf 115458787917846) (lf 135802505322647) (lf 135802505322647)) (lf 9076770979996205891734) (lf 1139548160517701820)) (node (node (lf 1253401) (lf 7600869300864496861228) (lf 1253401) (lf 1253401)) (node (lf 12819325103) (lf 137454926381166) (lf 12819325103) (lf 12819325103)) (lf 16980353181) (lf 3408159)) (node (node (lf 97318121824421) (lf 9298276008120105762874) (lf 97318121824421) (lf 97318121824421)) (node (lf 113263389532298) (lf 127556905664586) (lf 113263389532298) (lf 113263389532298)) (lf 68727060930605) (lf 3227987)) (node (node (lf 3288670225) (lf 127552744914956) (lf 3288670225) (lf 3288670225)) (lf 14027448465) (lf 2023543) (lf 3408255)))) (node (node (node (node (lf 40134926082057) (lf 1080956277062393896) (lf 40134926082057) (lf 40134926082057)) (node (lf 100067639189650) (lf 137448349712396) (lf 100067639189650) (lf 100067639189650)) (lf 119860996235410) (lf 66528440295481)) (node (node (lf 79724190736521) (lf 7600896307069098344464) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416622745) (lf 111060741341206) (lf 12416622745) (lf 12416622745)) (lf 14564368537) (lf 1148553160883421374)) (node (node (lf 1288081172555022350) (lf 9297978767246163886132) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 614467) (lf 9003074047650059616292) (lf 614467) (lf 614467)) (lf 14966972575) (lf 3326251)) (node (node (lf 1417261) (lf 130851011411976) (lf 1417261) (lf 1417261)) (node (lf 1062970472298815628) (lf 137454792163436) (lf 1062970472298815628) (lf 1062970472298815628)) (lf 1648386740367253550) (lf 3162467))) (node (node (node (lf 9597722763) (lf 1080959575597277230) (lf 9597722763) (lf 9597722763)) (node (lf 12148170917) (lf 6567779558648170446862) (lf 12148170917) (lf 12148170917)) (lf 65426915254355) (lf 1702428837122097210)) (node (node (lf 14161436819) (lf 6641602572536254922782) (lf 14161436819) (lf 14161436819)) (node (lf 4094124085) (lf 135250937036836) (lf 4094124085) (lf 4094124085)) (lf 138003676356819) (lf 3514795)) (node (node (lf 1315079681179164676) (lf 9298276004821570879540) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 57729259986953) (lf 115460666966066) (lf 57729259986953) (lf 57729259986953)) (lf 1941737) (lf 3424567)) (node (node (lf 1062952877763625100) (lf 129751499767816) (lf 1062952877763625100) (lf 1062952877763625100)) (lf 131405666967695) (lf 13577312605488510992464) (lf 3375473))) (node (node (node (lf 95118293049483) (lf 1117002666804314179) (lf 95118293049483) (lf 95118293049483)) (node (lf 101717107957927) (lf 129751902421006) (lf 101717107957927) (lf 101717107957927)) (lf 135804653068499) (lf 14020088509751603462204)) (node (node (lf 10256777044239291973655) (lf 8855274911780210950174) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 16980091037) (lf 1654858) (lf 16980091037) (lf 16980091037)) (lf 6241820701) (lf 3408153)) (node (node (lf 12215238823) (lf 9150503897146556252218) (lf 12215238823) (lf 12215238823)) (node (lf 1663051) (lf 8707773027779420438578) (lf 1663051) (lf 1663051)) (lf 16712081641) (lf 3408201)) (node (node (lf 855780697969049742) (lf 8781695088973470040072) (lf 855780697969049742) (lf 855780697969049742)) (lf 5436465225) (lf 68727329169461) (lf 3219847))) (node (node (node (lf 113811198713999) (lf 1144050653250650179) (lf 113811198713999) (lf 113811198713999)) (node (lf 9076653869361651826838) (lf 135249997512726) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 5973401685) (lf 69827243728959)) (node (node (lf 10268893321) (lf 8855247897879028072492) (lf 10268893321) (lf 10268893321)) (node (lf 12819292319) (lf 7748434241857140441124) (lf 12819292319) (lf 12819292319)) (lf 8523604059) (lf 3522847)) (node (node (lf 97318121824393) (lf 9150666041026793046100) (lf 97318121824393) (lf 97318121824393)) (node (lf 59928820162635) (lf 135253487173706) (lf 59928820162635) (lf 59928820162635)) (lf 1639378441600868396) (lf 3391829)) (node (node (lf 11879702697) (lf 91268860657676) (lf 11879702697) (lf 11879702697)) (lf 16174948553) (lf 69826975031351) (lf 3539327))))))
set_option maxRecDepth 524288 in
private def p24038 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1f2c38c819903821ecc3d087df0f921c2c1da84a90d6e19ec30181530aa215fc3b6c6530c9d1ade32686530afe1abe2db85ae876b072418f853d0f4e1e3c3bd876d0d5e1e843ef870b007a103c5f183690882110c1ee8383076a1dd43fa86b702a6001c0b78012977f0f3c19b47bb84a62ae43dcc03d063e1e9629e81398f421e9c3d287df0f1e1eec38586af0e5a054c10a8139000d079e29e8bbf0f71078e0f1831303cd305e01d8c168e4f1fd43934d11863a32a2687c67d0fc13436116813a8d971e3c3654d0b847e09042a54d0988920cb2469c8d300e2226a683c61b0c091f363dd87cc8fc71eec3f14d058552307a681c1a703350ca618e83289a03195429e863f185a1e8a67fc7cb0f712f1e3ee870102791f863208bc70fc11ac600386b10e1d33f629e80070d621e9a67dc321193933e61258bea8d5b1ab42074cf784a22faa67ac67d0b4533ce60d819c8f6f1f7c3db4bed807a2fb2678c23f01a12f3629e8bcd065133be0fc85530b8933b610380ae99d7144c34f426984d2088c17c80ec86b7100c10780b086b30d6429c835a99d30fe4273853a99cf03940984ce5880202ba671c1ef0b8117c62f884ef0ce9338605f842099bf1bd436e4cdd892a145c66dc3f30a750e261f283888da314b4368812499b3121c1a142c18582043266bc48501b203e266ac05109c60442669c31707fa018c0594cd189ba177c32f4ccf817210e420f4ccd80820dd2052c0a5030e00b2665cc0702a51ea63d4853c9993137c65a46d38f8a1e6c3694cc383f60fbc04c46f18f361bc237fc3c506f51b0e36186fe8ea3154414887510b891aee3f586bb1985331e2448cc585261bae07e86eb0219330e3c0842c998315141cf4cbf8bb60a3411947858f2a1e12370c7d50dc11d3e3a7830c8e431c843f486cc8f0b138429646bf8d7e1e1239ec7f50e791b963cd86e4997b010c0054cbb81ce042265cc0b9083932862ed8ca0996f14b404c86bd0f2d1b4637a87908d7b1af436846f58fea1bd2351c6a30e0132d607e86eb022132ce3958cb18fbe1f22657c24b0c0d1a8e3518ca6995b03fc05a80f0995700fc38f46d58d861b52654cbcd0a79329e3cf853c97db14f45f683648dd71bac3f486de8f831af43e04ca580b6002a3b1c7c30ec51b3e04e86cf19471aec37080fc80c301840054ca1858a197a64fc7d10fcf1fa43f34c1d983a054a373c6c30dcd1de60a1818c8d57103c00387790f761aaa64ecc0702a91a9612886a49937119419b4c998a3a14ea64bc4eb0231325617c812e8ad715ac31a4c9389b213ec6354c9189060a1c17585fd191f0c3431287d30e9d0d5e1fc835698d731ac08847998a5a1e642174c8d8082002a645c4d30c7a321e2968c870d113226296868d190f1fcc3c84c7d89d631f2642c2fd03fe055c0ef4c8385a2320617a831a85ef0bdc18d4c7f83fa06f263ec5110a7531ee287853a98f30ffc2ea474d8e9a0c325e0c53d1782066263bc003088a0c9a63ac45d066d31ce2dc85a098e306cc18d439b86d60e6a630cc61061931be361879c98db164c0f247d38d761f4a635c52d0dd61fa43c94c6998a2042a633c7e90e4108be171822e98cb030c00547998f261dfe3f4877e8e4b1afc3cc852c85930b2439247738a620f52392c4e10af606b41c487250f361dca630c74b0fe71fd43f946d78fbe1b5a117c2bf0502084c1868c61045d1cd63f4873498c708cc1868c618e6a1fa43a64c5f85ea317617b815e98b7151c0de4c598566099c1114c578ade18d239bc7d50e6d315629f81b898a70fe41ae4c518de20c3435f8752989f13cc33c4c4d82f20572625c2f5056931160658c4501a11c6e3dd871a9893067c0cc45cd8b9a16c2623c23f0441311624f8108988705dc18d4c418946042261fc2f9025130f63b48776987708fc10f4c398d1e185a61bc0b9001530d63fa8742986714243464c318fd21baa617c5c30ea30c343e087c30ea130b63e587e08f0f1fd43c34c2b8fea1dd2614c7150f631f743d84c27980e0542612c7a10a791b663dd86d8984702fc005475b8f1e1d6a5f3cbe706d11a9e3538006984300c40054c1f807207240ce4c1d97e21c2238fc0b700151ad635a871e98371c7460cc0070d631ac435747118d6a1c42364c7df0d91305e18e83ab17b51a963528154982b1d6c3c7870e8ed31f2c3b446a18d42001a354c719027a1aa438147078d6a1c1a206c3210819304e5f8871497a3001c5e8814098231e3c3bd4c0f8f761de2606c1cb0331302e3d283210a7930260a78c078a7a1c2c3ef87a0980b02d40054c03881a1ab63bc86ad17e930063bd878f0e5d2ffe05a80f497fb07440aa4bfb82ce054a5fcc25317d714f45f582188d4b1c2c352872b04312fde5dc872a97eb1e9429e4bf38e522fc63ee870097df2fbc5f5853c97df08b410b4bdf863e2f7a5f6cbbf0ed12fae3d28be98f761cb25f3c0070ed21f2c3534be5807e022a5f1c31f007a0d9a5edcbdb06d12f863c7876c97bf2f6c1b34bdd8e2e1a94385815097b72f1c3b44bd9849605525ebc03f013e022a5eac0bf04452f4e0038bd18e021f743504bcf807e002a5e6c7a10eb31f7c3ac4bcb8a7a2f040ce4bc98f961c625e3c6a9178b1e8c29e4bc38a7a2f0638c8bbf8f961e8a5dec15517771c5c5dcc7df0e152ede1f581f90aa6170a5dac1570319) (q (ReplayFast.packedGroup 6 0x1db63b684a906cd2ae655c89f7034e06640e480b7179e28da695c1c903312916522868a9a53103c1b0832c9a4f03fc0174d25867e0caa3b6c19b0b060aa43b64d238d821f7e61882c08fab2b8c1908bc5179214f45f08c2519621e543ac85bb007a1f7c67381c103ba066469187d50c36152469247d58c0a1f54125816102b934965b787a714c5348e1908bc5179200f46128cb119ce07040cc853d17c21e542a48cc91a43186c57447df807a110c3ef8adc9a3f05ec0a445e58c3617923efc43d0642329c3c9853d17c230943ca8549066a0cdc19c83a106d20d9420487df15d134763e5853c9a370c6c68cc2b10441345e14b827c99f7194432786950cca0c6a677c4a5019d322e34985ac98df075c0bb815a95df08940a4477d8126015a2ddcc8b0b7516f60d38c6e8b772e4455e8321194e2fc45e28bc90a7a30445f08c2519621e5401e8637034e066c0cc81c105ca16ec3be815f049616f23bec44315dd16ee0af815b0496058409d82bf0b7616f630386050816103c30d861d095a12ac217868b0fe61df22ddc43d087e110419a833706720e842ae855b06d2187c2de85bb09561c02604cc0902791abe35786008fab18042ac867b0b6e15e43ea85ac99cf057c0ad824b0c0e19ec2da85af198f0fd46634cd98742181c668c67b0b69322e6458ae299931814125815d02c215742ac83390af21f541994cc7841a1752657c03d0336066415481c1195d322e559803d19161d0e0d38742995f1ecc0af867b195d322e1908ca717e2069c5e28bc9007a066c0cc82e5038214f45f08c250f2a10f4221843f0882322c56e4cbf8c061abe2ac867b0d5d322e19a833702b60ce41d081610aba156c1b4813b0c3e16f42dd84ab057e1c02637c17118c3003c09e47438642309429e8bc5196230445e487970336066415481c10e8630ee125815e983b092c109815902c204ea3fac43d0fe91a8635386a117922fc43d6c19b02820aa43d64c0982c2056a5f9c1dd02b51c260cc83650b0207043844baf82be05740e08161175d2f1e19c83a106652ebe35481988cc7198c3274bad8f2e06642c0814f8382053a5b1c093001a1a9c362805696333064382871d16312d7e116821516b72fcc0a04b1d817609b41114b1b801e050258cc13d03322c5e0b081c102b52bfe008813c95fb186c55bcc2519621812549c0b71875294e2de81a30b01294607f80cc948b1c943fe4a0b86720cca504c6010aae19ec2db85ac8feb0e8419b47e983560e0c2c147df8c3617842ba85568fbb0cdc3eac3a106c91f2e608840a8f930e0c1b247c78aa616023e1c0bb04451ece35b85b509520e841b447ad844a08823d5cbe106d11e9e1d5832c8f4719ec25486508f433184345479f89521db23cec4e709911d460fc87508f370ba4645478f891633223b2c4df198d09a605d82688eaf0f9466c42c5858a32fa1c4c4db07110c9e18e832686570c741954365863e0d921b3c31f06cd0da618f83688d671d5c35946f38eae1bca3a4c79b0ec91bf63cd86fc800f1d2400347318e921cc236dc78f0db51b1e3c786c68ee31f0c3b847238f861c8a3c4c7d50f111e063ea87808ec31f543b0473f8faa1cfa009c7e900251e363f4878c8e8b1fa43a2478b8fea1e2a3cbc7cb0f651b163e586c48f2b1f7c3d647938fba1f1a3c8c7dd0f5514f63d3853c8a5b1e74296477b8f2e14b23a9c7950a591b063c9852c8d731e44296430d8ea60c32009c6b900251ace3608012800f1acc003440b8642102a207c321081d0cb618e832c8ebb0fac67747558a36339a3a3c2cf18fd1c661628cd085831364160435789360d5a385c2190e36066a384c5b7074216c2380c30d0a5a31bc3aa43b58ab6053e2db85b082730ed409c8b5b16ba2bf45af832102ce069c29e87a10f4e1e7c3ef878f0fba1c2c3bd870117f604f409d824b04b2003c1128a91135e02d407f80f1019e10f4211840a8273094c09c871919f62ebc5d681a702ce2adc0a78003178e1c2238cc13904a633ec58c413984a61c6409c8baf175a069c0b387b90006307409e413984a60c8429e8bf9032a04e238cc1c90382094c58e8b19163629141908bf90a7a0aa40c987a10f4e1e8c3ef878f0f961f243bd87b30e321d0e303840f0cf612a435b4719887a110c5df8b16876b0ed456a803d063e1d0c5b18aff02ce069c29e87a10f461e7c3ef87cb0fba1c2c38c870103322fec09e813b0382072412582590022003c1128a51152628243a389b08e871d0c01e831f0a7a1e8c3e58719033206740d181a90eba1d2e12b824f061a34543a5475d863e32723a1c03d063e07040e381c91562069c29e87a10f4e1e8c3cf87df0f1e1f2c3ee870b0f5a1f243bd87190e02066c604824b049e09640a6813d0276004400782250e86294c54a8a0b13661d1e05a80ff007e027c65680cb011600ac08a8cdc8e870afc18f875d081e12b415787470e861d5c3fa87ff0e6608c430d868b0c011d76221843f0bfa15742ac83eb06861d7468ac7f50e860aba604cbfb16811e963a5830c876b0ed43d28aba956f059c60447a5863e094c01e87a48f770c343ab87548f73094c0b38cca8e5b08640ce871b8e361cb21dac2530f721eec55b831f0a7a1e843ef870b04a62fe41da8d13832605523bac03f013e019a1dac31f17f20aa412987b9157a00f418f853d0f46) (ReplayFast.packedGroup 6 0x269c53584a906c21adc3278d090cf6194c542857f017a108421e86010a9e0c9a535c31f178a1da41b48c1707422f5c52547a380e615cc01e831f06be18dc5e28c25194e2f245dc8bf117063514594421d8ca616cc2db857e827329ac59c81a700e600f418f8139043a2e1c2328b2f1a5e2a9c1a98259178a30941998bc90ed232c41d0819b06d2181c15487a2843b0c7c6048bc304391ece05c841e843b11940d3803d063e066c0cc82a903822b145e28c25194e1da43cb8cb117e21ecc33d8607049609640a682530276089410e8a8e98130c7c5e181a7007a0c7c0cc8ca717e22ca46308b3706660f3c5d94b3786a626ea09cc31f02722f145e4831f194e2fc46128bb90f71198e3278679061e1a7a09cc31f178629ac59c8663066612540d3803d063e066c0cc82a9038216c42da85b707fe19ec349853b027212e432786530afe2cc63d88ca6827312540398573063e0d7c31b85f708ea3094658860704961f0c09c8b288cc70c7c5e183cf0776145c0d3803d063e066c0cc82a903822cc42288465178a30943b4879719621ecc33d86070c02198c0e482591449198e595861b0cc52cc60d3803d033201cc5d94a6b834e01cc18f8337066a0fcc598833716720c7c5e28c25194e2f245dc8bf10f720e8401e831f178a1da41b484a9034e2f240cc81c103360aa46128cb10f2e1adc33d860119920f3c15480731812186c53581c9166d2ce60d38073063e10f459c8337066a0fcc598c34f06a634bc5e1803d033606641548b309a5f2cbc4e086a318c12cc61e583cf176614ec25c841909de193a331cb310a7612e43314bb39652072452d47b9807a0c7c5978b911a5e1ee259cc31f087a2f143b483371792329c5f88c25177210f45d98b38999302e42104bb38bae15cc2a54b39807a0e841b484a9034e066c154819900e60c7c6048b39084202fc3dccb45165e1ee45c84b3980e615cc01e835f0c6e2ce46a28bb2981300f41d0836909520f3c66481c914c6193c6048a5a99932cc43278b29181317b420c4b0b87562ae63ad832c956b00f418f8cfc8f970c8c01e831f02d22f146128bc90ed21e5c67f87951962187c664861d02e501ce0398ab28e87186c6644169807a0c7c5e28c2517921da43cb8cb10332066c0e082a902be092c303867b0b36165c3a1836881231d6c195407382d200f418f81a700e6309429e8bc5194e32c46088bc90f2e2fc40cc819b03820aa455a87cb087a110c0488adc956b00f40d3831f0a7a2f845e28797179206640cd82a9182230946588795156a1f2e0e0815f04961f2a55ac03d034e06640e0861f087a110c21f89b706862da24dbc33502b60ce40b085bb15c51f7605a8bce8f97181c207867b0b2e1d0e254864d0ca615fa2ddc5b90ab501ce0d38169007a0c7c2dd8073178a329c5e48bf1033207040d3874302b605840c2813d001e2702365c1d70302056a2bec18506a6056c0ae83330b52098c3188570823706141a98333066a00bc1e5849908e901ce0d3803d063e10f42218447178a329c5e48bf1033207040488a9d16da01cc6044091866a056c1a981611a7501ce00789b7016a061407f815b01de00a40e081dd023602440cc8a5700e61b2c38e444184aa34121b3c7cb0e3905a60b48ac5156a18dc55c8b0f0396110401e831f184a14f45e287b719622f845e4879706ce0d940cc819d0952068c0d482a91a8e165469c8606888310f401e831f0a7a15f45f087dc82d32b1455c8ab5161e34dc0e5843d088610fc2208b051a962c2c19a835302d2268a55ac1a7007a2b1418f8bc5179206640e58ab915cd15f601e831f0a7a2f841b283a9156905b601e831f0b72309429e8bc50f6e2f845e487970b3e0d9c0ce857d0cf612a415486530c9905a601e831f184a2f146138bb9179205a40cc81a902d9352e18f8c25178a1e543db8bc90f2e05ca6a4c2930e01351e2be859f0ca619ec3264d37839600f418f8bc51792066429e8c11184a1edc2bc8d370b4131860b28c609a8b34bc09c4685839e066230fc4ad075a0da20b9c5b90686187c0d181a9070205ca30fc1cd0d0a167a1a1c5b9007a066c0cc857f0b020b940e284e1058605ce1bf87010ef6187c3b185570ab205cc1a14d4387520cb26a0c3650b32160269ec00f18311db60d3803d0ed9344e12c815499b3094c66c4ab99572344c5624d3984a61d2a694c4a906d1344e6948ab299b330945f58bb91a252ef63ac8cb119b20cb212bc7d30ff1093e0e48154838f2ef40cc416d87020dfc127815502a6071c0b68700849f095c12787009a5300f418f81a7184a14f45e28ca70f521d646588be118222f243cb8bf10336066415481c90e1234e469e8d3f1a522b7269fc333079e28ca69ec3391a7a0cac56e4d3d83821ecc1a9867b0c0e053469dc13d001e266269cc1a7007a06640e4843d08862b7419a843d063e0cdc1a983cf130e003c0034709807a1c2269bc361081d34d6254840e9827304c0cc4d05845a085255ccac5063e2ae429e803d0b2615cc1af84070c6e04e45f08bc517921e5c6968c251772329c5f88d2f0a9627bc05b82410016088401f8d049a6718142aa81529a0b34145164d318552092c1114d2f82ce069c5fd813b0336092c11282a904392ae62c9857306be101c31b8139063e14f45f08bc517921e5c696803d157134b601e81ab0706))) (q (ReplayFast.packedGroup 6 0x2f145e48199033a067c154831f184a32c42b981490a922ca40ae824b17061d2c33d86030c362e223a5c6510c9613a460e47438e86186c21e821c8347068c57341a9867e15720d1c7d5014200f418f8637178a30945e48bb9033206740aa81a3035233643a54d57983606622f1c19f0af615e45b48b6f0c3615642f18d5582c22bba6a2c2530429339e30d85e297cb0fec2ea47d580ae150c3ea4bad8706281211cc2391a311f562b987d51589028602b854301411c3610485d0824f1f3438640a3893211c2050cbad0382015c01e831f1a8a2f1429e8bc90ed21e5c3ad8b870e122d9c5c18ce70392049c52d83a10ae6284c5f280a3014217542d84d5381fe033a093c31f06ca34246a883291426296c550837d013e0ce401f8087005a019c0528127031231c2673cb8316520ed618f8c2519621e5429e875b0ae6339c0ad816102f60ed46a8c9bb067e0ca21dac3a1064a0ed26a7c1610496054a6a6c19f033535166a28ae69a9703fc0154d4583820c7c5e2853d17921da43cb875b0e1235146a38add06560cb41d08ae3067e27cc5eb89989a8f110c56e4d458ae61f545628d3b839228ca69cc2590c0d34b6221832a975b34b45d64d378ba234be1fa83329a5b150c02b4bb382fa056a5d6cd2f170e07042b985f7175a052c6968bb2975b0c7c02b8549184a32c43ca8b2917062eb45c44d2f95ce15cc3ea8ac50392070457385730bee28cc696c3cf06660cdc2d885b5092a31e41ff869306ba08341078475005203940464ced87fa33b2694c3cf066631e42d84d1b867210f419a4cfb887a0cb265fc3650af21682505c31f184a1e545e28cff064616e42dd8559067212341998d4b07421a0c2ce47b38742166c19b8557887a181a02bc05715650e0630e8a0b0aad01ce35a87bc80af01cc05c805700e632fc01e831f178a1da40d38797179206646a08383039e07040b487b3087a003c1c08420997f00f418f8bc5034e2f240cc81cb15892c6625484210e2b10f46a1407380e62b8202bc0571565046e20f841d08a21db202bcae70236015c38a8541034e00f418f8bc5194e1ecc5e48bf1163132be328864905a619e260ec2d90cf1302614d8630977b0eec59bc34b06652c66007819b03320aa40e0815b02c2061409d89c3044a08b436589aa8e2b015c08d81a70ae600f418f8bc5184a2f2465881990382339c21e854b087232e2365c0bf0441046e02b807302362c2210ec337066a0e8419c83650af2155a08dcb87034e00f418f85f7177a302408d8bc5184a329c5fa8bc917e22fa40cd81990552070458c8b3f016e2c74111821d1541046e2eb8b67023600f40d38baf0d962cdc38a8bf1028208941168b3f04ce097c05b8d1a966f00f40d3831f033207040ad8161030a04f44dd857d9a7a1c1208dc00f166e26ec19a811b08b215f2604cbbd034e00f418f8bc5184a2e0c5e48795196206640e08bac977b069c01e831f177a2f145e4819903821ecc0ad800f030a26ea5dec1a70ae600f418f8bbd178a30946538b8317921da43cb8cb117e2066438485bd0382284c4dd8ce702b6057c2248161030605fc550813b01fe09cc05a822506362f0e08980ca977b069c01e831f17062f146128ca716ce2e245e487690f2e32c45f8819b033232bc2de82a9038210f44dd815b066e060c0bf83a11a5233ea5d6c61b1673056c0af8161049632fa10ec24b04392c661168c1d042928260cc8215038230723dcc67b0496180a3d9c03d063e2c6238dc19b0e36085a02bc05715651c260d583830e111e8e0e08cd08d8b05bc0a946b788461eca351c0b9086e107a193c61b14110b2e1d08bac843b11245de4139865a0166254843d0841015e18f86a300e604e402c82cb034e00f418f8ac5178a14f43628bc90ed21e5c3ad819b0332070417281c90386015c10e8d2f143229845b68bd707420cb41b48d09087a12a455380bd0841087618f8bc50d8a1da43cb81a7007a2f240cd819905ca070c02b81c903820aa46128cb10a7a1d6c630821d064e0e062548369074234ec4cc432783821adc327867b0d26194c2bf85b70b620e845e18cc8843b069c01e831f178a2f240cc81c90382066c1548c2519621e5c3b48327095212fc1b483a1043a19ec34a8d37001202f4096808f14650c9e35b867b16710b2e2a681a7007a0c7c5e2853d194e1b145e487690f2e1d6c5f8819b033207041728b8717662ca45b38c6103861c244dd805707020dfc5098bd707420da41968329090213ec0b1c3490ec61dea02cc31f0f460c9c5e28c25194e2f245dc8bf118121ee202bc1a7007a0e0c008805900ae1fa457f83650b020b2c1f1816702c630ba604c1a7007a0c7c5e28bc9033207240e08ca717e21e5c3b48d2d181212a41b483a11a7634e22f9c5f30a9534ee5198bd713e534e60d38c611331087610e864a9a6f107421e86070496094c1118d3698130c7c5e287971792069c01e81990382066c1548c25196215cc35b867b181134de4d58a0517ae293a604cb390c9e17b42a54bc38bee10f4249860708f2092c12987c3065a2cea59cc41f083202f405f843d0c0e29ae12c8253151d0c9e18f8bc5184a329c5e48bb917e20c9c3dc476d897212fc29d4327834e00f418f8139178a2f240cc81c103360aa46538bf1184a32c429e875b0f2e1da43d1876d1a5a2cac59289ff0b7a) (q (ReplayFast.packedGroup 6 0x36f628f85210b6936ee2a4843a800f00e40034db987ea16a410185d29b6f146c0954db5892636ce28b853a9b631a3c3084cc78b5e16d4663815a9b5f130c1bc4bdb863e2f6a2fecbb90eb20cac2fe81529b5b010c1bc4c098c1a30226d0c5771b4136ae24b86329b530b541678315061e09f436584749b4f02f4233841c98af0a9462b4da585c60a043a64da3851a176c3114da183ea17026cdc5191b35367e0468d9d8a3603ac17f812c9b370c04307869a8b1f0b742c786768f5f05bc2ae87af02a536662378336992b146c64a4d97894a18d26cac4c306f2002420f4d938b8e16c26c8c4e709da107a6c7c535022a10dc06880cd053e042215dc26502b90ae615c830f057536360d38d0c82d310f40b44d8b82f605726c4c1ab14d5361e28682f30e01361661287950b7535de20884c6926f35dc49b4d83821e360666186bd0ddd35fe14984910c4a170c3e087d69afb05bc0a84d6386d20e846b183369af7094410a4d798afa31826bbc57711f133d63d8876697db1f4c3a941e783ce33d2300cbed0c0135d65fa8be9042935ce18f853c9ae301046024075807201d2605cc0f18151ab619086ac9adf010c0474d6d980e2ff26b5c043186d1b3e00d86ce9ad30eac5e64d67855a2faa55bc255156d35963e787f30d110b1e0bd802e80ab0b1c02a8c6a9ac710f420746018cfa1802598cb310b0535863c98ca68f5700f43d54d419a82085a3d7c7110f5d357e1258225043d35763ad83289ab7104421d4d59839605423d5c19d0f561c7264ec1cb19393556258840e9aa312c435646038c062fb63e68bf48efb0c7c5f6403380661df25b1c03316c5351e15680350e153506600840c9a73186c61287950ab932fe0068c189783072c5e04c3b8f821fea57fc03d06d129ae01a8198941706943d4870715fd27de074812c936f16ac34f47cb853618ca3e1c11905ae033a3dcc4f105a204623d9c4e509951a0e096812f0c3f02d465e461d816e311a2f1c2030ba11566181812e877f126c2498330875b16e4598858087030ebc0e78173807a0c7c5e28bc90ed233fc3dc416d840202ca0b4cc11081d019e02b854300ce028418f8169184a1e545e28cff0f2e2f2402b8b830b720efc2d0816d07420ea41d6817307022d9a1dfc31f0a7a1d6c0e083bf16ce0ea459c8d50877f070418f8c2519622f143b4803d02be056c12581610f66282c1b24067814205a418f8c250f2a2f143e18cff0f2e2f2401e8b831652296c2dc81cb0b3e16840b681990d060ea41be838302e6067c509861d007e019c2ac809f02de26ea1a1c1c11875064e05d822082d3178c0508169063e14f43ad8a6b15b905a60c981690356028418f8bc50f8633fc3b4803d068632fc1d08337087a0efc0b689f7146e32ac56943bf8f962b8a1a1c31f184a32c45e28769007a07040ad815f02c2092c3d9836514162b8a0b4c03d01420c7c5e287690c3e30943ca853d18221d6c3cb8bc90332066c6a082a902d20efc1d4836116d20d0c20743bf863e2b746848acf163a29d20c9c0a1063e2f1467f8769007a26dc1df8193197e0ea456e43bf877e26de01e80a1063e2f143b4853d182233fc0b48193197e0e8469c416981420c7c6128795178a2f2401e819902d2070421e89b6877f02846a38168832707040c983be8bc72b14050803d063e2f143b481cb19fe2f240cc8cbf0752329c3c98c250f2a015c2a48d550bc605b45b44d55807a0c7c5e28769039633fc5e48199197e0e8429e8c111a730cdc21e8ae3081e0d840b64d2187520d9267cc1610291339e17e827c99b314741e94a6b8886350a531c1cb184d0b0e161865b0fce1d323eac44708150d0e21f83428f8733fc3b48bc9007a0ebc0e787b9997e0662384c24b02b91abe0be815c8ca7094c0a943bf99f2057a1dac25902a502860508ae6827308fc36540a180ae150c09c80a115c6015c18f8bc50ed230943ca8cb1194e1e4c01e8bc90332067415483b50a922ba21dac19f0c360ed42548be30af215ec2ac8d5519cd0ed630d86510c9e19ec3298601043b178421e84230831083e28f812e8273028457180570a921f540e4831f178a1da45e487970e123094658853d0eb6070401e83bf017e002c107821d007e283c50d861b027202fc33d86010c0610f412584210c8e2f5210eca5714c6186c10e81398b6a0e8409c8368843b19ec34986950c02180c1da812f087a092c07a8a24841f015c2a487d503920c7c6128cb10f2a2f143b48bc9038215cc01e820f14c6186c3dc82a90336087421e86af029a18121dfc057063e2f143b48bc90f2e1c242a48c25196215cc01e8a3315d2186c1df867b0c06094c5358a05017a2f3a1dfc5b50b5e0e841df83690baa12a41898317056a1942107c3cf0b6a16c464d83330d261a540968c79041e02323dcc7c30f722f5259cc17b02b51f560e080570a920c7c6128cb10f2a2b146908b388f8716d42d786510c960eec25c85d5062e19e23a1c12d011d0ed62248d3883470b540fe831a814302840d18b868143068c1da831f178a2f24050803d033a0aa46128bb902aa092c12c825315421f0c59f43b580ae150c0d180a100ae00f418f87d5178a2f240cc8b2902f61d0c18f853d17061d6c5b383b51aa20eac0ee8a5a8e870c7c6128cb10f2a2f143b4854917061d0c5c447d58346028402b803d063e) (ReplayFast.packedGroup 6 0x34746078759081e3a6475084fd09a60cf419d879886933ac405c8ed11dce111418e8bf5184a14f468e8c0f0eb2103c74c8ea109560d8c24383a31a7a10bc1a487638ec61e0a773cb7d0a822dda772c2ad033929de05c8a769dc70fec7024ee1806a27c276fc54715a93b76559854715c93b6e2a48ab296232c342a28b109db306ac0cd4ed7971215245844ed5802200d40d28bd094ef02d453b4ed38a3e04b267dc3a119f53b465c48ecf8a822e0a766c68f0ca13b2e10586d29d930774663420984121752763c01113e535ee18e853c97ef35ec5fb8eb49d8702e47614ec599f2054a761c0b7167d3ac605c8eb115c13b061258dca9d7f094412746a583921a9275ec31d19f9383e2dc8e0e8b7b003c2de4eb1816a3ac22aec6190ab93aee75d8b9b0a7e2e4a75dc5410a8a2e3a75cc1c11a253ade1d8831d039e381a75ac1671d553ace34d8cc6980330042074ea984163aa2758ceb114e934d62228d349d6311140048d35863a34d2757c17b17e53ab66888ea09d5709440a94ea982b6057c14b81909d4f02d453a4bcd863a2f32752c27902b916f65e985bc9d47080418d4e9d80123a726ebc68f1bae3812750c44506593a7e0ee8bd69d3b027c5eb80891d370c0c0964e99888a0caa74bc52f0a6a11ca1cac3950a753a5674480cc9d2714443d94e73837e06140ad815d181239ca748c041072214ec1db83768f3b0dec1bb850f0f393a3e1e083909d1b0d4c01742d585aa06e2745c24905ae0332150c2a10c693a2614f849902113a1e0d38bae9c5710f471583369d0b09d40ed815e9d070c143094391871a0e4263ac3c118e9345e0af8d1702b538260c2815c9b8f186c55b410181fe0404073815d02be07fc0c84db386f638246d94c5d84c6371c0ae4c4b9896317415a4e818d1e192273fc18302b939f62d685850c9139ee30b8dbf0c2139e605c8437022a0342739c32f1ce60cbc2b883f50b52174273bc451069e0cd273ac3050d3939ce1018570836b13a433841b1836a06c418d4e69817e39a2736c7070e6239b2738c68f0c2539b6736813e9cdf185430984990a3211ca736c1610e120852735c0b71cd309bc10f4e67854a18d22e0c26d0b8139960e58d129cc70d341994e61808230da72fc0bf043d395e2198e569cbb0bd415b4e5b8886347272cc4e509da0de2708c41d09ca384272bc451083939561e183369ca70d3c2b0853b0a2616b2728c0bd08aa10cc20e4e4f87860dec6ea83769c9b01041dc838d06ed34d65fa853d181e1d6c19683a11a6a0dea725c0b91b8936d62618daf1b6a0dea724c353066935ee1168d7a9c8f09446ba4391872214ea719cdc106f50cc624c8330858f05ec1634d1d86423472245c48b1c65015627180548f3713fc3cd4e0d87be38326f2c17b1bc9369615f8da4899f07ec267413d802204f262dc29718b500ce00680329a130c74684456b854a15aa71ac4911c69188e24886229c7f02ec71f4e3785f638da62bc4a118ad365e1538d969813125c6044e45817e10722c7c4f30b1d17f62fe855c8da70fdc05745c18176087a267c3ef01321b4c2e044cd899e14bc2664c95801203fc6568c9501d9390e224832a9c8309e40af4e3f84e2087a71ec48d0a9e189271dc1fd03bd15ae24e856a9c7307bc2e14e378c8e144c34e4e3585261892719c0fd085e1dfc36f4e3188de0cd2717c63d1c5d07860ab81e09c5f0ba43444e2d80820de2715c3a117b538a623184209c4f0f241bd4e25816e088a2e0c1fb0b8135262488d489c4719f4303490b8036242a60dcc1b14d53886379810c9c3f385c37b4e1d8f6e167a647c2930922323a70dc7c50de20b0270cc6c11c2f30c40864e158dca03e2709c5410c6111363a9878908992fb6149849117da189220cc009098636bc20c84ed1c2337d429d413d834a04f26f0ce0b1bc134ae01c8d2a9c1f073c2d04e0d8902140c2964207840e02ca5adc1a716b6066a705c33507e60cda704c37907e20dea6dac3f11b2210846da841e820f041c0144e07978a33fc6394c038642300a702c68f0b592d6e0008b5b042d380e12881549c0319545984dff85ca0c326edc3f71bb537f614e829502b935de272850f1aed06fe1a98332837706ec18b81be98b70c6418a829518b605226fdc02f005237e624a84010a7511ee0fd83ef0b8511de23d853108ed37de1f484db0ea530fe14b81ff02ae063a311c2930c450be605f8df9044630fc17c812f08c237da6fcc0bf05fe03ac0978df78a2a10826fac49b09260cd2638c1af18e117c616c85f09be700fc0ec808705fe057a6f8c043078a0dda697cdcd1a5e174a63ccc791a5e17526f7c333066e12541ae4ded87920dda6f5c4970c5d37a6139815e9bcf11142054de5858e378e14c815c858f00a467282c69bc30d7419a4ddf860e1484097467789d219da6eecd1f052a362a3dcc7b90195376e100807f015d26de18289b69bb316b46ebc5b5040617526eac333066e37062878dc09ba716e42c04dd18a3615626e7c49308f137361ff85d29b9707740af4bc3848a2f0a1ebc46f01e108be0fa822e873b0fc41eb4399873a14dc1cc4dc98c26185c24b86348e9f147434e473f8e7e1d3a4dbc51d136d371e15180ec987b12c461e4dc5898610826e1c18502b5370624a8ce8987b0da461e840e9b7f0a6c2a2863481d70bfc075851b0261)))) (q (q (ReplayFast.packedGroup 6 0x14e448980151116223405880b3008e31ac2838503118a01f448a488b802a11f429c84fb192614b402386f301660b04485888a922711f448984fb0a5a1bcc37382c101fa0a2c478491388fa23f414586ea813707ec04d488d9226006c446405b80b600a27a2c5150a36338270ec5b91c3a3092781c0b51e05060e0bf818306353a4e20e8e9308411aa6354819a9e870d4c0164f4189622f6a60ac151182a0cb279fc3f307fe381279ec223043e317c166831a9e771d2c1104e11866e14447058e10854b09e40ae86150ace0a942f4849d0c693ce6125843d1a0d09c613882229c4f010c713420780ca081a390c72101392f760e48bdd1a552f665ec82229e6f058409e4ded808637b279ac1c10f553cce0e78cf28f9300dc3e44f3182ce04ea358c6b102a12eee5dd8c1e9e5f072461347af8c361eba5ddcbbb049d351e12a8d469e5b2f240cb4f2b87560ca26b1cc1117c2358a677c49d19dd03ce24f80f29e53338478284930a2e11e2793c26f1e4119ce3398679097213bc7824f258c6636ac791c49d08393c860ae81ff02bd07560bf81d502b53c7e24c849f08393c761a6802c8543125c1504f1b841602ca78cc2ad15613c5e24984ef0a753c5602084ca8f1b0bfc078812a84630a04109823080bf017c63244d586c21354360878d0969183e073860f04fd30ee2ca85c318761a2a787cf0f0cbd3a8e17e8ea29e2710242594f1182b609fa787c7eb0e6e08ca074c2ff0a2a04b4074800a993f327c3134cbb886a107a640c29919750a5614a8c809a670c8460c426199622ee43ac844304a634cc696423584c208d410f4f0d83b637a2614cc2903313c2e06580cf09e2046265dc49919753c2627285130a753c1e5768ae109622b7a782c0bf083d3c0672c8f008b530fd42d485e28e1b08fc71f458b8b161c32769c47708ea12541994087810e3b4c0454f0381fe03ba645c3cb19153c062498db29dff13942498c7a9dfb0c7c3d44419883237123e3c0410f8d3bee18e8c188d570c843554e33808638ca76dcedb15d1379618c8de49b1f02e46c7433189460cc207bc0e101ee085277cc0411c9d2fde5fb864a9413083463c4395872a282277bc2cf05691986330864881ef089407b80ce9deb150429f8a5298c32f4c6304eeb821214d408c4185837e0d4c0c28eea9de70f1419b43a380860e8a778c253049d06561288c2519fa2fac5dc819502a932ce65986048b43072c0a885530b413bbe13a81d902bd3bb628c8e749b2707746c94eeb82b6376c01647218e4206b2774c20b01613b9e28c86989dc710041ae4307860e1a7a2e3ca090b8e391a768cc111aa93a3607b8e8c9aa312c401e8d509c5705946654d519c563542758c69f0c913aa628c869c9d4339b43d444d389a61842732cc2517723992748cbf50f9a388a719c3c51c6637c2739c3cf037d068e6fe81a285f70bec34f4e47879e07742d84de788de2efa3a7c3050b561d3a6ebc2631cfd367e529854a9a5337646eb851908e930a66148580872b150c2a38c6f03ba34a21c9c3930729355e0d38198990f069c5af4c77879a0ef429d4c5188d20f3419b4419866e382c1e0841897fb146c0444bf789d2131a5ebcc07049d2f4623483cb066d199e3478e7d0c920f2c1dd86670a75041e0c1810693eb00d44fa45ef8bde192a5adc2dd0c952c1e00483a295e3101c0334ab7834e2ada563c7c7098212ec7484ab7839e355a529ce731c91037606e88dc946f0ab410c4a09977e0f3c0ee8dcb17e622ac7548d9e91572efc1e781dd1b962fcc6cf802506651f1e1bd8e8f06f10d4622b835106691e0e30d8447156d1b560048bbf03ba372c1e78d9d011d1ace6288cd48d0f09445fe44d38c2a0c043a743d186d637521a7c34f074f115c19a43a39be20f141998e33066d058e05b8163159d0e6614d863486ff2b3c05d8a748557111418e8cfd0a7a1d6c6088ea106c6103a0b1c36502c60aac76e433b9dc6375a155cea717a20aac2a184450ae6101c0b18eb1063a14f45e28d1d0eb630443cb8ea11d32350c3d3840f07420e8c1d3836306c2121c26984b119fa2b8c19f8a5315ce2bb4296872500ce1b5435987fd15d6026c02386871bae1a3c7028399080622aa155c163156509365bc8547160d058e0b18ea683432ba42a28ae482c70d940d08163158a0cec5fb837e8343058c19d822d088a2f4418e803d17de2fd43d48c251a3a35d417182ab181e1ad43ac8427084a092c126840f1d42057c25683a3038206640d0870086770cec75d437f95ca0d2629f8ae282c72f441a4831d045a058c6ba824b0f521c1c1bf83d11b1a05840ae80b9158d0f4618e8c250eb22f143cb8bf5181e1ea438384451d32103c7508361034e1f1c6864163869208b41bf836502c62b121bfc31d1c8d058e2228bd1069208b418e816307a200f43c1837f001e1d6c6a1899915ce28cc0c28bf287a3058c2228bd1069208b406a831d001200f476a878306fe003c3ad8d43142a2bc44ce8a3703ba372c04f8bd7010e0bfc1e8812c82c72f441a4822d063a00ec1d5878306fe1d6c5f08c1118ee0da46f38487095612b40b1437f834e1c1438e872f14122d6a1b2c0b915c1058e5f0875b063a00ec1d58c191a7a31dc1b2837f02c52f467588ade8f07069c01e8bd0869302e41a4833b15c10cf61bf8c868677111418e8bf5184a) (q (ReplayFast.packedGroup 6 0x18dc25786be81330b4416b892105be25cc04c89710bb6030c4aa83ed05b6243c0f9809d003622dc08980c70bea27e204cc2d1018625541f682db121e07cc04e801b116e026403682df12e60b5c490830f094a044c08b80c712ce121c26e85df026a25743cc84f90a7604bc1f888df0a16258209ac37d0af6164450b40c385b60b4448782df12e60b5c49082bd061e030c4ae84e10af604d429581750a660fcc2008961114607cc029851d12e206b436682c5013106b63f38c670cbe06b42eb8f52858b01b4038812f11bd0a267098daa82eb0b4409a8f4d12da030c295817508fa0b7c4b982db121e25742bd8591062e0b1428b850f0a3225844b789750c9a0d8431c8bb1199a02cc5108053114504d616882df12e60b6c48780c312ba15ec27082d712420a2409a896107e60b1415e84a30942126c24a88b712e2259c4b6828b0bb632842f487e70c4608ca162c1170a7504d614482d105be25cc16d890f018625742bd84e10b220b5c4908315057a0f740ba82c50e32197c65089670bae25c4278849b18ae18d429d88e90a86100409a89a5114600647a742c587ba1fb43f786bd0e4a140c285850909fa25b446f897512de1254275853b1bbe100403688a303e6014c04c428985a20b7c4b980c312ba138416d859105ae13e41cb87ef058a25b428b8288872f13e429982d105be25cc16d890f018625742bd84e105ae248415e83170cbe197465085d712e2315c47481f1026a1c4c1cb896107ba1dec39181ad008e014c05988a2872f14c4299852f193231f44ba863912dd0b1627c897309c21f9c162896f0a2225841ee86c0858b25cc27087ef058a25d43f287f30fce14c427c890f0af62484254864d0c721b041ee89610a3e237c17986890bee17fc2fc894112e21f2c2b7854311d204d459042c58a6213e4299852f19320a264b083dd0e49030e16882df12e60b6c48782d712420af427a83f9163e1cec27c8531072e25bc26b82c50186259c3dd8c630dbe189c4b684090d7618e44ba8c990a42258446f8cb70d821f6c1f188e911460a246698015004603f445b46bb89ae1aec32d46278f760b1416882df12e61cec1cb896f09ae13e458f84f505b6243c16b8921057a145c28d851912c2237c4ba82f3196e18e43ed865b11d2189c3f847bb858a0b4416f89730e760e5c4b784d70a6213e458f82db121e0b5c4908315057a3d344b6851b0a32237c4ba82f30c72196c3f287f10fe61a242fb86330ade23a4313c28903e21eea162c2d112e20b1428ec48909223d42162c2d105ae24844b882df12e61cec1cb896f09ae0fe427a82c50a9a242c2b98f48858b0b44162896705be25cc39d839712de135c2988b1f057a314c00a80c7116e189c3f5851d0cbd189e16882d712420a3465142c585a20b5c49082df12e61cec1cb896f163e0b6c48782bd18c6188c31387eb0e6e0b12313c2d105be25cc26b82d712420af438c851d8cb615cc28e4623851a1f44313854d062a0c5c099813511d206440138623116d318e26b87e70efe196c31c89750a3225b420484288e772c7c1fc84f505b60b4448782df12e60b5c49082bd0a7611f425184a10936125445b897112ce25b414584dd0bd20b14099813511d2188c3f3877f0cb610b431b840708121afe264896e8c470c5418b87d10dbe189c07e854d002a06422f4c73b0e6a1b9435f87d101f210b42238622872f0b446e0896d1e9a2c7c27a82df12e60b6c48782d712420af427c85310a261454288897511be2584179839712ce137465b85e912e21f6c474828903e204d463147db87f2330462b45e99e9a0b4416f897305b6243c16b8921057a0a342fc8da30fb21f6c39287bb07c607c445188e9004a334a1cbc3970a8a3d2a061c49b018617a41cb40c389ea0c5424d83f90a7617a421d80c30c612c7e1fc84f505a20b7c4b982d712420c542eb85db0bbe25c44b3849d0c620e5c29d843b0187030c390c45f08411c4e16888e9002a0b6c48782df12e60b5c49082bd06fa1c842c88175116e0f6c29583dd12c2052438985db0bbe25c44b3849d09e2326463e864d12ea25bc31c8b208e271384144865f19461faa0bac2d105ae248415e82db121e257416f89730af61c8445b828b002a13842c883151eaa228c2008025029223a40f8813502ea175c78741758516005458f85db0bbe25c44b3849d0c6a18c4278853b0a9a13e40ba843b0e26117c392848512d93d562bd84e103e6014c04e86cd0fce319c32f8ca1035a175c4b88f53826a315c4744721802a009c01188e9114607c409a83e90e413d361688f528e43014c390451d85a218e44ba82db121e135c27c85190a4214744b688df12c23d3465b8f5388fe12147a8c9671e9f031c45b4f4d8a6613d41cf4cb7808e018c45181f300e20f8c65b4f4b89ea0fe47a4c113073d0e5e27a83f90a7610ec08984bd072d0bde16682f6881b2fa460787e3042e10342ef863e99530bf40d1463b8c76066a3d1c31d195234b20e3c03d038d190632087a30339336e2508cda9e8f26ac6ffcb41193f0cfc59d4c938ee21fb21ddc3bb0a75306e0d28011183524561f484e1013219743f386cc8f1b1e340974913851603f2485c28d1942176c64f48ed8b261a2a462c4fd07ba1352461c2910aa2189245ec0b1118601f403f88bc9187230c03d88ec911b07bc6ff488b88fa) (ReplayFast.packedGroup 6 0x5d429d82d905ba008c45a804700d20054012809f11ce0a3c16e82d9057a0b7c45c878f11f20c3c08786e90dda1fcc37a878b0dc20b1445f851b025223ec06a848501f50b1627c82dd05a60b6447882e70242048c06c88fb0a2e0b1447b406982ea14ec011831700d202c2144c4f911e2146c45f810b85ce048a034c03f09f20b7416c82df062a034c034835718a20f3412e88f7066e2404085851b117d008e18a83170046310405987dd016105d616f82dd05b222e418a82bd09e613bc08686ef0d7a05d40698023051105d645c88f5111201441f480d302ea0a2662080b501a105d600a8027013a07dc473405d803e0b7416c82df11720af470f401f85ba0b64103810b11ee0b4c47882e705be22e415e831709a2149c26f84e309b223e447a88fd0a220dac77f853b11f6127c24d88b511e6036414981210df21bd437087a502ea005400d801f1112239c05980b100ba01fc00588eb082a07bc26288ff0cd2158c5f2420785ba0b4c16c88f105ce0b7c45c830f0a6614e410384e309b223d447e8ce907fa0fec1f888f3111223fc47b854f00e2048c37d87c108f6164c2ca89050c861a72103c2dd05a60b6416f88b9057a387c1ed853711e20b9c091820718621b04246848311e623ec66e840111ee01c4444427b857a23e42448e1882170b7416982d911e20b9c16f88b9057a0c5c08588fb04f60a243748c310fe61bd43c5812300da01c444480b1002a0b1447c84890eca1b0445a83df004623ca162c2dd05a60b6447882e71dfe3c5c47e8519120a0a9e31e868b075e12d213dc2d905ba042c47d82df1172137c13d849311f10a2616c82dd05be22e4103c2bd0219042e16e82d305b223c417382df11720af418b848302161bdc37a8c310512043c35c804707c20f7447f820711e90a2618b82bd05b20b7416f88b905a623c4173810b0df21e24241830f09be136447c88fd04f614c424f849b116a23cc06c8325089e17dc2fc89050c861a6a13dc2dd05b20b7c45c84d911fa134413d853a8217120c091812100da01c406c8889116a02bc0588021008e005401188e711e615541ef8325068e1d7c618810a84f70b7416982d911e20b9c16f88b9057a0c5c287851311f6241424185f904f630cc3fb87fd18621bf4091806d00e222240578047021509ee16e82d905be22e415e83170b26165447f85d10b1223d427183dd1c3109762f38630840f13cc0f8c589073d07a61f286c11862043c0238051015e22220c9c9ef03562aea09ac27b032609fa092c3e300e2142c368411f9bee1d843ab40e981c6148409640d789da030e1fc853a814f0ff4103409b894a0a9c318409989ca104426440638c12125c144404d87de026a024c2df05ae0b6c168892112e6243c06189550092228c026896700c602642b9857b12ba13d41fe839e81330b4416b892105be030c026897312ce1c643f5878112aa177c26e8487085d018e023806312ba15ec1c48c930e31013608982d105b6243c04c81e9123a0c2c02680491146030c4aa82df12e60c5c18780c71bb622dc4b083df072e035c46f807b015e02b41fe80a712ba1b843c240d7861e0b4402488a305b6243c04c81e9123a376c4b08397018e22dc0f8830b0612013416f897305ae248418b80e912da124c06b80af00f2319206bc855062a0af41fe813512ba1fbc3a084e10af6197c65085d712e218c460485f71282035c613825c81d30c3c168804911460b6c487809903d224746ed8961072e030c4aa83df018e22dc1858309009a0b7c4b982d712420c5415e831701b20c9470a87ef01d214e41fe895d09c215ec35c865f19421e1c2eb8971089e17dc31840e981b202bc059806d002a049466f8174813313c4168804911460c5c187809909f2044c1cb896107ee1b4c29d807d09260b1204cc113009a13c416880491146030c4aa82db121e0b7c4b982d71242031c45b809911be12bc08f4099862e0b4402488a305ae248416f897305b6243c061895509e2013406388b7013202bc14582bd00fa01dc03d8961123a0f7c17786e50dc20c343a982eb09ae2504074896e85df0b4406189550092228c18b82d712420b7c4b982db121e13c402680c7116e026405980151225026614582bd062e0c3c1ed83fd026a02644ae87ef023e138446f852d0dce029c056807b123a0bac1788941073625d2053c533002a029c07d80d50261047e3f782bd062e0a2c18682f305da0bbc4ba8941123a376c4b083df073602cc00a811e87370c5415e85330a720ff44ae84e10af610b432f89710bae182c318411f857a0c5c057839b00da25b40ba80d90dba1bd408f44af809a13c416880491146030c4aa82df12e60b5c49082bd062e1b9409a80b3002a031c45b828b02ea0e6c4b6413587b60ff409a87248737124c29d8eff0a2e14644b7896112ea135c1ef8d8681330f6c1fe81350e01013616880c312aa123c7a7404985a20b6c04c890f009201341cd442d8e4a1fbc3ec82bd061e0a342ed8da30e02196c2fb867f0c6e1a6c4ba439b90aa33f21cbc4f90a06142c27e896d11be25bc3418d76858b25b428388de835b0fc41cd417581b203ea09ac4e112b9026604c82d1018625541f682db121e07cc16f897305ae248415e8117026a259c06388b7091e0a2c36741358d9a1dfc3f386bd07da121c26e85df085a1dec32d840709f2))) (q (ReplayFast.packedGroup 6 0x23ec24c88b50246143445f8d9d11de17ec71a81299c2e1f42091c2930ea6352463586e103f6011c07e8889002a02ca07dc5050bf21c943fe87d90d12188431b85d70ce1025616e82d9003223cc02588ff07d601342778f170a7623ec24f85050bf22fb445a407f8a9a0b7416c801911e6012c47f83eb009a03ec274853b024622d429f80d300fe241447c8f17093a23ec48085050bf22fb203fc2d905ba0064026804b01f613a429d8123116a11f404a859311e623fc1f582df11720b4c47882bd062e034c48282e900fe18b424b867111f618dc2828a4480ff241417485930a9a23cc47f83eb12020a4c61785af03f6222403f80b1002a1d92091c47d0b260b7416c88f311fe0fac16988f1094a1264480853f11f6034c48282e90a0a17e464440fb812a153416e82d911fa048429f80fa8243164c16e82d9003223cc02588ff07d6013416f88b905a623c415e83170a7613cc27788f511f2121c03e89050b5623ac70d8e3881f70b7416982d905be23f404a83a10b26153400c88f3009623fc1f582bd062e14d423e811111f2048424c88fb0a82102427d86710d7218dc07d412191f211f447888b911fa23cc47f83eb116a222c16088fb0dde30c424b87c10d82240423d8e390a021d9444480151179044616e82d9003223cc02588ff07d6013416f88b905a60af418b8f170221025616e82d9003223cc02588ff07d6013416f88b905a623c415e831711ee14fc04a88fd00ba13bc78b853b022323ec24f888b1169025606985ac80bb23e424383eb0221012e02682dd05b2006447982df11720b4c4788317012a2404246804b120a01742d288f707be16142ea80d311fa044627e8d2282171bcc16040d389d2190c2a08670815f0ab45b9405d862e0c3c34e86690ba1012e16e82d9012a240402682d311e20c5c17481290a76012c47a85890baa17442a6859300ba3c5c24f88fb116a14142fc868d04ae38d202ec31705ba0b6402588f50b1217442c985d50a9a0134094853b05a623c4174801911e60254480848d00ba23ec28285f90d1a1fe43e986250522158c473405d85ba0b6447c858905a623c417482df11720af424c88b5015e17ec4778d9d117e143402e87650246005400d806d06b62222057c2e91c6a1f3c3e887f3186230cc160811111ee23f402381ac80970134094853b05ba0b6416f812105ba0b6400c88f307ca013416988f105d20254480848d05be22e435c87f30096164c34685f911f63c5c13d404b82160b7c16e82d9009a00644798095120212341f286b90fe604a429d82d311e20ba418b85d10ba615cc2a6804b01a61a32025c2dd05a60b6447882df11720064479848d07ca1dec3b887530ec20c5c15e807d0cfa2fb405788b511f6127c47c838906820e14025832517b5042e16f82dd05b2013400c88f3012a240424683e50d721fcc094853b05a623c4174868901a717e4069407d87ca18f446284ff03d223dc296806d0de61b0c085810f117e014403e888882530b7416982d911e20ba400c88f3012a2404246831709e619bc27488f50ba223f41f285930c7a13fc52240af85b2013416f80ae82431414069c8fb015f3c5c04bc49901a5025618b80698abe16142ea404d85ba0b6400c88f305be22e416988f1057a0c5c02688f500d214c429782dd05b20c54243848d090223e448088fb0bce097422f843a80d30f9427c81e90a5a01b4361810b117e1454290851f11fa241447b863d09a9013616c82dd05a623c416f88b90a6213e4297801911e60af418b804d111201a445f82e7012a1ffc04b852d07be0fac47b88ff193214442c4890511fa174431e88ec812f14c427c82dd05a60b644788315090e123424088f9120223ec12e850f0a3217dc47e89050c7a1a2204ac2bd062e1bcc361810f0216011c03680ae80d3147c28d88f711f63884706404d85b20b7416982df1172006447982bd021a0fb447884f90dd21bcc02687f30f16025445f807111ee145c47d84810a59006616f82dd05b222e416982bd02ea01a44448019021a23c429d84f90dd21fcc37a878b009a025445f82e700e2048447b8cdd1932144447d890511fa18f434484470965025627c85150a42147c47e890511ee0ba4153404d8dd21e2c37a87f30de623c427c828911f6042c45f85150a42147c47e890511ee0ba431e868907c612cc21f852c80330b6416e8069111205d416f88b9057a0c3c298847d09421254251890111f622d4149808500da006465a80fd008e014437188f50d7a01340f888fe810b043437686e101f2335c06a8131117d006616c82dd094622d425089010526125447d82df117211f416988f1062a0af418b806d0032025404b810d0dda1bc461886e1061a1b0466b82e50a0622fc475808511ed006625188b50032239c00a84a112020a4c24a88fb08fa044437486ed0dde1c9c37086bd01f2330c06d88ff11de15b461f818f1b9a23ac0a5859305ca07b40e9406985be0b7416c88b905a623c415e8317004622d4034847d0942125448088fb0526331400a80b30162011c08886ed0de21bcc3708cd7117e01ec03e88eb11ee0b944468503061a23fc29681eb07ba239c47a856d0b122f92034c2d905ba008c45a817505be0b4c15e83170a7601a467280b300da005401288e7051e22e4375810d090a1ba447d86f5051103ee3c584b280d3) (q (ReplayFast.packedGroup 6 0x222447a801f091a120448088fb0bce30242b588ef11ce0b8c0fb82830d65007e16f82dd05b222e400c801b11fe0fec47a84e307ea23dc201888907fe23cc29983db057a3354379852d1c1a142427e88fb120a23f432180988037006416f82dd05b222e416988f1003e23f426c801b07f20fc447988f7009623ec0858e0c80970b7416c801f11fa0b4c47882df11720b0416e82d9003e23f400c801b07e223dc27e83f911e60b7c45c84d90a720f6c16988f1062a1ba461887f30d821234480825d00c617dc717890480370b7416c82df1172007c47e84d900320f6c15e830f11ea012c27d84fd0a0223ec47b88bf07ee0fcc44488f300a207ec0878d830dde01b435e8755013a006c45a404b85ba0b6416988f105be22e400f88fd003214cc1ed830f0096240410388bf09b20b0461886c10906124447d88b501ca04b2025c2dd05b223d4025890505a623c416f88b9003e23f426c80190a720f6c29b83150bce018c47d82c118621b0424288b50182108421d404b85ba0b4c16c88f105be22e400f88fd003214e418a82e90c7a13fc025890104ba17dc34487df0fed012e27f82dd05a60b6447882df1172006418a82bd061e081c45f84ff0c7a0ba426c83db058201a43748c310d1230d436085f70bf60abc24888ef042222d4071827c803f006429c853705be0b7416c88b905a623c400f8901009618dc33486650c862414174805d11ea138c0268d5b11f501a627183db0fee1ff4618872519aa1234444840111e501761ed83fd07f20fc444488f311ee07ec2a785091875012e16e82d9003e240400c853307b614dc187804b07fa0fe41f8888911e623dc0fd848d0a9e17b433885730716171426287bf080e10443c388fb064a140c22585f70bf21a6c482404b8bda012a026c48300320f6c29b82dd05b20b4c47882e90bf2141407d8c890a9e165447983f311ed012e16f82dd05b222e447a801f1202006429983db0a6e0b4c4788315057a0c5c18786710ae6012c34d890505d21d4447388b909c614e41ed85370a7e151c0c8843b0172104406588fb0042120c282888900a231aa025c57311ea138c48085390a660f6c29b85f70a7e151c21d841111f6185430884830d3a164c08686ed0dde1f4c3e088c319c6239c5da88ea803f006429c8537062a179c31a801f0a7e19c200fc315003214e412e85f70bce18d41ed853705be0b7416c88b905a623c431b8643120a1594174843b11e6101c20888fb0902141434487f90ffa1e24392844b09c60c9447a83f111ed006616c82dd05be22e416988f1062a0c5c00c84d10a4614a426f84d911f223f4026890505d2007c480849d0bce14ec12e86350a2217dc2a688f700d223fc2ca868d0ff61f042e181f90ace239a00fc2dd05a60b64478804d120a0ba416f88b90032136447e84df11f23bfc47d84e311ea148c26882bd062e0c3c00f85f9117e145429d849b093e22d402e88ff0b122f94025854d0c6e359471a405d852623cc47d85f911e20ba42a78e3d191e1f3c0fd81ef0fe62224475868d00f631b2025c5890095013616e82d905be22e400c84d911fa138c47a84df11f20c5c784849b093a127c4798901116a013447f858901a62f92026c293061e0b7416c82df1172136447e85130c861a7434d85f70b26137c47c85290a9e38f43eb87c10b7e15cc025c5ed0369006616f82dd05b222e416988f1062a0c3c00c88f3009a012c47f807f00fa2414042853b0cd613bc33684e90d3a18d447e89010a9e048402e88f6810b0b7416c807d120a01fc00c88f3009623fc1f5804d05be22e41698315057a0c5c187853508fa025424b84a511f622d444586430d3a1a6c2c9860b0c5223bc33880db050a151c07c80850dc6372c3e0818d176e239a04ac2dd05b2025447c847d00fa241400c88f3009623fc1f5804d061e24042a780e90e4a1ae43ec87c50f16025c47d81110d3a1a6c2c985f70b860c2c312411185ba0b6431b86431e2623f204bc2df05b2025a074c2dd05b2006402588ff012a01f4482804d05be048c16e82d911e624042a782bd061e10f427d85030a0e129c47e88f7117e190c34e85ab11d607bc64880e911dd025616e82d900fa241400c88f3009623fc1f5804d061e3c5c24e8111093e23ec4808643116a153c34e869b0b2617dc6bf8bed03de140c47585ab11ed01f616e82d9009623fc026801911e601f429d8131093a24042a780948263013403e853b05ba0b6400c88f3009623fc1f582df11720af40ba890104f61414091c09711f501fe29f807f05ba0b6400c88f3009623fc1f5804d05be22e415e8123120204c4482807d0a7605d623e849711f6141470c407d85ba0b6400c88f305be22e416988f1057a0c5c27984ef09d223d447c88fd090e01f2098c30f0d3a1a7c335862b0a75048e03f854d05ba0b6400c88f3009623fc1f5804d05be22e415e830f091a048c48280d30d3a1a7c47e866b0bee14ec098839f008e043c3768c310fa61b0471a84fb116a126447d413191fa0c3c34e86370d3e123415e831711ea231447b813103d236b41a78cd8826323f427d850111f622fc22d8457026236b41e9412385ba0b6400c88f3091a013416f88b905a623c415e8317024614ec27984e911ea01f447e412385ba0b6416988f105d20064479848d009623fc1f582df11720af418b853501f6) (ReplayFast.packedGroup 6 0xccc736867b0b560e843de85a3170d157e2628ae30a8214fc2af856515d22b9468281a70e561ca436b8bf115d226646868e4902c210f474680e08acb058c56e455f898a2b8c29f8ae5001e15046438ae88aaf2f443478bf71d9914b65738ae51c0e2b8a295c33300120cdc1bd8dc106ed14a601e8ee48a4f002419b8bfd0111121629384851495149e0e481cf165d08f611e80d08a4b12dc29d4523845a05c228ec46f1b323c0c07f851f0f19146e17982228a070cfc0b787950bf90bfe17f89f683e707cc0298914841f0204107417182e21406007813e854317ac15044ff806a306a250c3210f05096e171825a88e714cc2394073807201ca177c31d05dd01f6250807c85230a5c14844fd993e26aa27dc2050ef113e618e8cbe89c700f46ab428f86220a3a225c0b90895137e01c868484af02dc12b4235816e08d226cc3cf066508ee05b823a879b0b4c1e640d78936035a138c0bb04e10c1e290830689ab0d2c72944d18c2a14643094401863e00f45f340258802009477444cf810a3ac2262cae30a862aca25ac9b514aa024c506425b8426096a217c42f034a069c4f544b38a2e14642da44af80e20afa253c5170a3216b2248c3f50b6912363478dc8890b072c530448384a60954544411f890e047a240c4570a7511ce29c80ff069a11ca02ac3dd00a90afe0298579099d08c615f82e30462084c68a873284370b8c10d447f8eda108217dc51905f511ee2738c7a88b71ad460f4091812235ea192c0bf0ede1ad43b38bf1034e1eb2137ce6904de0c92227c50f08f214d4265426584ea099418d423d9d2a107211bc237047a0c6a225c2410872033a21fc4c306e510be4f381ab148d10b623183c119b60cd220ac3fb0b15100e0218e4e875b0c7c1c183ac87ef00e40e78ee487e7032401543ed863631c40c3814887d30cfc5e64087807e027c04341e183fe0bf40f0408b8072355a044c0891d36022a039c1cf0d0a01cc63943d9863a2c121e9cd111c850e2626d84870ef61dc41c443cd8c8a19da1ddc0bd04da0e6e192821e872f00dc5ef430b9b6215141858c38870f0c84653438583a2381a1adc3731dfe0cda1abc0bd01f10d1e72f832585e62f52186cb171c0d0c2e29f8c091e4636fa179c2cd18be3c84179423b84763462184c0431b690c0e6b085e485e737f418d42f18986333a177c53d07622ae2175c0ff01d90b9e2ae861485cb0f2c1dd42db89e210ea16bc221043e0aa41258bba858b11bc72a42c38d2e09d46e442af855e0a0c11f82a70442087c62282f505a2320c2a382910292056c0d78c7e8583365c73742af847e39aa153c23f0b810a960018d68852b076c663830102bd0a4e00082ad0e350a46621827e851f0c4c133818e85130ebc7034285807a27d2141c25f189909ee29c877284e714542ac425d80861bfa12bc2351cd609bc793822305ee057a124c46301c9086e15f82131b4a1d14157420780822b1a0fcc2cd0529008e200802281ef1b645f480f683ef01046da41f1883e107425b84530a7507be0e58a6a83db099413a8c7083d7082c05641e984a61b120e9c4f5019906b619a8f0301de040c1ae418d84f239042ac80f482eb37a4139830301d904c607f81288223040406780cd1bfa0442094c02f005210041aa412381fe107c20e80cf019a118416b84eb04920a746fd412182023a2c067411185ae0922087c5b1009a16b2086c2530f5d042e1d48d5d1ae503ee23382a51b4d03e623280e481d71f0c06640e99e02107a072ce110841036e261841e81a7086c2f740c199c23c04782409d863e0e0c70040998b6a0cdc33d8556812f1a3c2d7409585ce0b0a042c2b30ca20c04111407f807e04ba03ec539092e0cd41ec407b861e0c5c0f2406998fe07f418781e4809b0c1434d404b86261a6a00fc20d0ada373200dc4870f31006616e82d90032006c47c82bd062a0b4c47882df1172007c26f83db1c320b7416c8019009622241fb88f7080223cc20188ff05be22e400d88f909be14cc18a82bd061e142428184fd120a23ec47e864300c6366c34d890111de17dc14381291c79012e00d801905b20b7416f88b905a623c418a82bd0096013447983f907e60ffc47a88f711fe0144284850309fa07ec48288fb11fa190c0318d9b120223bc14382e318d1013615e831505be0b6416e82d311e2006400d804b1172007c47c84df07b601a408686ed0dde1f4c3c0877100f623fc03e88f707e2013447a805108560e1c256803b17b501f600c853305b20b7418a830f0a12140c27e850b120a23ec47e88bf0c86018c075869b120223bc2fb82871c7901ee15e82df05ba0b6445c801b11f2137c169801911e2043437787710dda1e0418a804b003e0fd41fd88f711ea142427e8051120a23f41c4842f0c8615cc2eb81b480d30c3c15e831505be0b6416e82d311e2006400d804b0a660f6c29b88b900da013447b85090a0613f448288fb11fa190c0318d9b0d3a24044778593050e0b8c02e88ff07f637b4265405d83f6153c617404d87e20fd447a88ff00a2360466a404b9172007c47c84df07b6386200fc8f90a721494243848908fe23cc48088fb07f20fcc20083ff00c623d447b888911fe2414174859519aa1ba437787f30f821a3423d85f70a9a18ca00dc01905be0b7416c88b905a623c415e801b11fe0ffc20183fb11e6))))) (q (q (q (ReplayFast.packedGroup 6 0x1841828ceb0b4e07742c985130c6e07fc18d82bd020603fc13980f5014611c46ea8569004606440a281cd024a1764465893b112a12bc4954125919224dc448892900e207ca030c30519d6169c0ee86470c8602d40ff831b136e055c20e845501b60d5c180876d01da03fc2908061080a07ac08980d080c30184022800a80c3044c03082e080bb0c1467581dd0b4e0f7c32185930c8e02d40ab8939127a24fc491891f050e0b8c263812506ae07fc18d82bd01fe1484493854f00ba30bc44b81f503d6329448145218ad20d62092c15703fe0c1418d80b50c8633ac0ee891f098e191c49182e30912144c06a89b7020609cc07a80a3119a11c46ea8023125a225c26d8124898f09cc07640f184e6028a04dc6310136125c07840a381da028c07a43e381a2045c26343df87c20f7c1f18925004a224a079c49301e50c1e183892f1266176449a43078a420c1c4bc45218bba177c4be43078bb625ea180c521060e07742ac40d385662f54365830101a61d2a24dc4430f4d10e672c849b0a75080621c82008bcf0a440a4413b834e04ea2f2c08b1841174e0458b39047e347c3a38220855f022c15745d18d4614ea2e4c3ff0665171604580e48b87059c79740999d7202622e0c24b067916fe18e8449067a092c57e45bb942e14fc50a42db81160b6a2d7c35f00890b9e21e82e68b4b094407b41238846048a2d1c6b50e6208541128c491a3d0b6e06780cb1bea0b6a2bec08b04910f360e48d7c8403022c20f85450a8208841e6829a80f300bc01480790402339216cc0bf0ce60b6468c42b19d9a3a0415886728adf307c698824e8acb3944098455f811608fc06787b9044114b6185868f1c0a114c73e85c90ed914ae0458c8c8a4f0694630451b8116002a262c08b197912b6136833c853702fc20e8e5f0bea0a6c3068f248957146c10f448b81160cf479c80e488e30ccc238406580ca33b2213c18302b510260458299053e087a1e5c03903921ac21d7c3af039e1eaa1e3c4390a950e9630d8602867b3c840458f3d1bfa087a150c68f18720a84309430d87523422151c5dd0c090a260b78d5881bb05740af81610382037210bc3c70a7507360e68217122e177c48d42178bba176c48c41cd920624042ec88f8825736dc095851f066d06861518de281bb381c5e38d84812b186c223825519661102045c0b90b4a157c04580951589022e1b28ea7064209440458bd7146502562af809515ce0d942b281cd07960f0c0458a3300723a9c06a8211042e04ac0d08adf01ba1cbc6b184a91e0e3a042ab82d3189503760458a33007208441448aed05723c1c26682ad187a037451b42898422155c1548c4b05a60864740824b09523cd40af41a195be022c519803915d6111c2508c3d03422bc45764217874207360e6809515cd07362a683651d4e302c06a81cd087a0cdc2b241cd82c6002420784a906f63c1c56e8333066e12540e68ed31e7e199c69441cd8a6614642878e7d1a51037e18f8288812b0d9405a8a75016e2b3c2d28321011628cc06f81cf1c0e068404a85a501be0c840458a33039e381c76e822d0bae153419080390a7a34f42508bc51aea26645758cff0496168c73f867b1b91037e2b2808b14660e841d7852b15bd02562af80b5158a0c840458a330f521c443438a748117159405a808b01be1b54573408b881231442fb856f01be1b541d2854701162b8c10b8095063e3b741b28edb133216e41868d73178a00f4213842519fe358c67e84b1095a00344f9857d074214b43be859d039a0cf2204c0b7159e022c571809506ca29d476d84a115d50e9604a8ab2811702542a68543150602dc045421781be3bd410b42318a82294a10bc095042e3b72113cb0f0a8e2e6210bc0df0daa2b9c57180b7159e15bc2b980df0daa025418f8ab3167205ec0e0815d04960d9453a8edb0a5a35cc1868e1d17d600f425083a51ac610943cd41c5961e15245d040df898a2b1204ac55f098a2b1405a856f007a0d9418f81630b4a29d456e854d072a2b9c6b98efd178a1b6c6b18d3d0d6a1e5c25884ab042e089c11681a1034e0c3427185b90336102424581c50afe08c404a80de842f02d453a856f063e00f41b2816315ba35cc69e899906be101c6b18f0709523bf43988ed51aea085c4f9824b04aa0aa404f815d15d6193c2938df303060d443358c768b572c442a485471735131626283648ad7072c0b944c5898a15bc2d2831f016a02dc53a856b159d169605a80b714ea022e0458ace8b172c142a38b6a898b058c56e856f063e3a9c262840706be3b6c05b8acf04a212845f58aeb055232746b38ae70aae2bb22bec333066e149c74e84951dc515be2b28b0715bd15ae6038eb48acf00444f4455f816e2b3a0b8c57d02e10c361908ca71a3a1e4421e8335066e0ce41d0830d0b7513460d583ac869f07b40ae408b817213142af825104962b8c0458e091589022e2b583210abe0954128824b15c614fc0b1808b1d762dac4df8b2d173a08b4007815d02be0d3c0b085670ad23b5409f861309a20ccc50b87050b5639d41038d3d007a2de2045c55f04a2092c571854115d2058c56e8ac502ba057c0b081c11b1a1c0c5e484e301162b7c5838a328ad7157c12a825104962b8c2a0853f0a86058c5b38b8916122ca45c5822d14a605740af89bb0ace15a40e0800f0c26) (q (ReplayFast.packedGroup 6 0x6640fa819103e610fc26183b71e2e19220fdc05103ea0c846ca8ae083eb064c0c8805100460d240f984631dce15145758aed15ce07360e68ae883e70c8457041eb969619f45a241df857220ca0e9c4b90d45073633e854d0c3618bc43f4051863e2b7a027c1cd009e014441341cd9026014c40841a388c60bea0ccc50f0a2e0dca0cbcf0501b60ae409d881683270c840c8845115c1064618e8adc828337c4273825c809b14ec3b684610841012e38880338d6a15ba011c3c30046050419982c5066e11ac02683ff0066158402540338786050419b845908d60ccc162804d07fe14ec019853f071e0dcc1ad84eb14a20d720a0cef9078606441b983331caa12540a080d70786008c0c8837b1caa0dcc19983f906fa00c420383210066100c1cf852f09e613b4769819715da2ba451989f315ca06ac32a8b630b0626643da81bf0d6a37640cd8d9b0325065e19085490a82376430485f5044a27cc76a8ab283270aa4111813a832312a406b8407004600cc1e18e55087a1e742878031099213ac27280d1044a0c8457689f3081e3b543bb8ab3179230b411f813b0c81053e542898d02de2a8a07bc42301ed012e6ec804b18f1026e2b68a0880bb35f40a7809a809b008c1e185b10b5a01740264177897a14920a0c1570b0e129a06bc0d715c2008c1e183331caa1254231845d02ae0dcc25b81410a75055e1c7838b0a75035e57080230786035c1bb8373008212f425b83331caa1254231806302830ffc08740d781ae3952092c1251bb1035e1e1833308ba00cc6e080d7083d04ee5768127855a2b3a092c04d0d3616c41898be482430ab435240238066008a079c25901e6344a080c259076a03ce093860680c714ec1cf850f06e501866588795064d00ce0048e4e80470f0c201802300660dcc26084bb0666395424a853b07fe0d2c2d885ad0d2a190c07985911a160f0c019840306ee0ccc1b984bb0982395424a853b07fe16b434a85b100460d2c21f8f3f08ea3744323864301e616440808041069a10f419c84a900620894030854913e6018c59489a7001a1aaa031c0630d5600344e289ab18023512030c3c308060ddc19983730976130472a84950a760ffc2d686950b6201041a6864301e616440e0843f087a12a4018822500c21aac086c10d002200344d1410d93fa003c4c2410183ae317458e831b048a091c2f9812081e7068c71d4033991a00ca061c0391459028e52781c91645026e0b7855a80c72cfc5c489bb17162ca40868b82806700cc0318023078639540518e8903a603aa019c06306fa008c1e184030666393c19b845901863be46ea83f90062028c1c784f509e61924066829f06660cdc073845906ba193c34a854d044a0aa416682f306360ad411f85cd038200ca030cb2913762c240308b848067026c01980f30b7627fc4c2806182ca0182079c01102823cb43814033832e1c7436389fd134600cc520409b832606940d385ba80c7008c1e181bf1df20ccc72a8dd5092a0fe405180db00c614ec1c784f50676033407f847480c714bc64584b30a3203ac1cf85cb0b12193414f82f680470f0c031830f062e0c5404d80cf01a20cc416882df022e008c1998dd507f21934349853a81870ccc19b846b0185008e1e1833108060dcc26083331caa14ec1ff834d1e7e16c42d681091902077c011815c81370f0c21183bf040e0ccc7278e55006210f4051843f06e60d6c27283ff087616c42a2854903822b842058777179203cc572406380c60f0c1df82070136395421e8e4f00620ccc7858423014610fc1b9835b098213941ff84731e7e3b4c21d85b10a8a15240e0810115c20c8409289bf165a2c3450b800f0a4d04961b380f3833203c60d581a713f9028e19983bf07f2375406b84ed08ba14641cf86610875026e1e1853f177a0d6c276839e80c70f0c06780d10662081c08c8c9709ea0dca030c1a7182604ea02ec4a71ca901260bb81790635009e69c8d1b15f9008e04d8061060a33ac0ee82730322026c011830519d6169c0ee85930c8e144c3218157016a087c31b80d503fe0c6c15e89b7029603b407a80a300c60c8c1998dd50bea15a40138101026603440a28def07c6044c1ed835f009203c4079805d126903ce079865b0cb2137449b40f38fca1fb461587c1024a23dc6d0893081e3220c46388bf00a627ca024c2bd01e20a3411987330e721cd439b8c2b0e7a1f043f580f30092073412d88d5119e234426d865a839b238c46f8da11181012615e8125039a096c176804903f61d320e6c907129236844a240f381e6049444c825b113d049628583b281e7221c12d888481e303c425a80f30426251c484894311a60afc4a740f391c201244b1895f095e2442078c88f1136229411788b081370c1467581dd0a2602d44db815709ca026c13980ed01ea03cc05180f108e213542a4810080470c1467581dd016a055c2eb8023013609cc078c4e501e610ea04dc411060203d2011c157016a175c04d830519d6169c0ee86470a26190c06a81ff06360af44db814b00c2008c07881248323055c05a8513136e0c1467581dd01e3009419980f0824b06440e685df12d2252c4bf8125115907364a8898312ee22cc092c281024906462ee85db051a22bc4b5894d1302049612d81fb05c61cfa011c0b5019e055c05a85d7013626dc321830700ba) (ReplayFast.packedGroup 6 0x1d40608e8f09e601cc31c865510e62e242dc8ece80e720bc43d88750b2e18f4421874710b1007e2318aea800b0094190801b01ae01940748141000a01cc5d28b8708ba118c22883910a762e8c23d8a1909da3c146a381ea800b0094190801b01ae019433d80e9028200142db801f01122e3433e8b8b08ae163c23d810102f9022603280050b2a165c41c80e90642006c06b85b7003e00940a0819308ba11441c8853b08f61d1c276884d1e0a04ea002c3210036035c03280e9000a166c414841510d10016074801506fa0014614402580360fc4012401b80ca19ec00a80e902820c8418e8b7316ce02245b6867d0d022dc422f8453018203c41ed83f107f2007c2c781990caa195c0808b6f082215045b485b910ba006c437401f905a007c41441018c720404439419982fa21ea078c31d06422d9c23d85d081830fec20a847b0a7620ac2798639105d022618e801501d2000c1be8005011203042db83fb0b0230a423d87b50382389c35a8a571a56056c59240c180ca19ec06083b90b59030618e808908f60c845b3814116e6019433d85ad094e0db4060853a814f0fe41aa408980060c7424a8497014e16dc04440a781d20c741908b6708aa114c0a08b7300ca19ec00a837d000a160461487b503821ad42da819b06d63ca41568b3a811306642b88b6880cb01940c885190282366c074800303260c8406b815d1d5239d4773830f0626115c2318391170e2ca40de81cb1049019600a80e90282064c190831d1062163c440806510fa0fec104841501ae2dcc32a854116dd01960a080e91062163c440801506420c740328b7316ce19545b78ccf028203a4418858f1102005418e806516e6195c32a832116ce000c411836b1b821044436886110e20f842a9848706821d8c214406587a2050407488310b1e2204001882303260c8418e825d10ee019426b880b07de0224197836d10c23c0400e855310e20d1424381f28113097419080d706f60104034815b090a211200ac19302822e7c190831d16d6035c5cc8b8508c62e7433e8ee701d220c420a887d0006208c22e84510722029c00a80f110c20cbc719886d00d20222078c31d0aa61d741f587c50e920d12053c0e90642064c18e8b6b01ae05045c284631dce2e7c5cc8b9d0cfa20c4001882308ba11441c88a17137e029c4058093003a297c719886081d3064c57281ab01d2073412e819303760c8406b814103c2118c2288ee7072203c450f8a1913d228740e7867d0a92211450d807b0caa313c44041e1864214ac50941cd87a203a6001814103260c8418e8b6b16ce03a420b841106d6143c6e081a703562c14507838d072207c424b8543024a2da42e7819881d30c741908b6703262dac0d58a0f0082022c07441a382ee1a8a0bec8810b2a21aa080c6390b2a219a044c5950111018e2ba882c803f05042ca859910623bb4412400380a205040c983210006064406b80730202073400f8aa108de3b9c5c5867d03ea296c0e7884503fe07840f181a3161205f45c18c7900c507d60c883a300a1007e0018191039a0404028832101ae01cc0a0845108ba118c2328ee71552007c33e887d0b722a8c0fa83c5066606fc1a580b3808605dc1ba8391016507d651281cf108a07840f186af03462a0a0e6c19306422e142328aa4820305041908b8d08ca2aaa039c321170e119455340638b7221f2001c19100060c842318ae0804b0fe4199400395d6000c0a08aec8007035402881930006007c01284790a5e14cc28785171b6601040314025800608340c985390ac6175200fc20d00a2064c19080d7003e34da001c0d500a205840a08193064210f40fa8ee7000600945c28b870cfa040443e8b290b722e0c1d181bb08ea14d429c8495092e124c2a0807310fd06ee29785330a62143c28b87c700c502262cc884480df010c0448df9066500960fa800308ba11440a08ee700a20e8c01283b702ee1f1c0458ecb042601440bb853b1976050477380d5032636dc573867d039a2064405884515c61214037817d085e06ec41840c186f20304279813b0572216c42c863910a5009602883a301aa05046db821303f60094199421383fe07840f281e318be2f5409d885b108e09540f541fb83f62b9c33e887d0b3221b20fdc8391002211440a867d00e22982001c14103ea3b9c06a816103260c7421e847716d62db433e810110fa2c942dc8b6902fa06041ec831d16d6001400181a70d5220c415482ad05aa1b2c59d41f5863a01440118adc83e71d7c3bf842a834700140018e868333066443c885f0aa620820ccc199103a153c40f41998aaa154442e414180a2013e0c8819903260c8406b804f03e6117423184c3016332bc17d866280eb11a4240407381160c8406b85431b3e01cc2b885e302b501ce19089bb14b62e240c080b100e6024c6468a1280e7201c2ee85d910063074404404f832212ec190804f0c92193c0b681f2809f064429a8207028212ec19080d7032613dc27984ef06e636541d08b85170e296c50981ab039e137c039871717061b242a180750376013a00cc0190cf106660cc805081e7072c079419985e207ca0b6c0d7034502ce04480b302da0c4c3a14193833207d40c880510046064c28c815703e6118c21f84c31b2a0bec1db8f170c9d06660c9819100a20c840cc815708ba2b820ccc1fb00a2))) (q (ReplayFast.packedGroup 6 0x59c531428d81161a3c185828d087a114c1d08c150562070404b42b18b0a0fd43b68648851b022c29641c795c2150405d853f15660a04572800315be022c56e8ae9038e2b3c11687a91aea1c1c35a8d8d029a138a0e3c1a715be00f416c81c715ce1a3c158864b09520aa40cd82bd0e39071e01e81cb181a071c38b824b0eb21c540f042818afa02ea0c6c003031a2b9a0fac4451aa90796001853d17c200f41628be282eb000c6a840f980061ea43838165001e07946af813e8177000c56f817515d62bb45598ac501f207d45718bf5181e0a3400184b10f521c4439882b5159e059c5fa8c0f05020ce469c80bb15d10ad60b383b514ea07a46018d451332108c11280b51aa502ee00181670f521c441da8a750a7a2f8405d854515ca000c2e182b483eb000c5768aeb070e1ea45fa8bf10e22303c0fa8999050e0a361468adc83eb059400781e5027e194c1da824b044a2b3c1bf821e81f3000c5758ac502ea2b7c5598ae101f22b7415f8ae302ce1ea461281eb0e0e140c125825304b22664567837f14ea397c5ea8225027e004461181f513e50afe0018ae115da2acc15f87a90d6a14fc5728127824e00f468142bf80062bb405f87a9184a1ad43ac853f15ca0afc2548ce1087a0cb41b18361058b000c0d3863b16610afe001853d057b2f8460b82b594662f8c14fc38301dd03e600180f915c6059c3d48711076a0d5c53a40f9800603e456782530f52079439889991c92119453a84410a822ba207cc00315da03e453a8259053e12a4670843d08a211740f28e9113322b9c351817c853f000c07c8a7504b22bb456f81e5133239241a981bf087a0e847488bdb15ce00ec69f42999da235ea146c4431aa90a061408334850f3924140c43d1aa909ce0018bee80eb01d419a425d80ae2b7a12dc253037105d610b8aeb158a2b8c559816704b605d4567425b80062acc0b385c3141628cc65589f2848f000c0b385c3141608ce0778a3283ff059c0ff422f887a171210bcaeb15be14fc02b418d834e00f45e0405780ae2b920bac25303d500160af80b51b3211bc002800b0106147c0c640ed980a03fc65680b5007e05d4076846d025d084e132831b1d06057a106c00302b605740e0824b03ce1fd4748419580060652101c0030f5107fe12c81ea83f705bc0f541f5979e32520f9c16103d507c623783d71bc2129430a41eb8006332a0f2c0031c55078e0018ea083c333847228bd50c2e144c71b868f0f65077e28a8f02839b1d6469241b9800632720ccc0031ae9065e11c831a8327000c6b3407580ea0cca07cc0bf01f100be72f86cb05ea09fc14b8299005d02062378d990a3a0204781419180062f020c0c00308862bf20bfc431020105f629d82e51cc505061d0805c823f000c5fa40f58d1e36c424e800881df2f3c4f940eb88021fd435540d98636060413f4029815205fc01440d18116034206bc33f141d0306258839680fb000c613407588a231da039c41101d501a620f84930841018e3c680ee809f107c7808420804b000c799401d80062f5a00dc34d0a75005628987b280070c7c0018ade801318441cc8616800b11bc07a400386422b84002819100120054001804f00e5005677983c5008610441ba400380120c840c880d7000613bc00a807b0bda19d200ac0090be2018c3658e5f05a63972001c00300c6009400181910642035c0028009108600541db83c1003a20ec41b84e119c20be425b837102ee205400d843908fa127424f85070d3220d4420880d01822112031c0250276077a00ec02508c6007200ac0250006210c00481910642035c00a846308ba00762088699107a211431c8aec802b0cdc0c840038006064c2e281908007000c2d48ae500c607f400481910642035c0f1807b00ea07940dc82fd1bea32342a1815d082605ec6f04003801200140c8832101ae078c19b80030822057466682fd00d20794101806315c900260028009096e064425e80891b2a0c8406b8025002a0ddc020833703262b9400e80750cee01ec16e8837104a15e441f4075804a0014031806900e900760c88009096e12f400a833708a2172429d4015800a00240c88d95076e05dc2288e45027600146ca8009097a0c840c880d7096e0edc0bb845100361a6404484511c8a11f4012800506420ae442788331096214442d84db0ab2141440b8e7700fa0cd46dc8857094600542fc880f07ce03642264009800a36540c88025063a3c1409d82b9109e20cc4258df106e60de471683c10e9e00246ed855910b6106c40281970a1a000c197881b1092007408f410183e212f420f40f186e603a61dc8216818317e406c83e50899018e0028063018215dc2bd886281830014432857910f501d641b88430aea20fa031c005105e018c413405181162f3a012c0510b260704012848500ea056c00185c500a20c840e78a5a80eb014418e81cf14ad00960128005063a37c456e402580a2070418f80250006056c0e58b2680a301d40284025863e0c740128b64815f02fc0724089878a3bcc64d806e80eb2b9c19080d7032101ce6d780091b8901960458e56804b0c842e28b74800b014418e800515b9005609d82b910a9001600a8005066d007e0578ad0803710b4269401586da146a002c14115da005400d832101ae009400283c106d62b9c03280e9032619f400f8b8b08ae) (q (ReplayFast.packedGroup 6 0x4ae1d482bd17b61d6c58c412784a60072091c1a505a9047612a8198822b111414c4111855a0902083c255050103b612a819281d70cec76e409f961635ea04ac4471aa9021e0508af280af29fc53c834114f9015600882b0802b015c02a8add02462b7c55980150152004400789f31332044413c80ec80ab048c04a8acf15be00f45598057080e005404384cd1e0e2bb415c813b00aa2b940938d630e3901560028a75007a2acc04f8a3302560ebc46e80eb15ce0474008800f17a215144f9899915d20d440be822d081a0e4c08a82931a821dac4ad88bb084a015457f409f807a2acc77780eb0022003c4f98999048e027c08381b0810f00540918095159e2b7c01e8ab300ae101c0b88ae5034e021c2ab82a918960b4c385819b1d02092c38e84a902d230e2043cae5000a2b9c0ba8011001e27cc4cc823115c60e0406e8efd146609d4043417595ca069c002803d175e0c14125827514662d7c574854115c60bdc1d68efd133227cc043c6b5010e0704271417180ae00540918095159e2b7c01e8ab3080e151429f8ae915c608b4045817113320d440ba868f17a2199c2ab8e7b18960b346bb83e282eb0d44574822d060206644f9824b179e05740af8f211cfe01ec7338212812b015c12b801480af048c203809515d6110c02b8f070d59015e00a8123012a2acc5758adf02ea015c5678443057a080c3ad8731093615145198ae91a0a092c6e58d4315cd05d656f84ad022329d475682ab07420ea41d58011001e2b9c51989f31d3e266204acab315ba048c00a8adf15d602540ba8aec812b015c01e854515d209a4567822d04e22b8c04a81990606078c53a824b0846003c05a8999022232b2138c2bd03320b741258e09133109a62a28ae90a7e12b419e8ae314ea092c12ec4470681026e26c8e4701362fca091c12315c1001613c8004848f0d4462883930ee909060c9821786860cc20f2cefd0d6a07920fac1cf0661048e0918adf15660d9401e824915ba0ac415e80110eb627cc5e78a3307561e9c02cc05917b5048e0918ae083cb14a41a1819282472bac10b81f5002a2b7c0918ab315da2b9415e82030eb61ad41208add024e02fc1dd8a7508921e9c519829f03c909065598adf15da080c35a8ae5024e005457180bf015e0e6c21e824b06820804574421b800e080a10bcaeb02460972100c2410401048e045854503ea00545598ae315d2047c1018be90e0e085c567822d0882148c1818a750246266210bc21715ba0eec2df8a74842f0ad4658808b06ae03942458a75087a0d1456741f595c2085c559801515be2bb429f8ae504061c1c35a8127007a069c271819b03820aa46e186cb1332089458d41e1855a0cc20d4c53b069601d20c5c24b0331005600a8ac482a32ee43ac868f02a6054412581c1187233ec2da4173839605961d4817282071d6415a40f98a26002205dc3690ed20b4200cc3a91d59005600a801902ca03e405d8adf15662bb45718acf02ce0e1c15a811f0f222ee46078eb51aaa29d421e810315ba2fec1258615195a18640d48998820702d40818e3103160ce42ae410388de379c1b38e0b17a2040c3c681ac82cb03e400c8015080e02ec56f8ab31e0e2bb4571811f181e0ad45dc8bfb1aaa092c21e86170cf60cbc1548e2481f3006400a80bb15be2acc57680f9159e1504574822d04060af40cc87071822092c1288d5514ea10f4656899902ca14020c6c6b5040503e65598aed031a2b7415e8c11016e03e44cc81e103ea29d20f0ce3f04e203fc1668269056d063601e82bd18220b7414389988317366423784d2827f0aa45ec4015803202ec5598ae103162b8c0b3813f159e07ac125825114ea29dc6d384670842005430b413f81760064559818b031a2b74571816715c202fc56f8203057a07ac383875b0496078410f843d044a1e9c09f8a33002203ba0c6cae106ca09220c5cadf15da2b84559853f15ca062c15f8bc9024d062e29f8adf017e2acc5768ae5034e0afc5e481e51a560e0c119413d88c602ba054cab515bd006605d813d15be091c5728ab30c6e00f400c8ae302ce069c16282bf00fa07ac5f88bc903863cc410d819a8033091c5728ab3034e2b7c0548acf031a1a3c2a08ae9045a09cc1548ecd0c9613a400c40a9848e2b9455981a715be00f40548add0a82063415f868f1792058c0cd82a91e7502a657281a715be00f4203818d01160d8416a8999002227cc11a823b0aae0acc18d80a903163d0a123cab30a7e2b8c045824686cf11bc6f3851d1bc1009e0e583308007000c013430380060c0a1b1c00314150d860018d7886bb000c1e5435b80060e921aac0030709037600180dc8693000c6034171800605c21a2c0031b8d0d060018afc8677000c680433180062f2a197c0030fc10c9e0018d6c8643000c27f431f800633ca18ec00319ed0c4e0018e908617000c732430580062ada180c0031da90bde00185bc85e3000c70340078006001a172c0031b09079e00181e685c7000c30042df8006343a16ec0031a790b5600186a085a3000c35342c58006329a15fc00317890af6001853c856b000c612428d80063062140c00317d5071e0018bf8827b2b840e380bb15660a04571828d027a2b92158c00319f904f60018adf02ce022c01e81a717ba28cc5e789f300222f4c09e428d82ce2b741468ae70006) (ReplayFast.packedGroup 6 0x9601280b081932b3c56280d3053102c600e80230022101c04585470161030e071878c80670a0c0cb401d803a2b7a012c5490023004409e802500662992012c011017e005401980c90646049c1398025017e030c09f4127802200540198025004628e405f8269191a2792012c011002a00cc0128a67004605b452680af08a211740d1834704be092c01183bb015e10f41db81370666049c536416d817e05b416f84a919c210f4189824b043e088c1798a2e82db02fc154822304960da40574127869a31042258362819332340934033802200cc0648aaf00220054064816d004602fc05784ab087a092c5608abd062609bc55f41a3834614ea09bc3b7166d03260648015002202fc09b821a8193009400a801104de032457541a5991a2872064c0bf0956092c057843d00462b9c1898aec804b00540b680118022008c00a40118646005406482930192293c0648ab10192004400a8b23080e3b0c0e88c8d004903260648ab281a7094c19340c995ce02e400880c901a628f4005803106da28ba069c1a5002200540698137991a04dc14b41a58022032459a824906f1004600a80c9002206945818a3f160202e46468ee11e3207d20d2cb450172323452781cf004b0c8450240118022032405c800b00620444012418384061ad41fb402586ae2aaa008c011019202e40058031022228f2008cab30192005400880b9049232340058ba3027628640188255034a1c2a008c0c9002a02e41248c8d001604ec01880250022073c39682551439034e1568024819302e406484c3080e036c6e28e2901a5055e26184070afa022c20c80db01a7117417d85ed1e2e055c1db8372819302e4005804503760052055c36504fd00ae05f8239047e151c069821f06d6316c1488c7f1e21007600e80bf070200ac1ba801d017e08fc51982d7158900ae015801d06be0abc00a402f95d22b8c5758259068100ae00e80bf049200ac1ba827f02720d9c17a84aa8057007417c82d3017e092411d81d303060a74228845d0a760d34017823f003a0be416980bf049208ec0e98183053a1174228853b069a00bc055802b01920814782429d817e0924722843308fe0d3405583f3005d081625f801d0476074c0c1817d05f20b4c05f824906be0394228876d069a02ac0178333005600b4062839d00d6081462a829c830702fc05784ab18b2114422e825f084e060c29d8ea31e3900762be801c870316bc005429795f600444ff401d946600741ba83570736151c5a18381052d0e6e1ba80b9003a150c07285490a8e10f41cd8aa9154a0e04050439b95d60d16574834515c50e6600689bc803b15f400e4389933200344f9401d86ae00741c48a24872709441c7c13b05010df602d837c871300741c4438b93d200344c3438994ce29940768a4e824f159c520401d803a049c547438788b6080a093c01d024e007455a800115da0444542401d803a2b3a1bdc9ab001a281200ec37b04a200721c2c9c7001a287a1bfc9c5001a28721bdc37b15d9016e0bd8b390a36057417e827d1bba068402d437d82f6379459c8ce702b90dee1ba8aeb04aa2ad400082ad0e5a07042a48ac515d2150c0018ae2824f049c5544379824e2ea21bac35f00290db6156802686d708fc2f3821e82fb022c0be427f817e08fc09c8357043e0bd413f8315056d00ce05f803286d310f41894367855e08fc09c8d1f059e0ada1b2c2eb055d0d8e1a08a6f062629c20cbcc6f032d0d8618d81d7084d0d6e62d827e86ab076c024400382be056c125816100050a5e0508b4881eb03d465c417d83a605f20abc02302ad06b670581ac848314c412040d9852e0362115c52f045505b6011816c810302d404042eb8a8e174a174c0b505d50a7614e84fa858704cc02a41ad816a06b211ec311058507f605c823c835311440d441b78ae23cdc2dd41b1836236441158590836336a40d881b703fa109a115c4e91e2e3c12030c061056908a65df85b509661a3c769416b84a60664140834106b607ac115822905d214140b587a0869711241a24349979e281a1a1c03502e10206040800a835311740d4411b9ce606fc1a9811a827f0a3409f404d83a6013208dc3bd00ea118c08d84b909de0bee32482fb0c9d05c6101870702e10cee5e78a04863f110c2228aa8860b26fc57889c482e31ad40b842f786720bda09bc1c9026d0c0e54e846716e10bde6938d4f1959015602a801485bb11143d342cd8d1e2d6c16642d98692055216ac68f0922025a169c4651e0505f672b80e508ba05f2168c253033104de09b807c859b1a3c766864b09d219e2155c3e507110a7e12881b880ab14ac02a429995ba008c573429395a2008c56b41ef835607ba02acab313e600d402a402580720092143c03513c909d60b7807c84e7290c0118a4884e30034158413f8e1e072c09f831e82eb06ac0ba4033856a080c5dc803284d709ac1598e2484d3072c190424787620d52120c459020b04140314137826e05d2116c1cb00f9084e1288a9c82af3714058845d08a2055a0f1c0b91b6906ee05c81f6834f02e418440b181b6371426180b082db022c6e2845d098638a406d84cf0bda0b6478b858d076e10fa058c1bb1c5202c4277864f02da19220b3c16706c505d60c68d2a817700dc00880ba82e300440d287ac82d30cfc085404d817a0132053c0a700d5)))) (q (q (ReplayFast.packedGroup 6 0x2b8c76e82471465050634782b504062ee40a8873102c2025c0aa824b054237240a48319062a06f204bc1610382053404b82d5042a0824577413f96ea02845c240f781ee1f52036c2030d6a01b415482bf0f2e0e0c1cb879f0fd104f629784c10d2232ba09bc3fd1a95049e083819a824703fc1ad4121801e0c0a04cc00f0131046e0078f28821b0b1c00a4103816e33c2080c35f0035007601c801c81e7094416c40ef856a11240e640ed801e2b7206bc0d7142903ae224898e81cb2ad453440df856200c469a40b381163164255825f016503760458c8d13e502fe01e8035144e14ac4f1404f8d1e013c20f4015802a2aca02cc0b90075005600a80590a563b1a02cc0590a56005202cc21b050e0ac201dc3ab0076016404f40bb867e2dda027ce8109de32ba01bc037009d02a60548cbc816708ec1b040af9ba633d469040ab96fa2ddc5bf84431a0d0276045809c815307746e583c91ade36f417f409d997a0052043c0bd010d026e12881fa81333c146e78ce0811303fc23380871e0612f43c6408788ce1082041c5c1030101e60c6806c80eb0ab4036c0351db1018601a827080570cfc015405780823934027817f02ed00de0bb802f88660402015c141065100960818d2480372b3c00d8ade803b07240f0401b8036003c00a8133003a3c1c09d8aed01d63b6a00ec079002a04cc007808b1dba080c033871115d6020453a8251049e0554519802f038200aa00dc01d158a006c01288ab011601b477a802f95c608cc2688ae68037009477a801514662b8c28d8b390036070406f8ae6804b00bc76e401d804a2b1400a808b179e146c59c817b01ba0074041815d01ce0cda012cac5002a0df46eb8015167205ec0ae82fd0496146c0128044805f04cc00a402b879e08a2012cc71004a347a00dc17b18de0574132804503da091468f401186fe0ac2007c3570afa003c008802f017e03940d48061001e004401780bf01ca06a435184a9016600ac5e78037037e0e845898a1d01762dfa007c02b006e2c4c00d89c5001e00bc05f801100ae2dfc01e8bcf0246287200dc03716262e5401780bf00222f3c00d8a1d02ce2cca00dc02f003601d2015c011005e02fc5e7802b015501be0d5809c806f004401780bf006e2f3c0558011005e02fc01b8bcf005500de01b8061006e00bc05f8011179e04340378ef3015101be008845d011200dc01780bf00222f3c08680a880c310dc35184eb03f9015e0088c75078a02bc6f7853700dd00de01780bf002200dc02b8e731c9210f408d8087161e2c540308a82810f392405f8011023610f47398bcf017e0d0c4f68a1f1432018633e80f280af018401b802f017e00441a18a830616015c5874061806e00bc05f8011179e27b450a81ff13f900de01780bf00222f3c03080b31ce639240df8353087a046c1d080370ae6021c04c802f017e2bec5978b350626357c18040998a9a27ec5008a03058a0afc33e82e317e233fc2ce86190b6e06da043c0bf00222f3c0c24037837e0e8405f8011179e08c459389ff006e2cb457d8297064a1f22030c02f0e3e018400d802f017e00c4043817115f5021e008802f017e03ba00dc02f017e004405783470b8e0754697801b08a2117412f82670a6e06c203ac0bf002202bc1a381d50036099c29b822b0a9608dc21a829a80c300bc100854a80bb0ab4540402f805e02cc03c402f805e29cc0178ad900ea021c008802f1586015e1e78259023e080c3e68711013100be03a802f00ae0e4c08f8be91552094c51b8a8080af2a1404d8b32805f021c03a80ed00c200445df843d09b20ce41e7802f04060ad402b87110f2a2ab402e817d1325015e1298056805f00445df843d005d01860088bbf087a136419c83cf02422a345438061151504860088b33177e10f4595825506822b2a076c087004603562a48014810f021c5478087168a021c07680d4820f00f456f40ed86162d2206ac0751646021e0438a7b010e29fc03a825b1509021e03a808715ea120c564819305862e440b581c4810f01d4043409b84aa064c5664087853e2ccc1858ac480eb00440438075079e364c04d407580ea2b9a043c011074600441ca8075168a00441ca807514f600441ca8075174600441ca8075010e035206ec17b00b62ce40ae8c5b03b209f206ac25503262bda043c011072a00542a38ba3010e2b7a059ce7700220f147798137037e1174059407580ea29d2039c2ad006a01ca064c03d00e5006e00d80e480eb004403a83a30a8e005203ac07501aa032456d8ad915a62b54106811f01ba05843e6824b05ca346c71140d5802239dc1188079078a04dc63a80b2819301d400883a315be03240f28af8819304ec083407580ea29d203cc543002901d603c8aea803711742288011003601d203cc59300f2150c2a4822f024d01e60ab801480e7085c1404025844a066200ecb3902f601e40054011803a009405f80230022055c1248c8d015500961ab8025003a008c0ab857d146228ec51e80ed1445019603281e7172a0bc45ce4065972e0bc45cf4025803a008c012806506ae2a04539818314f501962be802500ca01cc5998b4902422ea2039c323003a0324032c01101aa0df400e8c7501aa022c2e28065016201ca093c345159d01ce00e8c8d00e61a8c29d83b706660fe41b94073896e01ca058c1a10211) (q (ReplayFast.packedGroup 6 0xad438887310eb21e5400880bf039604ec10c8213063a2a8c4c6802b154d004630f87dd0276041c0e38011010e369c02f87b280df010c0378021001e150c0998203056a1c443ac879514ba295c4c3802b029901be09d838680bf14c428780f88043017c01080b7197a08fc16b8a3280bf008402f835f098a151c052405f8042017c02182030e221314036c06b15563afc533406b803a064c1288a2480bf008402180b5197a35c409e813b1a760cc2010c5490086052c02f808b0a8601b411f821f04420bd415b8317062a06cc0898bc30292040c24f818f08760084276806a80db2b7c01e804300be011c099811f04060afc3f186b50ed23c1c09d812715fe2f7c0ce83dd03860b2431f8aec80bf010c2a38133009e00f402f8b8d1dae284c0378b8480bf27cc2a185470086017c2588547011604cc060811f1e820e0c1d085ab00da2d0c11f822105520cc4013832f03823344113406d855a103202fcb9f172e06ac1c184d1057e1df45d28bc90595013e0458043026628445c0824d00f20aa41568c471679003600689c28087052c02180b9009e130c0fb8dc500be333c0e980b9047e02142af8547195e397c204860e80bf0ad43ac85470a86010c02780b9061207dc007809b15ba010c02781d30172036c2198dc50a8e130c6678caf0a3214ec6da8031087a0c240fb800f02660cac0a68ebd067205040788389026e11e2027c043009e080c35a82b5177208fc0838e5f049604e41548080809f017c021800f1676017c56f803d0a92010c0078b6f0a862da415f8cff023e04cc2c58547017218dc04b8b6d02d62dc407a804f087a048420885a480bf151c02180b915be00ec0368b4300be293a036cadf00da010c05c803b179e28ca036c547008602e456f85430a9218dc01e812b00da285450d8a19028205ac50e406d95be04cc0368edc8087010c57040978b72072c0c88027045a167c0cf82a902c219ec3a5814880970dec15840438096025c0218ace812f02dc11f861d0552025a051c1f30291025e10186b50e22087c125803d0103066c0cf8ec480bf01b419d404b80be010c0258547010202dc30e8cbd179e0aa45bc8079142102061d18b3c8097017c0218547014a08fc05b821f0496052c10187110096008c24281548097012c52c405f80be010c04b808b0a92150c040823f043e092c04582b5196232f405540818116028a02fc0430a8e150c2a4808b012e052c15a8cb1014a08fc11d861d043e0acc125805f01023234055c0ab16c902060918f0a80bf022c11f821f0496080c15e81eb02c205240408c710812033c02f80ca8103022c09e80811a65029604580c30135025e2a3809701160af4101875b0e22028c549823f04761c3411a826b04960c6c06980a5098a0ce45b28e99153d034e622815302c205240d78eeb1e15028e65e8b3c812f025c04582030d6a028c061823f047608d413583ec8187323459e40a3827a026c11f823b0c3a08d413582a90636061c6a6814881372d0c52781751409025e04b854304061c4404d8a93047e08d4135824b02a631c467c409b8296028c4d582751681025e09e820301160ac4040c38b00960dea021c09700a2151c021808115ca019e0338aea8087020402180970a8e026c10881010712065453a409b9bce36641d08ae70ad62b9204bc0430102026c04b82110202150c10180bf0e2207240ab898703d2299204bc2110202151c2a1814b04061c4439880bf090a072404b8eab144902fe1018711029604fc03e409b8422010c0408101016a002c2a180c3056a2ee45198ef115d500e601c80be8103026c02180810a8603cc26282070296008c24280d30296008c2428351056a01f45dc813f9c06053a079c09b008602041d1814b004612142a382b504062ee435a8e0302cd026e02180810a86084400d8a9f16ee026c4dc40d381e62a9c55480d3144904f601c8286810302d4005808100822b7a061c0b51b3211bc0f881ad04ee083a040c543008602d40058031010204fc5084081808602d465e80c30102090409e822505a22baa09ec0ff016a033c06584f11b75030e0a580b5197a008c242800b0062030c1c4828d0e1e05541298b9514ca0f344e240c38a8e02d465e846f0a9204f40f880c3035904fe108801b16ee26e40b7800d06ba0a3452c870f051207a45bd8de716fd010e2a380428217321424640438a922b742a1810b02a2164c08f8c0f0c6e058c09f80431c4e3014254816d17062e240b58b8a82db0c7c207413f8b2605b409f8b8a82db080c39882b5196205b412982610886351472d82a3172505b65bf8b9d00da014450e4163856a2ee40b681630116055c1308b9d14ca05d40d2416d97163bc452d4163856a1e545dc875902ae09840158b7f14ca027c4e28f2b087a0bdc18f4157972a3bc452e41518a86042c15a8aeb04a606e45c88261170d042e56e81570a860ad41018bb90e62042c0a881630282025c3ee815504960a847388c390582033c6778e970875042e02884c50215059e5528aa703de27b2085c2030d6a0ad4099810b02ce28640b98a1082171edc5dc824d171e2e6408583a90b41059e6c481cb15cd055e0ab8adc80131a3c16a85b504f60f5428b800882af150c10882b504062ee439881570d1e05440b0809702aa092c1508dc902920c4477b82cc82af150c099814d95ce) (ReplayFast.packedGroup 6 0xd40008f0d08aa31bc28d852b0d3604bc074817700620dbc05683db003e0af407b8efa803f005415c80550a9200442c9800f003e0a04125815d028e051401b803b008e00fc51a4047914a229c44388a1115212242fd84dd0a160bb4644403f80e2239446088e311b62364284857b00a60aaa01dc0f3001e0c1c486895912ca15ec5d54037801e295c46b895300e2227201ac00f06b2005415c8011015201547a38c6f0a5602b4048801f146626b45038093113900be00a82b9097a004405480f300aa15240da8cb9005e010c78680630a361a6c09783710b5a2ffc12280c70b6e092c170819f071e005402a854901e60b143d880ca805f005402a80010a3614ac018807d0095009e09283fb021d005e02a801101e600ec7594015868e099c00883bb04de03cc066806d009200545f981dd002e009c046820b005e00b46e185d50b66366c34d85131991005e008806d002a2fcc1a382670776097c13780f3016601440e9823b002e036408c83c7016100be29b853309960262008c09b002100b6046808f007e3c6a008c01101d900a613780fb00022b3a008cae7002200a4519805905de10f47258ade8053034c0088ae701e600b40148a32805b03ec000826f01e6293c5a18eb7168100a60e783b100c9004657380f3005a01440088029005e2d0c5a08a05169606ac0d38b3d175a02ba017c0d3005a0044573805500a200bc01a81a7027500d601a8ae313e6134456f403581e62b92017c05101e600bc0d3803500f22b9201aca1514220a040b4824b1b162612017cb9f00f2287a008c0d3005a01440798011168601cc50b4011805a01445738011168228142688d6b16790046069805100220442016c05500da034a014c035050a069c50f4027819e02e200bc0b50211004e00780130181002602c8a32800301542a18ae30026000400b80370002004c00b802901e6034c0768055047a01440078009004e08940a38243048a0c6c0eb808a804f0154013805100ea39e42658cc9057a10f43ad832b065a017c1d580208053015c06a401781a6004c02a800100a2003c00b817b00ea2ce40ae8dfd010e01ec1328ea3005200b405a80c5014d005e07680f3002600040288a3300b2005c02383a116f601040178376808f0ec400bc2bf19fe0fa44df8e0f1381004e00b8a7501a603b410880550002004c04d805b00a2017c1e940138422034c02a800100b6004c0288e610436039200bc21101a60154000805b0436004e02a854701da01540008047026629d407a844904aa036c15a87590dae0cac07080170516123c00986df01f903d64e280ed00aa03d419f8543172903d602a854300aa1524076800100a203d40dd8a33054a2dfa07ac0010422003c1ac8b9d174e2ea41568d8f0caa0ae4338895680fb05ec59c815d18b6339a006c00d06fe0f4c1a5839900390006069807d000203d402a8b39038205ec0ae824b01f3168c10140f782220e1207ac38900f903ce2a3805481b7047453a407d80fa3af407640d78a8e0774764803b0d1e345a069c02b1589002e0058ac4819f003c227811a819b3d1409640cb96962d1c5a186550afd030e0bc8dfd0291030654889af16ba2d840778b4c817f003c16d40bd81120b6a045c18b02b101b611f806d055d02060458080809f022c027402f811600ba013c08b004d015e04580568177022c1a440638116018a05cc08b1d2502de0458bc2816b022c78f40b181160332055c08b019501a604580688113022408440398a6200e2021c04300a902962a480548147003c2b2409b8a86015204bc7590f2a0b9c19540899882126419a408782860574654815a810b2a845c58b8906962e0a006c00d1435020612a8447181e03da03ec031186d01de0d080b118820e9a03ac17b069e347a037c23f00db05ec141815d1a3e0bac1338c7080d7005419e826700d601b414182eb18e2347a036c2af002901ae11f801480bf261c19f8a5c80bb151c559404f84720a0c62c823f055e0fb4175404981520052021cc6f1e1a0c6c1318f0d0092057201dc1db17660a52004c0150a86152400481d7007600540bc810a8077150c742854905761a3c2468c71029207e43a54039817a11540824033811600ca017c38d005e0e440bb8720806f010401b402b8586002c559402780be1c82010c0bb1371007606b8984802300d44f9400b8042002c09c823f1cbe0bd41258043056e0b3c051400b804202e4007804300162cec5b980110042003c0218b730266162c15f8bc900ea283a008cbcf003a295a005cacf0a8600440108043001602e45e782030e22009c03680b9179e003c01c8565027605840e3807d03922992013c0b9179e009a005c5470022008405c804304060ad435a87310eb200ac005813b063a0864125805d13da2aac03a8aa48057010c2a382030d6a008405c802b009e00ec53389e900ea297a015c043002200840a5813b05720c74015806b1555017665682e9087a01dc19583391a9500e60438da708ce077c3d940279ae2080c38886b5004e09440c9824f1479009e020805d0072071c60f8027145628a401bce4d017200da015c543017232f400780ff0aca02240a381891e160c3c09a8cad05d211840974011802200840078b3b1356150c5a082c504060ad413a87910e221d640e5802b168900460378021001e010c2a485430406))) (q (q (ReplayFast.packedGroup 5 0x5600a809d002e00442a18ad2802f00ac04e85431655005602a802b132a004c26280150a8626ca00ac0150a86273200ac015002e150c4ef8bf31b960a3c1368033132204544f04015802e005413686af1339005e2a189d0802b00644c44013800200ac2628013135226c44e589cf00aa00542a189d6802b00044ee8017002a276200bc00100aa27746e58549049609b44ed80eb0681005600080551af61d6c18682a7131d004e0008b3f00022ca4008c06f00a90026002805518de01dc008830f016e0022008c05518de09940af835502b9003e000805505060294153823f0179002602a85470012022418d82450a9202fa004c055062a06f4061400180562b1401480550a8603b400b8001001235ec007899909f227ca007c03103c60a12004c001002a01540bd80a300f9000600a800f0022000459d8015002e06ec0288011003e0024009401180aa004402180b7004a005c02a8133037600442c9800f0b162dc40508b64804b005c0088051146602d4786851b009a14cc03f802517fe10f40dd809f15bd009602a8011008606cc00f8017048a052402880f3190a32046638cc90c8e190c01b401f802a0154028800f02f6016c01c8130802f005402a800f003e005c0bd815d199201a409480e700b601f200bc01500aa152400880f3004a010c786851b002e00b4230869b004e010415c802f0a6e19c401a402f802203cc00783d51bb1009e012802d08c2115400b851b003e1a8c022801101e603c40748026805b007c6644017803e332400881dd004a118400b4025802a01542a480f30002007c007802516b22d5c5aa8b51169e186c32a82c50f261adc2f04025802a01542a48001003e2d2400082bd005a00944da80ef153100b63ad8001001e2a544d98dff1c8500960798001058a1e4c15e861b005a262c54b8a9b004a195410e402d8eb6000400784fd1c85007e01d801100aa31bc01f801f1d5e03fc086401f807e00ec017801f00aa011c008815f02b6010c122851b01e6011401681170996144c764402d8156034407187b3017214cc0164047802200ec28d801f008d00fe01f803b0a36007c00a80111a2e011e0ee8044807f004407982948077004400a8055003e03cc2a481b5057200dc02d8d8f099614cc28885131bb100de02a8011008600d60d9824502260b82017c01f01e6005402a8549036a0044007850f005e146c78a82b9089e13ac02181b3048a0b82017c01f001e113c28d801f0822143c00884cb008a13ac6e580e70161007e00a8055097a12dc017801f02f614ac6fd815d01ce01f200fc011005e015420885491bd610f425b84bd015203cc0da800f06b2) (ReplayFast.packedGroup 4 0x162a18003007a3a940028e4104f205840bd817915ba07042a482b502222b8c00689bf138e059424689c0801b0cfc04b400980022b82003c001000a019c001c5430006001c5bb800104ae2dfc5ba82a7014a2a7c5be85c104b9001e00180070012003c56e400980020c8c2a1800304ae001c15a8759001201840358051003a28746968a1280130c8c12b8211002201aa003c52b05d5000e2a48acf0a86001c56f800315ba0af429585e513e613e400a899880070afc5e4800515d22bac5718003038203746c48ae4800f150c00b800d000e2a7c009801b0011004e00082b50eb22dd456e8e9900260082003c001002e008c0548a75003e001c52d401f95ba34d400f80de800f080c003851b003f010400a8388801b005c2a1801f004629d40008add010a34d406f804100fa003200fc00116ea2ddc5bf8b7d09422a7a00bc2bf17922b7c5728ae7098a28cc0e78d8901b9002e0058ab2802b0154009cd8b04962ce40e0851b006203e2008c09d00562b1400a84c50026266c00b8eaf00222d4c05d84d10a8e2d4200bc9c900222d32009c0150026131400b801f00222cf200fc9d5135e152404189d2802f005400b89c50026007c00a8017004a15244d0899f1d820602012c019054e262200fc015132e005e0088eaf00a22b5c4f884d11dbd)) (q (ReplayFast.packedGroup 2 0x1524575807705b608940a38709033100360028a74800f084408f8c0f056a1d645718a75088a006416e8d551a4a27044c380d7138d001600a80050a860024001803d000e2e3c5ca8af102222e5a003c009000a003400180c9001e004456e800715c9004619f87a315d5003e1568aec801b000c18281e5138d) (ReplayFast.packedGroup 1 0x550266002c559805d0012000412b811f181e0a9c0018a7515d602540278aec80032b3c2a18001000600240028015000e2b74006811f0102))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24038 : (runProg 6 (evenMask 217) (s24038,get4 s24038 0) p24038).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z250 := (m.upC 5 0 [4, 7, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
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
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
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
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2139 := (m.upC 41 0 [40, 43, 57] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3194 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3330 := (m.bitC 1 1 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3338 := (m.bitC 1 5 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4703 := (m.poolC true [44, 61] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 38, 44] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [28, 37, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  intro h3 h9 h13 h21 h34 h50 h51 h53 h57 h66 h67 h74 h77 h85 h98 h114 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := negOk (f:=f) (i:=13) (fun eq => h13 ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u117 := (R u114 (R u113 Z2507 113) 114)
  have u121 := (R u114 (R u113 Z2508 113) 114)
  have u97 := (R u114 (R u113 Z2509 113) 114)
  have u81 := (R u114 (R u113 Z2510 113) 114)
  have u16 := (R (R (R (R Z6309 u13 13) u34 34) u77 77) u98 98)
  have u80 := (R (R (R (R Z6310 u13 13) u34 34) u77 77) u98 98)
  have u64 := (R (R (R (R Z6311 u13 13) u34 34) u77 77) u98 98)
  have u128 := (R (R (R (R Z6312 u13 13) u34 34) u77 77) u98 98)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s24038 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3995,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1235 96),Z6967,(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2074 112),(R (R Z3020 u51 51) u57 57)⟩,⟨⟨Z341,Z4731,Z341,Z341⟩,⟨(R u32 Z1414 32),(R (R Z7306 u13 13) u77 77),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2247 48),Z3225⟩,⟨⟨(R u74 Z594 74),Z5440,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1605 96),Z7518,(R u96 Z1605 96),(R u96 Z1605 96)⟩,(R u48 Z2405 48),Z3488⟩,⟨⟨Z1022,Z5848,Z1022,Z1022⟩,⟨Z1932,(R (R Z7747 u34 34) u98 98),Z1932,Z1932⟩,(R (R Z2757 u50 50) u53 53),Z3710⟩⟩,⟨⟨⟨Z184,Z4303,Z184,Z184⟩,⟨(R (R Z1305 u81 81) u121 121),Z7030,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,(R (R Z2135 u97 97) u121 121),(R Z3073 u64 64)⟩,⟨⟨Z382,Z4852,Z382,Z382⟩,⟨(R u96 Z1452 96),(R (R Z7355 u34 34) u98 98),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2285 112),Z3317⟩,⟨⟨(R (R Z747 u13 13) u16 16),Z5604,(R (R Z747 u13 13) u16 16),(R (R Z747 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7560,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u112 Z2437 112),Z3528⟩,⟨⟨(R u21 Z1096 21),(R (R Z6790 u13 13) u77 77),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1977,(R (R Z7763 u34 34) u98 98),Z1977,Z1977⟩,(R (R Z2810 u51 51) u53 53),Z3767⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4411,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u74 Z1343 74),(R (R Z7085 u34 34) u98 98),(R u74 Z1343 74),(R u74 Z1343 74)⟩,Z2201,(R (R Z3131 u53 53) u57 57)⟩,⟨⟨(R u74 Z489 74),Z5211,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1522 32),(R (R Z7410 u13 13) u77 77),(R u32 Z1522 32),(R u32 Z1522 32)⟩,Z2335,Z3338⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5659,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1839 u34 34),(R (R Z7691 u34 34) u98 98),(R Z1839 u34 34),(R Z1839 u34 34)⟩,(R u114 (R u113 Z2550 113) 114),Z3578⟩,⟨⟨Z1148,(R (R Z6844 u34 34) u98 98),Z1148,Z1148⟩,Z2014,(R Z2864 u64 64),Z3829⟩⟩,⟨⟨⟨Z283,Z4587,Z283,Z283⟩,⟨Z1390,(R (R Z7133 u34 34) u98 98),Z1390,Z1390⟩,Z2228,Z3189⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z5265,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1570,(R (R (R (R Z7446 u13 13) u34 34) u77 77) u98 98),Z1570,Z1570⟩,(R u48 Z2362 48),Z3434⟩,⟨⟨Z989,Z5728,Z989,Z989⟩,⟨Z1873,Z7710,Z1873,Z1873⟩,(R u114 Z2666 114),Z3654⟩,⟨⟨(R Z1196 u85 85),Z6873,(R Z1196 u85 85),(R Z1196 u85 85)⟩,(R u48 Z2038 48),(R (R Z2967 u50 50) u57 57),Z3869⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4043,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1242 96),Z6985,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2084,Z3031⟩,⟨⟨(R Z348 u67 67),Z4800,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1424 32),Z7328,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2254 48),(R Z3234 u64 64)⟩,⟨⟨(R Z616 u80 80),Z5451,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u32 Z1629 32),(R (R Z7524 u34 34) u98 98),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R u48 Z2409 48),Z3498⟩,⟨⟨Z1029,(R (R Z6764 u13 13) u77 77),Z1029,Z1029⟩,⟨(R Z1950 u34 34),(R (R Z7751 u34 34) u98 98),(R Z1950 u34 34),(R Z1950 u34 34)⟩,Z2774,Z3719⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4339,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1311,Z7064,Z1311,Z1311⟩,(R Z2157 u34 34),Z3081⟩,⟨⟨Z391,Z4858,Z391,Z391⟩,⟨Z1466,(R (R Z7360 u34 34) u98 98),Z1466,Z1466⟩,Z2295,Z3322⟩,⟨⟨(R (R Z771 u77 77) u80 80),Z5618,(R (R Z771 u77 77) u80 80),(R (R Z771 u77 77) u80 80)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7590 u34 34) u98 98),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R u48 Z2462 48),Z3553⟩,⟨⟨(R u21 Z1104 21),Z6811,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1989,(R (R Z7768 u34 34) u98 98),Z1989,Z1989⟩,Z2823,Z3774⟩⟩,⟨⟨⟨Z250,Z4515,Z250,Z250⟩,⟨Z1355,Z7091,Z1355,Z1355⟩,Z2209,(R (R Z3152 u117 117) u121 121)⟩,⟨⟨(R u74 Z501 74),Z5240,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1534 32),(R (R Z7419 u13 13) u77 77),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R Z2344 u77 77),Z3384⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5685,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1844 u34 34),(R (R Z7695 u34 34) u98 98),(R Z1844 u34 34),(R Z1844 u34 34)⟩,(R u114 (R u113 Z2557 113) 114),Z3613⟩,⟨⟨(R u21 Z1160 21),Z6848,(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2019,Z2869,Z3852⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4635,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1398,Z7150,Z1398,Z1398⟩,Z2232,Z3193⟩,⟨⟨Z550,Z5369,Z550,Z550⟩,⟨(R u32 Z1576 32),(R (R (R (R Z7450 u13 13) u34 34) u77 77) u98 98),(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u112 Z2377 112),Z3451⟩,⟨⟨Z995,Z5735,Z995,Z995⟩,⟨(R Z1897 u53 53),(R (R Z7735 u34 34) u98 98),(R Z1897 u53 53),(R Z1897 u53 53)⟩,(R u114 Z2670 114),Z3665⟩,⟨⟨(R u32 Z1203 32),(R (R Z6891 u34 34) u98 98),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2045 48),(R u114 Z2986 114),Z3875⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4131,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1254,(R (R Z6993 u34 34) u98 98),Z1254,Z1254⟩,Z2110,(R (R Z3046 u115 115) u121 121)⟩,⟨⟨Z353,Z4831,Z353,Z353⟩,⟨(R u32 Z1431 32),Z7345,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u48 Z2261 48),Z3249⟩,⟨⟨(R (R Z697 u10 10) u16 16),Z5461,(R (R Z697 u10 10) u16 16),(R (R Z697 u10 10) u16 16)⟩,⟨(R u96 Z1644 96),(R (R Z7528 u34 34) u98 98),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u112 Z2429 112),Z3506⟩,⟨⟨Z1041,Z6773,Z1041,Z1041⟩,⟨Z1959,(R (R Z7755 u34 34) u98 98),Z1959,Z1959⟩,(R Z2784 u117 117),Z3758⟩⟩,⟨⟨⟨Z194,Z4367,Z194,Z194⟩,⟨(R Z1330 u10 10),(R (R Z7071 u13 13) u77 77),(R Z1330 u10 10),(R Z1330 u10 10)⟩,Z2165,(R Z3101 u128 128)⟩,⟨⟨(R Z404 u80 80),Z4898,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨Z1499,(R (R Z7400 u13 13) u77 77),Z1499,Z1499⟩,Z2312,Z3326⟩,⟨⟨(R Z775 u80 80),Z5628,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7594 u34 34) u98 98),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R u112 Z2473 112),Z3561⟩,⟨⟨Z1137,Z6832,Z1137,Z1137⟩,⟨Z1996,Z7811,Z1996,Z1996⟩,(R (R Z2836 u115 115) u117 117),Z3810⟩⟩,⟨⟨⟨Z262,Z4531,Z262,Z262⟩,⟨Z1374,Z7121,Z1374,Z1374⟩,Z2217,(R (R Z3157 u117 117) u121 121)⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5251,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u96 Z1548 96),(R (R Z7435 u13 13) u77 77),(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2348,Z3395⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5705,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1853,Z7700,Z1853,Z1853⟩,Z2646,Z3617⟩,⟨⟨Z1167,Z6857,Z1167,Z1167⟩,Z2023,(R Z2890 u128 128),Z3859⟩⟩,⟨⟨⟨Z309,Z4671,Z309,Z309⟩,⟨Z1402,Z7171,Z1402,Z1402⟩,Z2236,(R Z3205 u128 128)⟩,⟨⟨(R Z562 u67 67),Z5432,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1581 32),(R (R Z7475 u13 13) u77 77),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R u112 Z2387 112),Z3456⟩,⟨⟨Z1005,Z5747,Z1005,Z1005⟩,⟨Z1912,(R (R Z7739 u34 34) u98 98),Z1912,Z1912⟩,(R Z2679 u115 115),Z3675⟩,⟨⟨(R u32 Z1212 32),(R (R Z6935 u13 13) u77 77),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u112 Z2058 112),Z2991,Z3879⟩⟩⟩,⟨⟨⟨⟨Z158,Z4251,Z158,Z158⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6997 u34 34) u98 98),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R (R Z2130 u97 97) u121 121),Z3052⟩,⟨⟨(R Z377 u16 16),Z4841,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u96 Z1445 96),Z7350,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2275 112),(R Z3258 u128 128)⟩,⟨⟨(R (R Z721 u77 77) u80 80),Z5492,(R (R Z721 u77 77) u80 80),(R (R Z721 u77 77) u80 80)⟩,⟨(R u96 Z1652 96),Z7539,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u112 Z2433 112),Z3521⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R (R (R Z6783 u13 13) u34 34) u77 77) u98 98),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,⟨(R Z1973 u98 98),(R (R Z7759 u34 34) u98 98),(R Z1973 u98 98),(R Z1973 u98 98)⟩,Z2797,Z3762⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z4391,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨Z1338,(R (R Z7078 u13 13) u77 77),Z1338,Z1338⟩,(R u74 Z2172 74),Z3108⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5089,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R (R Z1517 u77 77) u85 85),(R (R Z7405 u13 13) u77 77),(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,Z2327,Z3330⟩,⟨⟨Z897,Z5636,Z897,Z897⟩,⟨Z1818,Z7614,Z1818,Z1818⟩,(R u112 Z2481 112),Z3568⟩,⟨⟨(R Z1143 u85 85),(R (R Z6840 u34 34) u98 98),(R Z1143 u85 85),(R Z1143 u85 85)⟩,Z2006,Z2841,Z3821⟩⟩,⟨⟨⟨Z272,Z4547,Z272,Z272⟩,⟨Z1380,(R (R Z7129 u34 34) u98 98),Z1380,Z1380⟩,Z2224,(R Z3180 u64 64)⟩,⟨⟨Z519,Z5259,Z519,Z519⟩,⟨(R u96 Z1558 96),(R (R Z7442 u13 13) u77 77),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u48 Z2352 48),Z3427⟩,⟨⟨(R (R Z984 u81 81) u115 115),Z5717,(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,⟨(R Z1867 u98 98),Z7704,(R Z1867 u98 98),(R Z1867 u98 98)⟩,(R (R Z2650 u50 50) u51 51),Z3644⟩,⟨⟨Z1191,Z6865,Z1191,Z1191⟩,Z2028,Z2958,Z3863⟩⟩,⟨⟨⟨Z329,Z4711,Z329,Z329⟩,⟨Z1406,(R (R Z7301 u13 13) u77 77),Z1406,Z1406⟩,Z2240,(R Z3210 u128 128)⟩,⟨⟨(R (R Z588 u10 10) u16 16),Z5436,(R (R Z588 u10 10) u16 16),(R (R Z588 u10 10) u16 16)⟩,⟨(R u96 Z1601 96),(R (R Z7488 u13 13) u77 77),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2401,Z3463⟩,⟨⟨Z1017,Z5820,Z1017,Z1017⟩,⟨(R (R Z1922 u97 97) u117 117),(R (R Z7743 u34 34) u98 98),(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,Z2750,Z3703⟩,⟨⟨(R u32 Z1219 32),(R (R Z6943 u13 13) u77 77),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2067 112),Z3005,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3999,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1236 96),Z6970,(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u112 Z2076 112),(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z342,Z4771,Z342,Z342⟩,⟨(R u32 Z1418 32),(R (R Z7310 u34 34) u98 98),(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u48 Z2248 48),Z3228⟩,⟨⟨(R u74 Z595 74),Z5441,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1606 96),Z7521,(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u48 Z2406 48),Z3491⟩,⟨⟨Z1023,Z5869,Z1023,Z1023⟩,⟨Z1934,(R (R Z7748 u34 34) u98 98),Z1934,Z1934⟩,(R (R Z2759 u50 50) u53 53),Z3712⟩⟩,⟨⟨⟨Z185,Z4311,Z185,Z185⟩,⟨(R (R Z1306 u81 81) u121 121),(R (R Z7053 u13 13) u77 77),(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,Z2136,(R Z3075 u64 64)⟩,⟨⟨Z383,Z4855,Z383,Z383⟩,⟨(R u96 Z1456 96),(R (R Z7356 u34 34) u98 98),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2286 112),Z3318⟩,⟨⟨(R (R Z748 u13 13) u16 16),Z5606,(R (R Z748 u13 13) u16 16),(R (R Z748 u13 13) u16 16)⟩,⟨Z1765,(R (R Z7578 u34 34) u98 98),Z1765,Z1765⟩,(R u48 Z2456 48),Z3531⟩,⟨⟨(R u21 Z1099 21),(R (R Z6796 u34 34) u98 98),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1978,(R (R Z7764 u34 34) u98 98),Z1978,Z1978⟩,(R (R Z2813 u51 51) u53 53),Z3769⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4415,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1347 74),Z7086,(R u74 Z1347 74),(R u74 Z1347 74)⟩,Z2203,Z3134⟩,⟨⟨(R u74 Z492 74),Z5214,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u32 Z1523 32),(R (R Z7412 u13 13) u77 77),(R u32 Z1523 32),(R u32 Z1523 32)⟩,Z2338,Z3339⟩,⟨⟨Z920,Z5677,Z920,Z920⟩,⟨(R Z1840 u34 34),(R (R Z7692 u34 34) u98 98),(R Z1840 u34 34),(R Z1840 u34 34)⟩,(R u114 (R u113 Z2552 113) 114),Z3589⟩,⟨⟨(R u21 Z1149 21),(R (R Z6845 u34 34) u98 98),(R u21 Z1149 21),(R u21 Z1149 21)⟩,Z2015,(R Z2865 u64 64),Z3830⟩⟩,⟨⟨⟨Z288,Z4607,Z288,Z288⟩,⟨Z1394,(R (R Z7134 u34 34) u98 98),Z1394,Z1394⟩,Z2229,Z3190⟩,⟨⟨Z544,Z5266,Z544,Z544⟩,⟨(R u32 Z1573 32),(R (R (R (R Z7447 u13 13) u34 34) u77 77) u98 98),(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u48 Z2363 48),Z3436⟩,⟨⟨Z991,Z5729,Z991,Z991⟩,⟨Z1886,Z7712,Z1886,Z1886⟩,(R u114 Z2667 114),Z3656⟩,⟨⟨(R Z1197 u85 85),Z6885,(R Z1197 u85 85),(R Z1197 u85 85)⟩,(R u48 Z2039 48),(R (R Z2968 u50 50) u57 57),Z3870⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4047,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1244 96),Z6986,(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R (R Z2107 u9 9) u57 57),Z3032⟩,⟨⟨(R Z349 u67 67),Z4802,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1425 32),Z7329,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2255 48),(R Z3235 u64 64)⟩,⟨⟨(R (R (R Z692 u10 10) u13 13) u16 16),Z5454,(R (R (R Z692 u10 10) u13 13) u16 16),(R (R (R Z692 u10 10) u13 13) u16 16)⟩,⟨(R u32 Z1636 32),(R (R Z7525 u34 34) u98 98),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R u48 Z2410 48),Z3500⟩,⟨⟨Z1034,Z6768,Z1034,Z1034⟩,⟨Z1953,(R (R Z7752 u34 34) u98 98),Z1953,Z1953⟩,Z2776,Z3733⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4351,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1314,Z7066,Z1314,Z1314⟩,(R (R Z2158 u10 10) u34 34),Z3086⟩,⟨⟨Z392,Z4875,Z392,Z392⟩,⟨(R u21 Z1471 21),(R (R Z7361 u34 34) u98 98),(R u21 Z1471 21),(R u21 Z1471 21)⟩,Z2300,Z3323⟩,⟨⟨(R (R Z772 u77 77) u80 80),Z5622,(R (R Z772 u77 77) u80 80),(R (R Z772 u77 77) u80 80)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7591 u34 34) u98 98),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R u48 Z2465 48),Z3555⟩,⟨⟨(R u21 Z1105 21),(R (R Z6829 u34 34) u98 98),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1990,Z7788,Z1990,Z1990⟩,Z2833,Z3793⟩⟩,⟨⟨⟨Z256,Z4519,Z256,Z256⟩,⟨Z1360,(R (R Z7097 u34 34) u98 98),Z1360,Z1360⟩,Z2210,(R (R Z3153 u117 117) u121 121)⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5244,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u32 Z1535 32),(R (R Z7420 u13 13) u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R Z2345 u77 77),Z3388⟩,⟨⟨Z936,Z5690,Z936,Z936⟩,⟨Z1850,(R (R Z7696 u34 34) u98 98),Z1850,Z1850⟩,(R u114 (R Z2574 u98 98) 114),Z3614⟩,⟨⟨(R u21 Z1161 21),Z6849,(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2020,Z2870,Z3854⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4643,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨Z1399,Z7152,Z1399,Z1399⟩,Z2233,Z3194⟩,⟨⟨Z557,Z5418,Z557,Z557⟩,⟨(R u32 Z1577 32),(R (R (R (R Z7451 u13 13) u34 34) u77 77) u98 98),(R u32 Z1577 32),(R u32 Z1577 32)⟩,(R u112 Z2378 112),Z3452⟩,⟨⟨Z996,Z5736,Z996,Z996⟩,⟨Z1899,(R (R Z7736 u34 34) u98 98),Z1899,Z1899⟩,Z2672,Z3666⟩,⟨⟨(R u32 Z1206 32),Z6896,(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u48 Z2047 48),(R u114 Z2987 114),Z3876⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u10 10) u34 34),Z4155,(R (R Z61 u10 10) u34 34),(R (R Z61 u10 10) u34 34)⟩,⟨Z1255,(R (R Z6994 u34 34) u98 98),Z1255,Z1255⟩,Z2113,(R (R Z3047 u115 115) u121 121)⟩,⟨⟨Z354,Z4834,Z354,Z354⟩,⟨(R u32 Z1432 32),Z7346,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2269 112),Z3251⟩,⟨⟨(R u74 Z714 74),Z5468,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨(R u96 Z1645 96),(R (R Z7529 u34 34) u98 98),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R u112 Z2430 112),Z3514⟩,⟨⟨(R u21 Z1044 21),Z6777,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1966,(R (R Z7756 u34 34) u98 98),Z1966,Z1966⟩,Z2787,Z3759⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4379,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R Z1333 u10 10),(R (R (R (R Z7072 u13 13) u34 34) u77 77) u98 98),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u74 Z2166 74),(R Z3103 u128 128)⟩,⟨⟨(R Z405 u80 80),Z4901,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1505,(R (R (R (R Z7401 u13 13) u34 34) u77 77) u98 98),Z1505,Z1505⟩,(R Z2318 u13 13),Z3327⟩,⟨⟨Z883,Z5629,Z883,Z883⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7595 u34 34) u98 98),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R u112 Z2474 112),Z3563⟩,⟨⟨Z1138,Z6833,Z1138,Z1138⟩,⟨Z1998,Z7819,Z1998,Z1998⟩,(R Z2838 u115 115),Z3813⟩⟩,⟨⟨⟨Z263,Z4535,Z263,Z263⟩,⟨Z1375,Z7122,Z1375,Z1375⟩,Z2218,Z3158⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5255,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u96 Z1549 96),(R (R Z7438 u13 13) u77 77),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u48 Z2349 48),Z3397⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5709,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1854,Z7701,Z1854,Z1854⟩,Z2647,Z3618⟩,⟨⟨Z1173,Z6860,Z1173,Z1173⟩,Z2024,(R Z2891 u128 128),Z3860⟩⟩,⟨⟨⟨(R Z321 u3 3),Z4695,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨Z1403,(R (R Z7296 u13 13) u77 77),Z1403,Z1403⟩,Z2237,(R Z3206 u128 128)⟩,⟨⟨(R Z563 u67 67),Z5433,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1582 32),(R (R Z7479 u13 13) u77 77),(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u112 Z2388 112),Z3458⟩,⟨⟨Z1009,Z5748,Z1009,Z1009⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z7740 u34 34) u98 98),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,Z2734,Z3677⟩,⟨⟨(R u32 Z1215 32),(R (R (R (R Z6936 u13 13) u34 34) u77 77) u98 98),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2061 112),(R u114 Z2992 114),Z3880⟩⟩⟩,⟨⟨⟨⟨Z159,Z4271,Z159,Z159⟩,⟨Z1281,(R (R Z6998 u34 34) u98 98),Z1281,Z1281⟩,(R Z2131 u97 97),Z3054⟩,⟨⟨(R Z378 u16 16),Z4846,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u96 Z1446 96),Z7352,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2279 112),(R Z3260 u128 128)⟩,⟨⟨Z724,Z5506,Z724,Z724⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),Z7541,(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u112 Z2434 112),Z3522⟩,⟨⟨(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R Z6784 u13 13) u77 77),(R (R u21 (R Z1067 u17 17) 21) u53 53),(R (R u21 (R Z1067 u17 17) 21) u53 53)⟩,⟨Z1974,(R (R Z7760 u34 34) u98 98),Z1974,Z1974⟩,Z2807,Z3763⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4399,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R u74 Z1339 74),(R (R Z7080 u13 13) u77 77),(R u74 Z1339 74),(R u74 Z1339 74)⟩,(R Z2183 u98 98),Z3115⟩,⟨⟨(R u65 Z446 65),Z5143,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R (R Z1518 u77 77) u85 85),(R (R Z7406 u13 13) u77 77),(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,Z2329,Z3333⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5647,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1824,(R (R Z7688 u34 34) u98 98),Z1824,Z1824⟩,(R (R u112 (R Z2487 u80 80) 112) u128 128),Z3569⟩,⟨⟨(R Z1144 u85 85),(R (R Z6841 u34 34) u98 98),(R Z1144 u85 85),(R Z1144 u85 85)⟩,Z2009,Z2852,Z3823⟩⟩,⟨⟨⟨Z276,Z4551,Z276,Z276⟩,⟨Z1381,(R (R Z7130 u34 34) u98 98),Z1381,Z1381⟩,Z2225,(R Z3181 u64 64)⟩,⟨⟨Z522,Z5261,Z522,Z522⟩,⟨(R u96 Z1559 96),(R (R Z7443 u13 13) u77 77),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u48 Z2359 48),Z3428⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),Z5720,(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,⟨(R Z1868 u98 98),Z7705,(R Z1868 u98 98),(R Z1868 u98 98)⟩,(R (R Z2651 u50 50) u51 51),Z3649⟩,⟨⟨Z1192,Z6866,Z1192,Z1192⟩,Z2030,Z2959,Z3864⟩⟩,⟨⟨⟨Z334,Z4715,Z334,Z334⟩,⟨Z1408,(R (R Z7303 u13 13) u77 77),Z1408,Z1408⟩,Z2241,Z3211⟩,⟨⟨(R Z590 u16 16),Z5437,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨(R u96 Z1602 96),(R (R Z7491 u34 34) u98 98),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R u48 Z2402 48),Z3464⟩,⟨⟨Z1018,Z5821,Z1018,Z1018⟩,⟨(R (R Z1923 u97 97) u117 117),(R (R Z7744 u34 34) u98 98),(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,Z2754,Z3704⟩,⟨⟨(R u32 Z1221 32),Z6946,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2070 112),Z3006,Z3884⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4007,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1238 96),(R (R Z6982 u34 34) u98 98),(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2079,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z346,Z4772,Z346,Z346⟩,⟨(R u32 Z1419 32),(R (R Z7322 u34 34) u98 98),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2249 48),Z3229⟩,⟨⟨Z600,Z5442,Z600,Z600⟩,⟨(R u96 Z1607 96),(R (R Z7522 u34 34) u98 98),(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u48 Z2407 48),Z3495⟩,⟨⟨Z1025,(R (R Z6721 u34 34) u98 98),Z1025,Z1025⟩,⟨(R Z1945 u34 34),(R (R Z7749 u34 34) u98 98),(R Z1945 u34 34),(R Z1945 u34 34)⟩,(R u114 Z2771 114),Z3713⟩⟩,⟨⟨⟨Z186,Z4315,Z186,Z186⟩,⟨Z1307,(R (R Z7058 u34 34) u98 98),Z1307,Z1307⟩,Z2139,(R Z3077 u64 64)⟩,⟨⟨Z385,Z4856,Z385,Z385⟩,⟨(R u96 Z1457 96),(R (R Z7357 u34 34) u98 98),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2287 112),Z3320⟩,⟨⟨(R Z749 u16 16),Z5613,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨Z1770,(R (R Z7588 u34 34) u98 98),Z1770,Z1770⟩,(R u48 Z2457 48),Z3533⟩,⟨⟨(R u21 Z1101 21),Z6801,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1980,(R (R Z7765 u34 34) u98 98),Z1980,Z1980⟩,Z2821,Z3771⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z4419,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨(R u74 Z1350 74),Z7087,(R u74 Z1350 74),(R u74 Z1350 74)⟩,Z2204,Z3141⟩,⟨⟨(R u74 Z497 74),Z5217,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1532 32),(R (R (R (R Z7413 u13 13) u34 34) u77 77) u98 98),(R u32 Z1532 32),(R u32 Z1532 32)⟩,Z2342,Z3375⟩,⟨⟨(R u114 Z922 114),Z5683,(R u114 Z922 114),(R u114 Z922 114)⟩,⟨(R Z1841 u34 34),(R (R Z7693 u34 34) u98 98),(R Z1841 u34 34),(R Z1841 u34 34)⟩,(R u114 (R u113 Z2553 113) 114),Z3591⟩,⟨⟨(R u21 Z1152 21),(R (R Z6846 u34 34) u98 98),(R u21 Z1152 21),(R u21 Z1152 21)⟩,Z2016,(R Z2866 u64 64),Z3831⟩⟩,⟨⟨⟨Z289,Z4615,Z289,Z289⟩,⟨Z1395,(R (R Z7135 u34 34) u98 98),Z1395,Z1395⟩,Z2230,Z3191⟩,⟨⟨Z545,Z5267,Z545,Z545⟩,⟨(R u32 Z1574 32),(R (R (R (R Z7448 u13 13) u34 34) u77 77) u98 98),(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u112 Z2375 112),Z3437⟩,⟨⟨Z992,Z5730,Z992,Z992⟩,⟨(R Z1894 u53 53),(R (R Z7733 u34 34) u98 98),(R Z1894 u53 53),(R Z1894 u53 53)⟩,(R u114 Z2668 114),Z3658⟩,⟨⟨(R Z1198 u85 85),(R (R Z6886 u13 13) u77 77),(R Z1198 u85 85),(R Z1198 u85 85)⟩,(R u48 Z2041 48),(R (R Z2970 u50 50) u57 57),Z3873⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4067,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1245 96),Z6989,(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R (R Z2108 u9 9) u57 57),Z3035⟩,⟨⟨(R Z351 u67 67),Z4808,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1426 32),Z7330,(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2259 48),(R Z3236 u64 64)⟩,⟨⟨(R (R (R Z694 u10 10) u13 13) u16 16),Z5456,(R (R (R Z694 u10 10) u13 13) u16 16),(R (R (R Z694 u10 10) u13 13) u16 16)⟩,⟨(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R Z7526 u34 34) u98 98),(R (R u32 (R Z1642 u16 16) 32) u64 64),(R (R u32 (R Z1642 u16 16) 32) u64 64)⟩,(R u48 Z2411 48),Z3503⟩,⟨⟨Z1037,(R (R Z6769 u34 34) u98 98),Z1037,Z1037⟩,⟨Z1954,(R (R Z7753 u34 34) u98 98),Z1954,Z1954⟩,(R u114 Z2777 114),Z3735⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4355,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1316,(R (R Z7068 u13 13) u77 77),Z1316,Z1316⟩,(R Z2159 u10 10),Z3092⟩,⟨⟨(R Z400 u80 80),Z4886,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u21 Z1484 21),Z7386,(R u21 Z1484 21),(R u21 Z1484 21)⟩,Z2306,Z3324⟩,⟨⟨(R (R Z773 u77 77) u80 80),Z5623,(R (R Z773 u77 77) u80 80),(R (R Z773 u77 77) u80 80)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7592 u34 34) u98 98),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R u48 (R Z2471 u16 16) 48) u64 64),Z3559⟩,⟨⟨Z1121,Z6830,Z1121,Z1121⟩,⟨Z1991,Z7797,Z1991,Z1991⟩,(R (R Z2834 u115 115) u117 117),Z3794⟩⟩,⟨⟨⟨Z259,Z4523,Z259,Z259⟩,⟨Z1363,Z7103,Z1363,Z1363⟩,Z2212,(R Z3155 u117 117)⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5245,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1546 96),(R (R Z7422 u13 13) u77 77),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R Z2346 u77 77),Z3393⟩,⟨⟨Z941,Z5691,Z941,Z941⟩,⟨Z1851,Z7697,Z1851,Z1851⟩,Z2628,Z3615⟩,⟨⟨(R u21 Z1163 21),Z6850,(R u21 Z1163 21),(R u21 Z1163 21)⟩,Z2021,Z2873,Z3855⟩⟩,⟨⟨⟨Z300,Z4647,Z300,Z300⟩,⟨Z1400,Z7159,Z1400,Z1400⟩,Z2234,Z3203⟩,⟨⟨(R Z559 u67 67),Z5423,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1578 32),(R (R (R (R Z7452 u13 13) u34 34) u77 77) u98 98),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2385 112),Z3454⟩,⟨⟨Z997,Z5739,Z997,Z997⟩,⟨Z1901,(R (R Z7737 u34 34) u98 98),Z1901,Z1901⟩,Z2673,Z3668⟩,⟨⟨(R u32 Z1209 32),(R (R Z6922 u34 34) u98 98),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R u48 Z2048 48),(R u114 Z2989 114),Z3877⟩⟩⟩,⟨⟨⟨⟨Z141,Z4199,Z141,Z141⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z6995 u34 34) u98 98),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,Z2116,(R (R Z3049 u115 115) u121 121)⟩,⟨⟨Z365,Z4835,Z365,Z365⟩,⟨(R u96 Z1440 96),Z7347,(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u112 Z2273 112),Z3252⟩,⟨⟨(R u74 Z715 74),Z5483,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u96 Z1648 96),(R (R Z7530 u34 34) u98 98),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R u112 Z2431 112),Z3517⟩,⟨⟨(R u21 Z1056 21),(R (R Z6780 u13 13) u77 77),(R u21 Z1056 21),(R u21 Z1056 21)⟩,⟨Z1970,(R (R Z7757 u34 34) u98 98),Z1970,Z1970⟩,Z2795,Z3760⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z4383,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u74 Z1336 74),(R (R Z7073 u13 13) u77 77),(R u74 Z1336 74),(R u74 Z1336 74)⟩,Z2168,(R Z3104 u128 128)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z4953,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R (R Z1513 u77 77) u85 85),(R (R Z7402 u13 13) u77 77),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,(R Z2319 u13 13),Z3328⟩,⟨⟨Z894,Z5630,Z894,Z894⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7596 u34 34) u98 98),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,(R u112 Z2477 112),Z3564⟩,⟨⟨Z1141,Z6836,Z1141,Z1141⟩,Z2002,(R (R Z2839 u115 115) u117 117),Z3817⟩⟩,⟨⟨⟨Z267,Z4539,Z267,Z267⟩,⟨Z1376,Z7125,Z1376,Z1376⟩,Z2219,Z3163⟩,⟨⟨Z512,Z5256,Z512,Z512⟩,⟨(R u96 Z1556 96),(R (R Z7439 u13 13) u77 77),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u48 Z2350 48),Z3399⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5713,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R Z1865 u98 98),Z7702,(R Z1865 u98 98),(R Z1865 u98 98)⟩,Z2648,Z3619⟩,⟨⟨Z1180,Z6861,Z1180,Z1180⟩,Z2025,(R Z2892 u128 128),Z3861⟩⟩,⟨⟨⟨(R Z323 u3 3),Z4703,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1404,(R (R (R (R Z7297 u13 13) u34 34) u77 77) u98 98),Z1404,Z1404⟩,Z2238,(R Z3207 u128 128)⟩,⟨⟨(R Z564 u67 67),Z5434,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u96 Z1599 96),(R (R Z7484 u13 13) u77 77),(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u112 Z2389 112),Z3460⟩,⟨⟨Z1015,Z5749,Z1015,Z1015⟩,⟨(R Z1919 u97 97),(R (R Z7741 u34 34) u98 98),(R Z1919 u97 97),(R Z1919 u97 97)⟩,Z2748,Z3680⟩,⟨⟨(R u32 Z1216 32),(R (R Z6938 u13 13) u77 77),(R u32 Z1216 32),(R u32 Z1216 32)⟩,(R u112 Z2064 112),(R Z2995 u121 121),Z3881⟩⟩⟩,⟨⟨⟨⟨Z160,Z4275,Z160,Z160⟩,⟨(R (R Z1302 u81 81) u121 121),(R (R Z6999 u34 34) u98 98),(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,(R (R Z2133 u97 97) u121 121),Z3060⟩,⟨⟨(R Z379 u16 16),Z4849,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u96 Z1450 96),(R (R Z7353 u34 34) u98 98),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2280 112),(R Z3261 u128 128)⟩,⟨⟨Z742,Z5538,Z742,Z742⟩,⟨(R u49 (R u1 Z1675 1) 49),Z7542,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u112 Z2435 112),Z3524⟩,⟨⟨(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R Z6787 u13 13) u77 77),(R (R u21 (R Z1068 u17 17) 21) u53 53),(R (R u21 (R Z1068 u17 17) 21) u53 53)⟩,⟨(R Z1975 u98 98),(R (R Z7761 u34 34) u98 98),(R Z1975 u98 98),(R Z1975 u98 98)⟩,(R (R Z2808 u51 51) u53 53),Z3764⟩⟩,⟨⟨⟨(R u21 (R u1 Z213 1) 21),Z4403,(R u21 (R u1 Z213 1) 21),(R u21 (R u1 Z213 1) 21)⟩,⟨Z1340,(R (R Z7081 u13 13) u77 77),Z1340,Z1340⟩,Z2189,Z3121⟩,⟨⟨(R u65 Z447 65),Z5208,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1519,(R (R Z7407 u13 13) u77 77),Z1519,Z1519⟩,Z2332,Z3335⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5648,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1826,(R (R Z7689 u34 34) u98 98),Z1826,Z1826⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3572⟩,⟨⟨(R Z1145 u85 85),(R (R Z6842 u34 34) u98 98),(R Z1145 u85 85),(R Z1145 u85 85)⟩,Z2010,Z2853,Z3825⟩⟩,⟨⟨⟨Z277,Z4575,Z277,Z277⟩,⟨Z1385,(R (R Z7131 u34 34) u98 98),Z1385,Z1385⟩,Z2226,(R Z3182 u64 64)⟩,⟨⟨Z531,Z5263,Z531,Z531⟩,⟨(R u96 Z1560 96),(R (R (R (R Z7444 u13 13) u34 34) u77 77) u98 98),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u48 Z2360 48),Z3432⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z5721,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,⟨(R Z1870 u98 98),Z7706,(R Z1870 u98 98),(R Z1870 u98 98)⟩,(R (R Z2652 u50 50) u51 51),Z3652⟩,⟨⟨Z1193,Z6867,Z1193,Z1193⟩,(R u48 Z2032 48),Z2962,Z3866⟩⟩,⟨⟨⟨Z335,Z4719,Z335,Z335⟩,⟨Z1409,(R (R Z7304 u13 13) u77 77),Z1409,Z1409⟩,Z2242,Z3222⟩,⟨⟨(R (R Z591 u10 10) u16 16),Z5438,(R (R Z591 u10 10) u16 16),(R (R Z591 u10 10) u16 16)⟩,⟨(R u96 Z1603 96),Z7514,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R u48 Z2403 48),Z3465⟩,⟨⟨Z1019,Z5835,Z1019,Z1019⟩,⟨Z1924,(R (R Z7745 u34 34) u98 98),Z1924,Z1924⟩,(R (R Z2755 u50 50) u53 53),Z3707⟩,⟨⟨(R u96 Z1229 96),(R (R Z6949 u34 34) u98 98),(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2071 112),Z3009,Z3885⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),Z4023,(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1241 96),Z6983,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2083,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨(R Z347 u67 67),Z4773,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1420 32),Z7326,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2253 48),(R Z3232 u64 64)⟩,⟨⟨(R u74 Z605 74),Z5446,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1608 96),(R (R Z7523 u34 34) u98 98),(R u96 Z1608 96),(R u96 Z1608 96)⟩,(R u48 Z2408 48),Z3496⟩,⟨⟨Z1027,(R (R Z6738 u34 34) u98 98),Z1027,Z1027⟩,⟨(R Z1946 u34 34),(R (R Z7750 u34 34) u98 98),(R Z1946 u34 34),(R Z1946 u34 34)⟩,(R u114 Z2772 114),Z3716⟩⟩,⟨⟨⟨Z187,Z4335,Z187,Z187⟩,⟨Z1309,Z7060,Z1309,Z1309⟩,Z2142,(R Z3078 u64 64)⟩,⟨⟨Z386,Z4857,Z386,Z386⟩,⟨(R u96 Z1458 96),(R (R Z7358 u34 34) u98 98),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2292,Z3321⟩,⟨⟨Z767,Z5615,Z767,Z767⟩,⟨(R Z1787 u3 3),(R (R Z7589 u34 34) u98 98),(R Z1787 u3 3),(R Z1787 u3 3)⟩,(R u48 Z2461 48),Z3536⟩,⟨⟨(R u21 Z1102 21),(R (R Z6808 u34 34) u98 98),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1988,(R (R Z7766 u34 34) u98 98),Z1988,Z1988⟩,Z2822,Z3773⟩⟩,⟨⟨⟨Z247,Z4471,Z247,Z247⟩,⟨(R u74 Z1352 74),Z7090,(R u74 Z1352 74),(R u74 Z1352 74)⟩,Z2205,Z3147⟩,⟨⟨(R u74 Z498 74),Z5238,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1533 32),(R (R Z7416 u13 13) u77 77),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2343 u77 77),Z3378⟩,⟨⟨(R u114 Z924 114),Z5684,(R u114 Z924 114),(R u114 Z924 114)⟩,⟨Z1843,(R (R Z7694 u34 34) u98 98),Z1843,Z1843⟩,(R u114 (R u113 Z2555 113) 114),Z3596⟩,⟨⟨(R u21 Z1159 21),(R (R Z6847 u34 34) u98 98),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2017,Z2867,Z3842⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4631,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨Z1397,(R (R Z7136 u34 34) u98 98),Z1397,Z1397⟩,Z2231,Z3192⟩,⟨⟨Z548,Z5314,Z548,Z548⟩,⟨(R u32 Z1575 32),(R (R (R (R Z7449 u13 13) u34 34) u77 77) u98 98),(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u112 Z2376 112),Z3439⟩,⟨⟨Z993,Z5734,Z993,Z993⟩,⟨(R Z1896 u53 53),(R (R Z7734 u34 34) u98 98),(R Z1896 u53 53),(R Z1896 u53 53)⟩,(R u114 Z2669 114),Z3661⟩,⟨⟨(R Z1200 u85 85),Z6887,(R Z1200 u85 85),(R Z1200 u85 85)⟩,(R u48 Z2044 48),Z2984,Z3874⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4079,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u96 Z1247 96),(R (R Z6992 u34 34) u98 98),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R (R Z2109 u9 9) u57 57),Z3044⟩,⟨⟨(R Z352 u67 67),Z4810,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1430 32),(R (R Z7343 u34 34) u98 98),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2260 48),Z3248⟩,⟨⟨(R (R Z695 u13 13) u16 16),Z5460,(R (R Z695 u13 13) u16 16),(R (R Z695 u13 13) u16 16)⟩,⟨(R u96 Z1643 96),(R (R Z7527 u34 34) u98 98),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u112 Z2428 112),Z3505⟩,⟨⟨Z1040,Z6772,Z1040,Z1040⟩,⟨Z1958,(R (R Z7754 u34 34) u98 98),Z1958,Z1958⟩,Z2780,Z3756⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4363,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1328 u10 10),(R (R Z7069 u13 13) u77 77),(R Z1328 u10 10),(R Z1328 u10 10)⟩,(R (R Z2162 u10 10) u34 34),(R Z3099 u128 128)⟩,⟨⟨(R Z403 u80 80),Z4887,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R Z1489 u13 13),(R (R Z7398 u13 13) u77 77),(R Z1489 u13 13),(R Z1489 u13 13)⟩,Z2307,Z3325⟩,⟨⟨(R (R Z774 u77 77) u80 80),Z5625,(R (R Z774 u77 77) u80 80),(R (R Z774 u77 77) u80 80)⟩,⟨Z1796,(R (R Z7593 u34 34) u98 98),Z1796,Z1796⟩,(R u112 Z2472 112),Z3560⟩,⟨⟨Z1133,Z6831,Z1133,Z1133⟩,⟨Z1993,Z7798,Z1993,Z1993⟩,(R (R Z2835 u115 115) u117 117),Z3800⟩⟩,⟨⟨⟨Z261,Z4527,Z261,Z261⟩,⟨Z1369,(R (R Z7118 u34 34) u98 98),Z1369,Z1369⟩,Z2214,(R (R Z3156 u117 117) u121 121)⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5249,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1547 96),(R (R (R (R Z7434 u13 13) u34 34) u77 77) u98 98),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R Z2347 u77 77),Z3394⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5702,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨Z1852,Z7699,Z1852,Z1852⟩,Z2645,Z3616⟩,⟨⟨(R u21 Z1164 21),Z6856,(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2022,(R Z2887 u128 128),Z3858⟩⟩,⟨⟨⟨Z308,Z4659,Z308,Z308⟩,⟨Z1401,Z7167,Z1401,Z1401⟩,Z2235,Z3204⟩,⟨⟨(R Z560 u67 67),Z5431,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1580 32),(R (R Z7457 u13 13) u77 77),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2386 112),Z3455⟩,⟨⟨Z999,Z5743,Z999,Z999⟩,⟨Z1906,(R (R Z7738 u34 34) u98 98),Z1906,Z1906⟩,Z2674,Z3670⟩,⟨⟨(R u32 Z1210 32),(R (R Z6932 u13 13) u77 77),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u48 Z2050 48),(R u114 Z2990 114),Z3878⟩⟩⟩,⟨⟨⟨⟨Z156,Z4211,Z156,Z156⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R Z6996 u34 34) u98 98),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,Z2122,(R (R Z3051 u115 115) u121 121)⟩,⟨⟨Z366,Z4836,Z366,Z366⟩,⟨(R u96 Z1444 96),Z7348,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2274 112),Z3255⟩,⟨⟨(R u74 Z716 74),Z5491,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R u96 Z1649 96),Z7531,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u112 Z2432 112),Z3519⟩,⟨⟨(R u21 (R Z1063 u17 17) 21),(R (R Z6782 u13 13) u77 77),(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨(R Z1972 u98 98),(R (R Z7758 u34 34) u98 98),(R Z1972 u98 98),(R Z1972 u98 98)⟩,Z2796,Z3761⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4387,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1337,(R (R Z7076 u13 13) u77 77),Z1337,Z1337⟩,(R u74 Z2169 74),Z3105⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5008,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R (R Z1516 u77 77) u85 85),(R (R Z7404 u13 13) u77 77),(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,Z2326,Z3329⟩,⟨⟨Z895,Z5634,Z895,Z895⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z7612,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,(R u112 Z2478 112),Z3566⟩,⟨⟨(R Z1142 u85 85),(R (R Z6839 u34 34) u98 98),(R Z1142 u85 85),(R Z1142 u85 85)⟩,Z2004,Z2840,Z3820⟩⟩,⟨⟨⟨Z270,Z4543,Z270,Z270⟩,⟨Z1378,(R (R Z7128 u34 34) u98 98),Z1378,Z1378⟩,Z2223,Z3166⟩,⟨⟨Z518,Z5258,Z518,Z518⟩,⟨(R u96 Z1557 96),(R (R Z7440 u13 13) u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u48 Z2351 48),Z3424⟩,⟨⟨Z967,Z5715,Z967,Z967⟩,⟨(R Z1866 u98 98),Z7703,(R Z1866 u98 98),(R Z1866 u98 98)⟩,(R (R Z2649 u50 50) u51 51),Z3620⟩,⟨⟨Z1181,Z6863,Z1181,Z1181⟩,Z2027,Z2946,Z3862⟩⟩,⟨⟨⟨Z328,Z4707,Z328,Z328⟩,⟨Z1405,(R (R Z7300 u13 13) u77 77),Z1405,Z1405⟩,Z2239,(R Z3208 u128 128)⟩,⟨⟨Z565,Z5435,Z565,Z565⟩,⟨(R u96 Z1600 96),(R (R Z7485 u13 13) u77 77),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u112 Z2390 112),Z3462⟩,⟨⟨Z1016,Z5750,Z1016,Z1016⟩,⟨(R (R Z1920 u97 97) u117 117),(R (R Z7742 u34 34) u98 98),(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,Z2749,Z3701⟩,⟨⟨(R u32 Z1218 32),(R (R Z6940 u13 13) u77 77),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2065 112),Z2999,Z3882⟩⟩⟩,⟨⟨⟨⟨Z161,Z4299,Z161,Z161⟩,⟨(R (R Z1304 u81 81) u121 121),(R (R Z7000 u34 34) u98 98),(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,(R (R Z2134 u97 97) u121 121),Z3061⟩,⟨⟨Z380,Z4851,Z380,Z380⟩,⟨(R u96 Z1451 96),(R (R Z7354 u34 34) u98 98),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2281 112),(R Z3262 u128 128)⟩,⟨⟨(R (R Z746 u13 13) u16 16),Z5596,(R (R Z746 u13 13) u16 16),(R (R Z746 u13 13) u16 16)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z7558,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,(R u112 Z2436 112),Z3525⟩,⟨⟨Z1095,(R (R Z6789 u13 13) u77 77),Z1095,Z1095⟩,⟨(R Z1976 u98 98),(R (R Z7762 u34 34) u98 98),(R Z1976 u98 98),(R Z1976 u98 98)⟩,(R (R Z2809 u51 51) u53 53),Z3765⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4407,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u74 Z1341 74),Z7084,(R u74 Z1341 74),(R u74 Z1341 74)⟩,Z2192,(R (R Z3130 u53 53) u57 57)⟩,⟨⟨(R u65 Z452 65),Z5209,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1520 32),(R (R Z7409 u13 13) u77 77),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2333,Z3337⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5650,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨Z1828,(R (R Z7690 u34 34) u98 98),Z1828,Z1828⟩,(R u114 (R u113 Z2549 113) 114),Z3575⟩,⟨⟨(R Z1146 u85 85),(R (R Z6843 u34 34) u98 98),(R Z1146 u85 85),(R Z1146 u85 85)⟩,Z2013,(R Z2861 u64 64),Z3826⟩⟩,⟨⟨⟨Z281,Z4579,Z281,Z281⟩,⟨Z1388,(R (R Z7132 u34 34) u98 98),Z1388,Z1388⟩,Z2227,(R Z3184 u64 64)⟩,⟨⟨(R Z535 u9 9),Z5264,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1561 96),(R (R (R (R Z7445 u13 13) u34 34) u77 77) u98 98),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u48 Z2361 48),Z3433⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z5722,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,⟨Z1871,Z7707,Z1871,Z1871⟩,(R u114 Z2665 114),Z3653⟩,⟨⟨(R Z1195 u85 85),Z6870,(R Z1195 u85 85),(R Z1195 u85 85)⟩,(R u48 Z2035 48),Z2965,Z3868⟩⟩,⟨⟨⟨Z336,Z4727,Z336,Z336⟩,⟨Z1411,(R (R Z7305 u13 13) u77 77),Z1411,Z1411⟩,(R u48 Z2243 48),Z3224⟩,⟨⟨(R u74 Z593 74),Z5439,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1604 96),Z7515,(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R u48 Z2404 48),Z3467⟩,⟨⟨Z1021,Z5847,Z1021,Z1021⟩,⟨Z1927,(R (R Z7746 u34 34) u98 98),Z1927,Z1927⟩,(R (R Z2756 u50 50) u53 53),Z3708⟩,⟨⟨(R u96 Z1232 96),(R (R Z6961 u34 34) u98 98),(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2073 112),Z3018,Z3886⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24038 ok24038)
