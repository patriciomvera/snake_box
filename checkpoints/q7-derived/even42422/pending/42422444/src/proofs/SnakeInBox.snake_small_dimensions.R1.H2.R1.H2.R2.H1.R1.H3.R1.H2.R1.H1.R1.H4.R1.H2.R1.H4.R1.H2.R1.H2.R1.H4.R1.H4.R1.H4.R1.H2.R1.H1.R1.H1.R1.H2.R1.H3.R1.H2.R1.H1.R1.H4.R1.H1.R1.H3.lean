import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1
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
private def s32935 : Store4 := (node (node (node (node (node (node (lf 286731) (lf 3195235) (lf 286731) (lf 286731)) (node (lf 101716168319113) (lf 8855193846986918133790) (lf 101716168319113) (lf 101716168319113)) (node (lf 14698537165) (lf 1157559253780561928) (lf 14698537165) (lf 14698537165)) (node (lf 69826438324271) (lf 7305649321597894688782) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 918828892453732493) (lf 927820693310300176) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 11879702701) (lf 8043600163634562908200) (lf 11879702701) (lf 11879702701)) (node (lf 133055269994707) (lf 738678859909857306) (lf 133055269994707) (lf 133055269994707)) (node (lf 8121131065) (lf 8781388854094412939290) (lf 8121131065) (lf 8121131065))) (node (node (lf 47832447049751) (lf 5829873768000938803216) (lf 47832447049751) (lf 47832447049751)) (node (lf 16711622825) (lf 9150548926545760272430) (lf 16711622825) (lf 16711622825)) (node (lf 16846119067) (lf 5239505895649074839560) (lf 16846119067) (lf 16846119067)) (node (lf 3285391) (lf 9224416980828165046342) (lf 3285391) (lf 3285391))) (node (node (lf 1319071) (lf 9371846792941266337816) (lf 1319071) (lf 1319071)) (node (lf 1056825) (lf 9372026963314640552008) (lf 1056825) (lf 1056825)) (node (lf 876579) (lf 7748272099076415275020) (lf 876579) (lf 876579)) (lf 3391789))) (node (node (node (lf 891803995215036551) (lf 3375473) (lf 891803995215036551) (lf 891803995215036551)) (node (lf 1417261) (lf 8043591150937750011934) (lf 1417261) (lf 1417261)) (node (lf 61028197523471) (lf 1044923633632083980) (lf 61028197523471) (lf 61028197523471)) (node (lf 1144046262788145326) (lf 9224263827654508593166) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 9961593105864873598986) (lf 1134993975837745182) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 16241836212) (lf 8855364989270316662824) (lf 16241836212) (lf 16241836212)) (node (lf 5839151127) (lf 1157562553523453978) (lf 5839151127) (lf 5839151127)) (node (lf 69827243499579) (lf 9224317877447106904090) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 50031738724379) (lf 9297870661063897497616) (lf 50031738724379) (lf 50031738724379)) (node (lf 16845856923) (lf 9371846809433940754486) (lf 16845856923) (lf 16845856923)) (node (lf 14832804045) (lf 7748272096877392019464) (lf 14832804045) (lf 14832804045)) (lf 3244301)) (node (node (lf 125906229469349) (lf 9150296715071022415900) (lf 125906229469349) (lf 125906229469349)) (node (lf 2105505) (lf 9150666041026793046100) (lf 2105505) (lf 2105505)) (node (lf 16040911015) (lf 7748326142271943819276) (lf 16040911015) (lf 16040911015)) (lf 3391803))) (node (node (node (lf 110510650499205) (lf 3342711) (lf 110510650499205) (lf 110510650499205)) (node (lf 1433647) (lf 7896107270340352737310) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125265038) (lf 747686058359308302) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2007157) (lf 1098962979258581014) (lf 2007157) (lf 2007157))) (node (node (lf 26939175854089) (lf 981884780365135907) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443154597) (lf 9150395803058917769260) (lf 16443154597) (lf 16443154597)) (node (lf 8120901717) (lf 1157562554194542628) (lf 8120901717) (lf 8120901717)) (node (lf 14020102025499227619420) (lf 9002902910864219226148) (lf 14020102025499227619420) (lf 14020102025499227619420))) (node (node (lf 1286173) (lf 7379508356586416799760) (lf 1286173) (lf 1286173)) (node (lf 12685058221) (lf 7896134307331279798330) (lf 12685058221) (lf 12685058221)) (node (lf 17114587355) (lf 8781343808202534502408) (lf 17114587355) (lf 17114587355)) (lf 3424537)) (node (node (lf 127004935774343) (lf 7379517370382741323804) (lf 127004935774343) (lf 127004935774343)) (node (lf 113812943986823) (lf 9372081016405773746266) (lf 113812943986823) (lf 113812943986823)) (node (lf 132506789159081) (lf 9002758782482003574796) (lf 132506789159081) (lf 132506789159081)) (lf 3211591))) (node (node (node (lf 15944059559947) (lf 3441021) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040452263) (lf 9298239963929923944478) (lf 16040452263) (lf 16040452263)) (node (lf 14027432137) (lf 90168610816022) (lf 14027432137) (lf 14027432137)) (node (lf 9298276040563618513076) (lf 1071965570347876374) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 14295474329) (lf 1080981565829988387) (lf 14295474329) (lf 14295474329)) (node (lf 3825655849) (lf 8043618181331607306286) (lf 3825655849) (lf 3825655849)) (node (lf 1794139) (lf 1157555959406379078) (lf 1794139) (lf 1794139)) (node (lf 2105473) (lf 9224263840848648126502) (lf 2105473) (lf 2105473))) (node (node (lf 52231030431771) (lf 6862891440528599253016) (lf 52231030431771) (lf 52231030431771)) (node (lf 12819325111) (lf 9372062984415078187066) (lf 12819325111) (lf 12819325111)) (node (lf 106390194915959185433296928) (lf 8560181037701221892104) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3178789)) (node (node (lf 57727112224777) (lf 8043735265026314502172) (lf 57727112224777) (lf 57727112224777)) (node (lf 57729259986953) (lf 1157503178686709768) (lf 57729259986953) (lf 57729259986953)) (node (lf 16980418733) (lf 738668406630432782) (lf 16980418733) (lf 16980418733)) (lf 3227987)))) (node (node (node (node (lf 9463472261) (lf 3342691) (lf 9463472261) (lf 9463472261)) (node (lf 6789194545579406164104) (lf 6862963501421172195358) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 1786062) (lf 1157503178955145228) (lf 1786062) (lf 1786062)) (node (lf 132507192058063) (lf 9002749776382260445198) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 25839664226315) (lf 963853888912646168) (lf 25839664226315) (lf 25839664226315)) (node (lf 11879686313) (lf 7379535391378320605224) (lf 11879686313) (lf 11879686313)) (node (lf 7852433491) (lf 1157516374034399258) (lf 7852433491) (lf 7852433491)) (node (lf 1153058410180837560) (lf 7748380193164053757978) (lf 1153058410180837560) (lf 1153058410180837560))) (node (node (lf 1253401) (lf 7895909104260166680592) (lf 1253401) (lf 1253401)) (node (lf 1414164371881811994) (lf 9372080992216517935150) (lf 1414164371881811994) (lf 1414164371881811994)) (node (lf 8389369947) (lf 6124949611188743929864) (lf 8389369947) (lf 8389369947)) (node (lf 3350935) (lf 8781695129655400267858) (lf 3350935) (lf 3350935))) (node (node (lf 303139) (lf 9372080980121890029592) (lf 303139) (lf 303139)) (node (lf 1564849) (lf 9372062994310682837068) (lf 1564849) (lf 1564849)) (node (lf 1990887) (lf 9224011624975863758860) (lf 1990887) (lf 1990887)) (lf 3359023))) (node (node (node (lf 40134926016521) (lf 3482023) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879686309) (lf 8043600158137004769310) (lf 11879686309) (lf 11879686309)) (node (lf 100949364644900102929432590) (lf 1098955282677243916) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 111225898279995991730552880) (lf 9224317870850037137422) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 113811198713999) (lf 1144006672784883747) (lf 113811198713999) (lf 113811198713999)) (node (lf 64325255864357) (lf 8855401018067335692328) (lf 64325255864357) (lf 64325255864357)) (node (lf 103366625961301253300994070) (lf 1157516374705487908) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 13946306040904549089338) (lf 9003083049351756234778) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 10404224882845128286218) (lf 7379454313390888255504) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 4094124061) (lf 8855401025763917086774) (lf 4094124061) (lf 4094124061)) (node (lf 14832738461) (lf 9224011622776840503304) (lf 14832738461) (lf 14832738461)) (lf 3293455)) (node (node (lf 1026915284316102788) (lf 7379454319987958022172) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 178126521466952) (lf 8855419057754612645974) (lf 178126521466952) (lf 178126521466952)) (node (lf 66528037642313) (lf 9224065668171392303116) (lf 66528037642313) (lf 66528037642313)) (lf 3440961))) (node (node (node (lf 110512261177481) (lf 3473785) (lf 110512261177481) (lf 110512261177481)) (node (lf 61026049777679) (lf 8043699237328807100446) (lf 61026049777679) (lf 61026049777679)) (node (lf 7583965263) (lf 945844441963970574) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 945846087204503574) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 82209907356971112272592904) (lf 981886979388424227) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16443187381) (lf 9150485875051465343020) (lf 16443187381) (lf 16443187381)) (node (lf 8120901657) (lf 1157540564095877158) (lf 8120901657) (lf 8120901657)) (node (lf 14020102025498824769596) (lf 9002956954059747770404) (lf 14020102025498824769596) (lf 14020102025498824769596))) (node (node (lf 10478164998020239958042) (lf 9371765723749927010320) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 16980091053) (lf 9298113878533520130106) (lf 16980091053) (lf 16980091053)) (node (lf 14967038111) (lf 7305649318299359805448) (lf 14967038111) (lf 14967038111)) (lf 3195163)) (node (node (lf 819750800968704134) (lf 7379535384781250838556) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 118211393151111) (lf 9372081032898448162936) (lf 118211393151111) (lf 118211393151111)) (node (lf 8855486620552901755048) (lf 8781541968785162420236) (lf 8855486620552901755048) (lf 8855486620552901755048)) (lf 3342663))) (node (node (node (lf 42334217707533) (lf 3359103) (lf 42334217707533) (lf 42334217707533)) (node (lf 131403384938639) (lf 7379481348182792060968) (lf 131403384938639) (lf 131403384938639)) (node (lf 14027399313) (lf 108862456250390) (lf 14027399313) (lf 14027399313)) (node (lf 9298276040562678857908) (lf 1071972167417741334) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 12147990661) (lf 1080983764853276707) (lf 12147990661) (lf 12147990661)) (node (lf 8120639541) (lf 9150485876150976970798) (lf 8120639541) (lf 8120639541)) (node (lf 67626072694811) (lf 1044950573076250706) (lf 67626072694811) (lf 67626072694811)) (node (lf 1056881) (lf 9224317884044176670758) (lf 1056881) (lf 1056881))) (node (node (lf 86441664369572614550798350) (lf 6862900447727854010392) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 12819292335) (lf 9150512912042392404040) (lf 12819292335) (lf 12819292335)) (node (lf 2105567) (lf 8560235080896750436360) (lf 2105567) (lf 2105567)) (lf 3309861)) (node (node (lf 89464347826477860678582280) (lf 9298140883638609985564) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7047028745) (lf 738678858701897736) (lf 7047028745) (lf 7047028745)) (node (lf 138554573095084) (lf 1044913185855029262) (lf 138554573095084) (lf 138554573095084)) (lf 3391829)))) (node (node (node (node (lf 11074117765) (lf 3342697) (lf 11074117765) (lf 11074117765)) (node (lf 8560118009301034123400) (lf 7600842271570151194654) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 1495245659191222284) (lf 738678858970333196) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 132507191861423) (lf 8560036925811680657422) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 43433863553039) (lf 783713199668355102) (lf 43433863553039) (lf 43433863553039)) (node (lf 16174686377) (lf 7600959370658021179432) (lf 16174686377) (lf 16174686377)) (node (lf 16443416787) (lf 1157540563290570778) (lf 16443416787) (lf 16443416787)) (node (lf 69827377979499) (lf 9224119719063502241818) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 12416393353) (lf 6641539514444890226704) (lf 12416393353) (lf 12416393353)) (node (lf 12685107355) (lf 9371864822732938641460) (lf 12685107355) (lf 12685107355)) (node (lf 6241820701) (lf 8781280757807751200776) (lf 6241820701) (lf 6241820701)) (node (lf 3514795) (lf 9224471042715391262824) (lf 3514795) (lf 3514795))) (node (node (lf 10773132750418941878306) (lf 6862900449926877265948) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 1548465) (lf 9150548944137946316878) (lf 1548465) (lf 1548465)) (node (lf 15638241445) (lf 945832893064855564) (lf 15638241445) (lf 15638241445)) (lf 3506479))) (node (node (node (lf 1188989886728962057) (lf 3277173) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 11611185293) (lf 7600896314765679738910) (lf 11611185293) (lf 11611185293)) (node (lf 14966972615) (lf 88520215674894) (lf 14966972615) (lf 14966972615)) (node (lf 16175145137) (lf 9003083042754686468110) (lf 16175145137) (lf 16175145137))) (node (node (lf 783713206245908614) (lf 963865983540641827) (lf 783713206245908614) (lf 783713206245908614)) (node (lf 1387172460663054372) (lf 9150566937645734903848) (lf 1387172460663054372) (lf 1387172460663054372)) (node (lf 999917878962176198) (lf 1157540563961659428) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 140204578857179) (lf 7748380198661611896868) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 120407194837147) (lf 7379472327789397770256) (lf 120407194837147) (lf 120407194837147)) (node (lf 8389107765) (lf 9150666024534118629430) (lf 8389107765) (lf 8389107765)) (node (lf 6376087583) (lf 945830694041600008) (lf 6376087583) (lf 6376087583)) (lf 3490065)) (node (node (lf 30239724216359) (lf 9297933718055750565916) (lf 30239724216359) (lf 30239724216359)) (node (lf 1630279) (lf 9150666042126304673878) (lf 1630279) (lf 1630279)) (node (lf 1621361844068098120) (lf 8560027917512914272268) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3547567))) (node (node (node (lf 7379454313395251101828) (lf 3195259) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 11142328850567662002190) (lf 9371873817837565493278) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 5436448785) (lf 1071945231530573838) (lf 5436448785) (lf 5436448785)) (node (lf 139104664576213) (lf 1125990074983677974) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 79724190736521) (lf 981896874993221667) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825655847) (lf 9298276000423524368428) (lf 3825655847) (lf 3825655847)) (node (lf 14564384921) (lf 1157555957258895398) (lf 14564384921) (lf 14564384921)) (node (lf 2089087) (lf 9224416962136467374116) (lf 2089087) (lf 2089087))) (node (node (lf 14832345229) (lf 8043681215233716191248) (lf 14832345229) (lf 14832345229)) (node (lf 4228341791) (lf 9371909862027747311674) (lf 4228341791) (lf 4228341791)) (node (lf 778333) (lf 9224110701968642834440) (lf 778333) (lf 778333)) (lf 3326235)) (node (node (lf 1035927981531652230) (lf 8855274910680699322396) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 963883583378350214) (lf 141302814277665) (lf 963883583378350214) (lf 963883583378350214)) (node (lf 8255299691) (lf 8781596011980690964492) (lf 8255299691) (lf 8255299691)) (lf 3391821))) (node (node (node (lf 95118293082253) (lf 684626310546522128) (lf 95118293082253) (lf 95118293082253)) (node (lf 3288719377) (lf 8855220874082240544808) (lf 3288719377) (lf 3288719377)) (node (lf 1522266157846528083) (lf 127554154201110) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 8523538487) (lf 1126027458379579414) (lf 8523538487) (lf 8523538487))) (node (node (lf 98966516727940) (lf 1135039055815114787) (lf 98966516727940) (lf 98966516727940)) (node (lf 12416639157) (lf 9150512897748741242926) (lf 12416639157) (lf 12416639157)) (node (lf 14832853147) (lf 1126015366369067090) (lf 14832853147) (lf 14832853147)) (node (lf 2105585) (lf 9003083055948826001446) (lf 2105585) (lf 2105585))) (node (node (lf 999903581619609754) (lf 7379481339386699038744) (lf 999903581619609754) (lf 999903581619609754)) (node (lf 17114325167) (lf 8043744296414825070664) (lf 17114325167) (lf 17114325167)) (node (lf 2105565) (lf 9003056017858387312648) (lf 2105565) (lf 2105565)) (lf 3227943)) (node (node (lf 128104447402149) (lf 9372062967922403770396) (lf 128104447402149) (lf 128104447402149)) (node (lf 119310502125705) (lf 1157533965012746248) (lf 119310502125705) (lf 119310502125705)) (node (lf 1957999) (lf 6051225688587089690638) (lf 1957999) (lf 1957999)) (lf 3375457)))) (node (node (node (node (lf 13355786375) (lf 3260783) (lf 13355786375) (lf 13355786375)) (node (lf 12483674284) (lf 9150368773764572102686) (lf 12483674284) (lf 12483674284)) (node (lf 14832738445) (lf 891801246301208588) (lf 14832738445) (lf 14832738445)) (node (lf 140203773255855) (lf 7748524301755060109326) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 43433863667727) (lf 963857187447529502) (lf 43433863667727) (lf 43433863667727)) (node (lf 16308986037) (lf 9150485872852442087464) (lf 16308986037) (lf 16308986037)) (node (lf 5973401623) (lf 1157555956453589018) (lf 5973401623) (lf 5973401623)) (node (lf 68727732002875) (lf 9002902905366661087258) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 17044376608779) (lf 7895918111459421437968) (lf 17044376608779) (lf 17044376608779)) (node (lf 16845889723) (lf 8043618185729653817398) (lf 16845889723) (lf 16845889723)) (node (lf 14832853205) (lf 5682236760618164142088) (lf 14832853205) (lf 14832853205)) (lf 3211529)) (node (node (lf 99517413531813) (lf 7822131141761518780444) (lf 99517413531813) (lf 99517413531813)) (node (lf 1515681) (lf 9372026966613175435342) (lf 1515681) (lf 1515681)) (node (lf 16040927463) (lf 1125976880844029964) (lf 16040927463) (lf 16040927463)) (lf 3359031))) (node (node (node (lf 92919001325703) (lf 3228023) (lf 92919001325703) (lf 92919001325703)) (node (lf 1417357) (lf 9150422816960100646942) (lf 1417357) (lf 1417357)) (node (lf 14966972559) (lf 738668406630522894) (lf 14966972559) (lf 14966972559)) (node (lf 2007283) (lf 747682203089190934) (lf 2007283) (lf 2007283))) (node (node (lf 927837191354310790) (lf 963869282075574307) (lf 927837191354310790) (lf 927837191354310790)) (node (lf 12685058213) (lf 9298275998224501112872) (lf 12685058213) (lf 12685058213)) (node (lf 122060220809414) (lf 1157555957124677668) (lf 122060220809414) (lf 122060220809414)) (node (lf 1144052860663316666) (lf 9224119724561060380708) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 119857371906203) (lf 8855220860888101011472) (lf 119857371906203) (lf 119857371906203)) (node (lf 12685107381) (lf 8043681238323460374586) (lf 12685107381) (lf 12685107381)) (node (lf 6375989279) (lf 6125012661583527231496) (lf 6375989279) (lf 6375989279)) (lf 3293463)) (node (node (lf 1324087980348203042) (lf 8043564128240474112028) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 179226167279687) (lf 9372081014206750490710) (lf 179226167279687) (lf 179226167279687)) (node (lf 128108608430249) (lf 7305658327697637818380) (lf 128108608430249) (lf 128108608430249)) (lf 3260741))) (node (node (node (lf 1006739467) (lf 3309947) (lf 1006739467) (lf 1006739467)) (node (lf 16040468655) (lf 8855419026968287068190) (lf 16040468655) (lf 16040468655)) (node (lf 14027448525) (lf 1157562552718147598) (lf 14027448525) (lf 14027448525)) (node (lf 136905641074869) (lf 1098969576328445974) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 1080977167783411747) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12819292327) (lf 7600878309163263246382) (lf 12819292327) (lf 12819292327)) (node (lf 16711885001) (lf 1157540566243360838) (lf 16711885001) (lf 16711885001)) (node (lf 1153061709118554302) (lf 7748524314949199642662) (lf 1153061709118554302) (lf 1153061709118554302))) (node (node (lf 34636696870935) (lf 9372026932528314974224) (lf 34636696870935) (lf 34636696870935)) (node (lf 8523341879) (lf 9371927876426256826426) (lf 8523341879) (lf 8523341879)) (node (lf 729169) (lf 8781397851398063046664) (lf 729169) (lf 729169)) (lf 3490077)) (node (node (lf 57727112241189) (lf 8043681221830785957916) (lf 57727112241189) (lf 57727112241189)) (node (lf 1646665) (lf 137449759055994) (lf 1646665) (lf 1646665)) (node (lf 16980517069) (lf 9003056020057410568204) (lf 16980517069) (lf 16980517069)) (lf 3359055))) (node (node (node (lf 112711552966797) (lf 810727101253836816) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583703085) (lf 7379517376979811090472) (lf 7583703085) (lf 7583703085)) (node (lf 120410953392339) (lf 134151224066070) (lf 120410953392339) (lf 120410953392339)) (node (lf 205617130815542) (lf 6125057707475405668378) (lf 205617130815542) (lf 205617130815542))) (node (node (lf 116560313417860) (lf 5756068777307456864272) (lf 116560313417860) (lf 116560313417860)) (node (lf 12416622761) (lf 9298113871936450363438) (lf 12416622761) (lf 12416622761)) (node (lf 14967070875) (lf 1157562558757945448) (lf 14967070875) (lf 14967070875)) (node (lf 3219847) (lf 8781596043866528170054) (lf 3219847) (lf 3219847))) (node (node (lf 270367) (lf 8043618169236979400728) (lf 270367) (lf 270367)) (node (lf 516145) (lf 9371909869724328706120) (lf 516145) (lf 516145)) (node (lf 1777825) (lf 9224470989938833129480) (lf 1777825) (lf 1777825)) (lf 3375401)) (node (node (lf 128105521160359) (lf 7379454321087469649950) (lf 128105521160359) (lf 128105521160359)) (node (lf 1044949476249747592) (lf 1157552656710696968) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 69826572574799) (lf 8559982882616152113166) (lf 69826572574799) (lf 69826572574799)) (lf 3490145))))) (node (node (node (node (node (lf 17314365450) (lf 3228003) (lf 17314365450) (lf 17314365450)) (node (lf 128105521160357) (lf 9150341752166807830558) (lf 128105521160357) (lf 128105521160357)) (node (lf 14631420108) (lf 1125988426656464904) (lf 14631420108) (lf 14631420108)) (node (lf 61030076637231) (lf 7748371179367729233934) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 918828892453707908) (lf 963849490866135056) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 11879702697) (lf 8855256902879259574312) (lf 11879702697) (lf 11879702697)) (node (lf 133055538430163) (lf 738675009941438490) (lf 133055538430163) (lf 133055538430163)) (node (lf 113643749955257345633878072) (lf 9002749782979330211866) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 1252030385236410391) (lf 6641530507245635469328) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 16711622809) (lf 9371909855430677545006) (lf 16711622809) (lf 16711622809)) (node (lf 9224371956933029675162) (lf 630578716099051528) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3293443) (lf 9003083073541012045894) (lf 3293443) (lf 3293443))) (node (node (lf 1319069) (lf 9371909843336049639448) (lf 1319069) (lf 1319069)) (node (lf 96718788214909369626001440) (lf 9372062992111659581512) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 23757406242) (lf 8559928838321111941132) (lf 23757406242) (lf 23757406242)) (lf 3457325))) (node (node (node (lf 1122313) (lf 3408241) (lf 1122313) (lf 1122313)) (node (lf 11068316686594672459788) (lf 6863008537417445982238) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 61029271330831) (lf 1157552656979132428) (lf 61029271330831) (lf 61029271330831)) (node (lf 1144045712428351662) (lf 8560235084195285319694) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 87420906365063) (lf 1144001175226703902) (lf 87420906365063) (lf 87420906365063)) (node (lf 16241868980) (lf 9150512894450206359592) (lf 16241868980) (lf 16241868980)) (node (lf 6376054855) (lf 747687700647411745) (lf 6376054855) (lf 6376054855)) (node (lf 67627146502203) (lf 8781695098869074690074) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 32437673615371) (lf 9371657637358869921808) (lf 32437673615371) (lf 32437673615371)) (node (lf 1548349) (lf 7896134305132256542774) (lf 1548349) (lf 1548349)) (node (lf 16980353237) (lf 8559928836122088685576) (lf 16980353237) (lf 16980353237)) (lf 3162383)) (node (node (lf 125906229502117) (lf 9297870667660967264284) (lf 125906229502117) (lf 125906229502117)) (node (lf 9445588753034933305504) (lf 9372026969911710318676) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 15503777959) (lf 8559982881516640485388) (lf 15503777959) (lf 15503777959)) (lf 3350935))) (node (node (node (lf 110512261111941) (lf 3408249) (lf 110512261111941) (lf 110512261111941)) (node (lf 26941189316623) (lf 8043681222930297585694) (lf 26941189316623) (lf 26941189316623)) (node (lf 1712209) (lf 1157516373229092878) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 1125984577425457174) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 26939175837705) (lf 1116992771199516707) (lf 26939175837705) (lf 26939175837705)) (node (lf 2007221) (lf 9297969755648862617644) (lf 2007221) (lf 2007221)) (node (lf 5973385241) (lf 891803996489564198) (lf 5973385241) (lf 5973385241)) (node (lf 14020102025499227619388) (lf 9224263839749136498724) (lf 14020102025499227619388) (lf 14020102025499227619388))) (node (node (lf 33537051025421) (lf 7379517363785671557136) (lf 33537051025421) (lf 33537051025421)) (node (lf 12685058205) (lf 8043708259921224646714) (lf 12685058205) (lf 12685058205)) (node (lf 14967070879) (lf 9002704737087451774984) (lf 14967070879) (lf 14967070879)) (lf 3473689)) (node (node (lf 100617059360903) (lf 7896026204447548293148) (lf 100617059360903) (lf 100617059360903)) (node (lf 127008023060679) (lf 9298276037806919712880) (lf 127008023060679) (lf 127008023060679)) (node (lf 136904835670185) (lf 9224119711366920847372) (lf 136904835670185) (lf 136904835670185)) (lf 3227975))) (node (node (node (lf 42334217674763) (lf 3473789) (lf 42334217674763) (lf 42334217674763)) (node (lf 12819226767) (lf 9372026940224896368670) (lf 12819226767) (lf 12819226767)) (node (lf 16174948557) (lf 141298250317846) (lf 16174948557) (lf 16174948557)) (node (lf 9298276040563618382004) (lf 1098987168514752534) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 12147957893) (lf 1117010363385823267) (lf 12147957893) (lf 12147957893)) (node (lf 3825655833) (lf 7600959373956556062766) (lf 3825655833) (lf 3825655833)) (node (lf 51133398278171) (lf 1157559257941311558) (lf 51133398278171) (lf 51133398278171)) (node (lf 1056895) (lf 8560235097389424853030) (lf 1056895) (lf 1056895))) (node (node (lf 34636696838159) (lf 7379400274593406222360) (lf 34636696838159) (lf 34636696838159)) (node (lf 12819325103) (lf 9372080998813587701818) (lf 12819325103) (lf 12819325103)) (node (lf 1827037) (lf 8781541966586139164680) (lf 1827037) (lf 1827037)) (lf 3195173)) (node (node (lf 89462576903014139050622984) (lf 8043744272225569259548) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 7047094345) (lf 88519813021704) (lf 7047094345) (lf 7047094345)) (node (lf 15369609389) (lf 747675606019391502) (lf 15369609389) (lf 15369609389)) (lf 3277139)))) (node (node (node (node (lf 1122437) (lf 3178857) (lf 1122437) (lf 1122437)) (node (lf 8560118009301034123428) (lf 8043555122140730982430) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 1679437) (lf 88520081457164) (lf 1679437) (lf 1679437)) (node (lf 132507192058031) (lf 9224110705267177717774) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 43431850270731) (lf 981868287690563608) (lf 43431850270731) (lf 43431850270731)) (node (lf 11879686289) (lf 8043618178033072422952) (lf 11879686289) (lf 11879686289)) (node (lf 12544308438262711230546) (lf 891801247240732698) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 1153058409375531192) (lf 8560036932408750424090) (lf 1153058409375531192) (lf 1153058409375531192))) (node (node (lf 10330573028833030774806) (lf 8043483056850111528976) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1414197357364871227) (lf 9371765743541136310324) (lf 1414197357364871227) (lf 1414197357364871227)) (node (lf 6241869853) (lf 7305541231908302716936) (lf 6241869853) (lf 6241869853)) (node (lf 3416479) (lf 9003056058540317540434) (lf 3416479) (lf 3416479))) (node (node (lf 319523) (lf 6198817663272125448220) (lf 319523) (lf 319523)) (node (lf 1564833) (lf 9372081008709192351820) (lf 1564833) (lf 1564833)) (node (lf 16242229476) (lf 738667307118805004) (lf 16242229476) (lf 16242229476)) (lf 3408175))) (node (node (node (lf 40134926082057) (lf 3506545) (lf 40134926082057) (lf 40134926082057)) (node (lf 11879686285) (lf 9150404802561591132190) (lf 11879686285) (lf 11879686285)) (node (lf 14027448519) (lf 1098966829160628236) (lf 14027448519) (lf 14027448519)) (node (lf 13577380161131920359472) (lf 8781695092272004923406) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96217938911367) (lf 963864884028997667) (lf 96217938911367) (lf 96217938911367)) (node (lf 1387141674337476644) (lf 9150548923247225389096) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 119311441748167) (lf 891802896977936420) (lf 119311441748167) (lf 119311441748167)) (node (lf 140204713140467) (lf 9224443978236673507354) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10404368998033204142090) (lf 8855193839290336739344) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 8389107771) (lf 9150548930943806783542) (lf 8389107771) (lf 8389107771)) (node (lf 16980353181) (lf 693629111150755848) (lf 16980353181) (lf 16980353181)) (lf 3408145)) (node (node (lf 1026919682362613892) (lf 8043537106642709839900) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 21743894600) (lf 9150566962934502342742) (lf 21743894600) (lf 21743894600)) (node (lf 66528037642281) (lf 6125057699778824273932) (lf 66528037642281) (lf 66528037642281)) (lf 3473729))) (node (node (node (lf 110512261243017) (lf 3506553) (lf 110512261243017) (lf 110512261243017)) (node (lf 11142112670088899641358) (lf 7896134291938117009438) (lf 11142112670088899641358) (lf 11142112670088899641358)) (node (lf 5436465169) (lf 1157540562485264398) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768852) (lf 1044925280483049494) (lf 1675407239156768852) (lf 1675407239156768852))) (node (node (lf 82209907429036952849072140) (lf 1080966172666970147) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12685058213) (lf 9150539918246993887276) (lf 12685058213) (lf 12685058213)) (node (lf 14564384981) (lf 1044926383820439590) (lf 14564384981) (lf 14564384981)) (node (lf 16980599029) (lf 9224317882944665042980) (lf 16980599029) (lf 16980599029))) (node (node (lf 10478164998020239958028) (lf 7379535378184181071888) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 16980091037) (lf 8043744288718243676218) (lf 16980091037) (lf 16980091037)) (node (lf 17114587343) (lf 7748371176069194350600) (lf 17114587343) (lf 17114587343)) (lf 3244315)) (node (node (lf 1035927981531660455) (lf 7527109337371195686940) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 127007486173319) (lf 88520082333708) (lf 127007486173319) (lf 127007486173319)) (node (lf 9150634525732254580904) (lf 9002902897670079692812) (lf 9150634525732254580904) (lf 9150634525732254580904)) (lf 3424585))) (node (node (node (lf 9887797112474236461066) (lf 3383707) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 8781505959783715618958) (lf 7822203205952626606120) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 16174948497) (lf 141300532297750) (lf 16174948497) (lf 16174948497)) (node (lf 8523817047) (lf 1126015363751493654) (lf 8523817047) (lf 8523817047))) (node (node (lf 14295474309) (lf 1117012562409111587) (lf 14295474309) (lf 14295474309)) (node (lf 3825541145) (lf 9371846805035894243374) (lf 3825541145) (lf 3825541145)) (node (lf 12765570287955625000986) (lf 1157552661676752978) (lf 12765570287955625000986) (lf 12765570287955625000986)) (node (lf 2105599) (lf 8781695105466144456742) (lf 2105599) (lf 2105599))) (node (node (lf 86441664369572614550765582) (lf 7379409281792660979736) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 12819292319) (lf 9371873840927309676616) (lf 12819292319) (lf 12819292319)) (node (lf 1826977) (lf 8781596009781667708936) (lf 1826977) (lf 1826977)) (lf 3326245)) (node (node (lf 89464347826477860678565896) (lf 9371927859933582409756) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 99135754527527676485877768) (lf 747686057956655112) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 131956697825452) (lf 1071934784021905422) (lf 131956697825452) (lf 131956697825452)) (lf 3359063)))) (node (node (node (node (lf 1351813) (lf 3359083) (lf 1351813) (lf 1351813)) (node (lf 8560118009301034107016) (lf 7895990176750040891422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 1712333) (lf 1157515273583230988) (lf 1712333) (lf 1712333)) (node (lf 140203773452495) (lf 8781397854696597929998) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 25840603750411) (lf 819741997224189982) (lf 25840603750411) (lf 25840603750411)) (node (lf 16174686353) (lf 7896107275837910876200) (lf 16174686353) (lf 16174686353)) (node (lf 1098999269854716114) (lf 1044923634571608090) (lf 1098999269854716114) (lf 1098999269854716114)) (node (lf 69827377979483) (lf 7748524308352129875994) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14563877001) (lf 6715326490739862650896) (lf 14563877001) (lf 14563877001)) (node (lf 1564859) (lf 9372026952319524274228) (lf 1564859) (lf 1564859)) (node (lf 8389369933) (lf 9002641686692668473352) (lf 8389369933) (lf 8389369933)) (lf 3547567)) (node (node (lf 1315075283132653602) (lf 7379409283991684235292) (lf 1315075283132653602) (lf 1315075283132653602)) (node (lf 1548449) (lf 9298122896727891165262) (lf 1548449) (lf 1548449)) (node (lf 2007269) (lf 1044912086343401484) (lf 2007269) (lf 2007269)) (lf 3391797))) (node (node (node (lf 84122371432583) (lf 3309941) (lf 84122371432583) (lf 84122371432583)) (node (lf 1417381) (lf 7822257243650597011486) (lf 1417381) (lf 1417381)) (node (lf 16040714439) (lf 141296773808142) (lf 16040714439) (lf 16040714439)) (node (lf 9445818464106941382832) (lf 9224443971639603740686) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 927828394321764486) (lf 981880382318559267) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 12416622757) (lf 9150666016837537234984) (lf 12416622757) (lf 12416622757)) (node (lf 122060287959250) (lf 1044925284308811812) (lf 122060287959250) (lf 122060287959250)) (node (lf 140204578660539) (lf 8560036937906308562980) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 120409073885339) (lf 7379481334988652527632) (lf 120409073885339) (lf 120409073885339)) (node (lf 4094009373) (lf 9372026953419035902006) (lf 4094009373) (lf 4094009373)) (node (lf 6376054863) (lf 1071931485487022088) (lf 6376054863) (lf 6376054863)) (lf 3522833)) (node (node (lf 10846928735012546469922) (lf 6862972507520915324956) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 47834058006599) (lf 9372026971011221946454) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361844068098088) (lf 8781388846397831544844) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3178821))) (node (node (node (lf 7379454317793297612932) (lf 3219847) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 11142328850567594819598) (lf 8043735266125826129950) (lf 11142328850567594819598) (lf 11142328850567594819598)) (node (lf 7583965257) (lf 1157555955648282638) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576181) (lf 891803990382395414) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 6493974569610265067656) (lf 1144026463994478627) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 3691307031) (lf 9372080991117006307372) (lf 3691307031) (lf 3691307031)) (node (lf 14564368585) (lf 1157559255793827878) (lf 14564368585) (lf 14564368585)) (node (lf 8523833455) (lf 9003083054849314373668) (lf 8523833455) (lf 8523833455))) (node (node (lf 8117414157133615939724) (lf 9150485859658302554128) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8523341883) (lf 8855419042361449857082) (lf 8523341883) (lf 8523341883)) (node (lf 778321) (lf 7305658325498614562824) (lf 778321) (lf 778321)) (lf 3391773)) (node (node (lf 1384489) (lf 9150422815860589019164) (lf 1384489) (lf 1384489)) (node (lf 1035941177416278150) (lf 141303216980001) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 199019792810091) (lf 9002956940865608237068) (lf 199019792810091) (lf 199019792810091)) (lf 3457357))) (node (node (node (lf 112710479126669) (lf 702640709056036880) (lf 112710479126669) (lf 112710479126669)) (node (lf 7583703087) (lf 9150368779262130241576) (lf 7583703087) (lf 7583703087)) (node (lf 185823237144659) (lf 141302814277654) (lf 185823237144659) (lf 185823237144659)) (node (lf 205617131094102) (lf 1099009158747635734) (lf 205617131094102) (lf 205617131094102))) (node (node (lf 116558702772356) (lf 1144046255204073507) (lf 116558702772356) (lf 116558702772356)) (node (lf 12416639145) (lf 9298086850338686091310) (lf 12416639145) (lf 12416639145)) (node (lf 14967070931) (lf 1157562557281550418) (lf 14967070931) (lf 14967070931)) (node (lf 3162371) (lf 9224443984833743274022) (lf 3162371) (lf 3162371))) (node (node (lf 8191210140627843104910) (lf 7379517368183718068248) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 17114325151) (lf 8855401035659521736776) (lf 17114325151) (lf 17114325151)) (node (lf 1810593) (lf 9224416946743304585224) (lf 1810593) (lf 1810593)) (lf 3260711)) (node (node (lf 97318121824393) (lf 9372080982320913285148) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147913) (lf 945844441561317384) (lf 128106595147913) (lf 128106595147913)) (node (lf 69826572574827) (lf 6125012664882062114830) (lf 69826572574827) (lf 69826572574827)) (lf 3408225)))) (node (node (node (node (lf 11208351879) (lf 3285391) (lf 11208351879) (lf 11208351879)) (node (lf 1425580) (lf 9297942726354516951070) (lf 1425580) (lf 1425580)) (node (lf 1679501) (lf 891789700690919436) (lf 1679501) (lf 1679501)) (node (lf 1144046262788341966) (lf 8560181040999756775438) (lf 1144046262788341966) (lf 1144046262788341966))) (node (node (lf 9961448981879765196810) (lf 981871586225446942) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16308986039) (lf 9298059825442386935848) (lf 16308986039) (lf 16308986039)) (node (lf 52232641470487) (lf 1098966830100152346) (lf 52232641470487) (lf 52232641470487)) (node (lf 68727731871803) (lf 9224263834251578359834) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 32437673631771) (lf 8043492064049366286352) (lf 32437673631771) (lf 32437673631771)) (node (lf 1532059) (lf 7896107283534492270646) (lf 1532059) (lf 1532059)) (node (lf 14832853197) (lf 6051171642093026263048) (lf 14832853197) (lf 14832853197)) (lf 3293449)) (node (node (lf 95119098552453) (lf 7895918118056491204636) (lf 95119098552453) (lf 95119098552453)) (node (lf 2105529) (lf 9372062995410194464846) (lf 2105529) (lf 2105529)) (node (lf 15638257863) (lf 6051225687487578062860) (lf 15638257863) (lf 15638257863)) (lf 3408183))) (node (node (node (lf 110511187370119) (lf 3252619) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390243469) (lf 9297996769550045495326) (lf 97318390243469) (lf 97318390243469)) (node (lf 16040714383) (lf 738678859104550926) (lf 16040714383) (lf 16040714383)) (node (lf 16846315731) (lf 891797393312530454) (lf 16846315731) (lf 16846315731))) (node (node (lf 1187857) (lf 981883680853491747) (lf 1187857) (lf 1187857)) (node (lf 1548469) (lf 9372062974519473537064) (lf 1548469) (lf 1548469)) (node (lf 5973401685) (lf 1098968479837356068) (lf 5973401685) (lf 5973401685)) (node (lf 1135045111048782010) (lf 7748524313849688014884) (lf 1135045111048782010) (lf 1135045111048782010))) (node (node (lf 981886983952629915) (lf 9150368766067990708240) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 12685107373) (lf 8855337977568157040698) (lf 12685107373) (lf 12685107373)) (node (lf 8523603999) (lf 7305604282303086018568) (lf 8523603999) (lf 8523603999)) (lf 3326231)) (node (node (lf 100617059377319) (lf 6862999529118679597084) (lf 100617059377319) (lf 100617059377319)) (node (lf 179226167328839) (lf 9150666044325327929434) (lf 179226167328839) (lf 179226167328839)) (node (lf 128108474212521) (lf 7748380185467472363532) (lf 128108474212521) (lf 128108474212521)) (lf 3293509))) (node (node (node (lf 1812045835) (lf 3375485) (lf 1812045835) (lf 1812045835)) (node (lf 131403519221927) (lf 9150566932148176764958) (lf 131403519221927) (lf 131403519221927)) (node (lf 14027448521) (lf 88521021014038) (lf 14027448521) (lf 14027448521)) (node (lf 139104664461525) (lf 1125991174495322134) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 7674638256168252833928) (lf 1144027563506122787) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 104465954168998) (lf 7896026214343152943150) (lf 104465954168998) (lf 104465954168998)) (node (lf 14564270233) (lf 1044943976006484038) (lf 14564270233) (lf 14564270233)) (node (lf 1153061709118423230) (lf 8560181054193896308774) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 52228882915351) (lf 9372062961325334003728) (lf 52228882915351) (lf 52228882915351)) (node (lf 4228243487) (lf 9150666026733141884986) (lf 4228243487) (lf 4228243487)) (node (lf 1056857) (lf 9002758780282980319240) (lf 1056857) (lf 1056857)) (lf 3522845)) (node (node (lf 57727649128487) (lf 9371846795140289593372) (lf 57727649128487) (lf 57727649128487)) (node (lf 5973286983) (lf 725156514947497992) (lf 5973286983) (lf 5973286983)) (node (lf 16980517037) (lf 9224416948942327840780) (lf 16980517037) (lf 16980517037)) (lf 3457359))) (node (node (node (lf 774704907479523460) (lf 837748699420712976) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 3288670225) (lf 7527091329569755938856) (lf 3288670225) (lf 3288670225)) (node (lf 133605092925651) (lf 141303619682326) (lf 133605092925651) (lf 133605092925651)) (node (lf 2039929) (lf 7305649328194964455450) (lf 2039929) (lf 2039929))) (node (node (lf 30238650343447) (lf 5829855753602429288464) (lf 30238650343447) (lf 30238650343447)) (node (lf 12416622745) (lf 9371900848231422787630) (lf 12416622745) (lf 12416622745)) (node (lf 16846119123) (lf 1157559260625666158) (lf 16846119123) (lf 16846119123)) (node (lf 3227907) (lf 9002956972751445442630) (lf 3227907) (lf 3227907))) (node (node (lf 270365) (lf 7896107267041817853976) (lf 270365) (lf 270365)) (node (lf 499769) (lf 8855419050058031251528) (lf 499769) (lf 499769)) (node (lf 2105553) (lf 6051171644292049518604) (lf 2105553) (lf 2105553)) (lf 3424553)) (node (node (lf 128104447402121) (lf 7527028273677414498334) (lf 128104447402121) (lf 128104447402121)) (node (lf 1044953874296258696) (lf 1071945231127920648) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 69826572574767) (lf 8781343811501069385742) (lf 69826572574767) (lf 69826572574767)) (lf 3514795))))) (node (node (node (node (node (lf 1106053) (lf 3260771) (lf 1106053) (lf 1106053)) (node (lf 128104447385737) (lf 9297915704756752678942) (lf 128104447385737) (lf 128104447385737)) (node (lf 1687756) (lf 1157562552315494408) (lf 1687756) (lf 1687756)) (node (lf 69826438094895) (lf 8560027918612425900046) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1171471) (lf 981863889644052496) (lf 1171471) (lf 1171471)) (node (lf 11879702673) (lf 9150404808059149271080) (lf 11879702673) (lf 11879702673)) (node (lf 133055538446547) (lf 1157515274522755098) (lf 133055538446547) (lf 133055538446547)) (node (lf 1153058410180968664) (lf 9224110711864247484442) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 1252047979033067543) (lf 6862891436130552741904) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1531963) (lf 9150666020136072118318) (lf 1531963) (lf 1531963)) (node (lf 6241869909) (lf 5682227753418909384712) (lf 6241869909) (lf 6241869909)) (node (lf 3318163) (lf 9224444002425929318470) (lf 3318163) (lf 3318163))) (node (node (lf 1319065) (lf 9372026936926361485336) (lf 1319065) (lf 1319065)) (node (lf 1564861) (lf 9372081006510169096264) (lf 1564861) (lf 1564861)) (node (lf 1892581) (lf 8781289767206029213708) (lf 1892581) (lf 1892581)) (lf 3506477))) (node (node (node (lf 22541666230281) (lf 3441009) (lf 22541666230281) (lf 22541666230281)) (node (lf 1351112876781576228) (lf 7379517371482252951582) (lf 1351112876781576228) (lf 1351112876781576228)) (node (lf 12322848423588720590862) (lf 1071945231396356108) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974385) (lf 8781596013080202592270) (lf 1974385) (lf 1974385))) (node (node (lf 96216999387271) (lf 963862685005709347) (lf 96216999387271) (lf 96216999387271)) (node (lf 16241868982) (lf 9371873823335123632168) (lf 16241868982) (lf 16241868982)) (node (lf 6376054807) (lf 747687708901818404) (lf 6376054807) (lf 6376054807)) (node (lf 13946306041455445885018) (lf 9003056027753991962650) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 50029859659787) (lf 6420223621556246741008) (lf 50029859659787) (lf 50029859659787)) (node (lf 4094124085) (lf 9150512902146787754038) (lf 4094124085) (lf 4094124085)) (node (lf 14832803997) (lf 8781289765007005958152) (lf 14832803997) (lf 14832803997)) (lf 3211535)) (node (node (lf 810742502202318980) (lf 9371657643955939688476) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 5704884297) (lf 9372062998708729348180) (lf 5704884297) (lf 5704884297)) (node (lf 1071984270166769830) (lf 8781343810401557757964) (lf 1071984270166769830) (lf 1071984270166769830)) (lf 3375425))) (node (node (node (lf 92919001391241) (lf 3424633) (lf 92919001391241) (lf 92919001391241)) (node (lf 61026184060967) (lf 9150485867354883948574) (lf 61026184060967) (lf 61026184060967)) (node (lf 5436465229) (lf 891801246435426318) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 747687700647411734) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 44531361882121) (lf 1144014369366392867) (lf 44531361882121) (lf 44531361882121)) (node (lf 12416622757) (lf 8043618180232095678508) (lf 12416622757) (lf 12416622757)) (node (lf 8120901705) (lf 1157533967026012198) (lf 8120901705) (lf 8120901705)) (node (lf 114852675792889672658288700) (lf 8560235096289913225252) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 51129237069837) (lf 7896026197850478526480) (lf 51129237069837) (lf 51129237069837)) (node (lf 16980091061) (lf 8043735281518988918842) (lf 16980091061) (lf 16980091061)) (node (lf 14967038159) (lf 9224065665972369047560) (lf 14967038159) (lf 14967038159)) (lf 3490073)) (node (node (lf 127005875364007) (lf 8043600157037493141532) (lf 127005875364007) (lf 127005875364007)) (node (lf 118210990497927) (lf 9372063014101892137072) (lf 118210990497927) (lf 118210990497927)) (node (lf 9150666052579048063176) (lf 7748524300655548481548) (lf 9150666052579048063176) (lf 9150666052579048063176)) (lf 3260743))) (node (node (node (lf 24740957921293) (lf 3506557) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040583343) (lf 9372062969021915398174) (lf 16040583343) (lf 16040583343)) (node (lf 14027432081) (lf 91270269943830) (lf 14027432081) (lf 14027432081)) (node (lf 9150688575524852891828) (lf 1126008766681628694) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 14295441541) (lf 1135024762163740707) (lf 14295441541) (lf 14295441541)) (node (lf 3825639465) (lf 7896107279136445759534) (lf 3825639465) (lf 3825639465)) (node (lf 67626206978075) (lf 1126008769299300422) (lf 67626206978075) (lf 67626206978075)) (node (lf 1056893) (lf 8781596026274342125606) (lf 1056893) (lf 1056893))) (node (node (lf 52228882882575) (lf 7895909108658213191704) (lf 52228882882575) (lf 52228882882575)) (node (lf 12819325087) (lf 7896134315027861192776) (lf 12819325087) (lf 12819325087)) (node (lf 1827033) (lf 9002902895471056437256) (lf 1827033) (lf 1827033)) (lf 3227941)) (node (node (lf 89464347826477860678582308) (lf 8855419025868775440412) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436416009) (lf 141296371154952) (lf 5436416009) (lf 5436416009)) (node (lf 16980222125) (lf 891790796242731022) (lf 16980222125) (lf 16980222125)) (lf 3293523)))) (node (node (node (node (lf 11074084997) (lf 3211625) (lf 11074084997) (lf 11074084997)) (node (lf 8560081976655523119240) (lf 6862972508620426952734) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 5436448781) (lf 725164211797442572) (lf 5436448781) (lf 5436448781)) (node (lf 140203907735759) (lf 7305658328797149446158) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 25840603766799) (lf 1143997876691820568) (lf 25840603766799) (lf 25840603766799)) (node (lf 16174686381) (lf 8855274917277769089064) (lf 16174686381) (lf 16174686381)) (node (lf 14564368595) (lf 1157533966220705818) (lf 14564368595) (lf 14564368595)) (node (lf 9445854496202495295672) (lf 8781397861293667696666) (lf 9445854496202495295672) (lf 9445854496202495295672))) (node (node (lf 84628054252200188107210760) (lf 6198817656675055681552) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1548475) (lf 8043618184630142189620) (lf 1548475) (lf 1548475)) (node (lf 6241820749) (lf 7748263089678137262088) (lf 6241820749) (lf 6241820749)) (node (lf 3449251) (lf 9224416987425234813010) (lf 3449251) (lf 3449251))) (node (node (lf 1351717) (lf 6346391615862070296604) (lf 1351717) (lf 1351717)) (node (lf 2105535) (lf 8043744299713359953998) (lf 2105535) (lf 2105535)) (node (lf 1908965) (lf 747674506507763724) (lf 1908965) (lf 1908965)) (lf 3440943))) (node (node (node (lf 1188972293469110281) (lf 3539313) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 1450157) (lf 7379535385880762466334) (lf 1450157) (lf 1450157)) (node (lf 16040730831) (lf 1157559254048997388) (lf 16040730831) (lf 16040730831)) (node (lf 16175194345) (lf 9003056021156922195982) (lf 16175194345) (lf 16175194345))) (node (node (lf 113810124955783) (lf 981879282806915107) (lf 113810124955783) (lf 113810124955783)) (node (lf 11363716799950966136868) (lf 9371909852132142661672) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 122609976631495) (lf 1157533966891794468) (lf 122609976631495) (lf 122609976631495)) (node (lf 139105067229371) (lf 9224470999834437779482) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 10404369013426366930954) (lf 9150341744470226436112) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 4094074925) (lf 9371909859828724056118) (lf 4094074925) (lf 4094074925)) (node (lf 6376087631) (lf 738665108095549448) (lf 6376087631) (lf 6376087631)) (lf 3440913)) (node (node (lf 1026919682631049348) (lf 6862963500321660567580) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 21743960136) (lf 9298140915524447191126) (lf 21743960136) (lf 21743960136)) (node (lf 62129453998121) (lf 7305649320498383061004) (lf 62129453998121) (lf 62129453998121)) (lf 3506497))) (node (node (node (lf 6198790635083801870468) (lf 3539321) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 11142328850567662002214) (lf 8043708244528061857822) (lf 11142328850567662002214) (lf 11142328850567662002214)) (node (lf 5436448841) (lf 1044923633766301710) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 1071946878649925654) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 82209907429036952849072136) (lf 1144016568389681187) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 16443154597) (lf 9298113870836938735660) (lf 16443154597) (lf 16443154597)) (node (lf 14564384969) (lf 1157552658723962918) (lf 14564384969) (lf 14564384969)) (node (lf 16980549853) (lf 8781695104366632828964) (lf 16980549853) (lf 16980549853))) (node (node (lf 10537361549) (lf 8043618164838932889616) (lf 10537361549) (lf 10537361549)) (node (lf 4228341815) (lf 9150548933142830039098) (lf 4228341815) (lf 4228341815)) (node (lf 14966972575) (lf 8560027915313891016712) (lf 14966972575) (lf 14966972575)) (lf 3277083)) (node (node (lf 1035923583082487942) (lf 7600896313666168111132) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 127008023044231) (lf 10805583894) (lf 127008023044231) (lf 127008023044231)) (node (lf 9150666052579047833768) (lf 9224263826554996965388) (lf 9150666052579047833768) (lf 9150666052579047833768)) (lf 3457353))) (node (node (node (lf 9887797121270329483274) (lf 3473791) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 1450033) (lf 7895990182247599030312) (lf 1450033) (lf 1450033)) (node (lf 1728595) (lf 115459526115350) (lf 1728595) (lf 1728595)) (node (lf 8523817015) (lf 1071984262045827094) (lf 8523817015) (lf 8523817015))) (node (node (lf 14295670941) (lf 1135026961187029027) (lf 14295670941) (lf 14295670941)) (node (lf 8120639529) (lf 7896134300734210031662) (lf 8120639529) (lf 8120639529)) (node (lf 14832853203) (lf 1071972170840522834) (lf 14832853203) (lf 14832853203)) (node (lf 2105597) (lf 9003056034351061729318) (lf 2105597) (lf 2105597))) (node (node (lf 855771900802187406) (lf 8043492068447412797464) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 17114325175) (lf 8855392028460266979400) (lf 17114325175) (lf 17114325175)) (node (lf 1810649) (lf 9224317867551502254088) (lf 1810649) (lf 1810649)) (lf 3162407)) (node (node (lf 101716168335525) (lf 9298239962830412316700) (lf 101716168335525) (lf 101716168335525)) (node (lf 114912455614601) (lf 1157516372826439688) (lf 114912455614601) (lf 114912455614601)) (node (lf 138554572898476) (lf 1098956382188781582) (lf 138554572898476) (lf 138554572898476)) (lf 3539291)))) (node (node (node (node (lf 9597689991) (lf 3211631) (lf 9597689991) (lf 9597689991)) (node (lf 12550791341) (lf 8043564129339985739806) (lf 12550791341) (lf 12550791341)) (node (lf 14027432077) (lf 747686058225090572) (lf 14027432077) (lf 14027432077)) (node (lf 140203773452463) (lf 9002758783581515202574) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 43432789794827) (lf 837756396002107422) (lf 43432789794827) (lf 43432789794827)) (node (lf 12550856885) (lf 8043681228427855724584) (lf 12550856885) (lf 12550856885)) (node (lf 1761367) (lf 1157552657918656538) (lf 1761367) (lf 1761367)) (node (lf 69827377979451) (lf 8560181047596826542106) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 972878685320454280) (lf 6862900443329807499280) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 16845889723) (lf 9372062981116543303732) (lf 16845889723) (lf 16845889723)) (node (lf 6241755165) (lf 9224002615577585745928) (lf 6241755165) (lf 6241755165)) (lf 3383707)) (node (node (lf 1315079681179164706) (lf 7526983236581629083676) (lf 1315079681179164706) (lf 1315079681179164706)) (node (lf 2105533) (lf 9371909873022863589454) (lf 2105533) (lf 2105533)) (node (lf 1876133) (lf 1071933684510277644) (lf 1876133) (lf 1876133)) (lf 3424565))) (node (node (node (lf 92918464454791) (lf 3162487) (lf 92918464454791) (lf 92918464454791)) (node (lf 12684992653) (lf 8043618172535514284062) (lf 12684992653) (lf 12684992653)) (node (lf 13893165199) (lf 725164211931660302) (lf 13893165199) (lf 13893165199)) (node (lf 16846332147) (lf 9224470993237368012814) (lf 16846332147) (lf 16846332147))) (node (node (lf 927837190414786694) (lf 1080959575597105187) (lf 927837190414786694) (lf 927837190414786694)) (node (lf 1515701) (lf 9298239969427482083368) (lf 1515701) (lf 1515701)) (node (lf 118761685926086) (lf 1157552658589745188) (lf 118761685926086) (lf 118761685926086)) (node (lf 1144052860663513306) (lf 8781397866791225835556) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 120409073901723) (lf 7600842263873569800208) (lf 120409073901723) (lf 120409073901723)) (node (lf 8389107757) (lf 9372062982216054931510) (lf 8389107757) (lf 8389107757)) (node (lf 8523604055) (lf 1125974681820774408) (lf 8523604055) (lf 8523604055)) (lf 3211543)) (node (node (lf 1324083581899038754) (lf 7379481341585722294300) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 1468220762757857351) (lf 9298276023513268551766) (lf 1468220762757857351) (lf 1468220762757857351)) (node (lf 1621357445551554600) (lf 9002749775282748817420) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3195205))) (node (node (node (lf 7379454317793767399558) (lf 3244411) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879702695) (lf 8043744273325080887326) (lf 11879702695) (lf 11879702695)) (node (lf 5436416017) (lf 1157559254183215118) (lf 5436416017) (lf 5436416017)) (node (lf 139104933028053) (lf 945847186716147734) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 963883575726948387) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 11437260579666835849238) (lf 7822230230848925761582) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 16711885013) (lf 1125991177113255974) (lf 16711885013) (lf 16711885013)) (node (lf 8523735135) (lf 9224443983734231646244) (lf 8523735135) (lf 8523735135))) (node (node (lf 1302559) (lf 9371846788543219826704) (lf 1302559) (lf 1302559)) (node (lf 4228309039) (lf 9150566947541339553850) (lf 4228309039) (lf 4228309039)) (node (lf 761945) (lf 7748380183268449107976) (lf 761945) (lf 761945)) (lf 3440925)) (node (node (lf 26940786663461) (lf 9297996768450533867548) (lf 26940786663461) (lf 26940786663461)) (node (lf 1035945575462789254) (lf 141303619682337) (lf 1035945575462789254) (lf 1035945575462789254)) (node (lf 16175112397) (lf 9224317869750525509644) (lf 16175112397) (lf 16175112397)) (lf 3490125))) (node (node (node (lf 112711552868493) (lf 711647908310794256) (lf 112711552868493) (lf 112711552868493)) (node (lf 3288703017) (lf 9297942731852075089960) (lf 3288703017) (lf 3288703017)) (node (lf 185823505580115) (lf 130852689133590) (lf 185823505580115) (lf 185823505580115)) (node (lf 205617131094070) (lf 1126030756914511894) (lf 205617131094070) (lf 205617131094070))) (node (node (lf 116560313417880) (lf 1144050653250650147) (lf 116560313417880) (lf 116560313417880)) (node (lf 12416639129) (lf 9371873826633658515502) (lf 12416639129) (lf 12416639129)) (node (lf 122610245066907) (lf 1157555961688080488) (lf 122610245066907) (lf 122610245066907)) (node (lf 3187075) (lf 9224471006431507546150) (lf 3187075) (lf 3187075))) (node (node (lf 999903581619609742) (lf 9371765728147973521432) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 516157) (lf 9150548940839411433544) (lf 516157) (lf 516157)) (node (lf 1777873) (lf 9003083039456151584776) (lf 1777873) (lf 1777873)) (lf 3309863)) (node (node (lf 128104984289447) (lf 6420223629252828135454) (lf 128104984289447) (lf 128104984289447)) (node (lf 1044953874766045382) (lf 1157540562082611208) (lf 1044953874766045382) (lf 1044953874766045382)) (node (lf 62129856929871) (lf 7305604285601620901902) (lf 62129856929871) (lf 62129856929871)) (lf 3440993)))) (node (node (node (node (lf 13355835527) (lf 3309935) (lf 13355835527) (lf 13355835527)) (node (lf 1523884) (lf 9371729702649489375262) (lf 1523884) (lf 1523884)) (node (lf 1695823) (lf 945844441829752844) (lf 1695823) (lf 1695823)) (node (lf 1144046262788341934) (lf 8781541969884674048014) (lf 1144046262788341934) (lf 1144046262788341934))) (node (node (lf 9961593097067841052682) (lf 1080950779503992862) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 12483739828) (lf 9371846801737359360040) (lf 12483739828) (lf 12483739828)) (node (lf 5839151175) (lf 1157559254988521498) (lf 5839151175) (lf 5839151175)) (node (lf 69827243630683) (lf 8560235090792355086362) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 50029859676187) (lf 8855148803294062952464) (lf 50029859676187) (lf 50029859676187)) (node (lf 2056379) (lf 8855337975369133785142) (lf 2056379) (lf 2056379)) (node (lf 16980353243) (lf 6124958618387998687240) (lf 16980353243) (lf 16980353243)) (lf 3326217)) (node (node (lf 125905692598437) (lf 8043492070646436053020) (lf 125905692598437) (lf 125905692598437)) (node (lf 1450145) (lf 9372081009808703979598) (lf 1450145) (lf 1450145)) (node (lf 15638257831) (lf 6125012663782550487052) (lf 15638257831) (lf 15638257831)) (lf 3424567))) (node (node (node (lf 110512261111943) (lf 3277175) (lf 110512261111943) (lf 110512261111943)) (node (lf 103915460010125) (lf 9371783745845017919518) (lf 103915460010125) (lf 103915460010125)) (node (lf 131406606491847) (lf 738668412871671822) (lf 131406606491847) (lf 131406606491847)) (node (lf 2056435) (lf 1044919782924828694) (lf 2056435) (lf 2056435))) (node (node (lf 9346855575561) (lf 1144013269854748707) (lf 9346855575561) (lf 9346855575561)) (node (lf 16443220149) (lf 9372080988917983051816) (lf 16443220149) (lf 16443220149)) (node (lf 8120901719) (lf 1157559255659610148) (lf 8120901719) (lf 8120901719)) (node (lf 1144052310303523002) (lf 8560181053094384680996) (lf 1144052310303523002) (lf 1144052310303523002))) (node (node (lf 119859250954395) (lf 9297942718657935556624) (lf 119859250954395) (lf 119859250954395)) (node (lf 12685107357) (lf 9150485882748046737466) (lf 12685107357) (lf 12685107357)) (node (lf 14967070935) (lf 7748326140072920563720) (lf 14967070935) (lf 14967070935)) (lf 3375385)) (node (node (lf 96218610196615) (lf 8043591149838238384156) (lf 96218610196615) (lf 96218610196615)) (node (lf 118211393167559) (lf 9372026973210245202010) (lf 118211393167559) (lf 118211393167559)) (node (lf 136905372803273) (lf 8560036924712169029644) (lf 136905372803273) (lf 136905372803273)) (lf 3342661))) (node (node (node (lf 1812062219) (lf 3391869) (lf 1812062219) (lf 1812062219)) (node (lf 12819226791) (lf 9298140884738121613342) (lf 12819226791) (lf 12819226791)) (node (lf 16174948559) (lf 141297579147286) (lf 16174948559) (lf 16174948559)) (node (lf 139104664330421) (lf 945864778902454294) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10537345157) (lf 1144030862041055267) (lf 10537345157) (lf 10537345157)) (node (lf 1515577) (lf 9150404811357684154414) (lf 1515577) (lf 1515577)) (node (lf 16711884953) (lf 1157552660871446598) (lf 16711884953) (lf 16711884953)) (node (lf 9445881521099197104318) (lf 8781541983078813581350) (lf 9445881521099197104318) (lf 9445881521099197104318))) (node (node (lf 34636696870927) (lf 9372080975723843518480) (lf 34636696870927) (lf 34636696870927)) (node (lf 8523341871) (lf 9372026955618059157562) (lf 8523341871) (lf 8523341871)) (node (lf 1056849) (lf 9224119709167897591816) (lf 1056849) (lf 1056849)) (lf 3359007)) (node (node (lf 57727112241161) (lf 8043699236229295472668) (lf 57727112241161) (lf 57727112241161)) (node (lf 7047028807) (lf 1157502079175065608) (lf 7047028807) (lf 7047028807)) (node (lf 16174915757) (lf 9003083041655174840332) (lf 16174915757) (lf 16174915757)) (lf 3162451))) (node (node (node (lf 918820095555379332) (lf 900799095143424016) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 7583703081) (lf 7600878305864728363048) (lf 7583703081) (lf 7583703081)) (node (lf 133605361377491) (lf 137449758998550) (lf 133605361377491) (lf 133605361377491)) (node (lf 8121131113) (lf 7748371185964799000602) (lf 8121131113) (lf 8121131113))) (node (node (lf 47830836387863) (lf 7379382255796850196496) (lf 47830836387863) (lf 47830836387863)) (node (lf 16711622837) (lf 8043744282121173909550) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 1157562559160598638) (lf 14698569883) (lf 14698569883)) (node (lf 3252619) (lf 9224317901636362715206) (lf 3252619) (lf 3252619))) (node (node (lf 270361) (lf 8043681219631762702360) (lf 270361) (lf 270361)) (node (lf 499761) (lf 9371927884122838220872) (lf 499761) (lf 499761)) (node (lf 1712289) (lf 6124958620587021942796) (lf 1712289) (lf 1712289)) (lf 3457321)) (node (node (lf 97318121808009) (lf 7600815249972386922526) (lf 97318121808009) (lf 97318121808009)) (node (lf 8560262142083443769480) (lf 1157555955245629448) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 62129856700463) (lf 9224065669270903930894) (lf 62129856700463) (lf 62129856700463)) (lf 3539297))))) (node (node (node (node (node (lf 1097860) (lf 3309923) (lf 1097860) (lf 1097860)) (node (lf 128105521160329) (lf 9371702681051725103134) (lf 128105521160329) (lf 128105521160329)) (node (lf 1786060) (lf 725157614727577612) (lf 1786060) (lf 1786060)) (node (lf 13503584176538449985582) (lf 8781388847497343172622) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 17043571204107) (lf 1143993478645309456) (lf 17043571204107) (lf 17043571204107)) (node (lf 16174686383) (lf 9371765736944066543656) (lf 16174686383) (lf 16174686383)) (node (lf 1744981) (lf 747686059164614682) (lf 1744981) (lf 1744981)) (node (lf 1153058410180968632) (lf 7305658335394219212826) (lf 1153058410180968632) (lf 1153058410180968632))) (node (node (lf 1252047979033116695) (lf 7379400270195359711248) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 67624193450011) (lf 9372062977818008420398) (lf 67624193450011) (lf 67624193450011)) (node (lf 6241869901) (lf 6051162634893771505672) (lf 6241869901) (lf 6241869901)) (node (lf 3326211) (lf 9224471024023693590598) (lf 3326211) (lf 3326211))) (node (node (lf 1319057) (lf 9372062965723380514840) (lf 1319057) (lf 1319057)) (node (lf 1564857) (lf 9372026965513663807564) (lf 1564857) (lf 1564857)) (node (lf 1990885) (lf 9002650696090946486284) (lf 1990885) (lf 1990885)) (lf 3522861))) (node (node (node (lf 40133852274697) (lf 3457393) (lf 40133852274697) (lf 40133852274697)) (node (lf 1351112876781576204) (lf 7896026205547059920926) (lf 1351112876781576204) (lf 1351112876781576204)) (node (lf 12322920481182758518798) (lf 1157555955514064908) (lf 12322920481182758518798) (lf 12322920481182758518798)) (node (lf 13577380161132323012656) (lf 9002956941965119864846) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 113809185431687) (lf 981877083783626787) (lf 113809185431687) (lf 113809185431687)) (node (lf 1482805) (lf 8855392010868080934952) (lf 1482805) (lf 1482805)) (node (lf 5839052823) (lf 747687706754334756) (lf 5839052823) (lf 5839052823)) (node (lf 13946297033705294348346) (lf 9224416956638909235226) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 50031738740763) (lf 6715371526736136437776) (lf 50031738740763) (lf 50031738740763)) (node (lf 4094124077) (lf 9371900852629469298742) (lf 4094124077) (lf 4094124077)) (node (lf 16980353229) (lf 9002650693891923230728) (lf 16980353229) (lf 16980353229)) (lf 3244303)) (node (node (lf 1026919682631073957) (lf 6862945485923151052828) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 178126521466952) (lf 9372081013107238862932) (lf 178126521466952) (lf 178126521466952)) (node (lf 1908841) (lf 9002704739286475030540) (lf 1908841) (lf 1908841)) (lf 3408193))) (node (node (node (lf 110511187435657) (lf 3449251) (lf 110511187435657) (lf 110511187435657)) (node (lf 34637770711055) (lf 9371846796239801221150) (lf 34637770711055) (lf 34637770711055)) (node (lf 5436465225) (lf 1157533965415399438) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 891802890870751254) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44533509398537) (lf 963872580610506787) (lf 44533509398537) (lf 44533509398537)) (node (lf 134702591025317) (lf 7896107278036934131756) (lf 134702591025317) (lf 134702591025317)) (node (lf 5973286937) (lf 945847192018108454) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 8781596025174830497828) (lf 14020102025499227422780) (lf 14020102025499227422780))) (node (node (lf 10478164982626875817996) (lf 9150404794865009737744) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 12684992669) (lf 9150539925943575281722) (lf 12684992669) (lf 12684992669)) (node (lf 17114587351) (lf 6125057697579801018376) (lf 17114587351) (lf 17114587351)) (lf 3522841)) (node (node (lf 127005875298439) (lf 9371765730346996776988) (lf 127005875298439) (lf 127005875298439)) (node (lf 127008023109831) (lf 9372081028500401651824) (lf 127008023109831) (lf 127008023109831)) (node (lf 9150666052579048063144) (lf 8560181039900245147660) (lf 9150666052579048063144) (lf 9150666052579048063144)) (lf 3293511))) (node (node (node (lf 42333143965709) (lf 3539325) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040452239) (lf 9372080983420424912926) (lf 16040452239) (lf 16040452239)) (node (lf 16174948553) (lf 141298384551958) (lf 16174948553) (lf 16174948553)) (node (lf 9298262528114529304756) (lf 1044950569250865174) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 14295670937) (lf 1144031961552699427) (lf 14295670937) (lf 14295670937)) (node (lf 3825639449) (lf 8855337970971087274030) (lf 3825639449) (lf 3825639449)) (node (lf 67626341195803) (lf 1157562556476244038) (lf 67626341195803) (lf 67626341195803)) (node (lf 1056889) (lf 9002956955159259398182) (lf 1056889) (lf 1056889))) (node (node (lf 86441664369572614550798358) (lf 8043483061248158040088) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 17114325179) (lf 8855365006862502707272) (lf 17114325179) (lf 17114325179)) (node (lf 1827025) (lf 9224263824355973709832) (lf 1827025) (lf 1827025)) (lf 3260709)) (node (node (lf 89464347790445215167578120) (lf 9150566931048665137180) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (node (lf 5973286921) (lf 725164211529007112) (lf 5973286921) (lf 5973286921)) (node (lf 138554573095116) (lf 945833992576483342) (lf 138554573095116) (lf 138554573095116)) (lf 3342675)))) (node (node (node (node (lf 1155205) (lf 3309929) (lf 1155205) (lf 1155205)) (node (lf 8560118005452542083208) (lf 7379481342685233922078) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 6241755149) (lf 1157509776025010188) (lf 6241755149) (lf 6241755149)) (node (lf 140203907735727) (lf 7748380186566983991310) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 43432789811215) (lf 981870486713819164) (lf 43432789811215) (lf 43432789811215)) (node (lf 11879653521) (lf 9150422822457658785832) (lf 11879653521) (lf 11879653521)) (node (lf 14832804051) (lf 945844442769276954) (lf 14832804051) (lf 14832804051)) (node (lf 2056315) (lf 9002758790178584969242) (lf 2056315) (lf 2056315))) (node (node (lf 10330573028833030774792) (lf 6420178585559972954128) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12685107355) (lf 9371846808334429126708) (lf 12685107355) (lf 12685107355)) (node (lf 8389369941) (lf 8559919828922833928200) (lf 8389369941) (lf 8389369941)) (node (lf 3482023) (lf 9224444009022999085138) (lf 3482023) (lf 3482023))) (node (node (lf 29140078370853) (lf 6420178592157042720796) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548473) (lf 8855401038958056620110) (lf 1548473) (lf 1548473)) (node (lf 16443580645) (lf 891789696731103244) (lf 16443580645) (lf 16443580645)) (lf 3457327))) (node (node (node (lf 1188989886728896521) (lf 3178869) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 12684992677) (lf 7527109338470707314718) (lf 12684992677) (lf 12684992677)) (node (lf 14027448463) (lf 1125988426924900364) (lf 14027448463) (lf 14027448463)) (node (lf 16175145169) (lf 9224416950041839468558) (lf 16175145169) (lf 16175145169))) (node (node (lf 113811198828687) (lf 927837185984806947) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387172460931514421) (lf 8855419032465845207080) (lf 1387172460931514421) (lf 1387172460931514421)) (node (lf 999917878962176198) (lf 945846092506480676) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 139105067032763) (lf 7305658340891777351716) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10404369013426501148682) (lf 9371702673355143708688) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 4094074909) (lf 9371927874227233570870) (lf 4094074909) (lf 4094074909)) (node (lf 8523604059) (lf 891787497707847688) (lf 8523604059) (lf 8523604059)) (lf 3457297)) (node (node (lf 1368103) (lf 8043555121041219354652) (lf 1368103) (lf 1368103)) (node (lf 21743960140) (lf 9371927891819419615318) (lf 21743960140) (lf 21743960140)) (node (lf 66527500509225) (lf 7748371178268217606156) (lf 66527500509225) (lf 66527500509225)) (lf 3522881))) (node (node (node (lf 7379382255801213173892) (lf 3187075) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11142328842871013425166) (lf 8855364983772758523934) (lf 11142328842871013425166) (lf 11142328842871013425166)) (node (lf 7583965261) (lf 1157552657113350158) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 1098968476816801814) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849055752) (lf 981894675969933347) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1499191) (lf 9372026947921477763116) (lf 1499191) (lf 1499191)) (node (lf 16711885015) (lf 1071947981584711718) (lf 16711885015) (lf 16711885015)) (node (lf 9445872513900345000124) (lf 9003056033251550101540) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 12684861595) (lf 7600959357463881646096) (lf 12684861595) (lf 12684861595)) (node (lf 4228341807) (lf 9298122885732774887482) (lf 4228341807) (lf 4228341807)) (node (lf 17114587295) (lf 8781388844198808289288) (lf 17114587295) (lf 17114587295)) (lf 3293467)) (node (node (lf 1035927981128999046) (lf 8043618171436002656284) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 1035945575865450695) (lf 88521021857818) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 9150666052578913616040) (lf 8560235083095773691916) (lf 9150666052578913616040) (lf 9150666052578913616040)) (lf 3490121))) (node (node (node (lf 95117487743109) (lf 3539327) (lf 95117487743109) (lf 95117487743109)) (node (lf 3288719401) (lf 8043564134837543878696) (lf 3288719401) (lf 3288719401)) (node (lf 50033618231379) (lf 141301337702422) (lf 50033618231379) (lf 50033618231379)) (node (lf 8120885303) (lf 1099005860212703254) (lf 8120885303) (lf 8120885303))) (node (node (lf 14295670917) (lf 1144034160575987747) (lf 14295670917) (lf 14295670917)) (node (lf 8120639513) (lf 8855364992568851546158) (lf 8120639513) (lf 8120639513)) (node (lf 16846135515) (lf 1157555960211685458) (lf 16846135515) (lf 16846135515)) (node (lf 2105593) (lf 9224416963235979001894) (lf 2105593) (lf 2105593))) (node (node (lf 999887088878043278) (lf 7379454317788934766616) (lf 999887088878043278) (lf 999887088878043278)) (node (lf 12819226783) (lf 9371900862525073948744) (lf 12819226783) (lf 12819226783)) (node (lf 1810641) (lf 8781695088973470040072) (lf 1810641) (lf 1810641)) (lf 3211559)) (node (node (lf 92919941079177) (lf 9372026939125384740892) (lf 92919941079177) (lf 92919941079177)) (node (lf 128107668906183) (lf 891801246032773128) (lf 128107668906183) (lf 128107668906183)) (node (lf 138553767592108) (lf 1125977980355657742) (lf 138553767592108) (lf 138553767592108)) (lf 3318163)))) (node (node (node (node (lf 11208302727) (lf 3244399) (lf 11208302727) (lf 11208302727)) (node (lf 12483674284) (lf 8855220868584682405918) (lf 12483674284) (lf 12483674284)) (node (lf 1810637) (lf 891789696731193356) (lf 1810637) (lf 1810637)) (node (lf 131407143362735) (lf 9224119712466432475150) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 43433863536651) (lf 927828389891694622) (lf 43433863536651) (lf 43433863536651)) (node (lf 16308953269) (lf 8855337967672552390696) (lf 16308953269) (lf 16308953269)) (node (lf 48934106587159) (lf 1071945232335880218) (lf 48934106587159) (lf 48934106587159)) (node (lf 68727732002907) (lf 8781541976481743814682) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 1269787) (lf 7379409277394614468624) (lf 1269787) (lf 1269787)) (node (lf 12819325083) (lf 9372080995515052818484) (lf 12819325083) (lf 12819325083)) (node (lf 8389369885) (lf 639585915353808904) (lf 8389369885) (lf 8389369885)) (lf 3178761)) (node (node (lf 1315079681447600162) (lf 7600770212876601507868) (lf 1315079681447600162) (lf 1315079681447600162)) (node (lf 1515697) (lf 9150666037728258162766) (lf 1515697) (lf 1515697)) (node (lf 16443547813) (lf 1098955282677153804) (lf 16443547813) (lf 16443547813)) (lf 3506485))) (node (node (node (lf 110510650499207) (lf 3211639) (lf 110510650499207) (lf 110510650499207)) (node (lf 1548461) (lf 8855274911780210950174) (lf 1548461) (lf 1548461)) (node (lf 16040845519) (lf 1157509776159227918) (lf 16040845519) (lf 16040845519)) (node (lf 16443662547) (lf 738675003700232214) (lf 16443662547) (lf 16443662547))) (node (node (lf 927837191354318991) (lf 1144009971319816227) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16443187381) (lf 9372026945722454507560) (lf 16443187381) (lf 16443187381)) (node (lf 122060287959238) (lf 1071946882073083940) (lf 122060287959238) (lf 122060287959238)) (node (lf 1144052860663513274) (lf 9002758795676143108132) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 102265185861787) (lf 7895990169053459496976) (lf 102265185861787) (lf 102265185861787)) (node (lf 8389107741) (lf 9372080996614564446262) (lf 8389107741) (lf 8389107741)) (node (lf 8523604047) (lf 6051225685288554807304) (lf 8523604047) (lf 8523604047)) (lf 3277079)) (node (node (lf 1324087979945549858) (lf 7600842270470639566876) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 179225630408775) (lf 9372062999808240975958) (lf 179225630408775) (lf 179225630408775)) (node (lf 1621361843598065704) (lf 9224110704167666089996) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3227973))) (node (node (node (lf 7379454317793767399556) (lf 3277179) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 11879702671) (lf 9371909846634584522782) (lf 11879702671) (lf 11879702671)) (node (lf 7583965201) (lf 1125988427059118094) (lf 7583965201) (lf 7583965201)) (node (lf 139104933028021) (lf 1071947978161569814) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 981897974504865827) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639143) (lf 9371756733043346669614) (lf 12416639143) (lf 12416639143)) (node (lf 14564368537) (lf 1157562554328760358) (lf 14564368537) (lf 14564368537)) (node (lf 115457138711704186097745982) (lf 9224471005331995918372) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 17044242358287) (lf 7896134284241535614992) (lf 17044242358287) (lf 17044242358287)) (node (lf 4228309023) (lf 9298140900131284402234) (lf 4228309023) (lf 4228309023)) (node (lf 761937) (lf 8560036922513145774088) (lf 761937) (lf 761937)) (lf 3473693)) (node (node (lf 22542605918217) (lf 9371783744745506291740) (lf 22542605918217) (lf 22542605918217)) (node (lf 1035945575865442438) (lf 134151224172660) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175112365) (lf 8781695091172493295628) (lf 16175112365) (lf 16175112365)) (lf 3539277))) (node (node (node (lf 112711552835717) (lf 783705503086960656) (lf 112711552835717) (lf 112711552835717)) (node (lf 3288702993) (lf 9371729708147047514152) (lf 3288702993) (lf 3288702993)) (node (lf 185823505596499) (lf 141303216979990) (lf 185823505596499) (lf 185823505596499)) (node (lf 205616728162358) (lf 1126034055449444374) (lf 205616728162358) (lf 205616728162358))) (node (node (lf 116560313385092) (lf 1144052852273938467) (lf 116560313385092) (lf 116560313385092)) (node (lf 16711622839) (lf 9150539919346505515054) (lf 16711622839) (lf 16711622839)) (node (lf 16846151899) (lf 1157559260223012968) (lf 16846151899) (lf 16846151899)) (node (lf 3195139) (lf 8560235114981610897478) (lf 3195139) (lf 3195139))) (node (node (lf 1318945) (lf 7379535382582227583000) (lf 1318945) (lf 1318945)) (node (lf 516153) (lf 9298122893429356281928) (lf 516153) (lf 516153)) (node (lf 2105561) (lf 9224443968341068857352) (lf 2105561) (lf 2105561)) (lf 3326247)) (node (node (lf 101716168335497) (lf 6862945487022662680606) (lf 101716168335497) (lf 101716168335497)) (node (lf 972891882211819656) (lf 1044923633363648520) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 62129856929839) (lf 7748326143371455447054) (lf 62129856929839) (lf 62129856929839)) (lf 3473761)))) (node (node (node (node (lf 13356032135) (lf 3342703) (lf 13356032135) (lf 13356032135)) (node (lf 1523886) (lf 6862999530218191224862) (lf 1523886) (lf 1523886)) (node (lf 44535523106831) (lf 1157540562351046668) (lf 44535523106831) (lf 44535523106831)) (node (lf 1080995317645164718) (lf 9002902898769591320590) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 9961593105863934074890) (lf 1116979577059827742) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 133053390700724) (lf 7896134297435675148328) (lf 133053390700724) (lf 133053390700724)) (node (lf 47834326425623) (lf 1125988427864424474) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827243630651) (lf 8781596019677272358938) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 50029725442059) (lf 9150296708473952649232) (lf 50029725442059) (lf 50029725442059)) (node (lf 16845856923) (lf 9150485880549023481910) (lf 16845856923) (lf 16845856923)) (node (lf 14832853149) (lf 7305550239107557474312) (lf 14832853149) (lf 14832853149)) (lf 3195149)) (node (node (lf 99517145063557) (lf 8855148809891132719132) (lf 99517145063557) (lf 99517145063557)) (node (lf 2105521) (lf 9150566961834990714964) (lf 2105521) (lf 2105521)) (node (lf 16040911047) (lf 7305604284502109274124) (lf 16040911047) (lf 16040911047)) (lf 3473719))) (node (node (node (lf 92918464454789) (lf 3309943) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611185293) (lf 7600959365160463040542) (lf 11611185293) (lf 11611185293)) (node (lf 131405532684431) (lf 1157515273717448718) (lf 131405532684431) (lf 131405532684431)) (node (lf 1990867) (lf 1071941381091704854) (lf 1990867) (lf 1990867))) (node (node (lf 26939175854093) (lf 963870381587218467) (lf 26939175854093) (lf 26939175854093)) (node (lf 1482917) (lf 7822230229749414133804) (lf 1482917) (lf 1482917)) (node (lf 5973401625) (lf 1125990077601628196) (lf 5973401625) (lf 5973401625)) (node (lf 2072701) (lf 8781541981979301953572) (lf 2072701) (lf 2072701))) (node (node (lf 119859250970779) (lf 9371729694952907980816) (lf 119859250970779) (lf 119859250970779)) (node (lf 16980091067) (lf 8043699252721969889338) (lf 16980091067) (lf 16980091067)) (node (lf 14967070927) (lf 8559982879317617229832) (lf 14967070927) (lf 14967070927)) (lf 3408153)) (node (node (lf 127005875314855) (lf 6863008536317934354460) (lf 127005875314855) (lf 127005875314855)) (node (lf 127007486189767) (lf 9372063002007264231514) (lf 127007486189767) (lf 127007486189767)) (node (lf 136905372803241) (lf 8781397853597086302220) (lf 136905372803241) (lf 136905372803241)) (lf 3162439))) (node (node (node (lf 1155085) (lf 3416479) (lf 1155085) (lf 1155085)) (node (lf 11745419407) (lf 9371927861033094037534) (lf 11745419407) (lf 11745419407)) (node (lf 14027448465) (lf 90170758299670) (lf 14027448465) (lf 14027448465)) (node (lf 9298276040563618513108) (lf 1044943972181000214) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 12147990681) (lf 981902372551442467) (lf 12147990681) (lf 12147990681)) (node (lf 3825655861) (lf 9371765740242601426990) (lf 3825655861) (lf 3825655861)) (node (lf 9150562459341049888920) (lf 1071965573770756166) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 1153061708313116862) (lf 9002902911963730853926) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 52228882915343) (lf 5829873772398985314328) (lf 52228882915343) (lf 52228882915343)) (node (lf 8523341855) (lf 9298276008120105762874) (lf 8523341855) (lf 8523341855)) (node (lf 663585) (lf 7748524298456525225992) (lf 663585) (lf 663585)) (lf 3490079)) (node (node (lf 26940786647049) (lf 8043708243428550230044) (lf 26940786647049) (lf 26940786647049)) (node (lf 4899528713) (lf 725157614459142152) (lf 4899528713) (lf 4899528713)) (node (lf 16980418765) (lf 9224470992137856385036) (lf 16980418765) (lf 16980418765)) (lf 3195219))) (node (node (node (lf 918828891648401540) (lf 918813493921341456) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 7583703057) (lf 7896026211044618059816) (lf 7583703057) (lf 7583703057)) (node (lf 119861130461395) (lf 141304022384662) (lf 119861130461395) (lf 119861130461395)) (node (lf 8121131097) (lf 8560027925209495666714) (lf 8121131097) (lf 8121131097))) (node (node (lf 47832447000599) (lf 7895891089861657165840) (lf 47832447000599) (lf 47832447000599)) (node (lf 12416524441) (lf 8855401021365870575662) (lf 12416524441) (lf 12416524441)) (node (lf 138003407855771) (lf 1157562559563251828) (lf 138003407855771) (lf 138003407855771)) (node (lf 3260675) (lf 9003056051943247773766) (lf 3260675) (lf 3260675))) (node (node (lf 270353) (lf 9150485864056349065240) (lf 270353) (lf 270353)) (node (lf 466993) (lf 9298239987019668127816) (lf 466993) (lf 466993)) (node (lf 9445732885817342951584) (lf 7305550241306580729868) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3375405)) (node (node (lf 128104984289445) (lf 8043537107742221467678) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044953874766045320) (lf 1098966828892192776) (lf 1044953874766045320) (lf 1044953874766045320)) (node (lf 69826438324303) (lf 6125057700878335901710) (lf 69826438324303) (lf 69826438324303)) (lf 3162467))))))
set_option maxRecDepth 524288 in
private def p32935 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2ccc13e86ef166a0bb437685e70bd240cc370857b07420e7c42288490e1a1c3c412877d0c5607ac22b80231292406e03a80da9fd3190c260850f0d06122c7f488429e7b091437886ed0bce102c2f4822120661bac46286ef166a2cdc5938f3d092233dc322876b8ed60eba79ec6eb0dde2cd420588c50dda2cdc37885c70b32173c2c483d91e7a0a9c322866119f63d7467f8f898ba2409a79ec6eb118a2b7e1d3876b8f7a3d840cb4245848a18dc79e47018ed21be63f787ba848b1bac3778b35205e2c8426286f11666114c0e986ed0bce102c2f482212066231459b82451616066431f858b054a0c1437c8643164e039c4ba8701196a06443b58f89075d1c0637686eb0dde2cd4177817d0de217a48198b330dc20e6c2ce900d0046043c3a0870d104a18ac139901c8df333dc2ce859919a633ec7ae8cff036e17443b787730df21c04428883d0d5219e427084950909091637586ef166a2c8426286f11666114c37685e70bd240cc59b86e1073e0e34322833105d233dc34185c50b3a1664421884519a633ec385870d10ba2094364862b0a2e091413f89c715be252403c826b014a406a817d02f0b7240c631f858aa05f1bac37886ed0bd240bc81986ef166a2cdc67b864520622c2a817c57b0aee18dc2c585b9205e0fd281acf51042540c637886ed073e0e6c2f481992062084a819c6eb0de22ccc3778b350b522c842d58a870b4e15ec2bb83ff206300f481547478e261d1a817c6ef0dda0e7c1cd858b0cc2168c816c199041540ae0218006a0530ffc1098b2100562a1a813c3ab204b160c3d99023909e1ffa80dd01b19c61bac2bd8577000e002c60083f707be2c8280dd01b000d407610a8adea03730b41d0857b073e002c06d901d086a02d412f901aa043052480fc7590e222194364501d98aa1bac2bd83a1073e300406c80bd1291406e0098cd30dd60e7c1cd8cbd0016300410481d7150d406631e831f05493cc62cb86391e61405e2cf83d68e2f213c38b5015969206e2809c7771f073e0c1dc5011890e120a807c5bf0d1940361448199041126c6806832b064e26c2806c9ad066a2752805c46107ed2b1e563814a9fdf15a43758feea0130e342b48172a00f0cf4802c34704393ffe0c1851f1ffd400e1b4900183760b6a7ffc53f0afd3ff60de82089ff71e9c1c14ff9880201f251fca3f0122023c5074a3f947e02345714ff78412084c2ce81d09feb06641094ff38a3203ca7f8c3c1000d3fbe30e84409fdb1c4c3fe4ac98e1a2112563c5610ea6217c3f9478190be1e0224bcac715921b9c24b4fe5869a3f927f5c1830a5201e40a94fe990be1fa23fcc7110ff215823eac7fb0fa921a643588689fcf1d2439ac8530e693f9619282df1fbb0e0c7ee82aa9fc7217c3c94fe18422007c1fe4fdf87063f763c9885f0f4d3f6e26c868a9fb30d841b18fc9803e3f223f0c12f0fc21d2e41d874a9827097410f45c38b861a32608cc1318220e8a7ebc361043d32fe65f8cc107453f560c28fbd0aee0e8a3cac8470f293f4e31a858a9fa316742c54fcf8b1a162a7e6c34105120e8a0b6c18102d93f2e00f80069f93168c0e84fc78b42162a7e2c4d71f793f0e15f80f09f8318f42c54fbf830a136c08a4fbd830a04527ddc18106ca05b27dcc23304353dae7b5876e9f6f08cc10e4fb581423ec43e14fb38b3e162a7d5c3371f553ec641d87268937107420444978936125c2b04faf857e0a827d6c31d043d3eae37285170706052c3d38fa990be1d4a7d3c6e90c523e961c1882710521eaa7d1c7e11f4320ec42a4f9f847201ea7cec23100f53e6e43587d89f332d240da4f979002160a7cac7730e6f206c39b4f9389d23dca546c57b07420e7c03a80d695131bc43778a8f151216a45464b639f262d6434bc69716c53e4e34e869116ad3d7637686eb1eb93df67be83b69f231fbc3e346fb8df6000a384c77708ee1c243f34f8f802a02ca7c6cf410ed93e2e79d874a97631bc43778bb09f131c243de470580061c0e38287029f0f1c243bb4f858eee0eec7c1c7090f913e060ab812f01421d24392c8530e493dfe0c586f10dde17142e383d903a60edc0da8f7d8f8e1fbc3ba4f7b8b3217127bcc4a118d52cc637886ef0b5a16bc5984bb18b5a16bc5d84f778c763dd627d86b49ee712747b8c3bb1edf11dc7b6c7c11ed7214c3ef4f69875e3d9e3d986f50de71bcc0014f65846206b27b1c4a118ed3d86384876a9ebf102c1d74f5d8c7a3d6e18e86b69eb33ca43ee4f518de21bb47a84f2380063c8c0cb4f4b83163d2a3f2c7ef0fc9201640285829eaf160c23a8805900a1f8e40d87e29eab08542f44f53802606b27a8c2330bd13d3e37886ed1e9b10042f34b498b061dbc4298800968f1bbc3768b470c8a2d227a5c24903713d260ec81b69e8f161437886ef0af615dc2cd83f70b9d3d1600980069e8720142c14f41909e1d8279fc6f10dda179a79ec6ef0dda124432f4f3b90761bea79cc03701b13cde3388b069e6b19c4799c66f17353cc637786ed1e5f0b043304f2d803a001a795ccbd03b233da559c6f10dde1bac55d8ab30bf629ca794c84f0f653c9e16186609e4b000c791c761109e1bca790c015000d3c7e2c183bb10023c7642987c08dfb1bf478dc8030b053c66429876e9e2f1bc437582610c393c560c581b89e270e7c1cd81bb0415) (ReplayFast.packedGroup 6 0x1cac396872f0e161c3438787e910ba1d043fb848b0d92043c085846d066a009c258849682d30e9428784870dde1bac5ea84eb130e130c334800501e603dc20d905b0dde1bac370857b0ae20e841cf839502a6045c81c906101ae10245cd895b026204cc5328b610a72023c1a8856102d21d743f850618dd61bbc3788bc50dc215ec2b483a1071a10045df8b1512b609fc22085f10c4e209c38787f70ac214c40ba8a64a0731bc4376839b002a006c81c8b0b201a41762c685e8962b15ec1d0839f1629416e37586ef0de22f142bd83a1073e112422b8b9b12b6106c58ac0a701ad19a682a866893e315843f6c741108e1fd2334c6eb0dde261c37884870dda15ec2bb83a1073e0fdc81c8b830fda036c4ad80270cd216344ba85e9206630044e3905a8fdb106c1d244eb97aa1bbc37583a50a1e41844f8833720ba192458a80e309d6001a3adc70f0e5d13ae1cf839b072a0e347ea86eb0dde1c4c53289f120ce2e6c200813909d51c4e2bb856907420e6c1c68fbd002a05d2275c6ef0dd6418c5329069173610045df811d0a620524244875b09d61c4c3f65069873e0e6c1ca838d1faa419e37586ef0de22f140198015007600e44ad8b831576173404785ad189d418e2b483a1071a05c282ed061090e418c071800720ba41962c98f26a0c71bbc37686eb0af615dc3318ce301f2002c1fb8c0107be2e0a830c6ef0dd6037407080df162a1924003905d99c615ec2bb905d00760fda82ec6f10dde1bac5c183df07ba300467b80390b992f5637786eb02f605f44f8898701c2037c5ea905b8c922c523aec86b0eb90e9682e8b2711a61bac2bd8577073e0e6c79f85950b1a0fd482d864319ee0e942d58a9d0416084c82fc01720a9417646986f10dd615ec2bb83a517020fd42c68f3ea0b71bbc375857b0aee0e941fa8b82a0b3043c590814aa0af214c41b46ff8dfe000a82ac00b000d40ee33483e920753cbe2bb857b07ee1bc437786ed0b1e17342e290330b123cba829c0ef000d3c9e37786ed1e4d414606d8958a09f16bc55b504d8b2e06aa825cf45042541262d58a9c81c31bbc37680e101be198a823c57b0aee0ffc37886ef0dd626144c3903d130141160148bf8a0871bb437586ef17921bc45e3857b0aee0ffc5c285a9004e2fe2820c6ef0dda1bac5e4866f17710b3600282cd0b2e03c401c81aaa07f0b6c150503d8b5219a481dc3df19b940e637886ef0aee15ec1fb85cd0dd62e0c4c38abb005619a281bc6f10dde17343758bc5130a2adc5c085af00562fe25c3c58f0de21bbc37689750b8a03b45c350338de21bbc2bd8577073e0e6c10483f70b3a17123c9c64506620abc341879310be210a817c3af0e020652814c6f10dde16740fd85c69e4f18e47934fe184be073279ec03f00821732399c7130e652e260128bf8970f16243304b358af615dc1cf839b007a3f82599c5910de21bbc2ce81f10b8d2c463ff858291a72c9c58882a70dda1bc42f682210dd6234c3778b8917162ccc3218b351e7e163433e876b8ed632d259ac6ed0de208cc2f64b3396221bb437885ed0dd6234c3778b89170e2ccc0d185e696231bb437885ed0dd6234c3778b8917162e1c5888b270c8a08cc599c6ed0de217b41108cbd1e7e163467b85a90b560eac597c70103252c9e37886ed0b26179a590c75310be1cfa2e7c70f104d17362e785850b9919a65f883dd17f1198e33485870cc52c2e1cf839b041608440068f20938f1bc437781a30332173a4bac6f10dde1bb42c7865f0b1217124a4c0cf0cff1cb43868741021d128e79487be83d7129c596404b8dd61bbc59a86ed166e15ec2bb9033009616342c98cf70c8619145938b0b01de07ac5fc84a316420fd42afc019000d128e37686eb166e012c2bb85930ae21bbc59a858d206633dc3218b270c8a2c2c07689c70a2e0cdc370867f0d022f44073897503d6043c39f870b10ba1b1c3a981490e861c3c3e687410e1a1fd424986f11666114c1f585610946139c5968479165d07ae37586ed166e1bbc59a804b0b1a40cc2c98cf70c862c9c3228b0b0aee039c4ba85950af60e7c1cd80232051012e37586ef166a15dc2b481eb009612f42598b2c809707ac37686eb0dde2cd459b85770ae2012c320864309262c9a025d0330dd61bbc59a86f116661bb459b86e10af60e841cf855f138e05ec28b833708f61b241bf82ed05de21744328a8712ea1c2c38888230eb218ac0a5845308ae017c59089490096036a2afc6f10dda179c2f490330dd61bbc59a8b330dc2157c3418843108a212c385870d0e22217441287451e7a25d40be810f0046406c4a4901d84fe115c3154f3d8dda1bac59b86e101c2037c5938b0b0a1e212619886c88abf0bbc174897501be2c2a23dc3370a2e1a0c3648843048b217c42e41eb8dd61bbc59a8245150e0bb423686f10dda179c2f49033166e1b847f48b271e7a212423d86830c8a2c2c0f5855f2036252401280e712e9406e2bd83a1073e406a2afc6f10dde2fe47a385c683d71bac3788b3304fa1bbc59a82ed20661b8401181eb0ef61df4386870f104a1d0c315855f08a6115c0878b211292011c4ba447b8dc21bb43758b370dde2cd4819846d048a2a1c1768fe91e7a2c9c3788b3304fa15ec2bb8559097a13143158b2d1642209423d870d0b161dec1e181eb00460fda424c6eb0de2)) (q (ReplayFast.packedGroup 6 0x3bc08b800707422ef4204811d14c602b48044ffd91a62e1c385885d0ea61bb437586f1178e0cdc28b817b00661bbc5e286e10af60e841cf86690d922c4c3218ba301de2124033895901ae3c8406d4f518b2a3d427fac025156d3cbe37586f110ba1bb45e383370a2e1bbc5e286e10c861b2263dc17b02952e1e37586f102f61bbc5e2873f170e261426482ef02152e1e37586f1170e2c4c07382c318f52f565d98b898cde012a5c3c6ed0dd61bc45e386ef178a19148328c7a96df19f464a477d90521df25b0c17d20b12c3e1c1810d0f522b3e4238740806700cc523c00f000d25263d48382908b1bc4375859f0c39122e37886ef0dd60e7c1cd85990b8a16447fe861c878b1bc4375839f071a06f430d826a83d3001437886eb0dde15a41d0839f07360e3400e801f02ea08441048a630b3616441e285c517663fc407e8b99011e30ca0b1c27b004a1bac37786f1178a0bbc264817d0af615dc3a0877b021a01c41fe85a703d206bc4ed4071800a1bc4375856907420e347f8801d17322f840ba808f14c500ce37586ef0de22f14019898505de132402f86ed178e0e6c1ca816306fa0cdc198833513de2c4c567814d1fd601c4469895908a21cb40118027004a2e0455b8b35201a06642dd801f2065058e37586ef0de22f14019898505de132402f86ed178e1b841d0848b0aae145c287851313de2e8c469814d01da01e40398b13159e256432282770f32402453181630d06169c3968027004a2e0459a8ab68e5b05f44a447118e82211c396416382fa2114425870d0e221cb43d4874501960e0c0b1810a8f331bb437586f1178e1bbc5e280ed162619144c28577003a005400d900b148e2e045c380271801122e37586ef0de22f14019898505de1324370848b003a005400d8a470b4e2c3c341864113b61e62587c6eb0dde1bc45e28033130a0bbc264817d00be1bb45e386e10aee15a41d0838d1086212c38587110ea61d14424810b13de05340b88a6301fa2ecc258846d1fd21e4c575cba301da2c4a523c57b0aee0e7c1cd821107fa40da4edc6f10dd615dc2b4839b071a12dc16d87e9976603fc025448b8dd61bc42b4838d074205d453186ef178a00cc4c282ef099205f43768bc70fd22ecc07e810b0f321cfc320870b09151fa637586f10ad20e341d0817514c600cc4c28577096e0f1637886eb0af60e841cf83c900320f145cc80d917022564013808f17c11e6637586ef0de22f14019898505de13240be805f0dda2f1c63d810b0c86191439f8ba316261c2c0768753109227ba073c6ed0dd61bc45e386ef178a190c3228ba301ce2c4a275c86b0f3100ce1cf839b072a0e347ea800900be1bc437586ed178e1bbc5e28007007200ec3898033002a2adc2e6870f14c625641768bd118e6313c13d816302ae3eac64a814d13dd122e370885d0d9105a624f8bb2814b1fec3a240a38de21bbc2bd857707ee028c2c685cd091608cc81940a38aee15ec1fb816901921bc437786eb07420e7c81d8b8117062dbc3f48bd119ee191458780ed01ce03bc4ed904705de13ac54e827d092e255406d80d900be3eac00380a3014a291c1ad8aea89d740ec2bb857b07ee1bac3778b8302d21fa467b8645161e1bc4376839f0736084c2758a658b2a17a23f4c1690aee1bac2bd83f720761bbc5c186f10dda0e7c1cd870f0426084400985950fd2179c2f4901b09d608fc4aa8b0f0c8a30b405e895b18a91fa62ca86ef0dd62e0c38786f10dda1fa460049c78b5a41123f4c6450fd22c3a4bac5170ac1256e00d800690930cdc0a546698c8a21220b4c6ef0dd615ec2bb83f71e5e40ec5c18f2f0b2603241cf839b206a1bac2bb857b07ee2dbc2488f2f164e102c3878cdd19d60ea43d986f50fba127423940c98dde1bb4375857b0aee15a424381690c8603244ad83f712ea164c331865f1e5e19a431b84eb095e1c3c66e8bf919d60f7c24e8b7892eb15dc2bd83f70de21bac1cf839b1802338c1ef8b811e8a25d454e8213130f163481949758de21bbc0e985ab0b9a33da4adc0c920a91fa60cc85e88e5f1c440be8745021d03260b48643090e032400b872f0b1a1fa46698c7b07360e3416d82d300951fa637886ef0dda197c4ba8589007a171a397c57b0aee0fd4397870f20ca33da397c017000a0e7c1cd803904160e9615f80f6819303240b486430de21bac2bd85770ad20e841cf839b071a0fdc06c83a5091619a46008cf718aa0fa43878955042207040de8fef02ea28fa334c6f10dda164c2f443a58af60e7c1d080c901b215dc0b483a5090e0e6c2f18fbd0cd11c3e37886eb0e1e16a4827470f8de21bac8248b808cd315dc2bd83f7000a1bc437780f70cd217344e390328cd315dc2bd83f70dd6411c2759037207a255424b8a9c89d70e7c1cd8ff4892f16ac5c440c9800a05a432183a5090e1bc437786eb0af615dc1d0839f07360e541c68085002a006c1fb8fd501e603dc06480db092e403481b85cd207a255454e85ab17f2009482344978aee15ec1fb86f10dda1bac1cf839b091617a410885930b2a40dc6008cd3197a40f40eb8a9c81930e7c1c6839507363f542bb857b07ee1bac02f807900e6122c8238211206e40f44aa84570191122e37886ed20b903260bf84c10c861bc437582ef09160324065802704fe2e02245c17f0a1e1bbc37085770ad2) (ReplayFast.packedGroup 6 0x20ac398c7fb0e611d661d0857b073e3ce2385c6ed0dd600cc2bb8569073e0e342f885fd161209ac0e1801f0e162cda3a9c57b0ad20f0422040378de21bbc1d0857b073e036401b80350b991c5613f845701951c4e07e870d896e2ee2385c4b72081125e4ae849715791bd68208b368cc716e42c544c180661bb4375857b0aee0e7c1cd821307fa2af44e38b84897b145c80f8848888f1fec3ac43a599e63e2467741e987ae0f442cd83fe82d31bc4377859b0b8d04c607385851e4d03be37886ed0b0a17a2073c5930b1502b605689eb13ae049c4d240ad815a28f408e8b5881c310d420440dd8dda1bac35c40c59f4a18aa056c1210236297a051c59f0c3501c60d88ccc806700cc005855f0066002c00386eb0dde1bc45e280330aee15a41cd838d002e0b6c25b8bd48067039c0198071018a30b2038c6eb0de202b44f780dd01c2028c00386eb0de226142bd839f074200cc06d895903d22adc81b802500e1028e37886eb0dda028c5e340dd8dde1bb407480eb0cc5031637586f10af60e7c1d0803301b625640738571072a02b44f781530aee300405e8c5501ba26140138b81018a00141fb8435081204c405940c58dd61bc42bd839f074200cc06d895901ce300405689ef01ba26140128ab7018a0e6c003801b0f320e9410440dd8aee0e6c7de40c58dd61bc42bd839f074200cc06d895901ce15dc1cd8b271802031455b80251f7a2612062c0330dd61bc459380e7185a1bb45e380c51702037405140e78dd61bc405689ef0dda2f1c3778bc50c86191457540dd8dd61bc42bd839f074200cc06d8959015a27bc6008027017a261462a80dd1e5903162bd857707fe16ec79f40ad8dd61bbc3788bc5015a2e8c26086ed178e190c07380c5022e0cdc28b817b02821b840058149000e03cc3a9803900761c2c55b870f10860bb434140ad818a1bc437580ad177a13f408b86ed178e0cdc28b817b0dc215dc2b884930c824082073c6f10dd603140778ba3073e0e341ca839b088e3f540568bbd09fa1bbc07385870b1212f481b81690b8a412a25ec6f10dd6031408b80ef1746039c3778bc5073e0e341ca839b088e3f544c282ef099202b45de84fd0dda2f1c19b851702f61b842bb856902921d4c3858843097a169c3418645162612cc14b87e8897b15ec2bb83fe81df1bac37786f1178a0e7c1c6839507363f544c282ef099215ec1d0803301b625643768bc702f61b842bb86431e5e1c2c39f8843021e1a0c01385a707fe2e02073c6eb0de20e7c1c683950736111c7ea89850af60e8401980db12b203140568bbd09fa15dc2b480ef000e05a425e8025156e07a425880e7176603f453144bd8dd61bc42bd839f074200cc06d89590aee2f7403880672016234a0b4c6eb0de20e7c1c6839507363f544c2857b074200cc06d89590aee15a45c09037004e07a45fa84b102d22fc2077c4870dd61bc41cf838d072a0e6c7ea89850af60e8401980db12b203140568bbd09fa03bc5c0802717ba2fd403384a988ea058e3ee86f50f660eba077c6ef0dda15ec2bb857107fe124c077858f0cc102b627080ac81cf15a41c683a102ea1bc43758713003a006c25440ad818a050437886eb0dda2f1c2b483a1071a102409c8175015a10d4003800b0145031601986f10dd615a41d0838d02e2298c0b18bbd023a14c460780e7130a1bac37786f1178a0bbc26486ed178e0cdc28b817b00661b842bd83a1073e05243a9870b0e7e1fcc08785610046031482840e78dd61bc41c68569074205c4531811d0dda2f1c19b851702f61b8407341638dda1bac3788bc7066e145c0bd86e102c612f44c280e781ce408225ec1630dd61bc41c68569088e0e840b88a630dda2f1c3778bc50aee03f45d984bd059a2e8a25ec6ef0dda121c3218c9d0586198a0b1c4bd02c6001a25ec6eb0de20e342b48447074205c4531815b02b212f45d186eb0dde1bc45e284c10dda2f1c19b851702f600cc370857b07420e7c1cd8395071a002c06d8fd51e5e25644c2870b05de1cfc3d387f3021e0e0c0638560897b1bac378838d0ad20e840b88a630aee03944c280fd17660b3623c84b282c71bac378838d0ad2111c1d0817114c6055c019839f07360e54166816311a6101458a895900ce302400a801b1faa2f741048ff51309058e37886eb0802058c5cc42cd888e055c0a08577073612f43868fbd01ce0b3462a470d800a05047e144bd8de21bac1cf839b072a0e3400a801d00363f54254c9db1309058e37586f1071a15a422383a102e2298c08d8b5d0232056c0ab80330af60e7c1cd83950952216c42e88610e2a1c2c38687d90fe612f400a801b01b63f541048959130a2adc0b19036897b1bb437586f1178e145c0bd803311e61bbc5e286e10af60e841cf80d712b2112c0018561084a1c1c25e84c51f0512a637586f1071a15a41d0817114c6111c37686eb0de22f1c19b85170dde2f1437086690d922c4c14a80e7009603ec4c244478dda1bac3788bc7066e145c0bd86ef178a1b842bb8571170e1c2c42e8ffd0cd21b2458986410c862e8c07380ef130a1324177810b0e7a1d0438a870d0fd61fd4003849308da40cc200847917322ecc29985610952112c22383b112b22e0401b80a2a0671bb437586f1178e0cdc5c3870b10ba145c37086ef178a19a458986c90c862e8c0bd87530292))) (q (q (ReplayFast.packedGroup 6 0x16ac57f49f3874215a41c68435003a27be0b880b893d70eec4edc0030f82214c37b49d78d321a7c01b4805900a11da4e3c6f10dde271c5988b1d0b562c7a4e3c6f10dde2a0c54285a914f1269662386f10dde15dc2b48c33096e0b4c2538b2b165226262d585a90079261e5a481b6930b2ca453f85ab165525d65508aa30b522a424aec6ef0dd61c3c55d49598da6181a389c6ef0dd61c4a4a7c6f10dde2bc457785a915c524e65ca85fb171d1c4e38989390cda19ac56d49398dd61bbc389804b0cde2c0a40ac8531029234e2d48aaa90bb2eb434a8bae909320242c14843801a001a412cbc3156a16bc5bf47ed8af615dc1fa47eb8d421a6c01b47e98b120e6c1c687d985b60a923e7c5f91272023c50b47cd8c0a17f401947a783163e623ccc08f012228523acc6f10dd6294452785fb14211c9e51f894e80af055c05080031e761c9a02ac057000a01523a9c17b05d6043a32dc02704ee019439646518ca2196c2c547458516035a3a0c5410dbd1c4e56e8f3716011c3608880f68e1704fc242854902e90fee235829301b10fe61fc857507f51bd6230851b0afd1a0637486288cbb197429186ce8cff1bb417e86570d11156619b86c689830e5c1c384978b46167c135448b897e03f4085414b82fe019c28a814a88a705ec1998065029511260bd86e512e90f160018f8b025106f631b84910905045617784c90ac21fb40854037806e04540b4c01520a9045637586ed0af60e7c1d0816901b625740bf86ef179215dc1cd811513120bbc26481bd108e1d041e28b85004e043a1e2c6eb0dda0e841cd8577022a26240de88470e8215ec1cf816901b625743778bc909920bbc0bf83c5157a009408743c58af605a42bb83f7006e00747a2801d0af60e7c1d080db0736082412f8435016906f637586ed0af60e7c1d0816901b6257482185a700661b84412901c82d3003c003800f006e1bb437586f10dde15ec2bb839f0736007400d83f7170a40ec2e682090b22039611880e3857e06b201ed013036d00ee0bf82ef099219fc066403984be087a01bc03d0076419437686eb0dde2f241d0857b073e0f0401c895d01b2008c1f980368073038c01c84871ea200f461f86ed0dd623dc005800f01ca03ac5f08c09131227cc013802500ca2cbc1d640e3a0ca00f462a8f5102d200ec37686eb0dde2f241d08569073e0e6c1c68ba70c8e2c5c31f848102ea30cc53380390016038c5f08989004e009407d8b85157a2cdc1de820903760f120b4c03d20ca315437686eb0aee15c40de8c4a808f124c07b403d80760e842bb839b089200f41f98115008d01ce2c68168808f1bb437589890dd61bb42bd839f074200ec224803d07e603644ae856907360e340ba8a67011a023c5848b9d077a2ee407e904117ca2cdc01282db03762af201ec4491ea200ec37686eb0dde2f2401983a10ad20e7c1cd838d007a16ac55e8213009225740ba8a67011a023c5848b9d1e260ef437a403d88921bb437583a10aee0e6c01e8989008e045201ec6ed0dd61bbc5e484c90079011e224803b0dda1bac1d08569071a002c023895d02ea299c0478ff1173900f6229802300e600f2229cf510dda1bac3778bc900660e842bd839f073603641098496807b1bb437586ef17920bbc5e880330dc22fe4087803d0e8a1fec415862a8893112401bc6ef00761bb43758033170a114c5e484c5076216a41f587cd10521d0c83283a10aee15a41cd838d02ea299c0bc8037180204544c48681021d112637686eb170a0e842bd8577073e0e6c01180d912ba009c08a89888783315433e8c4e837b124c2448ba680771bac376857b073e0e8401b80d912ba1bc4377857707ee06f45c2903b166616447bd803a837b15dc2bd83f70de21bbc26089870b9901ce01186ed0dd61bbc5e48033074215ec1cf85590aae115c227895d1716035c024804700ea01cc02f8abd13122b4c4f982ed06662d8201ec0330dda1bac13e827f157a01244ae403b8af615a41cf838d089100de01b90548073001c01bc6ed0dd61bbc5e480330aee15a401d8b850b5200f400c803719ba06f463940378dda1bac2b4838d074200f40ba8a6702f2005c00c802300661bbc5e4803b170a16a422986f10dc215ec1cf80370b9a257401c827f13120f0431485f10893110413583c487831bb437586ef17920bbc26280330b52114c2bb8569104e20ac41487fb0e861f3c08683eb037b129c386403d80661bb437586ef179200ec5c285a9074215ec2bb8569073e0e6c1c680d912ba06f400f811502ea2624533802717c22fe4046803d04d62c220dec3c10dd61bb42bd839f074203644ae803b0de21bbc2b4838d0b9a00f422083c5037a09aa1e2c6ed0dd62e740198b090bfa11221e0c6eb0dda00ec81d8b84807b1bc4377848b0b9900ee1e283c10e160f143a985f1078200cc37586ed0eb2257422b827f02fe1bbc5e486e1074215dc2b4838d004600f401d8175157a262453385ab05da1324314882710521d0c389810c8e1715ec2bb83f688931bb43758b9d0de22c24310809118a50f1637686eb173a1124385875912ba1bc41d085770ad20e6c1c6811502ea2624533808f17c2314c0128621157a2cd42dc83c488931c2c01984490dd61bb43ac895d04fe05fc3778bc90dc20e842b4838d004600f40ba8abd14ce16ac0478629019a) (ReplayFast.packedGroup 6 0x24de662842119a1012604286f10dde1bac1d0857b073e2bb457f8b031602284c2fc808f19ea24dc50885a901b201245724a7194e229fc53985a914d12dce10f8b718636140c2044ab1956216a454a4b4186360a9256dc6ed0dd615c42b48b9517262b6c34a850306362d02549ccc5093a3322469c6ef11a62a4a038cf5100e12d761698c6f1f2631725a8ccc505a631aa58dc945011a289a038c5850de21bb403885e8906f1bbc3758b1b106e2de2038c39b071a01c410a82db16a12ae634a8ab896b312746794b518b120a92574ccd705a631fa038c39b071a0b6c0384aa999c2127467748d38dde2aa45d888d295bb2914574808d12a501c62b485711f5a087c18d8503074a02142bd80710b32110420440718aee15a425787130de21bac2d28621083a1fb41cf839b041601c44e389ef99ba33e464a8f9319d501c60388b590dde1c3c336867115b901c637786eb106e1c3c0388a9c906f19b43388b74874b26241d243cd8016084a1d2c3a50b4216742c485850de21bbc37683cd18b2314c2e886d30bd23d441108c3f03122d3c2c182a710021984150885307820b3c41b8674879b0e942c2825f043e0c6c4f78f4f07992a4e5548b750b562a4a1e6c3a50ad2168c1e685890aee12dc2424b4f832e2d2e2c190230ec127ce0c4902e879b0e942c485710ad20f34281831b0cbf087c0e282a4879b0e942d185770ad212bc2d086eb0af60f3462c8c4718a611046258b090da612745d743cd874a15a41d0838d04be006c10d821f0636101c00381710162002c80d43a58b121bb43758f5b074a0e6c1c6865f079a27cc62c4b3d80160ffa1e6cb3d0ba20f341d284e10b36167c1cf838d0da62d2c621826b189e062c10d821f04420c143548f5110aa30fc41d81d90eca064a5a5c65f07360e344f94b3d874a167c1cd838d18a6197c4f9c9f305b616242c286f10dda3d5415243cd874a166c2c4839b071a2cf424283c3079a001c16d82a116a22d3c66b8cf9169631fa5a7c3a50b1212141e18b4f07360e3416d859b16b71b4c025870f16b333341698c7296a30e7c1cd819f04152d3e1d2839b071a0b6c2cd859f18a6334467a8c7716162d2e16989c6967b0e942cf865f0b361bbc3758409077e10d462c8c53189e312c61b86d309d200cc5df85a916f91fa62b4857709661bac66b8c8919a2319c3f48cc8874b0e944c4c6eb0b121bb47ad43a5874a2622591c4e108ed2abe40b87c28ed7161437886ed0bce102c3b54a6193ae160a412c70f0bf62094557476b84423d443b549ed8dde29844f68aad14de29fc53849ed999a32544f68c22955b1c3c4e385fb155a2abc66484e9191129866688c99184e27b60c5805b13d5209637886ed0bf61a4c4128a6113da047464a4b1f9f0a3c5257ec6f10dd62b4c64a8ceb09d22bf45d785fb17512b6e37686eb17262e543498b8c934b1bb43758b7916e21a4c5bb485d9efa3c523f5c6ed0dd621743f58b510d262d3a40bc83b102d1fa636984e909422eba32fc31b0fd10e9658f89a5043e0c1418d8adb074a33846738cc519b232342e886d3031613a437e43a5934a087c18d8adb0b4a15a42b88503043615dc257865f164615a42b88503080e102c204841d04423d441d24b238dd62c8c66843a58de21bbc0c58b3b0ba22cf47c98cb1074a0f642c185cd0ffe074c427876103252cf6648849d1e3d2cee6778f931931197e2b485710a0616242c286ef0dda33cc24e8409083a0eec3e088530fbe11cc243865f091233fa56dc6f10dd62b6a59bccc91f2632224d2c9a5163f1fa4077c21501dd2c4e78c87b4934b162458f84851626169459b8585000e269479f4b378b12086c58985a507360e3400a82db054240347a34b358da61aa24d2c40104361bc43778405016a3cf480d4989988e3164375857b0ad20e7c1c68b1f134a312c24e898904d6314c22086d312721f34581498998961274621818b18b21bc437786eb0ae215a42cc8c4f0fd20c6c61b850309d22ebc5d48bab0cda262242ec6ed0dd621745a549a598b22c7c621818b0b120e7c1c6848509c226941358c53043e174436983050df92696621839b071a166462782db0316269237ec6a90dfa2152599c5d10b052cc60c58f1e965f3d441054aaf8de21bbc5bd8bbb0b5e2aba538c6f10dde29c2595c18b20291c0e00187030ee92c9e2d58b3c9647332464486d3093a13a45d74b1f8ad215dc25b4b1d8ba21b4c41d88170c0d2c5e2c180030e06201a58ac4a718ed2c4e37886eb04ce2b6e21d8620957b2af456d4b0989c21022582c5fb172d24e637886eb12722bb2575c6ef0dd600cc5db85a916f12b9e5918ae38cda2e4256ecbb115552b6e7bc8cd895a71c3c50885fb15512af624e84a718dd2aa63788aa893df006c1d08569071a27ba55dc70f0de21bbc412869515122d6c2d78b3a904b1bc437786ed10492ab637886ed036217ec55a8693155d2aa65548bb116e525762b48577096e31646298c4f188e30cc36984a714d91c3e37786eb00661c3c4ae85ad17052a8e3548fa308ed2a863778ce119ea33bc4e3849d14da19b45558bb116e9284637886ef14212a1642987df08ed29fe2d585ad15d129be37686eb14ee29d43498a6e94e32c1453885af15cd29e627e848494db1bbc3758033176e16ac5564a67909e102c3d98a4f87ba0eaa508cb0114da)) (q (ReplayFast.packedGroup 6 0x16241cf839b01de16740e081bf000e0a840cf83cc81df01241cf839b01de166c10582110032210a077c55f0ad215ec1d2808508820e341cf826b07420e544c4821b043e0c6c804824301de10145468feb074a02141c6839f04d624dc0c5804903a606d43bb87a310121bc437686eb0b4a169c2dc8247011e24fc49e87cf19fa1a442c142478dde091c37886ed0dd61b844878a1d142e286c507898f08ae09fc29b87cf098a112431485cf0fed091e50c808f127503be12183a5010a157c1c6839f04d603ba121c3a1074a02142af838d073e09ac10f831b2012086c2b4857b08821bc437786ed0dd60e5432f8937012202643e68405048e090c5e98ce1151a3fac20f892112022474491891f066e19b42d289130b4e0a547d382e91221197e1c6839b05b60e94042855f071a0e7c135821b0ad215ec220821f0636101454683a1201215dc25b83c30dde1bac58d8ae3172916b600582088abf01242c4839f07360e342cc85a104160b6c7d743c38dde1bac0cb8f330095065e3358671164903be2b4857b074a0214220839b071a0b6c3ac407181d6001a024c9890092168c2b4857b074a02142d084410b3a01c466e8cf50cbe33e42e886d301de09040e28607009620747c88a0281df0e942d1859d0b42197c2b4857b010a110437583a1043e0c6c8048c9507862942038c04901de168c2b485770e1e01c40e289c70ce212dc469407187420e9404280710092168c2b4857b0b4211044a3876b20121014378821b14e22a340488099123a245c2d6890c81df168c2ce87ec80930e94042838d073e01241358599032e333430b80710dde1bb41d089890abe335c3878947080a1dac80480ef043a2aec54689530b5a16a44ba495395761c3c37786ed12a62a242d58695153525d655c8a8e832f0e940c58085071a0e7c024826b0b3209042c4897501de087415282a304420b3c15381b90ede214c3b18f51032e32d2501c6ef0dd63cd41dd4975874a02141c6839f009209ac2cf855f1259255e33e867692a729140478952928f1bc44ba89470b5e16ac5b349478de21bbc5cb85ad16d124b638785770ad20e6c1c684b705b61c4e50188d28abf167c2cc87ec8787055c63940498092157c3898f5d07851c4e1cd838d05b50f0e2cd859f0e260f0c5388cf516b633e23b5c4fd08111d6656c86ef0dd62bd43368af08abf01241cd838d05b615dc2b484b70e250126024859b0ad215ec1d280850b32110410f83a1063640243ac8cd1126e157a3acc3a50dde1bc402485cd0b3615a42cc821b0aee062c12484b7074a021403883d90ad215ec22082210b120e6c1c68481090e10142058f5119722b7c153903e8abf32243ac815718cd01263b5859f074a26240248cd1199a335c2af86d3077e1c3a024c76b07360e3416d821b07420e94042821f063640242cf824919ea24b437789570092101454689470cd62e224abc59f0786271c1698c7680930e841d28085043e0c6c8048049080924b61d282490b3e021437783bf0796255c38780070cd62a9449681dd03b22ff40068cb894571bb43758f748ed71bc437585a50c42107410f821b00e216242c286ef0dda1dac6628ccd14960b3c14a866119a619f451583bb155719dc3e2883d903620f2525c071083a08842c485851456162415082a7198a0eec3df884f0ec23d4465488578312065a3b5c21f00e21bc437585a50c42086c2c485850dde1bb40c58a4b15560b3c14a866119ee28ac3b547b39036215a3b5ccdd031610742c286f10dda0eec3df87c5109e206c3d9883d0cee179c3b5840b0c8e0eba555c58905420a9c3b5c0710b12161437886ed0bce1dac2009010949701c437886eb0b4a18842c48585149628ae24a8f4f0909280e33889c6928f24b40d88a2b011a251a496ca03011a24b2525c5690aee12dc5254aa5874215ec1cf806f01ad292e377839b071a29b416d8985036219b45554a118dde1bac6668cd70da600cc58385ab14ed157e37786eb0f9a09246668cd70da600cc5cd85ab154901c62af83a5010a01c42d1838d073e167c135821f0ae215a44c48b708abf0e9404280710b460e341cf859f04d6086c2cd839b077e0f2c2af820b0336001a2afc3a5010a01c42d1838d073e167c135855f092a166c5088a4b031609245388713059e06e44c4877719f21e8c573c5d11091292e666870f0da63eb466b4a1180e2167c2af8f6319dd157e1d2808500e2168c1c6839f0b3e09ac2cd839b0436284410582110336157a508c5770ad212cc52583a5010a01c42d1838d073e167c13586f10dd628443e68aff0bf22c0a508ca4b074a021403885a3071a0e7c2cf826b0b3633d4508809900e2167c67783a5010a168c1c6839f04d6087c1d085710ad2262418d8cfd0a06402464c84e914a9292e03885a3073e166c1cd8b2f074a021403885a3071a0e7c2cf826b0b3615dc2b4895709661bc43778a9f171e2e4449c85ab19e9255e1d280850b460e341cf859f04d6166c37583bf078e234c6668cf504922c0c369898919f1197e66e842119e901261d2808504360124546865f149602344ab4ae595ce2e5232fc09101322462038c0710b12197c4c4856900e215ec1d280850b4211042b88b7094e31bbc53849758de21bbc4ba49858de21bbc4c24a898dde2c9c5444a7f96b2339a539c2390439284e66e849d19d5) (q (ReplayFast.packedGroup 6 0x15ec0d1844119c2339c2e88cdd0aee1b4c7a88cad0312102427083f50e1e160c0e988030ffe20ec42788550ec21aa40c983050442087203bc077033a3314024801b04be07340e9821b0442068c6708ce70ba23d4465681891696064a064c19d034633842bd85691eba339c2e886d31ea200dc65681890b06201c3f787bb0b521104202840b01920eba2d4c19d00ee16a4662476f863605c23acc25f003602e2385c31b043d157e2c1855f100118a623b87df0abf214c3e083c387ba0ee20cec55f00ee068c024857b0aee15a47ae8cfd19f2335c314863f0b1606742208c5908421fb425b83c28c5301dc2af8f5d19ae068c67e857b0ad216a42208c59084218a22d4cf5d0092097c10f8759033a162a1e1c3c30de21bbc4a385a9037624e44a7866b160918a62bb8569095e1bc43778cf914fe0f0c5c88939171e16ac0dd8a9e87870f0c37786eb15c9157e3b7855f0c52068c024857b0aee15a431f858b033a110425b87ed0dd61c2c3e384210eee1b4c1ee8b788e1731cc36984a70e151f1e36985a98dde1bac0198b9b0b522daa0cec04904be006c10f81cd063606722afc0770af615dc1cf839b0abe33323bbc4a718651dbe03b81a319a218a42bd85690ede0c6c3b5821f04be11023b7c5770ad212dc024863f0b16068c2408b150fda121c0d18cf500ee33442bd856911a60674220840508160f741d3871389460ee20cec3a10ad20e7c1cd838d04be006c10d8007033a05c4109803f01611c2e375857b0aee2e542108c4f07ea2baa314cabd00921c2c38986290b1615dc2b484af0d1e068c2bd876f043e097c152844103762b6c210895c8edf1a3c0d1857b0ae215a418d85030812101c220825f0bc6086a314c70b0e2615dc2b484af0d1e068c2bd86390eb2087c12f8441157a1a3c31483c108422b6a3acc1a3009215ec2b8856906360a6c281840908821ca612f801b03a11c4e2bb8569095e01dc1cf839b199a2a4c369862914da19f41058f3119a51c2e2bb8569095e068c67a8aa90c5219f48328cfa8c531a3c37786ed0dd615c42b48bb5176e1a543498b4d17560c6c28141a184be006c2c5829b03a103be190821e80ef06bc03b80ef1eba068467c87ed125906862c3839b071a068481f40ef81de18a237ec26b04351b862e886d30df903be07780770b0e06bc0c581a30aee15a41cd838d096e0b6c24082a1090e1fb40d086e116b633d2370c5690aee12dc0d188d3162a17442c188070fde1eec32fc3dd075903be03b8587035e0e6c1c680ef0aee15a4257868f00ee15c42818409083a1fb44f78abd077626943e48f87035e062c1cf839b1762234c0da820b0482067410d462999ba068c67081af0af615dc1cf839b0abf1b4c7a8820b07ea1c3a29bc2cf054101de03b84c5809240c2077c31b0fb101de7ae80770aee15a425781af03460e7c1cd838d043e09ac58582db157a03bc2b481af00ee087c0d1838d073e09ac5858577095e2af426287ed16b5131667a8c7705a62612224c39b071a04fc09e80ab000e0b6c074829c883f012c2fd8b2880ef01242c581a30dde1bac2b885691eba0c6c31c850300ee338466e8ce7191a336467186d30cfa13a45df40778de21bb42f485690ae23d7418d85030092162c14d81a3035e1bc42bd821500ee214c3e08409083a3fbc1db83bb16160f645548a1314fe2ab453840778ad215c47ae8503009215dc25781a3035e1bc42bd88010812101c20e8fef161601dc67e8cf914fe1fb45694077834606bc0c5807716662aa203bcb0b0aee15a425781a30af601dc003801507fa2bf4550407780ee1fb44f6424387ba0e9a0d1c0490dd61bc430e82671e2e068c121861b083a0e841c68f5d0636335c20f863f09fa1c2a20fccc50aee15a42578cc915260eec3f587c109c22a121d2c3dd076d068e02486eb0de218740c582430c36090420e8f170dde0c6c10e8221034606e42e38f7f03a606d43b788530ec63d440c98cac83730e6c1c685870fb1068e37580490de2186c30e8243063608747ae818b0482107478b86ef0dda068c31c863f083e33746738ce30cfa0e9416781b90eee1e8c40488410b0619d44eb869116bd0e9666e85770ad212bc1cf839b053a1fb481683a4883f012437586f10c36107430e824104860c6c10e81a30c7e11241678b1f083e2172224c5770ad2012437586f10c36107430e824104863d7418d821d034618fc25787ed089233e453f83dd106d112637580490de2186c30e82430636087420e8241034618fc3f6818b0892284c1ee83b70f821f1c42987ef10021dd40da81d31576298454444b181da04f2224c5770ad2012437586f10c36107430e824104860c6c10e81a30c7e12bc2c386eb00921bc430d824306363d3c3f541a38442062c024858b054a0a8c16782a70346112466e8cad03b206e47c6819088930a941678b1f10ba125453c841f87ba284a1e6c7ef0e51090e02486eb0de2186c2b4861d048618fc78b86ed0aee0e6c1c684b705b612141528401042a17b2123c4a7077506861cf839b0342082a121c6eb00921bc430d861d04ce3d741d090090482107478b8243048d0e96389870e848f311c61b8c4b1f263162121cabd07360e3416d85770ad212c412181c1166e335a121cc8d18d62d440ab8a2683832c7c5ae8ae8833f13a423b40ef99f22ba44c240498092) (ReplayFast.packedGroup 6 0x284641e8f429077062c78d419d8c7e0672387c57b0aee0e7c1cd8233041201cc1ff870f199a0924627470f8de21bbc38785fb17422a9c2d78b6c833b15c42bb86390926012c0ce839b00323ef400286f10dda161c2f485e701e61c2c3bd482580b220ea406c059101906762c386ed0de2179c20d8639160e17a402580490af615dc2b883950c7a18fc0ce8401086a08cc10f870b05360a640a98ac7000e29bc0398a11167a0e342b4817314ee0924666882519ad29de62c8aad189d29be0248ac70de21bbc1cf839b04163fdc1f985c4942315c42bb849300961bbc3768073142229dc5378ad709122b5657b8af90c8a2b5256bc6d319e529be67f8f2b14dd29de375803715ae29dc57d86491e55067631f85690c7a0672585c5f30b052c1e3c485870dda1bc42f3840b0c7218fc67d8cef09120ebc3dc87e3151e31da582c07319e92c0e3b18f19036d2c062e7886c95ff2b3c087472f8e5e0e0a57ec04903b207840e98cd115da2ff2578c41b08092bb600b81cc95d70f741d58ae989460eda572cae517f207645f64ae583ae07846664ae38816101256fc6190dbd2b6e17b868a95b3054c1a180f695a70cf40a94ac7803e074255ec4d309960f3a2d9c67d0b652aee1ec85c8957302e40598aa9850a036a552c67b0ced209e1208826954312741dd4a9f98e631c41d14a93848a3fea547c4a108e52a3616981b695131254542c487090129fe2cc858a94f30b3c78a4a7182e202e2536c34105020e8a530c59f07a5294660f8c1d0745292e6488c8f0745289e33e85b68c9f12243274a1d854e06aa50dc83d0ee528661ef8d3e925b12844964a17893a0ee2509c45d07a5280e270847493df11943a249ed892a11ca4e3c473134b0f6424a83d49313007c00e8dfe930b002400347418d761adc1b6874092eb0bdc344495d87562566380819292a7090478a494f83ba06da247c48f0905251e7a0891c927f18ec242493d9ece0eaa49dcf910771173634485cc927318d449bc58f0b1524b6169810692470bbc3b0491d83ae064a489c2d31e29243e3af838291a7002c029486b859e0a9242fc3e1077121761f48d3a90ab19f432648039006160a429c3b9109f3db4239484789ba03da165c2cb03592116355858a90870dac0ba483b817a01b241bc3df077120c624e84a11c8d20be0e98192905307840c94827859e074240dc7e50ed1204e20e83d2901b02f437d872100d9202e82b86769013122423948078c7a0c7c15148038fca11ca400c16308e51ffe00c804e8ffb1b4433947fb8c4e173c3e747f783122d3a0bdc17b158d196e22a865a822b05f408a44bd82f612f23c9c6e50f2511ee372847a8feb0bcc80147f38dca3fa23f7c17b1f551d4e26187528e1b002c386448b82fa122a2acc6e50ab119a637386688f631bbc80747a385f23f322e1c6ef0b851a0e3738682829305ec0a4414782f6051a36bc6e30dad1b0e37286c2832706240c94195831206520c8c1890321033e0bf80ce819705fc065462b8dd218aa087c17d021d042e0be810a821b05f408646c58dca1b12364c6e50d911b0637286c08d8f1b9436346278dd2189a3c3c7b10f0d1d7e3fd875e80071e8c00147518f461d4239dc7a30e751c763d1871c8e9f1fbc3a747398fde1ce238dc7ef0e351f6e41487da8fa720a43e9478f90521e3a3c1c8290f051f2e42387ca8f3b211c3ce47d190be1f423d0c85f0f41174e43585d28fe3206c418474d90361d32390c83b0e411fb6429880c8e33214c38c47eb909e20ba3f4c84f1015174e40985d28b07201c2c145618ffa15823e7c7f70ac11f363fa85608f5b1fcc2b047ab8fe215821c1c7ad07051c1e3d5838280071c1c00146f78dee000a3e3c6f100921bac30d416782f2059a066c17f019906de0c581b68367062c0d941b5831606d20b5c17902d51d0637587408cbb1bb432e47c18dde3f6a3a2c1870e891c560bf87148f771ba480e47af89a6402a3d4c2f920191e960088f9c81b7061c06d40d5830e0352069c18701a503660c380d881af061c06b41538306054a0bac18102e905c60c081708c671bc4319468d8dde1a3236fc6eb0dbd1a2e377868a8d131bbc34446878dde1a1a342c6ef0d0905be0c0816e82e706040b946dd8dd61b7236dc6eb0db51b6637586d88d9f1bb436743fb830e0fea3c4c84500951dee1a38fea8eef0e0c3d4876f908e1dea3b0c3830ac23fb43d745a9829a04f2224c7a50705107e1c187b10f5d0e860c58f4880af017402b40778ba22562025c04b00ee012431f8fce8373090410f41a390d61e22064cf1d0ec5012e7ae80770372068c0648ce719c21b4c1cd838d05b62d4402541c188ae15843fb8829104e4072064c077019206e602486f10dde15ec2bb858d0b8a40a41fb40c98192068c1c6839f04d615a42bd8441033b15c45b940c980ee01241d0857b073e067412f801b0072086c0e680c903f6001c058806f01b506762b4807700921bc4377857107360e340ce84090a060c6c10e81b905b617142e3829d201a0054815419d8aee15a4257841d033a11242d48a7f19ae1bc41cd838d05b62ba420f81c088930c6c10f81b91e9e11222d4c19d0ad215c428185d103462af459887e8833b01dc0d1804919a233f459d831b043e06e41208f7e81930e842b4838d0edd01de37686eb01923ddc0ce80770ad2))))) (q (q (q (ReplayFast.packedGroup 6 0x24e62cc89388b870c042e14b278f02089a0a3c067028d198e14980da81bb07742db80dd036d16ee2dd866296432c840854b258b22069a58ec4fb080d2c6e1308ac6962b086c1b1821c960f1664316861e960b146c290848295fb020c03e828b01b129b631685ea806700cc53646f580661bd257dc0331ffd1e8e01987a28aff00cc2bf43a380660e8a572c633050e2b5e116821a956700cc10d81cd03a208b417983a29547138424d4a6b881628f620e840494570c1410f49d793ae29724eac11d13a9287602c870490671be4419481b903611d2380c3ad0e020652400c4891001282e50e83ae92cb266c07d896494132774524811b167d26364c68a0b0242282250ec1892049261e0c58986942307740da49ed802606aa01ec18b094e0b4c01e49e98df20eb24ebcb57023627a24d2c6390b1501fe007807e92b316bc1d548dd89120eb21cfca11073d20764ac83ac902b090410d480582ae01740978fe7020d1f1e0c58b491e951e2618d813e8de31b4c55146ef89422012376c017000d1bae02e8f808ce713f4203457b8d2628f22bbc491090115c624a83b48ad3007c1ea44c58c76162a028c00b00a10f3624a8476873f1b4c339439b801e3f2a1cac1d903690e363f1847482633e340da40dd9f0e2042050c2cf054e0a82039c1d31439012e00c8984806700cc0254071909e0eea024cb23081100de33e8672806700cc3e38ab30f120124039859500e200dc1e983d7080a10241ec8495081613841d587b90df21f8c3c98cb10312160c7ae80a0806f15c42bb87890c8201c424980730b2a163401987c71566090420e80dd0442178c10a8131080e138402486ef0dd60e341ca89a519de32c46758ad70cfa1fdc01b864917490e5640e8394871b01240508489134a1da440e857b10ae2d1c4eb8a6a81bb1f1c019841d0ae215dc3c4864100e2124c03985950b1a2acc12086f10dde1bb42f6821d0816100406e831b073e0e6c0508489071a33d467e8c990cfa13a45cf438d8ba20e321cfc0490aee15a41d583d909660f521cdc7b50df220541cac583031215ea1c6c6f10dde1bac1cf839b072a0e3465f8cf319f20624244867d075e2e945d086f91615028667785d119e501c603985950b0e00cc3e38ab30482131421a841d14561f1c2b4838d15ca207440b8815079a02840ba80708143028464c8c85194217440c48f9681432374000818918c630fc0ab80a091bb3c6c46e85d113da31da572c435083a28ac3e38569071a15ec0c4817500e2237403b8c77193227b602b8c5291bb31fc650805718b101c627e813900e2120a2bdccb900ee3302262c0730b1a00cc3e38ab3009215ec2bb83d320aa0ffa039cf510ae215dc3c48641098a124c57286f10dda17a411085e7081600cc3e38ab30092237403983ab075e0f6424483d319e6100406e407393da1e2437686f10bce102c2f4822115ca13142b885770c82124c46e80330f8e2acc3de8f610326074c0398f5d14d733e44148a6b000d27b63c486ed0de2179c20585e904422b9426285710aee19042498049072a0e7c46e80330f8e2acc1cd838d196232fc24480dd075e10043dc83d70fc627b246ec6eb0d1e174457d8cb109121b4c1d788dd20492bee37786ed0dd606242c18b110df23d041d788570912191c3248ad717912be6380885695cf174455a447d87ae11f42044ae5809240c43e386ed0de2179c2f4840b0f12190401980490aee15c42498cef09120ebc3de86f91ec2162c31e8cfd1ea2088465c82150312215c2c189d7168d2b5621a8af08f8f012437886eb0866186a3c4c78920ca00cc3e3804b08663d4465e818919f6174420e8241156b2c7478d47c780661f1c55a8ab300952ad63c490650f8e33ec2e88049080a102c02583d307b23d4465e8189204d2ace1cf838d003a007c1354789a0ca1e22535c00b18091e267ae8cfe833b102c1d5413180661bc437686eb0bda179c10a85870d6d037601986f10dda1bac35a80dd0b0e3d52019c19d00923d442c5821b026216342f184070f1200cc65e8cb509c2087c18286ef0dd619f47d68cc10da623d437040338f120674024858b0436178c20384e1043e0c14098818900661b847d68cfe8e1f174458b43c1849206d2019c1890f120e7c025819d0092162c10d85e3080a10d420382210b1a04c47a8839b006613f45358af704261c3c00f8ae503262acc3b483c116de29d602e87048e1f15dc025819d0092162c2c6857b07fe0e6c1cf8f510426086c2f18407039a0f5457284790e1d29ae24384810792001c00580490de21bb41cf839b042607345728ab30c8600dc55a85fb14e900ce3c4804b033a01242c5821b0bc6101c110858d026215dc2b884930066006400f8ae503261c3c2448ae68e1f0e7c7a8839b04121e24025819d0092162c10d85e3080a10d43878a6a80670624270821b0442012457c8489134a1da442b82a715aa160c30085f700652b5637786ed15a92be6675821b04420124573819303a607640e68cc8934b1f9437c84890f2626941d64ae79ec206247d68ae719e51e4e24484708f13012c0ce80490b16086c110858d02623d443c48cb919ea33ec3c981930ec61fb433e85b707d22ff457bc01920a92b1e11c821a955b124c07a4aa78b2a162a3c9c04b0f12074c57e8b0485d30ba43c94a77848a1eb2537c9a50b6d) (ReplayFast.packedGroup 6 0x8544984963830e06140e9802500aa2f6a47ec1850306258c0d98197030a25cc0c388fd030225ac4c98971038a25f4002856b181625ec166897692f706144bd83d5094e30624bbc185032e25cc0c0896b030603d414a89771483046c438c181030621c20cbc1b3000a15e42b58187030206141678c0b032e090452081d300aa073c5ed85a3096e30642538c23004a25ea0cbc005030215e42b58399030e15f41c58fc903a202c460c859d0b42301c6128441096e1b7c345842116ca065c5b54a41802629040058bda810f021c6258c0694830e2c1ce8399072630440c08c0b036601b42bc856b0306311c38c8031005e03ec07f8a41189e06543b487051896301c0458057181a04e427e84b2989f06140c08c0b00da060c15380f5090e0eb43de80031896301c045805710e321c46064c4b800a038a623c183030a1d8c3da89c08b5b121c07a41b38732061c0c08393073a0e2c0c28c150b5a01545ed80131822075c49489f912de264c6258c470365312e0c181850eea1db437c8f4113830eb40ca8487136b0a9c07a4993800a061c0c0899292fb06140c0896b030604e44be811d1819264e120808d0162301a2d6c399073a004c2d6490780460e640c38183073a06144838963004a26a44da89930376004c1044993830a060c4b1818113262704623c0fb181526d60c181811326061c4838005016226d40468c0698870fa41ee8bee987f106c2f686af080d23c622f88f0986f0be417881ce98030fa433e83ad180216da619c0111ec930b61ef803c859708bc1654c2787e600641e94c23923203ec47f4c1f8b1a29fa029c053009a1334234857e8e2310841d2468184fe115c34044b985de13240868711019912d625c856509693076179828303760842607c4e908e908f626984cb07a908ee11d823d074530262398c059eb20eb2600c6f9101d2ff67ef82b0975310d42024a139752284c3194bf98b46007c5a583d7099a0ffa5fac59d0b912fc621d84048d0b133c3424bed880e117c5f2c53f08812f860a6813697bb0bc40194bbd846208725dbc4cd096522be1ff83d491030dcc2a7817290ef121c07b487590ee225c5de887490ef22bc43b8099110122be0468bbd115d2e8e0a980f483e3095410a81f10b22086c10e8ba3164a09741788bb691e714742f348f1850a02a406b48cb919623cc34a88f097a3122425448d98d2a1a8447648b597a22f7445a860511b12f762fd85f9115d2f562a086b30db52f4e1b88367043d2f4646d88f30bfa22da5e4c8db1146023c4434bc786d23f5a5e2c40508120f4c1eb86f58a7a1bd25e1c2f3034d2efe11985950bdd2ef6048808f11212ede19c83a2976b001410e821b035206b45da8339176d2eee2cf861e9773087410d8bb786c60a0c1d14bb5835a0be40d44bb1858a2ebe006820103552eb61f483aa9697007c5a54bab817a00ba5d4c4670c652e9e00d85a104d2074238ec71d005d2e9600981a4974707c42ce81a9000a073a5d0c01f07ad2e7e117821c95bf152c36e471d8e3a1ef2471c54b15bd230e46188e30ce223d25c2c4d11f792e0600f85a307ae2e045c24b9d811a221a5cdc01703ee072243ec53f0a8a12120dfc1bf04362e5c43e828b07452dfe12f801b0b422dfc01c4b9989f624fa5cbc21f0676086a146c255051a086a5cac26104352e4e11b821c97230c440a7c14f026d2e3e0c4818b004a0bac3bbc77703c52e360fd8aec971716843114b8988d60a4c5c3cac701ad2e16204801f080a2d2c37ac4cd0de92e0e31b80e6970314f42a284089143228434a88a280ff08e403f4b7b8b46007c5bd4b7f839a2df610d836105e62dc25bdc1cd05e6087c1b08b7396e6087a5bcc36b0a9205d25bbc54302e92dd611b83a286cb0d940ba4b7384362dc6144833b07452dbe17983a290ff07c42ce85ca90fb3f5c0e4487b8452086a43cc01b16dd07be62f8be3030e061400b800d03dd01b61cc818703020e4c1ce838b0312062c0368797194a2d7c002800f01c6304461d8b7310ea21cc5b88c8090e706040c18871863604da0f7c1ef0099038e0c3818116dd01b61cc818703060e4c1ce838b031201b43cb8c11001e3e7a036c0e3046601b23cbc013030606147e1406d90fa038c110848700da2dcc2b581870302060c2b98185031221fc43a887310e2103c203905310f20cbc17382ab0f2e0294223848b0292220c08b811b08f221ec18e850290fb06240c58ca50af2061c2be801b003e005c61d8cab07ee2fa41ef80bd10f901b60c4818b194a000420583af0f6e1c840368b730036005c61d80bd17d12dce0c4818b194a061c0c0800700162fa405e8c3b16df097c05840e3830e06040c4818b01c6329410e821b0636098412f8c8118762dbc003800b17d202f443a8b7182ae317a5b7c189187632dc0c58ca50ad606042be801f18be32ac22081570842225a071c0130b2a038a5b6cf5908e92da61ec8054928f075c0da89470ed92d9e00e843501652d7e0c1818501e52d7631f848096b717a42f5834516b3149c3674b5188ba18441438632969f0f742da83b7169b3e444074b4b8b460f4a5a4c5e908c7118c3194b4784c2087a59ec10707761cec3e44b3b89962cde2a2857e966718f4151413586ca150c09a81708cdf3c6478e83b90cde06da598c0db165f0a1410d4b29899e1a2a166c4cb0599)) (q (ReplayFast.packedGroup 6 0x6040c189ab023627fa5a3c02505d6033c0a1841e963315e41cc868b030e25340c289790c5a16fc2de8a8b156b01540128a2398061b4c5fd49e78ad60e2c36d49bf827626fc5aa49d7827606040c189d6843308cc10c49bf8302060c4f34845827606040c18b19144604744df46a38bbe211234cc8e30d7104ee09d8409043e087420385e50d72126e30c8c8c837316343168c1f19621aac2f3413b8302060c09d81b90d32321a0dcc1b9168e06040c1813b192e126c0c081830276327c2e8806d15691a660c0818302761a6461a8c15043e090465c4699810a06040c1813b035e327c2b5838b0db60e74204821f043a101c20e824104d608cc2f284331902322c65a869716c61a6434f8bc08d2f1a8c34e8696997306040c1813b043a08cc6408c970072321c64f85d1081210d420e8c8b196b01b40c381851f2e1e9c78e81d303ae0edc5b48be6996318b42cc861c995b10ec2044ca984fe189a3fdc27f08ae1fea491c4c91245065e2c5819709093286369867895ff106c2034a5f8c720b0c151465d854619742414205840a06a234dc96b12e515ee2bd869b0d2a297a2bdc57b14691f3657f87cc91fb1d1c087416182c2115c13f87610706051439880a50e2a055c085416184fe058208ac27f09920bbc19b811502c305840ad88fc822b0cdc28b845704fe1324177876102b2045264ec181146a060c1af8357015a323c58c4c99814a131c6424c958af2060417582e713fe288432c85c2991315e41cc818110ce1a243208655191124e62bc856b07320e2c34589390d1132460c08183069a0d4c514872f991e02b2362c2eb0e5d1a060c081830236323c05681871236115c1948579073205dc33f868b12ea31ac52e85a70c821b1443188650b9e1fe436a8680991f15e42b5839907161a2c49c8974991b15ac1c586de99131b1452e4c85804e043a2d6c183030a16b263fc6570caa03d2397c02504f61cba63bc02307f931ce32c89e098df061c0c0891504fe28da4e9c181030628e408e89d293ab06040c189d494b7061c0c0891508ae112c51b860d146125860c08183030a258408e896893cf279c08d8a5a98d7046c28b8a5c92db06040c1818512da046c4b3490f81f60b8c487816a98cf06040c186a10d2a275a51dc18103061a4c4eac9d51475318e17882da98bb30143e483b698b30dc4233c6150dbd0c3e18782a288c30ffc23384610bd93156186821c915f2dbc457412b8e9604aa629c51f02a524e636d89390dbd313e2a4817098970bf432c868c988f0a2c06d4c2380ba000a60ac267043d298680b86f514c130160c5800296df0f5422d83d696d710cc202897b0c3d1f860cf84e90fc12d962038459081118d631a86cb0d752cee3f687628c13182422e8632965b0c6c00982bf053a0a8c2c3870b043a06ac1408369045e2dba590c31b0439295e2a786da9483122442a4a2b84c6095c1d14a2585460bc415241e98aca159c0f4493f8b2a2ed2257c4590c762c1431d893f1676120a1c6c0091e4107ae1c687c480c312bc030841d03d613847b94a0f830e060443c494b89421bc2257ca0f00c210045d4894b095d283e03084011296306402d88731915270e4e1805900ba30324e1cc0700b630d24e0c5d10f4d260e160904c92f7177410d4965848228aa4a2c00b009d23fe2be857900be00241ff8bdf07d2021a438c489180a1e4a030caf100c11c260c08185165a295c07d898280c307ac0c3818109c20184257c4af00b2017443846f18ba21bc2257cc0700b621cc61a406190f2264c4be80b70482259424e838b07320b6c23685790ad612bc38484770fbe3c7478c8187030a0ee40308be3005200ac47f4061830e244c60a8beb00c200a44a2496587160e6416d846d0af215ac2578187030630646348cc309420b4c4bd470988da15e42b584af12ca31a466184a10e1206d24b2c38b07320b6c0c3849d08ee1f7c78e87351e3206d460a8c6517d601841dc8945004e0412030c1870302060c0c2896500c2308a4bec18703023e3a4b8c187030225f20f5c1b30ad60e640c3818107260e741c5897100ba016c6038a51132621e427d8c2f0db607ac612897d84ce10ec05b41eb982a30642bc856b07320e2c3698c0b05b612dc16981ea92e306cc0c3818112e20164483899310f2270427e8c87191615e42b58399030e060c1c582db096e316c169897c938321cc6474993830e06045b3497d894e25ee4a280611385241e62484fd18690fd600c8579030e15f40c283f5120e01524bbcf8d032525ce0eb895c92e30e641c9839d0716294427e8c0c92d7322c1ef8be692c7003c03e494b830e01fa4a1c3df010d25065f181d718bd24c60c38181030602c405b80051ff1241e1cc839d0426005c1054087801e021a47ec10b159e252238ec37506ee2c8463d41b3830e106c03f41978af215ac2d184b6831f088442b40898c720a82043c1870302021c48b81b3032e289447e896313f206ec50780050162301c044839907260e741c58013182201b40c181850e39021e47e800b17b6241c0d98a41031e258c1c5839d07320e4c0098c1100da060c0c280870e3b1c1400187690f7a27020c7c197030e250c4a5818f052a25020c7c00b17b606cc00980050306061415380f5090e063c38e83ac831f0e2c1ce8399072630440c381d303c230842ce81cd031e) (ReplayFast.packedGroup 6 0x61c0c0813b022a046c48d856b071609c413f8a1513ca156c0c381810276045408d891b04fe27940c18277131a177452485db18d6275c194857b0ab22194223814a814b060409d811502360ca44b6817703060e4c2b980a50aaa130c26484c714a626fc5218939192a02b420f8c890d1e319c32a86ce814b060409d8115023625b40c180a505c60bbc1738a29137e288464780ad01961ae463389510d022792065c5790cfd02960c381810276045408d891b065225b42bc8177030615f4383841f1ff60e0c2e788671f52029464c8a4302321b1406581450ec231ac28a8a09021e176401189e507fe169c06241458276045408d818113fe290c0c3891b065215f41ce8551028a189c4f285c10c6605844eb86c70af618343078799149905860c381810276045408d891b0306176c229898c828b02140c0813b022a046c2b581830afa0e2c2f88423149a11041de8a550a6a1b7c05640cb82ee04541948ffb0232107c43387070b9e1d6c0c381810276046c48d856b03060e2c0a280cb0aa20194033898d141217942ee89d713ca1b1c654868f0af617c436e4119830e060409d81150236246c194818308a2115c50489e50bba26340328b26822b04ec0c3818102ee060c1ce8185146a25e44a6811902f60e0425e89bf0dce132408a85930c6a279c056835f02c22d4c23d85a703222d0c30489a4832305dc09d8181146a061c4a6818512f212f44df86e709920e0408c8183022a18d44f380ad06be05845a9853b02f6112c047814504ee2b142ed89d70a2e1fe443286c8828b1c1c3b0875b028a032a08ac18512f212f44df84c90dce0e0408c8187129a060451a813b02ee060c1c9857303222d4c08a827f08ae05845ab835f02ba05641ad83570d9e02b425c8ae1108a1aac0118025004e2a2c59c85bb183906460c08a35027615ac0c1838b03220d7c1ad80ad15c2156e30786de832306144bc84bd137e1324373838102f604640c3894d02ee060c2be839d08f6169c319855b083e06444338ac500ca30ac04085d913ae145c364455b830a25e425e89bf09921b9c0bd8119030e25340c08a35027605dc0c1827704e22b1457086530bba183c4eb8b3f015a145c36484510a7629da23dc6e708f61a0c5ab884d0bb6107c13b8ac4897b0e040bd8119030e25340c28979027615e41cc8177193a12f45eb868d0b4e03145a987b10b7a2a2c02a802517fd12f609d8c9d070205ec08c8187129a06144bc8181146a05dc0c1863513ce02b437184bd16a609fc0b0841f0aaa130c4338b450d9219545ab44bd8302060c09d863513ce2c64056438182f604640c3894d030a25e40c08a35027605dc0c1838105c60bbc1738845137e2c3464780ad0a76156c32b865913ae2d1428b84c30d9212f4432806500ce1fe45628a0908ae17745a9455b830a25e417789bf05c621142bc897482f706144bc85790c8205ec17182ef108a25d44df417b830e25340bd8ac504ee04640c28979027605dc32d855b0aaa132422989bf088e32741c1465b872615cc320871d16ae1b3c0c3894d02f62b140328277030a25e42bc857d0cb62ce43aa85570a221cb45a28023004a2a2c1ff84930c7616ea3aac187129a06144bc817b158a196c59c806504ee190408c8181146a04ec2bc817708a62d843aa8447004a2b3c545810b0b8605644df86e707051c760c3894d02f62b140328277030a25e40c08a350276145c3ab89bf09920bbc3f781590e391d5e3208187129a05ec5628277168e2d4c3728119030a25e409d8579073205dc3468c9d0f6216f45458b3905d632641c1417b8c8204640c3894d030a25e40c08a35027615e41cc865313ae1b9428b819106fe09ec13f8a8b16a61ec42ee89bf167e1324228806718f605ec3aa815b159e042a0c8c65313ae145c0c3894d168e2d4c2ee8b3f08a2019c0c88187129a194c4eb8b4716a6177459f81190eae052a5a3c5170dca04640c3894d030a25e40c08a35027615e41cc81770306045422b89bf0d1a32742d387bb105620b42e78731083e2d1c1718a8b108a170c6478b39015a131c29d87ce8ca704640c3894d0bb617945a98b3f00ce1454329875718f5194e0c3894d08ae06463e98410823304ec0c08a350232061c4a6818512f20e641c98573073a0dec1be833302860cbc19b8ac5161a2d5c2ed8b530ca6008c012802703222a2c59c864103321b3c109863d0b75194e0c3894d08ae06144bc8579019e1cb439884c3099220ac5a289bf0c56169c6254191958a2c340c3894d030a25e40368399073a008c012802715162ce438281990ed2084c0c885bb0ca632ea5b1c6c908a229da062c27f08ae031255ac183030e242c4e7813b04ee09fc4d785db13c929662ec8a3a8fa3114403387ad0fa21042360c13b14b218d43208181030606144f380ad18fe06040c1899106be14c40c3890512c215e41cc818513aa28ec28486c110b6218c43485cf0dae17c434585a70f7627442df85bd156a269a52cc6350c8204ec2bc8399030e06040c181850242049c480895f13ce02b4350852f06a6288c4d1832b0d86216c43188690b9e1b5c2f8868b0b4e1eec4cf85bf0b7a2ad44c54a23830a060c63f49e58302060c4f2811b14b125460c08183027615ac1c586db015a15e41cc868b12da061c0c2862d0b7e16f402a8b5514460094015895096ab))) (q (q (ReplayFast.packedGroup 6 0x6e436f40c180ce04ec2bc8399030e06040bb8183030a030408e850b024224544b48a39021604542e1868d0f6228b42d380cb146e131c37487bb105632643fc82e30a5e1cbc42241158216019c09d80c1023a06040908a390a16060c2be839d0c8218d44f38a23015a27542978a3b066e1b2442d8869022a0de463786d70b7e17c431941158c82030409d8067024204740c08a391446275419b850b0d92218c2e7810b030e24542bc83990d16169c2df80cb0c5628da085c0670276030408e8181024228e40c28969030e245428589f705d6009408586411446275419b86c910c22b3c3ca8753146619641578a1e821704ec03380c10242060408e8a390af20e6434440cb88ae115451b85bd14590306033813b018206040c189d3024e2682060c0670af20e64360868880cf04ec2bc8399030e060c03389cf1216032c13d827f1356279406089bf0b7e1a2a060c067019604ec0c189cf030e242c13f89e5018209ec4d5827113720dfc0c0899d030a259c1cc838b0992042c08680fb20022712085c06701962ad44eb8183030e242c13b89af0276273c13f89e50bba2774289837d0e7e09140a286c68187055c0af89f1021903060c18187121609ec4d58271137209dc4d7818512ce0e642be839d0046009c06180c113b2170410982110c6608fc1348c06819706040c18067133a06144b389cf027604640b0815702460dec19289bd019626fc264810b0306019c08c8161010a06044ce8187121602344dc808f13be065c4e78123064a26f406589bf02760c9c4d785db13ca02b41bb815f022a0d4439e874310d2173c1c1862b0b562d52091c181030604ec033811902c226740c3890b011a26e404789df032e02b43718157139e0d440c289670af20e640bb8123052e26fc0a58949159e043426186890caa278214bc4c905de2c3a0cbc56b0716186462c86dd0d46101a091c3770306019c0c0899d030e242c0b0808d137204ec0af80850232273c0918351030a259c036856b073205dc1ce8023004a009c4d589d90e0a065c4df86e705de11244a4886915920a5c1c180ad0d5631642dd8aa704250e0e0c1839d07161b5c33685f1138a06ec13543778306019c0c0899d0276273c091806d06ed05860c18067139e04ec0c0899d024601b40b083778d1e279c056869f162d05860c18067139e04ec0c0899d024606144b38187121601b40b08023004a26ac382876906ee0c9c19289af032626f43d48199007230ea1bbc1850306019c4b38119030e242c0b080251356009c4ec8197137e0bbc37389cf027606044ce806d02461c1401183510af20e640bb857d073a11244a4886915920a5c18386ab0b760ff410882130b462a9a183c63d0d790a5e0c2818300ce259c4d589d9032e26fc17784c9101e273c0c0899d06a204ec03683930ae61b3c32089e70d0602b429d86d7161616d20cbc185030615e463f85c282c3046408a818300ce273c0c0899d06a2061c4858579073205dc066873102c226fc344814b0cfe18d44de8bd9064a0e0a0b0c183030e019c4858115019a1cc408c89cf030226741a8818512ce15e42b5839902ee0e2c37382ef09720e0c07d80fd064e0c944e289e3135e26f416d84b30bc20a5c0cb414b830a060c033896705ce032c4de4119822a060c03389cf027606044ce8123030e242c4eb81190a26052c183816101990c1e0c2818312ce061c485819180da009c49e4161828a060c03389cf13ae0cac3728181133a0d440c289670af20e640bb872b0e6209141c186c305de190434489be8297052c35c8181030604ec0a28067133a055c63e414b83060604033899d030e242c0a589df02c2023424d89b882c3019c0c1814b13be275c08c850f13c2060409d8513141215444e7832b0dca04544ce8351030a259c0c3890b02ee243c4e28c8f137e0bbc38383830eb61d7c066816b0046009c07e89d913c60ef43d7414b8306019c4eb81190a1e27840c0813b0a2628242a889cf06561b9408a899d06a206144b38187121605dc047890f138a323c4df82ef0e0e1d6c3ed80cd0046009c4ec87af0762109208cc9d702320516347856b071606040c1813b13ae019c4e786950db602b208cc18300ce273c19586e5022a06044ce8351030a259c09d8579073205dc363886510ce107c17182ef05ce27144df89bd191e02b429d87f9098631cc34441158306019c4e78181133a0d440c28967030e242c09d857902ee15742ab845108ae112c50489e513be17742ec89d7136204543638867083e0bac17182ef135627144df85bf15b5045609d856b0302060c1c5868f0d2a0296056860d0db9019e09d8181022a25b408d8119028a02941bb8307192226fc264806713ae31ac2ac8861159e043c09d8115023606040c3891b12da04640a280a506ee0c1c0338c6b13ae15644328c991486218c2e7834f142a0d345148023004a27fc60e85a70b821eec4f24067827604544b6811b02320514052818103060d4c056834f142a0d34514818712360ca40a589e508ae05844c685e51492019c28a8191070320ac3ea84108323061c0c0891b08ae15ac1c58ca902f717c436f416188ae019411387850f021cc441180cf0c56008c01285a7183a27fa0a5c56b0716156a0a2c187030204ec08a811b1236060c37486e513ca29742ec85db149202040338bca8233) (ReplayFast.packedGroup 6 0x5dc052856108a2115c4ca85dd133d02960c08183018d0246060813b00ce009c0908181030a060c093895f05de061c48086e702ee02944c68091018f142428389a30bca2652048c13b030606040338027024e05dc06086e70242061c480818512be0bbc052898d007602b4264856b071602444d180c38bb604644cf40a5864e09dc20f4091818204ec0338027024206040c28183024e257c17784c9030e2404373817706561b1c20f886504fe09dc3fc899f131a11442ee89948077030409d8067004e04840c081850306049c4af82ef0992061c48086e702ee1a8429783530076268c284832b0d8e219443387f9083e114422b8277132a267c2ee898c807704ec03380270242049c36880c10302060c1c9866b133600ec2bc856b0965023e0c18187030224042288457132a17644cf403b8c7e1af432e402781821b9c033813b030e06040bb818312c21324177803b0c6a009c08e850b122a279c056852f0196019c0c08183027600ec31a8027023a279c056852f030e245428580c112c2132437381770fa2019c09d8027023e01b449e40278276019c4b0806d030e06040c189051322049404780270122141c49e409180ce04ec0c08183132201b40c3890512c2023c0928705004e009401d863513ce02b41af85310c82030417784c90dce05dc04880a5109621343fc841f08a2115c4e589d10bba17644d840a5901e0bbc26486e700da05dc34185b516161fea048c183030e241409d806712c2023c01389c9004a269c0c08991007618d44f380ad06be14c406084c90dce05dc13f8271018e27444d987ab0b8213ac08a408f8302060c09d803b0c6a279c0568067132214c40c389050c8203044b082ef09921b9c0bb808f01222744052837d04ee26b42ee85db13962d8c4ea40a5830605dc4b08187120a06044c88531012227441af812308a2042c52c89ca812309fc22b8122811f04ec01d863500ce139427181bd19e100ee033813b0122047409289610186141c067813b00ce030c28489d5012204740c18187120a02944e8845704fe0494060896105de132403681810076055c046808f021a26cc4e68743032e173c05686270be62c5a067c183030e0644482403b830e060c482845704fe00ea061c1870306019c09d8091023a241405289d108ae09fc29881250182258417784c90dce01b40bb814b0ff607043d58561134e169c2758733019e030c08a89b30bee2c5a061c0c301990456033813b018225841778399073a008c1088c1d035e211407d82d4819f030409d806712c213240c381830122047448280a513a2115c373853102ee158439981c10b4e0bbc0a589a704fe05741ad8357019a26cc4228023183902960c3818300ce04ec048811d120a14c4060896105de1324373856b030205dc1c58161014a269c08a85610ff21ccc3a38865033226b413b80cf139617640a289d513621a3c3498761015a0d6c36e860f136506660b08187030624144b082ef09920e641ce85db13aa19a44dd8199021e008c01382130b822722067c187030624142bc857d04ee01a40678023004e27242e083fe828b05840c185dd0bb226c436389d4822b019c09d8091023a060c05289a7030e2414060896105de1b9c0c08451089611544e589cd139217742e089ad022a09dc056835f028a042a052c13b00ce04740b081870306241429880c112c20bbc26486e70ad606040bb838b0296114422589cb139a17644ea81b90d1e1a4c05241b9823a060c0c3890502ee25842988161029611444e585d913aa17744d8802504f6042c363815910c22b3c08641618306142428389d50bb2272a0a5c02504f6048e06185610e660332085c187030624140bb855708a2272c2ee85d91362275420f88670d8d0246060813b00ce258417784c9030e06040c189151322142c04889f7004a042c0a5845108ae28bc51b85dd131a0ccc0328b608217060404889f70182019c09d856b0716042c52d86de821725840c08187122a00940c189910a160bbc26486e70ad605dc1c588fd105a15842968a31021628dc30686de821716ac3dd40918302061c48a813b030615f41ce809118de09dc138898d141a177451784510296042c30786328123019c0c081831322142c0c38915018204ec4b082ef09921b9c0bb8091015a14bc0658a2d024605140a5845108ae112c5178a37146217742ec8b51131a275450683330d8e0d74549414b8276019c0c08183015a051429789910a1603044b084c90dce05dc1c985730ff221942ac89d5060e1b3a0a2c3930ae61a3c3678a3a824706040c3891502ee169c2e081228197009c22a87cc8123019c0c081831322142c0c38915018204ec4b082ef09921b9c0bb80cb0122169c0858123838228da085c56b0716042a048c181030e24542bc81770afa0e740918a370c6604542f88a5b0c1e28c43d58561141a3e6c3a388fd012210a4642802307620ff451641238ad605dc1c5811982f61fea065c1810276019c4b080c10ad60e2c2a9852d1462032c08a8a370dbe06040c3891505de13242bc857d0be210cc654882b105a326447e8c77145904562be839d0c1a18ca065c1810aa615ac1c585a7019618ac51b810b8c5a1b7a065c1810a5a28c427381831322142c0c3891512c20bbc2b583930ae60e2c41588231932091451685590b72275436786a311c6)) (q (ReplayFast.packedGroup 6 0x107420c84c3189a14b42b4c23914e60ff458a83390ab30ad41d144198ab238421d2c58d15e2171c70241eb82c60a9c0f58569083216341d2841d15e10e962e184891c1e0e9471145c39c2a38b41d2c1d907ba065406483b683d7058c2c682a715fe13840f583a51c1e388c2618e18874b0a9c1d28e0d1c36076440d8194874b0ef42e183dd1bd107ae57f84e11c0638040f583a487372be41d7416382c60e6c25e415182a2020a25ec41b15e212f457f46518f920ee220cce1f0912386220ac415083118ae2c385850c55185635786148c5712ac11e84808c3323fc6264615867e1b3a309c1e1180108ae189822a8c1f10245b28b368c1b005c0e7416f8a8605ba304c36f02e917de0c2818301e1176614280d88b9f09845cb422b861a08ac12a83a2897b14fc58d84bc84570c3410d822b0745171e20e85588b872db41d645af9e823ca43f58195075a16bc32645c184c23eb2211c42308e916fe219840914c210122dec423075d16ee142826a8ad338242448e028abb06244248f6103ae247429787a682c7058c2a8c52d0b1a2bc42158aff083629cc11c8ac715ca2c5413585ed187e0e44060429f94f20a7a264cac71e321322296c41b15e22bfc29f84bd8882117c03f43eb9c0e17441f58e0a889b14642908406884b384c2e88e1707d729cc11c8ac7063230fc1c1c28704d5076e0ec81d585a606dc50d895682c710940b18453090e161c70f84890a5a38620b1c42503b6058c22983eb092a161c0ea838309090fae70c84a11bc9058e25e816308a6075457f8383988a15ec27684f30aa107562c3852c82c7058c2298e1882c707540b18e1e83ab17c40ea83831bc9075616984730fbe1f7439a8f1920ae3ca44968105122606dc4ab83af075a0d6c26381d703aa113412883eb0f961e322adc4e1080d058e2198409080a1384205816308e112f62298e0c884b076c21284bd0ab9154e00780f6897b12f42c68e2d03b20f7401e8dec897b15ec2b48587097a12542538af115fe10dc2a944bd890e12f42bd85690b0e16345788aff083a10dc1dd87bf0fd2156c71184ed001e12042bf84d101ed15ee2168415080915a624e8af115fe10742708f708ac30eec024c41d0091157624383b10b0e38542448e0f0a5b003c2968480884b10942c68af1083a155c1ee8de905a6129c2828b1e8ab707641ee8a268ab30f742abcae90759155638983ac8aa7379c618848109da1546246857e8a6b075c48e81b50a5f088440a44258b0e38542c68e1107ba19f41d687b520ae0a841678677094e378a1d3c1890849076e70481db08a638020edc5870762076c24384891c062a14007852c83b71634702867d1bfe17c40ed438187ba048a0edc58d1c0a0f741d287bf1e521fa43f583a70b6e16c432581db089e189c28983808a5b03dc24184d10a2b14f425b44af89f62c7425784088a1f14642bf450b9ed611ca284c01907e60f52283c31b054514161208ac689cf065432385b689cb301442444e38fe21d9a264c2410729130e0ec83dd0e010e962c68af11c0a10741d244bd830a060c07a44b98482188a20cc4190afd126e37a840888fb3ef47df847b89a20f3a229c43315e111460788fc501f110a63f38c0e884b3d5c505842389c2107e2058406873f12241cf43fd8456096410d43bd893e0e7e23987df0fba3c7479483af14d60eea1c1c43308121014270840b17a10dfe0be8922837f061c0df437d8ba20e7a0e0c6e9038103160bf80c4869b05fc5c7411f8b2a047a048c34d0121032e13b80ca86f7162423e437983121c12086c59902190dde2cf8b6a828f14540a34375988e2cc21b9cb7b1f910d4e12a887a860f115c65442e780363f82107c63f09090836107839704190b36119893e855f2dfc5d342978a7a0b3211fc59110fd06e61308b8a811f0d9c047419986d6313a0cbc5a3174106462cd8c2682f70dcc52b41618b4615a20a5c46b0cc505161b38bd4827718fc15241278c7e0a8a091c4890243285c24e884e823f08cc0d381ad001a086c60e82a082330fa41d641158b46162a086c62d0b8d042e2108249163d033e1868a2a818f143420840c3894e0ee2060c51d0d9d02b619f86ad0d9d02960be82e71ff5024619282df0e0d023e35980678a821b7201dc56b0716166436f40278ad606040c1838b0276019c0138121024e00ec0568091011e15442a9852d132e02944d1832b0d8e218c2e786df0306061c0c089010be21834654899e814b06040c1813b007602b40338027024e0484048808f0a5a265c05289e70d56162c2f0821c814b15ac1c586130dbd024634789e6811f06040c1813b007602b40608067004e04840c2812712be13240c389010dce15ac0bb838b01220dd41a7898f014a023c4d186c710ca1fe422b844b133e265c30786990db9023e06086e70276019c0138121024e06040c2818312be13240488375007602b41a7898f014a023c3c38379030e24042b581770716031c4ca80cb01862632065c069044d031e2f2821c814b06040c183930ae614242838505134626544cc8c8d0c2a1a8c32886ce812306040c1813b007602b40608067004e04840c2812712be13240c389010dce15ac1c58091105a02944c6832704ee023c2ab85090a0e268c4ca85d9133e05ec313408f90ce06040bb81830ac21b1c04789a2814b060c0c381811202) (q (ReplayFast.packedGroup 6 0x37fc4f1c1571c8927862b188ad072206240c58153111e01946d582bf1749277e1c4816c93bb153420449db8636085a4ecc5991349275e2358b8690970c4c186806d051a212c11549d586260c7436d49d38c6e120a4e8c2fd0d15029e03e845f014e2bf2496c58d1259273e2c48521880e120c2428521139b132c3074847908e19924e5c2f105ee19824e4c4e90e8d271e120870a92b3128416984770fbe1f7478c90571e5206dc4ac8676937b0c6c4de49a58b1e26924e2c221164126fe2448422838f10ec25441bf838e06fa399c18b0e6507060bf81c0818b1ba4062434d84f60d3247fc5a711fd0b2e00982ca84571684115410d8b1a0432284c59b0a110abe50782ae89b7090404f447b89b611ea4dec14d043e16a409b826509f205d24ddc437081126e612c83a2936714f45db49b1962604624d7c05b1afd26b62f284069357164c7e949a787d207845d54999802626624d1c1d910d903962c98eb68023004407240e38036038a4d0ca6b075518362ce81fb0c19267e792891c933b05a46a4499b9f7a15b40a9499980163522401c01d100525a600f8f44925b18b42e246c19f221b0239ecf1d1e320edc4b481b48d631024358861a8d670f7435986ae82b7055c124873c821f127c169892d122619e433b810502b60564301810f0dad265e1d1899584aa2b5a433c775129d1d56433840b0316000c3aa499187b2263e33d85ca921f1cec7c3890e8de3127437846ad9f0e1ab24c6c49d033d25e628184068d973b742e88ee086cf0d9c3658f4c92ef12840ea4125824a1c12352c6d30d4925d60c581891cf10c4611b8311043925b631685c892d3074c55d412589421ce43f2812492cf180433c45c78b8e02d24b0c239083617aa4afc69d0cf124162e88b348c6b174448243678d960d9c31a495187e20f42087c2ef021d25366a885d11a9d25261198b94927f055c09749399b4a17446d449239bfa17446fd491b9a8a17446a049159bf201646d147f989121fe2211c7e70f7a108a485c4891ead13c620b84f1080d21be37c811890db2c0c0c946df95b6199235ac6df0d691ab60ec86ac824b0494496482380ba055c48586fe8e8f01740ab88230dfd142e48984a10a150946250892d12260b4c0cf867902b2055c0ad81b70dae09bc436878f04a1043e087874710dd243e49689130126000a485c737020d24167a1883d1941240602d805d1b0923f60ab86d31145238e61b83a290ff30dc01943678d6a0d9c36f46c383161b0a434caa50cc90f060c481d90781219e0c58f6890cb0fa449e48638b26374a430c58d1b8d216e2c9858d1c590dde130837681370884032821b0482026a381c5930b1a3bfa1e0c7030781213e0c48b16909b1404203452f8a5e064a14fc7051e461dd4153829e90970b5c1d145698eea06da27bc18b03123aba264c4c909ee13bc2b4484580ba24f2411c74d025d206e3f2883e8993102426484068937264c24d4803886a264c5e247fb8fce1ef43fcc9c707591fc625088028847108c1d74125824a11da37ac40116961bd40cb449b975210d45a5849b032d1f4e24f88008f9f1f4c3e747ef8b2a164c2c68ece8fb7122440147d58b261634776455187ba15423e8c5930b1a3c2a3a9c58d0ea51f364ed85508e5b055c39647cb80ba36823ddc67d094e2aac06147b18b2616346ec47af8a9a05c23d5c58d0b263a923ccc0591be11e160ec897707291d9e02d80028ebf055c083475b9bb21d5e24483bd877a364a3aac7e71406101a3a9c5931cdd1d0e2c68dbc8cbf122432f473f80b61c12229c45315461a0a39ecfb5076d1ace7c886f90d651cce210872f8492015a396c4a7020d1cae3ba8f148e3b29d43b447138a021022364d025149d1b1658181948d87017458b46c1881628f41db46b987ba1f243de86b3876e29ac52746af83b21da43ba86ad832614bc1ca46ab9f2a24b2351c3dd0aa21f143f187bf1e52127c350c3ab08162c8c20346998f921f9c2b04693902a027a341c49f1ede1542071c0e30b0a097c39482e716fa00e2340c3dd1a99139e0f084e68cff122440e408380be020a334c3df0b8712242e1466387be0eda32ec31d0439196e1ef85568cb307640f08d548caf127c1dd465589120ef2329c41d0aad18667b381188b7b1be42de45c786de05c2254c409080a138420584a88b870eb42518551893e0ee2229cf71077613843df8a67080d08ae13081d082c708d462a408382c6020c229801f0b1a161461b822b0c32001a115c22b14e5114e04184530aa115a620a857f085610122acc58706260a941b4821e8a5b1024202853d0a36140a264c4310829020e25e808289870bec5c244258882101203dc183030e01ea096c1410259106616b81ca87d71c6c3b443a5880a14fc281434187be21c20f5c34106720872041c16303d60e942c384870902125415383eb010638342c68e1b03b2065426487628107161c2438481092a120c27d83eb03120a9c2c6841b15e2107420c83bb0f7e3c747a08f9710ae065411081d9189a38bc2e8800f010638aa20ccaf1083a106c2c68189054e310470883dd001e0ed43df8f1d1e823e5c42b84250442020e0418b1507fa0d0c2ac43eb9bfe30ec700818b0b1a38142af856907d50e960b183a51c02387c70682a70b1a386c0ec81950ece1fc442a43a582c60a9c1d2858d15e2) (ReplayFast.packedGroup 6 0xd4042818b0be2099c12988b280d30c74189803506aa0d641ab88b311de226c133854f0db900fe189831b031605fc16a889b01fe05c42a488de806b00fc01a806905720562034c03f057e00d414e806900da0c4c1d1803f0122085415985951ea502960d380458b0e0a8201ac03f012201a4036836902da0e8c15982f3006a046c464403580d202441b4806d007e05b41d182f711d61b9c022889b05660bd444588bb006a0c941a880a501a61e84184416d861a2e7a0acc30d0539034e44d817901220da401f803500d201b41d182dd05660bdc17988bb11d6059c47680d30237085414d8b25023d034e44d878911922ef408d888f017f14ac0a9404586d201b4596816c807f062401f8045017e2de410788df1bc212847014045831200fc6f0803f03121e246f8889b187a062c6ff8c39008a00d4048806900da056406983a305ba0b5c46080fb11160c0c17d82ff11d622ec45381bb064a0cb44648215115906ee0c4818b0e0e3fec3be8fe303ca19f4156416783120cc43228bfc81a700fc0c487891be2226c18688c90236401c447403f808a01a4036803f01a60b5c1d181eb00d20114036803f01a60b5c1d1830d012206ec4538261006a22ec172816702da401409e4167861a232419181890f12226c0bc835103c63fec3d081670616223c347834b0db2236447741e39906055c63040d3808a00d4048806900da062446080bf11360d5c069830d042a0e8c45682dd02fe1e7c3cd877d1fc6078c45d8201865a0aaa0f1c2dd06ae06240c582fb05fa0be444588eb114e03ec37381e303ca0bac01185ab110a0fec47440d3807e02fc44d878901220984022806901a5066e31e86d881a723240368189054a0a7431e86d911de0ad41d18343068a223c46c811b1d0902fe022806900da093414e82b505760e8a01fc04500d201b401f889b017e034c1d1819b06360bb20cdc8c1054a0a7431e82fd02f623ac33688ee81a70c3405f821d061a23241c788c10312062c6538ca3008a00d4048806d00663f9445d40bf8312062c5bc820f11be3ac40c4818b0942391201fc189031605543c4803e808b02440c4818b06de09743c489e5113500fe4f18974806b02440c4818b006a221413b88ad007e011412e8dff017e08e46d54045806a221413d88a7012209dc4568215007e0114034806d0312062c3d183a3046a0a740dd8dff017e36aa022c2f9040100fe01a888504ee08cc456403580d20114474827904fa22b4453803f033608c40698035000d00fe048821500da00fc0dd825d0f460a7201fc091042a01a401f82090f520806179829c807f00d401f8006808b01a423580d714e60fec034809100da06240c5831b061a0c4c10a8fbb074622b444d8275114e011417981f70402222c46080cd81f63912048c8b3012209cc13888e9044a2212048c8b3044601a4036818903160334442832711360234125878d0ede1e74048830d06260e8c16e817f11820bcc17a88a7111600940f1417f85ba062c16a810101f6237c445830311d619b4477854713a9037e2958ac702a50246459818b04460334442832711360234125878b0f42068c3c4817f00d201b44648167111e037c19a88ed0dca0cac22482dd01220e8a06fc347042d02464598223064e226c0c580cd110a0234125878b0f4223240b3888f0f1e068c3c4817f070a0ca446088c9066a23b4372832b0122112445d82e301be222a19ac52b14e6054a194c8b3044603344428327113602340c4818b05b208646ff4327849a087a176c38702d9093618d8fba84470d741a7835b11de232444d831b1101033611188b303160334126422580d2275a111c0691f5a088c45940cd916601a47d680cd0447088c4eb88e8844717c42fd85fd11de235c0f3cbd315bd03360d1882100d203345c3416782360ca418440cd888611ac31388e880d30e24136839102ce01a4442828b13b6079c066816d113503364ed88b303160d6c1268ac70199079e0348885052623a40b388b3071217c42fd85fd11de235c7d68ade819b22b40c4878b0f020334447833304490336456818902a614ac4768335044901a60b388b3072209b40c580cd114e0a2414888ad13b623a44ef889b011a0d6c12587910e621c5402f806500d2223c468852902a503361c480cd13ba05d2066c3970446059c459826d0312062c44d808d06b6092c3c8878d0e621dbc06681e703c611542d382ed119e1f044754223804a088c44541678712096414089e102ce23bc32e86dc82d73ae43698eb482cf0e244f08281050a221414188a7050e23a43748b2102e6226c1af88ad02ce05ac44580fb069a23041968327140622ea0b5c281050a221414188a7050e23a4374817f115a0e5c136877902d622ec11184eb05c2230414a821c89d706240c587768447008c0148fbf119d05ae136818905ca3f720b3c53b06be22140bf88ad04da06240c582eb11161de40b388bb05ca1124383875d0efa1e0c0b581e3017a088a0b3c8ad04da22141af82eb11161de4275853b06be05fc0c4806504461dfc3c0875d1ff6059c170811b1182280e14a88c88ef30cb419988bb09d7037c44742eb8312062c01282eb069a078c19683270ef222ec46484eb052a0b5446049e193c227743c449e1850a2214141828104aa27844ef889b001e280c15f81a4940706240c589e592ea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x78c563850318a63fca046c06d06e6053c04680cd096d053e06681890aea1104202821b0bba22d4703814f10e902360668091063a0c6c036816b02fa117422f845b02c200fe01f81891132239c45888e1110617ec0468e06807f06240bd817f1bc200fc728417f8312129c73d8ec311fa38020bec373088105ae0c4819702d5033601a84f3019905ae0b5817b116a2e2443a8e01094e37820bdce4d094e3afa0acc80502ae228c335889e819b033411980cd02f602441598159054203340368587176a3d120bdc091019a0564189830d00da0e8c1148bb9057e02920acc313061a01b414a815905e62dc45dc41598b2a27b2066c0350a86033429f8541037201b4048831d06362e043ac818902b2380c73e8ecb1d8e23f47244159806a150c29e853f0a8206e43ac818902b220c40b5c1891132235447388b10c0a02647034159806a14f42a1854101220c4c186806d0312085412a83a305ba0b5c41884771132239c45588bf0fbe05e4371835f0cda3c7446182fd06020c0c45c88a511120cb413a84eb01f600ac1dc8e46819b024418e83050312062c75c8eb1019a3ad40c4818b12963912055c405017202dc05588b4829f01d43a2414b9146225c2fc889c819b062c0c48091063a0c6c4ba80350a86150429f8e45016a37fc0ab817c816b101413380b9016e1884055c21b002a01d40a54091806a087c05580cd016a05ec048826504b21a3c0ac8189031637fc0368e4502d6055c73c814f043a0e8c512817f0b1218e475880c10942066c36d8199096a10cc20285dd0c35066e2a0853d033323944738695118d05ae132825902fe1a3c036817d029e13e41d186db144a05ac31c80c082ff04ec631812682fb062c0c48eb11c8a01b42508899096a14b41e485be812302d401a821f015603340ac817b012206240c58e450d1e0e141b4837102760a9475886390182037c0b584a1118a239c07d853d09661344446417b843e05640c4818b016a3ae405a821f0c7a05f40bd8369054905f631e8265054a318c599417b843e033404880b5843e097412a806d17260e8c16b80b482d7228444a41678da63a020acc2bf053a0a8c2c387f513d9033601a821f0156097c60a815902ce033406f8066819b098c036863d0cba2f74152406784c6019c066416780da2e7c1598a2a819b228c12f806d0312062c0f58a2b05e20bec46280cd111905661318c150546066c31c858716660a7412f818903161fd416d838f05ba0bdc17a80c102b2228c47b88cd117a22a447a888d02f20d44372832b02ce19141a6827d1d6e3bd444388cb177a2ebc0a541598546161c5998c1513da037e0c4818b02d502ae10f803500da150c1b780df01562cb40b840ab815e02ac12f8c1506de150c036818903163ad40ac8a2b144a162431e863f0336391475c8eb109421b4c47384b5096613341e9415982b207ac14e4159871e097c1b782da82ab140c28d840481bf087c1b78b77006902d615a829c812309ac140821c807f1b4c45b8b9d114500d60488fb7012201b41868313006a00fc1a983a280d302c43d780b4807f00fc18982db006b0c740aa88b3006a0d741ad8068806b00fc17988a702aa22cc13782f5111605f417b88eb0dce0b7414a88bb061a0c6c01a80850316092c0b381a311da112406f832f111d055601f82f3052a024407fc2151749024601a809101fe0c4c18e815504ce05620aac8b3007e03fc14a88bb063a0c4c0488035010a05642f882db0312062c16e82f705e623ac453826f049e1e343b7879503ca19f415840ff812200fc01a81890316305475a80ff06d20db47d6817a81ff024401a8c1502fe0a8c07f803f00da0bc4019821c81ff00d460a80911f5a0562048c03504be087c01a825f003600fc16b82d9055e01b40c4831b061a0e8c0488e4d01fe0664058828f037e0b9a07fc189041e237c2508ec6812300fc16c82d700da0c341d1831b006a0abc12f8fad0db223bc45986050bf6235c47482930f5e21e201fc035118203fc0dd8fad03c600fc1578fc9043e0c4c25a86d911be19c4477403f81fe078c46081bb11660d5401a8fad11760b7c01f818903163ae4758870b043e25d4182831302b202443c6879d05aa12840aa88de83c718fc1504155810a0624000818b08da1f8425a8155131210fc05c41598316062475c8eb50db205620ddc0ff007e00d412f826304ce0a840bfc18903163ad431e819b02f73ae40acc6d311dd03fe15a80ff006a01b40f58a2a82370c4c10f40ff807e00d407f82f900da087c1898b7281ff23044598355010a06240c588a704de0b84125878d0ede079406982b50586169c0c4818b0d0e3adc33e88ea81a7006c0e4403f857e00fa034c11b113500fe4608035010a01b40ac829d062601a401f888b01fe1e3404880d3116628ac10a82ff0149034e036818b0496034c13683a281ff00fc44588c1053a01a418e879d01fe0c0c0bf88eb113619b408dc17b11dd03fe460829d11760b7c3ca831302b201b40c483a3045203fa01fc8c1053a01a418988bb05be056401a808500da062c0be803f14560e8c459826d0452092c45680a503460cb414884490dd223a201fc8c1053a01a445d82df006a02140c4803f0f3e1e6c3c78fe30122034c459821501ff080445640d3872e062c125826f04e609c445388e9110a080c23586328123) (ReplayFast.packedGroup 6 0x2eea0bdc61d087a1b6a0b9cfa1107105ae16b816a82e3134426b848082db00140e785890541059e2c8820482b3132c291857e82a30d14367414f96021b5a0a5c5850bcd05161b082da826308a40fe81a8823f0a54258809082370bd45c2406383b20f745758b4f076e155c3df850d1e8206541968c5d00c6113c13c84110fae1e1c11340d380f615fc20a8150819b163c24889d30c6e120429e8847096d02d607880f70a4a054a055c639054502962cd858a811b138c326406d83ae04c40ca404780ba24fa01fc2651371000601f865d0c7a0004270831d135a1aea01fc08d015600042708409080e2d9406f803f04be10e45cb821b008e05c443c404780da01d41458c470746010e16b8b9a807f00042708409011a037c02185a115be168c2ce8589016a2d9405580a5088215942a68047016a023400084e10812010c2d085a316ca11042a6859d15ca037c56f80ab014a0b5c0e281bf007d011e15089d10199010e04680ff008e034c02140ff8072038c0d040d3811a037c36d4043811a00042708407008609844bd861c8087023406f806d000213842048b65008e034c07e83a305ae02d40be8441003e05840038c37039e010c14e82a103f222bc10a85870c722b942b686cf0bd103f61868b9281a70954146861d02f9011e00084e1016a023406f84090156029403685630aca15342a58439086e10c408d830d132e138410782d7019a0bf418182a10c72034c0028046819b1384107818901fe03f40668e7d1c6e059c24f88e6819b0624066411b811a037c036821f043a046c0e1829d056a00ca08dc21d011a087c12a80df00da21fc14e82d716e903f673d84e91d75034e18081ce816b023400084e1080e01b405a80d306e612d2069c00109c210242a2808d01be034c2c480fd05361ca418686390b0e01b420380b516ca095413082150746110400f84b3039e15b40fc86cf16a217a2066c4e91c92033470140ff83123a147288e0b019b055c06640fd811a037c00084e108121514069858900da101c05a803516ca02ac10f821d007209843bd84410966007c268887f01e9037e1898c1281a7023407e80df05e2034a06fc08d01fa037c03683a304aa087c14a80d281fb037c036800109c2101c05a82a105ae12d41d1825506e5037e18681eb0545034e036800109c2101c05a808d05420a940f58313096a0dcc2d1801f04aa238a066c893113e19b445140b58c7e02d2046c0ab014a0004270806d0312062c4ba8eb909d2023475840b581222c144e640ab8002138403687890156033405a836b0e1600cc59040cd856a02ae18d800109c21e2414e836b0e1610242a680af02e9029605582b3046602941798ba4814b08cc05580cd0566000427080a50406102410d8b5114c90336055838f01a6033436740d3815618e41598233023e080c03340ab80da02ac7db830d06260e8c11480cd0d9e18e4160806703fe047a066c00109c2149c20340b5800213843c4831b00da0a74385821d06de00ca055c06d015608a411783a30626046c1b482bf053902ae0b6806d14ca086c1438b150745024631f8482811b18fc2904035889a2732000c035000202342008bbf00020244189830d00da02ac1d18229063a00d40608bb900cd02ae00080cd01220c74186831b006a0acc055851d0182140c2cb82331786078a055c001006a02342008bbe811b00040668091063a0c4c186831b006a01b40aa808d07460acc0f182f301fe0244189830d00da02341d1803506360c74066815500020acc0f182f5043608c462980f100260002046c0ab012200041148035063a0c3404640ab90f60002046c283050e019c0608a6480cf0b042cb81a6800303340488313063600d40c4818b011a25d40338dff02e60004055808f1d6a02d47228157112e052c3028383112102d645188db179202642dd88b6815700d4048831b063a033400081550c7e0c4c0338173011a06240c58dff12ea0c140a2818b031239140ab88a301560b3c16d82f702b102ae15088930ce219b444c889f05fa133c59489d90d110006046818903163914048830506360c7404680670312062c6ff897502ae3ae42c08001025e1d3c42c841d0d521d2478e80ab048e13da055c43301bd019e0c5818901220c740468eb9060a1604055824104ce3ad4033841d01be01dc35487b31031019e01a80910636033418e81550312062c04680ab04ce3ad401a8091011e0c340368a2b01a60c7475c83050b02037c45180670d52078c42882cf05ea415c722888d01fa3282055c0d3015610ec0a780b4815706240c5808d1d6a00d4048808f01a60c7475c83050b0202ac21a841d085e13dc0bd80151a8e198c3e18fa101be1aa20bdc21b01a602c4003806f0016311a069c091026a00d2046c091006a04d40a7809106260c34036808d04be21e406982d7037e0e8c14782e681a7053c04688790eb2117c00d825f01220c4c186806d01a60a3c1d1821b1736291c623414f8122051401a408d819a024418e8313061a0c6c01a806d011a085412a826107460b5c0a784c1003e073c61b81f903c6284c28186f50a3a17b20a7c09106260c34036808d04aa0e8c16b8261019a0c7418d8035029e140c0b5c2b503c5053e2b7851b084902360668091063a0c4c186831b006a01b404685a10c3a212c146800507460b5c0e582ff05f2)) (q (ReplayFast.packedGroup 6 0xd9e24e84a718d90d762538c5a86b7088c3954359893e1a621aacc9f049e325a1a8c05d09d20caa1a7c48716b90d3620e8570868f404c78a4345866e06d21a1c1870306002403e43379e3208d219ac7c5107a255a197cf1d03710ca62bc857d07620ca2195c30b08ed0ca61fb8942864f102c0e1432583c224a2191c03b03290c2e00187e68613000c32842fd97b60f7c60c42ef92ae0bb641e820285d70edc00187c883ff0f6462e403b84461da2012c233004a00ec0138409001615ac2be80071e420fd400c844103fe307a173c183030a0b9a01dc0250442102c03082e500750b9e2fb80f3054e121c1cd42e5830e06140e1822f07b23d04417805485c71744129400180022872170c0010fb50b76000890e85ab00043b342b1800218d2092c00102490abe000873e855b000427242ab8002219214fc0010fe10a56000890a85270004377427f8002208a13ec001108909ee00086c884f300047914277800229d213ac001184509ce00087cc84e3000430c426f8002157a129c001162d093e0008ae6849b00041be424b80021b8211ac0010ded08be00086f28453000437d422580021bfa10bc0011091080e0008f42838b000458841c180023c6a0dfc0010b0506e60008f968007000400140578002015a0d1c00113d5021e00083c48077100401d85e310e61794112403b8bc6162c1198025080225f4043840b030e06142f285dd0076015400083d9037100ee61d8ca50732061c0c1839d0716082c2dc85a7183e00ec2cd8cb704d632ac12481a308422bd45798aef126a26dc1ed86d50a2e0702043d05f004b08cc110840b030e060404384010472178c2f285dd0406045c0df802510f2071410b82258ad608a431f8154842f061c0c088790b1604542ce81a912ba0eac0f087b70e42085a0e2c00107320e4c1ce838b044a3042012c0010406045c1c9839d00c215ac1cc838b041207141148155197e18fc2c5802510ca32ca012c579030e15f40c28c1f0076166c65b83f719561b4c1ef8a9d12aa00944c041c5840608840e28235045e40c211ac1170ad615cc1148502845f018427d824b045e08d466a424b845e332a0e2c3e9038a257211ac0010b12307c3878cce845f0004110899e842f30844128c4c837f08cc04384e100c2100411c85e30bba102c2f28203022e15ac11481550c7e08cc2f1858b17b62fa42ee85e50442102c0c38181037e21e410b8bde837f00045f482210732061c0c0839d04122fac0df8bdf016e090410a829e837f000450e8f231ed21abc153848717ee199c0df42178002102c2be821717ee2fe4621893c842f0004205859d1f9e085c5fa81d30e3a064a10bc5790afa0f641fb83ab003e065c3dc837b092a1f8c23b8bf2840700041108399030e06040c18393073a0e2c10b82031822320409b8215016e08964068c3a840700041108217044a3034101880d1869080e0c38181132621e410142298ad60e2c18e8fad1f8218f423386b6844b018411081870302060c3b58137042a02dc112839907260e741c58a51120e209438f87210e321d943db89a7123a064c1d58ce9198e074c1ec8bf4844b060c0c284a9090e088c3b489b510ad088e0008704842f21cc5f34203990e2f9c34d8c808403311463481e580021d1a08ec3df0385021e11c8001081210740c08183004e04e410a82330442102c0c385e30bca1774043899310f210ec08e8bdb17ce2f8c5f7805b094e27aa08ec001073a0e64104857d0af20fdc20e856b071604742e481bf0b120d9c16d84b70542121415381e510ae3c8c3b486f9075625ac1ef805b183107961cc8393073a0e2c6558c81197e3e4c657411d873a0e64104857d0af20fdc0c08183035207940e2895d13f226a454a811d190107966598973199507160f081dd1949021e0438409083a102c0e283cb0392079410081eb189a2bac622420197ee2bac5f741eb800220320f2cc2115d630620e2c02703fe162a043c4090302009c20581870162001c0f581ff0b16021c0138181030604e40c380b10812414c16180910389021e2bc81c907321a2c2be83ff004e07fc20e81830ae6061407a8661090e124c1078495078e06a404381e507521ed43db8f1d0e420ed44128c44839315ac2be859b0b3211020e2c1ff0b16270c182840b0af20e640c1857d0ae60e740c2849301ea0a9c14a8ff7039206fc1ff868d042e10cc10081a9040607140f28caf03ae331a10bc001138610741cc8393073a0e2c100820319da331c525872f18d9080e1018c5f18ca250463c848913e5080e00086f30e2e080c1028c8117ce30344d38c92840b00044e442038002300c4068c2e840330d462b8c311892313462084e912b107fe2bc81830ae6061431c82990c7e2ab20f5c31d004d06fe2bc83990afa06fa0d1c1870302068a0f2c57907321a340c3818117be2fdc5ff867d15b907160c381810306061454b896f13f226a454d8a99125229a4374827f05de145c19b845706b60dfc06285310a722ac42008a908387000449e41bf8b360fdc2e641bb80023da20dcc061127906a66218bf707be336a0d1ca3f034624cc04c89168347061c0c0872683431384182802682db04644198854808b07b4159816d008a06aa0cdc545096506661f085b7169a0ee20c5c2bf03c50626478805482ff073c14181d082fb007c12d81cd0522) (ReplayFast.packedGroup 6 0x301c4c9815f183100260588213022e013420384e1080a040431f815d030e060c04087a500f600240f281ff000a08840308279045e0a9c7a082a3032608540e9893117be23fc48e8c4d188207240e642138162061c0c1887312c63032058c8730161084624f832a816308445f88a0f016104062b5857312f102c61088405083a084c4c982d50f9202c466183b707be05a45f540b1880a107408082af0eea06dc157877505aa1f24108810112a6061c0c080b1002a01344c9824717de1e5c0eb8caa8203016c02682290e9608444c9815d080e13840978101034633941718cde842701346438407080a018420e82230eea0b4c4c98c8b030e060478a8241016200544b58c5c842305741088c9f080e101427082130866092c64b42138ad615cc20385030c7e10142be844104261684130858b043616842eb89e70c39084e108856b0ae6101c28184050c7e321c3cb805f138615f42b584411902088c3578c1f19250846026815d080e1014270841d03ca084462282d50f92091a108c04d03ca315c219824b18a107fe61d8be913260ca465541df801603ca0aec3050f2e009c0ae812702760b3c1538061080a087410f82210482077c11187690eea215c78a8ca483bf06040c18137043e090420e804d030e21e413081df00ae0d520efcc57049e31420afc4a7034504ae0ab812b04510576013856b0302060c2b981370a0501f6250832a809b013463c859302be30c40ef858b132631a403e840b080a10740ae81870302061400187c9076e0f641ee83df18e22f8c2ce801500aa319405881ef83a609041a2415f80fa102c202841d02ba013463c856b0afa02140af8c69088207bc31b8367034507be634804d18f2164c0ae839907260e741c5858b183e168454f8c6507ba31720afc08500fa102c0d9840502be077e026863918f1057e0268c790b2604542c581c9077e08420aec061083e01f60c081830366302c03e806100b604e462d407d8366302c0af8c3100fa07ac5f182e502b901f611081df18be013463c859700fa07ba0efc1df18ea013463c81ff18ca088c35789d918e107fe1108b9483df013463c82c10359077e0af8c3103be09041248c65043608840d98c0b03d62f8c17281ee83bf06cc605815f1862077c63482291f6207fc5f180bd013e1074109859b009a269463c42138af215f45fc83ff0423082c1be41ff830e061400c807d0286013a0efc399030e0e4c1ce838b030a1084111800304521dd43e48fb1076e027c1ec80bd17c601540e981b518ca07ec3888a9e82bf061c0c08879132631a403e8c65030e06140af801512fa07fc027415f98ca013463c818703022f8c0af841d016e09041a281d3130625020afc3df18b901f60c38181000a01f4618836b10f202c4059897118fa3194120841d18ea301440f807680fb01f40058be280fb06cc60580bd004602141cc818707260e741c5807d02be31a42d1859b0b3e319454f821118ea09ac12481dd1249057e0d98c0b017a0e641c9839d071607ac11a82210e4a086c120809f084231d42d0859918ca2a7c0ee834480fb06cc60580bd0046013463c807d18d207ac11a82210e4a086c120809f084231d41308c65068a074c033894080fb06cc60580bd000a070c0f5823507b2088439283d30436107426d407b830e060c03e4009801201ec1a1414387b2070a026c04d0366302a026c04d1862050c153887318b6016c3cb8c5f02be10ec63a818703020dac43c8c7d18ca1744156415f830e06044be80b701662f8c120801b00da3192026c15f009a107402c8ae30375057e0af848918d9057e2438143054e060c0c280f30026002c31f8be318be01641bc822f0ed21c5c0ca89a7128231c47e7859d18c90136026805902860a9c3cb815f04523ec4349415f98be01641108278809b060c0c280bd17c6002c079815f0286121c05e8be300160a9c0c381850032013402781d307b21c040ae415f817a2f8c005808502be1e5c1108143073a0e2c003821d04361bb414c826b183e0fd20afcc690286121c05e8085054e15ac2be81df02be102c3cb8c5f10ae18fc3b486f9075a0f746388c1f0849077e32085790ae6124a0afcbe300160b9c0aec79718bd050e0a180130bed050e1d483831816102c1cd8c310c8215e41cc818703060e4c2b9839d0716061462f80f50926050c2fb800b163a2f8c36780bd0bde163454f821308c20dec19241438752102c1c18c0b0af215cc32081850306317c07a84930ce6316c206840f073630c42d68bcd030e05dc1108407080a107423c85f700162f8c05e815d02be050c48188f912120aa425f89f10915050e02c817704f20aa40a1415d817a01640c38181030a027447d87231e823ca40c9802b0759050e0a1805902ba057c16a822f0f7a3d041d6819307ce077c3b043a9873630c42d68383181601640dd439b8b5a061c0c085f7000a002c0598be3083a264c32d8c6880fb01f403dc02500f507fe20e81fe8707003c2fb437f86d60e741c58fad092e18f418e837f07320e2c3ec437f9f823eb432e831d0c7a098415285e10e810df60c3818500aa0e641c9839d07162f8c6328a9f181630c41bd81dd017a24a21bdc39907260e741c58be307d22a7a105c399030e0e740c2821104160064006804e86df088c357436b830e060443c839907160b6c31e831d0549))) (q (q (ReplayFast.packedGroup 6 0x1056292849288230b0c044440f82ae10364ab81070e762102166c3dd059906860d0800687f70f7450b43f7955e0eea022c2d700890f6e31e83da85530ad415443f58ba206fa19ec33d026602fa1f3c53f08b2050a1f2c5911fa106b61b081ad03560bcc0c0430b861611ca1edc31d05570a8c15582a485e32b1c4b08b5115e102a605485d885570bc4155821e8797121c329861a87930f241ee8a188793217474a42138b0e123c109413982720d9409e414d801e05342d48f2d06ca04e21e2c3e903c2065459d85b6877f125454283ac876b07640ca43a99f221be41d1c9a1076d0e761ee839c81bb253c06e87750c8e27a21cec3e91abd029e00280a6806b161c27e803509090e6e32687eb03890406080848481e72b640794399898603ca01ac58709fa00d424140a7829a029a1c9c55317450e2e27d84828707083c01a809086ff0a8c512803286fb0a44179810e86db0bfc1044315862a1af41b682a486f70a1406b437186e21b6a19fc33f021d0dce180810e86d718dc2bb409b88ca026a1b4c5930ccd0d9e71f82d31d1908ae19c8363021d0596130821f0b4208ac1b0816486bb18b430d4355800a06541d682a710ed0d0e1978a168667016c3cc43298b3216344b6432589b2116c0a142fd9dd6078475a42e78d023522172ce53093a3952166c32f076d047e27f9019023e201a160cb410a0e0c6c38582b5055708741b4803283d314fc0f441978b46065c5b7853f02850aa618d821f00662c8214ccf151f2a041a0fbc5d10f8d07ce0f981f7021d09f61c782f9016909e67c281b4847f0a941508fd90672043a11dc1dd18010026004887e807f002401f41598012056201ac0090069084e004860e841700244e7420180122e020fdc009099107c600484ae83d7002420a41df801216fa067c009019d06ce0048b2c8353002411d41a180120b32029c00900a506760048a2a830f00240f8418580122dca0c1c009177106060048b7082ef00245e2416780120dca0b2c009156500ce0048032829300243d14143801215fa087c00907450406004858507ae14fc5b784810c56143a069c2cf092a255a04dc075188d01ee1d7806b9e520712030c0d70e8a2cba026c0030f920ed2013c0030d3100961978656801321cc013804d0b363f3c31f8027009a166c4d28009031a0404026858d004e166c2bc856b07320e7434484b30b9614240b082088013040402680270b36264c00480250af20e641ce838b00d60184344823f125a1bf2030c06b001201842058cbb195e12240dd406b804e0134032c59b134901360328027132601ac626804d00f6002c1ec809a80f70024205827c809b01840268065004e264c0358c4d0012106c61082291f62055c2bc8187030215f40c283ff17ee02f448b88fb013a00ac20e890d1696082a035c06b00f5026e0c381850ffd01ee004840b00c206ec2438b5e80d70134032800908160184155841b004e264c0c1818500162f6c5ef82290376055c03d8fb1090e004c07a8be9054e026c13c4065804e061c0c2806517ce0064080894480cb01840268027132630d4004841b181a08a47d88721179e102c0bb8183030a0aac0f580bd192601ac2cd8333038606ec1ec83e507ce121c28881491f521eb40798165000a204c04e40278f2e0194013806101a632aa080c0610012102c0a140d38012106c2058187030a034c0e981011986070c0eb8b6917dd034e60c80d302030024012856b030e06042be821d043621e413083050402110458440d3809a330c15782d30ad10196004804d004e0184012840b0af215ac0c38181030a034c00182350f7a3c64080810f096e059c0ce83d900aa074c0fd800b009e00542538a8d194a3104172815700f6019448c419d833a00220b3c00d02cd043e030802701a606a42bc80030f7a0024205856b096e06841ef83db075e121c02680030f92091c25382351e321cd442087e716ba26945f9859d033e2fac0878252835315e402680610012102c2b581bb090e12dc0d083df17fe1f4c5ae8bf28203002420d840b02020bf40e1410180061ef400580090816060c0c283af090e03ca069c0090816070c004840b030606140d481bb090e077a013c0610012102c6458027192602b61ee81c2804f00240138c8b00c2102c0c3818508121384056897d06ba040406981fb02860152069c009004a0e741c5863f183e1bf2056c06112d60682013c56b030e06042be8027088221e406940278b1a00242008027004a15cc60f862d13b202b42f440d3991601342bc856b07320e2c21d836b0425018602685790ad60e640c381810716018406981b31386264c2048c8b08760dac43c8213992e327c36e84b705b60d74369870881a7016c0308009004a15e42b5857d01a6270c1b589710812086c6178c2503ff10740e4c241049d034e00780d283430c9c004415d8c7e1244161866680f70134112874d00f5040600187e707160e4c1cc839d1496060c0c284710f26121c0808c9a8253016c1954101858603d2004c009109a01342b5857d080e10141b584e100c213ec20e8101189218f418e837f1f5a0a942208c4504820984167849f163e3102080c04d07320e4c1ce838b0102292c1bf8211191502c624f81a2810307944b2805680f7055c09481a10255002600480b104260134202841d080e0184270815d03ca) (ReplayFast.packedGroup 6 0x1eb41228102857b0af40718d7e85fb161c11f82a1002e0a9c17e8d0a83330b3c11f40c780aa038c1bd408183c20662031c0c700c602042c98dc11b720f743dd8d8c855b104c20240c78102018c0ec80c70b26372c1568dc5036e12242c387750eda1f942d782a705460be418e8d9f181e3732156c2ad07410d6e186833995ae043a156c1d90b0e1db43b98f191e821fa441e8193032a088415382a30b26372c2c385850cfa255c2d986750372125431286d10be62d742428dc9091a0c5430d83e70bd9031e031808107421db43f48f410eea1be47c381d90b260f740ca83ad0b6a16dc37486471852031a040c7430b1a371c19c835b03e2376c04082ad0ba208446eb40819b0602046c9435b813e042424487548673163404f83390eae042219cc58d04ce360c2c381f10706376c27082ab04220c141258dd680c7018c3a1858d05a6364a031c2cf00c636e42c382a1054a0ce418e8dc307ba0a9c1d48769037e215c2e882211b7e086c15a803e80c70b3c0ec837d06b61d8c3da8193149e29ac031437d8b0e0a9415082f9063a0a9c6cf8dcd032a3d040e285d11b9208446bf805d06450d6e3f683dd0cde16da108c43b042108f62c2823c869b202440d8956818f1ef43e483dd076e0ee452783ad0a661114063850d09761f3a19fc0351b4e007c080849b1b2e125413f8d86857b017401a8d9e839f06543b187ed144d04ae2c3858503a607840e78005002e006c6818d0d057a3404241814109c204ac01a8d04861f2bdc6d6423d81ee03c411e841484b7076416986c4827b164c68940e9863e201c28080e90279073624e817d837e1f940cf417b8b0a043c0be825b039a0df40bd426780ba099a15dc2bb061d0cc624e8698810300d46d1805d0662121c0dd840b080a101c20e84e101010cc62c384830902138424a81e504fe0c1443542138426099e17c8da2842716144018d8300ba09d411187750ed2027c10089bf0212084c00c801f1a1e14d46de421383e2376c0ef83f51bad08462c282670436175c30f42018b0e16142c68aa71b6106c66de80e31b0504262c68dce8207193432583310d8d02ee1ef82ea813f0be404f80bb15ee1c0a05dc09f06fe1eac04f835b067e1ef43e487ef0b0e08041d183d90ea602ec20e840909c2079418282aa817708bc7a080bb0a5e015a05dc2350e4a089439b81d302ae015c04e81b10176040c08480548403027c82f87d4813f0d6c275850f0faa08d439282130fa2027c381811d0816101c27082110ea5027e071885b06b6007c1008167083a0904523809f017a1ec2109c35b067e1ef43e4834d0e06007c3158212869b161c1ef811d075a102c2438405069a1202287c4eb0fde0d6c27fc22f046a3d0478c853489ef1da43ba853486b70cfc3de87c90b0a0be43d5805d00b6216c3d88803071a1c0c27583df075629ac331433f8fde3d847c3833f0faa0d6c29a84ea86b70d6c1bfc16910b50cfe1ad885b12b6417c275833f001e1ec21adc37f06b62c82275c5930b1a35c21bfc2750f550d6e001805904721ec219fc0031f0e3d843f7805910b6038c29a87d485f3161c2ac837e85331284400423f8b0e16140e8c1d10541034e2c2801f02fe034c08041f386c60cfa03ac07513dd041e17982f903c503762c382a70a6e037205bc4871ebd026e02e8378813316345364097995a2fc421d8c1504ce04d410d809b016d02560f98aec8127024c14c8107167a1cdc04b82248127024c3e483bb013202541ad40939f0e30140498f1482ff007c0bf8587047e30dc15044e58842091a271c2d7021d13765b28407082e050a21cc4390285103e250840e89b710dc0a144d789ae136c565864915a1136e32386451599135e5618ac10c862afa1cacf19102a0e5226acf610d59133e20e8176807310243ac813500710af615e80f884270404256858502ee084c21584c989da050a261c59f13551306330866709aa2b6a25fc67d14de255a0e8c1d10549053e0a783068963146411e819685930b24386424387ba090c54483b885fb07840ca412b80ba04aa0c6c18d05f912be2c486b08947174435241658b9e05920cbc01f032d05f62d0817c871718ec1c544978b3224b2098c00d02610f9e28d83e6862b147430a428f8b3a2e32142c63d062a1ad2015cf1d00560ee2082c4cf028500ae78c8735020a00ac0db4053850a2c54135404f80a6013a13ccec104f23ada029c14309a2035c06a828f00a50b9617284a1094e3b6205cc0150171122e099877a88f3146c29e814288e310ac0a1432f8ba20cbc1dd4399927606fa1bfc31b0e160dfc10e42bd8732120215bc2b7057a043a21fc2c301560dac24881bd01ea154c21f851f15a511ae27d840288cf1be43f287f884f7363402c8de283fb0f7413d86c1037d06a608781a903fa0692232c5950021118618d829c87ef007c2d181cc86ab0fdc03b410b894e0b4c08540318e2e3d04794803102120d52059c5c70165117600a88d288b70cbc061430389ba0c0c34544599d660f7475742fd88b20bf46ac445983ae07646b74455949e128c1e1444f83b21b12224c059034504ee0f181d10275110e279838286bb16641ae41018b0e04020e8c17f03a230dc115443f88f204cc07a443d8b0a1624332442587ba0efc1e1419b87aa066c1e940af8a9a02bc30440a7814e1012054c45f0151)) (q (ReplayFast.packedGroup 6 0x28c2ee8b208147054c219859f0c3e028c09e8370842713cc2644201882e08020bfc21308661dac578817f0b3e102420284f309da104c0a1847b01e5084e219859f157a1024202844d09e60806209814283b70b4c0ed891283f70b4c54681db943619e20eac06b0755054e2198af102a5065e0ee85b48313122428541538b3e10cc0a9819703aa1c4c0bf8189081213bc07941d585f611f20ccc4891b69065e00c81de82a705fc0a98189200e03e20c4c59f086606220a9c17f0866167c0a98189957a07c422684c3092505fe00281de82a710cc38980f701f211ec0fd815318a614a4201417b88661634583835d0c5a04f41b884af1f6504f62198541081104ce73184891cb9035e06b845d01b504ae1448372823309d434c41018b0e21f2019c25704c600cc115821c808301041ba40fb80ba35f206ec5850c3a187c2a586da81a70764134406384aa0c34087405180c6161c2c28aa700a236bc07d80d31b5a127c6c540d380c616142c38aa70402040406983d907d20f5400c8d0681a704ac06981bf0fca04ca069c06301ba16142c38aa700a236bc244820102661f740698f2900320464683413380c603742c28587154e01446d7848905f2366c60783db1b6d034e3ee87eb01a504ae03185850b0e2a9c0288daf01ba122427084750fba3ca446e4101892a03ee03180dd0b0a161c55380511b5e20243ee87eb00c6080406e85850b0e2a9c0288daf14820a9c15082cf0699034e03180dd0b0a161c55380511b5e034c6db85d103be36ca069c587063a0a8c35d82a70d7e193a028c0630b0a161c553805101a636aa071c01f0961034e069848700c6362c06e820101c60be46bd8d9b00ba055c1388d07002e08fc167840d092a129c0808dac81a7018c6c580dd0b2608042c685870b0a120424184950d0a03ec6d6817f01a60b3c41f873901c60be46bd875f1b3503ee29e84950cfa161c1d883dd078612dc3e28171099a20f44bf895701f60b3c52281350549014603185850b0e2a9c6c580630b0a161c55380dd04020144243823b1a0e0c3c081c2d3094e0cd41e1405185a6018c06e82010b0e120424184950a7a07544ab81d303ba20fc6838f91078636b4255805081d3107420140dd80c6164c2c38585154e36d2063c0a10329018e2c980c700c603a40f080dd15ee344a06ec0c701d207640f080dd00c6161457b8d090cfa007c0bf8d03059e1284233883f0ced03a60318af701ba018c08180e90b2637046cb8a8d0eea049417c8da681d3164c2c38585003e05fc16c8d97059e0b5c25080e31b0e09fc6d3800701d20aec0bd82968207037424480c700c616146008d03094211cc12287df03321fb482b801f02fe0b3c25f40dd8206031c03188630cfa037457b8d0d07d207842db880f0df2107c1d540dd8b26161406e8dbb003e05fc167812b07aa066c1e9849509a2255c41a8f410266343409e81d3031104f60ca82a7001608f2099c7e91e820fa40f084e7180104ae09e89b301ba36ec2c2817f05ae007c33e85a70b0e12c40958d0d07fe3efc1e2856d054e0a8c07a813315a504ae2c2801f07ae14fc25883d902fe0b5c16c85a70b0e0fc40a18afb07ce147409581d307ee2d442f6800905020a8c19d810e825716dc4088f61032a0a9c00580f881bb19f42c9858503b2037468680191b220b4c0ed83a1092a1db41ea83d71e821fa41ec83f107ce04aa06ec3e901ba0f1209ec5750ace15bc2c28d9109662dbc0cb80191b76343432c82d30d8a0fa406e40518992161400c80508207018c081821302790a5e6ef82b11bb904f62c38483095a12ac276813c80a30fb41e9845f00a109a60e282171e82099e7c38195036e0a9c16781e2831306241fb421380c62bdc2438103092a164c063821303b209146cb8d1313622a32122c0c703b608ec68142138206018c14b8487095a12ac2c98585042637040bf82cf067d084e06380630332007c069883f0df2161c2c283ad07b2123c23883d28207040c03141998c263422081c587090a2d7428c84f3020604f60a1810988560ab2081c48d16b9032624484a10615031e2c6821300c7031c031810910c2027c244858d07790206064885e80c7031c03180811b8a164c6e58d8f0cfa12242508a8f0fbe1f7482b8f410cee0b3c17e4081818e018c2c983dd0206048c6c8867d07ba170c25380c301021f14686883d002e066433b410387ba374c24e84531b2d031e03185870b0a164c081809f1b960f746cb84a7048a11542aa8769101e102c2438481090614f425b857502e2133409581d303c204f40638aec8257161c0ca81930b6a0a9c110862505460c542f641038b1a018c081812b1b2509162c38f910df20efc1dc412b9b1e0f740958f910df20ee40ddc3ad036312541a7412b87ba19f42c2880f107e06fc2db85b103c218946818017047e0b3c4ab8675092a1b442f98b5d07963652081c58d00c606bc2c281031b8e129c095823f059e06c442780030346089442082f9083a1cdc33c8da30da217fc3968dd71b0609a431141b184ce06c2095c0170036343c6c183df04ce0c22081c46d00c619f408184a707ba0f0c2aa87bf0f8a121c3f4883d0b6e255c167812a820719f40318c1b182e0af4427800304462104117876905fa0b3c4ab8675092a129424c8b5d090e06ec79487eb0c960eb4289869107c6) (q (ReplayFast.packedGroup 6 0x804202419d82d208bc173819c802b00540fe8e7f1d9a0d16702842104920d1472543d79c16042c728415b8842056a1a2c23f07060c1427086ea85f7108412482fa802b00541a28d4d078f0f7c0ce43458c7e090e0dc81bf059a3c7437c841d15c6090a0cbc1dd07c2301462e8345102217f40cb422f87c206720ddceaf08b206761d481be832308bc1848f290375013e0ce821e8033002c00c80b30a120fcc0c88545033615d402743b781ee105407840e58b2a03921c5c0b307163ac2027c4d10ada013a1cdc4e904950c662448496843300fc18c821887170ddc76341159b62077468340b787b202da022c04502290b6616982b0816f085c7c382d3151a0e6c1db40b3816e007421a876b0165077e583837106b902ce20280e115e2104c2798213016612ac4a8415980b6094a093c05904a502de1a580b6822b0b6409340b7816e0ec408a847107b6382c097c23f078e0e0a08ac0b7014618fc08a8159047e0e0c182831309c2126c125812f03be38aa0acc0b702b2028c08a863f047e0c4c6f7812f03be38ba152c05b1b1104be16981af097e096a08ac0b702b20454051823f07060e2c18284e10496384a08ac38b1c2d02de2358499016e0f5c05181151c9a02dc24c863f049207dc12782cf083a0a941e38408822b0454740805d07c6055c24a8223044a083c3ba874d09c2244c4b2812e822b174408a449988d60f5c05b83db01463b547428e5102770174256411585a609243698f4b03b61dc424a8fa1041e138435480e3860a08fa05bc3d701c607c475c80a31d6a0fd437c81151cf213f433980b7012104561eb81f101c63ae405184b31d69038e1eb81f1014618fc2d1801f01c6074408a8495059e126415885a31d0204ec726449989323a121ebc63f03be0e2c0ac80a30c7e08fc1608383060a0c4c27084bb049613141eb82c1098a079416984c31d45131672b81e51d1912ee1c184e1047e0c4c182863f0582028c25d84c51ce239d41e08e42898b0b0425d81e505a63a9c261c44f097f268c15382210542086c16d839704d512ee72d81e51d2111ae27e8382878f0c14270824a8717007c31f85a303a20b5c11f806302cd05665cc8159078e0e2c23543e98492270213ec5a3000a09f40bb43d79cda0f5c71f41ff8b4607860b381ff02ed045601a8114806307841f4803084fb059c20e827c896f0b4c0fb408782ae021a259c5d1096309d410b41a184fe209c02b400d801a0682257c06b075903b631f80ec895b0b4c0f144a590de06fa15cc94f1c09049e1a9810f05720c3409344698b460e2217fc63f0b26104416186de84fb090402b413b803e038c09d8495059e09fa0fac2f303e9097617f827c82b3028c0ac406384ba018a020c469008107a629e81e882bb164c0ae449b849637aa076c4f50636141c5a080ed108604da24cce0b04fe394224bc0030ff50cde19b8912891f1aac5464485983e349223ec30509c2079223dc56d033504ae194812b092d0c860eb886c863f17fc30181da81df14040778712827f016421540ef8c7a0c7c077854b0d7903be19080ef0c1204fa23ac059000502b61ee80ad08e729ac17544719c02028c703446f9b5a028c6d9446780b601746bd443987ba10e4056445f837e11763f28f91093a158222ac3df0751114e03e8e46889b166c401444585aa26fa21cca6b18b90c2e16984a7061510ce3178440883f107c203412d890e11bc096442d80b610ae0018330883f138420e8f72881b0f7c1d484f68807016c02e8d8287ff129c1f143f780a6086a1f8c003137d0fb60b48d60878301741e043e780ba078a1c5cb99095a12ac10041b7866e06da142c05b06dd05662628b99095a13ec1c5828502b2177c215846a87c70b4c13f43d780ba0dba1e9c3d31d1a168c74b43d59d16168475143d38b42167c7434077849201da1adc34f06b6049a146c62f0295037614680dc87a3005c69543cb893a0caa1e2c1f3077f18b42f443bd8cfa07842db4081810220a21dcc41d07b20cd21dbc80b03710e8e24a82cf05610e861fe81630ab2043a0c7c2a7031e2d6a1cdc1d3131d0dce10b8f6103ae031c1b943898c72039a1bfcdf51a760e346cf437d85a6261a1bdc1d9130d0dd60e9832886e7075c4c342bb88160aea1b2c49d106d0d6e019821e869f033c189835a869b20f419a434b802606821a4c3df024506b62ca801303590cfe31f8c1e86770f7c41b83470f8a3c7441e896703710336161800b019906b615f81ac83c70cdc7a541ad83c606b409340a58b1e029219ac49706ba19ec3fe431d907a21a20fac10f03ea0b6a082c53d02090c3e169809286173e140db42fd8906132c24242fb87c23df450842bd89120e6a15dc6250bd502fe1a580be852f17bc14b85ec855b10b426d42978b1a2d42144c599126d0a06217843884e317ac2f383490181038e31f80e284d3134c2668b5c84c71014203842d0425095e2468212848b00741e8423f8c7e0aaa0c0c1811ba1060e13081ca8303389405e8d6a820f18fc1558107061a0c4c0c08182847b2f4c36d412d825a03e2059c0b301b62aa41c48a7083bf166c7e7417f86ca087a0bdcba90a360382071c5a30902038c242415389fa082a09ec0590655028e2198409086610140ef80190b3e05ec20980a30aca14f41ff83ce814710cc202851b02fe054c2818433080a) (ReplayFast.packedGroup 6 0x16342f5809908650d6e1f083bc86ab12f46c4404d87be0474535804c868f174425e8900868b12f449c43439bee016c6c0433b89fa06f219cc21f0b522f8427c8608825b0174114874b09d2076c096832a86670164427432f8b46007c0f042f185e2164c0ac431980ba0c6218ec275137d0bb602c805d1b3d0a2e02c87ca80d701ac5d6403b807620a213ec2ed0cf1097e02d81e987be11cc08e40bb883a02ea0edc2750851072613e800683470b3c0fb41738b120b02072c31b055616244014009803e168c0b380df164205dc12a8009015e11845c884e280e30b847604039803a10d407081e902a900ae01580e51c0e00e431f8383047e0b04270830500e23a02072c0390c7e0e0c11f84ed09e60b04186822f03760d6a015c3db0056039207fc58d017318bc2f3402b807208fc182838309c213f407f802b02e6016c11f8305070613841258e511d7236dc25382d3071a35441ef8505068d00ae01c838309c208fc18281350496394475c84a705a6068c11a841d1e3200ac4898d51048202e20b9ce371cf23a1425382d3120a05cc65040ff8036039601c8383047e13f4270830501ca092c70581e51ca103961258e8481b70f7c1d483f480e307947264039807201c475a8ec707b63b5424e8699180a0e7c769863905823a040cf805d05aa1f7c7038db31e3a0e341b28d4e80e300e4763801b1c0e127434c83b10006016425e8db280df09d4198404383921c2a01cc0391c920f6c76583b1096a129c197803907b63b2c02184a70da6107421084050812380c0aa801b0a823ac40ed82410bfa086c2ee8bb28087129c36982c10e161624120835503b6108475880ff1c0500e601c808507b60ec422f85d11ca20f5c18e403980720f6c70585d1093a0b84704863905560b041828df109d21bc201cc01b07b6010c01c85d11ca23ae424f82d3067605a44a64039883a0f6c1d88015093a01c41708487007218e44d282ab06260b0c208843d00d30bdc16d404380360f6c202840908161384021863917a200e2021c3db05560c14021868307be05a43788d5080871bc472840399c9e3b5c0728eb68037037c00d895b04be00e410d870b172e01a4217828b00de036c021810e863b3ae425e80b11b6d0bfe0df84890b7a0a5217dc4670666366a029c23908362b1c029807e81cb0b4c22e883f01c90b6625382d885df18e416042b7870a0e441358b96852f37fc02c8daa81d30ebc1dd840b01d109ce15b808884af16744d240b18842016405840e5893a328203bc42100ed005600a80e51d5e0f6c76185d11d7e077475d82571cf60f6c76184e91d7a09cc760859305e236b402d845284e7122411d8d4902d2391c70082d3081d095e0ee8ebb025f0b04385863904823b04244850b1c8d040e18d8a7281cb0054097810303ba3ac422c82571d6e039431c82f1058236ac73c805b04e6391212bc5c31c89040e081801482b306c4539410387b604bc0ee81031da23b2c0ac863908220b0c16783dd0b2612741fd88530f8a121c18e415987b63b2c76883811dad040e09781dd020618e4160859305e2056412b8db1009239fa12bc5930c720b0415583dd08220b0c24e8313061a130442981970d9a121c17a839282b3164c178863905820562024c05b0091056614b8e7c820704bc0ee81590b0e0be415581b100a2040c7628ecf088a39fa0acc2f102063b147678db1069235340b48e051c96048602c80c88207040c12b83dd02b20664090410382060f740918e83093a1c2c1208265068e0aa4173c2cf08c1040e76481031c910a5e762825782b236ba0eec46b047e0c341c184ed09e6056c1898197037718fc0b8848d056a0e4a0cbc03f0671056e1008262825f04bc75a85d107b63ae2097c3db02b604bc31c859305820bc40dd85d1032e3a120ddce8102b236ca097c3db025e056e76685d11da104be1ed812f02b617440818e5082b7040c726412f9da6174476b4015802a04bc757815b1d763af410182170fc63e1c0dd848709123b0452f841106c20b3c4a78d4905920b6a0ddca8f1c8d056e31f815b09220bfc0b8843e82b73af4757846b1cf6085c7608e4705a60b541778dad092a15ec107825716b904be00a815b025e009472541b195e2106c5638aff0472067618a8296809313a41e54025837e1f9424f80490049056e0fe8ec502b638140bec169012d056e2358e7f037e1d3c11f8383060a13840238e4a802b00540ad819d1d7a0f6c7688e7f1c96127c0be419d82b606ec00a81fd07b63b0c73d84e9033a352414a883b1d821d2c31c899905563c841828e47008e38020cece7b03ba06fc3d382af04822b1c6d6419782b236da0adc1bb002a0f6c0ad8ebd1d9a3b4438582c1093a090431c83551d9e10841a48e0502d235320c8c2cf0821056e09782171f0e1c2c12089131c8d04be1ee8342802b00542358ebb03fa3b1200ac0151d763afc1ed812f1d8500560dd80151d8a3b1c73e83dd0322380c02e815b1c91064676283dd1cfa05a46a581591b5e0ea43ba85051421005600a81ba82b3016c21c4015802a05640cb8e071d02017476683dd0321065e0cb83451cfd065e82a83db032e382c17d8d50832f06740cb8de105f634b20cecd371be207741f441978e66346c0cb8a4708cd056600a819d1cfe06c41ef8d4d130a05646d841b1873206c4257422f8502))))) (q (q (q (ReplayFast.packedGroup 6 0x52004c017003e002470180b300c63802004c017003e0134021804d003e005c0d780291d7600242f8838a8053013400b80b3005239ec01dc38308fa08fa014c0b3002e00a475f863f023e2d0401d83a31d85013600b801f009a3924031c0290055013600b802b0052005c015801f094e105473e805d061209fc1ef83dd059e352c3068ec4808739240598e46803f11b400485c1002e007c2368009008637c46f084a11c1613a40cf87df1e3a415c0268f730186154420e83d9066a3812026c01f002e11b400483771c01010e23684150011007e2368009002e013400f849d082a046471b401f80120f5c026801f0012168420a82610086037c10d81cb0292022400b806f07c5013600b80090146007c76180a310620d4420a8e7a803f1704004c009002e381c0158e01002e0f6c1978e0a8013005c01580091d76007c73d801700563afc0778ec30ba20c6c4188a5f00e1007e00b83db0342391a004c009002e007c7408e4d1d8e017425080c904fe0644769401f803e005c52382fb07b6018c31c80810392013473e4081865e3942026c1c901923a0a014c1f1005100ee5ae80ed041d005e00b823f01be0c344ca816b021d00a62d081070086060a00bc0170076028c014804d1c3100a600b803b005201362e085a101be09845ca85cf012a088402181cb03a606140c981f90ed23d8422a86b91ad1010e130821f0b9e037c16b829b021e03747e340298146168406f8261082a2e542e7821f012a39747498221060a357c02e815703ca026c11484e10ed23ec4204840703261074205809d0052070a01dc017007638940218e1907b6379c2538e290ba20ac41cc826f059e183471140438b46007c0b3817707b6090420e824f1c5100ee021803b002e0f6c73484211cd6174412783c7059a0904698828f1ccd010e01d80171cd2010c0048e5c8087005c01d83db008639ac197825300ba3a4a021c5d11cd500ee00b803b07b6010c06f81610e1613e412a86091722043c16b82a908c1010e25380431d3e017413a827f009a1ae41678d6b0c1a3c22021c4e50f923e4413a83f51d4100ee00b83db00763be400481c91d3d00ee01d8efd01be174410b8f6104ea3a4c0b0870b164213e412a860904422e440cd403b803e00ec02e800900863a8201dc5a3001200ea021c3f5044601740ff8e92807700ec1718efc8077007c0e481e11d41005e021803b002e020404f834907ae345a04fc5a1071237b2040c49f073e027a00bc03b0086036c00b834902ca105418e83d0802f16840b28415172a005c110849d00de390469589a5010238f206dc03b093e0e7c01d8043013f2e541108261043e1a8c2d083311ec2027c0c98fc703a60a6c0e5403b87b6010c051803b1c42028c2d080df04c210545ca85cf1bca37d411084a109d2067c03e87dd00b63d046bf819307fa074c20c810e80770f6c02180db014616840b28415172a399471d8017044201740ed8d2f007604cc4d28e5e81b7068405185a101be09840b28415172a173c00b82211a76036c17683fd021e0b5c0e5827303a607e474c83c90cfd036e064803b1d32269474a404387b6010c0e880db093a07340ba8dfa839b38cc1d881cd068e07a482f8d2481b70a6418c82571bfa036c82f8d18863337bc2e881cc85330ec424f802502ea1a6449185d105aa0d520e8c3db008601bc0e88257893a05d20e8c3b10662117c0018059068905d606f870b1642058412a822109c213e423b81750fba2e447a0819b821e215c16b82a708c105863858789015e1022021c161033638741ed8e2103a20c6402141d18ba212841f982e11c36095c70f419b87b6066c6f5801f0b4607846f7419b803e168c25081d11c66002403181771bf618e421884e91c622f440cd887083a311a4250801f0b4605dc0f084311c6a122414c8c090337102c1ec847b087105861ed81610336074473083198c72399416082ab1c760c141cd41d187b605840cd8e610087399409983f50ba2282c3f2840b181e101471d841d0085058623483db0336074418c848908520ce437c87e511ba0ebc1ec840b02c212542ad87928853002471f433987ea00247214319885210ca0e8c01f0b460c64739801f0b46078473b41c9803e07220cdc1a10336074402c842f1d2e372418d8338885f1284217829305c213842048b65088215343c48e9b1d320644158442f8ba212f46e641d18192074474b82ef1e05074611183f51d360bbc783419b834210bc02c81d1033611a4219419b803e168c25084890532302420583d902c22d2c0cd85450ada10e6004897883a311a421c40638b46007c0e882d702ce018c15544398942002421482e102b224e2214c01f0b460784214442f803e168c064842f086618e40e882cf087208d482b807d0942257c129443980123aaa219c0091d5110be11183f508d210a60048eac8343128402e827f0656032416784e9034210962088f068343168c00f84cf03411056130870a87731f2442083b8881f0e246b843f389421744149824d09d219f46fa82ef1c3d0fae1c48f06864f090411089da85d70bac20e832708090f8e69b86691d050f863de87c908490f5e00b8164804f127c01343cb87be0ef624e8a170f7e1f1479487e30d410ee624e8aa10772285a08ec40b02390e6669080db1c510e4623a89be870b269c1f5882886cb) (ReplayFast.packedGroup 6 0x36f405ac49d0279027624e862880f316642d085f1080e1024205841d086e185c10d807915d636f424e844880f3102420e8407081601e4575813907a901ce01b85990b4205f40378e110d46378a01ec589024d00de2d0859f1db2166477183dd02fa383c175805905e236ea008c5a1007a01cc77385a10022355400585a10b3e3b642cc8ee30b123954172809d078609bc70787c30f8a1d2c41e83db05820aac01b8ee91d120c1434e8046802316842cc8ee30b3e3b642c28023012e1154707880f03d20d6c02c801f002236ea039c03d00e604c42d085991dda0f741fd87bf1e520eac205841f080901ce2d0803d0b3e02d477085a10b3e3b7c24485991db616240398eaf0c26354c00582c11e423a1c706805d0192394a039c5a10b3e3b7c2cc8edb0b0a03740098d53180201cc0b640b58b4200f42cf8edf0b1217c405a812785820f4a05ac4890b3e16840ba81db1c1900f62cc834b0b3e02d401e8efb1e161acc76440c389420b741be81fb0fce1a7423b403d816a167c2cc834b007a3bfc76082f11b96030c0058f21019a387a061c59f0b323bfc1a58ec11aca025c27b8e1f0e36269a01ec34b0b3e16642d080c3007a0f6c76b403d824e0f741ed81d9007a39da093c3db1e21030e2c480c3093a0bc46ec82c11d4a13a409440c38696161406181d90029030e1fd87bf0fd23ca47a083dd069600540c983ab0b6a088415d40b5824e02d4244818303b2030c1ee865f103a1ed41108394818707642cf80c312ee162416084890b3e38ec0ed81751bc9030e0ec83db0185060e244834b0b3e005c1c0823b133902d62cc834b024e167c2d080b50d66005205ac34b0b3e16642d085891d76076405a81cf144e0a9c40788110df23d847c382a105460eb41b0830d0a6a121c0cb870d1abd02d61a58ebb073a002c72e825b054e0a84151836105b60c3418d82f505e202d2093c34b0b3e16640c18ec51dee049c6b481d7185a399a093c00b0b32167c77b85890be23c8471182c11d3a0ffc09341838696167c2cc858905e204c475e8dc70306358416084f7012e3a5420182228307008c0c180590192397a0e4c40717ca10120e3c3a5080d070e6ab81691c2106f61e68244837701641bc40d180160dac0de833b00e21452054cdb900b23832029cac708362bc403f805301a202a20dbcee50ba23ba20d9c06f1dbd06ae1e58d5c83532b5402941a59d22174474641a39b8617446df41a1834217447098d59070a3baa0d0ce171aba0e1477740fb81f637cc02c8d9c81f7016c07d419b9b3e00046fa4199842e135474e86c31c4506161c68de483070fb470d41758912071a050c1b701420c8a0b5cd830512361208dc49d0f2503a6208816b087e0dac005811a81231be47c884fd041e024424a848701d105ae52f82c302ba12440de833d01f1059e0ec83e11ec2099a063c1d9018e0dea0b2c4a7151a00f4185877307b210741a64163845e13b426e415184b20f120a6c4031b450526202840709da0a02099c4f3137504c624e839e823f1654159811f16b5049e7338c1f1cd1047e143822a8233182c5724115894e37aa086c10d0811044e21d81de821b13e40ef4071822615b403840df80260afc08a81b3021a161c15182a1061a02d417a80de821b004c15f811503660b2c08680de822b30cc11881630b0e16440d28b1504360a8417981a91839037e06f80b4821b004c162825d035503ce2ba84d300c20152077cb5b0c66118c2b78151177d03b61698dee81bf266c22840dd85962ec410c82cb02622ec408740db85160d0a066c0010d5d030e4bb8e64816f1c2c18d8241043a08844a340a7854e0a7204fc2a1028a0a8a04ecf21012d00e6059803881370e3c0dd40198b360062044c0b30199010e0158ebe803f3ac400dc01b0011005e00f80090086380c05980171c01010e1ed8043013a007c7008af71a36382c23885d10086085c7c38009003e37fc2088639059e029415c4043803e3824021839f093e3782021c01f1c12382c23885d105fd007e1ed801f013602240048eb11d963aec0518ec7096e010a04dc3db0112002404f8eaf1d72026c0518eb50ba20bbc2588e788137027c0048eb901123abc75b848915ee12a4218809b03b6291c73c814d0802029a04fc0c3016e022400483db1d86027c75f81a30821030e1ed80b7014618e452f841106360b3c0528af701860f9c0fb8e8481873a047668d4f00ba088c43340b787b6056404480b701b6030c2e88db700b23b5c0648e508187028c06140db81ba036c0938db681bb049c6da40db8112080c0df87e30df2049c237819900a207dc1f48c0f059e074c57b8d9b08c2036c0b982a711ba264415e40b7816e3b0206dc46f022a0fa2061ced3072236ca05bc3911b59027e4ec80148113022404ec009076200544ec802a81270254049408987b6022204dc009052e0fc2044c00907620054015815900c60904049841d012a074c1d8801f0012022424e8aa10f8a1f8c4048278812b10dc316858d021a0ca426c8325040223cc26e40899d6236bc02c8088812710240ef854106b90226015862d0b1a166439e823481033c54167829c803f002400f80b307b63b0c00a863f070608fc2708305183e092c75f4071891a03ca031cb07196210dc11e404d894e024a014c4a7016e116a00fc009002f00ac31f80b3183e)) (q (ReplayFast.packedGroup 6 0x13c1ed806e80e700642368011009e0f6c4de806f134a0272037c49d073e10ac71a805d1d59015e1a5804f002e00ec00c83db0d6601bc02b8f0d1c520ffc0398ea080af11ac005834b003204cc02783db00ae01c40ad40578696005c359823f0706015c18284e11c5e079475340578af618fc1c18a7f09da015a037c34b00320f6c738833f1cd5015e1d0809b042500ee1a580190146013c1ed8e211cca015c77e846b00763a6a02bc34b009e0f6c00c80a31c4211b400882dd137e0faa026c6b31ae5006602780b100ae01bc02680191a4a35ac0598d6307fe34ca00cc04d009e015c00d8053016201bc15b801707b602e40648019016600ec730401992023be400c836f1e1103261ed804f002e006c15b804d0162015c0378053017203241ff8e6881930ec4064801b00a60342064c0b1009e005c02b806f0d66002c02681170036014c03883db056e02e41c184430076084c060820101fe39b205cc1171c4a02cc70e86b31c5616341c18443001603a403880b880df032402b80b1009a013c00b801b09d201bc692805312020dbc1958e2b092a142408a8e1c80df013402e80b10192015c027801703b60dbc0858d6f091235d403780651ac5042e0378af700ba08943f182350e6a088c41f877504a23982064c05707b635dc0648af71e09032602683db00ae013c719805d0162006c15b801700a6032478780271ce903261ed8d7707fe032202bc3db0ba2042c02b8e6b0ba2013408d8057024201741ed813c82430f6c2e88057021639ac1ed80b1009e1744026811b00ba005c1e0800315ee35cc4df859b071235e208dc0570ba2013c1ed8dee80af042c05885d1009a013c1ed811b00ae2bdc6944057822e0f6c124815700ae10742ff85f5080a1024270816f02aa07942a0830514c6177410e411b809a02c409d810b0ba20134027801b07b638a47108053054a009a085c0b10ba20134027801b07b602cc0858e2100a6362402d81291bdd042e026803b0ba20f6c0858d348173084c10080c10171042e2e8801b02160f6c0298d98821702c4026804f0ba2006c15b801700be0326059811707b6002c0388e650d6639c4068863f0706110c7e782130182080414640b1809a013c00d83db00a6068c06485d11c2e35740588ee90076396a058c5d11c2e396c2e880b115ee3b82064c3db0036013c0268e131cae00ec77282751de608144df830514be3bc2026c10b0ba2013c00d83db009a246c692846b05de014c6b58d751a2201640648d32809b048408585d1009e005c00d83db009a248c235811a809b042c2e8801b025a02cc2358e971c7e0d9c026412d8036014c08585d1009e005c1ed811b1d3e24e471f805900060d6457b8e9682370bbc590870b02c20884116824109c22bdc1358bc708c20a9c42b87630ed23c643f289131cc239a408d8e728243042c2e8804f0036384c746805308d60bbc6df8ee51de2048472b410b809e006c1ed810b034a385c6ae80531b8601642358af71dd210ac365410b809e006c1ed810b025a0594029805908d636a2096c13102162bdc096413187b6013c085813100b2248c71482ef0e1638d412081891bdd04c61ed815f1b5237546e683db05de04c46ef415f8036014a096c04f00360f6c694805900a63452085c3db02163aac73a870b04820cda085c04f07b604b40af810b02cb11ac491410b809e04b40af83db021611ac721410b81660f6c235810b1d35057e1ed8e291ada2bdc77e810b1cd504b6027812d07b634a457b8e21004e37ba096c3db049204b419b8d34825b0f6c57b812d027b10ac732412d87b6000c0f18359137e0b3c21240cf80563b0a027c01b07b6033c0b480971aee014c0278d110272358c09e891b009235ac0968382827b025c1ed81391ac611ac1778d331ad619546ba413981ca00e2020c17b086a0384072852d0a0609142a1804116cd033e06785d107b6013c0b48d6d070611ac096c44309da026c0b1412982be129c18f40cf8036033c16085f100a617442f883db02d2345401c891b085a359a067c3db0ba218e409485891006033a094c1691af1033e2e883db02d204c46b3404f819e0d3c11b804e819f086c067821c80670d3c10f80330545049e1a5801a82273a3c77381b31c29037631f8166813332b4279811280e7043404a81d302c900f61df8b59013100de21b84f9081100460088599007a05f4711859f1dee00dc2c482c11d3a0ffc733403d8b32167c01b8011007a01cc35986af02fa02860008e1880e71acc1788dc480230f6c008803700e605f41a580170b3e16642c480a1032213543de85990b12161422789a3054e088410e821b0c2e1014204840b075e121c21e86670606154c19e80f481430d2c00b8e1b1e020aac16082c3060a3a5402e812d0142002c0eb8d6080e700dc008849d00e60f741fd88530f7e121c7a087e901ba0ed40ec82a70b6e19ec21e40dd8696167c2cc85a1002901ce1ed858905821664039809d9d4e05f40378e2e80f30c34189819680e71664039817d05e2245421540738be21624008849d033e3e4c1a887e7083a0b540be8405083605aa01ec34b02fa005a01bc59f0b4201cc01b817d1c1900de01b80730b3e16842c4803d07b60aac7708305040a394a01ec5f1007901ce01b80730b4216240be8079058237ca03cc5990b4201e427082f1013a) (ReplayFast.packedGroup 6 0x13dc05983b103ae0f6c0168221043609041b180a900da1b64135832d072e0a1c16d802f15062a1c493830706be14ec410882d029e3e6c3c3869d00fa032c5408a7d080229ea017c02f05a637aa017c03f05a606ec6ca402d807e0124169803f1bd609dc0138e3e800b018400e8073035e028c0d480030046042406a803f09ee1c6c05981d707b60d2c03c85a70b1a166c00281e7011e02a456b821b041208843d4830100ae024c045802f005a244448f83d9098e0ba42e285db1241024e001803f03ae0f6c2e882491bde123c714408f800600fc0eb81af121a281c04585f30c0228044fa863106c609aa002c0790b36018400e8073007e000c0d780a3035202cc0eb8405081205dc00280930116023c0568a070bfe27f2030c061007d02b600e80a3069606bc001802301522b5c10d836d09161ea407840a986c60a0c1354093880a105c204859b0b1a007403981af014606a400180230212035401f84f70e3602cc0eb83db005e24341ec83cf0a5a04142e285dd0522087410d831704d5022e01f8003004606040458d95017a37aa045c1d7091d01f6001844b00f901e600e8073035e028c0d480030046042406a80b3076200fc0eb834b041a2b94500890d08ae01e420489fd09c217d418388211f3601f621380bd0116374403e8d9480f3000c01f81d700460d2c0d7820d014606a400e810901aa01cc4868ae514020adc05983db03ce281c2f98307104220ac2e984470d3a1a7c34889ff13ee2814200833d01821b344fd898b038e045c0a3407380ce102421880af02fd019e09a85430c12087a00ec03f0006008c00e8ad5086a03840848ab9026a018610f821d0482088402b403f8696000c011801707b604e41a583db002e000c0118097007d013602680530006018401f84f700ce000c03985d108aa3a5a039c00308aa3a6a033c03f00aa0134029806700b637342e88dc880cf000c206802a80c3000c0d281a304be1b2a02bc9470005015627f8002809f080403940498642000a01fc0cf0ba2010a013c0b70005006603c821d043e08dc01f400d9e2a0a9c173400387b60134001846500a6013c0374003824e012401383db00063ba46dd8d550ba20034772804f0146024c7078ed91dc601640564003824e009c1ed80031a1235742e88d59014605f46a9813f1a39000e0938049004e003400c801100060f6c00680190126028c0938027009e02a402a805903861a8c13d405587b6003400c8093024e009c6de86a31b19000e00189bf0856028c1c48ede80a3044402a404d80360d4c4a482330b2a086c10e8187009a07cc0f681a7058e03ba026c59504662d245df4049804e0f6c11f810703ba02c47dc82330b2a069c033811e807b0e0c0308051042500ee276809a804f0f6c1a58019009a024c01e804f0076005c05c86b3016a009c7338049018638f2013c0b50696005c359806f0192100c01380571c45032605a80110712030c74e849f073e3a92061c0b500220e2403783110e1600fc08882b50016118407b83b70fea03ca05cc3db06960064026803d009e02d404980a30696005c00880b900b20dbc77b838907e23bfa05cc01101460d2c00b8e1b1c320e2426a89bf1c3d02d60378080813b067410e409380c602741038092813b09942c68197046e054410e403d8696013c00c806f009a00f4040c13302b615d403080518c7e041c134817100a900f61a5804f003200ec051806f002e00f46e28d7f00a2371c0ec80c31b1d01461a5804f003201bc051804d007a35fc1ed8063013a090417683371b1d00f61a5804f003201bc02880110b16005c35980811b9e18e401e409d813a018a040c34b003200441c48080813b0994188810d032e081c04a40818696013c00b801900de1acc01e875a80e70ab4202406f81460bc4578841b047210dc1b2404d8696013c00b804d0d660d2c00c804d0b4e0bc40278017014601cc357404d809a0d2c00c80a300de357c19f8d60807b0d2c00c862d0b1a013c00b83db00c60904132803d046e085409583d907521da43ba818f010100f62c6821d061a00f2037c34b0032013c04e857b07fa01ba04ec04d0696006404e81dd1ad10276026834b009e00641ed809d1a42343402c82eb07b20ca40f78062813b0d2c19f801880e7342c0008d1e809b01341a5801908da004402780a30076005c1ed82f1071201cc01b831109e22c8418d870b06e21b3c11082410d2e1e146b08d23016a343a039c34b009e0134178801700e6348c68082851a3101ce1a5804f009a0bc400b80731a0a033469f4073809a0d2c00c846d0022013c01d801703b601741b78489081d01361a5801908da0044051803b07b601344d280731aca01fc24481db1a7501ce0318265048201cc0ac809d1a860124689409d8772048c7c383d906ea06d203fc06304ca01ce188831b021a0aa401f829d05e60252026c34b009e006401d83db0c5a16344b08d010146347c2368011134a349c0318123009209941ec804d1a3101be20d80d900fd015e253830e809b0c440958b2080770d2c027801901460f6c00b81af007634a469a8d67004201345238d15183e0164013863f1ad900ee1a5801900ae11b4008804f002e00ec3598073071201bc590870b062213c41168265007e0aa4386811108c2124c26987f50aea035c02a406f8696006423680110712))) (q (q (ReplayFast.packedGroup 6 0x884005801b2061009e01884068037087410d820b00620c5420981190bd1002e093806d03e2003c04487b300d23d841a58159016616142c3858d006a009c00d856d02e20bf4270800b091a120434280450096088410d821d00620dc4182840b0baa100403e808d0c36192412580ae8097007415380f5072602fc11b84d6808b049c00b821100ad00c6202809d0435009e27981010811006e01a812702b2058c0224013824e0d2c009804b063600fc01e804d004e006c57b8d39006e0de424480fb00da291c31c80a500623a2a00dc277003501361ed800f01121ecc025831b060a0d2c0098037090e1224036804d09d201f435f863905860da2026ce87004238e2025c2ab0c720172009c01702fa004c02b400f80963ba4026800f1b860164032840b00b6101c27e8e9080bb02b4036404b8096006c00780b11b85012e02681690355003e025800f1dc1012e02580a91ab9012e0258ee1071a006c72d80b9048e107403c8ee900ca1dac02e8e9080cb00641a58eb880b301941d583df1aba001402c81690035019637c803c809b3b84026806d058602ac032831b1d21013677080b31dd212240264065801e01846e1400f801e0194777400f801e2bdc0538d5c801f02cc7748ad50036040c748805d001e122403684870586297c07c83050282021c72d40659cb602cc774806709120194036400b801601c2035c56d0135013677480671cb5009e21a80e117521384205804d01120f643f181bc8027009c7968013004e3cb40058d4717521134205806b1d65031612789650495030e1a58eba81832b1c4b08af10c22014a05ec15900a600441c440558482015205dc48900f502e678e80488073039457b83db007102d601e84551aaa05a400d80b502061194744805d016f006400f40b5807a11546aa8169003636ec058c059000902be021818d0329000e0018198815b000c17f406b800601aa054c003078d00a60018028814f000c252409780060dca03dc00300f5024e00182e08123000c14a408f80061b0a046c0031415022e001883a8113000c101407f8006070203ec0030d4d01ce001860680db05640398ee700da3702039c1591b8201cc03c8ede80e72bdc03940798006117a039c3db01be04e475b801b00060cca036c0b31dbe11ac1c1823f1d1e1384182805b00da01cc6ad811d080901ce0598edf01c60e0c270806d0176356a036c1691cb2079400d40698006085a033c003053d018602d800480af00ac757405580061e9a027c0031655013600181d48093000c0dc401b87b6006c70b404581f6001201fc0030389006e00d8e0f007e13a46f9804505de0092022c0030036383c244829f1bc500fe001801b1c1e0a4c6f1403d800606fa01bc003074d00b6001855c801300dc004863f03620aaa004c02d006e002401dc58d0c7e162c1558383007a0c543178413029500de0048089005900be08789cb04e50026004802f00350026016863f07ca0022017c0030696005c31f837303e234a4016863f05560e0c18284e104961212016c02d003600240c5802d00360114004402d800602cc1a58017005a034c70d402d8696005c06e800303823e840f88e2f005a18fc1558383060a138435386bf02b900b601782cf006e05640164037800602cc01782cf006e386c04881be806f000c1a5837b002d00b6001834b002e00141bd802c805f0014001834b002e18fc0e28f41018e2d046fc82f1080500b62018df8804f0d2c00b40258006009470a834b002e008c70f82171ec23e1c57b85351a4d00960118e1f12d20022011c0231c4e00846f64023800607c471a8ded0696002400b8e1505a606fc253821706f63e441dd82b104fa3e1c716841d1c621b4478a8599097100860018024803b000c3fb401b803606b400b401b8c7e006400180b31c1a006c0fe8e110b1a162c0a9815901f5006e00180b31c1a2e0c0a981fd01f6384460f80528033000c42740078006090a002c25300070f6c00e8007000602cc235804c8007007400d8007000a06dc00180530346008c01084f102e60c6c1778b210e16058417c8019044208b427084f90912009c08481390286005c13581a1070e2f1c1f782090b9619ec053808d10ad009e00281b700061b2c172834080430014003801d0036014c0d181a500b60b541f88423090e006452f863908220b0c073843d062601a200cc0051de2174477a40078032001c1c1846b026600ec0ad40078146000c011801d0036025c037800500220e2400380fb02260fc40f48ed8800f028c00c801d0006008c00d80970042001c25a82b509e201fc18d816108c200dc02783f900ce0bd417b84df01d604da00ec0030046037a002c003007e13dc22a803f000613dc0028023003a025c0378055004e066c17689ae803b00fc00283db0696009c026400580c206bc05181a90006008c00e810901aa00fc27b86f907b6001401685d1005e03b412480570442086c054835702f2000c01f81d707b606bc120836300da015c36c826b065a0b7c1368287009224bc55b86e9018a1c1c3c180cb175901261ab85d102f2000c01f81d707b61b8c2f9870712561e0c11382d3017a37ba017c02d00c200740518003007e075c1ed81af0092088410d836301521b641358397050e0b6c54185f3150d00b60028061035e028c0d480030046007408480d5007e) (ReplayFast.packedGroup 5 0x3b0c418819e803b017c1a58e7b00360dfa004c01f00160d2c00b83db003a00dc243848900123a6c0478e208013002c1a58017003606bc0048e991a76297c20882c90289002601e87e5011e067c2508008803f002c1a5801f004e36b400e801b1b3e342c04781691afd009e013801d805600360058b210e1608841208069003a3e1c006402b80160d2c09740278696009c0308e7a804f006c013803d00c2066a013c16900c234ea00fc0011b8a0004061803d0036004c050400f8016003c00983db02fa05a46b38d630da6022c40b8fa1003e1074062807309d209043858d3a803f102420284e10816241405d830514be3592009c00102d2357a007c00100f20f6c0be81691ada35ac16c8d308013061468f4007864e013a000c34b001e000400b817d00550006003800b07b60004013806303a60152000c00702fa01bc005800f00d213540098000800f001c00583db0c7e0b040d78053003600f403484d5003e00241578d44801305a40588008803f03a41ed8ddb00663452003c00b001e18fc1c184e1035e014c00d803d08da001c00f8035000a0abc48081691a2100d600581af00a603a431f82c11d463504019c1690075004e0248f1d0ed619cc27e841d08160eec03d8495090e11fa000c03d0032053420180011bf1003e019863f058202cc01a817d001201a400d800f002600e2007c23f06260c3431f82c107fa003c035810e807309d469d4035847e0c141c184e10c7e0b041ed80350012002c059804900d23c643a8803901663a5c0238e608073092412589131cc900d611f83050706138400583db0c7e02cc0b480971ac6092c6b34033847e0c141c184e107b60d2c05980171d8605f41258042805f164c31c822d0bca00ba018c56f0826071a016c00b035e0fdc03a8bed0809007e005803d075201fc7d080c5094610741d984050562093420582d10fe601ea00dc02d0015004e0be8080801f04cc0f582628017004c093800b001e3a2405e8dbb00b60d2c05b400f8026049c1a5800b003e003c76c80a300722c844e2870b002b08b400e826b054e2f1c230400f8026002c09380b48017002c0938593018203a2005c00b001e077405981270b4a40c2007c01b024e07c4007806d0696005400e80890f6600c420284090816138403d864901c601f2018c1f1001600cc00d812700d23d841a580150326074c01380b3006a19cc31f81c90062052201ac401070500ce209862f04e22d92013c1f1026602540ef40158166005c02b80990029006e00581270442086c10e8363004e102c209807b090e006c31f858b183e1204241815308f20c542f4863104d600c603580328037)) (q (ReplayFast.packedGroup 4 0x7d402840018002388c0478e9c8007001c007816915ee002400a800100160d2c00b80690032003404780050006379c06d808305b200a40088e24803309d4274809100490056003834b02d2005c57b8009001a005401080ad1c810056000834b02d2005c006815901b60062007c00100160d2c0b4801715ee00241ed800d001e005475080211c850056000808f1c5202b4012400f8c7205a40348f8700020aac189830d0582002c1ed80310712004457b841103920b3c78a802f1029001e000800b000e01a47c38015001e2b1a00ac001000e005469e80611a190056000800b000e01a47c3870b001f09044898d30800f003c003801b0636002c1a58017035e2c84051821f0442005200dc00b001e00f4034801b011e049468b401b8016346416e8d2a800f0d2c007801700fe205c01e87e500d20f6c004801b000e00346a280010012002c24e83bd00ee35041e48093002226946a1400787b6003c1a5801700d200f43f28009003600fc7a08d19000e127431c80930045006e13a898d1a51001e005850716820a9c167800710ad003e1ed8139001d004e00d8001015200241a5801715aa3cb41ed804080130004004800b018601a400d8f870026386472e82751226271c7494009803e00f43f28009010a040c00e80270036003a013c3db0696) (q (ReplayFast.packedGroup 1 0x1c0b4801715ee002407e86b300060bbc01e806907520f640028001004238f413a8de8800b18e4155831315ee002c0b481af05120b0c208802d013e) (ReplayFast.packedGroup 0 0x9800b0696)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok32935 : (runProg 6 (evenMask 217) (s32935,get4 s32935 0) p32935).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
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
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1012 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1171 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1331 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1809 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2000 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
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
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3973 := (m.poolC true [7, 11] [16] 0 0 (by decide))
  have Z3977 := (m.poolC true [7, 13] [16] 0 0 (by decide))
  have Z3981 := (m.poolC true [7, 14] [16] 0 0 (by decide))
  have Z3993 := (m.poolC true [7, 22] [16] 0 0 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4005 := (m.poolC true [7, 28] [16] 0 0 (by decide))
  have Z4009 := (m.poolC true [7, 35] [16] 0 0 (by decide))
  have Z4013 := (m.poolC true [7, 37] [16] 0 0 (by decide))
  have Z4017 := (m.poolC true [7, 38] [16] 0 0 (by decide))
  have Z4025 := (m.poolC true [7, 42] [16] 0 0 (by decide))
  have Z4029 := (m.poolC true [7, 44] [16] 0 0 (by decide))
  have Z4045 := (m.poolC true [7, 62] [16] 0 0 (by decide))
  have Z4097 := (m.poolC true [11, 42] [16] 0 0 (by decide))
  have Z4101 := (m.poolC true [11, 44] [16] 0 0 (by decide))
  have Z4117 := (m.poolC true [11, 62] [16] 0 0 (by decide))
  have Z4169 := (m.poolC true [13, 44] [16] 0 0 (by decide))
  have Z4197 := (m.poolC true [14, 22] [16] 0 0 (by decide))
  have Z4205 := (m.poolC true [14, 26] [16] 0 0 (by decide))
  have Z4209 := (m.poolC true [14, 28] [16] 0 0 (by decide))
  have Z4221 := (m.poolC true [14, 38] [16] 0 0 (by decide))
  have Z4229 := (m.poolC true [14, 42] [16] 0 0 (by decide))
  have Z4233 := (m.poolC true [14, 44] [16] 0 0 (by decide))
  have Z4237 := (m.poolC true [14, 55] [16] 0 0 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4245 := (m.poolC true [14, 61] [16] 0 0 (by decide))
  have Z4249 := (m.poolC true [14, 62] [16] 0 0 (by decide))
  have Z4289 := (m.poolC true [19, 42] [16] 0 0 (by decide))
  have Z4293 := (m.poolC true [19, 44] [16] 0 0 (by decide))
  have Z4309 := (m.poolC true [19, 62] [16] 0 0 (by decide))
  have Z4345 := (m.poolC true [21, 42] [16] 0 0 (by decide))
  have Z4349 := (m.poolC true [21, 44] [16] 0 0 (by decide))
  have Z4389 := (m.poolC true [22, 38] [16] 0 0 (by decide))
  have Z4397 := (m.poolC true [22, 42] [16] 0 0 (by decide))
  have Z4401 := (m.poolC true [22, 44] [16] 0 0 (by decide))
  have Z4405 := (m.poolC true [22, 55] [16] 0 0 (by decide))
  have Z4417 := (m.poolC true [22, 62] [16] 0 0 (by decide))
  have Z4445 := (m.poolC true [25, 42] [16] 0 0 (by decide))
  have Z4449 := (m.poolC true [25, 44] [16] 0 0 (by decide))
  have Z4465 := (m.poolC true [25, 62] [16] 0 0 (by decide))
  have Z4489 := (m.poolC true [26, 42] [16] 0 0 (by decide))
  have Z4493 := (m.poolC true [26, 44] [16] 0 0 (by decide))
  have Z4501 := (m.poolC true [26, 59] [16] 0 0 (by decide))
  have Z4509 := (m.poolC true [26, 62] [16] 0 0 (by decide))
  have Z4529 := (m.poolC true [28, 42] [16] 0 0 (by decide))
  have Z4533 := (m.poolC true [28, 44] [16] 0 0 (by decide))
  have Z4537 := (m.poolC true [28, 55] [16] 0 0 (by decide))
  have Z4549 := (m.poolC true [28, 62] [16] 0 0 (by decide))
  have Z4569 := (m.poolC true [35, 44] [16] 0 0 (by decide))
  have Z4601 := (m.poolC true [37, 44] [16] 0 0 (by decide))
  have Z4617 := (m.poolC true [37, 62] [16] 0 0 (by decide))
  have Z4625 := (m.poolC true [38, 42] [16] 0 0 (by decide))
  have Z4629 := (m.poolC true [38, 44] [16] 0 0 (by decide))
  have Z4633 := (m.poolC true [38, 55] [16] 0 0 (by decide))
  have Z4645 := (m.poolC true [38, 62] [16] 0 0 (by decide))
  have Z4669 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4673 := (m.poolC true [42, 44] [16] 0 0 (by decide))
  have Z4677 := (m.poolC true [42, 55] [16] 0 0 (by decide))
  have Z4681 := (m.poolC true [42, 59] [16] 0 0 (by decide))
  have Z4685 := (m.poolC true [42, 61] [16] 0 0 (by decide))
  have Z4689 := (m.poolC true [42, 62] [16] 0 0 (by decide))
  have Z4693 := (m.poolC true [44, 55] [16] 0 0 (by decide))
  have Z4697 := (m.poolC true [44, 59] [16] 0 0 (by decide))
  have Z4701 := (m.poolC true [44, 61] [16] 0 0 (by decide))
  have Z4705 := (m.poolC true [44, 62] [16] 0 0 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4717 := (m.poolC true [55, 62] [16] 0 0 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4729 := (m.poolC true [61, 62] [16] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 38, 42] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 42, 44] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 38, 42] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [38, 42, 44] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [38, 42, 55] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [38, 42, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5891 := (m.poolC false [10] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5968 := (m.poolC false [3, 10] [63] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 34] [15] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6067 := (m.poolC false [5, 34] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6089 := (m.poolC false [5, 57] [15] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6239 := (m.poolC false [10, 17] [63] 0 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6280 := (m.poolC false [10, 54] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6295 := (m.poolC false [12, 17] [63] 0 0 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h34 h37 h50 h51 h57 h59 h69 h74 h75 h85 h89 h101 h117 h118 h123
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u34 := posOk (f:=f) (i:=34) ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mpr h34)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u89 (R u74 (R u65 Z440 65) 74) 89)
  have u10 := (R u74 Z459 74)
  have u21 := (R u85 Z1042 85)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u98 := (R u34 Z1712 34)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have u33 := (R u49 (R u34 (R u1 Z1669 1) 34) 49)
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s32935 := ⟨⟨⟨⟨⟨⟨(R u1 Z13 1),Z3767,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1029,Z5204,Z1029,Z1029⟩,⟨(R u101 Z1899 101),Z6020,(R u101 Z1899 101),(R u101 Z1899 101)⟩,⟨Z2802,Z7086,Z2802,Z2802⟩⟩,⟨⟨(R Z297 u69 69),Z4017,(R Z297 u69 69),(R Z297 u69 69)⟩,⟨(R u96 Z1229 96),Z5358,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R (R Z2133 u73 73) u97 97),Z6294,(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,⟨(R u59 Z3056 59),Z7407,(R u59 Z3056 59),(R u59 Z3056 59)⟩⟩,⟨⟨Z531,Z4751,Z531,Z531⟩,⟨(R u96 Z1457 96),Z5574,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u101 Z2341 101),Z6713,(R u101 Z2341 101),(R u101 Z2341 101)⟩,⟨Z3324,Z7786,Z3324,Z3324⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5020,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u32 Z1638 32),Z5785,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u49 Z2501 49),Z6894,(R u49 Z2501 49),(R u49 Z2501 49)⟩,Z3528⟩⟩,⟨⟨⟨(R Z139 u75 75),Z3826,(R Z139 u75 75),(R Z139 u75 75)⟩,⟨Z1095,Z5242,Z1095,Z1095⟩,⟨Z1996,Z6078,Z1996,Z1996⟩,⟨(R Z2837 u117 117),Z7144,(R Z2837 u117 117),(R Z2837 u117 117)⟩⟩,⟨⟨(R Z326 u3 3),Z4245,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z5393,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u59 Z2205 59),Z6348,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3121,Z7473,Z3121,Z3121⟩⟩,⟨⟨Z628,Z4782,Z628,Z628⟩,⟨(R u85 Z1512 85),Z5671,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨(R u112 Z2385 112),Z6741,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3375⟩,⟨⟨Z924,Z5070,Z924,Z924⟩,⟨(R u96 Z1657 96),Z5847,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2614 113),Z6939,(R u113 Z2614 113),(R u113 Z2614 113)⟩,Z3591⟩⟩,⟨⟨⟨Z180,Z3857,Z180,Z180⟩,⟨Z1148,Z5271,Z1148,Z1148⟩,⟨Z2028,Z6118,Z2028,Z2028⟩,⟨Z2946,(R Z7304 u75 75),Z2946,Z2946⟩⟩,⟨⟨Z359,Z4493,Z359,Z359⟩,⟨(R u89 Z1342 89),Z5440,(R u89 Z1342 89),(R u89 Z1342 89)⟩,⟨(R u48 Z2254 48),Z6400,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R Z3179 u54 54),Z7536,(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩,⟨⟨Z671,Z4828,Z671,Z671⟩,⟨(R u96 Z1556 96),Z5726,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u112 Z2430 112),Z6789,(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3434⟩,⟨⟨Z972,Z5128,Z972,Z972⟩,⟨Z1798,Z5868,Z1798,Z1798⟩,⟨Z2673,Z6968,Z2673,Z2673⟩,Z3644⟩⟩,⟨⟨⟨Z249,Z3876,Z249,Z249⟩,⟨(R u85 Z1187 85),Z5308,(R u85 Z1187 85),(R u85 Z1187 85)⟩,⟨(R u112 Z2067 112),(R Z6239 u75 75),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z2994,(R Z7366 u75 75),Z2994,Z2994⟩⟩,⟨⟨(R u74 Z498 74),Z4677,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u32 Z1418 32),Z5537,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2295,Z6588,Z2295,Z2295⟩,⟨Z3264,Z7604,Z3264,Z3264⟩⟩,⟨⟨Z740,Z4910,Z740,Z740⟩,⟨(R u96 Z1599 96),Z5751,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2471 48),Z6850,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3488⟩,⟨⟨Z1005,Z5173,Z1005,Z1005⟩,⟨Z1828,Z5960,Z1828,Z1828⟩,⟨(R u118 Z2778 118),(R Z7054 u75 75),(R u118 Z2778 118),(R u118 Z2778 118)⟩,Z3701⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3774,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1036,Z5211,Z1036,Z1036⟩,⟨(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),Z6032,(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1923 u69 69) u97 97) 101) u117 117)⟩,⟨Z2819,Z7092,Z2819,Z2819⟩⟩,⟨⟨Z303,Z4097,Z303,Z303⟩,⟨(R u96 Z1238 96),Z5363,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u34 Z2144 34),Z6300,(R u34 Z2144 34),(R u34 Z2144 34)⟩,⟨(R Z3101 u123 123),Z7416,(R Z3101 u123 123),(R Z3101 u123 123)⟩⟩,⟨⟨Z565,Z4762,Z565,Z565⟩,⟨(R (R Z1487 u21 21) u25 25),Z5586,(R (R Z1487 u21 21) u25 25),(R (R Z1487 u21 21) u25 25)⟩,⟨(R u48 Z2351 48),Z6718,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3328,Z7819,Z3328,Z3328⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5056,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u96 Z1645 96),Z5815,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2512 113),Z6900,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3536⟩⟩,⟨⟨⟨Z160,Z3830,Z160,Z160⟩,⟨(R u85 Z1122 85),Z5253,(R u85 Z1122 85),(R u85 Z1122 85)⟩,⟨Z2002,Z6089,Z2002,Z2002⟩,⟨Z2865,Z7157,Z2865,Z2865⟩⟩,⟨⟨Z336,Z4309,Z336,Z336⟩,⟨Z1322,Z5404,Z1322,Z1322⟩,⟨Z2211,Z6352,Z2211,Z2211⟩,⟨(R Z3131 u57 57),Z7483,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R Z639 u9 9),Z4789,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u32 Z1522 32),Z5694,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R u112 Z2389 112),Z6747,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3388⟩,⟨⟨(R Z932 u81 81),Z5078,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u34 (R (R Z1734 u2 2) u33 33) 34),Z5853,(R u34 (R (R Z1734 u2 2) u33 33) 34),(R u34 (R (R Z1734 u2 2) u33 33) 34)⟩,⟨Z2645,Z6945,Z2645,Z2645⟩,Z3616⟩⟩,⟨⟨⟨Z186,Z3862,Z186,Z186⟩,⟨Z1167,Z5280,Z1167,Z1167⟩,⟨(R u48 Z2038 48),Z6142,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R Z7313 u75 75),Z2965,Z2965⟩⟩,⟨⟨Z375,Z4533,Z375,Z375⟩,⟨(R u74 Z1349 74),Z5470,(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2261 48),Z6424,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R Z3184 u54 54),Z7549,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩,⟨⟨(R Z694 u10 10),Z4848,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u96 Z1560 96),Z5736,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2434 112),Z6797,(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3443⟩,⟨⟨(R Z983 u81 81),Z5138,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1809,Z5872,Z1809,Z1809⟩,⟨Z2677,Z7005,Z2677,Z2677⟩,Z3651⟩⟩,⟨⟨⟨Z263,Z3880,Z263,Z263⟩,⟨Z1193,Z5330,Z1193,Z1193⟩,⟨(R u112 Z2074 112),(R Z6258 u75 75),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z2998,(R Z7379 u75 75),Z2998,Z2998⟩⟩,⟨⟨(R u74 Z502 74),Z4693,(R u74 Z502 74),(R u74 Z502 74)⟩,⟨(R u32 Z1426 32),Z5548,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2314,Z6630,Z2314,Z2314⟩,⟨(R u48 (R u32 Z3284 32) 48),Z7617,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z748,Z4926,Z748,Z748⟩,⟨(R u96 Z1603 96),Z5765,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2475 112),Z6863,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3495⟩,⟨⟨Z1014,Z5185,Z1014,Z1014⟩,⟨(R u34 Z1834 34),Z5974,(R u34 Z1834 34),(R u34 Z1834 34)⟩,⟨(R u118 (R Z2782 u117 117) 118),(R Z7062 u75 75),(R u118 (R Z2782 u117 117) 118),(R u118 (R Z2782 u117 117) 118)⟩,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3800,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1040,Z5227,Z1040,Z1040⟩,⟨(R (R Z1948 u37 37) u54 54),Z6046,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2823,Z7101,Z2823,Z2823⟩⟩,⟨⟨Z310,Z4197,Z310,Z310⟩,⟨(R u96 Z1245 96),Z5374,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u74 Z2172 74),Z6324,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3107,Z7422,Z3107,Z3107⟩⟩,⟨⟨(R u74 Z605 74),Z4771,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u85 Z1500 85),Z5624,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨(R u48 Z2361 48),Z6727,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3337,Z7841,Z3337,Z3337⟩⟩,⟨⟨(R Z905 u50 50),Z5062,(R Z905 u50 50),(R Z905 u50 50)⟩,⟨(R u96 Z1649 96),Z5825,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u113 Z2552 113),(R Z6925 u75 75),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3542⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3847,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u85 Z1127 85),Z5260,(R u85 Z1127 85),(R u85 Z1127 85)⟩,⟨(R u101 Z2014 101),(R Z6106 u75 75),(R u101 Z2014 101),(R u101 Z2014 101)⟩,⟨(R u118 Z2879 118),Z7167,(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨(R Z347 u69 69),Z4397,(R Z347 u69 69),(R Z347 u69 69)⟩,⟨(R (R Z1331 u10 10) u25 25),Z5409,(R (R Z1331 u10 10) u25 25),(R (R Z1331 u10 10) u25 25)⟩,⟨(R Z2237 u75 75),Z6376,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3143,Z7494,Z3143,Z3143⟩⟩,⟨⟨Z648,Z4803,Z648,Z648⟩,⟨(R u32 Z1532 32),Z5702,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2405 48),(R Z6772 u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3397⟩,⟨⟨Z941,Z5100,Z941,Z941⟩,⟨Z1765,Z5857,Z1765,Z1765⟩,⟨(R (R Z2649 u50 50) u51 51),Z6953,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3620⟩⟩,⟨⟨⟨Z190,Z3867,Z190,Z190⟩,⟨(R Z1172 u21 21),Z5291,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R u48 Z2045 48),Z6154,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2978,(R Z7319 u75 75),Z2978,Z2978⟩⟩,⟨⟨Z380,Z4601,Z380,Z380⟩,⟨(R u59 Z1369 59),Z5506,(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨(R u112 Z2275 112),Z6436,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3211,Z7556,Z3211,Z3211⟩⟩,⟨⟨(R u74 Z715 74),Z4863,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R u32 Z1575 32),Z5742,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2456 48),Z6805,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3449⟩,⟨⟨(R Z988 u81 81),Z5144,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨(R Z1813 u97 97),Z5930,(R Z1813 u97 97),(R Z1813 u97 97)⟩,⟨(R u49 Z2692 49),Z7018,(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3672⟩⟩,⟨⟨⟨Z287,Z3973,Z287,Z287⟩,⟨(R u32 Z1209 32),Z5336,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z6270 u75 75),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u59 Z3018 59),(R Z7387 u75 75),(R u59 Z3018 59),(R u59 Z3018 59)⟩⟩,⟨⟨(R u74 (R Z506 u73 73) 74),Z4713,(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1440 96),Z5563,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u101 Z2330 101),Z6650,(R u101 Z2330 101),(R u101 Z2330 101)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z7627,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z773 u75 75),Z4969,(R Z773 u75 75),(R Z773 u75 75)⟩,⟨(R u96 Z1607 96),Z5774,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2479 112),Z6871,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3501⟩,⟨⟨Z1019,Z5191,Z1019,Z1019⟩,⟨Z1853,Z5996,Z1853,Z1853⟩,⟨Z2787,Z7068,Z2787,Z2787⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z3822,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z5232,(R (R u85 (R Z1090 u81 81) 85) u117 117),(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨(R u101 Z1959 101),Z6066,(R u101 Z1959 101),(R u101 Z1959 101)⟩,⟨Z2833,Z7138,Z2833,Z2833⟩⟩,⟨⟨Z320,Z4229,Z320,Z320⟩,⟨(R u89 Z1287 89),Z5379,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u59 Z2199 59),Z6336,(R u59 Z2199 59),(R u59 Z2199 59)⟩,⟨Z3114,Z7458,Z3114,Z3114⟩⟩,⟨⟨Z620,Z4778,Z620,Z620⟩,⟨(R u85 Z1507 85),Z5658,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨(R u112 Z2375 112),Z6733,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3352⟩,⟨⟨Z920,Z5066,Z920,Z920⟩,⟨(R u96 Z1653 96),Z5834,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2602 113),(R Z6931 u75 75),(R u113 Z2602 113),(R u113 Z2602 113)⟩,Z3572⟩⟩,⟨⟨⟨Z175,Z3853,Z175,Z175⟩,⟨(R u118 (R u85 Z1131 85) 118),Z5265,(R u118 (R u85 Z1131 85) 118),(R u118 (R u85 Z1131 85) 118)⟩,⟨(R u101 Z2018 101),Z6113,(R u101 Z2018 101),(R u101 Z2018 101)⟩,⟨(R u113 (R u89 Z2928 89) 113),(R Z7294 u75 75),(R u113 (R u89 Z2928 89) 113),(R u113 (R u89 Z2928 89) 113)⟩⟩,⟨⟨(R Z352 u69 69),Z4445,(R Z352 u69 69),(R Z352 u69 69)⟩,⟨(R u89 Z1338 89),Z5415,(R u89 Z1338 89),(R u89 Z1338 89)⟩,⟨(R (R Z2241 u75 75) u123 123),Z6388,(R (R Z2241 u75 75) u123 123),(R (R Z2241 u75 75) u123 123)⟩,⟨(R Z3155 u117 117),Z7500,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R Z666 u69 69) u73 73),Z4822,(R (R Z666 u69 69) u73 73),(R (R Z666 u69 69) u73 73)⟩,⟨(R u96 Z1546 96),Z5712,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2410 48),Z6780,(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3428⟩,⟨⟨(R (R Z962 u3 3) u51 51),Z5110,(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R (R Z1789 u3 3) u33 33) u51 51),Z5862,(R (R (R Z1789 u3 3) u33 33) u51 51),(R (R (R Z1789 u3 3) u33 33) u51 51)⟩,⟨Z2664,Z6962,Z2664,Z2664⟩,Z3637⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3871,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u85 Z1178 85),Z5303,(R u85 Z1178 85),(R u85 Z1178 85)⟩,⟨(R u112 Z2058 112),Z6168,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2988,(R Z7329 u75 75),Z2988,Z2988⟩⟩,⟨⟨Z404,Z4633,Z404,Z404⟩,⟨(R u89 Z1397 89),Z5524,(R u89 Z1397 89),(R u89 Z1397 89)⟩,⟨(R u112 Z2285 112),Z6576,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3259 u123 123),Z7598,(R Z3259 u123 123),(R Z3259 u123 123)⟩⟩,⟨⟨Z736,Z4900,Z736,Z736⟩,⟨(R u32 Z1579 32),Z5746,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2465 48),Z6814,(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3456⟩,⟨⟨Z993,Z5152,Z993,Z993⟩,⟨Z1818,Z5951,Z1818,Z1818⟩,⟨(R u118 Z2774 118),Z7024,(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3680⟩⟩,⟨⟨⟨Z293,Z3997,Z293,Z293⟩,⟨(R u32 Z1216 32),Z5353,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨Z2110,(R Z6282 u75 75),Z2110,Z2110⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),Z7398,(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z4733,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R u96 Z1450 96),Z5570,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u101 Z2336 101),Z6672,(R u101 Z2336 101),(R u101 Z2336 101)⟩,⟨Z3320,Z7778,Z3320,Z3320⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5007,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1629 32),Z5778,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2483 112),Z6882,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3508⟩,⟨⟨Z1024,Z5198,Z1024,Z1024⟩,⟨(R Z1867 u98 98),Z6008,(R Z1867 u98 98),(R Z1867 u98 98)⟩,⟨Z2795,Z7076,Z2795,Z2795⟩,Z3762⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),Z3769,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u33 33)⟩,⟨Z1030,Z5205,Z1030,Z1030⟩,⟨(R u101 (R (R Z1919 u69 69) u97 97) 101),Z6026,(R u101 (R (R Z1919 u69 69) u97 97) 101),(R u101 (R (R Z1919 u69 69) u97 97) 101)⟩,⟨Z2803,Z7088,Z2803,Z2803⟩⟩,⟨⟨(R Z298 u69 69),Z4025,(R Z298 u69 69),(R Z298 u69 69)⟩,⟨(R u96 Z1232 96),Z5359,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R (R Z2134 u73 73) u97 97),Z6295,(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,⟨Z3078,Z7408,Z3078,Z3078⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4755,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u96 Z1458 96),Z5576,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2344,(R Z6715 u75 75),Z2344,Z2344⟩,⟨Z3325,Z7791,Z3325,Z3325⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5046,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u32 Z1642 32),Z5787,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),Z6895,(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u33 33) 49) u50 50) u51 51) u57 57)⟩,Z3531⟩⟩,⟨⟨⟨Z141,Z3827,Z141,Z141⟩,⟨(R Z1116 u21 21),Z5247,(R Z1116 u21 21),(R Z1116 u21 21)⟩,⟨Z1997,Z6080,Z1997,Z1997⟩,⟨(R Z2839 u117 117),Z7152,(R Z2839 u117 117),(R Z2839 u117 117)⟩⟩,⟨⟨Z331,Z4249,Z331,Z331⟩,⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z5394,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u59 Z2206 59),Z6349,(R u59 Z2206 59),(R u59 Z2206 59)⟩,⟨Z3125,Z7475,Z3125,Z3125⟩⟩,⟨⟨Z632,Z4783,Z632,Z632⟩,⟨Z1519,Z5681,Z1519,Z1519⟩,⟨(R u112 Z2386 112),Z6742,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3382⟩,⟨⟨Z927,Z5071,Z927,Z927⟩,⟨(R u96 Z1658 96),Z5849,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2617 113),Z6940,(R u113 Z2617 113),(R u113 Z2617 113)⟩,Z3613⟩⟩,⟨⟨⟨Z183,Z3859,Z183,Z183⟩,⟨Z1154,Z5272,Z1154,Z1154⟩,⟨Z2030,Z6120,Z2030,Z2030⟩,⟨Z2958,(R Z7306 u75 75),Z2958,Z2958⟩⟩,⟨⟨Z365,Z4501,Z365,Z365⟩,⟨(R u89 (R u74 Z1343 74) 89),Z5441,(R u89 (R u74 Z1343 74) 89),(R u89 (R u74 Z1343 74) 89)⟩,⟨(R u48 Z2255 48),Z6414,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R Z3180 u54 54),Z7538,(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩,⟨⟨Z679,Z4839,Z679,Z679⟩,⟨(R u96 Z1557 96),Z5727,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2431 112),Z6790,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3436⟩,⟨⟨Z979,Z5132,Z979,Z979⟩,⟨Z1799,Z5869,Z1799,Z1799⟩,⟨Z2674,Z6970,Z2674,Z2674⟩,Z3645⟩⟩,⟨⟨⟨Z257,Z3877,Z257,Z257⟩,⟨(R u85 Z1188 85),Z5309,(R u85 Z1188 85),(R u85 Z1188 85)⟩,⟨(R u112 Z2070 112),(R Z6240 u75 75),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z2995,(R Z7367 u75 75),Z2995,Z2995⟩⟩,⟨⟨(R u74 Z499 74),Z4681,(R u74 Z499 74),(R u74 Z499 74)⟩,⟨(R u32 Z1419 32),Z5543,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2302,Z6592,Z2302,Z2302⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7612,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z741,Z4911,Z741,Z741⟩,⟨(R u96 Z1600 96),Z5752,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2472 112),Z6852,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3489⟩,⟨⟨Z1010,Z5178,Z1010,Z1010⟩,⟨(R u34 Z1830 34),(R Z5966 u75 75),(R u34 Z1830 34),(R u34 Z1830 34)⟩,⟨(R u118 Z2779 118),(R Z7055 u75 75),(R u118 Z2779 118),(R u118 Z2779 118)⟩,Z3703⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3793,(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨Z1037,Z5217,Z1037,Z1037⟩,⟨Z1924,(R Z6038 u75 75),Z1924,Z1924⟩,⟨Z2820,Z7094,Z2820,Z2820⟩⟩,⟨⟨Z304,Z4101,Z304,Z304⟩,⟨(R u96 Z1241 96),Z5368,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2159 u10 10),Z6314,(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨(R Z3103 u123 123),Z7417,(R Z3103 u123 123),(R Z3103 u123 123)⟩⟩,⟨⟨(R Z588 u10 10),Z4763,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R (R Z1488 u21 21) u25 25),Z5597,(R (R Z1488 u21 21) u25 25),(R (R Z1488 u21 21) u25 25)⟩,⟨(R u48 Z2352 48),Z6722,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3331,Z7820,Z3331,Z3331⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5057,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u96 Z1646 96),Z5816,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R Z6918 u75 75),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117),(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u117 117)⟩,Z3538⟩⟩,⟨⟨⟨Z161,Z3831,Z161,Z161⟩,⟨(R u85 Z1124 85),Z5255,(R u85 Z1124 85),(R u85 Z1124 85)⟩,⟨(R u101 Z2004 101),Z6090,(R u101 Z2004 101),(R u101 Z2004 101)⟩,⟨(R Z2866 u54 54),Z7159,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z343,Z4345,Z343,Z343⟩,⟨(R (R Z1328 u10 10) u25 25),Z5405,(R (R Z1328 u10 10) u25 25),(R (R Z1328 u10 10) u25 25)⟩,⟨Z2217,Z6366,Z2217,Z2217⟩,⟨Z3132,Z7485,Z3132,Z3132⟩⟩,⟨⟨(R Z640 u9 9),Z4795,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R u32 Z1523 32),Z5695,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R u112 Z2390 112),(R Z6764 u75 75),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3393⟩,⟨⟨(R Z933 u81 81),Z5083,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),Z5854,(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1735 u2 2) u33 33) 34) u50 50)⟩,⟨Z2646,Z6946,Z2646,Z2646⟩,Z3617⟩⟩,⟨⟨⟨Z187,Z3863,Z187,Z187⟩,⟨(R Z1169 u21 21),Z5286,(R Z1169 u21 21),(R Z1169 u21 21)⟩,⟨(R u48 Z2039 48),Z6144,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7314 u75 75),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4537,Z377,Z377⟩,⟨(R u74 Z1350 74),Z5491,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u112 Z2269 112),Z6426,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u118 Z3189 118),Z7551,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩,⟨⟨(R Z697 u10 10),Z4849,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R u96 Z1561 96),Z5738,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2435 112),Z6799,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3445⟩,⟨⟨(R Z984 u81 81),Z5139,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1810,Z5879,Z1810,Z1810⟩,⟨Z2678,Z7006,Z2678,Z2678⟩,Z3654⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3881,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨Z1199,Z5333,Z1199,Z1199⟩,⟨(R u112 Z2076 112),(R Z6260 u75 75),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u59 Z3005 59),(R Z7382 u75 75),(R u59 Z3005 59),(R u59 Z3005 59)⟩⟩,⟨⟨(R u74 Z503 74),Z4697,(R u74 Z503 74),(R u74 Z503 74)⟩,⟨(R u32 Z1430 32),Z5550,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R Z2317 u37 37),Z6632,(R Z2317 u37 37),(R Z2317 u37 37)⟩,⟨(R u112 (R u96 Z3300 96) 112),Z7619,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z749,Z4927,Z749,Z749⟩,⟨(R u96 Z1604 96),Z5767,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2476 112),Z6865,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3496⟩,⟨⟨Z1015,Z5186,Z1015,Z1015⟩,⟨Z1843,Z5978,Z1843,Z1843⟩,⟨(R u118 (R Z2783 u117 117) 118),(R Z7064 u75 75),(R u118 (R Z2783 u117 117) 118),(R u118 (R Z2783 u117 117) 118)⟩,Z3716⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3801,(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨Z1041,Z5229,Z1041,Z1041⟩,⟨(R u118 (R u101 Z1953 101) 118),Z6048,(R u118 (R u101 Z1953 101) 118),(R u118 (R u101 Z1953 101) 118)⟩,⟨Z2830,Z7103,Z2830,Z2830⟩⟩,⟨⟨Z314,Z4205,Z314,Z314⟩,⟨(R u96 Z1247 96),Z5376,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2183 u98 98),Z6326,(R Z2183 u98 98),(R Z2183 u98 98)⟩,⟨Z3108,Z7454,Z3108,Z3108⟩⟩,⟨⟨(R u74 Z606 74),Z4772,(R u74 Z606 74),(R u74 Z606 74)⟩,⟨(R u89 (R u85 Z1503 85) 89),Z5649,(R u89 (R u85 Z1503 85) 89),(R u89 (R u85 Z1503 85) 89)⟩,⟨(R u48 Z2362 48),Z6728,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3339⟩,⟨⟨(R (R Z906 u2 2) u50 50),Z5063,(R (R Z906 u2 2) u50 50),(R (R Z906 u2 2) u50 50)⟩,⟨(R u96 Z1650 96),Z5826,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6926 u75 75),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩,Z3564⟩⟩,⟨⟨⟨Z172,Z3848,Z172,Z172⟩,⟨(R u118 (R u85 Z1128 85) 118),Z5261,(R u118 (R u85 Z1128 85) 118),(R u118 (R u85 Z1128 85) 118)⟩,⟨(R u101 Z2015 101),(R Z6108 u75 75),(R u101 Z2015 101),(R u101 Z2015 101)⟩,⟨Z2891,Z7169,Z2891,Z2891⟩⟩,⟨⟨(R Z348 u69 69),Z4401,(R Z348 u69 69),(R Z348 u69 69)⟩,⟨(R u89 Z1335 89),Z5412,(R u89 Z1335 89),(R u89 Z1335 89)⟩,⟨(R (R Z2238 u75 75) u123 123),Z6378,(R (R Z2238 u75 75) u123 123),(R (R Z2238 u75 75) u123 123)⟩,⟨Z3147,Z7495,Z3147,Z3147⟩⟩,⟨⟨Z654,Z4816,Z654,Z654⟩,⟨(R u32 Z1533 32),Z5704,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2406 48),(R Z6775 u75 75),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3399⟩,⟨⟨(R Z958 u51 51),Z5104,(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1770,Z5859,Z1770,Z1770⟩,⟨(R (R Z2650 u50 50) u51 51),Z6955,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3632⟩⟩,⟨⟨⟨Z191,Z3868,Z191,Z191⟩,⟨(R Z1174 u21 21),Z5293,(R Z1174 u21 21),(R Z1174 u21 21)⟩,⟨(R u48 Z2047 48),Z6156,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2979,(R Z7323 u75 75),Z2979,Z2979⟩⟩,⟨⟨Z400,Z4617,Z400,Z400⟩,⟨(R u59 Z1380 59),Z5508,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨(R u112 Z2279 112),Z6440,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u59 Z3222 59),Z7561,(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨Z721,Z4865,Z721,Z721⟩,⟨(R u32 Z1576 32),Z5743,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2458 48),Z6809,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3452⟩,⟨⟨Z989,Z5145,Z989,Z989⟩,⟨(R Z1814 u97 97),Z5938,(R Z1814 u97 97),(R Z1814 u97 97)⟩,⟨(R (R (R Z2705 u21 21) u37 37) u54 54),Z7019,(R (R (R Z2705 u21 21) u37 37) u54 54),(R (R (R Z2705 u21 21) u37 37) u54 54)⟩,Z3675⟩⟩,⟨⟨⟨Z288,Z3977,Z288,Z288⟩,⟨(R u32 Z1210 32),Z5337,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z6272 u75 75),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),(R Z7392 u75 75),(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩⟩,⟨⟨(R u74 (R Z507 u73 73) 74),Z4717,(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1444 96),Z5564,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u101 Z2332 101),Z6652,(R u101 Z2332 101),(R u101 Z2332 101)⟩,⟨Z3317,Z7629,Z3317,Z3317⟩⟩,⟨⟨Z774,Z4992,Z774,Z774⟩,⟨(R u96 Z1608 96),Z5775,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2480 112),Z6873,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3503⟩,⟨⟨Z1021,Z5192,Z1021,Z1021⟩,⟨Z1854,Z6002,Z1854,Z1854⟩,⟨Z2789,Z7069,Z2789,Z2789⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z126 65),Z3823,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z5233,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨(R u118 (R u101 Z1960 101) 118),Z6067,(R u118 (R u101 Z1960 101) 118),(R u118 (R u101 Z1960 101) 118)⟩,⟨(R Z2834 u117 117),Z7139,(R Z2834 u117 117),(R Z2834 u117 117)⟩⟩,⟨⟨(R Z321 u3 3),Z4233,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u89 Z1293 89),Z5380,(R u89 Z1293 89),(R u89 Z1293 89)⟩,⟨Z2202,Z6338,Z2202,Z2202⟩,⟨Z3115,Z7460,Z3115,Z3115⟩⟩,⟨⟨Z621,Z4779,Z621,Z621⟩,⟨(R u89 (R u85 Z1509 85) 89),Z5666,(R u89 (R u85 Z1509 85) 89),(R u89 (R u85 Z1509 85) 89)⟩,⟨(R u112 Z2376 112),Z6734,(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3357⟩,⟨⟨Z921,Z5067,Z921,Z921⟩,⟨(R u96 Z1654 96),Z5836,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2604 113),Z6932,(R u113 Z2604 113),(R u113 Z2604 113)⟩,Z3574⟩⟩,⟨⟨⟨Z176,Z3854,Z176,Z176⟩,⟨Z1133,Z5266,Z1133,Z1133⟩,⟨(R u101 Z2019 101),Z6114,(R u101 Z2019 101),(R u101 Z2019 101)⟩,⟨(R u113 Z2936 113),(R Z7298 u75 75),(R u113 Z2936 113),(R u113 Z2936 113)⟩⟩,⟨⟨Z353,Z4449,Z353,Z353⟩,⟨(R u89 (R u74 Z1339 74) 89),Z5416,(R u89 (R u74 Z1339 74) 89),(R u89 (R u74 Z1339 74) 89)⟩,⟨(R u48 Z2243 48),Z6390,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3156 u117 117),Z7532,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩,⟨⟨(R Z668 u69 69),Z4823,(R Z668 u69 69),(R Z668 u69 69)⟩,⟨(R u96 Z1547 96),Z5713,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2411 48),Z6784,(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3430⟩,⟨⟨Z967,Z5116,Z967,Z967⟩,⟨(R (R (R Z1791 u3 3) u33 33) u51 51),Z5863,(R (R (R Z1791 u3 3) u33 33) u51 51),(R (R (R Z1791 u3 3) u33 33) u51 51)⟩,⟨Z2670,Z6964,Z2670,Z2670⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3873,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1181,Z5304,Z1181,Z1181⟩,⟨(R u112 Z2061 112),(R Z6234 u75 75),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2989,(R Z7331 u75 75),Z2989,Z2989⟩⟩,⟨⟨Z405,Z4645,Z405,Z405⟩,⟨(R (R Z1411 u75 75) u123 123),Z5526,(R (R Z1411 u75 75) u123 123),(R (R Z1411 u75 75) u123 123)⟩,⟨(R u112 Z2286 112),Z6578,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R Z3260 u123 123),Z7599,(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨Z737,Z4902,Z737,Z737⟩,⟨(R u32 Z1580 32),Z5747,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2466 48),Z6815,(R u48 Z2466 48),(R u48 Z2466 48)⟩,Z3458⟩,⟨⟨Z996,Z5156,Z996,Z996⟩,⟨(R u34 Z1820 34),Z5954,(R u34 Z1820 34),(R u34 Z1820 34)⟩,⟨(R u118 Z2775 118),Z7026,(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3684⟩⟩,⟨⟨⟨(R Z294 u69 69),Z4005,(R Z294 u69 69),(R Z294 u69 69)⟩,⟨(R u32 Z1218 32),Z5354,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2112,(R Z6284 u75 75),Z2112,Z2112⟩,⟨Z3052,Z7402,Z3052,Z3052⟩⟩,⟨⟨Z518,Z4734,Z518,Z518⟩,⟨(R u96 Z1451 96),Z5571,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u101 Z2338 101),Z6692,(R u101 Z2338 101),(R u101 Z2338 101)⟩,⟨Z3321,Z7779,Z3321,Z3321⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5015,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1632 32),Z5779,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2484 112),Z6887,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3510⟩,⟨⟨Z1025,Z5199,Z1025,Z1025⟩,⟨(R Z1868 u98 98),Z6014,(R Z1868 u98 98),(R Z1868 u98 98)⟩,⟨Z2796,Z7078,Z2796,Z2796⟩,Z3763⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3771,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1031,Z5206,Z1031,Z1031⟩,⟨(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),Z6028,(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1920 u69 69) u97 97) 101) u117 117)⟩,⟨Z2807,Z7089,Z2807,Z2807⟩⟩,⟨⟨Z300,Z4029,Z300,Z300⟩,⟨(R u96 Z1235 96),Z5360,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R (R Z2135 u73 73) u97 97),Z6296,(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,⟨(R Z3099 u123 123),Z7410,(R Z3099 u123 123),(R Z3099 u123 123)⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4757,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1466,Z5581,Z1466,Z1466⟩,⟨(R u48 Z2349 48),Z6716,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3326,Z7793,Z3326,Z3326⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5053,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1643 96),Z5788,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2506 113),Z6897,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3533⟩⟩,⟨⟨⟨Z158,Z3828,Z158,Z158⟩,⟨(R (R Z1117 u21 21) u54 54),Z5248,(R (R Z1117 u21 21) u54 54),(R (R Z1117 u21 21) u54 54)⟩,⟨(R Z1999 u37 37),Z6086,(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨Z2840,Z7154,Z2840,Z2840⟩⟩,⟨⟨Z332,Z4289,Z332,Z332⟩,⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z5396,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u59 Z2208 59),Z6350,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨(R Z3126 u57 57),Z7476,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z633,Z4785,Z633,Z633⟩,⟨(R u32 Z1520 32),Z5684,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2387 112),Z6744,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3384⟩,⟨⟨(R Z930 u81 81),Z5072,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨(R u34 Z1723 34),Z5851,(R u34 Z1723 34),(R u34 Z1723 34)⟩,⟨(R Z2626 u123 123),Z6942,(R Z2626 u123 123),(R Z2626 u123 123)⟩,Z3614⟩⟩,⟨⟨⟨Z184,Z3860,Z184,Z184⟩,⟨Z1155,Z5274,Z1155,Z1155⟩,⟨(R u48 Z2032 48),Z6134,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,(R Z7307 u75 75),Z2959,Z2959⟩⟩,⟨⟨Z366,Z4509,Z366,Z366⟩,⟨(R u74 Z1347 74),Z5459,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2259 48),Z6416,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3181,Z7546,Z3181,Z3181⟩⟩,⟨⟨Z680,Z4843,Z680,Z680⟩,⟨(R u96 Z1558 96),Z5733,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2432 112),Z6792,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3437⟩,⟨⟨Z980,Z5133,Z980,Z980⟩,⟨Z1800,Z5870,Z1800,Z1800⟩,⟨Z2675,Z7002,Z2675,Z2675⟩,Z3647⟩⟩,⟨⟨⟨Z261,Z3878,Z261,Z261⟩,⟨(R u85 Z1189 85),Z5311,(R u85 Z1189 85),(R u85 Z1189 85)⟩,⟨(R u112 Z2071 112),(R Z6242 u75 75),(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z2996,(R Z7369 u75 75),Z2996,Z2996⟩⟩,⟨⟨(R u74 Z500 74),Z4685,(R u74 Z500 74),(R u74 Z500 74)⟩,⟨(R u32 Z1424 32),Z5545,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2305,Z6598,Z2305,Z2305⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7614,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z742,Z4915,Z742,Z742⟩,⟨(R u96 Z1601 96),Z5762,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2473 112),Z6853,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3491⟩,⟨⟨Z1011,Z5183,Z1011,Z1011⟩,⟨(R u34 Z1831 34),(R Z5968 u75 75),(R u34 Z1831 34),(R u34 Z1831 34)⟩,⟨(R u118 Z2780 118),(R Z7059 u75 75),(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3704⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3794,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1038,Z5224,Z1038,Z1038⟩,⟨(R u34 Z1937 34),Z6042,(R u34 Z1937 34),(R u34 Z1937 34)⟩,⟨Z2821,Z7098,Z2821,Z2821⟩⟩,⟨⟨Z308,Z4117,Z308,Z308⟩,⟨(R u96 Z1242 96),Z5369,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u74 Z2166 74),Z6316,(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3104,Z7419,Z3104,Z3104⟩⟩,⟨⟨Z590,Z4768,Z590,Z590⟩,⟨(R u89 (R u85 Z1497 85) 89),Z5603,(R u89 (R u85 Z1497 85) 89),(R u89 (R u85 Z1497 85) 89)⟩,⟨(R u48 Z2359 48),Z6724,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3333,Z7822,Z3333,Z3333⟩⟩,⟨⟨Z883,Z5058,Z883,Z883⟩,⟨(R u96 Z1647 96),Z5823,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6919 u75 75),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩,Z3539⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3832,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z5258,(R u118 (R u85 Z1125 85) 118),(R u118 (R u85 Z1125 85) 118)⟩,⟨(R u101 Z2006 101),Z6092,(R u101 Z2006 101),(R u101 Z2006 101)⟩,⟨(R u118 Z2867 118),Z7160,(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z344,Z4349,Z344,Z344⟩,⟨(R Z1329 u25 25),Z5407,(R Z1329 u25 25),(R Z1329 u25 25)⟩,⟨Z2226,Z6368,Z2226,Z2226⟩,⟨Z3138,Z7487,Z3138,Z3138⟩⟩,⟨⟨(R Z643 u9 9),Z4796,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u32 Z1530 32),Z5697,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2403 48),(R Z6765 u75 75),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3394⟩,⟨⟨(R Z934 u81 81),Z5091,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),Z5855,(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1736 u2 2) u33 33) 34) u50 50)⟩,⟨Z2647,Z6950,Z2647,Z2647⟩,Z3618⟩⟩,⟨⟨⟨Z188,Z3864,Z188,Z188⟩,⟨(R Z1170 u21 21),Z5287,(R Z1170 u21 21),(R Z1170 u21 21)⟩,⟨(R u48 Z2041 48),Z6146,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7316 u75 75),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z378,Z4549,Z378,Z378⟩,⟨(R u74 Z1353 74),Z5492,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u112 Z2273 112),Z6428,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u118 Z3201 118),Z7553,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩,⟨⟨(R u74 Z702 74),Z4854,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨(R u32 Z1573 32),Z5740,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2436 112),Z6800,(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3446⟩,⟨⟨(R Z985 u81 81),Z5140,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1811,(R Z5891 u75 75),Z1811,Z1811⟩,⟨Z2679,Z7008,Z2679,Z2679⟩,Z3656⟩⟩,⟨⟨⟨(R Z270 u2 2),Z3884,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨Z1201,Z5334,Z1201,Z1201⟩,⟨Z2083,(R Z6266 u75 75),Z2083,Z2083⟩,⟨(R u59 Z3006 59),(R Z7384 u75 75),(R u59 Z3006 59),(R u59 Z3006 59)⟩⟩,⟨⟨(R u74 Z504 74),Z4701,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u32 Z1431 32),Z5560,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u101 Z2326 101),Z6638,(R u101 Z2326 101),(R u101 Z2326 101)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7620,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z771 u75 75),Z4932,(R Z771 u75 75),(R Z771 u75 75)⟩,⟨(R u96 Z1605 96),Z5770,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2477 112),Z6868,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3498⟩,⟨⟨Z1017,Z5188,Z1017,Z1017⟩,⟨Z1851,Z5980,Z1851,Z1851⟩,⟨(R u118 (R Z2784 u117 117) 118),(R Z7065 u75 75),(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3820,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u85 Z1070 85),Z5230,(R u85 Z1070 85),(R u85 Z1070 85)⟩,⟨(R u101 Z1954 101),Z6050,(R u101 Z1954 101),(R u101 Z1954 101)⟩,⟨Z2831,Z7104,Z2831,Z2831⟩⟩,⟨⟨Z315,Z4209,Z315,Z315⟩,⟨(R u89 Z1281 89),Z5377,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨Z2189,Z6328,Z2189,Z2189⟩,⟨Z3109,Z7455,Z3109,Z3109⟩⟩,⟨⟨(R Z616 u75 75),Z4773,(R Z616 u75 75),(R Z616 u75 75)⟩,⟨(R u89 Z1505 89),Z5651,(R u89 Z1505 89),(R u89 Z1505 89)⟩,⟨(R u48 Z2363 48),Z6730,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3341⟩,⟨⟨(R (R Z907 u2 2) u50 50),Z5064,(R (R Z907 u2 2) u50 50),(R (R Z907 u2 2) u50 50)⟩,⟨(R u96 Z1651 96),Z5827,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u118 (R u113 Z2555 113) 118),(R Z6928 u75 75),(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩,Z3566⟩⟩,⟨⟨⟨Z173,Z3850,Z173,Z173⟩,⟨(R u85 Z1129 85),Z5263,(R u85 Z1129 85),(R u85 Z1129 85)⟩,⟨(R u101 Z2016 101),Z6110,(R u101 Z2016 101),(R u101 Z2016 101)⟩,⟨(R u113 Z2924 113),Z7171,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z349 u69 69),Z4405,(R Z349 u69 69),(R Z349 u69 69)⟩,⟨(R u89 (R u74 Z1336 74) 89),Z5413,(R u89 (R u74 Z1336 74) 89),(R u89 (R u74 Z1336 74) 89)⟩,⟨(R (R Z2239 u75 75) u123 123),Z6380,(R (R Z2239 u75 75) u123 123),(R (R Z2239 u75 75) u123 123)⟩,⟨(R Z3152 u117 117),Z7497,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨Z660,Z4818,Z660,Z660⟩,⟨(R u32 Z1534 32),Z5706,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2407 48),(R Z6778 u75 75),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3424⟩,⟨⟨(R (R Z959 u3 3) u51 51),Z5105,(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨(R (R Z1787 u3 3) u33 33),Z5860,(R (R Z1787 u3 3) u33 33),(R (R Z1787 u3 3) u33 33)⟩,⟨(R (R Z2651 u50 50) u51 51),Z6956,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3633⟩⟩,⟨⟨⟨Z192,Z3869,Z192,Z192⟩,⟨(R u85 Z1175 85),Z5298,(R u85 Z1175 85),(R u85 Z1175 85)⟩,⟨(R u48 Z2048 48),Z6160,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2984,(R Z7325 u75 75),Z2984,Z2984⟩⟩,⟨⟨Z401,Z4625,Z401,Z401⟩,⟨(R Z1381 u25 25),Z5514,(R Z1381 u25 25),(R Z1381 u25 25)⟩,⟨(R u112 Z2280 112),Z6446,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨(R u59 Z3228 59),Z7563,(R u59 Z3228 59),(R u59 Z3228 59)⟩⟩,⟨⟨Z724,Z4867,Z724,Z724⟩,⟨(R u32 Z1577 32),Z5744,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2461 48),Z6811,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3454⟩,⟨⟨Z990,Z5146,Z990,Z990⟩,⟨(R Z1815 u97 97),Z5942,(R Z1815 u97 97),(R Z1815 u97 97)⟩,⟨(R u118 Z2772 118),Z7021,(R u118 Z2772 118),(R u118 Z2772 118)⟩,Z3677⟩⟩,⟨⟨⟨Z289,Z3981,Z289,Z289⟩,⟨(R u32 Z1212 32),Z5338,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z6278 u75 75),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),(R Z7394 u75 75),(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩⟩,⟨⟨(R u74 (R Z508 u73 73) 74),Z4725,(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1445 96),Z5565,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2334,Z6660,Z2334,Z2334⟩,⟨Z3318,Z7631,Z3318,Z3318⟩⟩,⟨⟨(R Z775 u75 75),Z5001,(R Z775 u75 75),(R Z775 u75 75)⟩,⟨(R u32 Z1627 32),Z5776,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2481 112),Z6878,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3505⟩,⟨⟨Z1022,Z5194,Z1022,Z1022⟩,⟨(R Z1865 u98 98),Z6004,(R Z1865 u98 98),(R Z1865 u98 98)⟩,⟨Z2790,Z7073,Z2790,Z2790⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z3824,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z5234,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1977,Z6074,Z1977,Z1977⟩,⟨(R Z2835 u117 117),Z7141,(R Z2835 u117 117),(R Z2835 u117 117)⟩⟩,⟨⟨(R Z322 u3 3),Z4237,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z5381,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u59 Z2203 59),Z6340,(R u59 Z2203 59),(R u59 Z2203 59)⟩,⟨Z3119,Z7468,Z3119,Z3119⟩⟩,⟨⟨Z622,Z4780,Z622,Z622⟩,⟨(R u89 (R u85 Z1510 85) 89),Z5668,(R u89 (R u85 Z1510 85) 89),(R u89 (R u85 Z1510 85) 89)⟩,⟨(R u112 Z2377 112),Z6735,(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3359⟩,⟨⟨Z922,Z5068,Z922,Z922⟩,⟨(R u96 Z1655 96),Z5837,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2605 113),Z6933,(R u113 Z2605 113),(R u113 Z2605 113)⟩,Z3575⟩⟩,⟨⟨⟨Z177,Z3855,Z177,Z177⟩,⟨Z1138,Z5267,Z1138,Z1138⟩,⟨Z2020,Z6115,Z2020,Z2020⟩,⟨(R u113 (R u89 Z2937 89) 113),(R Z7301 u75 75),(R u113 (R u89 Z2937 89) 113),(R u113 (R u89 Z2937 89) 113)⟩⟩,⟨⟨Z354,Z4465,Z354,Z354⟩,⟨(R u89 Z1340 89),Z5417,(R u89 Z1340 89),(R u89 Z1340 89)⟩,⟨(R u48 Z2248 48),Z6392,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3157 u117 117),Z7533,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩,⟨⟨(R (R Z669 u69 69) u73 73),Z4824,(R (R Z669 u69 69) u73 73),(R (R Z669 u69 69) u73 73)⟩,⟨(R u96 Z1548 96),Z5714,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u112 Z2428 112),Z6786,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3432⟩,⟨⟨Z968,Z5122,Z968,Z968⟩,⟨Z1796,Z5865,Z1796,Z1796⟩,⟨Z2671,Z6965,Z2671,Z2671⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3874,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u85 Z1185 85),Z5305,(R u85 Z1185 85),(R u85 Z1185 85)⟩,⟨(R u112 Z2064 112),(R Z6236 u75 75),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2991,(R Z7363 u75 75),Z2991,Z2991⟩⟩,⟨⟨(R u74 Z496 74),Z4669,(R u74 Z496 74),(R u74 Z496 74)⟩,⟨Z1413,Z5529,Z1413,Z1413⟩,⟨(R u112 Z2287 112),Z6580,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3261,Z7601,Z3261,Z3261⟩⟩,⟨⟨Z738,Z4903,Z738,Z738⟩,⟨(R u32 Z1581 32),Z5749,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2468 48),Z6817,(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3460⟩,⟨⟨Z999,Z5160,Z999,Z999⟩,⟨(R u34 Z1821 34),Z5956,(R u34 Z1821 34),(R u34 Z1821 34)⟩,⟨(R u118 Z2776 118),Z7031,(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3697⟩⟩,⟨⟨⟨(R Z295 u69 69),Z4009,(R Z295 u69 69),(R Z295 u69 69)⟩,⟨(R u32 Z1219 32),Z5355,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2121,(R Z6290 u75 75),Z2121,Z2121⟩,⟨(R u59 Z3054 59),Z7404,(R u59 Z3054 59),(R u59 Z3054 59)⟩⟩,⟨⟨Z519,Z4741,Z519,Z519⟩,⟨(R u96 Z1452 96),Z5572,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u101 Z2339 101),Z6700,(R u101 Z2339 101),(R u101 Z2339 101)⟩,⟨Z3322,Z7781,Z3322,Z3322⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5016,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1633 32),Z5782,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2485 112),Z6888,(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3512⟩,⟨⟨Z1027,Z5200,Z1027,Z1027⟩,⟨Z1869,Z6016,Z1869,Z1869⟩,⟨Z2797,Z7081,Z2797,Z2797⟩,Z3764⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),Z3773,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨Z1035,Z5207,Z1035,Z1035⟩,⟨(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),Z6030,(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117),(R (R u101 (R (R Z1922 u69 69) u97 97) 101) u117 117)⟩,⟨(R Z2813 u51 51),Z7091,(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z302,Z4045,Z302,Z302⟩,⟨(R u96 Z1236 96),Z5362,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨Z2136,Z6298,Z2136,Z2136⟩,⟨(R Z3100 u123 123),Z7414,(R Z3100 u123 123),(R Z3100 u123 123)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4758,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1482,Z5585,Z1482,Z1482⟩,⟨(R u48 Z2350 48),Z6717,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3327,Z7795,Z3327,Z3327⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5055,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1644 96),Z5813,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2508 113),Z6898,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3534⟩⟩,⟨⟨⟨Z159,Z3829,Z159,Z159⟩,⟨(R (R Z1119 u21 21) u54 54),Z5252,(R (R Z1119 u21 21) u54 54),(R (R Z1119 u21 21) u54 54)⟩,⟨(R Z2000 u37 37),Z6088,(R Z2000 u37 37),(R Z2000 u37 37)⟩,⟨(R Z2864 u54 54),Z7155,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z333,Z4293,Z333,Z333⟩,⟨Z1307,Z5399,Z1307,Z1307⟩,⟨(R u59 Z2209 59),Z6351,(R u59 Z2209 59),(R u59 Z2209 59)⟩,⟨(R Z3130 u57 57),Z7478,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨Z634,Z4787,Z634,Z634⟩,⟨(R u32 Z1521 32),Z5692,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2388 112),Z6745,(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3385⟩,⟨⟨(R Z931 u81 81),Z5077,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨(R (R u34 (R Z1733 u33 33) 34) u50 50),Z5852,(R (R u34 (R Z1733 u33 33) 34) u50 50),(R (R u34 (R Z1733 u33 33) 34) u50 50)⟩,⟨Z2628,Z6943,Z2628,Z2628⟩,Z3615⟩⟩,⟨⟨⟨Z185,Z3861,Z185,Z185⟩,⟨Z1165,Z5276,Z1165,Z1165⟩,⟨(R u48 Z2035 48),Z6136,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R Z7311 u75 75),Z2962,Z2962⟩⟩,⟨⟨Z372,Z4529,Z372,Z372⟩,⟨Z1348,Z5467,Z1348,Z1348⟩,⟨(R u48 Z2260 48),Z6422,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u54 54),Z7548,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩,⟨⟨(R Z693 u10 10),Z4846,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R u96 Z1559 96),Z5735,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2433 112),Z6793,(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3439⟩,⟨⟨Z982,Z5137,Z982,Z982⟩,⟨Z1808,Z5871,Z1808,Z1808⟩,⟨Z2676,Z7003,Z2676,Z2676⟩,Z3649⟩⟩,⟨⟨⟨Z262,Z3879,Z262,Z262⟩,⟨(R u85 Z1190 85),Z5312,(R u85 Z1190 85),(R u85 Z1190 85)⟩,⟨(R u112 Z2073 112),(R Z6244 u75 75),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z2997,(R Z7377 u75 75),Z2997,Z2997⟩⟩,⟨⟨(R u74 Z501 74),Z4689,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u32 Z1425 32),Z5547,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2311,Z6600,Z2311,Z2311⟩,⟨(R u48 (R u32 Z3283 32) 48),Z7615,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z747,Z4916,Z747,Z747⟩,⟨(R u96 Z1602 96),Z5764,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2474 112),Z6855,(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3493⟩,⟨⟨Z1012,Z5184,Z1012,Z1012⟩,⟨(R u34 Z1833 34),Z5970,(R u34 Z1833 34),(R u34 Z1833 34)⟩,⟨(R u118 (R Z2781 u117 117) 118),(R Z7061 u75 75),(R u118 (R Z2781 u117 117) 118),(R u118 (R Z2781 u117 117) 118)⟩,Z3706⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3799,(R u74 (R u65 Z66 65) 74),(R u74 (R u65 Z66 65) 74)⟩,⟨Z1039,Z5225,Z1039,Z1039⟩,⟨(R u34 Z1942 34),Z6044,(R u34 Z1942 34),(R u34 Z1942 34)⟩,⟨Z2822,Z7100,Z2822,Z2822⟩⟩,⟨⟨Z309,Z4169,Z309,Z309⟩,⟨(R u96 Z1244 96),Z5370,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u74 Z2169 74),Z6322,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3105,Z7420,Z3105,Z3105⟩⟩,⟨⟨(R Z591 u10 10),Z4770,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u89 Z1498 89),Z5616,(R u89 Z1498 89),(R u89 Z1498 89)⟩,⟨(R u48 Z2360 48),Z6725,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3335,Z7829,Z3335,Z3335⟩⟩,⟨⟨Z894,Z5059,Z894,Z894⟩,⟨(R u96 Z1648 96),Z5824,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u113 Z2550 113),(R Z6923 u75 75),(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3540⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3842,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u85 Z1126 85),Z5259,(R u85 Z1126 85),(R u85 Z1126 85)⟩,⟨(R u101 Z2007 101),Z6098,(R u101 Z2007 101),(R u101 Z2007 101)⟩,⟨(R u118 Z2878 118),Z7162,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z346,Z4389,Z346,Z346⟩,⟨(R (R Z1330 u10 10) u25 25),Z5408,(R (R Z1330 u10 10) u25 25),(R (R Z1330 u10 10) u25 25)⟩,⟨(R Z2236 u123 123),Z6374,(R Z2236 u123 123),(R Z2236 u123 123)⟩,⟨Z3141,Z7492,Z3141,Z3141⟩⟩,⟨⟨(R Z644 u9 9),Z4798,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u32 Z1531 32),Z5701,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2404 48),(R Z6770 u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3395⟩,⟨⟨Z936,Z5097,Z936,Z936⟩,⟨(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),Z5856,(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50),(R (R u34 (R (R Z1737 u2 2) u33 33) 34) u50 50)⟩,⟨Z2648,Z6952,Z2648,Z2648⟩,Z3619⟩⟩,⟨⟨⟨Z189,Z3866,Z189,Z189⟩,⟨(R Z1171 u21 21),Z5288,(R Z1171 u21 21),(R Z1171 u21 21)⟩,⟨(R u48 Z2044 48),Z6148,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7317 u75 75),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z379,Z4569,Z379,Z379⟩,⟨Z1360,Z5505,Z1360,Z1360⟩,⟨(R u112 Z2274 112),Z6434,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3207,Z7554,Z3207,Z3207⟩⟩,⟨⟨(R u74 Z703 74),Z4860,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1574 32),Z5741,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2437 112),Z6802,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3447⟩,⟨⟨(R Z986 u81 81),Z5143,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨(R Z1812 u97 97),Z5895,(R Z1812 u97 97),(R Z1812 u97 97)⟩,⟨Z2680,Z7016,Z2680,Z2680⟩,Z3658⟩⟩,⟨⟨⟨Z285,Z3886,Z285,Z285⟩,⟨(R u32 Z1206 32),Z5335,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2084,(R Z6268 u75 75),Z2084,Z2084⟩,⟨(R u59 Z3009 59),(R Z7385 u75 75),(R u59 Z3009 59),(R u59 Z3009 59)⟩⟩,⟨⟨(R u74 Z505 74),Z4705,(R u74 Z505 74),(R u74 Z505 74)⟩,⟨(R u32 Z1432 32),Z5562,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u101 Z2329 101),Z6640,(R u101 Z2329 101),(R u101 Z2329 101)⟩,⟨(R u112 (R u96 Z3309 96) 112),Z7622,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R Z772 u75 75),Z4942,(R Z772 u75 75),(R Z772 u75 75)⟩,⟨(R u96 Z1606 96),Z5773,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2478 112),Z6870,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3500⟩,⟨⟨Z1018,Z5189,Z1018,Z1018⟩,⟨Z1852,Z5994,Z1852,Z1852⟩,⟨(R u118 (R Z2785 u117 117) 118),(R Z7067 u75 75),(R u118 (R Z2785 u117 117) 118),(R u118 (R Z2785 u117 117) 118)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z3821,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z5231,(R u85 (R (R Z1089 u69 69) u81 81) 85),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨(R u118 (R u101 Z1958 101) 118),Z6065,(R u118 (R u101 Z1958 101) 118),(R u118 (R u101 Z1958 101) 118)⟩,⟨Z2832,Z7106,Z2832,Z2832⟩⟩,⟨⟨Z316,Z4221,Z316,Z316⟩,⟨(R u89 Z1284 89),Z5378,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨Z2193,Z6334,Z2193,Z2193⟩,⟨Z3113,Z7457,Z3113,Z3113⟩⟩,⟨⟨Z618,Z4774,Z618,Z618⟩,⟨(R u85 Z1506 85),Z5652,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨(R u48 Z2364 48),(R Z6732 u75 75),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3351⟩,⟨⟨(R (R Z908 u2 2) u50 50),Z5065,(R (R Z908 u2 2) u50 50),(R (R Z908 u2 2) u50 50)⟩,⟨(R u96 Z1652 96),Z5832,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u113 Z2557 113),(R Z6929 u75 75),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3569⟩⟩,⟨⟨⟨Z174,Z3852,Z174,Z174⟩,⟨(R u118 (R u85 Z1130 85) 118),Z5264,(R u118 (R u85 Z1130 85) 118),(R u118 (R u85 Z1130 85) 118)⟩,⟨(R u101 Z2017 101),Z6112,(R u101 Z2017 101),(R u101 Z2017 101)⟩,⟨(R u113 Z2927 113),(R Z7293 u75 75),(R u113 Z2927 113),(R u113 Z2927 113)⟩⟩,⟨⟨(R Z350 u69 69),Z4417,(R Z350 u69 69),(R Z350 u69 69)⟩,⟨(R u89 Z1337 89),Z5414,(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨(R (R Z2240 u75 75) u123 123),Z6386,(R (R Z2240 u75 75) u123 123),(R (R Z2240 u75 75) u123 123)⟩,⟨(R Z3153 u117 117),Z7498,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R Z665 u69 69) u73 73),Z4820,(R (R Z665 u69 69) u73 73),(R (R Z665 u69 69) u73 73)⟩,⟨(R u32 Z1535 32),Z5707,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2409 48),Z6779,(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3427⟩,⟨⟨(R (R Z960 u3 3) u51 51),Z5107,(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨(R (R (R Z1788 u3 3) u33 33) u51 51),Z5861,(R (R (R Z1788 u3 3) u33 33) u51 51),(R (R (R Z1788 u3 3) u33 33) u51 51)⟩,⟨(R (R Z2652 u50 50) u51 51),Z6958,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3635⟩⟩,⟨⟨⟨Z193,Z3870,Z193,Z193⟩,⟨(R u85 Z1177 85),Z5302,(R u85 Z1177 85),(R u85 Z1177 85)⟩,⟨(R u48 Z2050 48),Z6166,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2985,(R Z7328 u75 75),Z2985,Z2985⟩⟩,⟨⟨Z403,Z4629,Z403,Z403⟩,⟨(R u89 Z1388 89),Z5520,(R u89 Z1388 89),(R u89 Z1388 89)⟩,⟨(R u112 Z2281 112),Z6448,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3235,Z7565,Z3235,Z3235⟩⟩,⟨⟨Z735,Z4877,Z735,Z735⟩,⟨(R u32 Z1578 32),Z5745,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2462 48),Z6812,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3455⟩,⟨⟨Z992,Z5147,Z992,Z992⟩,⟨(R Z1817 u97 97),Z5943,(R Z1817 u97 97),(R Z1817 u97 97)⟩,⟨(R u118 Z2773 118),Z7023,(R u118 Z2773 118),(R u118 Z2773 118)⟩,Z3679⟩⟩,⟨⟨⟨Z292,Z3993,Z292,Z292⟩,⟨(R u32 Z1215 32),Z5339,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R Z6280 u75 75),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),(R Z7396 u75 75),(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z4729,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1446 96),Z5569,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u101 Z2335 101),Z6664,(R u101 Z2335 101),(R u101 Z2335 101)⟩,⟨Z3319,Z7776,Z3319,Z3319⟩⟩,⟨⟨Z777,Z5002,Z777,Z777⟩,⟨(R u32 Z1628 32),Z5777,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2482 112),Z6880,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3506⟩,⟨⟨Z1023,Z5197,Z1023,Z1023⟩,⟨(R Z1866 u98 98),Z6006,(R Z1866 u98 98),(R Z1866 u98 98)⟩,⟨Z2791,Z7075,Z2791,Z2791⟩,Z3761⟩⟩⟩,⟨⟨⟨⟨(R u65 Z130 65),Z3825,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z5236,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1984,Z6076,Z1984,Z1984⟩,⟨(R Z2836 u117 117),Z7142,(R Z2836 u117 117),(R Z2836 u117 117)⟩⟩,⟨⟨(R Z323 u3 3),Z4241,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R u89 (R Z1302 u81 81) 89),Z5391,(R u89 (R Z1302 u81 81) 89),(R u89 (R Z1302 u81 81) 89)⟩,⟨Z2204,Z6346,Z2204,Z2204⟩,⟨Z3120,Z7470,Z3120,Z3120⟩⟩,⟨⟨Z627,Z4781,Z627,Z627⟩,⟨(R u89 Z1511 89),Z5669,(R u89 Z1511 89),(R u89 Z1511 89)⟩,⟨(R u112 Z2378 112),Z6739,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3373⟩,⟨⟨Z923,Z5069,Z923,Z923⟩,⟨(R u96 Z1656 96),Z5844,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2613 113),Z6937,(R u113 Z2613 113),(R u113 Z2613 113)⟩,Z3577⟩⟩,⟨⟨⟨Z179,Z3856,Z179,Z179⟩,⟨(R u118 Z1140 118),Z5269,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2022,Z6116,Z2022,Z2022⟩,⟨(R u113 (R u89 Z2939 89) 113),(R Z7303 u75 75),(R u113 (R u89 Z2939 89) 113),(R u113 (R u89 Z2939 89) 113)⟩⟩,⟨⟨Z356,Z4489,Z356,Z356⟩,⟨(R u89 (R u74 Z1341 74) 89),Z5436,(R u89 (R u74 Z1341 74) 89),(R u89 (R u74 Z1341 74) 89)⟩,⟨(R u48 Z2249 48),Z6398,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨Z3158,Z7535,Z3158,Z3158⟩⟩,⟨⟨(R (R Z670 u69 69) u73 73),Z4825,(R (R Z670 u69 69) u73 73),(R (R Z670 u69 69) u73 73)⟩,⟨(R u96 Z1549 96),Z5720,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u112 Z2429 112),Z6787,(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3433⟩,⟨⟨Z971,Z5127,Z971,Z971⟩,⟨Z1797,Z5867,Z1797,Z1797⟩,⟨Z2672,Z6967,Z2672,Z2672⟩,Z3642⟩⟩,⟨⟨⟨Z247,Z3875,Z247,Z247⟩,⟨(R u85 Z1186 85),Z5306,(R u85 Z1186 85),(R u85 Z1186 85)⟩,⟨(R u112 Z2065 112),(R Z6238 u75 75),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z2993,(R Z7364 u75 75),Z2993,Z2993⟩⟩,⟨⟨(R u74 Z497 74),Z4673,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u32 Z1414 32),Z5531,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2292,Z6586,Z2292,Z2292⟩,⟨(R Z3262 u123 123),Z7602,(R Z3262 u123 123),(R Z3262 u123 123)⟩⟩,⟨⟨Z739,Z4904,Z739,Z739⟩,⟨(R u32 Z1582 32),Z5750,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2469 48),Z6849,(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3465⟩,⟨⟨Z1001,Z5167,Z1001,Z1001⟩,⟨(R u34 Z1822 34),Z5958,(R u34 Z1822 34),(R u34 Z1822 34)⟩,⟨(R u118 Z2777 118),Z7035,(R u118 Z2777 118),(R u118 Z2777 118)⟩,Z3699⟩⟩,⟨⟨⟨(R Z296 u69 69),Z4013,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u32 Z1221 32),Z5357,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R (R Z2131 u73 73) u97 97),(R Z6292 u75 75),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,⟨(R u59 Z3055 59),Z7405,(R u59 Z3055 59),(R u59 Z3055 59)⟩⟩,⟨⟨Z522,Z4745,Z522,Z522⟩,⟨(R u96 Z1456 96),Z5573,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2340,Z6708,Z2340,Z2340⟩,⟨Z3323,Z7784,Z3323,Z3323⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5018,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u32 Z1636 32),Z5784,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2487 112),Z6892,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3527⟩,⟨⟨Z1028,Z5203,Z1028,Z1028⟩,⟨(R Z1870 u98 98),Z6018,(R Z1870 u98 98),(R Z1870 u98 98)⟩,⟨Z2801,Z7082,Z2801,Z2801⟩,Z3765⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p32935 ok32935)
