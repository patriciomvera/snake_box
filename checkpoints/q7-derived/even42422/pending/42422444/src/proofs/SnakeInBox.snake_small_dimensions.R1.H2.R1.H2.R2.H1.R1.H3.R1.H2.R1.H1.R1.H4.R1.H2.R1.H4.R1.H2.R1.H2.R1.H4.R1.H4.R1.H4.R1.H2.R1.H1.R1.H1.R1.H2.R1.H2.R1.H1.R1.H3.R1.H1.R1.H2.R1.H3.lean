import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s27084 : Store4 := (node (node (node (node (node (node (lf 548869) (lf 1116985074618228776) (lf 548869) (lf 548869)) (node (lf 1466419) (lf 9371873817837565493278) (lf 1466419) (lf 1466419)) (node (lf 14027432137) (lf 945863679390810145) (lf 14027432137) (lf 14027432137)) (node (lf 69827377979483) (lf 1062931982814380054) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 14161436819) (lf 8043618164838932889616) (lf 14161436819) (lf 14161436819)) (node (lf 12416639157) (lf 9372026947921477763116) (lf 12416639157) (lf 12416639157)) (node (lf 8120901717) (lf 8707664918298619166728) (lf 8120901717) (lf 8120901717)) (node (lf 3482023) (lf 9002893903664964468772) (lf 3482023) (lf 3482023))) (node (node (lf 8043492070650799079562) (lf 8043591147639215128600) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12819292335) (lf 7822320309438543102010) (lf 12819292335) (lf 12819292335)) (node (lf 14832803997) (lf 111063828348996) (lf 14832803997) (lf 14832803997)) (node (lf 3522875) (lf 909834884250943556) (lf 3522875) (lf 3522875))) (node (node (lf 161631833538599) (lf 8855220867485170778140) (lf 161631833538599) (lf 161631833538599)) (node (lf 1486230763086635074) (lf 2105448) (lf 1486230763086635074) (lf 1486230763086635074)) (node (lf 139104396091565) (lf 7748542316153569624078) (lf 139104396091565) (lf 139104396091565)) (lf 3309935))) (node (node (node (lf 110511187435657) (lf 1135002771931029550) (lf 110511187435657) (lf 110511187435657)) (node (lf 93091568025198314593337380) (lf 6715425583125804515368) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 117661972979858) (lf 141303082745960) (lf 117661972979858) (lf 117661972979858)) (node (lf 138555311210682) (lf 84669374971930) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 1237015) (lf 6420178589958019465240) (lf 1237015) (lf 1237015)) (node (lf 67623924949019) (lf 7600959373956556062766) (lf 67623924949019) (lf 67623924949019)) (node (lf 51133398278219) (lf 134149948997646) (lf 51133398278219) (lf 51133398278219)) (node (lf 3408153) (lf 945853783786012710) (lf 3408153) (lf 3408153))) (node (node (lf 52228882915351) (lf 8043618169236979400728) (lf 52228882915351) (lf 52228882915351)) (node (lf 2105535) (lf 9372081006510169096264) (lf 2105535) (lf 2105535)) (node (lf 17114587355) (lf 137453047332946) (lf 17114587355) (lf 17114587355)) (node (lf 3457353) (lf 8707809069770579001418) (lf 3457353) (lf 3457353))) (node (node (lf 3959808045) (lf 9150566931048665137180) (lf 3959808045) (lf 3959808045)) (node (lf 100344827939109294114947140) (lf 141296774479886) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 1974385) (lf 6567734527049943171094) (lf 1974385) (lf 1974385)) (lf 3424633))) (node (node (node (lf 43433863667727) (lf 1080976068271767619) (lf 43433863667727) (lf 43433863667727)) (node (lf 16443154597) (lf 8043618178033072422952) (lf 16443154597) (lf 16443154597)) (node (lf 121510330785989) (lf 9127116808) (lf 121510330785989) (lf 121510330785989)) (node (lf 9445872510601273245884) (lf 9002893898167406329882) (lf 9445872510601273245884) (lf 9445872510601273245884))) (node (node (lf 963870386017198226) (lf 6641584554839210524696) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8389107771) (lf 9371927869829187059758) (lf 8389107771) (lf 8389107771)) (node (lf 121510733373595) (lf 115459056353306) (lf 121510733373595) (lf 121510733373595)) (node (lf 3408159) (lf 1062964968028782630) (lf 3408159) (lf 3408159))) (node (node (lf 8191210140627843104918) (lf 9298086838244058185752) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 46734412161093) (lf 10805641224) (lf 46734412161093) (lf 46734412161093)) (node (lf 1827025) (lf 693632410490978318) (lf 1827025) (lf 1827025)) (lf 3195219)) (node (node (lf 1433647) (lf 6862963501421172195358) (lf 1433647) (lf 1433647)) (node (lf 1695823) (lf 1157554856941944858) (lf 1695823) (lf 1695823)) (node (lf 1675407239156768852) (lf 738672809643114518) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 3539325))) (node (node (node (lf 97316511015049) (lf 1135039055815114819) (lf 97316511015049) (lf 97316511015049)) (node (lf 855785096552530070) (lf 7527055302971760164908) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 52232641470487) (lf 693629116787933192) (lf 52232641470487) (lf 52232641470487)) (node (lf 2105585) (lf 1062939679260983332) (lf 2105585) (lf 2105585))) (node (node (lf 1270064576834273307) (lf 6641611576436974796824) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 16980091037) (lf 9150422830154240180278) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 13153894438) (lf 6241869909) (lf 6241869909)) (node (lf 3244331) (lf 909824988646293554) (lf 3244331) (lf 3244331))) (node (node (lf 29140078338053) (lf 7895918118056491204636) (lf 29140078338053) (lf 29140078338053)) (node (lf 1646665) (lf 17248239642) (lf 1646665) (lf 1646665)) (node (lf 62129453998121) (lf 945833992576614414) (lf 62129453998121) (lf 62129453998121)) (lf 3514795)) (node (node (lf 3288703017) (lf 7527109338470707314718) (lf 3288703017) (lf 3288703017)) (node (lf 999913480378728590) (lf 111061479538726) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 8523538487) (lf 9002812831175090257942) (lf 8523538487) (lf 8523538487)) (lf 837755297094647836)))) (node (node (node (node (lf 2483101701) (lf 1135001672419401772) (lf 2483101701) (lf 2483101701)) (node (lf 168229171806259) (lf 8855419026968287068190) (lf 168229171806259) (lf 168229171806259)) (node (lf 14027399313) (lf 1062957271447273505) (lf 14027399313) (lf 14027399313)) (node (lf 1702429936701104218) (lf 7231862351899992031258) (lf 1702429936701104218) (lf 1702429936701104218))) (node (node (lf 12147990675) (lf 5829873772398985314328) (lf 12147990675) (lf 12147990675)) (node (lf 12416622761) (lf 7600878309163263246382) (lf 12416622761) (lf 12416622761)) (node (lf 8120901657) (lf 945830695518486536) (lf 8120901657) (lf 8120901657)) (node (lf 3211535) (lf 909817292064899108) (lf 3211535) (lf 3211535))) (node (node (lf 8043618172539877081226) (lf 7527091320773662916632) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 17114325167) (lf 8043699252721969889338) (lf 17114325167) (lf 17114325167)) (node (lf 1826911) (lf 134153572876356) (lf 1826911) (lf 1826911)) (node (lf 3440961) (lf 8707809066472044118084) (lf 3440961) (lf 3440961))) (node (node (lf 57727112241161) (lf 9371765730346996776988) (lf 57727112241161) (lf 57727112241161)) (node (lf 113813212455051) (lf 16375881844) (lf 113813212455051) (lf 113813212455051)) (node (lf 138554573168812) (lf 9002920913168100835342) (lf 138554573168812) (lf 138554573168812)) (lf 3457393))) (node (node (node (lf 109961364504713) (lf 954863182198366262) (lf 109961364504713) (lf 109961364504713)) (node (lf 12416622771) (lf 7896017203845363302440) (lf 12416622771) (lf 12416622771)) (node (lf 48933972369477) (lf 137449758998632) (lf 48933972369477) (lf 48933972369477)) (node (lf 68727329366109) (lf 7231925402294775332890) (lf 68727329366109) (lf 68727329366109))) (node (node (lf 47832447049751) (lf 7379409281792660979736) (lf 47832447049751) (lf 47832447049751)) (node (lf 138001528610995) (lf 9150485876150976970798) (lf 138001528610995) (lf 138001528610995)) (node (lf 67626341195803) (lf 10066640918) (lf 67626341195803) (lf 67626341195803)) (node (lf 3522841) (lf 1125997771565187110) (lf 3522841) (lf 3522841))) (node (node (lf 34636696838159) (lf 7527172385566955733016) (lf 34636696838159) (lf 34636696838159)) (node (lf 2105533) (lf 9372081008709192351820) (lf 2105533) (lf 2105533)) (node (lf 14967038111) (lf 15838593132) (lf 14967038111) (lf 14967038111)) (node (lf 3195211) (lf 111058057232458) (lf 3195211) (lf 3195211))) (node (node (lf 19998916654) (lf 6346436652957855711262) (lf 19998916654) (lf 19998916654)) (node (lf 114912724082885) (lf 1157559254183215118) (lf 114912724082885) (lf 114912724082885)) (node (lf 111225898279995991730552880) (lf 693636812966674454) (lf 111225898279995991730552880) (lf 111225898279995991730552880)) (lf 3539321))) (node (node (node (lf 87420906365067) (lf 963883575726948419) (lf 87420906365067) (lf 87420906365067)) (node (lf 3825655859) (lf 7896107275837910876200) (lf 3825655859) (lf 3825655859)) (node (lf 14295916741) (lf 115457848393736) (lf 14295916741) (lf 14295916741)) (node (lf 115457138711704186097745982) (lf 9224317877447106904090) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 84628054252200188107210760) (lf 7527028270378879615000) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 4094009373) (lf 9372080992216517935150) (lf 4094009373) (lf 4094009373)) (node (lf 122610245066907) (lf 137449289236506) (lf 122610245066907) (lf 122610245066907)) (node (lf 3326245) (lf 137447141605414) (lf 3326245) (lf 3326245))) (node (node (lf 270367) (lf 9150548914451132366872) (lf 270367) (lf 270367)) (node (lf 11953868503918561476612) (lf 88519813152776) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 1810641) (lf 9224065669270903930894) (lf 1810641) (lf 1810641)) (lf 3342675)) (node (node (lf 7449468967) (lf 7379481342685233922078) (lf 7449468967) (lf 7449468967)) (node (lf 61028197556239) (lf 1157562553523453978) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104933028053) (lf 909809593067290646) (lf 139104933028053) (lf 139104933028053)) (lf 3539327))) (node (node (node (lf 936845490254913678) (lf 1144052852273938499) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 104465954168982) (lf 9297942734051098345516) (lf 104465954168982) (lf 104465954168982)) (node (lf 14564384979) (lf 7748371176069194350600) (lf 14564384979) (lf 14564384979)) (node (lf 3219847) (lf 7453286336677250744356) (lf 3219847) (lf 3219847))) (node (node (lf 102815008792731) (lf 7527055291976643887128) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228341791) (lf 8043681236124437119030) (lf 4228341791) (lf 4228341791)) (node (lf 6241820749) (lf 15838576678) (lf 6241820749) (lf 6241820749)) (node (lf 3440941) (lf 8707809056576439468082) (lf 3440941) (lf 3440941))) (node (node (lf 1315079681447600132) (lf 9297870667660967264284) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 12101532535098593320968) (lf 311329) (lf 12101532535098593320968) (lf 12101532535098593320968)) (node (lf 1621357445551554600) (lf 7453286324582622838798) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3228003)) (node (node (lf 7583703081) (lf 9150422816960100646942) (lf 7583703081) (lf 7583703081)) (node (lf 7583965263) (lf 17247830054) (lf 7583965263) (lf 7583965263)) (node (lf 205617130815542) (lf 882787997316579350) (lf 205617130815542) (lf 205617130815542)) (lf 837756396606275614)))) (node (node (node (node (lf 1122313) (lf 900815587818102830) (lf 1122313) (lf 1122313)) (node (lf 100067639189650) (lf 9372026940224896368670) (lf 100067639189650) (lf 100067639189650)) (node (lf 12470404365078758056002) (lf 1157540566511796298) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 140204713140443) (lf 8707601877799440515098) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14295474329) (lf 6715317487938654404632) (lf 14295474329) (lf 14295474329)) (node (lf 16711622825) (lf 9371765740242601426990) (lf 16711622825) (lf 16711622825)) (node (lf 14564384921) (lf 9529769998) (lf 14564384921) (lf 14564384921)) (node (lf 3457297) (lf 945846089083928612) (lf 3457297) (lf 3457297))) (node (node (lf 10478164998020239958042) (lf 8043600154838469885976) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 499761) (lf 9150566947541339553850) (lf 499761) (lf 499761)) (node (lf 6376054863) (lf 129755928952906) (lf 6376054863) (lf 6376054863)) (node (lf 3547567) (lf 107759522349124) (lf 3547567) (lf 3547567))) (node (node (lf 97318121808009) (lf 8043618171436002656284) (lf 97318121808009) (lf 97318121808009)) (node (lf 113263389532298) (lf 725162012908371982) (lf 113263389532298) (lf 113263389532298)) (node (lf 69826572574799) (lf 945833994456023054) (lf 69826572574799) (lf 69826572574799)) (lf 3277173))) (node (node (node (lf 10403045515) (lf 900822184887869498) (lf 10403045515) (lf 10403045515)) (node (lf 134702859460787) (lf 7822239234749645635624) (lf 134702859460787) (lf 134702859460787)) (node (lf 64327135158341) (lf 1126029660020228204) (lf 64327135158341) (lf 64327135158341)) (node (lf 139105067245805) (lf 8707664928194223816730) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 1252047979033116695) (lf 7895918115857467949080) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 9224227824150620029082) (lf 8855364992568851546158) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 67626072629275) (lf 10067181590) (lf 67626072629275) (lf 67626072629275)) (node (lf 3293467) (lf 1062957271447273510) (lf 3293467) (lf 3293467))) (node (node (lf 87421577519247) (lf 8043681219631762702360) (lf 87421577519247) (lf 87421577519247)) (node (lf 1450145) (lf 9372026969911710318676) (lf 1450145) (lf 1450145)) (node (lf 9371950412022486253726) (lf 675618011981463566) (lf 9371950412022486253726) (lf 9371950412022486253726)) (node (lf 3342667) (lf 9224435001823744327762) (lf 3342667) (lf 3342667))) (node (node (lf 7315365933) (lf 6862945487022662680606) (lf 7315365933) (lf 7315365933)) (node (lf 130306960629963) (lf 909815645481811990) (lf 130306960629963) (lf 130306960629963)) (node (lf 140753663525040) (lf 9224065673668950442006) (lf 140753663525040) (lf 140753663525040)) (lf 3277179))) (node (node (node (lf 927837190414786698) (lf 1135020364117164099) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 4228309043) (lf 9150512894450206359592) (lf 4228309043) (lf 4228309043)) (node (lf 134705007206597) (lf 6051171642093026263048) (lf 134705007206597) (lf 134705007206597)) (node (lf 2105473) (lf 1062934181837635610) (lf 2105473) (lf 2105473))) (node (node (lf 12416393353) (lf 8043537104443686584344) (lf 12416393353) (lf 12416393353)) (node (lf 12685107373) (lf 7822320306140008218676) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 111061680865316) (lf 120410684874907) (lf 120410684874907)) (node (lf 3260711) (lf 7748515314347014651954) (lf 3260711) (lf 3260711))) (node (node (lf 1319071) (lf 9372080980121890029592) (lf 1319071) (lf 1319071)) (node (lf 13691846853) (lf 1157559253780561928) (lf 13691846853) (lf 13691846853)) (node (lf 2105561) (lf 7748371179367729233934) (lf 2105561) (lf 2105561)) (lf 3424599)) (node (node (lf 61026049777679) (lf 8855220868584682405918) (lf 61026049777679) (lf 61026049777679)) (node (lf 12322920488879407095822) (lf 801730902282879012) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 138555110105300) (lf 1098960780235423766) (lf 138555110105300) (lf 138555110105300)) (lf 927820693310562320))) (node (node (node (lf 1269907) (lf 8043483056850111528976) (lf 1269907) (lf 1269907)) (node (lf 3825655849) (lf 8043618180232095678508) (lf 3825655849) (lf 3825655849)) (node (lf 122609976631447) (lf 9224110701968642834440) (lf 122609976631447) (lf 122609976631447)) (node (lf 3285391) (lf 801730901007810596) (lf 3285391) (lf 3285391))) (node (node (lf 120407060603019) (lf 8043564126041450856472) (lf 120407060603019) (lf 120407060603019)) (node (lf 8523341879) (lf 9371900852629469298742) (lf 8523341879) (lf 8523341879)) (node (lf 6241755165) (lf 107764085456946) (lf 6241755165) (lf 6241755165)) (node (lf 3227955) (lf 1062947375842918450) (lf 3227955) (lf 3227955))) (node (node (lf 11544101029) (lf 7600815248872875294748) (lf 11544101029) (lf 11544101029)) (node (lf 13490495625) (lf 11946696754) (lf 13490495625) (lf 13490495625)) (node (lf 68727060930605) (lf 801718806379905038) (lf 68727060930605) (lf 68727060930605)) (lf 3178857)) (node (node (lf 11879702673) (lf 7822320294045380313118) (lf 11879702673) (lf 11879702673)) (node (lf 5436448785) (lf 134151224066086) (lf 5436448785) (lf 5436448785)) (node (lf 8121032761) (lf 9224254824853300346902) (lf 8121032761) (lf 8121032761)) (lf 981871586225709086)))) (node (node (node (node (lf 22541666164741) (lf 963865983540813870) (lf 22541666164741) (lf 22541666164741)) (node (lf 64325255864371) (lf 6715398561528040243240) (lf 64325255864371) (lf 64325255864371)) (node (lf 120410953392339) (lf 141301337882706) (lf 120410953392339) (lf 120410953392339)) (node (lf 139654890217690) (lf 801725399423041562) (lf 139654890217690) (lf 139654890217690))) (node (node (lf 116558702772370) (lf 7895909108658213191704) (lf 116558702772370) (lf 116558702772370)) (node (lf 4228341811) (lf 9150422825756193669166) (lf 4228341811) (lf 4228341811)) (node (lf 16711885001) (lf 115458251046926) (lf 16711885001) (lf 16711885001)) (node (lf 3211543) (lf 1062939679395774500) (lf 3211543) (lf 3211543))) (node (node (lf 990895282853224602) (lf 9371765728147973521432) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 1564861) (lf 9150539933640156676168) (lf 1564861) (lf 1564861)) (node (lf 6375989279) (lf 14093713490) (lf 6375989279) (lf 6375989279)) (node (lf 3342661) (lf 1098986069003452484) (lf 3342661) (lf 3342661))) (node (node (lf 96768365985928) (lf 9371783744745506291740) (lf 96768365985928) (lf 96768365985928)) (node (lf 59928820162635) (lf 141296773939214) (lf 59928820162635) (lf 59928820162635)) (node (lf 1648386740367253582) (lf 1062927584767868942) (lf 1648386740367253582) (lf 1648386740367253582)) (lf 3277175))) (node (node (node (lf 1171471) (lf 1144016568389754938) (lf 1171471) (lf 1171471)) (node (lf 12416622757) (lf 9371765736944066543656) (lf 12416622757) (lf 12416622757)) (node (lf 12544308438262711230532) (lf 78074452492296) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 139105067180221) (lf 7748515301152875118618) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 118209782145171) (lf 9297870665461944008728) (lf 118209782145171) (lf 118209782145171)) (node (lf 1548349) (lf 9150548926545760272430) (lf 1548349) (lf 1548349)) (node (lf 121510733439179) (lf 10335076378) (lf 121510733439179) (lf 121510733439179)) (node (lf 3440925) (lf 111057654333478) (lf 3440925) (lf 3440925))) (node (node (lf 105014031999119) (lf 9371846792941266337816) (lf 105014031999119) (lf 105014031999119)) (node (lf 565315) (lf 9372063014101892137072) (lf 565315) (lf 565315)) (node (lf 663585) (lf 675618016410648590) (lf 663585) (lf 663585)) (lf 3539277)) (node (node (lf 103365905588388) (lf 8043537107742221467678) (lf 103365905588388) (lf 103365905588388)) (node (lf 1062963875027697860) (lf 1157522971104264218) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 68727597867093) (lf 7453223278585886048278) (lf 68727597867093) (lf 68727597867093)) (lf 3416479))) (node (node (node (lf 44531361898505) (lf 1144031961552699459) (lf 44531361898505) (lf 44531361898505)) (node (lf 4228309031) (lf 9372026945722454507560) (lf 4228309031) (lf 4228309031)) (node (lf 1761367) (lf 6567716504954852261896) (lf 1761367) (lf 1761367)) (node (lf 1056881) (lf 882795691481808932) (lf 1056881) (lf 1056881))) (node (node (lf 50029859676187) (lf 9371702677753190219800) (lf 50029859676187) (lf 50029859676187)) (node (lf 12685058205) (lf 9372026952319524274228) (lf 12685058205) (lf 12685058205)) (node (lf 8191345281055680184474) (lf 11006754852) (lf 8191345281055680184474) (lf 8191345281055680184474)) (node (lf 3457321) (lf 9224254840246463135794) (lf 3457321) (lf 3457321))) (node (node (lf 1351717) (lf 6862900449926877265948) (lf 1351717) (lf 1351717)) (node (lf 1695945) (lf 17248206870) (lf 1695945) (lf 1695945)) (node (lf 9445732885817342951584) (lf 9224110705267177717774) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3408225)) (node (node (lf 104465417232526) (lf 8855256897381701435422) (lf 104465417232526) (lf 104465417232526)) (node (lf 14966972619) (lf 141299189956646) (lf 14966972619) (lf 14966972619)) (node (lf 1135043461982617780) (lf 7748434234160559046678) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 1143993478645571600))) (node (node (node (lf 12013723795) (lf 7895990169053459496976) (lf 12013723795) (lf 12013723795)) (node (lf 8120639541) (lf 9150485875051465343020) (lf 8120639541) (lf 8120639541)) (node (lf 1777753) (lf 1062924286098194440) (lf 1777753) (lf 1777753)) (node (lf 3350935) (lf 7748515306650433257508) (lf 3350935) (lf 3350935))) (node (node (lf 102815008776331) (lf 6715425574329711493144) (lf 102815008776331) (lf 102815008776331)) (node (lf 12819325111) (lf 9371927874227233570870) (lf 12819325111) (lf 12819325111)) (node (lf 16980353243) (lf 129754318340146) (lf 16980353243) (lf 16980353243)) (node (lf 3375413) (lf 1125997771565678642) (lf 3375413) (lf 3375413))) (node (node (lf 1324087980348211239) (lf 8043555121041219354652) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 119310502109321) (lf 13557309514) (lf 119310502109321) (lf 119310502109321)) (node (lf 1639378441600868396) (lf 882783599270068238) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3162479)) (node (node (lf 16174686381) (lf 9298059819944828796958) (lf 16174686381) (lf 16174686381)) (node (lf 14027448525) (lf 1157554858552557618) (lf 14027448525) (lf 14027448525)) (node (lf 1153058410180837560) (lf 9224281846451064619030) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 783718698635870248))))) (node (node (node (node (node (lf 17314627588) (lf 783720897659125804) (lf 17314627588) (lf 17314627588)) (node (lf 32439284441139) (lf 8043735266125826129950) (lf 32439284441139) (lf 32439284441139)) (node (lf 16174948557) (lf 945863682545041476) (lf 16174948557) (lf 16174948557)) (node (lf 69827377979451) (lf 9224434968838395494422) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 10537345171) (lf 8043708236831480463376) (lf 10537345171) (lf 10537345171)) (node (lf 12416639145) (lf 9372080991117006307372) (lf 12416639145) (lf 12416639145)) (node (lf 5973385241) (lf 7453367386077380771848) (lf 5973385241) (lf 5973385241)) (node (lf 3514795) (lf 9224254832549881741348) (lf 3514795) (lf 3514795))) (node (node (lf 8043618172539944263826) (lf 9150395792063801491480) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 12819292319) (lf 7896107285733515526202) (lf 12819292319) (lf 12819292319)) (node (lf 16980353229) (lf 115461874925636) (lf 16980353229) (lf 16980353229)) (node (lf 3350935) (lf 9002920942854914785348) (lf 3350935) (lf 3350935))) (node (node (lf 1384489) (lf 9371729701549977747484) (lf 1384489) (lf 1384489)) (node (lf 1486237360156401730) (lf 17248911468) (lf 1486237360156401730) (lf 1486237360156401730)) (node (lf 132507057627309) (lf 909805197034340366) (lf 132507057627309) (lf 132507057627309)) (lf 3342703))) (node (node (node (lf 110512261177481) (lf 1144009971319988270) (lf 110512261177481) (lf 110512261177481)) (node (lf 11363716799950966136882) (lf 7379508369780556333096) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 119860996235410) (lf 10805428328) (lf 119860996235410) (lf 119860996235410)) (node (lf 139654822838458) (lf 84669777625114) (lf 139654822838458) (lf 139654822838458))) (node (node (lf 30238650343447) (lf 6641539518842936737816) (lf 30238650343447) (lf 30238650343447)) (node (lf 8254873627) (lf 7822320302841473335342) (lf 8254873627) (lf 8254873627)) (node (lf 51133398278171) (lf 137448483930126) (lf 51133398278171) (lf 51133398278171)) (node (lf 3424537) (lf 97863514603558) (lf 3424537) (lf 3424537))) (node (node (lf 34636696870927) (lf 9150422813661565763608) (lf 34636696870927) (lf 34636696870927)) (node (lf 1548473) (lf 8855365009061525962828) (lf 1548473) (lf 1548473)) (node (lf 14967070879) (lf 15838576744) (lf 14967070879) (lf 14967070879)) (node (lf 3490121) (lf 945866979804856394) (lf 3490121) (lf 3490121))) (node (node (lf 163831125229612) (lf 9298140883638609985564) (lf 163831125229612) (lf 163831125229612)) (node (lf 12249052440094493458500) (lf 1157554856136638478) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856946281) (lf 7231817313704694988822) (lf 62129856946281) (lf 62129856946281)) (lf 3449251))) (node (node (node (lf 1215997190170869775) (lf 1135019264605519939) (lf 1215997190170869775) (lf 1215997190170869775)) (node (lf 9002857885867424759972) (lf 7527172394363048755240) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 134705007206611) (lf 97865662087176) (lf 134705007206611) (lf 134705007206611)) (node (lf 2089087) (lf 9224254827052323602458) (lf 2089087) (lf 2089087))) (node (node (lf 963870386419851410) (lf 6715371531134182948888) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094074925) (lf 9150666020136072118318) (lf 4094074925) (lf 4094074925)) (node (lf 138003542139035) (lf 10335617050) (lf 138003542139035) (lf 138003542139035)) (node (lf 3178789) (lf 115456103563302) (lf 3178789) (lf 3178789))) (node (node (lf 8191210140627843104910) (lf 9371873814539030609944) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 46734412128261) (lf 17248092168) (lf 46734412128261) (lf 46734412128261)) (node (lf 2105567) (lf 6567734522651896659982) (lf 2105567) (lf 2105567)) (lf 3227987)) (node (node (lf 7449485359) (lf 7379472335485979164702) (lf 7449485359) (lf 7449485359)) (node (lf 61028331806795) (lf 141297579835418) (lf 61028331806795) (lf 61028331806795)) (node (lf 1675407239156768820) (lf 9224110709665224228886) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 3359103))) (node (node (node (lf 114908697059465) (lf 1144046255204073539) (lf 114908697059465) (lf 114908697059465)) (node (lf 104465954169010) (lf 7600842279266732589100) (lf 104465954169010) (lf 104465954169010)) (node (lf 5839151127) (lf 9224065665972369047560) (lf 5839151127) (lf 5839151127)) (node (lf 3162371) (lf 90167335764004) (lf 3162371) (lf 3162371))) (node (node (lf 1270064576834289691) (lf 6715398552731947221016) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1564735) (lf 9371783759039157452854) (lf 1564735) (lf 1564735)) (node (lf 6241869901) (lf 13556596774) (lf 6241869901) (lf 6241869901)) (node (lf 3260715) (lf 9002920932959310135346) (lf 3260715) (lf 3260715))) (node (node (lf 1315079681447624741) (lf 8043492070646436053020) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 57729259970569) (lf 11006148641) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 78072707858446) (lf 66527500509225) (lf 66527500509225)) (lf 3539297)) (node (node (lf 3288702993) (lf 7600896314765679738910) (lf 3288702993) (lf 3288702993)) (node (lf 1712209) (lf 141300800765990) (lf 1712209) (lf 1712209)) (node (lf 205617131094102) (lf 9224173760060007530518) (lf 205617131094102) (lf 205617131094102)) (lf 981870486714081308)))) (node (node (node (node (lf 4630585349) (lf 1144008871808360492) (lf 4630585349) (lf 4630585349)) (node (lf 102816619602099) (lf 9150566932148176764958) (lf 102816619602099) (lf 102816619602099)) (node (lf 16174948497) (lf 1157554859760517188) (lf 16174948497) (lf 16174948497)) (node (lf 1702429936701104186) (lf 7453223280784909303834) (lf 1702429936701104186) (lf 1702429936701104186))) (node (node (lf 14295474323) (lf 6198808653873847435288) (lf 14295474323) (lf 14295474323)) (node (lf 12416622745) (lf 7896026214343152943150) (lf 12416622745) (lf 12416622745)) (node (lf 14564384981) (lf 82472901722126) (lf 14564384981) (lf 14564384981)) (node (lf 3244303) (lf 9002920925262728740900) (lf 3244303) (lf 3244303))) (node (node (lf 1286173) (lf 7600878297068635340824) (lf 1286173) (lf 1286173)) (node (lf 17114325151) (lf 8043708259921224646714) (lf 17114325151) (lf 17114325151)) (node (lf 6376087639) (lf 137452107808836) (lf 6376087639) (lf 6376087639)) (node (lf 3473729) (lf 945863681269973060) (lf 3473729) (lf 3473729))) (node (node (lf 57727112224777) (lf 7379535384781250838556) (lf 57727112224777) (lf 57727112224777)) (node (lf 120410282221707) (lf 17248977012) (lf 120410282221707) (lf 120410282221707)) (node (lf 131957301805228) (lf 9224281842053018107918) (lf 131957301805228) (lf 131957301805228)) (lf 3482023))) (node (node (node (lf 109962438246537) (lf 1116992771199623222) (lf 109962438246537) (lf 109962438246537)) (node (lf 134702591025331) (lf 8043591156435308150824) (lf 134702591025331) (lf 134702591025331)) (node (lf 64327403610195) (lf 141304022384744) (lf 64327403610195) (lf 64327403610195)) (node (lf 114852675792889672658288700) (lf 7453286331179692605466) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 1252030385236410391) (lf 7526983234382605828120) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 138001260109979) (lf 9298059828740921819182) (lf 138001260109979) (lf 138001260109979)) (node (lf 67626072694859) (lf 97866601611286) (lf 67626072694859) (lf 67626072694859)) (node (lf 3195163) (lf 909834881834975270) (lf 3195163) (lf 3195163))) (node (node (lf 52228882882575) (lf 7600959361861928157208) (lf 52228882882575) (lf 52228882882575)) (node (lf 1515697) (lf 9298239990318203011150) (lf 1515697) (lf 1515697)) (node (lf 17114587343) (lf 16375513198) (lf 17114587343) (lf 17114587343)) (node (lf 3244363) (lf 1098989367538335818) (lf 3244363) (lf 3244363))) (node (node (lf 1417261) (lf 6420223629252828135454) (lf 1417261) (lf 1417261)) (node (lf 130306155323595) (lf 1157562552718147598) (lf 130306155323595) (lf 130306155323595)) (node (lf 111225898279994892218925104) (lf 8707556839604143472662) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 3187075))) (node (node (node (lf 113811198713999) (lf 981897974504865859) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825655847) (lf 8043681228427855724584) (lf 3825655847) (lf 3825655847)) (node (lf 16443416787) (lf 9127657480) (lf 16443416787) (lf 16443416787)) (node (lf 140754603163870) (lf 1062934181703385114) (lf 140754603163870) (lf 140754603163870))) (node (node (lf 10330573028833030774792) (lf 7600815246673852039192) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 8389107757) (lf 7379517383576880857140) (lf 8389107757) (lf 8389107757)) (node (lf 138003676356811) (lf 11006165028) (lf 138003676356811) (lf 138003676356811)) (node (lf 3162407) (lf 129749754937382) (lf 3162407) (lf 3162407))) (node (node (lf 270365) (lf 9371909843336049639448) (lf 270365) (lf 270365)) (node (lf 117111747322053) (lf 801729253485199368) (lf 117111747322053) (lf 117111747322053)) (node (lf 2105565) (lf 738668406764765198) (lf 2105565) (lf 2105565)) (lf 3391829)) (node (node (lf 4228243471) (lf 7600842271570151194654) (lf 4228243471) (lf 4228243471)) (node (lf 61029271330831) (lf 90162503909409) (lf 61029271330831) (lf 61029271330831)) (node (lf 139104933028021) (lf 945838390623125526) (lf 139104933028021) (lf 139104933028021)) (lf 711647910458277904))) (node (node (node (lf 7674638256168252850312) (lf 6715299469142098378768) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 104465887019158) (lf 9371729710346070769708) (lf 104465887019158) (lf 104465887019158)) (node (lf 119311441748119) (lf 738665112659066888) (lf 119311441748119) (lf 119311441748119)) (node (lf 3227907) (lf 7748434241857140441124) (lf 3227907) (lf 3227907))) (node (node (lf 120407194837147) (lf 7600842268271616311320) (lf 120407194837147) (lf 120407194837147)) (node (lf 8523341883) (lf 9150485880549023481910) (lf 8523341883) (lf 8523341883)) (node (lf 8389369941) (lf 901158) (lf 8389369941) (lf 8389369941)) (node (lf 3457325) (lf 945853785665323058) (lf 3457325) (lf 3457325))) (node (node (lf 99517413531813) (lf 9371657643955939688476) (lf 99517413531813) (lf 99517413531813)) (node (lf 99135754527527676485861384) (lf 1318950) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1621361843598065704) (lf 7748434229762512535566) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3260771)) (node (node (lf 7583703057) (lf 9297996769550045495326) (lf 7583703057) (lf 7583703057)) (node (lf 5436465169) (lf 141303082745894) (lf 5436465169) (lf 5436465169)) (node (lf 2039929) (lf 8707745990788493377558) (lf 2039929) (lf 2039929)) (lf 918821190502998046)))) (node (node (node (node (lf 13745036271621) (lf 918829986596020270) (lf 13745036271621) (lf 13745036271621)) (node (lf 102266662445202) (lf 7379472340983537303592) (lf 102266662445202) (lf 102266662445202)) (node (lf 1522263958689046594) (lf 111061479784522) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 140204713140411) (lf 738675008666370074) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 14295670937) (lf 6862891440528599253016) (lf 14295670937) (lf 14295670937)) (node (lf 16711622809) (lf 7600896323561772761134) (lf 16711622809) (lf 16711622809)) (node (lf 14564368585) (lf 97866064740366) (lf 14564368585) (lf 14564368585)) (node (lf 3490065) (lf 9224317882944665042980) (lf 3490065) (lf 3490065))) (node (node (lf 1279072875734892573) (lf 8855256894083166552088) (lf 1279072875734892573) (lf 1279072875734892573)) (node (lf 466993) (lf 9298140900131284402234) (lf 466993) (lf 466993)) (node (lf 8523604055) (lf 13556891722) (lf 8523604055) (lf 8523604055)) (node (lf 3178821) (lf 1126007667170279492) (lf 3178821) (lf 3178821))) (node (node (lf 101716168319113) (lf 8855274910680699322396) (lf 101716168319113) (lf 101716168319113)) (node (lf 119860459298954) (lf 725164211931660302) (lf 119860459298954) (lf 119860459298954)) (node (lf 69826572574767) (lf 9002956941965119864846) (lf 69826572574767) (lf 69826572574767)) (lf 3309941))) (node (node (node (lf 13624270987) (lf 918836583665786938) (lf 13624270987) (lf 13624270987)) (node (lf 12148170917) (lf 7896026211044618059816) (lf 12148170917) (lf 12148170917)) (node (lf 12544200349672429731908) (lf 1157562559026380908) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 139105067245789) (lf 801725403449671706) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 100615985504407) (lf 8043492068447412797464) (lf 100615985504407) (lf 100615985504407)) (node (lf 1126004373065261210) (lf 9298086850338686091310) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 104576584825608357357961290) (lf 10067230742) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3326235) (lf 107759522054182) (lf 3326235) (lf 3326235))) (node (node (lf 105014032031887) (lf 8855337958876459368472) (lf 105014032031887) (lf 105014032031887)) (node (lf 2105521) (lf 9372026971011221946454) (lf 2105521) (lf 2105521)) (node (lf 778329) (lf 6567716508253387145230) (lf 778329) (lf 778329)) (node (lf 3391821) (lf 1126015363751723090) (lf 3391821) (lf 3391821))) (node (node (lf 11068532865974057410596) (lf 7379454321087469649950) (lf 11068532865974057410596) (lf 11068532865974057410596)) (node (lf 130306155323589) (lf 1157559254720086038) (lf 130306155323589) (lf 130306155323589)) (node (lf 140753663295664) (lf 738672804811276310) (lf 140753663295664) (lf 140753663295664)) (lf 3342715))) (node (node (node (lf 927837191354318991) (lf 1144027563506122819) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 30239992635415) (lf 7896161319033439420456) (lf 30239992635415) (lf 30239992635415)) (node (lf 14832804037) (lf 6567680476157833232392) (lf 14832804037) (lf 14832804037)) (node (lf 1056895) (lf 9224434971037418749978) (lf 1056895) (lf 1056895))) (node (node (lf 7969822190145161576584) (lf 8855193843688383250456) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12685107357) (lf 7896107282434980642868) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 115459727441956) (lf 138003407855771) (lf 138003407855771)) (node (lf 3309863) (lf 882803390479368242) (lf 3309863) (lf 3309863))) (node (node (lf 1319069) (lf 6198817663272125448220) (lf 1319069) (lf 1319069)) (node (lf 14228717765) (lf 10805690382) (lf 14228717765) (lf 14228717765)) (node (lf 1777825) (lf 738668411193950222) (lf 1777825) (lf 1777825)) (lf 3359067)) (node (node (lf 104465417232526) (lf 7379508364282998194206) (lf 104465417232526) (lf 104465417232526)) (node (lf 14027448523) (lf 882795691481792545) (lf 14027448523) (lf 14027448523)) (node (lf 138555110105268) (lf 1125982378402299926) (lf 138555110105268) (lf 138555110105268)) (lf 954842291477438480))) (node (node (node (lf 1466515) (lf 6862900443329807499280) (lf 1466515) (lf 1466515)) (node (lf 3825655833) (lf 9297996777246626889772) (lf 3825655833) (lf 3825655833)) (node (lf 14430134423) (lf 801715503818391560) (lf 14430134423) (lf 14430134423)) (node (lf 3293443) (lf 9002812838871671652388) (lf 3293443) (lf 3293443))) (node (node (lf 120409073885339) (lf 9150368770466037219352) (lf 120409073885339) (lf 120409073885339)) (node (lf 4228243487) (lf 8855401025763917086774) (lf 4228243487) (lf 4228243487)) (node (lf 8389369885) (lf 111062620389426) (lf 8389369885) (lf 8389369885)) (node (lf 3277107) (lf 97863917699122) (lf 3277107) (lf 3277107))) (node (node (lf 12080971941) (lf 8043537106642709839900) (lf 12080971941) (lf 12080971941)) (node (lf 14027399305) (lf 13154656324) (lf 14027399305) (lf 14027399305)) (node (lf 62129722466349) (lf 9224173755661961019406) (lf 62129722466349) (lf 62129722466349)) (lf 3211625)) (node (node (lf 16174686383) (lf 7896107270340352737310) (lf 16174686383) (lf 16174686383)) (node (lf 7583965257) (lf 137449758998566) (lf 7583965257) (lf 7583965257)) (node (lf 113643749955257345633878072) (lf 7748542320551616135190) (lf 113643749955257345633878072) (lf 113643749955257345633878072)) (lf 1080950779504255006)))) (node (node (node (node (lf 22541666230281) (lf 981880382318731310) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325524299827) (lf 7895990182247599030312) (lf 64325524299827) (lf 64325524299827)) (node (lf 120410953375891) (lf 1157554860700041298) (lf 120410953375891) (lf 120410953375891)) (node (lf 139654890217658) (lf 882790193923670042) (lf 139654890217658) (lf 139654890217658))) (node (node (lf 116560313385106) (lf 8043483061248158040088) (lf 116560313385106) (lf 116560313385106)) (node (lf 4228341787) (lf 9297996778346138517550) (lf 4228341787) (lf 4228341787)) (node (lf 14564270233) (lf 9530310670) (lf 14564270233) (lf 14564270233)) (node (lf 3277079) (lf 1125990074984284196) (lf 3277079) (lf 3277079))) (node (node (lf 1302559) (lf 7379535382582227583000) (lf 1302559) (lf 1302559)) (node (lf 1564857) (lf 9150548940839411433544) (lf 1564857) (lf 1564857)) (node (lf 8523603999) (lf 129756465823826) (lf 8523603999) (lf 8523603999)) (node (lf 3375433) (lf 1126007667170328644) (lf 3375433) (lf 3375433))) (node (node (lf 101166412497032) (lf 8043699236229295472668) (lf 101166412497032) (lf 101166412497032)) (node (lf 51132458688581) (lf 801729253887852558) (lf 51132458688581) (lf 51132458688581)) (node (lf 1648386740367253550) (lf 1125977980356378638) (lf 1648386740367253550) (lf 1648386740367253550)) (lf 3309943))) (node (node (node (lf 25840603766799) (lf 1080973869248479299) (lf 25840603766799) (lf 25840603766799)) (node (lf 134702591025317) (lf 7379535391378320605224) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307530437) (lf 82472499068936) (lf 119311307530437) (lf 119311307530437)) (node (lf 9445872513900345131228) (lf 882790196339834906) (lf 9445872513900345131228) (lf 9445872513900345131228))) (node (node (lf 118209782210711) (lf 9371657641756916432920) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124085) (lf 9371909855430677545006) (lf 4094124085) (lf 4094124085)) (node (lf 138003542139091) (lf 97866870046746) (lf 138003542139091) (lf 138003542139091)) (node (lf 3473693) (lf 111058056986662) (lf 3473693) (lf 3473693))) (node (node (lf 122606218043535) (lf 7896134288639582126104) (lf 122606218043535) (lf 122606218043535)) (node (lf 614467) (lf 9372081028500401651824) (lf 614467) (lf 614467)) (node (lf 106390194915959185433296928) (lf 675618016813301774) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3359055)) (node (node (lf 1062952877965025444) (lf 9150341752166807830558) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815690) (lf 1157536165243994138) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 68727597867061) (lf 7748371183765775745046) (lf 68727597867061) (lf 68727597867061)) (lf 3441021))) (node (node (node (lf 10035389090458612408334) (lf 1080983764853276739) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 4228309015) (lf 9372062974519473537064) (lf 4228309015) (lf 4228309015)) (node (lf 5973401683) (lf 693629111956094984) (lf 5973401683) (lf 5973401683)) (node (lf 2105599) (lf 909817289648685092) (lf 2105599) (lf 2105599))) (node (node (lf 50031738724379) (lf 6420241640352802766872) (lf 50031738724379) (lf 50031738724379)) (node (lf 16980091061) (lf 7379535399074901999670) (lf 16980091061) (lf 16980091061)) (node (lf 9224371956933029675162) (lf 134151425392676) (lf 9224371956933029675162) (lf 9224371956933029675162)) (node (lf 3522857) (lf 7748542335944778924082) (lf 3522857) (lf 3522857))) (node (node (lf 29140078370853) (lf 7379409283991684235292) (lf 29140078370853) (lf 29140078370853)) (node (lf 1761481) (lf 10335035418) (lf 1761481) (lf 1761481)) (node (lf 2900034) (lf 801718802353274894) (lf 2900034) (lf 2900034)) (lf 3440993)) (node (node (lf 104465417232526) (lf 9150404802561591132190) (lf 104465417232526) (lf 104465417232526)) (node (lf 13893197967) (lf 107756703236129) (lf 13893197967) (lf 13893197967)) (node (lf 8523817047) (lf 801723204023762966) (lf 8523817047) (lf 8523817047)) (lf 783709902542848024))) (node (node (node (lf 14161207443) (lf 8043564121643404345360) (lf 14161207443) (lf 14161207443)) (node (lf 3825541145) (lf 9371864818334892130348) (lf 3825541145) (lf 3825541145)) (node (lf 5973401685) (lf 7231925392399170682888) (lf 5973401685) (lf 5973401685)) (node (lf 3375365) (lf 882795693897973796) (lf 3375365) (lf 3375365))) (node (node (lf 120409073868947) (lf 7379508360984463310872) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819325103) (lf 9372026953419035902006) (lf 12819325103) (lf 12819325103)) (node (lf 14832853149) (lf 11946278962) (lf 14832853149) (lf 14832853149)) (node (lf 3391797) (lf 7748542345840383574084) (lf 3391797) (lf 3391797))) (node (node (lf 1324087980348211239) (lf 9297933718055750565916) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 972891882211803272) (lf 17248632906) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 1639371844329504812) (lf 8707745986390446866446) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3211631)) (node (node (lf 11879653521) (lf 8043699237328807100446) (lf 11879653521) (lf 11879653521)) (node (lf 14027448521) (lf 141299190448178) (lf 14027448521) (lf 14027448521)) (node (lf 140754200232120) (lf 945838392099880982) (lf 140754200232120) (lf 140754200232120)) (lf 837761894164414504))))) (node (node (node (node (node (lf 1204363) (lf 918828887084392492) (lf 1204363) (lf 1204363)) (node (lf 168228903354419) (lf 8855401012569777553438) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027432081) (lf 1157540566109143108) (lf 14027432081) (lf 14027432081)) (node (lf 68727731871803) (lf 738675003834531866) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 12147957907) (lf 9372026932528314974224) (lf 12147957907) (lf 12147957907)) (node (lf 12416639129) (lf 7379508373079091216430) (lf 12416639129) (lf 12416639129)) (node (lf 8120901705) (lf 7748542312855034740744) (lf 8120901705) (lf 8120901705)) (node (lf 3547567) (lf 7748542328248197529636) (lf 3547567) (lf 3547567))) (node (node (lf 8043618172539944263818) (lf 6863008534118911098904) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 17114325175) (lf 8043681238323460374586) (lf 17114325175) (lf 17114325175)) (node (lf 14832738461) (lf 13154189380) (lf 14832738461) (lf 14832738461)) (node (lf 3375425) (lf 9224281871739832057924) (lf 3375425) (lf 3375425))) (node (node (lf 22542605918217) (lf 6863008536317934354460) (lf 22542605918217) (lf 22542605918217)) (node (lf 1486237360290619458) (lf 1319022) (lf 1486237360290619458) (lf 1486237360290619458)) (node (lf 139104127393965) (lf 8707773007988211138574) (lf 139104127393965) (lf 139104127393965)) (lf 3408241))) (node (node (node (lf 110512261243017) (lf 819754092724666420) (lf 110512261243017) (lf 110512261243017)) (node (lf 11363716799950966136868) (lf 7600869298665473605672) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 119861130453138) (lf 17247879272) (lf 119861130453138) (lf 119861130453138)) (node (lf 2072701) (lf 1098962979258679322) (lf 2072701) (lf 2072701))) (node (node (lf 47830836387863) (lf 6715326495137909162008) (lf 47830836387863) (lf 47830836387863)) (node (lf 94905178124558541550665754) (lf 7896107279136445759534) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 67626206978075) (lf 84672461881366) (lf 67626206978075) (lf 67626206978075)) (node (lf 3473689) (lf 97863917256742) (lf 3473689) (lf 3473689))) (node (node (lf 52228882915343) (lf 9297996766251510611992) (lf 52228882915343) (lf 52228882915343)) (node (lf 1548465) (lf 9372026965513663807564) (lf 1548465) (lf 1548465)) (node (lf 14967038159) (lf 901224) (lf 14967038159) (lf 14967038159)) (node (lf 3539273) (lf 9002956974950468698186) (lf 3539273) (lf 3539273))) (node (node (lf 19998818348) (lf 9371927859933582409756) (lf 19998818348) (lf 19998818348)) (node (lf 12249124504285802504266) (lf 88520216395790) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 62129856946257) (lf 7453178242589612261398) (lf 62129856946257) (lf 62129856946257)) (lf 3473785))) (node (node (node (lf 1216014783430656015) (lf 1144026463994478659) (lf 1216014783430656015) (lf 1216014783430656015)) (node (lf 1499191) (lf 7600959370658021179432) (lf 1499191) (lf 1499191)) (node (lf 14832804051) (lf 107761266884616) (lf 14832804051) (lf 14832804051)) (node (lf 8523833455) (lf 945840591123136538) (lf 8523833455) (lf 8523833455))) (node (node (lf 1253401) (lf 6862945483724127797272) (lf 1253401) (lf 1253401)) (node (lf 4094074909) (lf 9298239972726016966702) (lf 4094074909) (lf 4094074909)) (node (lf 122610245066955) (lf 10335666202) (lf 122610245066955) (lf 122610245066955)) (node (lf 3227941) (lf 1098993765584617510) (lf 3227941) (lf 3227941))) (node (node (lf 8191210140627843072142) (lf 7896161310237346398232) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 11953832472922519257092) (lf 725162012505718792) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 1826977) (lf 7748326143371455447054) (lf 1826977) (lf 1826977)) (lf 3277139)) (node (node (lf 4228243495) (lf 8043555122140730982430) (lf 4228243495) (lf 4228243495)) (node (lf 61029271330891) (lf 1157559254988521498) (lf 61029271330891) (lf 61029271330891)) (node (lf 1675405039931916340) (lf 801723200399786006) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 3383707))) (node (node (node (lf 114910844559497) (lf 1135043453861691459) (lf 114910844559497) (lf 114910844559497)) (node (lf 855785096552530070) (lf 8043564137036567134252) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 6376054807) (lf 6567779555349635563528) (lf 6376054807) (lf 6376054807)) (node (lf 3187075) (lf 1125990074983694372) (lf 3187075) (lf 3187075))) (node (node (lf 87421711769747) (lf 6862972505321892069400) (lf 87421711769747) (lf 87421711769747)) (node (lf 4228341815) (lf 7822320307239519846454) (lf 4228341815) (lf 4228341815)) (node (lf 8389369947) (lf 14093533222) (lf 8389369947) (lf 8389369947)) (node (lf 3309867) (lf 9224281861844227407922) (lf 3309867) (lf 3309867))) (node (node (lf 1315075283132653572) (lf 8855148809891132719132) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 12101532535098593321028) (lf 11007172644) (lf 12101532535098593321028) (lf 12101532535098593321028)) (node (lf 1621361844068098120) (lf 1125977980355788814) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3162467)) (node (node (lf 7583703085) (lf 8043618172535514284062) (lf 7583703085) (lf 7583703085)) (node (lf 5436465229) (lf 115459526115366) (lf 5436465229) (lf 5436465229)) (node (lf 205617131094070) (lf 7453367393773962166294) (lf 205617131094070) (lf 205617131094070)) (lf 783713201077731358)))) (node (node (node (node (lf 4630814725) (lf 819750794189783086) (lf 4630814725) (lf 4630814725)) (node (lf 837769598330101906) (lf 9298140884738121613342) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 1728595) (lf 141300398407748) (lf 1728595) (lf 1728595)) (node (lf 1702428837122097210) (lf 7748371185964799000602) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 14295670931) (lf 6420169582758764707864) (lf 14295670931) (lf 14295670931)) (node (lf 16711622837) (lf 8855256906177794457646) (lf 16711622837) (lf 16711622837)) (node (lf 14564384969) (lf 84671925010446) (lf 14564384969) (lf 14564384969)) (node (lf 3293455) (lf 9224281854147646013476) (lf 3293455) (lf 3293455))) (node (node (lf 1279055281669775386) (lf 7822239225953552613400) (lf 1279055281669775386) (lf 1279055281669775386)) (node (lf 516153) (lf 8043735281518988918842) (lf 516153) (lf 516153)) (node (lf 8523604059) (lf 115462277578826) (lf 8523604059) (lf 8523604059)) (node (lf 3506497) (lf 9002956971651933814852) (lf 3506497) (lf 3506497))) (node (node (lf 57728185999369) (lf 7527109337371195686940) (lf 57728185999369) (lf 57728185999369)) (node (lf 120410416439435) (lf 16778535034) (lf 120410416439435) (lf 120410416439435)) (node (lf 138554371571884) (lf 945833994053369870) (lf 138554371571884) (lf 138554371571884)) (lf 3506545))) (node (node (node (lf 109962438312073) (lf 1135007169977540662) (lf 109962438312073) (lf 109962438312073)) (node (lf 103915996995749) (lf 7379517376979811090472) (lf 103915996995749) (lf 103915996995749)) (node (lf 51132995625029) (lf 141303082762348) (lf 51132995625029) (lf 51132995625029)) (node (lf 114852675792889672121417788) (lf 7748434236359582302234) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 1252047977422454807) (lf 7600770210677578252312) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 855787295844221082) (lf 7896134300734210031662) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 50033349713947) (lf 107762206408726) (lf 50033349713947) (lf 50033349713947)) (node (lf 3244315) (lf 945863679390810150) (lf 3244315) (lf 3244315))) (node (node (lf 86441664234464075638292494) (lf 7822320290746845429784) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 1515681) (lf 9372026966613175435342) (lf 1515681) (lf 1515681)) (node (lf 14966972575) (lf 5682272792713718054926) (lf 14966972575) (lf 14966972575)) (node (lf 3260747) (lf 115456103743570) (lf 3260747) (lf 3260747))) (node (node (lf 7315267629) (lf 6641584558137745408030) (lf 7315267629) (lf 7315267629)) (node (lf 121509793849541) (lf 141297310810134) (lf 121509793849541) (lf 121509793849541)) (node (lf 132507057660081) (lf 693636813369327638) (lf 132507057660081) (lf 132507057660081)) (lf 3219847))) (node (node (node (lf 783713206245908618) (lf 1080977167783411779) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 3825655831) (lf 9150485872852442087464) (lf 3825655831) (lf 3825655831)) (node (lf 134704738771141) (lf 9127706632) (lf 134704738771141) (lf 134704738771141)) (node (lf 1153061709118423230) (lf 84669778165786) (lf 1153061709118423230) (lf 1153061709118423230))) (node (node (lf 10268893321) (lf 7822176175558769311768) (lf 10268893321) (lf 10268893321)) (node (lf 8389107741) (lf 9371765743541136310324) (lf 8389107741) (lf 8389107741)) (node (lf 138003676356763) (lf 97867541135396) (lf 138003676356763) (lf 138003676356763)) (node (lf 3211559) (lf 137447141654566) (lf 3211559) (lf 3211559))) (node (node (lf 270361) (lf 9371927857734559154200) (lf 270361) (lf 270361)) (node (lf 116561924391109) (lf 141296371826696) (lf 116561924391109) (lf 116561924391109)) (node (lf 1810593) (lf 6567779558648170446862) (lf 1810593) (lf 1810593)) (lf 3424597)) (node (node (lf 7449600047) (lf 7895990176750040891422) (lf 7449600047) (lf 7449600047)) (node (lf 12322920488879407095882) (lf 90168610832420) (lf 12322920488879407095882) (lf 12322920488879407095882)) (node (lf 136905641074869) (lf 1062931982679588886) (lf 136905641074869) (lf 136905641074869)) (lf 783705504496336912))) (node (node (node (lf 936845490254913672) (lf 5829873768000938803216) (lf 936845490254913672) (lf 936845490254913672)) (node (lf 1515577) (lf 9371765739143089799212) (lf 1515577) (lf 1515577)) (node (lf 14564384919) (lf 8707601867903835865096) (lf 14564384919) (lf 14564384919)) (node (lf 3252619) (lf 801730900605157412) (lf 3252619) (lf 3252619))) (node (node (lf 102814874558611) (lf 7822203197156533583896) (lf 102814874558611) (lf 102814874558611)) (node (lf 4228309039) (lf 9371846809433940754486) (lf 4228309039) (lf 4228309039)) (node (lf 6241820701) (lf 16375513126) (lf 6241820701) (lf 6241820701)) (node (lf 3506477) (lf 9002956961756329164850) (lf 3506477) (lf 3506477))) (node (node (lf 98967590600869) (lf 6420223628153316507676) (lf 98967590600869) (lf 98967590600869)) (node (lf 14027399365) (lf 1056806) (lf 14027399365) (lf 14027399365)) (node (lf 1941613) (lf 801718805977251854) (lf 1941613) (lf 1941613)) (lf 3309923)) (node (node (lf 11879702701) (lf 9371783745845017919518) (lf 11879702701) (lf 11879702701)) (node (lf 5436448841) (lf 10805428262) (lf 5436448841) (lf 5436448841)) (node (lf 8121131113) (lf 882787997719232534) (lf 8121131113) (lf 8121131113)) (lf 954849988058832926)))) (node (node (node (node (lf 22541129293829) (lf 927837185984978990) (lf 22541129293829) (lf 22541129293829)) (node (lf 102266796662930) (lf 7600833269868454576168) (lf 102266796662930) (lf 102266796662930)) (node (lf 1522266157712302146) (lf 141300801060938) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 139105067032763) (lf 9002749782979330211866) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 14295670941) (lf 7379400274593406222360) (lf 14295670941) (lf 14295670941)) (node (lf 1531963) (lf 8043618181331607306286) (lf 1531963) (lf 1531963)) (node (lf 16711885013) (lf 107761669537806) (lf 16711885013) (lf 16711885013)) (node (lf 3522833) (lf 90167336304676) (lf 3522833) (lf 3522833))) (node (node (lf 12684861595) (lf 9150404799263056248856) (lf 12684861595) (lf 12684861595)) (node (lf 1056825) (lf 9371927876426256826426) (lf 1056825) (lf 1056825)) (node (lf 6376054815) (lf 134153975529546) (lf 6376054815) (lf 6376054815)) (node (lf 3227973) (lf 1062957271581818948) (lf 3227973) (lf 3227973))) (node (node (lf 828759099802157192) (lf 9150422815860589019164) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 119860593516682) (lf 1157509776159227918) (lf 119860593516682) (lf 119860593516682)) (node (lf 62129856700463) (lf 9224317870850037137422) (lf 62129856700463) (lf 62129856700463)) (lf 3211639))) (node (node (node (lf 13624369291) (lf 954865381221621818) (lf 13624369291) (lf 13624369291)) (node (lf 134702322573477) (lf 8043600163634562908200) (lf 134702322573477) (lf 134702322573477)) (node (lf 12544308438262711230546) (lf 137449758998638) (lf 12544308438262711230546) (lf 12544308438262711230546)) (node (lf 139105067245757) (lf 9224173762259030786074) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 118208171548823) (lf 8855148807692109463576) (lf 118208171548823) (lf 118208171548823)) (node (lf 1126003273486450842) (lf 9371873826633658515502) (lf 1126003273486450842) (lf 1126003273486450842)) (node (lf 104576584825608357357961242) (lf 137449020801046) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3375389) (lf 1098986069003108390) (lf 3375389) (lf 3375389))) (node (node (lf 122606218076303) (lf 9150485864056349065240) (lf 122606218076303) (lf 122606218076303)) (node (lf 2105505) (lf 9372081014206750490710) (lf 2105505) (lf 2105505)) (node (lf 761937) (lf 7453160223793056235534) (lf 761937) (lf 761937)) (node (lf 3457357) (lf 9224471030620763357266) (lf 3457357) (lf 3457357))) (node (node (lf 130304007577765) (lf 7527028273677414498334) (lf 130304007577765) (lf 130304007577765)) (node (lf 130306960629957) (lf 88521021112346) (lf 130306960629957) (lf 130306960629957)) (node (lf 1153054011597390000) (lf 6567779563046216957974) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3375485))) (node (node (node (lf 927837191354310794) (lf 1144030862041055299) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 3691405351) (lf 8043744278822639026216) (lf 3691405351) (lf 3691405351)) (node (lf 16443416773) (lf 7453124191697502322696) (lf 16443416773) (lf 16443416773)) (node (lf 1056893) (lf 1125984577426145306) (lf 1056893) (lf 1056893))) (node (node (lf 1269787) (lf 9150341748868272947224) (lf 1269787) (lf 1269787)) (node (lf 16980091067) (lf 8043681235024925491252) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 11006705700) (lf 138003407790235) (lf 138003407790235)) (node (lf 3326247) (lf 8707746006181656166450) (lf 3326247) (lf 3326247))) (node (node (lf 1319065) (lf 6346391615862070296604) (lf 1319065) (lf 1319065)) (node (lf 14228750533) (lf 17248141326) (lf 14228750533) (lf 14228750533)) (node (lf 2105553) (lf 8707601871202370748430) (lf 2105553) (lf 2105553)) (lf 3318163)) (node (node (lf 12752126127) (lf 8043591150937750011934) (lf 12752126127) (lf 12752126127)) (node (lf 114912858300559) (lf 882795695575695396) (lf 114912858300559) (lf 114912858300559)) (node (lf 136355885252788) (lf 7231925400095752077334) (lf 136355885252788) (lf 136355885252788)) (lf 963849490866397200))) (node (node (node (lf 1728659) (lf 8043492064049366286352) (lf 1728659) (lf 1728659)) (node (lf 8120639543) (lf 7822320301741961707564) (lf 8120639543) (lf 8120639543)) (node (lf 14967038103) (lf 909801896485896200) (lf 14967038103) (lf 14967038103)) (node (lf 3318163) (lf 9224173767756588924964) (lf 3318163) (lf 3318163))) (node (node (lf 102815008776339) (lf 9297942723055982067736) (lf 102815008776339) (lf 102815008776339)) (node (lf 8523341871) (lf 9150548930943806783542) (lf 8523341871) (lf 8523341871)) (node (lf 14832853205) (lf 115460666966066) (lf 14832853205) (lf 14832853205)) (node (lf 3309875) (lf 9224434984231558283314) (lf 3309875) (lf 3309875))) (node (node (lf 12081004709) (lf 6862963500321660567580) (lf 12081004709) (lf 12081004709)) (node (lf 14564270217) (lf 13154394180) (lf 14564270217) (lf 14564270217)) (node (lf 68726792233005) (lf 7453367389375915655182) (lf 68726792233005) (lf 68726792233005)) (lf 3178861)) (node (node (lf 11879686313) (lf 8043681222930297585694) (lf 11879686313) (lf 11879686313)) (node (lf 5436416017) (lf 141304022384678) (lf 5436416017) (lf 5436416017)) (node (lf 140754200461528) (lf 909809595080851478) (lf 140754200461528) (lf 140754200461528)) (lf 1116979577060089886)))) (node (node (node (node (lf 40133852274697) (lf 1080959575597277230) (lf 40133852274697) (lf 40133852274697)) (node (lf 64324987412517) (lf 9150368779262130241576) (lf 64324987412517) (lf 64324987412517)) (node (lf 119861130461395) (lf 141301337931858) (lf 119861130461395) (lf 119861130461395)) (node (lf 1144052860663316666) (lf 909811792090546202) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 116560313417874) (lf 6198817661073102192664) (lf 116560313417874) (lf 116560313417874)) (node (lf 3959840795) (lf 9371783754641110941742) (lf 3959840795) (lf 3959840795)) (node (lf 16711884953) (lf 129751902421006) (lf 16711884953) (lf 16711884953)) (node (lf 3293463) (lf 882803388063301670) (lf 3293463) (lf 3293463))) (node (node (lf 17044242358287) (lf 7600896311467144855576) (lf 17044242358287) (lf 17044242358287)) (node (lf 1564849) (lf 9372026963314640552008) (lf 1564849) (lf 1564849)) (node (lf 14967070935) (lf 14093762642) (lf 14967070935) (lf 14967070935)) (node (lf 3408201) (lf 9224471022924181962820) (lf 3408201) (lf 3408201))) (node (node (lf 101166882300040) (lf 8043708243428550230044) (lf 101166882300040) (lf 101166882300040)) (node (lf 59928551710789) (lf 945844441963970574) (lf 59928551710789) (lf 59928551710789)) (node (lf 1648379043718479918) (lf 6051225692985136201750) (lf 1648379043718479918) (lf 1648379043718479918)) (lf 3342711))) (node (node (node (lf 43432789811215) (lf 1117002666804314179) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058213) (lf 7822257249148155150376) (lf 12685058213) (lf 12685058213)) (node (lf 134704738771155) (lf 84671522357256) (lf 134704738771155) (lf 134704738771155)) (node (lf 9445872513900345000124) (lf 8707745992987516633114) (lf 9445872513900345000124) (lf 9445872513900345000124))) (node (node (lf 819742003801809042) (lf 6346436649659320827928) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4094124077) (lf 8855419035764380090414) (lf 4094124077) (lf 4094124077)) (node (lf 121510733439131) (lf 107762474844186) (lf 121510733439131) (lf 121510733439131)) (node (lf 3490077) (lf 1098989367538040870) (lf 3490077) (lf 3490077))) (node (node (lf 7010483411371519295630) (lf 8043708241229526974488) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 680003) (lf 9372081032898448162936) (lf 680003) (lf 680003)) (node (lf 1827037) (lf 9224047654872394416142) (lf 1827037) (lf 1827037)) (lf 3440975)) (node (node (lf 129754989985965) (lf 9297915704756752678942) (lf 129754989985965) (lf 129754989985965)) (node (lf 1062970472097464516) (lf 945840589646340122) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 66528305913909) (lf 738672809240461334) (lf 66528305913909) (lf 66528305913909)) (lf 3473789))) (node (node (node (lf 82209907429036952849072136) (lf 1144034160575987779) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3691307031) (lf 9372080988917983051816) (lf 3691307031) (lf 3691307031)) (node (lf 48934106587159) (lf 6567734519353361776648) (lf 48934106587159) (lf 48934106587159)) (node (lf 2105597) (lf 945846087204519972) (lf 2105597) (lf 2105597))) (node (node (lf 50031738740763) (lf 7379472332187444281368) (lf 50031738740763) (lf 50031738740763)) (node (lf 12684992669) (lf 7896044233139708969014) (lf 12684992669) (lf 12684992669)) (node (lf 9224371956933029609626) (lf 137449960325156) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3162411) (lf 909824988243640370) (lf 3162411) (lf 3162411))) (node (node (lf 24741763391493) (lf 7526983236581629083676) (lf 24741763391493) (lf 24741763391493)) (node (lf 1761487) (lf 10805788698) (lf 1761487) (lf 1761487)) (node (lf 66528037642313) (lf 882783596853903374) (lf 66528037642313) (lf 66528037642313)) (lf 3473761)) (node (node (lf 12752117902) (lf 9371765731446508404766) (lf 12752117902) (lf 12752117902)) (node (lf 122609439694991) (lf 107762944606246) (lf 122609439694991) (lf 122609439694991)) (node (lf 8523817015) (lf 8707664925995200561174) (lf 8523817015) (lf 8523817015)) (lf 711654507528044572))) (node (node (node (lf 12013756563) (lf 8855220860888101011472) (lf 12013756563) (lf 12013756563)) (node (lf 8120639529) (lf 8855364991469339918380) (lf 8120639529) (lf 8120639529)) (node (lf 8120901719) (lf 7453286321284087955464) (lf 8120901719) (lf 8120901719)) (node (lf 3416479) (lf 8707745998485074772004) (lf 3416479) (lf 3416479))) (node (node (lf 120409073868939) (lf 7600869289869380583448) (lf 120409073868939) (lf 120409073868939)) (node (lf 12819325087) (lf 9372062982216054931510) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 134152364916786) (lf 14832804045) (lf 14832804045)) (node (lf 3424565) (lf 909834883848290372) (lf 3424565) (lf 3424565))) (node (node (lf 161631296618535) (lf 7379481341585722294300) (lf 161631296618535) (lf 161631296618535)) (node (lf 1663051) (lf 14094180434) (lf 1663051) (lf 1663051)) (node (lf 1639378441399271468) (lf 882783599672721422) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3244399)) (node (node (lf 16174686377) (lf 8043708244528061857822) (lf 16174686377) (lf 16174686377)) (node (lf 16174948559) (lf 1157562555134066738) (lf 16174948559) (lf 16174948559)) (node (lf 1153058410180837560) (lf 8707809041183276679190) (lf 1153058410180837560) (lf 1153058410180837560)) (lf 900812289283219496))))) (node (node (node (node (node (lf 1196170) (lf 1080958476085649452) (lf 1196170) (lf 1196170)) (node (lf 168229171789875) (lf 9371909846634584522782) (lf 168229171789875) (lf 168229171789875)) (node (lf 16174948553) (lf 141300398358596) (lf 16174948553) (lf 16174948553)) (node (lf 69827243499579) (lf 6567779565245240213530) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 14295441555) (lf 9372080975723843518480) (lf 14295441555) (lf 14295441555)) (node (lf 16711622839) (lf 6863008546213539004462) (lf 16711622839) (lf 16711622839)) (node (lf 5973286937) (lf 909801898902110216) (lf 5973286937) (lf 5973286937)) (node (lf 3383707) (lf 909817291662245924) (lf 3383707) (lf 3383707))) (node (node (lf 8043618171440365453450) (lf 7379517368183718068248) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 12819226783) (lf 9150485882748046737466) (lf 12819226783) (lf 12819226783)) (node (lf 16980353181) (lf 13154238532) (lf 16980353181) (lf 16980353181)) (node (lf 3408193) (lf 945863680867319876) (lf 3408193) (lf 3408193))) (node (node (lf 57727112241189) (lf 8043600157037493141532) (lf 57727112241189) (lf 57727112241189)) (node (lf 120410416455883) (lf 2105454) (lf 120410416455883) (lf 120410416455883)) (node (lf 138554573168844) (lf 909805197436993550) (lf 138554573168844) (lf 138554573168844)) (lf 3441009))) (node (node (node (lf 92369178460297) (lf 927841584031490102) (lf 92369178460297) (lf 92369178460297)) (node (lf 101716973740197) (lf 7822230227550390878248) (lf 101716973740197) (lf 101716973740197)) (node (lf 1744981) (lf 141303619682408) (lf 1744981) (lf 1744981)) (node (lf 68727732084845) (lf 1125984577425555482) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47832447000599) (lf 6862900447727854010392) (lf 47832447000599) (lf 47832447000599)) (node (lf 138001394393267) (lf 8043681231726390607918) (lf 138001394393267) (lf 138001394393267)) (node (lf 52232909905995) (lf 90170020102166) (lf 52232909905995) (lf 52232909905995)) (node (lf 3490073) (lf 1098976173398310950) (lf 3490073) (lf 3490073))) (node (node (lf 52231030431771) (lf 9371783742546483036184) (lf 52231030431771) (lf 52231030431771)) (node (lf 1548449) (lf 9372062994310682837068) (lf 1548449) (lf 1548449)) (node (lf 17114587351) (lf 16375513192) (lf 17114587351) (lf 17114587351)) (node (lf 3162443) (lf 9224317903835385970762) (lf 3162443) (lf 3162443))) (node (node (lf 19998916652) (lf 9372026939125384740892) (lf 19998916652) (lf 19998916652)) (node (lf 12249124504285802504260) (lf 141296774529038) (lf 12249124504285802504260) (lf 12249124504285802504260)) (node (lf 111225898279995991998988336) (lf 7748326147769501958166) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3506553))) (node (node (node (lf 1216014783430770703) (lf 954876376337989699) (lf 1216014783430770703) (lf 1216014783430770703)) (node (lf 31339772796951) (lf 7822320299542938452008) (lf 31339772796951) (lf 31339772796951)) (node (lf 134704470319301) (lf 111059801817096) (lf 134704470319301) (lf 134704470319301)) (node (lf 8523735103) (lf 945840591525789722) (lf 8523735103) (lf 8523735103))) (node (node (lf 10330573028833030774806) (lf 7379454317788934766616) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8389107765) (lf 9372062977818008420398) (lf 8389107765) (lf 8389107765)) (node (lf 138003676356819) (lf 134150754304026) (lf 138003676356819) (lf 138003676356819)) (node (lf 3309861) (lf 129749620686886) (lf 3309861) (lf 3309861))) (node (node (lf 1318945) (lf 8855401009271242670104) (lf 1318945) (lf 1318945)) (node (lf 11953868501719538221060) (lf 725164211529007112) (lf 11953868501719538221060) (lf 11953868501719538221060)) (node (lf 1810649) (lf 693632415322816526) (lf 1810649) (lf 1810649)) (lf 3293523)) (node (node (lf 3154436111) (lf 6862972508620426952734) (lf 3154436111) (lf 3154436111)) (node (lf 52232104534031) (lf 1125988427864424474) (lf 52232104534031) (lf 52232104534031)) (node (lf 1675407238955171892) (lf 882787994900414486) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 3408255))) (node (node (node (lf 936836693155233928) (lf 1144050653250650179) (lf 936836693155233928) (lf 936836693155233928)) (node (lf 101167352135830) (lf 8855220876281263800364) (lf 101167352135830) (lf 101167352135830)) (node (lf 12617996333166656897046) (lf 7453223270889304653832) (lf 12617996333166656897046) (lf 12617996333166656897046)) (node (lf 3195139) (lf 7231925407792333471780) (lf 3195139) (lf 3195139))) (node (node (lf 87421711769739) (lf 7379481339386699038744) (lf 87421711769739) (lf 87421711769739)) (node (lf 4228341807) (lf 7896107283534492270646) (lf 4228341807) (lf 4228341807)) (node (lf 6241869853) (lf 852006) (lf 6241869853) (lf 6241869853)) (node (lf 3326251) (lf 945853785262669874) (lf 3326251) (lf 3326251))) (node (node (lf 1315079681179164676) (lf 9150296715071022415900) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 12101460473106039078920) (lf 17248321572) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1621361844068098088) (lf 7231925395697705566222) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3195235)) (node (node (lf 3288670225) (lf 8855274911780210950174) (lf 3288670225) (lf 3288670225)) (node (lf 5436465225) (lf 10805379110) (lf 5436465225) (lf 5436465225)) (node (lf 205616728162358) (lf 7748515298953851863062) (lf 205616728162358) (lf 205616728162358)) (lf 819741998096760862)))) (node (node (node (node (lf 1170973288927657989) (lf 837765192699297838) (lf 1170973288927657989) (lf 1170973288927657989)) (node (lf 102266796671155) (lf 9371927861033094037534) (lf 102266796671155) (lf 102266796671155)) (node (lf 50033618231379) (lf 945866983227408458) (lf 50033618231379) (lf 50033618231379)) (node (lf 1702429936633724986) (lf 738675008263716890) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 12147990681) (lf 6641530511643681980440) (lf 12147990681) (lf 12147990681)) (node (lf 12416524441) (lf 9150404811357684154414) (lf 12416524441) (lf 12416524441)) (node (lf 16711885015) (lf 90169483231246) (lf 16711885015) (lf 16711885015)) (node (lf 3440913) (lf 8707809048879858073636) (lf 3440913) (lf 3440913))) (node (node (lf 1279072873855819802) (lf 7896026202248525037592) (lf 1279072873855819802) (lf 1279072873855819802)) (node (lf 499769) (lf 8855419042361449857082) (lf 499769) (lf 499769)) (node (lf 6376087583) (lf 13556842570) (lf 6376087583) (lf 6376087583)) (node (lf 3522881) (lf 9224317900536851087428) (lf 3522881) (lf 3522881))) (node (node (lf 89464347826477860678565896) (lf 7822257242551085383708) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119860593524939) (lf 17249026170) (lf 119860593524939) (lf 119860593524939)) (node (lf 1135039063399170220) (lf 8707809036785230168078) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 3178869))) (node (node (node (lf 900812294652559497) (lf 1144014369366499382) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12685058227) (lf 7600878305864728363048) (lf 12685058227) (lf 12685058227)) (node (lf 64327672045651) (lf 1157559260491448428) (lf 64327672045651) (lf 64327672045651)) (node (lf 114852675792886373586534460) (lf 801725403047018522) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 1252047979033067543) (lf 7822131139562495524888) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1126004373065261234) (lf 8043708253324154880046) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 67626072694811) (lf 115458787917846) (lf 67626072694811) (lf 67626072694811)) (node (lf 3277083) (lf 107759119400998) (lf 3277083) (lf 3277083))) (node (node (lf 86441664369572614550765582) (lf 7896107267041817853976) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 2105529) (lf 9372081009808703979598) (lf 2105529) (lf 2105529)) (node (lf 17114587295) (lf 6051207674188580175886) (lf 17114587295) (lf 17114587295)) (node (lf 3293515) (lf 1126015363751673938) (lf 3293515) (lf 3293515))) (node (node (lf 7315234853) (lf 6715371534432717832222) (lf 7315234853) (lf 7315234853)) (node (lf 130305886871749) (lf 1157522970835828758) (lf 130305886871749) (lf 130305886871749)) (node (lf 140753663525072) (lf 9002704744784033169430) (lf 140753663525072) (lf 140753663525072)) (lf 3244411))) (node (node (node (lf 927828394321764490) (lf 1117005965339246659) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 34638307680279) (lf 7822347321140702724136) (lf 34638307680279) (lf 34638307680279)) (node (lf 14564368581) (lf 137448081276936) (lf 14564368581) (lf 14564368581)) (node (lf 140754602934462) (lf 1098962979259219994) (lf 140754602934462) (lf 140754602934462))) (node (node (lf 12416393367) (lf 7895963151853741735960) (lf 12416393367) (lf 12416393367)) (node (lf 12685107381) (lf 8043618184630142189620) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 107763145932836) (lf 138003407855819) (lf 138003407855819)) (node (lf 3227943) (lf 7453367409167124955186) (lf 3227943) (lf 3227943))) (node (node (lf 270353) (lf 9372026936926361485336) (lf 270353) (lf 270353)) (node (lf 116561924391109) (lf 88519813742600) (lf 116561924391109) (lf 116561924391109)) (node (lf 1777873) (lf 7231862345302922264590) (lf 1777873) (lf 1777873)) (lf 3539285)) (node (node (lf 7449468943) (lf 8043564129339985739806) (lf 7449468943) (lf 7449468943)) (node (lf 12322848423588720623630) (lf 801730896981164065) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 139104664330421) (lf 82470754369558) (lf 139104664330421) (lf 139104664330421)) (lf 837748700024881168))) (node (node (node (lf 1237139) (lf 6862891436130552741904) (lf 1237139) (lf 1237139)) (node (lf 3825655861) (lf 7379535393577343860780) (lf 3825655861) (lf 3825655861)) (node (lf 14967038163) (lf 738665113061720072) (lf 14967038163) (lf 14967038163)) (node (lf 3260675) (lf 8707664933691781955620) (lf 3260675) (lf 3260675))) (node (node (lf 102814874558603) (lf 7895990173451506008088) (lf 102814874558603) (lf 102814874558603)) (node (lf 4228309023) (lf 9371864823832450269238) (lf 4228309023) (lf 4228309023)) (node (lf 8389369933) (lf 16778215462) (lf 8389369933) (lf 8389369933)) (node (lf 3195187) (lf 9224317890641246437426) (lf 3195187) (lf 3195187))) (node (node (lf 98967590600869) (lf 7379454319987958022172) (lf 98967590600869) (lf 98967590600869)) (node (lf 14564270277) (lf 2105382) (lf 14564270277) (lf 14564270277)) (node (lf 68727060930637) (lf 8707664921597154050062) (lf 68727060930637) (lf 68727060930637)) (lf 3342691)) (node (node (lf 11879702697) (lf 7600959365160463040542) (lf 11879702697) (lf 11879702697)) (node (lf 7583965261) (lf 17247879206) (lf 7583965261) (lf 7583965261)) (node (lf 8121032793) (lf 9002893895968383074326) (lf 8121032793) (lf 8121032793)) (lf 963857187447791646)))) (node (node (node (node (lf 40133315338245) (lf 954858784151855150) (lf 40133315338245) (lf 40133315338245)) (node (lf 1482805) (lf 6641611585233067819048) (lf 1482805) (lf 1482805)) (node (lf 1522266157846519874) (lf 1157562556744679498) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 140204578660539) (lf 9224110711864247484442) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 98966516727954) (lf 7600761203478323494936) (lf 98966516727954) (lf 98966516727954)) (node (lf 4094124083) (lf 8855274920576303972398) (lf 4094124083) (lf 4094124083)) (node (lf 14564368537) (lf 111060204470286) (lf 14564368537) (lf 14564368537)) (node (lf 3162391) (lf 1125990074984235044) (lf 3162391) (lf 3162391))) (node (node (lf 14832345243) (lf 9297978751853001097240) (lf 14832345243) (lf 14832345243)) (node (lf 96718788214909369626001440) (lf 9372026955618059157562) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8523604047) (lf 137452510462026) (lf 8523604047) (lf 8523604047)) (node (lf 3293509) (lf 9224434994127162933316) (lf 3293509) (lf 3293509))) (node (node (lf 101166882300068) (lf 9297996768450533867548) (lf 101166882300068) (lf 101166882300068)) (node (lf 1679437) (lf 88520215805966) (lf 1679437) (lf 1679437)) (node (lf 69826438094895) (lf 78072708399118) (lf 69826438094895) (lf 69826438094895)) (lf 3252619))) (node (node (node (lf 111061010333835) (lf 963872580610580538) (lf 111061010333835) (lf 111061010333835)) (node (lf 16443154611) (lf 9150404808059149271080) (lf 16443154611) (lf 16443154611)) (node (lf 12544308438262509879364) (lf 141304022384750) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 139105067180253) (lf 7453367395972985421850) (lf 139105067180253) (lf 139105067180253))) (node (node (lf 118209782161559) (lf 9150296712871999160344) (lf 118209782161559) (lf 118209782161559)) (node (lf 1126004372998078618) (lf 8855401021365870575662) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608357357895706) (lf 90170288537626) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3391773) (lf 945866977925742630) (lf 3391773) (lf 3391773))) (node (node (lf 122608365592731) (lf 9298059816646293913624) (lf 122608365592731) (lf 122608365592731)) (node (lf 9445588753034933305504) (lf 9372026973210245202010) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1056861) (lf 7748308128972945932302) (lf 1056861) (lf 1056861)) (lf 3490125)) (node (node (lf 130304812884133) (lf 7822176178857304195102) (lf 130304812884133) (lf 130304812884133)) (node (lf 990906280989769924) (lf 141297579245594) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 2007157) (lf 7231862349700968775702) (lf 2007157) (lf 2007157)) (lf 3391869))) (node (node (node (lf 26939175854089) (lf 1080981565829988419) (lf 26939175854089) (lf 26939175854089)) (node (lf 3691405335) (lf 9150548923247225389096) (lf 3691405335) (lf 3691405335)) (node (lf 9003002018649834406084) (lf 7748272096877392019464) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1056889) (lf 801730896981180452) (lf 1056889) (lf 1056889))) (node (node (lf 32437673631771) (lf 9297915701458217795608) (lf 32437673631771) (lf 32437673631771)) (node (lf 12685058221) (lf 9371864822732938641460) (lf 12685058221) (lf 12685058221)) (node (lf 9224371956933029675210) (lf 129753378816036) (lf 9224371956933029675210) (lf 9224371956933029675210)) (node (lf 3424553) (lf 882803390882021426) (lf 3424553) (lf 3424553))) (node (node (lf 1319057) (lf 6715326497336932417564) (lf 1319057) (lf 1319057)) (node (lf 14430101705) (lf 10805755926) (lf 14430101705) (lf 14430101705)) (node (lf 1712289) (lf 738668411596603406) (lf 1712289) (lf 1712289)) (lf 3375457)) (node (node (lf 11812593806) (lf 6863008537417445982238) (lf 11812593806) (lf 11812593806)) (node (lf 14027448463) (lf 90166933094433) (lf 14027448463) (lf 14027448463)) (node (lf 138554908508340) (lf 7453286328980669349910) (lf 138554908508340) (lf 138554908508340)) (lf 1080943082922860560))) (node (node (node (lf 10403111059) (lf 6715371526736136437776) (lf 10403111059) (lf 10403111059)) (node (lf 3825639449) (lf 7896107278036934131756) (lf 3825639449) (lf 3825639449)) (node (lf 999917878962176150) (lf 945830694041731080) (lf 999917878962176150) (lf 999917878962176150)) (node (lf 3326211) (lf 7453367401470543560740) (lf 3326211) (lf 3326211))) (node (node (lf 120407194820755) (lf 9371729699350954491928) (lf 120407194820755) (lf 120407194820755)) (node (lf 8523341855) (lf 9371909859828724056118) (lf 8523341855) (lf 8523341855)) (node (lf 14832853197) (lf 11946229810) (lf 14832853197) (lf 14832853197)) (node (lf 3326259) (lf 1098976173398802482) (lf 3326259) (lf 3326259))) (node (node (lf 30239724216359) (lf 7379472334386467536924) (lf 30239724216359) (lf 30239724216359)) (node (lf 114912455598217) (lf 17248583748) (lf 114912455598217) (lf 114912455598217)) (node (lf 1639378441600868428) (lf 7748515294555805351950) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3244397)) (node (node (lf 11879686289) (lf 9150485867354883948574) (lf 11879686289) (lf 11879686289)) (node (lf 7583965201) (lf 945853783786012705) (lf 7583965201) (lf 7583965201)) (node (lf 140754200461496) (lf 909809595483504662) (lf 140754200461496) (lf 140754200461496)) (lf 1144001175226966046)))) (node (node (node (node (lf 40134926016521) (lf 1116988373153112110) (lf 40134926016521) (lf 40134926016521)) (node (lf 11363464596172608782372) (lf 9371729708147047514152) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 981902380739747986) (lf 1126015366369067090) (lf 981902380739747986) (lf 981902380739747986)) (node (lf 1144052860663316666) (lf 945840589646381082) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 116560313417880) (lf 6346391613663047041048) (lf 116560313417880) (lf 116560313417880)) (node (lf 8254873651) (lf 7527172397661583638574) (lf 8254873651) (lf 8254873651)) (node (lf 1794139) (lf 9530359822) (lf 1794139) (lf 1794139)) (node (lf 3326231) (lf 909824986230177830) (lf 3326231) (lf 3326231))) (node (node (lf 34636696870935) (lf 7896044216647034552344) (lf 34636696870935) (lf 34636696870935)) (node (lf 1564833) (lf 9372062992111659581512) (lf 1564833) (lf 1564833)) (node (lf 14967070927) (lf 134154512400466) (lf 14967070927) (lf 14967070927)) (node (lf 3424585) (lf 945866979402203210) (lf 3424585) (lf 3424585))) (node (node (lf 828759099802157192) (lf 8855419025868775440412) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 59929625469003) (lf 1157540562485264398) (lf 59929625469003) (lf 59929625469003)) (node (lf 1648386740299874350) (lf 693636808537489430) (lf 1648386740299874350) (lf 1648386740299874350)) (lf 3408249))) (node (node (node (lf 43433863553039) (lf 1144024264971190339) (lf 43433863553039) (lf 43433863553039)) (node (lf 16443220149) (lf 7896044225443127574568) (lf 16443220149) (lf 16443220149)) (node (lf 14564368595) (lf 90169080578056) (lf 14564368595) (lf 14564368595)) (node (lf 9445872513899808129212) (lf 882790196742488090) (lf 9445872513899808129212) (lf 9445872513899808129212))) (node (node (lf 963857191877664914) (lf 6420223625954293252120) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094124061) (lf 9298140893534214635566) (lf 4094124061) (lf 4094124061)) (node (lf 138003542139083) (lf 111061009776666) (lf 138003542139083) (lf 138003542139083)) (node (lf 3359007) (lf 1126010965704917030) (lf 3359007) (lf 3359007))) (node (node (lf 8191075032088930599054) (lf 9150512885654113337368) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 1613893) (lf 1319041) (lf 1613893) (lf 1613893)) (node (lf 1827033) (lf 6051225688587089690638) (lf 1827033) (lf 1827033)) (lf 3457359)) (node (node (lf 1062952877965025444) (lf 6420241643651337650206) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 1062970472298815684) (lf 945840592800858138) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 68727329169461) (lf 8707601875600417259542) (lf 68727329169461) (lf 68727329169461)) (lf 3506557))) (node (node (node (lf 10035389090458612408328) (lf 1117024657037197379) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 101717107957911) (lf 6862972516317008347180) (lf 101717107957911) (lf 101717107957911)) (node (lf 6376054867) (lf 7231817306008113594376) (lf 6376054867) (lf 6376054867)) (node (lf 2105593) (lf 90166933110820) (lf 2105593) (lf 2105593))) (node (node (lf 1270046982769180699) (lf 7600833261072361553944) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 16980091053) (lf 8043618185729653817398) (lf 16980091053) (lf 16980091053)) (node (lf 1810525) (lf 11945787430) (lf 1810525) (lf 1810525)) (node (lf 3195179) (lf 8707773027779420438578) (lf 3195179) (lf 3195179))) (node (node (lf 29139809902597) (lf 7600770212876601507868) (lf 29139809902597) (lf 29139809902597)) (node (lf 14362984648) (lf 10335821850) (lf 14362984648) (lf 14362984648)) (node (lf 66528037642281) (lf 909805195020779534) (lf 66528037642281) (lf 66528037642281)) (lf 3490145)) (node (node (lf 1450033) (lf 7379535385880762466334) (lf 1450033) (lf 1450033)) (node (lf 14966972559) (lf 107760797122598) (lf 14966972559) (lf 14966972559)) (node (lf 8120885303) (lf 801723204426416150) (lf 8120885303) (lf 8120885303)) (lf 783712101566103580))) (node (node (node (lf 14161240211) (lf 9371765723749927010320) (lf 14161240211) (lf 14161240211)) (node (lf 8120639513) (lf 9298140892434703007788) (lf 8120639513) (lf 8120639513)) (node (lf 5973385289) (lf 7748434226463977652232) (lf 5973385289) (lf 5973385289)) (node (lf 3449251) (lf 882795694300626980) (lf 3449251) (lf 3449251))) (node (node (lf 6862900449933387776138) (lf 7896017195049270280216) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 17114325179) (lf 9372080996614564446262) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 137450899849266) (lf 16980353237) (lf 16980353237)) (node (lf 3359035) (lf 8707773037675025088580) (lf 3359035) (lf 3359035))) (node (node (lf 161631833489447) (lf 8043564128240474112028) (lf 161631833489447) (lf 161631833489447)) (node (lf 50033081294923) (lf 17248698450) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104396091597) (lf 9224254820455253835790) (lf 139104396091597) (lf 139104396091597)) (lf 3285391)) (node (node (lf 16174686353) (lf 8855364983772758523934) (lf 16174686353) (lf 16174686353)) (node (lf 14027448465) (lf 909834887673495620) (lf 14027448465) (lf 14027448465)) (node (lf 2056315) (lf 9224317875248083648534) (lf 2056315) (lf 2056315)) (lf 1080956277062393896))))))
set_option maxRecDepth 524288 in
private def p27084 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17fc08580a11fda021423c85470aa2125c24d849d0922402404e89f313e227dc18c84ed0cae2ddc1a9900f0b6e119621c874b0cfa1d64232853aa01f18f474085b913f12dde2ff80d504660ad415189de937b3f2c08e80d50142005c009801500ae01640a78039001600245bb831b06460cac1979005137a403c44e88a90512228c1629026a01f0cac191828b051e0a144d7901302da01cc12b8ccc937b042c807832f06560c8c085828b051e0a4c4d989bb135a0b1404e901302da26a46678453069611544da8cdb09e216ec08989bd0d761904340856d0dd606ca809c17303712dde7e5811d0142005c009801500b2053c0058009002224f45bb831d2026021481250278216027c67084530696115445584f102261aec3408735074e15b432088b90ade22d420385b4a0270044004800b029e016400a8013002e3f2c050893d16ee0c7408e9013204b067444e50238592114c1a588ab09e2044c35d86810dd606cc2b685750c8222e2809c10b01423fb423c849709361274248809d136627cc4f889f709da195c80e89c30592404a80ec16b06a6333a5bbc11d014200e480e8085113a2ddc0399021064a408c80fc175033d2dde04288a9021600e480d88a3058a01cc5bb902105be22e432a84f302261af434187bf0c5616dc2df85bb115e22dc24985fc96ef228c32e865f16ee22e445b809f0b7611545c5501d82160284804889d1152407404b901f20474084167823d2046229a810c0d520423fe2811c29d1999408614e8cdea03f025c44f8099046608bc5b38b65199e0cdc1a581fd115622d42b9858b19ad407604b901b83ea0b5c0b5901996ce2d9419b501783ea0b5c0b581b8a013042c0508fed201211e424b849b093a12444e189f313e227dc16484ed0cae404e08986b70d7219f433f87590e9a11742194537858a14da042cfed2026021424d82c513a540560aa8fed0aa20cda809cfed010a021c24d849d13a627c44fb827909da16f4800c113044a1ae43d186fc927b035401c8151027a035480080db127940460b582d70485403e44e900d8512025a805c2bf04da0a2c1478285135a26bc29bc20305ca14dc10f500982aa3fb42a88497093602744d9900785ae07d419b4fffa00a3fe41688ffe927b0c7c01c813f060e14fc291852d1fda23c401f893ca00b054409e500386960dea800c31f007204fc17e83070a7e14b47f688e5923a00fc4724ff9855a3fe409e8fff914e034c4ef4ffd93620a3c4534ffb8d7a0c5c341870c9ff305440aa88a69fef272406988a09837306c34c4ff58d5e3fce3bf86e29fe308cc1094fef8466025a069c1550936034a7f6c15501a53fae0a882fd02793fa660d86cc9fcf1cac3a14fe5859a3f7a7f1c0470d171b3c230c7970d151176230845d0a753f863e286fe9fbf1954279831702263f763838fdb8f721ada7ecc3170f121e2c3854fd78caa19642bc4fd58892108a7e9c7970f5d3f46119823719b53f3e36e87758f561dd27b5cf6b03493f367ba83829f9700540e380011f933eb40be4fc78ece156a29bc6fb0dfa19f433f87070d720c5c29b811282f305e40558b2f8da21a6e3bf869a9657198432e865b165e164c59540f78a96150c19a832101ee136c03d81408dab3e640d4466b8cd6000a33cc6d5082e19e43a44fc5838e06a27e1cf8d0d953f060198fbf80e6001a7dec6790dcd3e663728f97800619d633a86729edf19e436a46898f5a1a227a7c47301853d3612a8c1d9f2e3e4260dc7ad0e811cae3cb872a980b197432d8c050c31198e33180028d8b1b840b2866d0d89306619e84311f4d1b2633c86c8980b152c2a18f4f09b2197432d83330642186c14a81d51e9a30740e48f3b0dc219b43b48c051f32306c7b78c189f33198432e8fa8980b3e646024f4d8cba196c7a6861a9f770cf420a4fb99f1a1b727a6cb87067a0a547a64fb78eaa1d1a7dac77f0e893ece14e8fa49f630a747ce4faf839206927d6c55b0d9a1eb43b34fab80de001a7d4c3af0b0d3e9e20a86718e8a19c47c74fa5867a105c1048fa38e8e1d5437a4fa183a206027a7c65d0cb63d3c30d4f9f830e05fa7cec2551eff156c7bf82089f371b3433486ef04113e6619c855a9f2f06047cacf3d0ddd3e4e10286ef0cd21b340bf4f9184aa08227c7c76b0ab53e363d586c29f173e1c7c4cf7f0ab53e1e10e82069edb0cec7b64f859e8e1caa7c1c65f0cba112c2e84f818ab6081c7bfc76b1efb1dfc3794f4f9e9e2e1a7bdcf4b034d3de622483549eef0e5c7b64f4f852a3d3a7b1c5e1158d0e0e19d83829e9f3d8c7a787689edf168c7b74f6386420ccc0ea81c91ec52b167b4838494d3198432e8ac514d13dd63728f738eaa1cba7b8c33b073a0e0a7b7c661103a156a7b6cf6907053dae36f86690d9a05f27b4cf550e553d9e12281809ecb1eac3894ac58cc219742b9857515893d8e32f865b065e0c842ad8823103e3d8c2ed826908e62062534ca690ade299a7b1c65f0cb6203441185dd103d3d8619d855a9ebf01e40034f5d846e174a7adc16700061b0c3d586629eb3156c7a481a89eaf1e5c3704f558cda3d4e3b4855a9ea311cc2124f4f8cda1b8479d4f4d9e763d2e2ad8f498dc23d1e3cb87689e8b07247a1cf3b1e83060479fc6df1e7b1eb43664f3b839206a279cc1c91849104619e84109e6f0fcc0f485610b51) (q (ReplayFast.packedGroup 6 0xb9448c89151122245c1758b7685e3224c4918905124e249413c82f11fbd223e480888f11fe240c273810d08fa087a3dec6850ec51aae056809681d7172431e40e98ca6241c47d82e5123502b60a880850142005c00a805700b2053c01c800b00120044056826d06360cac145828f050a0a4c80281450a4614a4296852f0d5603ac07480910f7a25c41728a351466184c5184971947e29043098a3c8f7b28ac5138613145103ae00a86ab010a015c01c800903a603aa355c6530cae296a219c67f0f41093e087821f8a761adc3dc875881d7053c0758433058a043435b86b90cfa19fc38386fd062e087c1278a3905ea2862219c971007e25b2075ca17007e2892056c15101423fb423c853f0a8e154424b849b093a124409f814500e20b8c17e8303060e0c2c21980eb011e1aac37680ad0ca6195c58f40ad8f7a13840568ad304062b9a3decad504062ba2376cb1915a22b9432b82028d572c1c32b8b0116062c14309c4e1015910ce171843314762934516896f057e195c13a85059ff60432219c09d063a10cc4be898b033e05ac0d0897688670c7418c8505021a1adc35c86bb0cfa19fc34087590e9a1bac0cf816b0482184c276843308721bb435581b30ada06843208aa90b722aaa355ca770d5629e2376cb03160e1aae32b845c8c2729d458081a11545141618e82bf059229bc1d1c16b032904f626f84fb0a0222cc45780ad8a1640f2042c14f00b2015c00a8013023a021409e80390142035418d9005015a227414888b700120a244518283114a195c1728ffd11120c8c13683a304b616f4457808b04220ab2172c2e504050e8e0a7805900ae0054009811d010a04f401c80a101aa0c6c80280ad113a0a244518889065a0c8c1639028815b0c8c13680d500160024145828f050a0a4c4a989af135a26ec04889b70b7a120412d82bb01be10dc35589b50cd213a434c84650159096e32b82250df619f4383825b062d04f61d1861306420c7418c811d00260044004800b029e016402b8015002e035404289bd027a22240a988a9113a02544578505113e1ef445586ed059640a645c850702311bb62748ff9116a101c2da856d0dd91ef608e80130022002c0a78059002e035404289bd027a22243098319086d141604a80d502d610dc1aa8cce886f054c81443a38022002c0a780590026005c06a811d010a26f409e88a30c260c6408e80130022002c0a7805900ae005c06a8085137a04f44448153206222bc08c84df09f6141428388b3115622e481986550b7e40d4302862b0f761ef433f86810e9a1cd421b84ad074540f623d840f207714ec21990398eb240de3dc874aa06b0b8c45380df05f20bfc35588a5117619a413786530d320c5c056870d08f6144c3afc6830ebe14ea816c2fb205a229a819c613027a0044005814f00b2004c00b80d5023a02144de82bb114e037c17c82ff0d56229445d86690d32178405650318c260c6408e80130022002c0a78059002e035404289bd027a2224817c1530a020462816c2e306020c2445288bb2057194c101502585961cda309c11d00260044004800b029e016402b8015002e035404289bd027a222481282d902a6227401c8095115e406c44f86e9066e07f445a86131ff222ac814c50502313fe627485730dd9184e0088013002e028400a889d11120b64004901b113e035415e82cb114e037c45c86ab0a0e19a434c80ad01563fe411b863d0c26178445d46e98cba197c33088b9116e22d427582cb0b7212042b8843903661d343d186e8a04b047400980110016053c02c8015002e035404289bd027a22744449025064a407e16e901ea04f11e42468499092622c445b88af0b7a13ac232473789de15d4376c1b3074e1bb43b08736a04b053c02b8013023a021400880090016016400a801701aa26f409e88a3204a22240a9889d066e07d40fe889f116a0b0c32c811909be14042828507115e22ac45c85bf0aea06cc31786eb0f161ef23e1c7050f8a1f0a812c0090ca2196c32e865f117622e445b82c70b7609e411286fb0cfa1c1c18b82eb05e2037c05586ab20431eb434c500f8ca2196c32e865f117622e445b82f5058e09e4805c5bb127904f6008800b029e0164009801701aa047404289bd014200e40a8813d027e0c1c18c853d0a5a0464446500991ce00fc4954fcb8bba17844a447439d2612b47464203857609bc10183170e86087a4fcc8f7007e250a4e1c8e3007e242a44bc8e1007e23f2446c88d007e225a4dec0a1007205547f684790a7e151c24b849b093a124409f89f313e227dc4ad808f13a616f423284eb13f226c61708118927b089418b87438df61ee438344658cae11920e5c1f503de270c7fb82c3044a1bec33e870703960c5a042c11d01aa0284009801500ae053c01c8009137a17fc042826d06360c8c8028743113a0a2414188a3114a14dc1598ffc8e870c8c18d828f20160acc4d84085937a3f2c08e80a1002e004c00a805700b2053c01c800b0012004449e80850e8622727ffc4990bf51d0e0088743063a06723a1c00b001200443a18fff045e0b3c11e88a7054233327ffd01b113e22a4085902100e608dc119809916ce408c6674743821600240088001012e027c0398075084e3ffc6668cd3054212bc20a80e30e861ab63cb86ac9fff03540ba82a31ffd2dde13c8fde810b) (ReplayFast.packedGroup 6 0x222c2298455059e0c9c1948104859f090c45e817105921cdc5b3864111ad090e0f681bc82f32d745b08cb702e605c411e823303da0cdc65d830104ae230a056c0ab010a005c0098057029e00e422e80ad02f222a401d812911ce187435a831906420c2417d8301111d05e61218321063e02b422e80ab002e004c00880710132124c16782fb020613d40bc83fb0ccb147c2ac41798486004418e819f08ba02b403880990156090c008800b0026005c33282cf05f6040c18081c1202e0c8418f8319002a015c0048233112e33c40bc8ce0912f09040a788990a3a225c4449023113d226627a849306da156244bc03d121602a449d42cf81420d64086c10d0a6d0416167888d020704140028102911b147c07286aa84871994056845d0156005c00980390016002400886b504851bae12b8f7e848701c40508039021a14dc121810301fe00d428f86ea848701c404c849300720b3c334803501fa22341988333112e333c668844908a6115466986ab048617f4295852504160aac25a8cdd09563f2c4a64897814208cc13084b5112b095c12e8cde911b0b3c37585430a8a0cda375c3fb07c11a1e1a584fd076d19a603880068ccb02b422e861c8b6b147c1fd838707c1086633085b4821b00fc01e8ff681cb13d427b8354815b117405580850142005c0098057029e002c0048687043222a401d812911ce039404680ac81cb039407488fb112a01cc086809e81d30c2417d830101d10436162810d0d6e19f43838cbd04c2114c22a890704de3f9418b89370ca2196416f86410b0224ca10cc219042e1a1c22e8085002601cc03a86651976330433483570dd51a6612b84b48ccb1a1c03a80730432085c22e80850026005465d8cc10cd219940e081791971199612b89c28a6f22b401d88ea85331c1c18b421985320c8418f82e30d0e1174042801300ae053c005807300ea027c2498cbd16be32ec660845308aa331c29b83fb0ab2149437586690432086c18b87070cfa1adc0868463113114de042845d013e2d7c004849301ca06ac14c801300ae000433281c105e3156c7a481a485331a1c22e80ab010a004c004829916c232dc5ae80a100e632ec11e8537066d0a66004800b010a1a1c07281f5197a1174050801300ae01640a78073013e124c229845516ba2d845af83370bfa0b4414c83fb0ab2142428f852b0a4a09941784299810a1a1c22e8009001603940fa8cbd00e6004c02b803903a6027c5b08b5d066e0ae40a7888d112e04347ee888d058a053c22a8b5d16c22d7c65d8cc7066e08641688317053223920bcc25302f200f44854669848a081437786690d32118c05746878d0e0c74462c011033922462d1859c8f8702a4485466586420b8c0a7888d112e0b1408686b70cfa1c1c18b82790bf6199235ac1ef03a51a1e22e80ab010a004c0048687012d1aae1fd836f0ab11a1e0508b5d16c232dc11e8233066e32ec29bc1ef1972098412984b5914a00ec471445d810a028401c800b00223fb429f854f092e126c24880ad00e20d7c003803507c1091e123803f007a2722123c9ef00762a82075c3531c1103960ba8cb6815b0d4c65e40ab810a0284009801500b200e400580ad01560c6c80280e501d504de3e1831681d7028401c81510636051429785290a4614f4284832f0646053c09b888b11b22344467865309ce184c08788cd0d6a1adc343867d0ea61d6429d845d08fa12d446a85ff0c0203ac46b4137814200e418d900500e24032055c24701560c640a885370a7a04dc08c4537848e0544050803901ca04fa123c0ab06160c1c18182fd06420b8c0568151010a005c009801500ae053c29b88c71116236446288c3117e194c15f803f021a232c35a86b70a5a0fec343867d0dfe1c1c18b8275048e235415284990c0e180c2ac88d109f2235a29bc0ab06160c0c17e832106320b8c0568085002e004c02b814f002214dc447835906160c1c18182fd06420c7417186aa911f225449c891b120e194c15f810d0d6a1adc343867d0dfe1c1c18b8275048e24d415285ff0c0e180c49889370b9613e431e46eb88c6095c48746ab829e270c80489f911ca223432982bf021a1adc33e8707062e09d4332819f09321a5e12085fc8ccb24fc01f88f28a6f02ac183830305fa02b400980570072002429b852d0cc903a607489388ccb02840a8813f0c3b01c404b4537829e270c472888d112e09bc29b40ab814200e480280ab01cb039407380068367084c13040ab814200e40a881450a5e14a429185430a7a142405680850026005402c814f00161aac055888b11b22344467865309ce184c08788cd0d6a1adc343867d0ea61d6429d845d08fa12d446a85ff0c0e18042e688c511ae0b3c31e40ab91b6004400480570026028404280ad0d56224401c900502a205142a190070a5e14b429485230a7a046c0a78901048a02ac34b86990cca19a43c7874111be07bc4fc888d111e0b2408686bb0d021bac0d98071064a099404c84270ada085c00480011fa208dc11984250c82334c30e8cdd0b8e180420a48df8022237a480c8df03de27e47e589c291bf0cdc11e819e91b7028401c8151028a150c29f85fa912300e40a881450a5e14b429485430a7e0b3c19b81ef13f217ec7e589c304160992447c8db007e237a355c0a10072401403886aa85e30ae444782df05e2))) (q (ReplayFast.packedGroup 6 0x3bc076800681d300e4127408b850602140bc84b50a6e022c01d80a911ce0d5c477408b810a05e429b8283096a0a44144832f0646053c45488a3116e195c1728ffd011622bc24085bd01d21234458861308ca22cc27480f3036503a61fd8357025222c430988b28117022c0e985010646072a042c32b064609b40a7828b051e0a141498085025600f40748a23145a29340488a470b7a096c1619013142503a61498285051e0a2c197849b012203a41fd812901d60d5c5148a5714a6295432b84810b7a138413740eb815228d45108a31146e138424085bd08c903a6195832304da29445128a2f149e16f412d82c320262852042c293050a0a3c145832b064609b44d689af137602444db85bd04b60b0c80989a8810702b405580170026005402c800b00220214041889d007a232c1ac88c681a723341fd812906ae234430988ce8113176c46a40838142053c7f680d3011e024404184790a7e151c24e84911366288c5238a4d149200f42de86570c2629142328a4b09d2290c1c380f10229021605681530156021400b801300ae01640a78039001600240088105011222a401d812b007a239c49581ef01d20b64087833701d60c241808939120e02a4497848f0219043e328865d0cbe24dc49a8095057224b2075c2d903de054c19b830905f60c0449c8907015224bc29280eb021b177449a40eb9236054c04a892d01d6045c2ac83fd07f224cc494810d203a2372086c2bd1ff103ae34b80ea81d303a435a408980220024005805900ae004c00b80ab015a04140a980a1021e0b64044813d0a7e151c2a8848d0932124c08681ef066e0c2418082e106120c0422e410d807602840a7810d11de23cc47686570c26080c478413d848e04f215cc4810571117605489190bb62452170c90f1f96252a09ec12b007602840a7810d06ae23bc04a88ed08f604f4328865d0cbe23d447982b98b7213ac137c53b207210e209ec3fb025223c430986550cae23d447985cb0bf9022616c814f007204f41378547091a126424988b1116e22bc32b86131166022407881ca84df117445282b90cb6197c13788ba8573117445281ef05b2054c19b8309117617ec137c5dd116d03c60788006848f07bc0ce413d829e043409e853f0a8e123424c8493116222dc45786570c2622cc101c089000e03c41c68114827b0fec1ab88b1027a22dc32b8095115e184c459812906421ba480d889e827b0fec32f85fd0b9a04a42e588af116622e432a86128253054c332410f80220024005805900ae004c00b80ab015a04140a78039027a04a401e8247040611e42a8848d0932124c28282e108ba07bc0a985b5121e25244a2826f0cae16f4172825b123e0ae408745b58152245448686570b7a184c232891109d216d448442e1927611743e1420383de1874101823d06ae11740a982e1121e252432b82e5123e0b4c17d83370cb617744a542e18152245417086ab0cb61a62355c153066e0c2434cc5db1231199627d866485c309e432b82b905c20c5c48b87070b7619f41d3c6fb0449080e0f7815308ba242c1378699040624fc32b82e5123a0b4c19b865d074e250234cc30905f6250c815891c8c3b23f41ab850591fe02a447c845d86021ad2123c03b02a602840a7810d11c20fec12384790a7e151c2a8848d0932124c47788f311da195c2de861308ca23c427488e905c70e1c35583b6848f0fec01d8129029e08f4479865704f20d5c47782e3048e197447a83a7858e402a123c153048e1562171c4fb0a0223c430988ec848f14ac2ed88f6847b197c2fd413d80220024005805900ae004c00b80ab015a0414042814f0072228c09e902d0d69080e0a9865f203e0cda09ec0a1029e04347fb88a302a604f42a38493204e026c45c8071136106ce21b88aa827b054c451900f036622dc32b83fb06ae22c4101813d0ab1080e29585db1175074e07780068397054c08c41b387f612642fe837b08aa0d5c446809b115e22c420e88b300e2103c5df8612820b02840a78fed01a6023c048808308f2151c2a7849d0922041401d8129039607bc12381b303a6080c137827915d506ce18081b28407074c11e82030cae2c6c0548aea848f0b4c17d90148407080c37682bb15d616f449e423d95b602a458141d3959602a456941cb829e091c5518aa5150a2aa42de865708ca184c2748aa7153e0e1c1a983b6822b108426c410581423fb4248849d0122023c069810b13e627c44de89d313ee16f408a82790cae072c309901513ea0b8c07989df057624f2056c0ad06560c6c05580850026005402b8039020a08f444e803b03a622fa167c3fb065e0cac32c85b311a508f6136803905160a14149823d049f0cac18d81d2847b053c127803b0252285c4b6823d1439093e4a989ad137626bc4d582c50cae0bb4282423d858a195c2824179807e00f44504105815a0a3c141828906560c6c0558085002600e430e809700e632ec0e98698815b02ac04280a1002e004c00a8059029e00440568105118e26cc4b78fed025611e424b849d148e29342768657049d041605680ab010a0284009801500ae01640a7800b00120044069889d007600f445f81051195043e17d8336820b0fec05080d3111605e4038861d013219a401a8687119213c408786bb0d021cd41d3856d020a333c11e824302e1041603880990c3a) (q (ReplayFast.packedGroup 6 0x2bb42ae848507e602442aa854b06660ca41df81bf067e05640b5836b14721c940f4818f0d0a1b6a25ac65b0cbe2bf41b2891904fe14e43308afb05c62bb42ae848507e6024432e8aff0ca215542a58c2f0be615bc3d28aef0d021c841d385fb06d50e9e32d836512320b8c5768011003a12d443f436586ca196c3308afb0cbe2bf41718aed0aba1214048865d15fe194419983290c2617f40498acd058e09e42f9879f037e19f40ac83a68bfb0d9432d865f15fa19742fe8afe8c2714e41b2865b0cc22bec32f8afd0122197457f8a6d0ae230bc2fec5bb0bf914e632d866115f6197c57e82e315da1574048865d15fe15542a58c210ade2bbc29c83be8bfb024c566453988aa0d9617183530cba196c57f8af10cc22bec1718aed012215542a583650ade0d0460545058b2a30b2171c65b0a720b8c00885550aa2400c32d866115f6197c57e85051472157c13e80910cba2bfc32885550a962bc42dc848109d617cc3cf867d0e9610e42fdc33f077d16f632f865d0ba116d6046800685c7196c171853995de196c3308afb0cba2bfc2b7809117050b8e32d866115f6197c57e82e30abe28e4282c0910aaa152c1df834b0a0914de01a80068a0b197432d8aff0cbe2bf457885b90122198457d833306522e0c5c585710bb21194536445d80be0b96347867f0d46032a171c0910cb6198457d865d15fe15542a5845d0ade2bbc28282e505c60efa282c65b0cc22bec32e8aff0ae229b4048865f15fa0ccc194827d04f228e4566846582d606fa172c65b0cbe2bf4578865d15fe16e417285d116a10b9632d865f15fa2bc4240865d15fe16e432885f30f4a1a0436c866115f611742b88a6d01220ccc19482e5037e0564613818f0bb205ac51c445d812230821b2c3bf15dd0b960f481eb1472008c43f42e38122196c3308afb0cba2bfc1a5822195de15bc610421f8bfe0aca048c65b0cbe2bf4330865d0aa2152c2c3822101221204242848915e22bb448c834b08ae024c2e940918442198432e8587043e15b432d865f15fa2bfc32885510a96150c04885b70b7216ec5788acd08ae024c04a833f075e0d2c48c898915da053427982cd05c619f435b87b7022218b406a84d915f212bc2588c1085c7196c3308afb07e61c741b24091843e15b432d865f15fa198457d865d15fe19442aa8335066602444c484f3059a0b8c317831304fa09fc3db8a39123219f43c285ab07e60fdc576887f004a01b2048c661043e15b432d865f15fa2bec32882e50be61e7c3d087a70cfa19fc34187b70f0e1a9c0488919029a032c00884b510fe07ac1fb85aa8123197432d8aff0ca202440478af1159a13ac163862e85cb09fc13c8919011e2b32171c2cd09e617cc317879f05c31ee43db42218cb6197c57e8221147209f4206865d043e2bfc32882e315e20b84172845d0be616ec5668465169a12d443f801b0126246225ac555066a0ccc03644658cb6198457d81e90cbe2bf413e821f0ada1944008818f0dae1b6433f86810f0e1a942d5853907e60fdc0658aed10fe008448c445d8cb6197c57e847d090a2bdc1ad8aec85cb196c3308afb03d2197c57e827d043e15b43288555066a0ccc3d087a50cfe1a043c386d90b56063c1fb801100da21fa171c5b9090213ac2f98435206e1e7a170c6610cba161c1cb85890356087c32d865f15fa2bfc4178af1089611246138c070b7600341618348859f1a8433e86b702250b0e38c86c902d108867c1822085733f0c0bf426f8d8e093e3aa87168443196c127822084db1164212424f8cb6197c57e865d043e2bfc2dd8c2684430884566421f8cb6197c57e866115f619742af8a390406087c32d865f15fa19743308afb0abe28e419785892022196c32f8afd0cba2bfc56685bb1715087e10f865b0cc22bec32f8afd0abe28e404082110443198432e90170b11087e32d866115f6197c57e855d15da157c51c856d0cba2bfc3288333065e087c12782010b12161c136834b15e216e4275826f033e05640b58acd058e09e4110862f0dfa1e8c3dd426f8cb6197c57e866115f615741b88aec84db196c32f8afd0cba2bfc2a8854b08ae2bc42dc8b8a84b71a14354424f843e196c3308afb0cbe2bf42ae8aed0abe28e42b6865d15fe194419785890b0e404456685bb058e093c19f834b15e21204275862f0f7619fc3a68438849f196c32f8afd0cc22bec2ae8aed0abe28e42aa85510a96115c1bd8025013e04ac04d421f8cb6198457d865f15fa157c51c865d0407162432f865d06660cbc2e9816b032d074e12085d28367036c3028bc882f30d1409ec55b0e261eac3b2412b8a960cd41948071023104a6155807d0429045e19d8380822b30b40e48bea821f0a7c7d2410d80620422082c6610cba161a07cc41700061d143bf866e81e30aac07f40ef9f5a0602076c253183903a60d286e10cda1da47b040d380fe02b60188006815706ac178408b85fa03e40a1408981120b0415e897a811325d41658996810b087c08940838642150c0a14017802e004c00a805700b2053c0058009015602b40a98083065e0214045889d118e00f446582cf07f6022446680d308f214fc2a3848d0932233c46a80a90c26230c4688281118216f423284e905c62322044c3fb065e054c28084930ab214ac29288d9119e02a446182870111022e074808a81d7) (ReplayFast.packedGroup 6 0x150c39284771666118c5bf40b38cba196c3308b3b059a13cc32f8b390022087c59884350166253c2448278816f052c09640b3886a021c32e865b0cc22cec16684f30296197c59c86510aaa152c19983290e3a024c56c81110d721af433f86830dfa1efc059862f02b215b40df80b6886b021c02b80a10cc2196c2a58543066a0c8406a81411422036459b84d908fa253c38e8f831715087e04380570142197432d866116760b34279865f167219442a58543066a0c842dc8481086a03540a08a1101b22cdc26e84d90bfe103431587bb0cfe087a21ac65b0cbe198459c84810cba2cec2dc8087059a13cc0a585550a96044435c867f0e9a10e419f83b706d706ec5c54279829609fc096c0cb06d60442043c08700e214dc043c0570142198432d8543066a0c840a08a11010e2cdc06c8b60810f197432d866116760b34279814b0ca215542a5808704f2253c38e8111178a1af40dd86830f7e18bc09686ec84f3021c32d86610642150c02b80a1066a0504508865d1676197c59c854b014a028c599809104f210d459884190c36136a21ac65f0cba0cbc19084270b722f142ec823704c909e602b865b0cc20c842a180a1066a050450880a3014a197c59c8489010e127c32e8b3b059a13cc0a5829508fa2cc42dc8bc50222176411b86b9177219fc7d2821f8e9a10d2043c65b0cc20c842a1805701420cd40a08a110652035c58b80871662087c13c40878cb61984190854300ae028419a8141142211f44a7811d0e3a021c019838b03762ea2043c087000d11f632d86610642150c02b80a1066a05045088551014a2ccc186c41908ed021e32d86610642150c02b80a1066a050450880d7162e15441948073056217fc26782791662021c4a780a508ee2cca13cc65d0cb6198459d82cd09e6052c32f8b390ca216e431587bf0d061af436b42758cc219740b5819f8b1e19b45c1412d859a13cc328854b0a8616dc3928712816f0eec336816a816716ec13c822480af015c33e865b0cc21adc32e8b3b059a13cc02cc14b0225015e32d86610296197c59c86a100ae253c244827f018d015e32d866100ae2b6432f865d00b21c7404985d11765016632d86610aaa0cd41998059110a033403640598cb6197c3308b39016e2ccc23e87590d82197459d84f302961944096830d04ea024405980cd1422145429d8059025d04b632d866100ae2b6432f8b39016e2ccc23e819f0eb21c1c360865d16760b34279814b0ca20ca41908317019a177c04880b314221454174853b162e082c15680d5025a016602c8b42833f198432d81e703c6296454080cd0d7d02de32d866100ae2b64383865d16760b340a5865f167219442aa8335066602d405b8a11012209d41778317019a01b444281e703c6296435f8a8080af1b04350865d0cb6198459d814b0cbe2ce42aa8335066616ec39b894f033e14cc23e848116662cc404386fb016a02dc508809105de04bc01c806900ae221237dcbb30376187622a861c80af196c330865f1672067c2428b1d08fa2ccc29986a10e6e253c13c87070d82197459d82cd029619445ac80b5016e284404882ef062e04bc0f3805714b200945a1419f8cb6197c3308b3904f2197459d85bb0ca21e7c2f986a10e6e067c4a7461d8df6001a0cfc65b0cbe198459c82790cba2cec2dd82cd09e60ccc1978b590c3a03340ac8b43033e062c52c473784f2052c24480c68db31a943c586d8859f053416747258cbe197422385d08d471e8c35147098e120c5a22ec14d08b91a3e35187a30d1d1c86598809515b11c7632e865b0cc22cec32f8b390b7216ec598809315b11c5e0e78bee8e27136c2ff862a8df7198432d85550a960cd41998329076e0e2c019803507122cdc034811901062cb444289a7142200f406c8b948ddb15b41df46a78ec21a9a374cf3917d11b6e01980068b6b16d40b946d7859a044a363c07508411afe199832f07451aae35587568d6b14ec348c6a30f461d6a340c6810d211aae3e286be859f0b3c06546a98bd21bbc342c7ad0f2919be1508f7e8bfb04f41a341d38cde000a0ddc6850376197c32e81d2837705ac330865d0b0e06ec2fe4695819a01bc060466d8cc2197432d866d0d2a2cea34bc29f040d1a1632f865d1eb9043e257810e8bfb2fe419783210bf906ee0dd856f0d0906ee330865d0cb62cec0dd866c8d2b15cc54146858cba196c3308b3b06660ca40df8a830ae62e0a336c6610cb615bc2ba8a808ccb11541aa426f869209bc0b346138d0a1a520b5c16b0c2604140dd4613820a196c32e8b290cc2184c592461d829640022fdc24102e905ae0b5810506660ca40de817082d7196c2fd8ad7020a19745948661164a05ac309c22114f517ee082865f0cb62c9c32e8b29042e16ec2fd85d3185d17f62fe8bea8bf7196c32e8b29020a19845928333065217ea2fec26304aa02422fdc571037a29ea29cc7650ab512d62ad8f8507010e9e018866886d71adc3dc86a086cb1a043c442e386660ca40de41bb86660ca40dd42218ae22e0a0f2c78b0e410246330865f0cba196c3288aff15f62bf41718aed07e612142ae83651232053413f809114da07942b885ab0f0e19fc35183a70195024632d866115f6197c57e82e315da1574048865d15fe08841d3865b0cbe2bf432e8aff096a16ec5668365123209fc3308afb05c6)))) (q (q (ReplayFast.packedGroup 6 0x1a0a336ca9704422a6a2ecc6d30eaa1a3402385d901ba181c5e445d98cc2197455e8221157d087e19a80390106087c0e38a6114ca26fc52f8a6901ba2f0210fc65d17ea087c5db412d81d200e432e865b06660c8409681d90cda1cdc2ec8789170e073c5c78ab51566180455745d981d200e4199866d0e6e0c841be81d9025a198432e80fd0f0e16242ec87890f3e2e1c5c787a1039e2a4a3d0c1a10c062aca3cfc66114fa298c2c98b868f1303a41e48b868f0f127c19d86610cba0ccc19481bd1eee161a336c0e9025a0cec32e865b0cda301430d8619052a127c3c383850e5e1d54372871703511e1e1e48bee8cdb0ccc01c832103b20df42a5854306520acc26e866d0f0e2a4c58581cf0ead1e1e1be854b0a86137419a803901060f243ab89e500822a52336c37d0a96150c26e83350072020c32e865b0e9a073c1e48745156a2acc557836b8c060daa074c0e9025a19b210fc2a30e4a1804539412d8782198432e837d0f1a00c43c3833b06fa198432e8333065206ac0de8587072e0e0439787550dca069c0d28295043e04b23c3c5890f120df42a583290bb2150c19082b309ba1e843cf878716c212c45c747878cc219743c347a186fa152c2a184dd0cba2d845c784b10e491e7e5b082a3171d1e362aa854307c103a6074866d96aa00cc5bd4505952a180454d416b8f5a08543668f6681d3198432e865b0aaa152c1be80e90b122d541dd878d0c36186414a849f0a0a05ac1c1872f0eaa1b940d48b870b2e164c591450586660c840ea86610cba16245c3837d0a0a19b43cf8a6917051e7e2cb8b2b0aea2e0a336c6610cba16242ec4505867619840d386e50eaa1cbc1c285050b22165c53345058cb6015c336850514d51e36194803106420acc1be854b0a861374330865b171e2d8415184b116162c3c58a8591170d1e266028b6e8f0f2c3c1108b128e4b29c43018a7e81d306ac1be86610cba196c2aa854b06660ca40de8587072e0edc39280e90c36186414a849f1f9a069a074c1ab01d2152c018832906420acc19a81190cc2197419981bd0b0e0e5c0dc81ab000a1dbc39787550dca069c7f881be8edf0df42a5854309ba0cec1c183810eae02de05b87618b2e165402b40b78cc204ac2c88a971302181c05b4757978612c461b412d825a07243a6cbc3054630da392c37d0cbe196c1998321006e07645d3873717561d2c1c184ab173e1c945cc865103921914563474b86763da2074c1c101d100fe01f8875008221ea01fc03d007e273a3a2c6610cb628044ff859313951cde32e865b0c3603f430c4723803a078c22e47218b3a0e047b987808e3b14843274713951e3d8c55c470784aa0a7c37ec1810df73cfc0d146ed880213dc2ac46d9881201a236bc5cf09fe18f2360c337044e06e235fc08108491ade166862c8d5714bc185864e8d2714f42a083ba8d2305241f28041025f14ec355812e8d0f11fc1a083668227053c27881128b53052c164811284f301d42258422820b09fc244853b0d22031a010c54b0aaa09e408283b7004200cc2d4410586660ca408281bd04e91a0e2c381bc8bb315542a58333065206f41dd82748b53001c039806f00ea1762172c14f04fe1224172805c84f3197432d865f167a015c13c8b210aba2e0213cc65d0cb6197c59e805706660cbc1b88682843f087c13c40218cba196c32f8b3d00ae16a42af8a5d00420ccc19781968043197432d83330042197c59e8057065e1a0e0ce8a5d0abe2e02328cba90bda2e821b4cfad02fd063e3b7855a8043056432e865b0cbe2cf402b801106d21a4c3288023004229744a8855f04fa063c0a684890db2032a328c3690d6e1a4c008865d0cb6197c59e8057110e16a42af8a5d004a254413f848908b9063e13e818e8b5330945d0865d0cb60ccc190868286d3004432e865b0cbe2cf402b865106660c8459083f30aba12141b487230ec21e345d08687110e07ac2d4868397d2074434146bd87ee117235bc65d0cb6015c19a855506660fdc03488868d27015c32e865b03d207ac52e8023110d1a1e2aa8333066a01a2341c1db159119fe3b086928cfb07ac1fb805a8c3b11541a945d98cba196c32f8b3d0aa2150c197832108ee099459a85df0121163e27986d70b1e18ba2dec473017d16ae1b883508b1f1efc299c7610d791456330865d0b122fbc5f485a317d5067e0cf89a5133203744b5419f833e27b406c8b14890308dc109447d87b60e5221ac07b1ea106fe0df82a3053a2ff21b5c0dd179109e632e865b0c3d087e32e865b0a96150c30d84dc837f2f2414f8bb883773f642d541b386e200aa0cfc0db01ae283a095c65b0256260a096cbf5176e0a8c0d3412b8cba196c5648ac103662a7205bc0db179102ce12081b8810f0dc40144057810e2e2c059865b0cc2015c4d3812b0cba197c05b861d0bb102de32d866100ae269c04a85bc81670dac043c65b0cc2015c4d3865d1676197c59c85b90b761c8202bc65d0cb6198459d865f1672155419a8333065e0ca41908057014202cc0369015110a253c043816b1686006c52c81bb171616ec56c9017033d021e32d865f0cc22ce4199832106520cbc02b80a1016640544a7827f0912155419a806d110a021c32e8b3b059a13cc09685b9166210d43438b1d003a02da096cb8b0aaa021c2a583b70cb6198402b80a10aa2) (q (ReplayFast.packedGroup 6 0xcec0e281c71ce206bc2ad87670eda1da43b287ad0eaa1e5c3d586cd0ee61e5439787470dc21b0c0d38333049605dc0b28163001a002467b82bb06760cd420b84a7095a0a9438086ff0e221f143e486f9044617b42b385e30cb2192219ac33b08be116c2ef856b0ace0fcc1b3871b0f8a1cec37f83d1054a12b41c243339f3e33da0dfc705062d003e00781bf0676095408c432f862e1c44387432984aa061c1b441bf84aa0cec74781bf01dd0c8610481a903af3fcc37941bf838e35540e082550676156c7ce87670eda0a5414e87ad0eaa38443ca872f0e8e06fc24f810d1b7e118c2f486430c4506fe19d8417070a118c1e081091b7d003e12a81bf03ae334c19d855b0ece1eb436682551f3a003c0eec1a10301003e19d8f9d052a09540df833b0ab61da43cb86e1034a1ddc3b387ad0f2a1b34007849f0c46190c2f2817f0abe15e40edc6250c41043603b81310219003e0e3833b0ab61db43aa87470e5e19cc3b387ad0d9a105c1c1838508be0f941ce83d10e761f1433d817f0006062400741d784aa33540dfc33b0233156c3b3876d0ed61eb43aa877f0d9a19cc379817f040a057c00141098062042207bc55b1e8e1df205bc1d7063a0772041c6450ca1008e3aa868c80430ccc19783290642020c0108039004603dc0ed811904c602dc003807f0a0a1a0c15681bf150d09d61228295042902e62f685e6812313441ca406b8efe1e6202bc77f0f61008e01086830046116401c83210666076c041832f0122098c7af82688047008401c83210666076c041865d0cb615442a183290d06001c19a802308ee02e402b8077055a186c0df827480470084341803906420ccc0ed806b00450cd619a85430642050c03b814480d7008401c83210666076c32d86831576197c55c8661156e19743c68359154a15745f48c250c8a30ac30c84d51809008e01c86610cbe196c19a855506662ab455b8abb157227342c8803d184a21e41b5855d00d6008c5524683838e1c5a0b7c1ab02dd19d6313855b0c1a3f4c3b446718f2e1df2336c7ab0d860592328c60f1eaa1eba2ecc1810a97000c33a86d28a2b19143cb877d0b3d0e2e2ad80030cea1db2010c0f70cb619741c580208a0b196c32e838b8c32186c041832906420ab407d8006816f02dc5d6825717b10dae330865f06d5008601080830cd1030e03b813101850e0603b8006823301bc08c436b9572286c2af8ab6844301cc10a40f781063efa010c3330642075419482b30042196c07b8bab174e08845ca40f781060f6c1ca805501ee001a171c6e70c1e1c0c3d942758cbe196c54e8a990bba2a1a110c2a3173207243228a9c840719c420b40b784aa09745d7405781063d7a010c0b700ae30545f181c90042305a096c2531efd04ae322859e8123197c32d809080af02dc02b820281231c4c04885dd0bb62a2a048c65b0cbe1c4c04885df15750426098805480af042402b802182560ccc19081d50106152c2a1832f06520abc131812d0c8a008426b807f000d04b65f78bfb04aa0a7c54341158f5a1dea02bc1090676198432e86e9170e1d8432280570b46156c08a876d0b0e1d541cb872f0701042661b8bf503920cec096810917ea0cec10f8bfc84070ccc1908bab174e0764322820303922e62101c0570cc2197c32e865b158e2e8432885a30abe2e8c1018a1e8213042414a8f58843f0954077412d8a96150c26b807f023104ae03e81198106001a084c083065e0c8403e8215021204c413440b7816e152c2a184dd06520c84159865d0232305c5dd82a302561414010412b86660c840ea41198232152c2a184dd06520c84159833303aa008432287a482330ca419082b30cc2197419981191866161c2c48397086e06ac0d286e50eaa1cbc0ea876e823330dc1948321056619841998119185607542d18a96823330dc5e4854b0a861374330865f066a0ccc1908c2b03aa168c55e8057158603742ed85dd13a22adc54680bb028103a61cb8382816f070419483210566198432e80e9067602dc2c38397086e3da43b740e9982a07245f140b78a96150c26e832906420acc33082e3171e02dc07481c90a2a2edc2588b0e81d3198432e8c2d0eae29c45878571162502de3a682a303922eda041c6610cba196c19a85550a860ccc194832101d200e40ec80830c36186404580b7071a0e2c0348587037a088205bc0830e6e30140968be2810704b4041803516f5008632d80211582181454e4083866603a401c832103b2198432e832905660dac2c4878901060e241c68275170e087c0e7866d01d200e41b586610cba16243c4808306660c840ec8389071a0ca41598275043e2dbc5c381cf078200140df8215048a17647d040838a960ca419a811900720ccc19082b303b2198432e808307162e1c0e780b702561a0c54987a1171d020e19a803906661554034832101060764330865d044309d45c381cf0d061d14558822115651d162c8887d007a2742341ca670b22298a1b5c0e90072198432e833306520dac3c683890d050dae3c3832906420acc19a80e90072020c19981d90cba152c3c4838f023206f41d7879f02561e9405b874515662abc1b58a928f4b197461b874d0a0902de0958661016e164455e479f835603a40e7874d181a069c19c8f4a8f1303a401c80368f0f198432e854b0a860ccc19484dd0716) (ReplayFast.packedGroup 6 0x3c79644a186760e2a152c74b022d09367f38fba8497168c2b441bf895a1c42086c0230dc904262508109049a17fc66c81c90de60434387833b1f8e156c7a981150d0a3dcc7ab86670706045c0d281a9093e06b40d882950ee219642c885e904aa096412582a51fc22d8c0df410d88c6072419d855b1ea63dcc7ab8383022e06a424f84ad07920a5408644a18212129c1268cd90eba0e745e98bd508b6117c3bd8e7a88670974058424d8eda0426253833b0bfe1df47318bcb179a39641ce84b51f8e156c7a983c507861a147b98fb71eae199c08483831b6612842318413085210c4326875f08661efc3bf85a30b2217a42f1824d0be51dfe2bd8577036218aa3bec4a7067606bc675855b1ea63dcc7ab86670edf06943b585a5873a3382253c4a70eda16943b746f38676168c7e3855b1ea604547b98f570cce166c1c181a90aee190c24f82950de51dee19d8fc71ea6198408a8f570cce06323bbcfbd03491dce1b883528b4b16940e4833b1f8e156c7a981150d0a3dcc7db8f570cce1b340d482950eba045c1c183c9093e1dc42d185910bd2097408647718aee166c31286430c3d04367078dbd021a354a3aec1c906763d4c7ab81a50ab63edc7e381150ae61d742ce47618bc2166a2d2c1c906763f1c2ad8f531e7a04547b98f57034a06b40d8845f08b61dc432c85a30b4a15cc5eb876107051dc62cd85e103011dbe3b68cd88e270614389400f82c6003a3b6c1af06763d4c7ab81a5039214e47c68fc71e7a10342b6837d0bfe003c0b18d248c8f073c0d244a78eda332a1ccc4a7078a0e120c6c5a303ca0b9c0d681b10319042608b838307820f2424f84ad1a960424702418d873e0632173c1cd0c8e166a0f2c5a3034e06942bc857b05ce070c27782c1031b0e6408c864f0be207942b28567031a0d9a3b6c33b1ea63d5c333855b1ee61d5c1cb871f8a723e342d58ce70e3e3102261c03100420db41b7835900a201540ab8135026615642a184c30c451dae08b85950af51da60048f968eaf06bc3ab476189421d840c0476784ba06020eecfc71efe3cf40ee46e18dc21e6a3b2c1c703011d8e7a081a48ec3096412581188d5f1abc327475d86fe105a25ac33b073a12d23adc48f0a0915562aa862b05c21e123acc4ad1c35083e1b0842706a5058e0c381af1f3e058c0d38245042e0a5410747578ea2127c1c14755838e06923a9c0cd00591d460d3857d052a076a3a6cfb71ee612b41c187479f761d161cb842706a91cfe1ce8d068e6f06ac39b873b830605c239bc3970ae60d441b085688dd30e5c1aa8351084e0d8437447358bda1712399c6e10ab51cbe312857c854f0a9c1094723835617ea390c295034d1c7e0d787168e3b085c2ea471b846e1b9a38bc18b0e2700240b24711870a3f9c366470f895a1b347f383828cc719ac3318f571f1a1c360d381690daf0a5436b470b853a081c0d382170e0b06ac0ba47038bda1c067e386850bcd1bfe16881bc8d230bcc3484109821204340e0829503511bde11a86e68de7189430f46e98bda17042b785648dcf0aac03e82128dc33edc209438180620e0236cc07904291b5e10b82128d9b12b420b41778bd205dc20b4679867a19e2360c2d70d8102160a580848d570fd4391459786761c820a6c5970e8904160a681048b1f052c2c7465b8cb61aaa048c03501211a1e1f686868d6f195435b434986720d222f9c6570be504460a581108c93194c324434786720d1a1a2c3390689017e0a7805e80b7053c02d40cb829a032a063c14d018d03260a680c88c571954315462f8caa18ba316c6550c590e1619d83848b4f19642d340038e06000a361c7030ded1ace38186b28d3f1c0c34f46b18eaa1ac234ec7550d391abe3c5873e8d1b1e2c39a46838f461d4233ec7a30e3d19ee3dc87328cef1f143a946738efe1e42336c77f0d5d199e3cb87768cc31eb43b9465f8f561e3a32ec7ab0ee1156e3b6855a8a771d8c29d464f8eba14ea326c75b0a75192e3ac853a862f1c3418b46418e160c5a001c677000518fe333800288270cf42094417867a105a02ec14f00b918f632d871c8c77197436b45f98cbe3ffa2fbc1570db117d60a7867c81170544045406d82ae01b2033c15700cd01a60ab8068828b05440a2414182a205022d9c6610b6516c633085b08b5f19842d745558cb23cda2a8c65d0c81150e32d864e8a0b197c2fc44378cbe17da20ac65f0be904fe0a8813e828705440a143d18cb619321b5c65b0c950cd632e863e8667197431e42bb8cba18ea15cc2dd086d088e10481d7034d046618b853b0f7a1c3a007c00f02323b6c76e8e691dbe0cf40c381af0ab61d9c3b687650f5a1d543d586cd0e8e1b0c7cf816502c6091412e8009042e375c63e806f019a030404d8459084e104a0e2c66d0d95046612a8e8902323c8478f81af030e0ca400082b902c9046612a833d023105de321849f0c45003e19d800f02ee3bc47378ee9030e3f2419d855b0eda1d543a386730ece1eb436681c71ade05fc122825d1bba0cec0018009190201bc0668695017a11640988417095a38c20bbccf5067605dc0e281af05e1071619d8bcf17a2156c3b687690eaa1e5c39787470dc206940d481ad0362071412c824b062e1c1438787c50e221bfc3b182a5095a105c20a838308be116c27483990a75071619d80ee82ef))) (q (q (ReplayFast.packedGroup 6 0x3b9a1cfc39706a20d841aa842706763f1c330855b1f6e3d4c338874d08263eec231837f0b3238bc03c8da883cb0e5c1a8836106aa109c1cf8fd700fa01dc0f28ee717ee168c37485650af217c416087a283cb104c7dd846306fe16646ed4135811a03d419d8f53088e3f1c330855b001e001c09a81ab02ea05c40c1816303ca1d3468c8cf50b46159c11a85ed1a3d079665d878d046a168c2b385ed198d058e06a80310f1a324c2d185670dee17b46504135801e001c04680f506763d4c22385390cbe3f1c33086670e563d5c2ad81a50ed6058c0f2874d1a3233d43748135046a347a0f2ccbb0f1a04d43748235198d058e07a833b1ea63d5c0d281c90ef9023607a833b1f1e3df4007820103ca02340d5868502ea085c103820504aa19a40b1408d801e079400380f506763d4c22385390cbe3f1c33086670e563d5c0d2876b0ef60cec7a986670e563d5c0d2876b072e3e3c7be870b04023f1c330855b1f6e02323d1c62b0f370b8414c408d86a20d841aa842700de02340b9818304961e6c6d48463082516662d185650bb616620f2c0f506763d4c7ab87a3034a07240f247a3801e0cec7a98f571f1e3df438584470d0a1e3664d80311985079607a800f06763d4c7ab8f8f1efa1c2c7e386610ab63edc333872b067e3f5c0d2876b072e0d54213877d1982330c5ad83990826116c0f2477d81ea0cec7a984470ea300c4648468586763e3c7be8fc70cc206ac39b81750de6085c0d08206888f19c43958f570792073c163c2c7034902ae0e380aa84db0cec7a9872b1ef20e5c446422d84aa05fa07ac33b001e03d46928f531eae1cac7e386850ada1d440d381ab02ea085c3be84470706127c67d8081045a1e8c13684250f1a0aa43c347b180f6377a223c33b0a72197c7e386611ea63d5c1ce84470e6e15d43d187b11e311df6007833b1ea63d5c3a881a7035605d410b8f808ea30cec00780f51ea63d5c7e386850ada0a543a8826d19f5111e1ce844684db02043d18693042a1ef412287850c86184413685e8888f0e5c76b86e906aa111c77b4751852a0cec00780f51a4a3d4c7ab872b0cce3e3c7be85390cbe3f1c330856d053a21fc1c1849f0c421d440d58175042e1df43dc842300fe01ec10282571b5921fe1ce887f1a0d22361c1888b893e221e03a8fd4910b09740bf487f872e1ba41aa84471a5521f6269807f08491cee0d5873a8f1b18643c684228f4702043d1477d82ca1df243dc257041121e60a080548f8b18943d847c38db23b423dec6230c3613e43be47bb96fe2df419b40f581ea1eb467547b98b9e18822aac1ab0aa91ede12a817a8aab15540b845c78862171a3d9c25504091ec62f685c28f5f06940d58171030605f2055c7af01551eb63d687af83060cec7e447ad801e02ae19d80ab02e108b611682a68f5707e410c47a7842e05ca3d2c06b0da11e8e11a81348f4309140bf479f80e637623cdce450e163b9a3ccc4ad1ee110ce23184328e7f12b47d940f581ea347209bc1370c9103d667580f502661cfc19d8f530e560e0c2568cc489871cac1c1413582ea084c0d5872082670cec2ad874d198903d60e381c101ea1cfc64f803103820cec7a98f570e56199c1c18117093e0f043a88055034204d409985430c460aac7ce8cfa81eb130c64f80f50f2f0d4c213879586763d4c2ad872b1f6e045c20983c108b20d7a261c39706a2327c07ac3590062130c00380f500a91e2611a82108ef70e5c1aa84550cd200c465086e919351dde3a687718dca1bd4385471f80e2388a23cc0711c4911163bb8730858f045c2b9859c8213020410a400f82121c7c007833b1ea63f1c7ab872b0cce19c479e8685058e045c1c1849f0f2a06a437982950ee2164472f8445084a116423985e9048a097412a82151b690b1e163871f073a333a163c00f06763f1c79e8f531eae1c7c3cb81a9052a0b1c3798e5f0302091412e82551b7a1b6473642c7801e0cec7a98f570f2e06947e38f3d0ce2042438f85730b3a166c1e283c90ca61e6464782c7088b01fc03d80810ece1112163c71f19aa1c7c2b6810916ce2d8c5b2833f001e0cec7e3866106fa1dec23c85ef0f12159c1b682c68f131e2c22087888f331c7c6654797801e1c7c3cac1c91995042638f81088f2301cc735471f801e1c7c19d8f530e5606bc3338f57034a1dac1ce81c919c11c7e38f800e8f1f316c14e8c7282c7058c710471f86763d4c39581af0cce3d5c0d2876b072e072438f478d89fe15420e9cf7d03a51e2e211842108d21d2a3c4c74b0ab211bc21247878a4e150a3c2c6210c360c1431e477f8c46186416a85508efb0b6c2a8476d850e1412349c081042509ae0eb820684cf09ac18d82668afb0a747c8400f801e33622aac1831f9111166ce8fb11b690b1e5b28183031230fc016802b06a20d4c24b806309fa1a4c2ac41098212334a0b4cfc501ba011a0b2c075088a108a007c5ff035e003c006839d06763d4c2ad85390e56199c1278f8d070615f42bd8345069205a40b284e1058e16fc2aa475788920d4a3a5c4bb098e1562388c37d006d1c3e31085510632150a2f1c25d1f3d129e3ba853882c70a74751400f86763d4c7e385391eae1cac3338f3d1f1a1d5c0078163072e3de2194cead038e35da0b1c33b1d663c440b18ed71d660ca4788400f821215b41be85ff1d86) (ReplayFast.packedGroup 6 0x5440a986070c0622324a3c15102a6180445cc8b913d525160e4814a92870a041344941893e0e5249fc1cf0b39173614685cd0a0924f60fb806c88a311342288336808f011c0d4493b87260fe41ca49398c6218821fec3fd0b6524de29783d091ef13dc1a9840111ed24d611a85d6926701f4109828104290dee29f854106f60d7a471c2f902ea238c0b9493186de0d4a468c3f90e9610944688422925f10ec1a9492d89fe140c1aa492b918e147c1c949299ea619c44484927867a3e9a078c07d01e124961968151063e055413180bc924705440aa8af3140a028c4a3491f82a2055457b8a070146252a48ec459017d246e0ab815112330f6c02745bd82a2055403d85bc922f031c35187089227074c10443ff884e027a025c3ff009524462578416921b2f8412e8bb092170a040b9468f84fe1224064868f00b924261f884e90c99091e1418246920f12bc7dd41b7836e06d415b4787860a1e1a482c2db0c75240e01983db07212406247841491ff0ff42d748fd861614bc0a141f189f20cd2025c1f1009601a230bc5210c2e0f4247dc499092a0d4a47cc06f1b8923de28e833711eb1234245835291e70d541c983510926147c27a83fb066d23b628e88ec8a9312ac7dd42398472064c0b9434586c60d121dec4070b650ee61de8549077114ae29583d091e3133c21248ed891a1b02474c3c90709239e27b83b691cb0eb41b7833691c70a0c47140bb860602ec294814491c707d416882b691c3054c0aa80731fdd237e15780fe91bb054c0aa80730131236e1fe81f30b6523662a08549021204a426c48d78b1a162420185b291ab101c2d748d38a5204fa468c48b119f149419b48cd899e0e4a465c33b15890e7e129839e9193123c11e430d89160c32148c2910a09044627982e11fb618b41518110918f0ebc1c848c185be161419a408b8a52022a3c5c4cf07260014211474b89ee13f4211402180421e2a376c0210e951b0601086ec8ab3008436043378042156215bc021066d0ad615a8319056d22fe01a82ac917b178420b488d911a283245cc0d9132d068e39d81a2916f0d243c9c24f0f2522c63618206915f0bdc32448ad933627ec06b8b08915701fc2698100915325544e280db138122960c4817c91473f4c7ab81a70aea183244fc2a30351227616081189133094c10248978bda168c42f488f8672063a446cb1301ae268a43fc00d068903de07b812a8f7b0d841a347b988620d1a3d6cf8f1efa08123d3c33b0ab51e8e08d81c100a91e5e01980548f1b3eb47d0420388c6080a086c03509a20e4a023c10d008d1df630089ec8ef7112c2104445839e11123b7c29f1efd1c0612b87008ec3197c29c475d801a0d223acc18702f91cde122821704211c160c187a6888b111408b4669806a19a2015c18300551bde08e804685c70b8c0d446f383a205f2374c1c902f91a16170864a8cc301cc10940ef839203ba2f7c1c90301179625584168b3317940358f8e896b244c05289d8894f10c41a4824f088f0ce42ad43c38bda3f1c330856a873f152c0bf42f183920bc21ccc6a3019503f607e8006850f0a1c11e42e780d2019c0fd802c85b3072c16c809a85a70b4c0e542c789ea1372125c0731fe10796183814283bb168c253857a839b0f240e781a08387134c03f842283430cec7a98f570e5619c4163418d8426084414a82451e8505be02a804f02c707c4036408d81ea02340b18d03073a05bc3798d1882df0724672416381ea0234007816302de063419d8f531eae07240d48295034a06ac7e38f3d0e56003c0b8818302f609140d083830de612b471781e50429068619d8f531eae07240d286710ae61d843ae418d82de0cec7a98667031a388470d81a10b460e74382857a831b0cec7a9872b07323f1c330855b1f6e19c43338f57095a1b341c1845b073a2f6c5ef818d1d5d06861198e1882df0cec7a98f5702de072412a81dd034905be19d8f8f1efa3f1c3308f530ce21cac7ab816f0342070a0d8c4ad070506860d5817102ea1c2c0c182171c42081410385a30ace06842ee859a82df12d43ac838482c705bc046816301ea07243d6416381ea0cec7e386611ea6111c395800f0362070c0d581710306058c33441b18b4a045a0b6c18302d905be07a833b1f8e3cf4046816f0306037c07a833b1ea61cac1cc8f8f1efa111c00781b1038606ac0ba8217040e068403880d5000e1694379878c83870cec7a9872b07323f1c330855b1f6e19c43338f57034a3f5c3b5839d06fe2f6c757841708b606320d8c33b1f8e19847a986710cce1cac7ab84b5022e2f6c5ef8eaf0b46092c2b38485031905be07a833b1f1e3df47a98f57001e06c40e487b3034a085c0b741b181ea0cec7a986670e563d5c046800f02e206ac3b741ad850209920a5c29d1e9904d60398ea081bf07243db408d81ea0cec7a98fc70cc219c4333872b0d5a003c0468135038606ac0d681b102e2060c0e6839f0b32168c39b85670de60b9c2bb81170706195c2f885ef034213941e283c3023205240a580df177916d60e48fc8873f0cec7e386610ab61d341cf81e504960d843cb41e580e638ba0e6c0050cd1070e09a8005011a03d419d85390cbe3f1c330855b1f6e3d4c33886670e563d5c00785ff034e06940e681c30ed60e5c1aa835106c207941cf85990496060c2da459980e6)) (q (ReplayFast.packedGroup 6 0x35c1e5835913f9016e0a38059057e0a64088815702a20ba406b805b10e904460ab815105d2016406b8875057e048c2b6815307e20fdc456867f0afe0444330405985d2048c0ab8151028e054c198815513ca248444082c504e625ac3268657091209dc49c85bb033e0bdc0938b0f00b20ff45854059828e0ba40a889e502ae22040aa892112d6193432b848904e60b140a9812304ee24e42dd819f05ee049c587851b00b215b41f5803d00b6078c53885810cc213cc3af87bf0c5d016e320868100b509de02c8b8884e7016416281551242048c2b6831504fe09dc3268acf04e6172c2c7866084e70554490827f0c9a09cc31d85530ed901660aa89210aa616dc02c827304fe18ec3b6864c80b305544908059020b1224042c96b0c9901660ab888100b229c40f1815512420ba42a9815102a6155c3558b05010a14d427884ed08ba22b458680c78022400a042c15711020554490805914e2078c2db82c502a227941748553028e16a416786b90a66006c3518a41018e0a4408f864d0cae0c5a02cc5b7058a055c4408155124205444f282e90246154c19683a30cc219542798105062607ac58785050b061934584848907e2016404286b902421a8c0634105874619842798157110205444f281230ada15142ab8105161e160c58483f10bea1a04346805b074a00e401e830e8beb055c4408123074619840828b0f0b062c2416286bb0225041632a815711020554490815113ca0ba42a9832d028e0414282864c87470b1409185810b0a2c3c58484f107461aec02c43a382ae22041fb81eb024615b42a285570d021a341b285f5074a169c01c83c9061f0df41f08b0a858b048c187831105920b141668a71159e2c4c2c08b0f0746055c44083f702aa24842a9845d0906122458685cd0c990e8e5388acf02ae22040aa8921065a0cc4008801b07462902384c62f07e21a120ddc1eb07ee06ea35ec15302ae21c44c882e90246078c0f589790b0219fa33dc57f128d192e1f8864b0cf60e9233fc15102a6267c06b8a088c9b0ba43268b108cc30ba40a88153111919360a88153129d18ee174815102a62b7c4eb80d9130918ae0ab815113fa220c01d8aae8c5319142f44605846e19822f9c0810d2618ec21145bb8a8a0c7c1e84487872e0e4a222c03302ae054413d43ff8c8a189c434439987921112177c2ef0c0a180c50742ef8efa2792091c12305d305440a9810316b909ee0e0804c84330e6432641238a8a0c7c2a181530246086406e815101b625344b287250c4609ea10cc15702a2155c19882e910e60bbc0a8815705d221cc091889302a625644b588b904fe122410c84e7028e076c0cf850d0a761fa41ff846580260e2a1ffc25b01950bce2a886208433054417485570662196410c42ef87ee086610c89e685d3153419382e9066a076c31142e982a6048c06c894d1326076c392861f04f730c461a85a3185104de0ed819e824704dc2ab83310246254a123c51b115d048e0aa8137124225ac588848904fe09ec0a9899102ae22040a889e5028e0c9c19881eb07ee048c09382c505922b3c538845d00361194520412382aa24840ab888102a22794091811f05e60bbc3478a9515be004400d82471481049e0f583170cfe1a9c2fa811d018d04160f5848904fe0b3408281270242245a082c2cd09e60fdc0f5848904fe046408f810484f704dc2ab83310cb2254a0bcc6a7090e18a209bc151116604dc06b817909120ba20bcc151026e035c0ab8875116605e44dc801b03ce09ec4a686bd141105e60a8813701ae22cc0bc827f05d325ac5054179853604dc06b815702a221d42ab833102f207ac1ff4179826e035c2f98151057e1c942a98147065e1f0417489d502f2282c14885b70b9625243158a0c82f304dc06b815105d22754459815710ea051c2f982bf0e121a8c18b8629129a2824299832f0e9e1f043f883270a9a16ec2a885b70b9e280c276817885d3051c09b80d70be60afc38486a311660ba406541798196044c21c801302f116ee09b82bf01ae1c940a88153064e0cc44a48a0d0d6e18ac2dd857113aa11944544629803a032a2f9c1510cb2253450442e982a204dc06b855706620ba432c83ff84322822174c13702a2035c459815710ea00744fa8011042e0afc2a9814702a6155c18b8533022622b4174900314050ba60a9815507fd04de09b81db8a8a0c7c2a1413782a604dc4d1854d064e188c19a413782a2054c4b182e911660b044b589a104fe12240ed865502a6055c438815112c61c942a281470aae0cc418f8c3107a2067c28d85f30432267c0f585a3026d17ce0a8815312c6146c32a815710e2051c4a6899f03d60fdc19781190f5218a42f9496b8aa60cb411e49558c420f42392c545063e17fc1e8872492a3055c0a8887303d6279a45cc15102a627a406c8994914f05440a988b8912705440a9815511260364453494f9342035c505494981ae13cc50648b382a2054c0aa88b301ae226a392c54d064e17fc19a815702a2054c2ab819f1292251c440894f03c607ac39287ab161d253e0a989910a9a0c9c2ff8335162613cc166815113ca146c17b86530aae0cc44a8894f12a70864587494f828e055449081571102154c19683f7023212244a7495182aa24842a9832d04fe253e11e8b10929b155c198821892970cc418f81d49293) (ReplayFast.packedGroup 6 0x376a271c06f1bbd130e0378dcc894b01bc6ee44a38f623baa244c06f1b81121e213892688d701bc6f0446584ae1aa21e5c717079621fa22ec187031631da17ac55b124e093c17a4307860e05021fec4c30e290fd6001874908210f2e2b98568849b12b4126838282170ce408543a5801a0e8e19c85fc86ff0e541c8851d09ee136a145c28d0a0904f614584911fd9042e09e805a81c3042c07043658c4e183218bc2a30c190b0e161875c862b185416a833286270e5449d88ce8623148c09f430f860e0512186c15502a6025a185c30907a10bde14e8f8a85eb066c1a442ef83921d9a175c1c90eb10ba6040821085cb0a8c79d42e1852a1a4a167c2f905650b2627a84fd07250b160c382be8583125420a42bf84ba05fc3d280b8857b08743d9429b80f611ac21f84208533133c466829191a20e5213fc7a1042109de7f4841284e712b47b6426f843a226210cc00d03cd07ae006838a83cf0ce41c541e38956249a0edc4270d8d06ee26d801c833f23b41ca419b893e121a0c6c1c90319066619e873282f3053c484414786da239209bc8f30721049e19c826e82470a0c4854119875e24aa089c19b06560662088c0331231041628e830c81bb12542e640db8066246a064c30b126d031e24c829081130204210405f85fe185a02ec5031181016e0058363068d01661d785aa807707f41fe401d85d2054c0a8813700b20ba401d801d01b605440aa815301ba222413f848902ae21b432b81230ada051c303850d05d6016c4b484e5058218b43df87c10ebe0cbc1f883f703c625744b285831151016e00e82eb00761434303805905d2036c0a8815502a60374444827f02ae21b432b81230ada051c02d84e312ba15fc2c28965115207ac15e81bb065e15743e4895b0c9216442ed895f06ae258202dc12305d200ec00e80db01ba0174286864300b205440aa8153111209fc24487dd02ae21b432b832d028e0c9c18f853b04b617742ed895712c2017c23280c90142016a02fc15102aa054c44487dd02ae21b42a9854508ee0284082405d82a6055c0a8886d07e20fdc4ae857f12c9016e13286230be5007602c865700760ba4091815702a2051c0a98893091209fc00e893900b6036427388730b76067c2868111007605440a982e90246007449c805b01b216ec0cf850d02ae21cc27380591126122432b856d028e277c02e864b06fe0d644f1405d80760ba402d80d902a2054c091801d127216ec0cf850d09ce0164449827f0912195c4f0805d018e05440ab8873028e279c1fb821880bb05443f4815708ca21ca02dc03b05d2054c0ab886f1126016c00987e10715016e0a8815305d2048c00e89390b76067c01d89590a1e055c43785b700b2224c13f84890cae15b40a3805b00ba264c02f831103c625d42c18581131a1c24453405f82a6051c449815710de05444ac850f00ba264c17b811907e2022433d898c80bb07ac1fb811880b70ba4091801d127200ec25284a304f2307a00ec15300760ba402d80d91126017427184e1131e0074174803b00b603640a9815710de02144c983f703d60164449827f0912044c08e80c90d4a1a0402f401d82a600744c6411382ae054c43783f703d60b9200ec15702a621bc2a9855700220074801898a80bb055c0a9803b05d2016c06c886f010a264c1fb81eb0fc2143c02c889304fe122432b81470a76184c232811300b90466089853b0c260172044c15702a621bc2b681470a6a0fc44c685830afe0224453832f0f8218b2063c58311520b24167405b8aae0cc402d803b02a2054c4ac84e702ae21cc02c82e9112609fc32b81230ada051c0ed819f0232031c1f883f707d627844f389e30b0615fc46d88a9114e271c164862d05ea1e6a063c2e9007605440a9819f023214344ac84e700b2224c2448657024615b40a383270a9a1d7c3df86b7018e229a08cc3270a9a17fc1998946822300741fa8218810b155c19885b280b716cc4a8405980b20ba401d80db01b205444b589e880b300ec174896b02a2054c45c80dd12cd00ee2a9832d007608f4326403b80b200ec0a98085062605444b1815511360cb418f848900b60444064405b80b200ec35e866102a6055c43881e312f2048c174899103d619fc2c1899b09de0c442b686a105c2016c3164113823a049435a80c8810b054c0ab887103ce25cc1968331118900ee0a8815300b200ec042410588ca0322042c15502a6016444d815710e202143f180131f2e054c02c87e30ab50216042815302ae0164438810502a2258c0aa889b065a0c7c34781118142028c13489868077258c0ab88710076252c4bf405b8bfe151418f815102a60ba4330805900b62642082c15300b226440ab887105d20cc41fb83eb0cfe0ff44ce405b8c060f440cf405985d201640828b3f0536016a082c15702a20ba402c80d710ea048c2a28153063e078c0f588a90cfe16044aa815702a20ba402c80d710ea07ac33f812302a6078c454858313f616044a48661057e15b417786b70f7e14cc089405b85d20164459810505d20164459805b04fe0212063c6230665016e0ab815105d2016406b8875057e22cc2a9814702a6155c3208299062e0d94353817913ea044402d8127023213c427688ad0196031c501412785d2016406b815113ea048c2b685570662049c2d385b30cfd049e0a882e900b2))))) (q (q (q (ReplayFast.packedGroup 6 0x175c318862884fb0ce43cd819f0c8212b414e855b1ea63db446589270d623d5c1cd83c50852038c0d48b6d0d2109de0d5858a80d709dc13e837d0d4e05643c8806b05dd0bd63188873127109de03782f504ed0a5e14e829684ef12dc3c8833904ee095438442f584fa00141ed8395093e12dc06584790f220ce412a876f0f5a3064493889b042e0bd421384e78c62175a25bc7910c8111e66e68e01128a139a216c2551f410a5e12a86a2844b0a7419c86ea80d7118c12b83390d521abc375855b1f1e1eb43b78701085a0a5c7db806b0be2105c2f482250a1a12dc37c427d8672181c436833908f21fc413e447984ae118c23c873f05dd11e6231825706721aa4357855b0f5a1c042138fb7042e17ac36685d508f11c7e15089071f463e42303c339031e1b0c2ad8f730c0e1c7c25681b1124e224e1a1838a8e3f0ce4320871f1145181e19c87f10c0d222619c800b0715220626c801c8f93047407147a9839e06a2260c3d307b20cdc1d884c1072515ae10b856b0ba91e860c283688d43094c14f86a08f3f1e442fa42b1853e1e820ddc31f0a9a0c9c15881ba8e930a1c2ea47178a86186235cc2a31f89139603984e48cc301cc6b4464980ea1d22314c06f1ba5138e0378dd088c3118c12b84790d521eb438084270e3909de037827685eb01bc3d440cb8432032a177c0711c4109f60388e1c84ef01c469641dd80e239320bbc76708c609da065c0cb067205dc287888103ba096e7e38f3d05dd07760398e5682ef032c0bb8339053a3dfc12a825702d301bc6d94135800a0ce417a40cb826a032c0bb83390c5215540908463000a0ce42ad8f731f6e1e6435484170862127c0398ea71d463a7c2fd81dd0725048603988f8823f01bc0398dde819704d40bb83390c5219847a9872b0f323d5c2308005019606644938463093e19fc1ca83c107b61e7c0e3816881970ce431486611f8e3cf47c7806b1f6a1a6c0c78177026a10a427184630866097448885e90bce000c08f8121015e05fc324827d0016032c12d87c889c704d42188427067218a47a9866708d6079c1a186b909c519860398ea48c531e440bb421f80de37da0cfc06f1b9d05de09a8339033e220c327868f0e2e118c12b8f9d1f1e0a547da806b02ee18a4444419f867204d40cf80050cc23d4c7c78fc70cce3ed479e821f1126118c3548417084e10c424f8393072e0bbc45486b908f1224e19c84630d52109c21888ae843f1a0432081c9043d198619c8135081a3e3c7be8fb51132118c3548417084e10c44578661011a12ac44948af90da095c38084790f5a1c762f5871c91330ce40cf86810c821c7e17881ab02ea085c3d9419f80de01cc38f819f11311f0625787c08d6f10c435b48ad80de34e2454c0711c31229e03780731bc5228e0378898833f01c44368e3281b7036c1ed819f12052236120888d0bf5226e0388db0913301c46d6467f80e619fa449c07300e238d235cc235126a1ae40ba488d82e606ac0c18f6a8f5f07243d7488980e2385a441c0711c2522060398e708d1f01cc347487f80e639a2353c33910d904d603a86a7067204d42fa85a90c7621b67d6886c826b0ce43c881350ebe15560e4855505e11e4619c87f08d4f01d419c85fd0f2201c470686a71cb921d631088738c3221c617f854290df0f2408b486d84a61eb4382817e8fe33d4c0c78f570d861c2a3f1c36106bd07760d5839703b91f8631287dd842e175a3e0c2a101051efe14e82531e89176612985d88e5f3e6479d468180e61a0229ac1870e5d129603984a48a1f14d403c850e8f63375c0408df28f5301c46d7452b861214aa3d0cf991f891e7e0378d3a8f3701bc6e4477d88b202c22eec0730bb91db612989128ebf01cc775475d80e635aa2bdcfcf0af51d3e0d781a48e9301c47234733866e1bb4221841c8e5f152c379472587be0f5c19b471780e238122d3c5a704110ff61fe83488e133eb43b246e18792232a35ec4d507251aee206808c8d7306ac39746b788c6095c37080b88d6b0a7479d46af8bda118c38046ab842e1eb2354c4630331066e002824f1f6e1d740cd8fba8d4f0a7409646a584a63e82351c1c718390f3635783cc8d43072460e45838d4202042c145cd80e6173233dc0730cf5180e301807b010236d2350cdd500f63b42347c0711c0d1a366eb807b1db51a06038806f1b4117de03a85f68cff01bc6eb466180e6198233dc0751db519860388e2a8c9f01bc0388d9c8c9b1a34327464b80de37d2320c06f00e2367a31dc07500e2387a0ebc1af053a13cc0eb8f868c5f0a7c0d445f580ea17d230bc06f00e236a2303c0710c0d17f603a85fc8c2b01bc6dc4613801a3342303c06f1b49180e73580791b7517f60378dba8bef01bc3cf45f580e201bc6d3452d8a5a05022f9c5f31976020466045f380fe01f467a45dd80ea3b9a2e6c06f1ba907160c381c50eb1172e218846a8b7712bc15086748b6f009c2fb802c896f19dc25b426f84de3e5427845a980e601c4716416d82da05fa2d3c0e30d621bd22c7c2a3114503b60e380ec8b0701e46f3458189aa0e5221ec43d083915ae2f5856a8aff06bc14e8f7a8ad3390c14e8ed88a77100c2d7453580e636d2278c18709e114ce597843288d701cc235450f80de36d2279c29d034d13c6129817e89db0a7c0d344e780e201bc6d544e580de) (q (ReplayFast.packedGroup 6 0xa7c5e3462b80fe18aa440c0f116ad1a6603a88808cf305440a9803511420402315c15102a618aa2a5c55302a615340aa854b013d03fe0a88153006203fa315c4d1006a04022dec07d0159152e22b8075061910462a5817c81e31a645b8807901e200740a88155017a082c18640f182ae0544198831f01e222fc2de862b00f205440aa891d0c5601e40a8815511be2dac24f8411173a105c3a08f3d030207245d244118cf22df2078c62b00f215140a881530a9a055445584d909ae03c40948031048a02fc22c88dd16d6109c24f8b7d16a610447f487648cf319e43b241bd837a3f1246fc2450179235e00681669143134426a80528df70c9c18f84cf003a0ab445086fa918700c437d48bf8066075402648ab80f605440a9815511d92286193831f117d22060a981550892026243bc3af06a121ae00481851eb5014e0dd815102a60c9c18f8053055e1bf601a80fe837715140dd4699840218ae03789248b0b0ce419d8bfe8aaf071c7e44019922a1a64487401382ae055400c88770026230a00cc15702aa006400a886a85671d540decf3f0ec9053605380a9114100fe01f8b8480b71514193854d063e0aca029c545064e153418f82af09ae007201fc1ab007e0534029805b037a00c400289250df906f6198831f03aa055c0a88071124a013437e405b8a8a0c9c2a6831f1101014e0a6803f06620c7c0ea815702a216f402986fb009a155a029c5bd063e15142a1814d007e0cc40ea862b03560cb40ab8151064e15340aa80050dfa00c402981bd055a0f041ac835d003a00a4210849f09ba0674213861b02e618c42c2821706a2235c4558bf117ba016c5f348ab8392069436f86e51e7a3dcc37483850312304a37ecb9717362e440e482530ec51bee0a88153064e0c7c03f88ab11bd155e5cb8b9b17261efc5c842b38566137400e414d91c218aa01fc557066200fc2d9814c807f073c2a2855700720f84198831f03aa06ac0a881550b7a23ac05e8925048a23a4109829511e600fc37e82ab0df63e845f08be509562fca37ec1cf0dfa2f845f284ad176923ce2a2854d09b20aac26b48e9848a073c0d581a50dbe1b9479e8f7304163e8400e8be1093e23a2475c545064e153418f807900ee22020a6c31f0a8a150c0e7855700720f8419881d5065a05440aa8269029a23ac4e58a8901462d5a315c327066206e20a6c32d063e09a40ab8151079205344868a90807f055c0a8803f0c5523b605f84190131239619e833b181d2206156888091b7090418648d796922d3c5a28b470f7e2d2a467c55302a615340aa830d0132090422b48c5855a00723c9c44f08a60cda02dc05b0f261cd2145c1f50339031e47d80c7051605ca05dc191017600ba441c08105fa220a2eac44b0ba923060fd806c8fc30a8c14f8e068d17122c27f833689e70c0c060813e835b082c0d640e781ce050a0ffc2f904d1010e345804283ef102c0ff4135846a1f82083c303026902ee0fb8170812b082c04086bf113602540818107006202ea221c443084509ae14e826b09e522e619e8f968a4318c449c861b0a4213d426c41d383a615f22bdc57b034922ce04b902f013522be27a8521066d22a66a28d8109623652451c8a3114f229c25684af1e09229e78784b11df5228e7218e39095638da3a1c7431c2e38342558e0a8e871d0c25884af1d09226e0408422841b01e410648998212250c34948938e5204ae08a812a828301f403c8140841b097c114820c91070c0c10a452d809a14b40284873819a02fa0ffc1ff00d11f8647182128f830c040f982b68f3f126420a479b8bae174424c8791851a08f239fc58b0b0e0b7c37cc4ff06650a4614883928dd713d4245851d066d1af61a9835511da108a35bc51f066d1a9e0e381cf1d85089611282530b9600d401983390e123232351c035196d1a4612081728c9f0f6c2c042f786760bda2ddc33d0b75192619d818e898300d426040f9867a03e206dc03301b5190647b8354824f0034093463d806a1af22c0c0350b0118a60e385d88aab02bc2aa820483d705d40f581708c1307d416f81bc8c0f0b4415645f18c6218622e5c0cb000d155610b80c5013514363df8d6489c709543b244c380e201bc65244b780e632aa252c31d055912260398edc88f318c42c641a388d6085c10386ef0de23cf47ab81a302f911ae0b98175030606ac37d817c88c33eec2138f7d00ae081c3f0860c888f12b419c892711263db2214c6310b0d067e3228608819701cc065806b067233ec12d8cde8337149c1b541219836104a065c19f019601ac19c811f0d0219fc09081c9088e063c1788fbd03563cec44f8295114e0f142e5819b0aaa143a1e2c6311272186c46b831d0c790e6e32282e2833f032c0358339023e1a042568c19024211ac0e4818f1eda0bc47de83970356227c2c68631114d032e03580cb094901ae0cf806b0672089431d825b0c9109f63df8e9083d7085c0c18f92833f01ac19c819f03d617f20cfc79f00d7086403541358506098a035c13500d609f4129846307360f143df80051d12067c14e83db12823e921e2c4630e7d0e6e19c825b110509f632789450911067e6ab829d0d4505a6016802903f6065a09ac135044a0ce417786b708c104d603580cb067209f40b4819f09861904006829d0f82063c09a8f8b0d86109c2718207042e) (ReplayFast.packedGroup 6 0x11e431885890806174417a84f70202126430e805f0c360b4c25285b285a713dc26a83b680bf017c1e242798a7e18c42e8879109cd08c628f84bf07a60402115c0810e623ef43938f8d035e1c3209ec13d084103fe115823101fd03ce11b82130ef6112c13c809f01e613ec16943fb899e0e3a08cc3af118e04641fd412b8f52073c09586de8f77073c31743fb86aa0d441fd831e8f4701ac00345598ab2230420483508f3b07bc18081d4877718c431983ba810f0f641e9831f010e051c1aa47938c6216222e4c0cd00510c1e027830700a1127627483ed06820e82160c5c905810a4e24e829304791e2668881af19a11dc6274864c8edb0f5c1b6835e8ec30ea40804733892a03741438210854f0744494422f845e0a9a079c41901e6027a392c03303751106237844102011bf63b087348df7133c13c46ed87f6102402743d587aa0e42375c0cd01790486231812108651b1611b82108d8308dc05cc21304220a5412281bc816302e4058869f8d3e1e7235ec2330426055c108454b801a152a35bc07300251ac6202858a8d5709741fa447d806611f231fc33d0c7d155634d8f7d0aa91a6623a83d906bd1a2e01a84d1052103ae2eb8073042603ac04e420b84161e1205dc28f0339021e1a8835307f20c7a034c34b019a021c05d840500d20c7c23a80cd06b200a409d8063063d1a1e0c388d68b8b10fc08044bd897a059216cc7610b89070e22581c281330b6404c413d827a0262283c4cf084503ae16a850701d6072a33cc0770a6d090e1548623060a08520ecc319064a07620f6c24303da0c640ec41b7836e04041d6834c87c3147c1f0464188820d52009c0130f1118ae22586c68b270f7c1bd40fd82f219f434340fb81f603f22c2c4fd080204022acc4051279154e3538d608a9b12ac7b640579efa3ed402b82071f7616fc306454b801630fa232c46510f515160ea80548a530c7c1a944f389e6050a26dc29d1c6d136626c8cff053a332226cc2a3053e32ea193c07508920c9a04ac4d30252025437344c18a3e0dea16ec005019a025c16e88b2896b04747f14451800a1082222c131017d0ff629185290d7d0fd60c08b2f01610e161e4889307090b8e32282a303920b8a1acc06f10e50cde36281a686630c8c14488b2865b12ac4654327864e108209ac4bf0201004e0098134864f004c35e431f80261e4a189c0130d150ade00987c0855f004c189429180260a4214cc013115d09ee00986ea84ef004c260426180261cca0e0c0130e4906ee0098298836f004c2284195802606da0b5c0130c81055e00988e282ab004c46841478026051a09bc013026d0086009802082a7004c376415180261b020a6c0130ab10406009833681ff004c15b40f188620ff2054c36d07520d42053c01300660d7c3758394814b0ebc1aa40858b0e16340fc83bc80b710cc3d18766803b168413b4019802601ec1b8847306be028c1a984350e960fe421d86b68027021400e833d00263e5c372815102a6016c00c849f02060a54157401d803a1a645be408596a6016c018815102a602140528100810b127c00cc01901090296038805a803311640aa801d02ae021c19683310031028e1ac8350810b021402d862b00260cb41938331063e03e43dd408581fe239402d815302aa01c404c842716fa004c1fa405b80b60c9c18f88c5003a15142a680a302aa00740ab808701e2154c2a2832d0662021426784770033067400c4085803a05ac02dc8e10a8a03c42a980ff08ee055400e8157010e0cb4198819500330cb418f80f104d21514198854303aa02140a68019014e02a42c9805a8033154c196823d063e15142a188810032247c5458af51466164c2af8c228033154c196823d063e15142a18151003227742ed89da8033154c196823d110205540528018829b22040a88155037612d4491405b910205440aa814d00b502a6440825d17d9029e440815102aa247c05480a7117506ee440815102aa248c05480a711690536440815102aa05320b5c699037503fe34c801c81471a6426c4013803a028c0ac815702aa021c07f8b7116822204078832d06620c7c5b58261033a094c00940a3803a055c0aa80a30012021c5a040a3865a0c9c198831f2031016e4e680a311dd00fe19e838a803b2dcc0f3800d003a16145b28b71007e22045b58253067217ec355854a803b079c2c2801d0df6079c0068b65065a0c9c198831f0382233a029c72f039218fc14a816a803b2dcc19c801d00a6161426d8b5300b6111436a405b82ae054402d803104f61b522c2c00d01fd136e00e8339170a0c360e786d481ff23845b2401d80a60a5400e830d0102136c07f862b093e2de45a988cb07922e1226dcb5d05462e3226bc11d0c8a1fda186c01d0a8a05440a9854d09b6135c03e86fc8383032c3dd405396e219e402981c111860c3410b8b53171a0a7c10386f11eae0abe7e28b6a83832dc433c8585064e0c7c157805b17122e345ae829f003a22ac0d481c10d621bd47c3877116c919e603a86788b0b1614029867980e206ea2c2c075114219e42c28b7116e62e343b6800d11b62d923b6c29f11021db45b548a180ea0c9c18f82af00b62dc44508b5d1102007445581a903821ac437a887a8d63127c440815702a21ac43e48b5300660132455c881003a127c37286b10f921b6c5a948a1853a))) (q (q (ReplayFast.packedGroup 6 0x234c0cd83c708b615b419c83d306ae0e3408084df0886105423884fb07da37b46be84a91e3113ee19c8f1d1be235fc254c5ed023a1fd21f6c64506760ce442287f7107e217443383ed029212a432b8485057d11c619c8e431c7e13ec72042af91561e44238839084ef00d4157827689af116c19c833d1e1e03cc785864503363ab41ae81c906fe208c01980b684ef00d413b839087630a8c44f8ff50f910abe1d883ab047e0aba238c3d309710f1e23883c708b60ce42398de8878f0f1c238c45b06720cf478343c7814203cc0cd845b04920ce423788ab120604344698f111e2635e426b8e3a85eb0ad440740f388b2116c19c833b0d6611cc6f280f305ea3c0c19c833b1dfa17b41e3825d1d550bd619c845b0d6611bc239847100be041417a44718672116c35980f3067611cc6f2845908e202043628237048a0f1c2f585d4857f19341d0416589760592079c0c508b60ce419d80f31e063bf4755835b08b60ce419d86b308e6379422c82bf030606240168c8289f719142f6841510cd03ce19c845b0d66112c19c845b0d66031402f80f308e104ae14f812a88e30ce422d833b0d6611cc6f28ecf04ae3c14133819b1e021914417445b84920cec19e845908b611c41da83b3020211bc23a8df3093a3c941ad833d06763adc12e8f1f0bda0afc1e38183031203140168c84893b0d6c30e447186b60d4222fc33b067a343222dc0a5075e02a413d838f06ae21da217c51d0a4a0e3a1eac03307a910ae19c889b0a0e0ad42b487e887e7190408043c7815e1a7c2f34249891a122c1a9824884a317b4783424988d2087619c821b867a340a103c771093907a619c833d08b211a423683288363240c27b847c822f0f6c34c83a90d5e0d7a073c21d064e33942a48cdf19da17b419d8b690a72197432f8471022e066437e85c108b2116c22f8217043605cc0c183c30ace0d841f9835f09f6039a08bc21d064e33942a48cdf19da1a2c654833b0a72197c32e855b1ee6063c36185ed16da2da4213842b085e0d541a9839706c206c41e185651972060c0f4838102e6324410b81170f5a170c10383e9078e0924128889c88e30cec676818f1f7a08741938ce50a92337c0f18471084e060c1a983610785152610e832719ca33b419d874719de156c7db823302e6060c1e1836106a6109c2a44747864e339467688c708c632a403c800709da23143a844ed895a09cc3a28926843b33b419d84ed19de08741938ce50ab614e47db865f119e32e4256874704e5233e09487a90dcd231e19d855b1f6e1c0c3668245025232e210ec21d19bd1abe2368100843b33b4665821d0676063c37e86c9084e1abc3b98c4089db0cec2ad8fb71ee60c9c67284ab1f7612ac21380e981d20d52238c171035613b20a9c10102a611c421248c599d6073c1e4833b19ce24a46748fc7054a139c08a8397035624fc2d0858a82d30dc43b9809302d1230e7b78fbd10e1198e0d7866291830dc430e48bf801630ea36ac33d0da922ee0058c38916b003466948af852a092a25cc4c5097122ae1d883ab020115a62b488a185460a7c71440ed853e03b22f4c25d0bd21d9a3d2c25d110a17a63d285e8912704041df851d071d1aae667800918890ca66f38d771c723ab419486aa8e43359c0e38e9c8e2b314c0e38c728693336c2188cce85870d241618715042e3d5c390869282c305847c043f5823a071c1fa48819d3a229463d46b3867a0cec77d42c98592124c08045578d66038a032c1870aad00a6014802d00ca065a144c1c91a0d039e1e082a4812f03342e4802d03f601240cb831b0512039c04b4873838e2292075c23701d521c67e282750ec91f1612a829f03791aae08e86aa8f83074425a86a48f53085c3e2820a85f70bec0ec82ac8923124411f479b880a08fa208c1c708211d463a88cb88b3317b42cc479192760e4c1d881008243047409045ef84aa17ba3c2c1890dd11dee0048c428e631cc477784b11db51cc625684af1dc91c9e19d87690f4d07ce0f985b08e2f0cf40c746498d4a3dbc324463f895a1b8215cc7591e7a18fa126c0711b45027e1cb824c8137026c04f80710571181e38b86071ab91c5e0e381cf1d6504f609e809c897312e408046af843a1aba386c5d30bae1254143429989260a622c9c4f90696164a35ec0730d791abe0c5800902cd0a4603d82908a43148402f468b867a1aba252c2570949029e1ed80a68b0b01fc34540eb88aa03aa079c07501e5111603b8444835b0be40d6422f80e608ba27cc4930b090c5627c83148587003416146ed80ee02fa273c18f1f7a191a173c2430e2d05be36d82e70051013e0028055009e05bc273816288131024033416f800a1bb40b746b1991e06bc64e468583923662205c40b0d61181e0e48d7c8b67095412b8dce81fb11fc07e451f835e334a0f7c1ef03a913ee27786590ade1a1431644e7880a0d42266c2551bb1129612a8d9e81671334080405f80be02cc27381f909490b5e293887084f317c429382f4847b082c3c282f904c502ce31884e700be0b5c2e8828d047a14fc13c8543063a02ca13cc6310c3617c42e884e7051a08f42a785470f36161c02f84fb063a09e426a861d076d13ee273805f094b0b5c05944999aea032c6c042d383f216ca13cc2370c0d08fe27b851d0201080e19e820280bf09e42738237047e) (ReplayFast.packedGroup 6 0x3cbc44b8f34843b0ce41c4838703360f1c10e83cd05221afc1ed841d092a099c05b8819103e177c40643cd87b6181a1e3c3d9067a0ce41c383f90336040428184fd077621d478743bb80ea107a1bfcf3d0ecd0b5e300837f10b50b46168886083370eec19c8011043a11cc0cd8cad05ae342a1dfc6450bd10eee1d4835b86b60d4c06c85af091611041dd404f809e1b6a1ddc33d03fa3464124861d12010b46434859110a107f6168832703f90dfe300859110950c262c8830886ef15bc4034367815212e41c7434f8392154a194c51f1a350c8e03e853683fb0cf40088d21067a07f40c18459195e347432287a519c909960fa86fe83fb0364008826505a211b423a823f067a066c0fe8d1d0c8a0cf469042fb8c8a3cc20fec33d03fa21144318d1b0ae615bc405886905be24b419a42d180220ce419e82fb06520d3c191819b0c8a0b446bb81cf016e208a168c2fb04ca0cf419183391bce0044236803307b60b42191c2fb06ce0d3c1948011067211cc0cd83230c8a218c2d18de885a3240c1bf813105a10d9e06c8339067a3c242398dea869f004419c833d1e1e11cc6f8432986720cf478584731bd90a36146817c85f7004417d83391a1507f60fe85b0864707f406c85b085f7060c19c833d08b20bec78586450f4a3ab2184c59510450bee008819b04ca0b5e237846901420ce41ae809105ae00cc05b88d30c0e208c3f28645078e38fa16bc339072a0e443cd8307016e234c30388150f9a208c3f28645007a35f2168c47d0f360442146c6cf1eae227a13bc4490ee5099613b8339067609942398de503060a32157c33b07990a3619d833900223c1422c833b06723aac78086450f4909de193826586b60cf419d8f1f06721acc06c8f2100223c9c13b8f251202189c2f68865057613fc13242778672187435942658a060d3a0f9c33d0676072475b401182d60cf419d81e91d6e099419e833b03d205ac79180d91e4200447928f1f1202168c2f681f284cb0cf419d81e902d6072479142498492217c41e85611001092612487fd0aba1ffa124c5630abe20ea0d6c11d0fcd05ae0b2846908de040423981e90022036419d833904a210640d6878705ae150c30888d906361d6c0b58f031bca3b3c12b82d0835b0364008846f04a2106c20c84d308d211cc0f48249064e186c19d83391e023c0c71b8de5055e06b4132833906763794755825d04ee0634133426586760ce4146828105f506b619c833b1bca3c0c30d850504ca06b417dceab04ba0b46415882d0b7220a2157c33b06720aa4767827b928a3aaa132c26504d20ba2132c33906763794767826504ae09de41688290b7e2092124c0d9002211bc1288469020215441928323002211a428280d9083207a42d8824906da0d4a124c33b06723bf47808f03112e3bfa0f4c01101b207a4124846f099e09463bf82d70e1d09260f4801101b2092405482510202147408bc5270efd036e054803308fa0f6c48180db014e147426a81170ee6058a128c8f504930cf419c8f0b01b23c24008824904a2240c78389010b4614ec42f4251867a0ce46bb8249067a0ce478580d91e1200447568f07120207442d181f3903e07cc42f4249867a0ce400882511e1907a625f81e9040f186416b862083d312fc28181b786ba0e3a070c0e1013903ce1bb8100802303cc0db852701b20cec19c835d06b6150c32d831b063a0c2446485b10c3a3bfc77e8f0106760ce42d1883b0fe6207442f884d090a14642b183e700821ffc1e7819d0e7a004433e8366836f1bec10380f30a4e02a41ad81e9036d081e079852701b20ce419e8f0906ba3c2c2a1865b1e0e0c7418485a30b621e5c303881c81e703cc193820706760ce468042078df603ce19c80f30a9e1234247848b040e1acc2e883bb0699081e07981e986ba12342c0861d03d1058e183806d02c60c7443c41e98a9e151c06c83bf120607a2079c0d906760ce419e80f30a7a1504292849d11263bea0dcc25d037904d612e83f481e703cc10e81b90c4602a409a40f386720cf407982071a0608fe1d68760840f036419d833d00023c847918eb7040e3a140e481af038a3c7a103c29506760cf40e481a308d608d476d40f381e606e619c849d0d6503ce079838f0c320f4c319810081e7240c31e8339067a08c425f8391020200140548f0b1c7235dc7568339067a25143608ed081b30ce419e824908b603cc103823f01b218c402f85f10c361474267827b11563ab41ea84790b0e181c16885ad111a06e211fc20701e6092429388ab047e0fec267878b05ae0f4c1898620847f092407985271156116c19c833d1e16240c6bb81cf04ee38e43c384770a860b5c18486d9101e0a7476840d9849203cc13b845b06720cf422c80d911560eac11f846f08ea11f419440d9855e03cc217820701b20fec26783d30626186206cc24908b603cc103842f120609dc19c833d1e1638e46bb845708ee073c25f86370a0201bc1c7861f05ce0f0414a82fb008e206c06c87de855f03cc124820708b60ce419e878b1e16240c6bb81cf1e1a3c1c2f68415016e207a103c24901e609dc26b846f11560abc1c784b907c61064239890311a6066c22d856d06760ce41ad8607016e208c40987e51022205c329851b029211fc10343c7823a35f2157c24901e609dc26b846f055e001423988ab1206)) (q (ReplayFast.packedGroup 6 0xe4c1188495103e0ce419e803b063e3c1a01dc0c70aba158c40e803b0ff100f60f4833d0672007c01e84f509960e341af849302020db4681403d800a017431e81e90bfe007c1c783d307b200f426f84ff0a0202dc063805d06760cf440988211032206c3ef850b09660b3433b87b50c5a15b42ba819b0f56200a01ec0c700ba0ce419e8101092e028c27980bf016e35dc71c87e5023a379a00fc05d1206007c0f48248803f00f405b801f120a017408681ad00961a4c17482d5059d00f602e810d035a02dc02580c7016e007c01e83d307b20d7440c86bf097212541b5881f0bb6208a025c0c7067215a417a403d807a017406380b7104204340d6804b098a0e3a025c05d018e204c40a83e509de195419d8339010a207402588030aea0b2c6048f171c7a35ec1d08eb10e720a8c0de828d04e2078412c832e810b01740638813067215bc78b8e3d1e2a0c2415182bb101d012e0fc85b0807b017406c808506bd007e02e801f021a240c24f878b035a031c025839108a2036423982d1007a066c0f881d905be204c40185731039066e063805d043607b4143403d80ba04343c5801f098a240c025839108a211cc46981e5035a031c0fb80b70336205401e87cc85a3031c19c8f171c7a37ac1d88d7a83cb031c05b87e48097017400f810d0f1606b419c83d3097211a40448569009503f619c833d09d240ea025c05d0f16007c1e984b9021a240c2348089018e0ad405b880e803f01743c5810d035a031c19c889b0ad20ad441a880f1066240c1c7839307b214ac002804b03ca20e420f87cf0856194c28d81fd06ae1fec418801f01f90aee17f83d0855f101c43b421b80ba086c15785710aea2102157c05d108615cc4304287902620842b7881c843701744048377100907ce0e781c91abd06b610d81ac818f017414380c7067a0d441b781f3120606b41a741f3850e01747bc81f2852321dc2d841f383e6031a143c28705220174481429186720cec06381c91d55031e19d8339018e0a4478042ad80f63d3a148c0c700ba240c143c3390c0d0926466823b800a23c210ec44900ba0d5210dc43b06de0d320d6c0a906ce0f641f940c7864e0cec19e8f2300ba240c19e86a71b21017602e80c708bd051603f8420818f0c9c02e821b06760ce419e8efb018e0fe40a28de507c210d20a2c339067601740a28ecf043a086c6ba8eab04a60ce419d833d1df603b478281bd10fa136a0a2c0c707f2087402e833906760cf477d821b07c21afa063c05d06760ce41248de5028a3aac10d8d75067a3bec12e80c7010201fc13381ad1c6d031e19c805d06760874063833d04763bea124c0c706760ce402e821d067a3bec03d823b84760eda0a2c21d00ba0ce419d833d1df605146f2807b086a0d7c29184f90841051602e833906763c0419c805d04360cec6ba8eab03a2028419e8efb04ba05141fe8267016e20320a2c30f028a0c0c40640c7818e087602e821c84370174124821d050e1b1c10d83df050e0fe427e85c48493086c1fc835b050e0a441ef836f02a20922148c757050d086e10d828780ba117a11dc4f709fa107a10dc32700ba086c10ec0d90771086e02e835f00ea10043a583b683370ce46bf8d7d01330dac322882280bb086c200819b00ba08742a384930132107210ec21d0336017425c8395000a109210dc19b043a0d7a0a7c8590b22215a04cc21d00ba024420084c5097213e424d80750131031e200835e80bb0ce410d821d033601741a5835e80bb08740cd814700ba131420e405d833608740a3835f06e2013c1d483af00ba031a027c47d0a46013a063c5090b5e0cf468c8067016e0c6411d814f0a4614bc063423b867a32620a7c33d029e168c68d414f909a1fcc01e87d6818f217442a885910a6218c3ec84e108f60fac32c8309029e0aba02ec19b043a0d7c1b8814707520ebc19e85af075a190c14385231a320bcc1ca8005006a031c02e86230efe18d417e80130559031e32186190522031c2fc823b0bad0a4632182bb0ba20a4416b8318850f066c10e835f06e2013c0cd821d028e190c29884cb06be0dc429f83a9075e0cf42d783ad1a32019c17982870576017602e833505b605d2143c33d050e0bea15dc33d05a23472143c30b050e211c15d87d2850f0c2c275847b050d0aee0a7803d0fda1fcc275847b05750c2e3ea8849007a1fba143c30b109a1f440a7828686170c2c3eb87cb02920aea185c14f007a0a1c3f942fb9b2219146ca4287857621242f085db104e0a1c42742bb8ca60fa415d4147828e0d7a15dc5170b220aba124c4490775087610e83d9070e0fe40cd8249070e08740cd843f0775092608084fd0839087610e83db07b20cf419c8387072e0924455823f1e123c2c6bb8ead03a20aec7834249843a17fc1ed83d9067a0ce41248f0b1aee3ab40e88645016e0dac41142bb8bfe0f0444885a311fe1de442d881d0eea0c2c2bb860110c509262a3821d0bfe0f6c1ec83c1075e051c47f835311f6113415d83190bfe0cf41b58d190492060c2ff833d07120bec76283ff1d810e2619e8d9307fe363a17dc33d03a21bcc36786710b3e224417d42f386320cf408982f31a350c6619e8d1c85e70cf466985a308ba1ffa10ec387043a0f640a3823f125e0eb41d7835311fe125422682910efe150c18c82ff05e50a4619e8f311e66) (ReplayFast.packedGroup 6 0x19d216bc00107850b56000865085a300043c640538002014a0e9c00103a50b3e00085d8825b000409642cd800218a2165c0010fe10b26000872e84b7000412d42c3800221b2160c0010a690afe000857e8563000415842bd800219ba15dc001073d0ade000870081ef000407b40838002020a14cc0010ed10a36000866a850f000429c428380023d4a138c0010ab509ae0008fc684b300047cb40038002000a124c0011efd08e60008f9c846b00040c385b484630bac79f8fae845715343a281e2844f02047bc8449110e1d2c044846f09b905e612a817883bf00047c481de83fb00047e38f3d03f9063e000886a809300040c786c9030a0024024873702cd0876000818f1f7a3dbc0fe821b98c231740e4862e83fb00040c2822d1f92072471941fb9c0e09543f083210392384a0fbc49f086907c60008f8a83db145436741e5835e0e7400681e483d3085c17041e584560b0c1c18427093e226a0f0c25501dd077e71782bd1c9d076612a81c5830e053a0dec00f1c21056e3d9815b0f6d06ce22a805e8137026c0ba41ad8002063c29c83a50d921974213856b11ad067610982110e1a0a54312860a804b09042fd861d004a026a0cdc001031d01a62d580690ee5065612e814e82fb0dc404b41798312053a04dc45501360d520b5c245029d025e2e48753012e07ec1418196812f001c34a86eb08ea025a0abc0cd04d1053e0008368809300043d0402786b203347d586950606009c1318049065616da077c00101dd050e00082d8824b00043d6410d84660432089c0010edd043617481570d2503f60008f5a81e70ba434982f904d20a0c142802c810b109c24f808481cf00041c540dd88e61a541ac83030472098a06cc00105e1035e0008f8e818f0de407940a3839e02660008f58810b11cc03d841e80cf339c0738ce280bb3e6c0bf405780023f22025c0011f01011e25584b11c5900ee27980be80470004186401f803e0a7c14e8e52803f3bd41518e308037000402b8f8e80231c24000c33906760174063801b003e008c00081ab00763c047558efd00963b3c040801101121afc39980671e0a0634042859d0b36011c23c858b0b1a3c0c18a86390bda042440f8281056d021619d83390046006c755804b1d9e007c0408f010022063410b8089084e3bf406387790f06197c7b787350eb23c0c11a8e7680cf007c19c833b0046006c755804b1d9e004435f849f1e0200ec06386450736166c14a878302123dbc7b3401186760ce400d80231d563c0400f80c708b200442398f05077e3792025c0c71e9a0ce400d80230676007c14e829f1c6e3c140b5887c808f007c19c802300360cec78086451e0a05ac1e0803b1dfe011c46a835e808f007c19c802300360cec3228f0502d6190c00081ab0436053c16085db10bd00ee19c801b0676008c77e8f01000206ac02e85a10b46162c77f4001803e0cec19c801b0046031c0d286df1e7a00ec77f80471bca00047558efd02fa06040e28183048a095473b8171055a3b3c0b982271106065201dc33b0672006c011803b009639da023c33b0672006c01180c7008d012e19d83390036008c06380011d56071477e403b818e069436e8775007615e419d83390036008c78085a31df9011e3b38eaa8077031c0d286e31efa008c00f801b06760ce402382170076109c0258f0502d621f40448e3704d63b3a025c2170046006c19d83390c4e3c0c11a86971d9d011e06381a50dc63df436f8f3d06760ce400d8023008e3c1475580c7034a1b7c79e833b0672006c011801f0302091417487071d9d011e19d83390036008c00f80c702d621f471b8eab03020914174857d1d9d00ee36e865f06760ce400d80231dfa1cd419d83390036008c00f8f030c5607f43484023843a007e22f801b80ba240c01d80a90096019c02e8085003607f405b80c700760d441aa881900462034054838f05321784411401b80960cf400f80c7003602dc023408580760f6402e80a9063e0d52025c03b00ba16aa011c05d007616ac01d805d00960d4420480230035012e05b801f018e0cf408980478ff200f467281891a3100f663b8c89030e31a200dc03b03660cf400f80c700ba0d540b880a902e602dc16980dd01261fe43e6881d103e1f6c2af801b1911008e01d80230672031c02e879d050616ac40987cd07e2067408981df03ea05641aa81751006241481288208077007c19c833d00463c3c01d83d9016e0ce419e8f0f1e16031c04c403b867a0ce400f8f0b00ba3ab41c8838f006a127c1718e3880470cf419c801f018e01740f4803b004602dc4098817102a20641f2851108f60d546008c0301f9008e01d805d06aa0f641e0803b00ba18f40f4833d0672007c0638f0b1aee38e4011803d0236050c02382fd06060a743e1403d86720cf471c8d771806300478580c700ba0794092803d052a06a436f8689022a01142ce83f7016e205c40c847b01fa204a01ec339067a35dc71c81e5024a028460180c700ba00f441a8837106606a423d86df08ce1a243418179008900f60508339067a38e4063829d01ae3b442c180bf042602dc04787de80470ce419e8e391aee300c60080c700ba0cec09f8de7023a1bdc3f587ef0fda1a2401184e908f61b7c3c081a50b3a167c1f785730a260afa01dc0b7003e017401e839107a60f6406382c91022)))) (q (q (ReplayFast.packedGroup 6 0x61401e409f884e027a02cc17f0e6e03f2017c05903f602e402c802f026a01fc65b41358172016401786a3037502e6118805900ea01642678435005e109422c80b902aa353409a8db482ab133c212846f08460b9c0c6835d0626173c1fd83ab033d02e66ab81351b81016602c8cd3005f055405c802e82ab00bc0fd8224805f016401785810c7a13540aa8c9900b206e4017825109aa160431e8155038e340c1d78d1b0e9e1b7c79e84e2805f089401781b902ae32f2112c059005e33020dcc059001a08940dc85810c7a13540aa82511932160431e84d502aa071c1678cae84a318f426a83230b0233d40aac07f02a906e6112802f00b200341448cc1191a133c2f98cbb194a090c44c82950371089602c822500ee13542c0863d02aa326402c822500ee13542c0863d02aa003468c82c11a39089601780591982133c21a40b980e21b6a02cc0b90c9e016205cc0b9044a01642c0863d07820ebc6478cd919ae0a9c66a42258172016401a8323199a333c1128fab194d016605c8059196d02e633480b9006601647d582511976329412980e704ff04940af814e847f08fc265839484a33f0405cc05904a202e4334827f051200246528c3d1182330c1378cc6851332941668c8c84ff02840738009098609fa05cc66904a2016464682890152002465d8c3d00e60dc40b78773012602e2144c1c70572330a13fc17d187909463348059043232f202cc40d04a2036c017840d04a2016436d806b04eb251473f415186ea0542130c18900ad094602c8231805e0a740d88c8e845b0a741644059805e33347e0805883df0724116412181960cea02cc02f19a607bc0178ccd005e04846a98d4f1aae07240cd80d91ede1ac4452805918a10486017812119aa33640c48110824301cc01782311cfe31bc1b88773012e109c0908dc08463071c039822d81de09d404c41ef805e08b47358d5100e607ba116c02f199a032c64781ef9186223a0ebcd3704de364a070c427081e03820d8c1c70131065e14e816082bb0bec6824157899e221a0a3c073067503e60ae80d880c322e436986e880a305740b5402f80a200bc0ab8903072e036c07c8061000622e438c86d305d6341c1a28c4c80c322e436980610dd2349206dc47d099606c41ed890301b6051a0abc02f00a2055c0048c4b046a31320abc8b90da6055c0c382eb05e6327a0abc06105e61ba46cb40f9801a1aaa030c185189500be02880d500c200cc48183db036211f424f84cb005e04041ba835f08b2036c0cb80f9001a0a240ab419781f204160068d0480c30414054805900c2065c3588231193d065e0c381c70eb21b3c7ab874f022234a2030c77300b20dc46918d251182349c03081d719ed01860398060820b014408286071a0a055e3ac8f6f0e2d0416028800d020a055c11d8c9f128a324a0c7c6d30459055e0c788b902ad063e6cb89451ad9055e3698d25085a33da082c051020a032c00688b90da61b944388c9a820b061c065800d02090506117823709021b1445982a9050a055a09cc1af02d504460e48056820b22e407e86d3042e09fa05ac251031d014610d80b500a200140198d191a3a3264160800d0012340c62480a90ee60dc4030c16f01260632028c0b500a234640308903020a3472030cd1d01aa04141ed81b108fa132c0038079060e10140b1810100c20dd41af8491005a065c18d81410a8904161608c98816b33d44a28d1c80a300340048d0318921dcc1b880871f560d7c0828394805f0f6c1b9840506be04441838051016a04e40f7802e84a3085c0c6423b830e0bca10dc21b07f623341ae823a84371bec10e800504350876478819f08de11a4455421b80ea06ea0fec4cf03fa0e5449d835d07b209820fec469087907ee03a8724833f141c47884cf08de067a0efc1870575067e12884ff040d05ae185875482b7331406fccb903be32fc0a981fb1986061c1358f3d01ae3df41418f5702d601cc0ad81fd04361dcc21381e301be38d20b5c2871f1a0a0c7e98cc90956020c0cf82950c4a05ac10e81e3084e1dcc45084310d0e1f74663416b830e05ac10a422183a20e120fdc20b02a61d0c70b86451c1e07240fd839b052a08043478221090209141788e1482b7032c71481c902b608c20a9c1531989077e1058cc082a732e419e823502a6082c717830d039209540ef8321052a148219ece05067a054e0a98cb8837b18c402f87331eb9054e0de8153198506f6100868f03790d2e1bf826a837b32fc7098e0f04160a1c141865f1eae06f40e4825b0352367414a86d9042614841a5420b996e08641a64153830e015c0e48cc4824f01ec0a941098fc60e9207fc0810c62017c21387330ba6085c105812702120e5c15484790b0e07e407f434d864e32f21a5c7a91c290d0e12a8010867b0784703433b9186066a19cc3c901ed0cd644588ca865f0a7c0b0432b84ae092218cc25702250c5623185e482c3066c0738fbd02c2069a187c2590de903a6493842704e23dcc074430d9c1e392c72681af01b10a36395828c86173ef40cd43099f6a1182181c54d01ce0d0c0f142ff85d60bf612c86d285f7061c02b421b8436318a17cc1c90131000600086fc85eb00043314065800201920b0c00102c10bce000841085e300042cc42a780020a9a174c0011f590b7e000870285b7000427342d98002) (q (ReplayFast.packedGroup 6 0x1c140924247894208f603f8ce082af0164013823c820f046c0fb80e2804f11cc0ab8695020e009a11ec32703bf0424250405980b2077c6998d3d02fe34c20efc1df00b208f41618c92847b359418c8d5a847722ec64a41df83be09dc02c84a1046b323c0068c9483bf01642508c8f001230e202cc05903be08d40558dc4846b077c65487c5196908c645f8cac83bf016405581de843f002c62141df83be337a104cc7300163a720efc1df0407094c00841ed989e002c68541df863233ba0ecc257035101fe0058c4080b3128402c807f1b6a00340048dd504ee316203fc34300fd051615082388257095413f407f9b6600340048cad04ee30ea02cc4a100b20d0c0288e711cea0f240e881ed0ecd016603f8e57094201fc02c8203199901fe250812b03be399412b81d9041601fc2248f79072e051422c85550e5a21bc73141df894204ac250800904ee31341e48334825704ac66e8257053e0c840e78cd882570034685800d1a0e0f2409541d9823a0a8425885a6819f0a7c17c403b88e621f403d8435098e00ec067842082ff0a7c11c40cf82fe033c0dfc093037b05cc145817482f701ec239842502f610820ddcdc101ee370a0dcc473086a02241638157024d067e040833a816b02d40e88dec832b11cc31540f78792074407b4185889618ac2348105046e1d220bdc427093e232c14383c11eca1ef41af403d82b200f20b3c3af0e7d05261478330827b01cc0de412f877a0a42093c51d098100960128690823f0ebc2c641098a961aaa082c0730d8901260ac804881ff0a0411e40f980e61b0205cc149025d02d66f683391be102be25882a30105025e6bc83c91e21018673c88b50941016e0248cd280a7012401780531d12016c30a802f00e21efc0a9405b805e012443f4053800a0124017805300de01c40a980610196025c6db8e7f030a016c6a74097805e01c403cc4ed02a50186017807102a6014c024827d0bf9014e02480730d1e39ac0658e6700a6027c63240538a1e1a3c0c4819480930124073800d015e01e468c404983b2014c02480af037d014e03980498092014c11d800d19e2016613b877a80a70184024c0530092028404b809500b208bc0b281cb046a112413b813c812f014c057805901f23472029ccf70172025c0298009020a09dc625405380a60c9c7884097801a014c6924079864e3412030c0af19e9012605785f700f202d40848cfb1966018423984210282349468381e5012e01246264097830e34a407f8d2b05ae0d8404b4109816a02bc68e40b580c204240c380b5024e03e408f41279956059414d812707ae11cc1af862b06c20b5c67e4141886a12ec239876d037502d60848187015e33d405780b5023e00346818caf02fa312208fc1c9033e09140bd86cb0d9e3e347ab81670dae3cea084c0b9196201842398421084e10d425d829b064e34140e08108817302bc68c4079815e00bc03c81df01723b84017811f00b200340048d0104ee311a08fc0af005e343205cc1df015e00bc17f800d1a020c9c68640af817202bc0a0802f0372047a0cac463110a3fa436640b9832a076405c4195817205040cb861681730504057823109da1a02057c0af028200bc0ef81870172094c27886d11efa082414e811e8173044410f40af832a0504065802f0bfe19fc0c3825d08c622143d280b904b60b1436982470d3a3edc3e380af0826105c81b848309c210e20cac141005e12220a0c02f00c205041d3819702a5050611d814104a2061c0ca425181f2349211dc02f04761284679423b80a601646924235801a03e468341df805e343a0a0c03f028200240ef8cb1030e044465941df83be061c0be81111899077e0be8c4a828300fc0068cf100c2003435583a7020a32b40a08187012e077c68441bf80ea33d200ec59d072e007202dc4630d9a06fc3a083c120423cf402d42318196173203cc68d00f21ec208fc07102a503e607c811080c300bc030815300e2047a116c0af0d36035a08fc22501ce0024006811f192a30e44608c9b02fa32841378c8a844b039c028c1c700a1063e12c818e840b0bf4271411f823e324c08f806519ed080e0068cf0823f00bc03081530252091408f81c5193507ee23c8793072e16842cb41d784ba00420afc5a1127d04d632f8286823f01840178153025209140084061826a01d409a80e7001a00240af80611b1a1d746bb8c5700de23040eb406182be00bc09a8061026a065c08f81b9895a080a08fc8ad046a047a0afc297005e04d4030815f0bba17dc0c3875f0792074425a86f282bf00bc09a80610c7e057c0c381b9023d057e017813500c2139408e84630866306c366406180c200240fd815f0932360c62a806f118234d41378d8882bf0034004815f043e3ca47808c8704de2304795415f83a2089412986a50da23df4102815f00ad089617d864a83f71984244867b0cfe061c0dcc11d017314cc442406180c202e4100806f037102e611680b880c307ec6c08d83030e01846c341fb81720b0424441df86c20b5a0ddc43b024d06e669a8d8303be35a20d4c29d0491067e1088215042e0a540b38fb9035106161e487c082ff10d423980cd02ae131c279415788e60d620aac29d047101460288056826b035401780fd806e001a05cc23b1e51016612c86d300b1027e2d5809f0ee501660c38058807b) (ReplayFast.packedGroup 6 0x97412d8f9f1a49008e00b802303363dbc65685e31a09008e6db825b1cfd0086653825b19b1005e0088091002e00cc011401799c600b47df80110062082c6658ce119d602bc677800d005a02040088ce70062061404e8ced042e000414384271f1a3d9401088d7002e018c0154091805a00440488fc119c50246016809119c1027611781650396020404e80d11165024667481e51995008e00883db0122008a083c257024a1c7415b405983d606ac3b1402d805a32ac0168cfb04b60162076c5691e75016666f802d802200b402c8dcf01a605546d640c581a6004202cc02d03c232a2016c011005a034c02c40b5853a04b202cc5b300b2055466240598352388a016c01101a6096c0ec8cb880470e4423e83ab098a12e4234835f06ea058a00bc36106e60d1c2138020802300b40088023002e11cc03d80c511e201646a48d431a8e10d424f829f010501660088023002e01ec23988f100b2358c0dd8d7080b30044011801700f611cc47880591ab602dc6b940598022008c00b807b08e623c402c82a10492035c122866d020e0ab202cc9451ac9005e00b8023016a351c00b8023016a350c00b8023016a350425280ee802f008c02c8023193e008c00b82a101da08e469840ed85420caa00bc023002e251469840178046005c28640c98c8a119205bc2a305f102861af84c502a1008e05b80a1002e004401180c9018a03b470c8e3303363dbc7de87ae81db004406283431c4e388c14f8202819302d46d88da10f8a367a062c4d1086902de00b80b7018a03240e3826f018a005c67f40c99d4a3aa41518202818b02dc00b829d052e03141018cea818b028c76640b7802e028405b8dc50362378a05bc2971951028600b80b501da047406280170142075c66f40a18142099c05a82b504ae02dc26c80c9027e401456e8ae30a7e0c6c2ed862b0a0a2b82062c0a1016a005c13388d3018a03b665c8cbb01da3322062c11d016f0ad426c889513ad02d62c28010802f004400b8075099e23c410e81b6802f0044267802303fa0014478850704f2081c2e781730c1205d2008c02d002e00446b480b51a6a357c05b817f1b1502de2398017002221f465f8d5f128a361a05ac011002e361c12d8d5e802f0c9c00b40b1854202d201dc00b188d005e011810d0022005c01183431dc2044439d82da805b043401140178046043400b80111d763a7c07d8ebe802f0044011802d002e3aec0f988af013100b601d8022802f00446e480c500223aac75d8eb904ce3a7c75e82570bda005c43e80b703e62404547401780223ae475e85ed004632fc08e80b108b2005c63a81db0215005e00b89db05261e7c21b819300590316011810d0386004465f802305963a7a011c327004608d407340238046067c6658219018903ce24f8082818b07fc07340b5861e3e42011c40d016a03cc01180c51ae23b5c7388ef91d4a052c2518537036238ca0a5c00d04b21b4c12e8f9f1de503160118c93004603cc05a840d029639d472b80c51b6a180c29b8e0703ee0b8a0a5c023043233c2011c0f3016a008c0a58d571d361f14731414b8296352c6ac86a11a5e01ec29b89451a7d052e0a587c51995080e0e781f70735052e73280750a6e0a5c70b402381e602d401180750296358c0ddc17f1b35052e0a581bb001a0ac467541bb8f8a3aca0a5cecd052e14dc72a402380ea03cc05a80230296033c648414b9aca14dc0e4814b1a91008e0dd8203001a008a101c1bb004607fe0288ce0837703cc05a853703760d0c71341bb853a028a07dc19b1f7a1eea079c01119a200440798011192e004405a8d1701f61f1475d40fb83363dbc216801119c503ce74f8ee11ad2074402b81871db9031612e82d080470a7c01140b580ea02d4267850711e211bc103831307a60e3c225821c816b0044049c0e7006f184c68040298016319a008c26d037600442508235006e07fc25e8081021202d435f8089099203ec21f8101042624cc1b98093005102d608484bd08b211a42378473020202d4040837301e608a401480c501a2226c07d8215048a08b20ffc01101021c44003403780220204003837d012a00da0ddc10d002106c615181b081a302040688093042207fc34940b5995202d400681ba80ff087c67840439cfe002c6374011864e004200bc8fd06223fac3114011802e010c06e80111956337c12e8c9305a233ea02ccd331ae2096c6ad4011802e010c06e801119160b0c648401180b2005c02180dd00ea001c1be803710fa070c22c8011068632a2008c257002233b416f8ce680871284021807f0406003466642039cce089474e407f9a9a00346b34043802e128401382350942010c1a18ce0808700346538ccb0c92336200bc4a1047601640ef803b094201fc11182031baa38a408e8c7b002e082439080430ecd080e111807f040632a414b8da2840701d412b801104ae386c08e829d0405088e03f81df00b21284005803b04463164104800b0e2a0d2a111c0750686002c62d8ca904ae04743c7820390f6169c377849f20421df4212407f80b212842698435046201fc6788257002208f203fc07f0406087a0abc223035607aa02cc059004e0c9c0ab823b094109461e084350d8e0dec163415780b2055c19380dd02ae1284128824684df0a8c04c425183da09443e28cf084a3087c0a7c255029e))) (q (q (ReplayFast.packedGroup 6 0x18c02c803b000e01b401880ab192501b601d80171975018e01d801700c601c400b803b00c601646668cf700ca02b4649406381be38ca02cccdf0077006401d825501de344a01dcce30033006402c80690032015402c801100da005c01d8063074e07ac0d58763056607246c84063802200b6723802d1b4d0166031805880ef04ac0734059803201ec00b805900ed01ee036801700ee0e9c008805b0102094c0cd8f6f00f502066dd8dfb00ca34da03dc7650226365203bc011198101b600e806380aa006202cc07702f901561b883530b56109c1cb8794809b037c71140198032053c02a801700320d0c0ad804d065e0e9c6514055802e00640a98049009b0d0c1d38c8e806f071c0d1402d84a6072402c4019802e338400e801919de12ac14f804c803301ac35d8ce9000e1d4467581cf003100760088ce480330f2414182db054a19c400e4017802e00b401b80551cd2006474f837106a6109c77081c902ee01a46eb4055805a005c74f803706e2006400880490e62121c1a9402d806e0064016837106a6109c0cc845906be1db41ef831e805b005c01b805500320dc41a9842700c601240cd8fbd0d861c2c01640638e3e0a5c6c54055802e065c1658e5a806f00dc00b8cf2809b035c7da8249117a0b5201bc0170336039c7de86c30e1600da020c25302ad00b635a8e888033005c0088f231db6251475b40178032027c00b40198022006400b8eeb005a0044750825b00d23762016c01100323bac0088ea1015e016c77740198596005c0088019032e3a4200cc9450022397400882f711823b1200bc017003201040168cfb095a306467b8cdf19fa07240268cf90392035404c80d9052a13640d583c4809b0e742d187230af5010600b8019005a33dc66684ad1832249c139834119be33f40c381ac805b005c0088cf48033005c00c80111da23b5c74e84ad01aa1e9c06c88cb1eda0be47db81ab07820e5c2b486cd02e2023422c81911daa0d7c1de858a8033005c7338ed701aa3a74024830b01d9005e00c8447002e006414e84ad0072249c141827111963db404c824909d21ab47db83e505da095c07184170a3211ec5ba80b880330b2c0088019002222d407340199d5a006412a82bd1e1d005e020801701aa032c07e4017805a005c6b380ab1d3901060168017002235ac00880ab1d4100b61658016804f0b0c69b40178022005c01380410e6208640164041804e111c00882191cba0a5c6a8403b84ae13346e540278022005c45380271ace1b8476b4027804e3a0c6a78e59044239fa013c0271aba05146bf40278076009c150804d01c60cb40cd83c9012e01047b787591d6501363568282807700447878e791da23ab409580b0804f1b8478d4017804e111c00b402d9ce21b846a640178022005c0248eb30c7e3572013c011004e016c72e40278432004400ccead009239e200bce7f1cf218fc6a740118022005c2398027011200641ed890300da164c1af4019802e00441c08019002e009c23980890d7e00b40314019802e009c23986bf011200b40088019018a0152013c01700f611cc008802700760f6c481835f0b26108201dc04d0076020465f404d804e0132040c327007600b40408ee51dc202dc74f4081804e055400b803b005a08f47558eb918ea3aec75f836305420e8c042808280db005c239801107b611f4050890280c7089c09382c68077018c01d80c5021a082a031c017007611cc04486bf06fa00b400880d5044e0156163813b037100ee02a833f004e00ec03f80d08077005c02a8027009a00ec08e817a8077055401d4055864e009c02680551c5200b476c84b1002e0df42398251119501560138063009b004400b8473026200c422280c3050a098c18e830100aa01341eb806c80c7009c193803b005a09ac0318f3d0bde38fa031c23901ce0a840f6403b802200b46778ceb015e034c65c402d8022005c239821b00f610842138063012221f40a0802d017e32fc024809d010200ec21284bb07460d841af829b038102767448e871d1607244a2809d1cd102fe10d809119c500b665f8f011d563c0c77e802d0392027476740918022005c03d84730842050404880dd017e0204068810d00fd02fe06e809100c6005c03d84730842109c0858049199a336466a80bf19b5027604e80008217005c0bd800d801a332a06ec09100c6004400b807b08e610840a0842701ba042c040810d1dae3b4c0e482e91101020608680808217005c239801100f61084213814100c6024406e810d1d39037667080491cce39ec73f8e81017f17b40e48143013b07a404c40918022005c03d847308420504212849f10fa080405f8081013a046c06e80910216034408ec00b18790246008801708e601ec43e8425093e10840a080bf0402020404e811b0122037606e810b18be05e471d410b853a038c35686f11f21037670d819b053a155a05fc20100c6004400b807b08e610840a0887d041602fc013810901a305ec00b4027804e005a05fc0bf009209d205fce5905ee3ad204ec01700f611cc21082ad017e048c0df40918022005c03d84730842050411e817a8103037400b4063832a005a016c27b1e0100ae2d28ce8804733540c48c3e802f0c9c016810d002e008608480e6802f005c0118021005a066c364802b19621a1c659821705c20be2015c19b1ede) (ReplayFast.packedGroup 6 0x33cc0bf8d16804b08ac07484ad074e3322001c02d006619941cb819b00060092019c027005a00cc68b8cf3053e0272019c22b044a328a013c01f01d6024c01383af10ee0d54018c73f012e0ef41928332804f01cc01680310336009c0568fbd198234841728d1c806300c40cd8fbd0b7a00dc06f82e509da345a018c03100ca0212018c2251935009e64c80651a31009664b854d1945000e0288002803f007c0ac80250025007e016801f0042009c1b88773084e021c1af845903320ca401c401f8066005c016801f00620ca401e8043066e0a7c67a401f8066005c00f802c806700cc19480d91a3900e60b58c98806700b4039819b1f7a00cc056803701be3ebc2768788806f04cc689403383363ef401981af02723ebc64f401f804e0e9c01c8037003d00e61438f8d035e1c4c61e803784e213b401f88b8804f009c019cc9d00ca348a013c2871f1a06bc09c87131871007e06f8e50802700e400983af0cca02fa009c0390026008400f809100660a7c0d180370d09007e01c8013004201bc7d58069006a007c0138217009600ca009c073002602fc03c4039811600e435e803b00820e9c02280b7008e32ba022c3a7002e02e40578005042e05d40b981bd036a156418d81d50a5901060228041008e013c6b540458082011c02780448083010414f8037191501060278d3280771af404d83a7007500e60458079012200e41d3801f017602340208dfc81773b7c1158ee88123380c1618ef4811701bc7d580690122022c1c080270466085c05c8077016f3bac05b8e2c8173009c1198217015f01dc67b8271050609ac7ab8f3d014e1d341728ee0814f31743c28e328117022c05380a1053e1f1417c8d90814f028414f8037053e08ac17c8d86814309ac0278f3d18a635c43c28d6c812301a4037809b0702009c119803b812200ec777409b809e328a045c06f046605cc0de828f04be083405e808b0181023611580a71dbd00e601c804f1b1d00e6115804f1b0900ce0278d6e805b0054010802d002a0e9c3a180331d0a3db407383970b56010a019c15b054608ac17c8e88805b3a4c746801501d20e9c3a14025807200cc011802d00420092013c08d02e50096011802d0d7a009404d80a1004e0b2c33c8d44814332842dd82c3191619e4646409b8d7a324a012c09b1ae619e41658d4880470094011408d829206f2023c29f008100ee1658e48805b15b401d808d00f202840238027074e0b2c01640479ad60e9c1418fd3008d028677782c31bfd023601d856d00f2023405083a7015e0a0c7e9822b1dc632fc3138731062d0286022822b058634d2046c56d00f2026c1d38271011a0b0c6d8874d1bf1026e6b982c31a7900ee2b6806f00f2026c01d83811a420a0c7e9804705963302023ceed1db638b4151804706c900ee6b58d951b260a7c16c803b1151026e2b68079010a0e0404d80a1015f08ac053c2cb197d02861158cf281370e04048c28301ae09c47ab8f7d011a1c2c664408d9dca1d3471a4085994608ac64b4045845635a2019c015008a008604280210065011600a83a702b61d0c0228cd10506163c7b640459d2613b47464033874e00cc7d5804480f301cc119817502e6099410940238bf61a4401181f50175015e02b835106aa114c0634057875a0ea40638528807300e400a804f838e05ac39d805680630044018404581520242015c33f0055010e0508cd2807f029c668402980220232006c00d19c1008e120809a800f0df4003402187ba013a00acc8f0022005472e805b002200540108e851cba3a4c0cd8fbd0d7219a47064021802200547498e5d01ee3a4200acccb004600840178079002e005402181d1007e00a41e480af0342030a021ce710086081200ac02f00f2005c33281b3072e02e40e88cd1079221bc06287290d123cf402286f3002a073463640c58cca0e5c146886e817331bc0628e9480f300bc075813d00e6181411b82950556054c0c68e891cfe3a647e28f750f31008e01080f9004500a673b80170051008e05c8ccc8043008c0178147002e008403c8023005e334203cc023005e051c00b807900e20d0c19d8e6d18ca03160cd8f6f10e5030e73e800b18d9008e01180c319ba0d240f140c38046030c02a8c7103363dbc4398e968187008c196854d03360f241cb8f6f0b5631bc4398e9481270ed42298354804702e40118093018639cc0908e808187337406184310b96035c7da89070d45030e0a38e66804702e401181471cd1008e05f802319b902fe0528167025e025c19286f88047336c66b80d70ce6189c011837106a6109c66a85ed0b81008e0e3802300ad02e63e28cdc812f3ea415780968163062c1b1827103360a1c12786c90cba0f2a057c3c9039e07ec0d5864707321b7c1cb811502be10a2055c3af0c79029e0048c4681430024624409f884e041a04ec1f11a29025e08f82d31f5100c679380311ddd02461ed8033010a058a046c0311d0902260e486d4810b0dc43b980a9014d020e1508e0881031804184407b853e032203bc19b053e22c2036c0050231018e06581ee80b301dc393801986fa080400c8c40806300446698727006100ee0568c9880630df410080190022312200bc03b19e6001e008803b000e015467a400780b200ec00b801100c6001c01880cb0b5100c6141826b1eae3cf43d78ed6800f)) (q (ReplayFast.packedGroup 6 0x11c00440078012001c06b8f7d05063d5c00d800d0e16005a006c0130d7a337a003c009002600346778007006a1af400e8045006a386425689271832109c00c40078012004c0158ce90012007414186670e563d5c35e8013003e06ac2fd8ced000e129a00fc1a50ed633aa006c009001a0076008801319c90036004800d003609c47db82830d5a004c0178c91003a0a7c03b80fb042e19a47118907007e244200ec013005e32441388fb705063d5c00e8ced0862241c00b401d8bf61adc0d586470095005e009866919710036008801306063392004c03b001200446694009802a0e9c01b8009004a00f470b80cf1c25002600a802f006e0a740048041002e04240448e8880130df4020801703bd0016006801f000a005c00e800904e20a6463c80350059007e0028cdf003a002400f829f19de00d4674401f803a33ac0518c910c9e33bc079847c803b00340cb8cb88033017c676400d99be001600c81590062007c0068019003a008467682710062007c1438f6519c210c43dc86a906c232a40028299188100861418fd3006204f40108cee806300246744021846e00cc3228cea80330084671801d001233a40748ce302b212b425580190099007e00f80eb017d00866708159001a079a004c00900623382004c0090042005c02780e6801300740108ce30086002402a8c408043008464881af05063d5c3238cea806300c40ac833f001a010a018c051006231040588ce680a3337c15f8cb8809f00246204019806a33ba005c02f0029001e003800b00320822025c0371d49011e0098ce0808b0b2c65c402d865e33ba002c0050059010e00282f4807f00140704033800a0672017c0050db5009e65c84ad19c90096009815a8037004c671400580660014017802500361a2c01f8cec800b00cc012802f019600147578e5f00b2338c038806d1c420afc7634005808600cc76482ef006600940658eaf000a338c3bb802e800b001409b8027010e08fa021c02f004a006c12b8463021e01ec0ee403f80360094231802f013e0662019c003005e006c1298013004a032c20680331cf6014c0388e83057a3822019c025019600cc017801b04a6061c0248f1300e20af471d4033805e006c1298025019600fc02481c51e2601c471d82a1006500fe00d8013004a00bc065840d1cf6014c0388e83010600ca017c03700e6337a012c075007e009401781970c7500fe0178e5d004a00bc165863a805f009400d80b50006004c0388e3904323832012c073006e3a8200dc06f096e006c1658025005e093200dc4b7004a006c01f806b1bc900fe25b8025005e01646db4025800632a200dcca90006009400d824c804b006c012402f80e6001406587a30022376200dcca9003617dc00d8013005e066c361803f00ea37fa01fc2a11f21006e03980cb1baa371c009802f1be20a0c06b84af05423f4c00d860f0c1a02046f74035808600d4023803f0c9e005c0228049009639ec4448c6a8097011401f864f0092011c01a8017187e00fc02180350c9e005c02380450212012c0c4818e809700dc022403f807e0112023c013008b010c01a80310cd2091c67140438156000c671804300b2010c01a80ab0006338c00b872718e5010e02183a70029010e00981b30156019a01ac035040200dc670809505561c6c6768323008a1b9c094821719ca010c31281350b8d010e310861b0086161c18281f90299011604a82ab04961c6c1008397006e33b4670800d0646338c37382170556011424f86210c4a339421888b70b8d01160068ce501e23382021c58d0b12100c47340358dce04a415580ff0c6e0a0403e8027008a010c0808623048600d432d852704d2023c376404586da0ecc1a8404381ca02ca020c201006d00fe00980490029007e043801e807b004c017402d819a17243a9816f0816405c016403b801a039a01cc001041e0b5a01bc037043200dc0018d070392057201bc013199a00dc0098fc1002900de01b80130072018c66c4039802600e400181050c0a39fc12282951e8900e60098015002200e400180731cfe39ec14382f90cbe0a5410a82130b7a1ea44518e0905c63a0a01cc01300063a0201bc01100263a140018060806b188c32d81028067094c02e402d9f5600d416e40298006342a009c0110d7a053c67a8029002608cc1258295019600b2009c029029e004c06586db002e222462140318cd2005a014c6bd00520df40a78003002e01fc073402d83363ef47b78211048a069c0d5816c8053053c00180290d7a3b3c36d8ed704b61732014c14f005208cc0398211048a000c0cd8f6f0c0e0602014c003009e359a012c0cb0be9000e1938029004a000c02d8003009200bc00a83a702b613b40018049005e39a443f8e871d12072404c8261052a319c109822902d100a60128003009200bc00a83a702b600a4276802f0402005c01f81d2804b00b40a7800300461af40108025014100b635e8017005a00c40a786bd074e09ac79e803309da3bac773878518fd00ce0538e2e8063053c35e8edd002e31f40c481111dc100b635e8017029e0282013c44f12610096043801f0ee60dc402b845306be132c08b401f815202941d7831f09960e3a009c04f1925000e193801f0ada004c00f809300060ebc43b83550cca00c2001c027005a000c690832f19e9000e0138003004a) (ReplayFast.packedGroup 3 0x1000a001c001821900120a7c0144009800a05840004007800601240004005806e000e0028001800e000c0048001001500260088001000e003473282711f6e005472e8ce3062a36cc1c08008801b004400380011cba005406d8ce3001e398401a800989da0132000c00700260004017802319da33ac673801319220b6c0d5817502e2085c0c180388003001c011800700260024673801319da0d441b08355084e000438282d68013001c1cb80110026006c7b6800919220e9c01340098022006c152801300120f246778ec301ea13b476580351c45002600882a50a9a0f247614007800e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27084 : (runProg 6 (evenMask 217) (s27084,get4 s27084 0) p27084).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z61 := (m.lowC 1 0 [3, 5, 9, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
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
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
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
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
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
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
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
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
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
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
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
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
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
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3329 := (m.bitC 1 0 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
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
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4219 := (m.poolC true [14, 37] [32] 0 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4235 := (m.poolC true [14, 44] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4375 := (m.poolC true [22, 26] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4395 := (m.poolC true [22, 41] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4483 := (m.poolC true [26, 38] [32] 0 0 (by decide))
  have Z4487 := (m.poolC true [26, 41] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4507 := (m.poolC true [26, 61] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4623 := (m.poolC true [38, 41] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 44] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 42] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [13, 14, 44] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 38] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 42, 55] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 42, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 38, 42] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6049 := (m.poolC false [5, 18] [15] 0 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6051 := (m.poolC false [5, 18] [63] 0 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6252 := (m.poolC false [10, 24] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6321 := (m.poolC false [12, 40] [15] 0 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6357 := (m.poolC false [17, 24] [15] 0 0 (by decide))
  have Z6359 := (m.poolC false [17, 24] [63] 0 0 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 24] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6434 := (m.poolC false [18, 54] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6505 := (m.poolC false [24, 40] [15] 0 0 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6549 := (m.poolC false [33, 53] [15] 0 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [33, 36, 53] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  intro h3 h5 h6 h9 h21 h50 h51 h53 h57 h59 h66 h67 h70 h74 h85 h99 h115
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u35 := (R u99 Z1765 99)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u115 (R u113 Z2506 113) 115)
  have u117 := (R u115 (R u113 Z2511 113) 115)
  have u121 := (R u115 (R u113 Z2512 113) 115)
  have u97 := (R u115 (R u113 Z2513 113) 115)
  have u81 := (R u115 (R u113 Z2514 113) 115)
  have u116 := (R u115 (R u113 (R u99 Z2604 99) 113) 115)
  have u119 := (R u115 (R u113 (R u99 Z2613 99) 113) 115)
  have u123 := (R u115 (R u113 (R u99 Z2615 99) 113) 115)
  have u83 := (R u115 (R u113 (R u99 Z2617 99) 113) 115)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s27084 := ⟨⟨⟨⟨⟨⟨(R u1 Z7 1),Z4303,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1254,Z5291,Z1254,Z1254⟩,⟨(R u112 Z2067 112),Z6541,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3108,(R Z7388 u119 119),Z3108,Z3108⟩⟩,⟨⟨(R u65 Z452 65),Z4854,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u96 Z1440 96),Z5505,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2254 48),Z6834,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3335,Z7528,Z3335,Z3335⟩⟩,⟨⟨Z666,Z4986,Z666,Z666⟩,⟨(R u96 Z1603 96),Z5710,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2387 112),(R (R Z6993 u6 6) u70 70),(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3596,(R Z7744 u119 119),Z3596,Z3596⟩⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z5111,(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R (R Z1894 u5 5) u53 53),(R (R (R Z6080 u6 6) u70 70) u116 116),(R (R Z1894 u5 5) u53 53),(R (R Z1894 u5 5) u53 53)⟩,⟨Z2775,Z7145,Z2775,Z2775⟩,Z3824⟩⟩,⟨⟨⟨Z185,Z4415,Z185,Z185⟩,⟨Z1329,Z5340,Z1329,Z1329⟩,⟨(R (R Z2133 u97 97) u121 121),(R Z6656 u116 116),(R (R Z2133 u97 97) u121 121),(R (R Z2133 u97 97) u121 121)⟩,⟨(R (R Z3156 u117 117) u121 121),(R (R Z7417 u83 83) u116 116),(R (R Z3156 u117 117) u121 121),(R (R Z3156 u117 117) u121 121)⟩⟩,⟨⟨Z512,Z4923,Z512,Z512⟩,⟨Z1485,Z5543,Z1485,Z1485⟩,⟨Z2300,(R (R Z6898 u6 6) u70 70),Z2300,Z2300⟩,⟨Z3433,(R Z7581 u83 83),Z3433,Z3433⟩⟩,⟨⟨Z737,Z5007,Z737,Z737⟩,⟨(R u96 Z1647 96),Z5788,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2430 112),(R (R Z7021 u6 6) u70 70),(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3656,Z7798,Z3656,Z3656⟩⟩,⟨⟨(R u21 Z1044 21),Z5184,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1945,(R Z6148 u116 116),Z1945,Z1945⟩,⟨Z2840,Z7296,Z2840,Z2840⟩,Z3860⟩⟩,⟨⟨⟨Z320,Z4607,Z320,Z320⟩,⟨(R u74 Z1353 74),Z5368,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨Z2167,(R (R (R Z6718 u6 6) u70 70) u83 83),Z2167,Z2167⟩,⟨Z3210,Z7450,Z3210,Z3210⟩⟩,⟨⟨(R Z562 u67 67),Z4939,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1523 32),Z5580,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2330,(R (R Z6939 u6 6) u70 70),Z2330,Z2330⟩,⟨Z3462,(R Z7613 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z773,Z5034,Z773,Z773⟩,⟨Z1723,(R (R Z5954 u6 6) u70 70),Z1723,Z1723⟩,⟨(R u112 Z2474 112),(R Z7069 u83 83),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3699⟩,⟨⟨Z1148,Z5211,Z1148,Z1148⟩,⟨Z1977,Z6332,Z1977,Z1977⟩,⟨(R (R Z2967 u50 50) u57 57),(R Z7316 u119 119),(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z3879⟩⟩,⟨⟨⟨Z385,Z4715,Z385,Z385⟩,⟨(R Z1407 u83 83),Z5422,(R Z1407 u83 83),(R Z1407 u83 83)⟩,⟨Z2202,(R Z6789 u119 119),Z2202,Z2202⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7496 u83 83),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z4966,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u96 Z1561 96),Z5660,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),(R (R (R Z6961 u6 6) u70 70) u83 83),(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3521,(R Z7708 u119 119),Z3521,Z3521⟩⟩,⟨⟨Z900,Z5067,Z900,Z900⟩,⟨Z1818,(R (R Z6044 u6 6) u70 70),Z1818,Z1818⟩,⟨Z2647,(R Z7100 u83 83),Z2647,Z2647⟩,Z3763⟩,⟨⟨(R u32 Z1212 32),Z5259,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2027 u119 119),(R Z6418 u83 83),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨(R u59 Z3018 59),Z7350,(R u59 Z3018 59),(R u59 Z3018 59)⟩,Z4147⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4363,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5303,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2074 112),Z6549,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨(R (R Z3126 u53 53) u57 57),Z7401,(R (R Z3126 u53 53) u57 57),(R (R Z3126 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z491 74),Z4904,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1450 96),Z5524,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2261 48),(R Z6863 u116 116),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨Z3384,(R Z7542 u119 119),Z3384,Z3384⟩⟩,⟨⟨Z670,Z4993,Z670,Z670⟩,⟨(R u96 Z1607 96),Z5720,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2401,(R (R Z6998 u6 6) u70 70),Z2401,Z2401⟩,⟨Z3616,Z7749,Z3616,Z3616⟩⟩,⟨⟨Z999,Z5137,Z999,Z999⟩,⟨Z1901,(R (R Z6090 u6 6) u70 70),Z1901,Z1901⟩,⟨(R (R Z2782 u114 114) u117 117),Z7149,(R (R Z2782 u114 114) u117 117),(R (R Z2782 u114 114) u117 117)⟩,Z3829⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4487,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1336 74),Z5346,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2138,(R Z6670 u116 116),Z2138,Z2138⟩,⟨Z3175,Z7434,Z3175,Z3175⟩⟩,⟨⟨Z531,Z4927,Z531,Z531⟩,⟨Z1505,Z5548,Z1505,Z1505⟩,⟨Z2311,(R (R (R Z6919 u6 6) u70 70) u83 83),Z2311,Z2311⟩,⟨Z3439,(R Z7587 u83 83),Z3439,Z3439⟩⟩,⟨⟨Z741,Z5012,Z741,Z741⟩,⟨(R u96 Z1651 96),Z5816,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2434 112),(R (R (R Z7027 u6 6) u70 70) u119 119),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3663,(R (R Z7804 u116 116) u119 119),Z3663,Z3663⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),Z5193,(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1951,Z6160,Z1951,Z1951⟩,⟨Z2865,(R Z7301 u116 116),Z2865,Z2865⟩,Z3864⟩⟩,⟨⟨⟨Z328,Z4627,Z328,Z328⟩,⟨(R u59 Z1364 59),Z5376,(R u59 Z1364 59),(R u59 Z1364 59)⟩,⟨(R u74 Z2171 74),(R (R Z6724 u6 6) u70 70),(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3235,Z7473,Z3235,Z3235⟩⟩,⟨⟨Z590,Z4943,Z590,Z590⟩,⟨(R u32 Z1533 32),Z5586,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2334,(R (R Z6945 u6 6) u70 70),Z2334,Z2334⟩,⟨Z3496,(R (R Z7622 u83 83) u116 116),Z3496,Z3496⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5044,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1737 u50 50),(R Z5978 u83 83),(R Z1737 u50 50),(R Z1737 u50 50)⟩,⟨(R u112 Z2478 112),Z7081,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3706⟩,⟨⟨(R u21 Z1161 21),Z5225,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨Z1993,Z6348,Z1993,Z1993⟩,⟨Z2984,(R Z7324 u83 83),Z2984,Z2984⟩,Z3886⟩⟩,⟨⟨⟨(R Z403 u70 70),Z4731,(R Z403 u70 70),(R Z403 u70 70)⟩,⟨(R (R Z1411 u83 83) u123 123),Z5429,(R (R Z1411 u83 83) u123 123),(R (R Z1411 u83 83) u123 123)⟩,⟨(R u99 Z2217 99),Z6799,(R u99 Z2217 99),(R u99 Z2217 99)⟩,⟨Z3320,Z7514,Z3320,Z3320⟩⟩,⟨⟨Z647,Z4970,Z647,Z647⟩,⟨(R u32 Z1575 32),Z5667,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2359 48),(R (R (R Z6966 u6 6) u70 70) u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3530,Z7713,Z3530,Z3530⟩⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z5071,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨(R Z1843 u35 35),(R (R (R Z6049 u6 6) u70 70) u83 83),(R Z1843 u35 35),(R Z1843 u35 35)⟩,⟨(R (R Z2651 u50 50) u51 51),Z7120,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3769⟩,⟨⟨(R u32 Z1219 32),Z5265,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2038 48),(R (R Z6428 u83 83) u116 116),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R u59 (R (R Z3025 u51 51) u57 57) 59),(R Z7356 u116 116),(R u59 (R (R Z3025 u51 51) u57 57) 59),(R u59 (R (R Z3025 u51 51) u57 57) 59)⟩,Z4211⟩⟩⟩,⟨⟨⟨⟨Z141,Z4383,Z141,Z141⟩,⟨(R (R Z1304 u81 81) u121 121),Z5309,(R (R Z1304 u81 81) u121 121),(R (R Z1304 u81 81) u121 121)⟩,⟨(R Z2105 u9 9),Z6604,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3134,Z7406,Z3134,Z3134⟩⟩,⟨⟨(R u74 Z498 74),Z4909,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1457 96),Z5531,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u112 Z2275 112),(R (R (R Z6888 u6 6) u70 70) u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨Z3395,(R Z7548 u119 119),Z3395,Z3395⟩⟩,⟨⟨(R Z694 u10 10),Z4997,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u32 Z1633 32),Z5744,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2406 48),(R (R Z7011 u6 6) u70 70),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3620,(R (R Z7755 u116 116) u119 119),Z3620,Z3620⟩⟩,⟨⟨Z1027,Z5143,Z1027,Z1027⟩,⟨(R (R Z1920 u97 97) u117 117),Z6106,(R (R Z1920 u97 97) u117 117),(R (R Z1920 u97 97) u117 117)⟩,⟨Z2795,(R Z7154 u119 119),Z2795,Z2795⟩,Z3847⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4515,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1340,Z5356,Z1340,Z1340⟩,⟨Z2144,Z6686,Z2144,Z2144⟩,⟨Z3189,Z7439,Z3189,Z3189⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4931,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1515,Z5562,Z1515,Z1515⟩,⟨Z2315,(R (R (R Z6926 u6 6) u70 70) u116 116),Z2315,Z2315⟩,⟨Z3447,(R Z7592 u83 83),Z3447,Z3447⟩⟩,⟨⟨Z761,Z5016,Z761,Z761⟩,⟨(R u96 Z1655 96),Z5849,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨Z2453,(R Z7055 u83 83),Z2453,Z2453⟩,⟨Z3670,Z7826,Z3670,Z3670⟩⟩,⟨⟨(R u21 Z1104 21),Z5197,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1958,Z6262,Z1958,Z1958⟩,⟨(R (R Z2888 u116 116) u119 119),Z7306,(R (R Z2888 u116 116) u119 119),(R (R Z2888 u116 116) u119 119)⟩,Z3870⟩⟩,⟨⟨⟨(R Z349 u67 67),Z4643,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u59 Z1373 59),Z5394,(R u59 Z1373 59),(R u59 Z1373 59)⟩,⟨Z2179,Z6734,Z2179,Z2179⟩,⟨Z3264,(R Z7479 u119 119),Z3264,Z3264⟩⟩,⟨⟨(R u74 Z605 74),Z4947,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1547 96),Z5610,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,(R (R Z6951 u6 6) u70 70),Z2339,Z2339⟩,⟨Z3503,Z7690,Z3503,Z3503⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z5056,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z6020,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2482 112),Z7088,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3719⟩,⟨⟨Z1167,Z5231,Z1167,Z1167⟩,⟨(R Z2002 u35 35),Z6359,(R Z2002 u35 35),(R Z2002 u35 35)⟩,⟨(R (R Z2993 u114 114) u121 121),(R Z7329 u83 83),(R (R Z2993 u114 114) u121 121),(R (R Z2993 u114 114) u121 121)⟩,Z4019⟩⟩,⟨⟨⟨(R u74 (R u65 Z437 65) 74),Z4763,(R u74 (R u65 Z437 65) 74),(R u74 (R u65 Z437 65) 74)⟩,⟨(R u32 Z1418 32),Z5459,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2228,Z6805,Z2228,Z2228⟩,⟨Z3324,(R Z7518 u119 119),Z3324,Z3324⟩⟩,⟨⟨Z653,Z4974,Z653,Z653⟩,⟨(R u32 Z1579 32),Z5692,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2363 48),(R (R Z6982 u6 6) u70 70),(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3557,(R Z7718 u116 116),Z3557,Z3557⟩⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z5080,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R u99 Z1848 99),(R (R Z6058 u6 6) u70 70),(R u99 Z1848 99),(R u99 Z1848 99)⟩,⟨Z2749,(R Z7124 u119 119),Z2749,Z2749⟩,Z3793⟩,⟨⟨(R u96 Z1235 96),Z5270,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2045 48),(R Z6438 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R u59 Z3061 59),Z7361,(R u59 Z3061 59),(R u59 Z3061 59)⟩,Z4235⟩⟩⟩,⟨⟨⟨⟨Z155,Z4399,Z155,Z155⟩,⟨Z1311,Z5328,Z1311,Z1311⟩,⟨Z2110,(R Z6632 u116 116),Z2110,Z2110⟩,⟨(R (R Z3152 u117 117) u121 121),(R Z7412 u83 83),(R (R Z3152 u117 117) u121 121),(R (R Z3152 u117 117) u121 121)⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z4915,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u21 Z1477 21),Z5539,(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨(R u112 Z2285 112),(R (R Z6894 u6 6) u70 70),(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨Z3424,(R Z7557 u119 119),Z3424,Z3424⟩⟩,⟨⟨(R Z721 u70 70),Z5001,(R Z721 u70 70),(R Z721 u70 70)⟩,⟨(R u96 Z1643 96),Z5771,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2410 48),(R (R (R Z7016 u6 6) u70 70) u116 116),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3641,(R Z7763 u119 119),Z3641,Z3641⟩⟩,⟨⟨(R (R Z1038 u83 83) u116 116),Z5147,(R (R Z1038 u83 83) u116 116),(R (R Z1038 u83 83) u116 116)⟩,⟨Z1927,(R Z6120 u83 83),Z1927,Z1927⟩,⟨(R (R Z2808 u51 51) u53 53),(R Z7163 u119 119),(R (R Z2808 u51 51) u53 53),(R (R Z2808 u51 51) u53 53)⟩,Z3855⟩⟩,⟨⟨⟨Z300,Z4551,Z300,Z300⟩,⟨(R u74 Z1347 74),Z5362,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2162 u10 10),(R (R Z6713 u6 6) u70 70),(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3193,Z7446,Z3193,Z3193⟩⟩,⟨⟨Z554,Z4935,Z554,Z554⟩,⟨Z1519,Z5574,Z1519,Z1519⟩,⟨Z2326,(R (R (R Z6933 u6 6) u70 70) u83 83),Z2326,Z2326⟩,⟨Z3454,(R (R Z7606 u83 83) u116 116),Z3454,Z3454⟩⟩,⟨⟨Z767,Z5020,Z767,Z767⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5870,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u48 Z2469 48),(R Z7062 u116 116),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3679⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z5203,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,⟨(R Z1973 u70 70),Z6308,(R Z1973 u70 70),(R Z1973 u70 70)⟩,⟨Z2958,Z7312,Z2958,Z2958⟩,Z3875⟩⟩,⟨⟨⟨Z360,Z4691,Z360,Z360⟩,⟨(R u59 Z1378 59),Z5414,(R u59 Z1378 59),(R u59 Z1378 59)⟩,⟨Z2189,Z6768,Z2189,Z2189⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7491 u83 83),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z622,Z4951,Z622,Z622⟩,⟨(R u96 Z1557 96),Z5649,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2343,(R (R (R Z6955 u6 6) u70 70) u119 119),Z2343,Z2343⟩,⟨Z3512,Z7696,Z3512,Z3512⟩⟩,⟨⟨Z883,Z5062,Z883,Z883⟩,⟨(R u115 (R u99 Z1797 99) 115),(R (R Z6040 u6 6) u70 70),(R u115 (R u99 Z1797 99) 115),(R u115 (R u99 Z1797 99) 115)⟩,⟨(R u112 Z2487 112),Z7094,(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3759⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z5254,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u99 Z2014 99),(R Z6408 u83 83),(R u99 Z2014 99),(R u99 Z2014 99)⟩,⟨(R Z2998 u114 114),Z7346,(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4047⟩⟩,⟨⟨⟨(R u65 Z446 65),Z4820,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1426 32),Z5470,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2242,(R Z6813 u83 83),Z2242,Z2242⟩,⟨Z3328,Z7524,Z3328,Z3328⟩⟩,⟨⟨Z658,Z4979,Z658,Z658⟩,⟨(R u96 Z1599 96),Z5701,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u112 Z2377 112),(R (R Z6987 u6 6) u70 70),(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3563,(R Z7729 u119 119),Z3563,Z3563⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z5097,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1859,(R (R Z6070 u6 6) u70 70),Z1859,Z1859⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7131 u116 116),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3818⟩,⟨⟨(R u96 Z1242 96),Z5275,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u112 Z2058 112),Z6516,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3101 u123 123),Z7376,(R Z3101 u123 123),(R Z3101 u123 123)⟩,Z4259⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),Z4315,(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9) u17 17)⟩,⟨Z1255,Z5293,Z1255,Z1255⟩,⟨(R u112 Z2070 112),Z6543,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3109,Z7391,Z3109,Z3109⟩⟩,⟨⟨(R u74 Z486 74),Z4878,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u96 Z1444 96),Z5508,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2255 48),Z6840,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3337,Z7530,Z3337,Z3337⟩⟩,⟨⟨Z667,Z4988,Z667,Z667⟩,⟨(R u96 Z1604 96),Z5711,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2388 112),(R (R Z6994 u6 6) u70 70),(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3613,Z7745,Z3613,Z3613⟩⟩,⟨⟨Z989,Z5114,Z989,Z989⟩,⟨(R (R Z1896 u5 5) u53 53),(R (R Z6084 u6 6) u70 70),(R (R Z1896 u5 5) u53 53),(R (R Z1896 u5 5) u53 53)⟩,⟨Z2776,(R Z7146 u116 116),Z2776,Z2776⟩,Z3825⟩⟩,⟨⟨⟨Z186,Z4419,Z186,Z186⟩,⟨(R Z1330 u10 10),Z5342,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨(R (R Z2134 u97 97) u121 121),(R (R Z6658 u116 116) u119 119),(R (R Z2134 u97 97) u121 121),(R (R Z2134 u97 97) u121 121)⟩,⟨(R (R Z3157 u117 117) u121 121),(R (R Z7419 u83 83) u119 119),(R (R Z3157 u117 117) u121 121),(R (R Z3157 u117 117) u121 121)⟩⟩,⟨⟨Z518,Z4924,Z518,Z518⟩,⟨(R u21 Z1486 21),Z5544,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2302,(R (R Z6900 u6 6) u70 70),Z2302,Z2302⟩,⟨Z3434,(R (R Z7582 u83 83) u116 116),Z3434,Z3434⟩⟩,⟨⟨Z738,Z5009,Z738,Z738⟩,⟨(R u96 Z1648 96),Z5792,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2431 112),(R (R (R Z7022 u6 6) u70 70) u116 116),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3658,(R Z7799 u119 119),Z3658,Z3658⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z5185,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R Z1946 u6 6),Z6152,(R Z1946 u6 6),(R Z1946 u6 6)⟩,⟨Z2841,Z7297,Z2841,Z2841⟩,Z3861⟩⟩,⟨⟨⟨(R (R Z321 u3 3) u5 5),Z4615,(R (R Z321 u3 3) u5 5),(R (R Z321 u3 3) u5 5)⟩,⟨Z1355,Z5373,Z1355,Z1355⟩,⟨Z2168,(R (R Z6720 u6 6) u70 70),Z2168,Z2168⟩,⟨Z3211,Z7452,Z3211,Z3211⟩⟩,⟨⟨(R Z564 u67 67),Z4940,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1530 32),Z5581,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2331,(R (R (R Z6940 u6 6) u70 70) u116 116),Z2331,Z2331⟩,⟨Z3488,(R (R Z7614 u83 83) u119 119),Z3488,Z3488⟩⟩,⟨⟨Z774,Z5035,Z774,Z774⟩,⟨Z1730,(R (R Z5956 u6 6) u70 70),Z1730,Z1730⟩,⟨(R u112 Z2475 112),Z7071,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3701⟩,⟨⟨(R u21 Z1152 21),Z5212,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z1980,(R Z6336 u119 119),Z1980,Z1980⟩,⟨(R (R Z2968 u50 50) u57 57),Z7319,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z3880⟩⟩,⟨⟨⟨Z386,Z4719,Z386,Z386⟩,⟨(R (R Z1408 u83 83) u123 123),Z5423,(R (R Z1408 u83 83) u123 123),(R (R Z1408 u83 83) u123 123)⟩,⟨(R u59 Z2205 59),Z6792,(R u59 Z2205 59),(R u59 Z2205 59)⟩,⟨Z3317,(R (R Z7497 u83 83) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z4967,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨Z1572,Z5662,Z1572,Z1572⟩,⟨(R u48 Z2350 48),(R (R (R Z6963 u6 6) u70 70) u83 83),(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3522,Z7709,Z3522,Z3522⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z5068,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1834,(R (R Z6045 u6 6) u70 70),Z1834,Z1834⟩,⟨Z2648,(R (R Z7103 u83 83) u119 119),Z2648,Z2648⟩,Z3764⟩,⟨⟨(R u32 Z1215 32),Z5260,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2030,(R Z6420 u83 83),Z2030,Z2030⟩,⟨(R u59 (R (R Z3020 u51 51) u57 57) 59),Z7352,(R u59 (R (R Z3020 u51 51) u57 57) 59),(R u59 (R (R Z3020 u51 51) u57 57) 59)⟩,Z4171⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4367,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1281,Z5304,Z1281,Z1281⟩,⟨(R u112 Z2076 112),Z6552,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R (R Z3127 u53 53) u57 57),Z7403,(R (R Z3127 u53 53) u57 57),(R (R Z3127 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z492 74),Z4905,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1451 96),Z5526,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2269 112),(R (R Z6885 u6 6) u70 70),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3385,Z7543,Z3385,Z3385⟩⟩,⟨⟨Z671,Z4994,Z671,Z671⟩,⟨(R u96 Z1608 96),Z5727,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2402 48),(R (R Z7000 u6 6) u70 70),(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3617,(R Z7750 u119 119),Z3617,Z3617⟩⟩,⟨⟨Z1005,Z5138,Z1005,Z1005⟩,⟨Z1906,(R (R Z6092 u6 6) u70 70),Z1906,Z1906⟩,⟨(R (R Z2783 u114 114) u117 117),Z7151,(R (R Z2783 u114 114) u117 117),(R (R Z2783 u114 114) u117 117)⟩,Z3830⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4503,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1337,Z5347,Z1337,Z1337⟩,⟨Z2139,(R Z6672 u116 116),Z2139,Z2139⟩,⟨Z3181,Z7436,Z3181,Z3181⟩⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4928,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1511,Z5549,Z1511,Z1511⟩,⟨Z2312,(R (R Z6921 u6 6) u70 70),Z2312,Z2312⟩,⟨Z3443,(R Z7589 u83 83),Z3443,Z3443⟩⟩,⟨⟨Z742,Z5013,Z742,Z742⟩,⟨(R u96 Z1652 96),Z5833,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2435 112),(R (R (R Z7031 u6 6) u70 70) u119 119),(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3665,(R Z7812 u119 119),Z3665,Z3665⟩⟩,⟨⟨Z1095,Z5194,Z1095,Z1095⟩,⟨Z1953,Z6168,Z1953,Z1953⟩,⟨Z2866,Z7302,Z2866,Z2866⟩,Z3866⟩⟩,⟨⟨⟨Z336,Z4631,Z336,Z336⟩,⟨(R u59 Z1369 59),Z5377,(R u59 Z1369 59),(R u59 Z1369 59)⟩,⟨(R u74 Z2172 74),(R (R (R Z6725 u6 6) u70 70) u116 116),(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨(R (R Z3258 u119 119) u123 123),(R Z7474 u116 116),(R (R Z3258 u119 119) u123 123),(R (R Z3258 u119 119) u123 123)⟩⟩,⟨⟨(R Z591 u10 10),Z4944,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u32 Z1534 32),Z5588,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2335,(R (R (R Z6946 u6 6) u70 70) u83 83),Z2335,Z2335⟩,⟨Z3498,(R (R Z7623 u83 83) u119 119),Z3498,Z3498⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5046,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1749,Z5986,Z1749,Z1749⟩,⟨(R u112 Z2479 112),(R Z7082 u83 83),(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3708⟩,⟨⟨(R u21 Z1162 21),Z5227,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1997,(R Z6349 u83 83),Z1997,Z1997⟩,⟨Z2985,(R Z7325 u83 83),Z2985,Z2985⟩,Z3983⟩⟩,⟨⟨⟨Z404,Z4739,Z404,Z404⟩,⟨(R (R Z1412 u83 83) u123 123),Z5430,(R (R Z1412 u83 83) u123 123),(R (R Z1412 u83 83) u123 123)⟩,⟨Z2219,(R Z6800 u116 116),Z2219,Z2219⟩,⟨Z3321,Z7515,Z3321,Z3321⟩⟩,⟨⟨Z648,Z4971,Z648,Z648⟩,⟨(R u32 Z1576 32),Z5669,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2360 48),(R (R (R (R Z6967 u6 6) u70 70) u83 83) u119 119),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3531,(R Z7714 u119 119),Z3531,Z3531⟩⟩,⟨⟨Z920,Z5072,Z920,Z920⟩,⟨Z1844,(R (R (R Z6050 u6 6) u70 70) u83 83),Z1844,Z1844⟩,⟨(R (R Z2652 u50 50) u51 51),Z7121,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3771⟩,⟨⟨(R u32 Z1221 32),Z5266,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2039 48),(R Z6432 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3052,Z7357,Z3052,Z3052⟩,Z4219⟩⟩⟩,⟨⟨⟨⟨Z152,Z4387,Z152,Z152⟩,⟨(R (R Z1305 u81 81) u121 121),Z5317,(R (R Z1305 u81 81) u121 121),(R (R Z1305 u81 81) u121 121)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z6606 u116 116),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3135,(R Z7407 u119 119),Z3135,Z3135⟩⟩,⟨⟨(R u74 Z501 74),Z4910,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1458 96),Z5534,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2279 112),(R (R Z6890 u6 6) u70 70),(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3397,Z7551,Z3397,Z3397⟩⟩,⟨⟨(R (R Z697 u6 6) u10 10),Z4998,(R (R Z697 u6 6) u10 10),(R (R Z697 u6 6) u10 10)⟩,⟨(R u32 Z1636 32),Z5745,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2407 48),(R (R (R Z7012 u6 6) u70 70) u119 119),(R u48 Z2407 48),(R u48 Z2407 48)⟩,⟨Z3632,(R Z7758 u116 116),Z3632,Z3632⟩⟩,⟨⟨Z1029,Z5144,Z1029,Z1029⟩,⟨(R (R Z1922 u97 97) u117 117),Z6110,(R (R Z1922 u97 97) u117 117),(R (R Z1922 u97 97) u117 117)⟩,⟨Z2796,Z7155,Z2796,Z2796⟩,Z3848⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4519,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1341 74),Z5357,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨(R Z2158 u10 10),Z6688,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨Z3190,(R Z7440 u119 119),Z3190,Z3190⟩⟩,⟨⟨Z544,Z4932,Z544,Z544⟩,⟨(R Z1516 u85 85),Z5564,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨Z2316,(R (R (R Z6928 u6 6) u70 70) u119 119),Z2316,Z2316⟩,⟨Z3449,(R (R Z7593 u83 83) u119 119),Z3449,Z3449⟩⟩,⟨⟨Z764,Z5017,Z764,Z764⟩,⟨(R u96 Z1656 96),Z5859,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u48 Z2457 48),Z7057,(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3672,(R Z7829 u119 119),Z3672,Z3672⟩⟩,⟨⟨(R Z1121 u6 6),Z5198,(R Z1121 u6 6),(R Z1121 u6 6)⟩,⟨Z1962,Z6284,Z1962,Z1962⟩,⟨(R (R Z2891 u116 116) u119 119),(R Z7307 u83 83),(R (R Z2891 u116 116) u119 119),(R (R Z2891 u116 116) u119 119)⟩,Z3872⟩⟩,⟨⟨⟨(R Z351 u67 67),Z4647,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1374,Z5397,Z1374,Z1374⟩,⟨(R u74 Z2180 74),Z6737,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7482,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z616,Z4948,Z616,Z616⟩,⟨(R u96 Z1548 96),Z5611,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,(R (R Z6952 u6 6) u70 70),Z2340,Z2340⟩,⟨Z3505,(R Z7691 u116 116),Z3505,Z3505⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z5057,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R Z6030 u6 6) u70 70),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2483 112),(R Z7089 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3733⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z5237,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R u99 Z2004 99),Z6361,(R u99 Z2004 99),(R u99 Z2004 99)⟩,⟨(R (R Z2994 u114 114) u121 121),(R Z7331 u83 83),(R (R Z2994 u114 114) u121 121),(R (R Z2994 u114 114) u121 121)⟩,Z4023⟩⟩,⟨⟨⟨(R u74 (R u65 Z440 65) 74),Z4773,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1419 32),Z5462,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u99 Z2230 99),(R Z6807 u83 83),(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨Z3325,Z7519,Z3325,Z3325⟩⟩,⟨⟨Z654,Z4976,Z654,Z654⟩,⟨(R u32 Z1580 32),Z5694,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2364 48),(R (R Z6984 u6 6) u70 70),(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3559,(R (R Z7719 u116 116) u119 119),Z3559,Z3559⟩⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z5083,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨(R u99 Z1851 99),(R (R Z6062 u6 6) u70 70),(R u99 Z1851 99),(R u99 Z1851 99)⟩,⟨Z2750,Z7127,Z2750,Z2750⟩,Z3794⟩,⟨⟨(R u96 Z1236 96),Z5271,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2047 48),(R Z6446 u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3078,Z7370,Z3078,Z3078⟩,Z4239⟩⟩⟩,⟨⟨⟨⟨Z158,Z4403,Z158,Z158⟩,⟨Z1314,Z5334,Z1314,Z1314⟩,⟨Z2122,Z6636,Z2122,Z2122⟩,⟨(R (R Z3153 u117 117) u121 121),(R Z7413 u83 83),(R (R Z3153 u117 117) u121 121),(R (R Z3153 u117 117) u121 121)⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z4916,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u21 Z1480 21),Z5540,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2286 112),(R (R (R Z6895 u6 6) u70 70) u116 116),(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨Z3427,(R Z7563 u119 119),Z3427,Z3427⟩⟩,⟨⟨Z724,Z5002,Z724,Z724⟩,⟨(R u96 Z1644 96),Z5776,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2411 48),(R (R Z7017 u6 6) u70 70),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3652,(R Z7765 u119 119),Z3652,Z3652⟩⟩,⟨⟨(R (R Z1039 u83 83) u116 116),Z5160,(R (R Z1039 u83 83) u116 116),(R (R Z1039 u83 83) u116 116)⟩,⟨Z1929,Z6126,Z1929,Z1929⟩,⟨(R (R Z2809 u51 51) u53 53),(R Z7169 u119 119),(R (R Z2809 u51 51) u53 53),(R (R Z2809 u51 51) u53 53)⟩,Z3856⟩⟩,⟨⟨⟨Z308,Z4575,Z308,Z308⟩,⟨Z1348,Z5363,Z1348,Z1348⟩,⟨Z2164,(R (R Z6715 u6 6) u70 70),Z2164,Z2164⟩,⟨Z3205,(R Z7447 u116 116),Z3205,Z3205⟩⟩,⟨⟨Z557,Z4936,Z557,Z557⟩,⟨(R u32 Z1520 32),Z5576,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2327,(R (R Z6935 u6 6) u70 70),Z2327,Z2327⟩,⟨Z3455,(R (R Z7608 u83 83) u119 119),Z3455,Z3455⟩⟩,⟨⟨Z768,Z5030,Z768,Z768⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5871,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2471 48),(R Z7064 u119 119),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3680⟩,⟨⟨(R Z1143 u85 85),Z5205,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨(R Z1974 u70 70),Z6320,(R Z1974 u70 70),(R Z1974 u70 70)⟩,⟨Z2959,Z7313,Z2959,Z2959⟩,Z3876⟩⟩,⟨⟨⟨(R Z377 u6 6),Z4695,(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u59 Z1379 59),Z5416,(R u59 Z1379 59),(R u59 Z1379 59)⟩,⟨(R u59 Z2192 59),(R Z6780 u83 83),(R u59 Z2192 59),(R u59 Z2192 59)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7493 u83 83),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z628,Z4952,Z628,Z628⟩,⟨(R u96 Z1558 96),Z5653,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2344,(R (R Z6956 u6 6) u70 70),Z2344,Z2344⟩,⟨Z3515,Z7705,Z3515,Z3515⟩⟩,⟨⟨Z894,Z5063,Z894,Z894⟩,⟨(R u115 (R u99 Z1799 99) 115),(R (R Z6041 u6 6) u70 70),(R u115 (R u99 Z1799 99) 115),(R u115 (R u99 Z1799 99) 115)⟩,⟨(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R Z7096 u83 83),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57)⟩,Z3760⟩,⟨⟨(R (R Z1199 u83 83) u119 119),Z5255,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u99 Z2016 99),(R Z6409 u83 83),(R u99 Z2016 99),(R u99 Z2016 99)⟩,⟨(R u59 Z3005 59),(R Z7347 u116 116),(R u59 Z3005 59),(R u59 Z3005 59)⟩,Z4067⟩⟩,⟨⟨⟨(R u65 Z447 65),Z4821,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1430 32),Z5480,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2243 48),Z6829,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3329,(R Z7525 u116 116),Z3329,Z3329⟩⟩,⟨⟨Z663,Z4981,Z663,Z663⟩,⟨(R u96 Z1600 96),Z5704,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u112 Z2378 112),(R (R (R Z6988 u6 6) u70 70) u119 119),(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3564,Z7741,Z3564,Z3564⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z5100,(R (R Z958 u17 17) u51 51),(R (R Z958 u17 17) u51 51)⟩,⟨(R Z1870 u116 116),(R (R Z6072 u6 6) u70 70),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨(R (R Z2757 u50 50) u53 53),Z7132,(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3820⟩,⟨⟨(R u96 Z1244 96),Z5280,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u112 Z2061 112),(R Z6520 u119 119),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R Z3103 u116 116) u123 123),(R Z7377 u116 116),(R (R Z3103 u116 116) u123 123),(R (R Z3103 u116 116) u123 123)⟩,Z4271⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4335,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5299,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2071 112),Z6544,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3115,(R Z7398 u83 83),Z3115,Z3115⟩⟩,⟨⟨(R u74 Z488 74),Z4900,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u96 Z1445 96),Z5511,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2259 48),Z6856,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨Z3339,Z7539,Z3339,Z3339⟩⟩,⟨⟨Z668,Z4991,Z668,Z668⟩,⟨(R u96 Z1605 96),Z5712,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2389 112),(R (R (R Z6995 u6 6) u70 70) u116 116),(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3614,Z7747,Z3614,Z3614⟩⟩,⟨⟨Z992,Z5127,Z992,Z992⟩,⟨(R (R Z1897 u5 5) u53 53),(R (R (R Z6086 u6 6) u70 70) u119 119),(R (R Z1897 u5 5) u53 53),(R (R Z1897 u5 5) u53 53)⟩,⟨Z2780,Z7147,Z2780,Z2780⟩,Z3827⟩⟩,⟨⟨⟨Z187,Z4423,Z187,Z187⟩,⟨(R Z1333 u10 10),Z5344,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R (R Z2135 u97 97) u121 121),(R (R Z6660 u116 116) u119 119),(R (R Z2135 u97 97) u121 121),(R (R Z2135 u97 97) u121 121)⟩,⟨Z3158,(R Z7420 u83 83),Z3158,Z3158⟩⟩,⟨⟨Z519,Z4925,Z519,Z519⟩,⟨Z1489,Z5545,Z1489,Z1489⟩,⟨Z2305,(R (R Z6917 u6 6) u70 70),Z2305,Z2305⟩,⟨Z3436,(R (R Z7584 u83 83) u119 119),Z3436,Z3436⟩⟩,⟨⟨Z739,Z5010,Z739,Z739⟩,⟨(R u96 Z1649 96),Z5813,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2432 112),(R (R (R (R Z7023 u6 6) u70 70) u116 116) u119 119),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3660,Z7800,Z3660,Z3660⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),Z5186,(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1948 u6 6),(R Z6154 u119 119),(R Z1948 u6 6),(R Z1948 u6 6)⟩,⟨Z2843,Z7299,Z2843,Z2843⟩,Z3862⟩⟩,⟨⟨⟨(R (R Z323 u3 3) u5 5),Z4619,(R (R Z323 u3 3) u5 5),(R (R Z323 u3 3) u5 5)⟩,⟨Z1360,Z5374,Z1360,Z1360⟩,⟨(R u74 Z2169 74),(R (R Z6721 u6 6) u70 70),(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨(R u59 Z3222 59),(R Z7468 u116 116),(R u59 Z3222 59),(R u59 Z3222 59)⟩⟩,⟨⟨Z565,Z4941,Z565,Z565⟩,⟨(R u32 Z1531 32),Z5582,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2332,(R (R (R Z6942 u6 6) u70 70) u119 119),Z2332,Z2332⟩,⟨Z3491,(R Z7615 u83 83),Z3491,Z3491⟩⟩,⟨⟨Z775,Z5036,Z775,Z775⟩,⟨(R Z1735 u50 50),Z5966,(R Z1735 u50 50),(R Z1735 u50 50)⟩,⟨(R u112 Z2476 112),Z7075,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3703⟩,⟨⟨(R u21 Z1159 21),Z5217,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨Z1991,Z6340,Z1991,Z1991⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7321 u83 83),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z3881⟩⟩,⟨⟨⟨Z398,Z4723,Z398,Z398⟩,⟨(R Z1409 u123 123),Z5426,(R Z1409 u123 123),(R Z1409 u123 123)⟩,⟨(R u59 Z2208 59),Z6795,(R u59 Z2208 59),(R u59 Z2208 59)⟩,⟨Z3318,(R Z7500 u83 83),Z3318,Z3318⟩⟩,⟨⟨Z645,Z4968,Z645,Z645⟩,⟨(R u32 Z1573 32),Z5665,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2351 48),(R (R (R Z6964 u6 6) u70 70) u83 83),(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3524,Z7711,Z3524,Z3524⟩⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z5069,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨(R Z1839 u35 35),(R (R Z6046 u6 6) u70 70),(R Z1839 u35 35),(R Z1839 u35 35)⟩,⟨(R (R Z2649 u50 50) u51 51),(R Z7106 u83 83),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3765⟩,⟨⟨(R u32 Z1216 32),Z5263,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2032 48),(R Z6422 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u59 (R (R Z3021 u51 51) u57 57) 59),Z7354,(R u59 (R (R Z3021 u51 51) u57 57) 59),(R u59 (R (R Z3021 u51 51) u57 57) 59)⟩,Z4199⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4375,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1301 u81 81),Z5305,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨Z2083,(R Z6556 u119 119),Z2083,Z2083⟩,⟨(R (R Z3130 u53 53) u57 57),Z7404,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z495 74),Z4907,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1452 96),Z5528,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u112 Z2273 112),(R (R Z6886 u6 6) u70 70),(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3388,Z7545,Z3388,Z3388⟩⟩,⟨⟨(R (R Z692 u6 6) u10 10),Z4995,(R (R Z692 u6 6) u10 10),(R (R Z692 u6 6) u10 10)⟩,⟨(R u32 Z1628 32),Z5733,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u48 Z2404 48),(R (R Z7009 u6 6) u70 70),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3618,Z7751,Z3618,Z3618⟩⟩,⟨⟨Z1009,Z5139,Z1009,Z1009⟩,⟨Z1912,(R (R Z6098 u6 6) u70 70),Z1912,Z1912⟩,⟨(R (R Z2785 u114 114) u117 117),(R Z7152 u116 116),(R (R Z2785 u114 114) u117 117),(R (R Z2785 u114 114) u117 117)⟩,Z3831⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4507,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨Z1338,Z5353,Z1338,Z1338⟩,⟨Z2141,(R Z6676 u119 119),Z2141,Z2141⟩,⟨Z3182,Z7437,Z3182,Z3182⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4929,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1513 u85 85),Z5560,(R Z1513 u85 85),(R Z1513 u85 85)⟩,⟨Z2313,(R (R Z6922 u6 6) u70 70),Z2313,Z2313⟩,⟨Z3445,(R Z7590 u83 83),Z3445,Z3445⟩⟩,⟨⟨Z746,Z5014,Z746,Z746⟩,⟨(R u96 Z1653 96),Z5834,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2436 112),Z7053,(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3666,(R (R Z7819 u116 116) u119 119),Z3666,Z3666⟩⟩,⟨⟨(R u21 Z1099 21),Z5195,(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1955,(R Z6244 u83 83),Z1955,Z1955⟩,⟨Z2882,(R Z7303 u119 119),Z2882,Z2882⟩,Z3868⟩⟩,⟨⟨⟨(R Z347 u67 67),Z4635,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u59 Z1370 59),Z5379,(R u59 Z1370 59),(R u59 Z1370 59)⟩,⟨Z2176,(R (R (R Z6727 u6 6) u70 70) u119 119),Z2176,Z2176⟩,⟨(R Z3260 u123 123),(R (R Z7475 u116 116) u119 119),(R Z3260 u123 123),(R Z3260 u123 123)⟩⟩,⟨⟨(R u74 Z593 74),Z4945,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u32 Z1535 32),Z5597,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2337,(R (R Z6948 u6 6) u70 70),Z2337,Z2337⟩,⟨Z3500,(R (R Z7629 u83 83) u119 119),Z3500,Z3500⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5050,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1759 u97 97) u114 114),(R Z6008 u116 116),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨(R u112 Z2480 112),Z7084,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3710⟩,⟨⟨(R u21 Z1163 21),Z5229,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z1998 u35 35),(R Z6351 u83 83),(R Z1998 u35 35),(R Z1998 u35 35)⟩,⟨Z2988,(R Z7327 u83 83),Z2988,Z2988⟩,Z3995⟩⟩,⟨⟨⟨(R Z405 u70 70),Z4751,(R Z405 u70 70),(R Z405 u70 70)⟩,⟨Z1413,Z5453,Z1413,Z1413⟩,⟨(R u99 Z2224 99),Z6801,(R u99 Z2224 99),(R u99 Z2224 99)⟩,⟨Z3322,(R Z7516 u116 116),Z3322,Z3322⟩⟩,⟨⟨Z650,Z4972,Z650,Z650⟩,⟨(R u32 Z1577 32),Z5671,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2361 48),(R (R (R Z6968 u6 6) u70 70) u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3533,Z7715,Z3533,Z3533⟩⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z5074,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R u99 Z1845 99),(R (R (R Z6051 u6 6) u70 70) u83 83),(R u99 Z1845 99),(R u99 Z1845 99)⟩,⟨Z2734,(R Z7122 u116 116),Z2734,Z2734⟩,Z3773⟩,⟨⟨(R u96 Z1229 96),Z5267,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2041 48),(R (R Z6434 u83 83) u119 119),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R u59 Z3054 59),(R Z7358 u119 119),(R u59 Z3054 59),(R u59 Z3054 59)⟩,Z4227⟩⟩⟩,⟨⟨⟨⟨Z153,Z4391,Z153,Z153⟩,⟨(R (R Z1306 u81 81) u121 121),Z5319,(R (R Z1306 u81 81) u121 121),(R (R Z1306 u81 81) u121 121)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z6616 u119 119),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3141,Z7408,Z3141,Z3141⟩⟩,⟨⟨(R u74 Z504 74),Z4911,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1466,Z5537,Z1466,Z1466⟩,⟨(R u112 Z2280 112),(R (R Z6891 u6 6) u70 70),(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3399,(R (R Z7553 u116 116) u119 119),Z3399,Z3399⟩⟩,⟨⟨(R u74 Z703 74),Z4999,(R u74 Z703 74),(R u74 Z703 74)⟩,⟨(R u32 Z1638 32),Z5746,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2408 48),(R (R Z7013 u6 6) u70 70),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3635,(R Z7759 u119 119),Z3635,Z3635⟩⟩,⟨⟨(R Z1036 u83 83),Z5145,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R (R Z1923 u97 97) u117 117),Z6112,(R (R Z1923 u97 97) u117 117),(R (R Z1923 u97 97) u117 117)⟩,⟨Z2797,Z7157,Z2797,Z2797⟩,Z3852⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4527,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨Z1342,Z5358,Z1342,Z1342⟩,⟨(R Z2159 u10 10),(R Z6698 u119 119),(R Z2159 u10 10),(R Z2159 u10 10)⟩,⟨Z3191,Z7443,Z3191,Z3191⟩⟩,⟨⟨Z545,Z4933,Z545,Z545⟩,⟨(R Z1517 u85 85),Z5565,(R Z1517 u85 85),(R Z1517 u85 85)⟩,⟨Z2318,(R (R Z6931 u6 6) u70 70),Z2318,Z2318⟩,⟨Z3451,(R Z7594 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z765,Z5018,Z765,Z765⟩,⟨(R u96 Z1657 96),Z5862,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u48 Z2462 48),Z7060,(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3675,Z7831,Z3675,Z3675⟩⟩,⟨⟨Z1134,Z5199,Z1134,Z1134⟩,⟨Z1967,(R Z6298 u83 83),Z1967,Z1967⟩,⟨(R Z2892 u116 116),Z7309,(R Z2892 u116 116),(R Z2892 u116 116)⟩,Z3873⟩⟩,⟨⟨⟨(R Z352 u67 67),Z4671,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u59 Z1375 59),Z5403,(R u59 Z1375 59),(R u59 Z1375 59)⟩,⟨(R u74 Z2182 74),Z6740,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7485 u119 119),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z618,Z4949,Z618,Z618⟩,⟨(R u96 Z1549 96),Z5612,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R (R (R Z6953 u6 6) u70 70) u116 116),Z2341,Z2341⟩,⟨Z3506,Z7692,Z3506,Z3506⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z5058,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z6032 u6 6) u70 70),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,⟨(R u112 Z2484 112),Z7090,(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3756⟩,⟨⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5242,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨Z2007,Z6363,Z2007,Z2007⟩,⟨(R (R Z2996 u114 114) u121 121),Z7343,(R (R Z2996 u114 114) u121 121),(R (R Z2996 u114 114) u121 121)⟩,Z4027⟩⟩,⟨⟨⟨(R u74 (R u65 Z441 65) 74),Z4779,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1420 32),Z5466,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u99 Z2233 99),(R Z6810 u83 83),(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨Z3326,Z7521,Z3326,Z3326⟩⟩,⟨⟨Z656,Z4977,Z656,Z656⟩,⟨(R u32 Z1581 32),Z5695,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2375 112),(R (R Z6985 u6 6) u70 70),(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3560,Z7726,Z3560,Z3560⟩⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),Z5091,(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨(R u99 Z1853 99),(R (R Z6063 u6 6) u70 70),(R u99 Z1853 99),(R u99 Z1853 99)⟩,⟨Z2754,Z7129,Z2754,Z2754⟩,Z3810⟩,⟨⟨(R u96 Z1238 96),Z5272,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2048 48),(R Z6448 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3099 u116 116) u123 123),(R Z7371 u116 116),(R (R Z3099 u116 116) u123 123),(R (R Z3099 u116 116) u123 123)⟩,Z4243⟩⟩⟩,⟨⟨⟨⟨Z159,Z4407,Z159,Z159⟩,⟨Z1316,Z5337,Z1316,Z1316⟩,⟨(R (R Z2130 u97 97) u121 121),(R Z6640 u119 119),(R (R Z2130 u97 97) u121 121),(R (R Z2130 u97 97) u121 121)⟩,⟨(R Z3154 u121 121),(R Z7415 u83 83),(R Z3154 u121 121),(R Z3154 u121 121)⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z4921,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u21 Z1483 21),Z5541,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2287 112),(R (R Z6896 u6 6) u70 70),(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3428,(R Z7578 u83 83),Z3428,Z3428⟩⟩,⟨⟨Z735,Z5004,Z735,Z735⟩,⟨(R u96 Z1645 96),Z5785,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7018 u6 6) u70 70) u119 119),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3653,Z7767,Z3653,Z3653⟩⟩,⟨⟨(R (R Z1040 u83 83) u116 116),Z5167,(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,⟨Z1930,Z6142,Z1930,Z1930⟩,⟨(R (R Z2810 u51 51) u53 53),Z7293,(R (R Z2810 u51 51) u53 53),(R (R Z2810 u51 51) u53 53)⟩,Z3857⟩⟩,⟨⟨⟨Z309,Z4579,Z309,Z309⟩,⟨(R u74 Z1350 74),Z5366,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨Z2165,(R (R Z6716 u6 6) u70 70),Z2165,Z2165⟩,⟨Z3207,Z7448,Z3207,Z3207⟩⟩,⟨⟨(R Z559 u67 67),Z4937,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1521 32),Z5577,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2328,(R (R Z6936 u6 6) u70 70),Z2328,Z2328⟩,⟨Z3456,(R Z7609 u83 83),Z3456,Z3456⟩⟩,⟨⟨Z771,Z5031,Z771,Z771⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5872,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u112 Z2472 112),Z7067,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3683⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z5206,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,⟨(R Z1975 u70 70),Z6321,(R Z1975 u70 70),(R Z1975 u70 70)⟩,⟨Z2962,(R Z7314 u116 116),Z2962,Z2962⟩,Z3877⟩⟩,⟨⟨⟨Z378,Z4707,Z378,Z378⟩,⟨(R u59 Z1380 59),Z5417,(R u59 Z1380 59),(R u59 Z1380 59)⟩,⟨Z2193,Z6782,Z2193,Z2193⟩,⟨(R u112 (R u96 Z3306 96) 112),(R Z7494 u83 83),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z634,Z4956,Z634,Z634⟩,⟨(R u96 Z1559 96),Z5657,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2345,(R (R Z6958 u6 6) u70 70),Z2345,Z2345⟩,⟨Z3517,(R Z7706 u116 116),Z3517,Z3517⟩⟩,⟨⟨Z895,Z5064,Z895,Z895⟩,⟨(R u115 (R u99 Z1808 99) 115),(R (R Z6042 u6 6) u70 70),(R u115 (R u99 Z1808 99) 115),(R u115 (R u99 Z1808 99) 115)⟩,⟨Z2645,(R Z7097 u83 83),Z2645,Z2645⟩,Z3761⟩,⟨⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5257,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2018,(R Z6410 u83 83),Z2018,Z2018⟩,⟨(R u59 Z3006 59),Z7348,(R u59 Z3006 59),(R u59 Z3006 59)⟩,Z4123⟩⟩,⟨⟨⟨(R u65 Z449 65),Z4822,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u32 Z1431 32),Z5484,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2248 48),Z6831,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨Z3331,Z7526,Z3331,Z3331⟩⟩,⟨⟨Z664,Z4983,Z664,Z664⟩,⟨(R u96 Z1601 96),Z5706,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2385 112),(R (R Z6989 u6 6) u70 70),(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3566,(R Z7742 u116 116),Z3566,Z3566⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z5105,(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨Z1871,(R (R Z6074 u6 6) u70 70),Z1871,Z1871⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7133 u119 119),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3821⟩,⟨⟨(R u96 Z1245 96),Z5287,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u112 Z2064 112),Z6532,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R Z3104 u116 116),Z7378,(R Z3104 u116 116),(R Z3104 u116 116)⟩,Z4275⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z4355,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5302,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2073 112),(R Z6548 u116 116),(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3121,Z7400,Z3121,Z3121⟩⟩,⟨⟨(R u74 Z489 74),Z4903,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u96 Z1446 96),Z5521,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2260 48),(R Z6859 u119 119),(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨Z3341,(R Z7540 u116 116),Z3341,Z3341⟩⟩,⟨⟨Z669,Z4992,Z669,Z669⟩,⟨(R u96 Z1606 96),Z5714,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2390 112),(R (R (R Z6997 u6 6) u70 70) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3615,(R Z7748 u116 116),Z3615,Z3615⟩⟩,⟨⟨Z993,Z5133,Z993,Z993⟩,⟨Z1899,(R (R (R Z6088 u6 6) u70 70) u119 119),Z1899,Z1899⟩,⟨(R (R Z2781 u114 114) u117 117),(R Z7148 u119 119),(R (R Z2781 u114 114) u117 117),(R (R Z2781 u114 114) u117 117)⟩,Z3828⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4483,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1335,Z5345,Z1335,Z1335⟩,⟨Z2136,(R Z6664 u116 116),Z2136,Z2136⟩,⟨Z3163,(R Z7422 u83 83),Z3163,Z3163⟩⟩,⟨⟨Z522,Z4926,Z522,Z522⟩,⟨Z1499,Z5546,Z1499,Z1499⟩,⟨Z2306,(R (R Z6918 u6 6) u70 70),Z2306,Z2306⟩,⟨Z3437,(R Z7585 u83 83),Z3437,Z3437⟩⟩,⟨⟨Z740,Z5011,Z740,Z740⟩,⟨(R u96 Z1650 96),Z5815,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2433 112),(R (R (R Z7024 u6 6) u70 70) u116 116),(R u112 Z2433 112),(R u112 Z2433 112)⟩,⟨Z3661,Z7802,Z3661,Z3661⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z5189,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨(R Z1950 u6 6),(R Z6156 u119 119),(R Z1950 u6 6),(R Z1950 u6 6)⟩,⟨Z2864,Z7300,Z2864,Z2864⟩,Z3863⟩⟩,⟨⟨⟨(R (R Z326 u3 3) u5 5),Z4623,(R (R Z326 u3 3) u5 5),(R (R Z326 u3 3) u5 5)⟩,⟨Z1363,Z5375,Z1363,Z1363⟩,⟨Z2170,(R (R Z6723 u6 6) u70 70),Z2170,Z2170⟩,⟨(R u59 Z3229 59),(R Z7470 u119 119),(R u59 Z3229 59),(R u59 Z3229 59)⟩⟩,⟨⟨(R Z588 u10 10),Z4942,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u32 Z1532 32),Z5585,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2333,(R (R Z6943 u6 6) u70 70),Z2333,Z2333⟩,⟨Z3495,(R (R Z7618 u83 83) u116 116),Z3495,Z3495⟩⟩,⟨⟨Z777,Z5043,Z777,Z777⟩,⟨(R Z1736 u50 50),Z5970,(R Z1736 u50 50),(R Z1736 u50 50)⟩,⟨(R u112 Z2477 112),(R Z7078 u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3704⟩,⟨⟨(R u21 Z1160 21),Z5224,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1992,Z6346,Z1992,Z1992⟩,⟨(R (R Z2971 u50 50) u57 57),(R Z7322 u83 83),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z3882⟩⟩,⟨⟨⟨(R Z401 u70 70),Z4727,(R Z401 u70 70),(R Z401 u70 70)⟩,⟨(R (R Z1410 u83 83) u123 123),Z5427,(R (R Z1410 u83 83) u123 123),(R (R Z1410 u83 83) u123 123)⟩,⟨(R Z2211 u35 35),Z6798,(R Z2211 u35 35),(R Z2211 u35 35)⟩,⟨Z3319,Z7512,Z3319,Z3319⟩⟩,⟨⟨Z646,Z4969,Z646,Z646⟩,⟨(R u32 Z1574 32),Z5666,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2352 48),(R (R (R (R Z6965 u6 6) u70 70) u83 83) u116 116),(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3525,(R Z7712 u116 116),Z3525,Z3525⟩⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z5070,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1840 u35 35),(R (R Z6048 u6 6) u70 70),(R Z1840 u35 35),(R Z1840 u35 35)⟩,⟨(R (R Z2650 u50 50) u51 51),Z7118,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3767⟩,⟨⟨(R u32 Z1218 32),Z5264,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2035 48),(R (R Z6426 u83 83) u116 116),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u59 (R (R Z3023 u51 51) u57 57) 59),Z7355,(R u59 (R (R Z3023 u51 51) u57 57) 59),(R u59 (R (R Z3023 u51 51) u57 57) 59)⟩,Z4207⟩⟩⟩,⟨⟨⟨⟨(R (R Z61 u6 6) u10 10),Z4379,(R (R Z61 u6 6) u10 10),(R (R Z61 u6 6) u10 10)⟩,⟨(R (R Z1302 u81 81) u121 121),Z5306,(R (R Z1302 u81 81) u121 121),(R (R Z1302 u81 81) u121 121)⟩,⟨Z2084,Z6602,Z2084,Z2084⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7405 u116 116),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨(R u74 Z497 74),Z4908,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1456 96),Z5529,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2274 112),(R (R Z6887 u6 6) u70 70),(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨Z3394,Z7547,Z3394,Z3394⟩⟩,⟨⟨(R (R Z693 u6 6) u10 10),Z4996,(R (R Z693 u6 6) u10 10),(R (R Z693 u6 6) u10 10)⟩,⟨(R u32 Z1632 32),Z5743,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z7010 u6 6) u70 70) u116 116),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3619,Z7753,Z3619,Z3619⟩⟩,⟨⟨Z1015,Z5141,Z1015,Z1015⟩,⟨(R (R Z1918 u97 97) u117 117),(R (R Z6100 u6 6) u70 70),(R (R Z1918 u97 97) u117 117),(R (R Z1918 u97 97) u117 117)⟩,⟨(R Z2786 u114 114),Z7153,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z3842⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4511,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1339 74),Z5355,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2142,Z6680,Z2142,Z2142⟩,⟨Z3184,(R Z7438 u116 116),Z3184,Z3184⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4930,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1514 u85 85),Z5561,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨Z2314,(R (R Z6925 u6 6) u70 70),Z2314,Z2314⟩,⟨Z3446,(R (R Z7591 u83 83) u116 116),Z3446,Z3446⟩⟩,⟨⟨Z749,Z5015,Z749,Z749⟩,⟨(R u96 Z1654 96),Z5837,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2437 112),Z7054,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3668,(R Z7822 u116 116),Z3668,Z3668⟩⟩,⟨⟨(R u21 Z1102 21),Z5196,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1956,Z6252,Z1956,Z1956⟩,⟨(R (R Z2887 u116 116) u119 119),Z7304,(R (R Z2887 u116 116) u119 119),(R (R Z2887 u116 116) u119 119)⟩,Z3869⟩⟩,⟨⟨⟨(R Z348 u67 67),Z4639,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨Z1372,Z5390,Z1372,Z1372⟩,⟨(R u74 Z2177 74),(R (R Z6730 u6 6) u70 70),(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨(R (R Z3262 u119 119) u123 123),(R Z7476 u116 116),(R (R Z3262 u119 119) u123 123),(R (R Z3262 u119 119) u123 123)⟩⟩,⟨⟨(R u74 Z594 74),Z4946,(R u74 Z594 74),(R u74 Z594 74)⟩,⟨(R u96 Z1546 96),Z5603,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R (R Z6949 u6 6) u70 70),Z2338,Z2338⟩,⟨Z3501,Z7689,Z3501,Z3501⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5053,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1760 u66 66) u97 97),(R Z6014 u119 119),(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,⟨(R u112 Z2481 112),Z7085,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3715⟩,⟨⟨(R u21 Z1164 21),Z5230,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R Z1999 u35 35),Z6357,(R Z1999 u35 35),(R Z1999 u35 35)⟩,⟨Z2991,(R (R Z7328 u83 83) u119 119),Z2991,Z2991⟩,Z4007⟩⟩,⟨⟨⟨(R u74 (R u65 Z434 65) 74),Z4757,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1414 32),Z5454,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u99 Z2226 99),(R Z6802 u119 119),(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨Z3323,Z7517,Z3323,Z3323⟩⟩,⟨⟨Z652,Z4973,Z652,Z652⟩,⟨(R u32 Z1578 32),Z5679,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2362 48),(R (R (R Z6970 u6 6) u70 70) u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3555,Z7717,Z3555,Z3555⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5078,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨(R u99 Z1846 99),(R (R (R Z6052 u6 6) u70 70) u83 83),(R u99 Z1846 99),(R u99 Z1846 99)⟩,⟨Z2748,Z7123,Z2748,Z2748⟩,Z3774⟩,⟨⟨(R u96 Z1232 96),Z5269,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2044 48),(R (R Z6436 u83 83) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R u59 Z3060 59),Z7359,(R u59 Z3060 59),(R u59 Z3060 59)⟩,Z4231⟩⟩⟩,⟨⟨⟨⟨Z154,Z4395,Z154,Z154⟩,⟨Z1307,Z5327,Z1307,Z1307⟩,⟨(R (R Z2109 u9 9) u57 57),Z6628,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3147,Z7410,Z3147,Z3147⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z4913,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u21 Z1471 21),Z5538,(R u21 Z1471 21),(R u21 Z1471 21)⟩,⟨(R u112 Z2281 112),(R (R Z6893 u6 6) u70 70),(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨Z3422,(R Z7556 u116 116),Z3422,Z3422⟩⟩,⟨⟨(R u74 Z704 74),Z5000,(R u74 Z704 74),(R u74 Z704 74)⟩,⟨(R u32 Z1642 32),Z5749,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2409 48),(R (R Z7015 u6 6) u70 70),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3639,Z7762,Z3639,Z3639⟩⟩,⟨⟨(R (R Z1037 u83 83) u116 116),Z5146,(R (R Z1037 u83 83) u116 116),(R (R Z1037 u83 83) u116 116)⟩,⟨Z1924,(R Z6118 u83 83),Z1924,Z1924⟩,⟨Z2807,(R (R Z7159 u116 116) u119 119),Z2807,Z2807⟩,Z3854⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),Z4531,(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u74 Z1343 74),Z5360,(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨(R Z2161 u10 10),(R Z6700 u119 119),(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨Z3192,Z7445,Z3192,Z3192⟩⟩,⟨⟨Z548,Z4934,Z548,Z548⟩,⟨(R Z1518 u85 85),Z5573,(R Z1518 u85 85),(R Z1518 u85 85)⟩,⟨Z2319,(R (R Z6932 u6 6) u70 70),Z2319,Z2319⟩,⟨Z3452,(R Z7605 u83 83),Z3452,Z3452⟩⟩,⟨⟨Z766,Z5019,Z766,Z766⟩,⟨(R u96 Z1658 96),Z5865,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u48 Z2463 48),Z7061,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3677⟩,⟨⟨Z1139,Z5201,Z1139,Z1139⟩,⟨(R Z1972 u70 70),(R Z6300 u83 83),(R Z1972 u70 70),(R Z1972 u70 70)⟩,⟨Z2946,Z7310,Z2946,Z2946⟩,Z3874⟩⟩,⟨⟨⟨Z359,Z4679,Z359,Z359⟩,⟨(R u59 Z1376 59),Z5405,(R u59 Z1376 59),(R u59 Z1376 59)⟩,⟨Z2183,Z6741,Z2183,Z2183⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7490 u83 83),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z621,Z4950,Z621,Z621⟩,⟨(R u96 Z1556 96),Z5624,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2342,(R (R Z6954 u6 6) u70 70),Z2342,Z2342⟩,⟨Z3510,(R Z7693 u119 119),Z3510,Z3510⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z5061,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u99 Z1796 99),(R (R Z6038 u6 6) u70 70),(R u99 Z1796 99),(R u99 Z1796 99)⟩,⟨(R u112 Z2485 112),(R Z7091 u119 119),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3758⟩,⟨⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5247,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R u99 Z2010 99),(R Z6377 u116 116),(R u99 Z2010 99),(R u99 Z2010 99)⟩,⟨(R (R Z2997 u114 114) u121 121),Z7345,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩,Z4035⟩⟩,⟨⟨⟨(R u65 Z443 65),Z4787,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u32 Z1425 32),Z5467,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2238 u123 123),(R Z6811 u83 83),(R Z2238 u123 123),(R Z2238 u123 123)⟩,⟨Z3327,Z7523,Z3327,Z3327⟩⟩,⟨⟨Z657,Z4978,Z657,Z657⟩,⟨(R u32 Z1582 32),Z5697,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u112 Z2376 112),(R (R (R Z6986 u6 6) u70 70) u116 116),(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3561,(R Z7727 u119 119),Z3561,Z3561⟩⟩,⟨⟨Z941,Z5092,Z941,Z941⟩,⟨Z1857,(R (R Z6064 u6 6) u70 70),Z1857,Z1857⟩,⟨(R (R Z2755 u50 50) u53 53),Z7130,(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3813⟩,⟨⟨(R u96 Z1241 96),Z5274,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2050 48),Z6505,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3100 u116 116) u123 123),(R Z7373 u119 119),(R (R Z3100 u116 116) u123 123),(R (R Z3100 u116 116) u123 123)⟩,Z4251⟩⟩⟩,⟨⟨⟨⟨Z160,Z4411,Z160,Z160⟩,⟨(R Z1328 u10 10),Z5339,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R Z2131 u97 97),Z6650,(R Z2131 u97 97),(R Z2131 u97 97)⟩,⟨(R Z3155 u117 117),(R Z7416 u83 83),(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z4922,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u21 Z1484 21),Z5542,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨Z2295,(R (R (R Z6897 u6 6) u70 70) u119 119),Z2295,Z2295⟩,⟨Z3430,(R Z7580 u83 83),Z3430,Z3430⟩⟩,⟨⟨Z736,Z5006,Z736,Z736⟩,⟨(R u96 Z1646 96),Z5787,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2429 112),(R (R Z7019 u6 6) u70 70),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3654,(R Z7797 u116 116),Z3654,Z3654⟩⟩,⟨⟨(R Z1041 u116 116),Z5183,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1932,Z6144,Z1932,Z1932⟩,⟨(R (R Z2813 u51 51) u53 53),(R Z7294 u83 83),(R (R Z2813 u51 51) u53 53),(R (R Z2813 u51 51) u53 53)⟩,Z3859⟩⟩,⟨⟨⟨Z310,Z4587,Z310,Z310⟩,⟨(R u74 Z1352 74),Z5367,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u74 Z2166 74),(R (R Z6717 u6 6) u70 70),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨Z3208,(R Z7449 u119 119),Z3208,Z3208⟩⟩,⟨⟨(R Z560 u67 67),Z4938,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1522 32),Z5579,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2329,(R (R Z6938 u6 6) u70 70),Z2329,Z2329⟩,⟨Z3460,(R Z7611 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z772,Z5033,Z772,Z772⟩,⟨Z1712,(R (R Z5879 u6 6) u70 70),Z1712,Z1712⟩,⟨(R u112 Z2473 112),Z7068,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3684⟩,⟨⟨(R Z1147 u70 70),Z5208,(R Z1147 u70 70),(R Z1147 u70 70)⟩,⟨(R Z1976 u70 70),Z6323,(R Z1976 u70 70),(R Z1976 u70 70)⟩,⟨Z2965,Z7315,Z2965,Z2965⟩,Z3878⟩⟩,⟨⟨⟨(R Z379 u6 6),Z4711,(R Z379 u6 6),(R Z379 u6 6)⟩,⟨Z1389,Z5420,Z1389,Z1389⟩,⟨(R u59 Z2201 59),Z6783,(R u59 Z2201 59),(R u59 Z2201 59)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R (R Z7495 u83 83) u116 116),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z4958,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u96 Z1560 96),Z5658,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2348,(R (R (R Z6960 u6 6) u70 70) u83 83),Z2348,Z2348⟩,⟨Z3519,Z7707,Z3519,Z3519⟩⟩,⟨⟨Z897,Z5065,Z897,Z897⟩,⟨(R u99 (R (R Z1813 u67 67) u97 97) 99),(R (R Z6043 u6 6) u70 70),(R u99 (R (R Z1813 u67 67) u97 97) 99),(R u99 (R (R Z1813 u67 67) u97 97) 99)⟩,⟨Z2646,(R Z7099 u83 83),Z2646,Z2646⟩,Z3762⟩,⟨⟨Z1201,Z5258,Z1201,Z1201⟩,⟨(R u99 Z2021 99),(R Z6411 u83 83),(R u99 Z2021 99),(R u99 Z2021 99)⟩,⟨(R u59 Z3009 59),(R Z7349 u119 119),(R u59 Z3009 59),(R u59 Z3009 59)⟩,Z4135⟩⟩,⟨⟨⟨(R u65 Z450 65),Z4848,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1432 32),Z5501,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2253 48),Z6832,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3333,(R Z7527 u119 119),Z3333,Z3333⟩⟩,⟨⟨Z665,Z4985,Z665,Z665⟩,⟨(R u96 Z1602 96),Z5707,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u112 Z2386 112),(R (R Z6991 u6 6) u70 70),(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3589,Z7743,Z3589,Z3589⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z5110,(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨Z1873,(R (R Z6076 u6 6) u70 70),Z1873,Z1873⟩,⟨Z2774,Z7136,Z2774,Z2774⟩,Z3823⟩,⟨⟨(R u96 Z1247 96),Z5288,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u112 Z2065 112),Z6538,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3105,Z7382,Z3105,Z3105⟩,Z4299⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27084 ok27084)
