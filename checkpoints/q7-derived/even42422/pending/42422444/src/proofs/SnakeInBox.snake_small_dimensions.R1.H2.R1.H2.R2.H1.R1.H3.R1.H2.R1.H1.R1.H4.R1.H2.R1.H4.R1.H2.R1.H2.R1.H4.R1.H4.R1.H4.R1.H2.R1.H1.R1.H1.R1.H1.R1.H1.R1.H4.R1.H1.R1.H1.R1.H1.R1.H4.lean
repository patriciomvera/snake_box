import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1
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
private def s31423 : Store4 := (node (node (node (node (node (node (lf 548875) (lf 3260743) (lf 548875) (lf 548875)) (node (lf 57727112224777) (lf 7379409283991684235292) (lf 57727112224777) (lf 57727112224777)) (node (lf 1679437) (lf 1107974028146950152) (lf 1679437) (lf 1679437)) (node (lf 13503584176538449985582) (lf 108862657576996) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 112710479093893) (lf 3424633) (lf 112710479093893) (lf 112710479093893)) (node (lf 16174686377) (lf 7896017198347805163550) (lf 16174686377) (lf 16174686377)) (node (lf 133055269994642) (lf 10805788698) (lf 133055269994642) (lf 133055269994642)) (lf 140204444672215)) (node (node (lf 1252047977422454807) (lf 954848888547205148) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 8254873627) (lf 9371765740242601426990) (lf 8254873627) (lf 8254873627)) (node (lf 67626206978075) (lf 8781289765007005958152) (lf 67626206978075) (lf 67626206978075)) (lf 115457138711704186634616894)) (node (node (lf 85837127537679366701088780) (lf 7379400270195359711248) (lf 85837127537679366701088780) (lf 85837127537679366701088780)) (node (lf 2105533) (lf 9298276008120105762874) (lf 2105533) (lf 2105533)) (node (lf 2105567) (lf 1125977980355887118) (lf 2105567) (lf 2105567)) (lf 3375385))) (node (node (node (lf 40134926082057) (lf 3539279) (lf 40134926082057) (lf 40134926082057)) (node (lf 3959791627) (lf 8043555121041219354652) (lf 3959791627) (lf 3959791627)) (node (lf 61029271330831) (lf 1125988426924900364) (lf 61029271330831) (lf 61029271330831)) (node (lf 13577380161132323209296) (lf 1126008766681628722) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 9961593097067841052682) (lf 3473789) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1098981675520925860) (lf 7600959365160463040542) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 16443416773) (lf 1157560355171254308) (lf 16443416773) (lf 16443416773)) (lf 113643749955258445145505848)) (node (node (lf 1253401) (lf 1080956277062393896) (lf 1253401) (lf 1253401)) (node (lf 8389107757) (lf 9371927869829187059758) (lf 8389107757) (lf 8389107757)) (node (lf 6241820749) (lf 130851011411976) (lf 6241820749) (lf 6241820749)) (lf 2105593)) (node (node (lf 52228882915343) (lf 7379517363785671557136) (lf 52228882915343) (lf 52228882915343)) (node (lf 112713432342661) (lf 9372062994310682837068) (lf 112713432342661) (lf 112713432342661)) (node (lf 1908841) (lf 9224480000436622770190) (lf 1908841) (lf 1908841)) (lf 3473695))) (node (node (node (lf 900812294652502148) (lf 3539297) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 11879686309) (lf 7527109337371195686940) (lf 11879686309) (lf 11879686309)) (node (lf 1712209) (lf 1107974028549603342) (lf 1712209) (lf 1712209)) (node (lf 68727597867093) (lf 130855172161606) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 9346855575561) (lf 918813493921603600) (lf 9346855575561) (lf 9346855575561)) (node (lf 16577388695) (lf 7379535391378320605224) (lf 16577388695) (lf 16577388695)) (node (lf 14967038151) (lf 1157559257807093828) (lf 14967038151) (lf 14967038151)) (lf 68727732002875)) (node (node (lf 32437673631771) (lf 1144014369366499382) (lf 32437673631771) (lf 32437673631771)) (node (lf 4228309023) (lf 9297996782744185028662) (lf 4228309023) (lf 4228309023)) (node (lf 1826911) (lf 108861046964236) (lf 1826911) (lf 1826911)) (lf 3482023)) (node (node (lf 8191210140627843104910) (lf 9372026932528314974224) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 14362984647) (lf 9372063002007264231514) (lf 14362984647) (lf 14362984647)) (node (lf 136355079848104) (lf 16509747220) (lf 136355079848104) (lf 136355079848104)) (lf 3260715))) (node (node (node (lf 24740957921293) (lf 3441009) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 8855419025868775440412) (lf 3288719377) (lf 3288719377)) (node (lf 16174948557) (lf 141303753916436) (lf 16174948557) (lf 16174948557)) (lf 1135043461982863540)) (node (node (lf 1237139) (lf 927825091357073432) (lf 1237139) (lf 1237139)) (node (lf 12416622761) (lf 6862972516317008347180) (lf 12416622761) (lf 12416622761)) (node (lf 5973385241) (lf 17248993398) (lf 5973385241) (lf 5973385241)) (lf 9372076526007534436538)) (node (node (lf 102815008776331) (lf 1117009263874179139) (lf 102815008776331) (lf 102815008776331)) (node (lf 516153) (lf 9298059835337991585850) (lf 516153) (lf 516153)) (node (lf 17114587351) (lf 675618012786769934) (lf 17114587351) (lf 17114587351)) (lf 3440913)) (node (node (lf 160532187676709) (lf 7379508360984463310872) (lf 160532187676709) (lf 160532187676709)) (node (lf 114912455614601) (lf 88519813005320) (lf 114912455614601) (lf 114912455614601)) (node (lf 16980517037) (lf 10335174682) (lf 16980517037) (lf 16980517037)) (lf 3350935)))) (node (node (node (node (lf 1204363) (lf 3457353) (lf 1204363) (lf 1204363)) (node (lf 11879653541) (lf 7895918118056491204636) (lf 11879653541) (lf 11879653541)) (node (lf 12249052440094493409292) (lf 141296639574028) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203907735727) (lf 127554355527716) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 7527046280383705464964) (lf 3539321) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 168229171789875) (lf 7896026205547059920926) (lf 168229171789875) (lf 168229171789875)) (node (lf 64327403610181) (lf 1157555956453589018) (lf 64327403610181) (lf 64327403610181)) (lf 140204310421687)) (node (node (lf 100615582834835) (lf 1116978477548462108) (lf 100615582834835) (lf 100615582834835)) (node (lf 137451705696443) (lf 9371783754641110941742) (lf 137451705696443) (lf 137451705696443)) (node (lf 16846135515) (lf 84671522357256) (lf 16846135515) (lf 16846135515)) (lf 140203773386943)) (node (node (lf 103914386186381) (lf 6346391609265000529936) (lf 103914386186381) (lf 103914386186381)) (node (lf 1450145) (lf 8855365006862502707272) (lf 1450145) (lf 1450145)) (node (lf 2105565) (lf 9224254820455253835790) (lf 2105565) (lf 2105565)) (lf 3490073))) (node (node (node (lf 1188989886728962057) (lf 3359063) (lf 1188989886728962057) (lf 1188989886728962057)) (node (lf 7181131787) (lf 7527055294175667142684) (lf 7181131787) (lf 7181131787)) (node (lf 131405666967751) (lf 725164211931660302) (lf 131405666967751) (lf 131405666967751)) (node (lf 16175194345) (lf 16509747250) (lf 16175194345) (lf 16175194345))) (node (node (lf 113809185431691) (lf 3383707) (lf 113809185431691) (lf 113809185431691)) (node (lf 1098981675520925860) (lf 7896134291938117009438) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 48934106488855) (lf 141302814277682) (lf 48934106488855) (lf 48934106488855)) (lf 136905775456473)) (node (node (lf 84626873552489231146975240) (lf 1116988373153112110) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 16980091067) (lf 9298276001523035996206) (lf 16980091067) (lf 16980091067)) (node (lf 6241755165) (lf 5682236762817187397644) (lf 6241755165) (lf 6241755165)) (lf 3195139)) (node (node (lf 86440483642843358226989070) (lf 7896044212248988041232) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 112163609419908) (lf 9372026966613175435342) (lf 112163609419908) (lf 112163609419908)) (node (lf 66527500509225) (lf 11006148628) (lf 66527500509225) (lf 66527500509225)) (lf 3195173))) (node (node (node (lf 1812045835) (lf 3260771) (lf 1812045835) (lf 1812045835)) (node (lf 12684992653) (lf 8855274910680699322396) (lf 12684992653) (lf 12684992653)) (node (lf 5436465169) (lf 90170758299668) (lf 5436465169) (lf 5436465169)) (node (lf 1675407239156768820) (lf 9224471024023693590598) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 26939175837705) (lf 1134986279256612880) (lf 26939175837705) (lf 26939175837705)) (node (lf 3825655833) (lf 9150422822457658785832) (lf 3825655833) (lf 3825655833)) (node (lf 14430036119) (lf 13288611910) (lf 14430036119) (lf 14430036119)) (lf 13946297033705294348346)) (node (node (lf 32437673615371) (lf 1116994970222878778) (lf 32437673615371) (lf 32437673615371)) (node (lf 8523341855) (lf 7896134305132256542774) (lf 8523341855) (lf 8523341855)) (node (lf 6376087583) (lf 134149814779916) (lf 6376087583) (lf 6376087583)) (lf 3178761)) (node (node (lf 270365) (lf 7379400274593406222360) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 9372081028500401651824) (lf 40136939708425) (lf 40136939708425)) (node (lf 8255299691) (lf 90170020102166) (lf 8255299691) (lf 8255299691)) (lf 3457325))) (node (node (node (lf 9887797112474236461066) (lf 3539313) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 7583703085) (lf 9372026939125384740892) (lf 7583703085) (lf 7583703085)) (node (lf 16174948497) (lf 88520752775190) (lf 16174948497) (lf 16174948497)) (lf 2023543)) (node (node (lf 46732801155093) (lf 1080947480969371672) (lf 46732801155093) (lf 46732801155093)) (node (lf 16711622825) (lf 9371729710346070769708) (lf 16711622825) (lf 16711622825)) (node (lf 103972048106303450790821912) (lf 1157559260223012968) (lf 103972048106303450790821912) (lf 103972048106303450790821912)) (lf 114852675792889672658288700)) (node (node (lf 8043492070650799079562) (lf 1144034160575987779) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 466993) (lf 8043708259921224646714) (lf 466993) (lf 466993)) (node (lf 17114587295) (lf 7231817309306648477710) (lf 17114587295) (lf 17114587295)) (lf 3178773)) (node (node (lf 99517413499013) (lf 7379535382582227583000) (lf 99517413499013) (lf 99517413499013)) (node (lf 128107132035269) (lf 738678858701897736) (lf 128107132035269) (lf 128107132035269)) (node (lf 138554573144236) (lf 9002902905366661087258) (lf 138554573144236) (lf 138554573144236)) (lf 3473729)))) (node (node (node (node (lf 13221568645) (lf 3391821) (lf 13221568645) (lf 13221568645)) (node (lf 11879653513) (lf 9297870667660967264284) (lf 11879653513) (lf 11879653513)) (node (lf 14832738501) (lf 1157515273583230988) (lf 14832738501) (lf 14832738501)) (node (lf 140203773255855) (lf 137449960325156) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1171471) (lf 3244411) (lf 1171471) (lf 1171471)) (node (lf 64324987412517) (lf 7600896314765679738910) (lf 64324987412517) (lf 64324987412517)) (node (lf 64327135043605) (lf 1157562553523453978) (lf 64327135043605) (lf 64327135043605)) (lf 1144050661371822262)) (node (node (lf 118209782161559) (lf 819741998096760862) (lf 118209782161559) (lf 118209782161559)) (node (lf 4094124085) (lf 9371864819434403758126) (lf 4094124085) (lf 4094124085)) (node (lf 14967070875) (lf 9127215112) (lf 14967070875) (lf 14967070875)) (lf 9445881518900173848766)) (node (node (lf 990895282853224602) (lf 8043492064049366286352) (lf 990895282853224602) (lf 990895282853224602)) (node (lf 565315) (lf 9298239987019668127816) (lf 565315) (lf 565315)) (node (lf 1777825) (lf 9224263827654508593166) (lf 1777825) (lf 1777825)) (lf 3375389))) (node (node (node (lf 110512261111941) (lf 3490139) (lf 110512261111941) (lf 110512261111941)) (node (lf 1342130966965354506) (lf 6862999529118679597084) (lf 1342130966965354506) (lf 1342130966965354506)) (node (lf 131405532684431) (lf 88520215904270) (lf 131405532684431) (lf 131405532684431)) (node (lf 9445818464106941382832) (lf 9224263857341322543172) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 113811198697611) (lf 684626312694005776) (lf 113811198697611) (lf 113811198697611)) (node (lf 65424633258007) (lf 8855419026968287068190) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426780905495) (lf 137449758998578) (lf 65426780905495) (lf 65426780905495)) (lf 9445854497302812360888)) (node (node (lf 119307280507017) (lf 927840484519862324) (lf 119307280507017) (lf 119307280507017)) (node (lf 12684992669) (lf 9371765743541136310324) (lf 12684992669) (lf 12684992669)) (node (lf 16980353243) (lf 9395404812) (lf 16980353243) (lf 16980353243)) (lf 3260675)) (node (node (lf 86441664369572614550765582) (lf 7822320286348798918672) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 47834058006599) (lf 9372026969911710318676) (lf 47834058006599) (lf 47834058006599)) (node (lf 1621361843598065704) (lf 13153894420) (lf 1621361843598065704) (lf 1621361843598065704)) (lf 3326245))) (node (node (node (lf 221195) (lf 3211625) (lf 221195) (lf 221195)) (node (lf 11142328850567662002190) (lf 7527172387765978988572) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 7583965257) (lf 8657453076) (lf 7583965257) (lf 7583965257)) (node (lf 139104664576213) (lf 134156391448686) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 82209907429036952849055752) (lf 756688304778575896) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8120639541) (lf 9371864816135868874792) (lf 8120639541) (lf 8120639541)) (node (lf 135804116066455) (lf 1157559257941311558) (lf 135804116066455) (lf 135804116066455)) (lf 139105067163867)) (node (node (lf 10404224882845128286218) (lf 1080973869248479299) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 17114325179) (lf 9298140897932261146678) (lf 17114325179) (lf 17114325179)) (node (lf 8523604047) (lf 78068681179150) (lf 8523604047) (lf 8523604047)) (lf 3326217)) (node (node (lf 1319069) (lf 6862900447727854010392) (lf 1319069) (lf 1319069)) (node (lf 99135754527527676485877828) (lf 10805583892) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 2056427) (lf 127553416003606) (lf 2056427) (lf 2056427)) (lf 3162419))) (node (node (node (lf 112710479093899) (lf 3342709) (lf 112710479093899) (lf 112710479093899)) (node (lf 11879702701) (lf 6862963501421172195358) (lf 11879702701) (lf 11879702701)) (node (lf 14698586259) (lf 1157552657650221078) (lf 14698586259) (lf 14698586259)) (lf 69826975031351)) (node (node (lf 1243039680132481045) (lf 711654507528044572) (lf 1243039680132481045) (lf 1243039680132481045)) (node (lf 4094124059) (lf 8855364991469339918380) (lf 4094124059) (lf 4094124059)) (node (lf 14564384921) (lf 1126035157578367094) (lf 14564384921) (lf 14564384921)) (lf 16980599005)) (node (node (lf 8043618172539877081226) (lf 1144050653250650179) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1564861) (lf 8043735281518988918842) (lf 1564861) (lf 1564861)) (node (lf 761945) (lf 9002704740385986658318) (lf 761945) (lf 761945)) (lf 3293461)) (node (node (lf 98967590576260) (lf 9371864807339775852568) (lf 98967590576260) (lf 98967590576260)) (node (lf 128106595131529) (lf 1157533965012746248) (lf 128106595131529) (lf 128106595131529)) (node (lf 1957999) (lf 134150754304026) (lf 1957999) (lf 1957999)) (lf 3178821)))) (node (node (node (node (lf 1122313) (lf 3359055) (lf 1122313) (lf 1122313)) (node (lf 15637749897) (lf 8043537106642709839900) (lf 15637749897) (lf 15637749897)) (node (lf 990906280989720716) (lf 1157555955514064908) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 1144046262788145326) (lf 1044942872669356082) (lf 1144046262788145326) (lf 1144046262788145326))) (node (node (lf 43432789811215) (lf 3375485) (lf 43432789811215) (lf 43432789811215)) (node (lf 93091568025198314593337364) (lf 8855274911780210950174) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 14564368581) (lf 1044925284308811812) (lf 14564368581) (lf 14564368581)) (lf 2039929)) (node (node (lf 963857191877664914) (lf 1116979577060089886) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4094074925) (lf 9298086850338686091310) (lf 4094074925) (lf 4094074925)) (node (lf 6241869909) (lf 108860778528776) (lf 6241869909) (lf 6241869909)) (lf 1056889)) (node (node (lf 17044242358287) (lf 7600833256674315042832) (lf 17044242358287) (lf 17044242358287)) (node (lf 1459208065542299714) (lf 9372081006510169096264) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 876611) (lf 135249460641806) (lf 876611) (lf 876611)) (lf 3490077))) (node (node (node (lf 110512261243017) (lf 3440993) (lf 110512261243017) (lf 110512261243017)) (node (lf 4094009381) (lf 7379517370382741323804) (lf 4094009381) (lf 4094009381)) (node (lf 1071971074416623758) (lf 17248141326) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 16846348531) (lf 135253084520516) (lf 16846348531) (lf 16846348531))) (node (node (lf 927837190414786698) (lf 810727102260609040) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12416639127) (lf 9372026940224896368670) (lf 12416639127) (lf 12416639127)) (node (lf 16577667287) (lf 13154656324) (lf 16577667287) (lf 16577667287)) (lf 2056315)) (node (node (lf 7969822190145161576584) (lf 1080962874132160564) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 4228341815) (lf 9372026952319524274228) (lf 4228341815) (lf 4228341815)) (node (lf 14832803997) (lf 90169349013516) (lf 14832803997) (lf 14832803997)) (lf 3326211)) (node (node (lf 122606218043535) (lf 9298059812248247402512) (lf 122606218043535) (lf 122606218043535)) (node (lf 118211393167559) (lf 9372081014206750490710) (lf 118211393167559) (lf 118211393167559)) (node (lf 136904835670185) (lf 1126008766681628692) (lf 136904835670185) (lf 136904835670185)) (lf 3522857))) (node (node (node (lf 84671925944459) (lf 3244399) (lf 84671925944459) (lf 84671925944459)) (node (lf 16040583343) (lf 8043708243428550230044) (lf 16040583343) (lf 16040583343)) (node (lf 14027448521) (lf 2105364) (lf 14027448521) (lf 14027448521)) (node (lf 139104933028021) (lf 137455329034356) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 7674638256168252850316) (lf 819738699561877528) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 12416639157) (lf 9298239969427482083368) (lf 12416639157) (lf 12416639157)) (node (lf 5973401673) (lf 17248927854) (lf 5973401673) (lf 5973401673)) (lf 9372081034555501134010)) (node (node (lf 120407194837147) (lf 1117004865827602499) (lf 120407194837147) (lf 120407194837147)) (node (lf 12819226783) (lf 9372080996614564446262) (lf 12819226783) (lf 12819226783)) (node (lf 14967070927) (lf 1044913185855012878) (lf 14967070927) (lf 14967070927)) (lf 3244303)) (node (node (lf 29140078370853) (lf 8043492068447412797464) (lf 29140078370853) (lf 29140078370853)) (node (lf 119310502125765) (lf 137449759055994) (lf 119310502125765) (lf 119310502125765)) (node (lf 16980467917) (lf 137449020801046) (lf 16980467917) (lf 16980467917)) (lf 3309875))) (node (node (node (lf 95118293082253) (lf 3277175) (lf 95118293082253) (lf 95118293082253)) (node (lf 11879686313) (lf 8043564129339985739806) (lf 11879686313) (lf 11879686313)) (node (lf 16309215379) (lf 738678859909857306) (lf 16309215379) (lf 16309215379)) (lf 1684415537855774774)) (node (node (lf 47830836387863) (lf 837755297094647836) (lf 47830836387863) (lf 47830836387863)) (node (lf 67624193450011) (lf 7379508373079091216430) (lf 67624193450011) (lf 67624193450011)) (node (lf 16711885001) (lf 639585917232857096) (lf 16711885001) (lf 16711885001)) (lf 9445872513900345000124)) (node (node (lf 51129237069845) (lf 7895891089861657165840) (lf 51129237069845) (lf 51129237069845)) (node (lf 2105535) (lf 9371927876426256826426) (lf 2105535) (lf 2105535)) (node (lf 106390194915959185433296928) (lf 891790796242960398) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3227927)) (node (node (lf 1491112) (lf 6198817663272125448220) (lf 1491112) (lf 1491112)) (node (lf 8560226109437932765320) (lf 1157552656710696968) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 69826572574767) (lf 891802890870865956) (lf 69826572574767) (lf 69826572574767)) (lf 3293509))))) (node (node (node (node (node (lf 17314627594) (lf 3293511) (lf 17314627594) (lf 17314627594)) (node (lf 57727649128457) (lf 7526983236581629083676) (lf 57727649128457) (lf 57727649128457)) (node (lf 1495245659191222340) (lf 1125988426656464904) (lf 1495245659191222340) (lf 1495245659191222340)) (node (lf 140203907735787) (lf 8781541981979301953572) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 112711552835717) (lf 3449251) (lf 112711552835717) (lf 112711552835717)) (node (lf 16174686353) (lf 8043591150937750011934) (lf 16174686353) (lf 16174686353)) (node (lf 133055538430098) (lf 10335821850) (lf 133055538430098) (lf 133055538430098)) (lf 140204444672183)) (node (node (lf 1252047979033067543) (lf 963856087936163868) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 138001394393243) (lf 7600896323561772761134) (lf 138001394393243) (lf 138001394393243)) (node (lf 67626341195803) (lf 9076437670186895654920) (lf 67626341195803) (lf 67626341195803)) (lf 115457138711704186097745982)) (node (node (lf 85837127663781805736280084) (lf 7600761199080276983824) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 1515697) (lf 9372062984415078187066) (lf 1515697) (lf 1515697)) (node (lf 1826977) (lf 107761669537806) (lf 1826977) (lf 1826977)) (lf 3408153))) (node (node (node (lf 1188972293469110281) (lf 3375445) (lf 1188972293469110281) (lf 1188972293469110281)) (node (lf 7181131821) (lf 9297933718055750565916) (lf 7181131821) (lf 7181131821)) (node (lf 12322848423588720590862) (lf 88520215658510) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 13577380161132323012656) (lf 15570108466) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 9961593105863934074890) (lf 3506557) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 134153036562613) (lf 8043681222930297585694) (lf 134153036562613) (lf 134153036562613)) (node (lf 1098999269854716100) (lf 107762944606258) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 113643749955257345633878072)) (node (node (lf 13745439023113) (lf 1116985074618228776) (lf 13745439023113) (lf 13745439023113)) (node (lf 8389107741) (lf 9150666020136072118318) (lf 8389107741) (lf 8389107741)) (node (lf 8389369941) (lf 134149546344456) (lf 8389369941) (lf 8389369941)) (lf 2105585)) (node (node (lf 52231030431771) (lf 7600878292670588829712) (lf 52231030431771) (lf 52231030431771)) (node (lf 117111478853765) (lf 9372081008709192351820) (lf 117111478853765) (lf 117111478853765)) (node (lf 66528037642313) (lf 10066509844) (lf 66528037642313) (lf 66528037642313)) (lf 3490079))) (node (node (node (lf 900812294652559497) (lf 3162467) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11879686285) (lf 7600896313666168111132) (lf 11879686285) (lf 11879686285)) (node (lf 5436465229) (lf 88520752545812) (lf 5436465229) (lf 5436465229)) (node (lf 68727597867061) (lf 134153707094086) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 26939175854093) (lf 981863889644314640) (lf 26939175854093) (lf 26939175854093)) (node (lf 1107989974287310998) (lf 7600896320263237877800) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16577716439) (lf 1126007669787672644) (lf 16577716439) (lf 16577716439)) (lf 68727731871803)) (node (node (lf 50029859676187) (lf 918836583665786938) (lf 50029859676187) (lf 50029859676187)) (node (lf 8523341879) (lf 9371783759039157452854) (lf 8523341879) (lf 8523341879)) (node (lf 6376087639) (lf 9224263826554996965388) (lf 6376087639) (lf 6376087639)) (lf 3514795)) (node (node (lf 8191210140627843072142) (lf 9372080975723843518480) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 1646665) (lf 9372081016405773746266) (lf 1646665) (lf 1646665)) (node (lf 1117024664621220008) (lf 16778215444) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3309867))) (node (node (node (lf 42333143965709) (lf 3457393) (lf 42333143965709) (lf 42333143965709)) (node (lf 7583703087) (lf 9150566931048665137180) (lf 7583703087) (lf 7583703087)) (node (lf 14027432081) (lf 137449758998548) (lf 14027432081) (lf 14027432081)) (lf 1117027414004367540)) (node (node (lf 1269907) (lf 954846689523949592) (lf 1269907) (lf 1269907)) (node (lf 12416622745) (lf 7527055302971760164908) (lf 12416622745) (lf 12416622745)) (node (lf 8120901705) (lf 16778215457) (lf 8120901705) (lf 8120901705)) (lf 2072701)) (node (node (lf 120407194820747) (lf 1144030862041055299) (lf 120407194820747) (lf 120407194820747)) (node (lf 516145) (lf 9371846811632964010042) (lf 516145) (lf 516145)) (node (lf 14967038111) (lf 82472901722126) (lf 14967038111) (lf 14967038111)) (lf 3457297)) (node (node (lf 99517413531813) (lf 7600869289869380583448) (lf 99517413531813) (lf 99517413531813)) (node (lf 128107668906183) (lf 141296371138568) (lf 128107668906183) (lf 128107668906183)) (node (lf 16174915757) (lf 107762474844186) (lf 16174915757) (lf 16174915757)) (lf 3375425)))) (node (node (node (node (lf 9799024772) (lf 3490121) (lf 9799024772) (lf 9799024772)) (node (lf 12416524453) (lf 8043492070646436053020) (lf 12416524453) (lf 12416524453)) (node (lf 14027432133) (lf 1157507577001721868) (lf 14027432133) (lf 14027432133)) (node (lf 132507191861423) (lf 130852890460196) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 7527046286980976582794) (lf 3187075) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 168229171806259) (lf 8043600158137004769310) (lf 168229171806259) (lf 168229171806259)) (node (lf 64327672045637) (lf 1157559254988521498) (lf 64327672045637) (lf 64327672045637)) (lf 135805995245751)) (node (node (lf 118207768879251) (lf 1134992876326379548) (lf 118207768879251) (lf 118207768879251)) (node (lf 1126004373065261210) (lf 7600959373956556062766) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 14832853147) (lf 90169080578056) (lf 14832853147) (lf 14832853147)) (lf 9445881521099734106334)) (node (node (lf 121506572230797) (lf 6862900443329807499280) (lf 121506572230797) (lf 121506572230797)) (node (lf 2105521) (lf 9298086864632337252424) (lf 2105521) (lf 2105521)) (node (lf 1810593) (lf 108861181181966) (lf 1810593) (lf 1810593)) (lf 3522841))) (node (node (node (lf 110510650499205) (lf 3424599) (lf 110510650499205) (lf 110510650499205)) (node (lf 1342104577880981514) (lf 7600842270470639566876) (lf 1342104577880981514) (lf 1342104577880981514)) (node (lf 114912858267791) (lf 693632416597884942) (lf 114912858267791) (lf 114912858267791)) (node (lf 16175194321) (lf 16778215474) (lf 16175194321) (lf 16175194321))) (node (node (lf 113811198713999) (lf 3473791) (lf 113811198713999) (lf 113811198713999)) (node (lf 1499191) (lf 8043708244528061857822) (lf 1499191) (lf 1499191)) (node (lf 65426915254295) (lf 141303216980018) (lf 65426915254295) (lf 65426915254295)) (lf 136905775456441)) (node (node (lf 84628054252200188107210772) (lf 819754092724666420) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 12685058221) (lf 9372062977818008420398) (lf 12685058221) (lf 12685058221)) (node (lf 8389369885) (lf 78074720927756) (lf 8389369885) (lf 8389369885)) (lf 3219847)) (node (node (lf 86441664234464075638292494) (lf 8043618164838932889616) (lf 86441664234464075638292494) (lf 86441664234464075638292494)) (node (lf 116561655931012) (lf 9372062995410194464846) (lf 116561655931012) (lf 116561655931012)) (node (lf 1621361844068098120) (lf 108856349179924) (lf 1621361844068098120) (lf 1621361844068098120)) (lf 3227941))) (node (node (node (lf 106507) (lf 3309923) (lf 106507) (lf 106507)) (node (lf 846773498580074636) (lf 9150422815860589019164) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 5436448841) (lf 141298250317844) (lf 5436448841) (lf 5436448841)) (node (lf 1675405039931916340) (lf 130857453863016) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 44533509398537) (lf 1143993478645571600) (lf 44533509398537) (lf 44533509398537)) (node (lf 8120639543) (lf 9297996775047603634216) (lf 8120639543) (lf 8120639543)) (node (lf 16577650839) (lf 17248600134) (lf 16577650839) (lf 16577650839)) (lf 13946306040904549089338)) (node (node (lf 50029859659787) (lf 1144016568389754938) (lf 50029859659787) (lf 50029859659787)) (node (lf 12819325111) (lf 9371873831031705026614) (lf 12819325111) (lf 12819325111)) (node (lf 6376054863) (lf 135249326424076) (lf 6376054863) (lf 6376054863)) (lf 3211529)) (node (node (lf 270361) (lf 7895909108658213191704) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 9372081032898448162936) (lf 44535120453641) (lf 44535120453641)) (node (lf 909419) (lf 10066739222) (lf 909419) (lf 909419)) (lf 3506477))) (node (node (node (lf 9887797121271134789642) (lf 3178869) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 3288670225) (lf 9372080982320913285148) (lf 3288670225) (lf 3288670225)) (node (lf 14698602709) (lf 882794047717539862) (lf 14698602709) (lf 14698602709)) (lf 69827109511255)) (node (node (lf 46732801187861) (lf 1116976278525206552) (lf 46732801187861) (lf 46732801187861)) (node (lf 16711622809) (lf 9371765739143089799212) (lf 16711622809) (lf 16711622809)) (node (lf 14564384981) (lf 1157562558757945448) (lf 14564384981) (lf 14564384981)) (lf 14020102025499227422780)) (node (node (lf 8043618172539944263826) (lf 1117024657037197379) (lf 8043618172539944263826) (lf 8043618172539944263826)) (node (lf 1056825) (lf 8855364999165921312826) (lf 1056825) (lf 1056825)) (node (lf 778333) (lf 7305604285601620901902) (lf 778333) (lf 778333)) (lf 3195157)) (node (node (lf 98967590600869) (lf 8043618169236979400728) (lf 98967590600869) (lf 98967590600869)) (node (lf 114912455598217) (lf 882794046778015752) (lf 114912455598217) (lf 114912455598217)) (node (lf 131957100478636) (lf 9224263834251578359834) (lf 131957100478636) (lf 131957100478636)) (lf 3506497)))) (node (node (node (node (lf 11074117765) (lf 3440973) (lf 11074117765) (lf 11074117765)) (node (lf 15637815465) (lf 9371657643955939688476) (lf 15637815465) (lf 15637815465)) (node (lf 121509793800333) (lf 10805673996) (lf 121509793800333) (lf 121509793800333)) (node (lf 1144046262788374734) (lf 9003083054849314373668) (lf 1144046262788374734) (lf 1144046262788374734))) (node (node (lf 17043571204107) (lf 3277179) (lf 17043571204107) (lf 17043571204107)) (node (lf 64324987412501) (lf 7822257243650597011486) (lf 64324987412501) (lf 64324987412501)) (node (lf 12544200349672429617172) (lf 882795697723179044) (lf 12544200349672429617172) (lf 12544200349672429617172)) (lf 1117028513516011702)) (node (node (lf 100615985488019) (lf 837756396606275614) (lf 100615985488019) (lf 100615985488019)) (node (lf 4094124077) (lf 8043708253324154880046) (lf 4094124077) (lf 4094124077)) (node (lf 16846119067) (lf 1071931485487251464) (lf 16846119067) (lf 16846119067)) (lf 2105473)) (node (node (lf 8117414157133615939724) (lf 7379454313390888255504) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 581699) (lf 9372026963314640552008) (lf 581699) (lf 581699)) (node (lf 2105553) (lf 127552879132686) (lf 2105553) (lf 2105553)) (lf 3391773))) (node (node (node (lf 92919001391241) (lf 3318163) (lf 92919001391241) (lf 92919001391241)) (node (lf 1342130966965370890) (lf 7379508363183486566428) (lf 1342130966965370890) (lf 1342130966965370890)) (node (lf 131406606491791) (lf 882794047180668942) (lf 131406606491791) (lf 131406606491791)) (node (lf 16577896691) (lf 127556503011396) (lf 16577896691) (lf 16577896691))) (node (node (lf 113811198828687) (lf 702640711203520528) (lf 113811198828687) (lf 113811198828687)) (node (lf 65425170161687) (lf 9150566932148176764958) (lf 65425170161687) (lf 65425170161687)) (node (lf 12617996333166656798742) (lf 141304022384690) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 9445854497302812229816)) (node (node (lf 828750302635278472) (lf 954862082686738484) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 16980091053) (lf 8043618184630142189620) (lf 16980091053) (lf 16980091053)) (node (lf 14832853149) (lf 82472767504396) (lf 14832853149) (lf 14832853149)) (lf 3285391)) (node (node (lf 87421577519247) (lf 7896107262643771342864) (lf 87421577519247) (lf 87421577519247)) (node (lf 1468216364308684866) (lf 9372062998708729348180) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 136905372803273) (lf 1126007667169984532) (lf 136905372803273) (lf 136905372803273)) (lf 3424553))) (node (node (node (lf 9597722763) (lf 3309929) (lf 9597722763) (lf 9597722763)) (node (lf 11879702671) (lf 8043681221830785957916) (lf 11879702671) (lf 11879702671)) (node (lf 5436416017) (lf 17247387668) (lf 5436416017) (lf 5436416017)) (node (lf 139104664576181) (lf 135255903092846) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 79724190736521) (lf 774702703288090648) (lf 79724190736521) (lf 79724190736521)) (node (lf 3825541145) (lf 9298086847040151207976) (lf 3825541145) (lf 3825541145)) (node (lf 9076798002144061472918) (lf 15570575464) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 140204578791643)) (node (node (lf 10404369013426366930954) (lf 1117002666804314179) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 12819292335) (lf 9371927874227233570870) (lf 12819292335) (lf 12819292335)) (node (lf 6375989279) (lf 882783596853755918) (lf 6375989279) (lf 6375989279)) (lf 3244301)) (node (node (lf 1319065) (lf 7379409281792660979736) (lf 1319065) (lf 1319065)) (node (lf 99135754527527676485877768) (lf 141302814277665) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16846282987) (lf 130851950936086) (lf 16846282987) (lf 16846282987)) (lf 3195187))) (node (node (node (lf 112711552835723) (lf 3162487) (lf 112711552835723) (lf 112711552835723)) (node (lf 11879702697) (lf 8043555122140730982430) (lf 11879702697) (lf 11879702697)) (node (lf 16309198995) (lf 1157559254720086038) (lf 16309198995) (lf 16309198995)) (lf 1684415537923154006)) (node (node (lf 1243039680132513813) (lf 774704902311346204) (lf 1243039680132513813) (lf 1243039680132513813)) (node (lf 67624059232283) (lf 9371873825534146887724) (lf 67624059232283) (lf 67624059232283)) (node (lf 14564368585) (lf 76974940848136) (lf 14564368585) (lf 14564368585)) (lf 16980598973)) (node (node (lf 1286173) (lf 6346364587667236257808) (lf 1286173) (lf 1286173)) (node (lf 1564857) (lf 8855419042361449857082) (lf 1564857) (lf 1564857)) (node (lf 761937) (lf 9224065669270903930894) (lf 761937) (lf 761937)) (lf 3326229)) (node (node (lf 12282355881) (lf 7896134288639582126104) (lf 12282355881) (lf 12282355881)) (node (lf 128107132035209) (lf 10805641224) (lf 128107132035209) (lf 128107132035209)) (node (lf 69826572574827) (lf 135250265948186) (lf 69826572574827) (lf 69826572574827)) (lf 3195205)))) (node (node (node (node (lf 22541666230281) (lf 3408207) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 6862963500321660567580) (lf 128104447385737) (lf 128104447385737)) (node (lf 1695823) (lf 1098966829160628236) (lf 1695823) (lf 1695823)) (node (lf 1144045712696787118) (lf 1126007667169984562) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 43433863553039) (lf 3391869) (lf 43433863553039) (lf 43433863553039)) (node (lf 134702591025317) (lf 9150422816960100646942) (lf 134702591025317) (lf 134702591025317)) (node (lf 16443449557) (lf 1157552658589745188) (lf 16443449557) (lf 16443449557)) (lf 66528440393833)) (node (node (lf 963870386017198226) (lf 1144001175226966046) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 4094074909) (lf 9371873826633658515502) (lf 4094074909) (lf 4094074909)) (node (lf 6241869901) (lf 8781541966586139164680) (lf 6241869901) (lf 6241869901)) (lf 1056881)) (node (node (lf 34636696870935) (lf 7379481334988652527632) (lf 34636696870935) (lf 34636696870935)) (node (lf 1459212463588810818) (lf 9371873843126332932172) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 23757406274) (lf 137448483930126) (lf 23757406274) (lf 23757406274)) (lf 3359007))) (node (node (node (lf 756688309946753156) (lf 3473761) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 3020201997) (lf 8043600157037493141532) (lf 3020201997) (lf 3020201997)) (node (lf 1071978771065200782) (lf 1044923633766301710) (lf 1071978771065200782) (lf 1071978771065200782)) (node (lf 2023667) (lf 137452107808836) (lf 2023667) (lf 2023667))) (node (node (lf 927837191354318991) (lf 819734301515366416) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 16577405111) (lf 9372080983420424912926) (lf 16577405111) (lf 16577405111)) (node (lf 14564384919) (lf 13154394180) (lf 14564384919) (lf 14564384919)) (lf 69827377979499)) (node (node (lf 972878685320454280) (lf 1116991671687995444) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 4228341791) (lf 9372062981116543303732) (lf 4228341791) (lf 4228341791)) (node (lf 16980353229) (lf 891789696731332620) (lf 16980353229) (lf 16980353229)) (lf 3350935)) (node (node (lf 7010483411371519295630) (lf 9371846788543219826704) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 117661570236615) (lf 9298239996915272777818) (lf 117661570236615) (lf 117661570236615)) (node (lf 136355549880520) (lf 15570108436) (lf 136355549880520) (lf 136355549880520)) (lf 3162411))) (node (node (node (lf 1155085) (lf 3285391) (lf 1155085) (lf 1155085)) (node (lf 16040452239) (lf 9371873816738053865500) (lf 16040452239) (lf 16040452239)) (node (lf 16174948559) (lf 141302814277652) (lf 16174948559) (lf 16174948559)) (node (lf 136905641074869) (lf 137455463252086) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 7674638256168252850312) (lf 837753098071392280) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 12416639145) (lf 9372026945722454507560) (lf 12416639145) (lf 12416639145)) (node (lf 8120901719) (lf 16375881844) (lf 8120901719) (lf 8120901719)) (lf 9372081034555501002938)) (node (node (lf 102814874558611) (lf 1135019264605519939) (lf 102814874558611) (lf 102814874558611)) (node (lf 17114325167) (lf 8043681238323460374586) (lf 17114325167) (lf 17114325167)) (node (lf 17114587355) (lf 1107963581577723918) (lf 17114587355) (lf 17114587355)) (lf 3293455)) (node (node (lf 1315079681447624741) (lf 7379472332187444281368) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 128106595147973) (lf 725156514947497992) (lf 128106595147973) (lf 128106595147973)) (node (lf 16980467885) (lf 90170288537626) (lf 16980467885) (lf 16980467885)) (lf 3326259))) (node (node (node (lf 112710479126669) (lf 3309943) (lf 112710479126669) (lf 112710479126669)) (node (lf 11879686289) (lf 6715425577628246376478) (lf 11879686289) (lf 11879686289)) (node (lf 16309248147) (lf 141297579343898) (lf 16309248147) (lf 16309248147)) (lf 140204444672243)) (node (node (lf 47832447000599) (lf 900805692213452828) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959840795) (lf 7822230230848925761582) (lf 3959840795) (lf 3959840795)) (node (lf 14564270233) (lf 7231763262812585050120) (lf 14564270233) (lf 14564270233)) (lf 2089087)) (node (node (lf 33537051025421) (lf 5829873768000938803216) (lf 33537051025421) (lf 33537051025421)) (node (lf 1548473) (lf 9150666026733141884986) (lf 1548473) (lf 1548473)) (node (lf 1827037) (lf 9529868302) (lf 1827037) (lf 1827037)) (lf 3277079)) (node (node (lf 1491118) (lf 6346391615862070296604) (lf 1491118) (lf 1491118)) (node (lf 8560262138234951729288) (lf 1071945231127920648) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 62129856700463) (lf 11006263332) (lf 62129856700463) (lf 62129856700463)) (lf 3342661))))) (node (node (node (node (node (lf 1138821) (lf 3342663) (lf 1138821) (lf 1138821)) (node (lf 10920940896786848227336) (lf 7600770212876601507868) (lf 10920940896786848227336) (lf 10920940896786848227336)) (node (lf 12249052440094493409292) (lf 725157614727577612) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 132507192090831) (lf 9002902910864219226148) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 6346382602072256233604) (lf 3473785) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1378133375436881971) (lf 6863008537417445982238) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 133055538446482) (lf 17248239642) (lf 133055538446482) (lf 133055538446482)) (lf 136905775308983)) (node (node (lf 1252047979033116695) (lf 981870486714081308) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 138001528610971) (lf 7896044228741662457902) (lf 138001528610971) (lf 138001528610971)) (node (lf 1558312547588472923) (lf 9224011622776840503304) (lf 1558312547588472923) (lf 1558312547588472923)) (lf 115457138711701987074490430)) (node (node (lf 85837127663781805736280076) (lf 7822122127965194256400) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1515681) (lf 9372080998813587701818) (lf 1515681) (lf 1515681)) (node (lf 1810649) (lf 8560172033800502018062) (lf 1810649) (lf 1810649)) (lf 3424537))) (node (node (node (lf 1188989885655154697) (lf 3391829) (lf 1188989885655154697) (lf 1188989885655154697)) (node (lf 7181017099) (lf 6862972507520915324956) (lf 7181017099) (lf 7181017099)) (node (lf 12322920488879407095822) (lf 141296773791758) (lf 12322920488879407095822) (lf 12322920488879407095822)) (node (lf 111225898279995991730552880) (lf 15972810802) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 9961593105864873598986) (lf 3539325) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 134152768102564) (lf 7600977379558972555294) (lf 134152768102564) (lf 134152768102564)) (node (lf 1761367) (lf 1318962) (lf 1761367) (lf 1761367)) (lf 136905775554793)) (node (node (lf 31337759301641) (lf 918828887084392492) (lf 31337759301641) (lf 31337759301641)) (node (lf 12685107381) (lf 9298239972726016966702) (lf 12685107381) (lf 12685107381)) (node (lf 6241820701) (lf 135249057988616) (lf 6241820701) (lf 6241820701)) (lf 3162371)) (node (node (lf 34636696838159) (lf 7896026197850478526480) (lf 34636696838159) (lf 34636696838159)) (node (lf 117111747289221) (lf 9371927887421373104206) (lf 117111747289221) (lf 117111747289221)) (node (lf 66528037642281) (lf 10334978068) (lf 66528037642281) (lf 66528037642281)) (lf 3522847))) (node (node (node (lf 1138699) (lf 3195235) (lf 1138699) (lf 1138699)) (node (lf 12684992677) (lf 7822257242551085383708) (lf 12684992677) (lf 12684992677)) (node (lf 5436465225) (lf 141297310679060) (lf 5436465225) (lf 5436465225)) (node (lf 66528305913909) (lf 135253218738246) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 44531361898509) (lf 1080943082922860560) (lf 44531361898509) (lf 44531361898509)) (node (lf 1515577) (lf 8043618178033072422952) (lf 1515577) (lf 1515577)) (node (lf 14967038103) (lf 13288128545) (lf 14967038103) (lf 14967038103)) (lf 69827243630651)) (node (node (lf 50029725442059) (lf 963872580610580538) (lf 50029725442059) (lf 50029725442059)) (node (lf 4228243487) (lf 9371846809433940754486) (lf 4228243487) (lf 4228243487)) (node (lf 6376087631) (lf 127552744914956) (lf 6376087631) (lf 6376087631)) (lf 3547567)) (node (node (lf 1318945) (lf 5829873772398985314328) (lf 1318945) (lf 1318945)) (node (lf 48933166964805) (lf 9298276037806919712880) (lf 48933166964805) (lf 48933166964805)) (node (lf 1117024664621220008) (lf 1126034055449444372) (lf 1117024664621220008) (lf 1117024664621220008)) (lf 3326251))) (node (node (node (lf 42334217707533) (lf 3482023) (lf 42334217707533) (lf 42334217707533)) (node (lf 3288703017) (lf 9298140883638609985564) (lf 3288703017) (lf 3288703017)) (node (lf 16174948553) (lf 738678859641421846) (lf 16174948553) (lf 16174948553)) (lf 1135041812513849524)) (node (node (lf 29139004497941) (lf 963853888912908312) (lf 29139004497941) (lf 29139004497941)) (node (lf 16711622837) (lf 7600842279266732589100) (lf 16711622837) (lf 16711622837)) (node (lf 5973286937) (lf 16778535034) (lf 5973286937) (lf 5973286937)) (lf 14020102025499227619420)) (node (node (lf 120409073868939) (lf 1117010363385823299) (lf 120409073868939) (lf 120409073868939)) (node (lf 499769) (lf 8043699252721969889338) (lf 499769) (lf 499769)) (node (lf 17114587343) (lf 9224047654872394416142) (lf 17114587343) (lf 17114587343)) (lf 3490065)) (node (node (lf 95119098552453) (lf 7896017195049270280216) (lf 95119098552453) (lf 95119098552453)) (node (lf 119310502125705) (lf 725162012505718792) (lf 119310502125705) (lf 119310502125705)) (node (lf 16980222125) (lf 9224254827052323602458) (lf 16980222125) (lf 16980222125)) (lf 3408193)))) (node (node (node (node (lf 9463472261) (lf 3539273) (lf 9463472261) (lf 9463472261)) (node (lf 11342749833) (lf 8855148809891132719132) (lf 11342749833) (lf 11342749833)) (node (lf 114912724033677) (lf 725164211797442572) (lf 114912724033677) (lf 114912724033677)) (node (lf 140203773485263) (lf 134151425392676) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 7527046286980775231620) (lf 3195259) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1482805) (lf 7379535385880762466334) (lf 1482805) (lf 1482805)) (node (lf 51132995510293) (lf 1107974029354909722) (lf 51132995510293) (lf 51132995510293)) (lf 140204310192311)) (node (node (lf 100615985504407) (lf 1144000075715338268) (lf 100615985504407) (lf 100615985504407)) (node (lf 137451571470490) (lf 8855337970971087274030) (lf 137451571470490) (lf 137451571470490)) (node (lf 138003542139035) (lf 882780298319118344) (lf 138003542139035) (lf 138003542139035)) (lf 9445881521099733975230)) (node (node (lf 121508719730843) (lf 7379409277394614468624) (lf 121508719730843) (lf 121508719730843)) (node (lf 2105505) (lf 9371873840927309676616) (lf 2105505) (lf 2105505)) (node (lf 1777873) (lf 8560181040999756775438) (lf 1777873) (lf 1777873)) (lf 3244315))) (node (node (node (lf 92919001325701) (lf 3211609) (lf 92919001325701) (lf 92919001325701)) (node (lf 1342130966965370924) (lf 8043564128240474112028) (lf 1342130966965370924) (lf 1342130966965370924)) (node (lf 131406606491847) (lf 738678859104550926) (lf 131406606491847) (lf 131406606491847)) (node (lf 132507192074449) (lf 1126030756914511922) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 96217938911371) (lf 3506559) (lf 96217938911371) (lf 96217938911371)) (node (lf 65424767508531) (lf 8043735266125826129950) (lf 65424767508531) (lf 65424767508531)) (node (lf 52232641372183) (lf 141303619682354) (lf 52232641372183) (lf 52232641372183)) (lf 136905641238745)) (node (node (lf 84628054252200188107210760) (lf 900818886352986164) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12685058205) (lf 9372080992216517935150) (lf 12685058205) (lf 12685058205)) (node (lf 14832853205) (lf 8559928838321111941132) (lf 14832853205) (lf 14832853205)) (lf 3227907)) (node (node (lf 86441664369572614550798358) (lf 7527172381168909221904) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 116561924366468) (lf 9372081009808703979598) (lf 116561924366468) (lf 116561924366468)) (node (lf 1621361844068098088) (lf 409620) (lf 1621361844068098088) (lf 1621361844068098088)) (lf 3260709))) (node (node (node (lf 1812062219) (lf 3342691) (lf 1812062219) (lf 1812062219)) (node (lf 1433647) (lf 9297996768450533867548) (lf 1433647) (lf 1433647)) (node (lf 7583965261) (lf 3355713556) (lf 7583965261) (lf 7583965261)) (node (lf 1675407238955171892) (lf 134155988795496) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 82209907429036952849072140) (lf 702645109250031640) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 3825639465) (lf 9371783751342576058408) (lf 3825639465) (lf 3825639465)) (node (lf 135804653068487) (lf 1044943976006484038) (lf 135804653068487) (lf 135804653068487)) (lf 140204713140467)) (node (node (lf 50031738740763) (lf 918844280247222339) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325103) (lf 9371900852629469298742) (lf 12819325103) (lf 12819325103)) (node (lf 8523604055) (lf 137448349712396) (lf 8523604055) (lf 8523604055)) (lf 3260681)) (node (node (lf 270353) (lf 8043483061248158040088) (lf 270353) (lf 270353)) (node (lf 57729259986953) (lf 88519813898248) (lf 57729259986953) (lf 57729259986953)) (node (lf 1007723) (lf 107762206408726) (lf 1007723) (lf 1007723)) (lf 3359023))) (node (node (node (lf 95117487743115) (lf 3277173) (lf 95117487743115) (lf 95117487743115)) (node (lf 7583703081) (lf 6862945487022662680606) (lf 7583703081) (lf 7583703081)) (node (lf 16309215445) (lf 10805755926) (lf 16309215445) (lf 16309215445)) (lf 69827109511223)) (node (node (lf 1243022086335823893) (lf 1134990677303123992) (lf 1243022086335823893) (lf 1243022086335823893)) (node (lf 1531963) (lf 8043618180232095678508) (lf 1531963) (lf 1531963)) (node (lf 14564384969) (lf 1157562559160598638) (lf 14564384969) (lf 14564384969)) (lf 14020102025498824769596)) (node (node (lf 8043618172539944263818) (lf 1135039055815114819) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1056817) (lf 9150512904345811009594) (lf 1056817) (lf 1056817)) (node (lf 778329) (lf 84671925010446) (lf 778329) (lf 778329)) (lf 3227925)) (node (node (lf 94569275629700) (lf 7527172385566955733016) (lf 94569275629700) (lf 94569275629700)) (node (lf 128107668906181) (lf 1157532865501102088) (lf 128107668906181) (lf 128107668906181)) (node (lf 138554170245292) (lf 127553684439066) (lf 138554170245292) (lf 138554170245292)) (lf 3522881)))) (node (node (node (node (lf 13221601413) (lf 3457357) (lf 13221601413) (lf 13221601413)) (node (lf 12416524425) (lf 6862945485923151052828) (lf 12416524425) (lf 12416524425)) (node (lf 13758931085) (lf 17248124940) (lf 13758931085) (lf 13758931085)) (node (lf 1144046262788374702) (lf 891820483057057842) (lf 1144046262788374702) (lf 1144046262788374702))) (node (node (lf 43431850270731) (lf 3309947) (lf 43431850270731) (lf 43431850270731)) (node (lf 33538661720085) (lf 7896044219945569435678) (lf 33538661720085) (lf 33538661720085)) (node (lf 12544308438262711230484) (lf 11007172644) (lf 12544308438262711230484) (lf 12544308438262711230484)) (lf 1144050661371592886)) (node (node (lf 118209782210711) (lf 963857187447791646) (lf 118209782210711) (lf 118209782210711)) (node (lf 4094124061) (lf 8855364992568851546158) (lf 4094124061) (lf 4094124061)) (node (lf 1126021967399051418) (lf 7305793433487435923464) (lf 1126021967399051418) (lf 1126021967399051418)) (lf 1056895)) (node (node (lf 990895282853224588) (lf 6420241635954756255760) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 1613893) (lf 9298276015816687157320) (lf 1613893) (lf 1613893)) (node (lf 1712289) (lf 130851414065166) (lf 1712289) (lf 1712289)) (lf 3440925))) (node (node (node (lf 110511187435657) (lf 3375457) (lf 110511187435657) (lf 110511187435657)) (node (lf 1417261) (lf 8043591149838238384156) (lf 1417261) (lf 1417261)) (node (lf 1071978771065200838) (lf 1157532865903755278) (lf 1071978771065200838) (lf 1071978771065200838)) (node (lf 16846332147) (lf 130855037943876) (lf 16846332147) (lf 16846332147))) (node (node (lf 783713206245908618) (lf 756683906732064784) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 11437260579666835947542) (lf 9298140884738121613342) (lf 11437260579666835947542) (lf 11437260579666835947542)) (node (lf 12618104422856315822102) (lf 1157533969039278148) (lf 12618104422856315822102) (lf 12618104422856315822102)) (lf 9445854497302006923448)) (node (node (lf 972865490711134344) (lf 963869282075697204) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 16980091037) (lf 9371864822732938641460) (lf 16980091037) (lf 16980091037)) (node (lf 14832804045) (lf 7305604284502109274124) (lf 14832804045) (lf 14832804045)) (lf 3293443)) (node (node (lf 105014032031895) (lf 8043681215233716191248) (lf 105014032031895) (lf 105014032031895)) (node (lf 1468220762355195970) (lf 9372081013107238862932) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 136905372803241) (lf 13288128532) (lf 136905372803241) (lf 136905372803241)) (lf 3457321))) (node (node (node (lf 10403029131) (lf 3342697) (lf 10403029131) (lf 10403029131)) (node (lf 16040468655) (lf 8043699236229295472668) (lf 16040468655) (lf 16040468655)) (node (lf 7583965201) (lf 107762944606228) (lf 7583965201) (lf 7583965201)) (node (lf 134706483601589) (lf 137454926381166) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 97316510998665) (lf 783709902542848024) (lf 97316510998665) (lf 97316510998665)) (node (lf 8120639529) (lf 9298140890235679752232) (lf 8120639529) (lf 8120639529)) (node (lf 1777753) (lf 17248878696) (lf 1777753) (lf 1777753)) (lf 140204578660539)) (node (node (lf 10404369013426501148682) (lf 1144024264971190339) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 12819292319) (lf 9372026953419035902006) (lf 12819292319) (lf 12819292319)) (node (lf 8523603999) (lf 891790796242714638) (lf 8523603999) (lf 8523603999)) (lf 3293453)) (node (node (lf 1319057) (lf 7600770210677578252312) (lf 1319057) (lf 1319057)) (node (lf 99135754527527676485861384) (lf 141303619682337) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 16175161549) (lf 134150485868566) (lf 16175161549) (lf 16175161549)) (lf 3227955))) (node (node (node (lf 86321394720901) (lf 3211639) (lf 86321394720901) (lf 86321394720901)) (node (lf 11879702673) (lf 6862972508620426952734) (lf 11879702673) (lf 11879702673)) (node (lf 16309248215) (lf 1157560354231730198) (lf 16309248215) (lf 16309248215)) (lf 1684415537923153974)) (node (node (lf 1237015) (lf 783712101566103580) (lf 1237015) (lf 1237015)) (node (lf 4228341787) (lf 9372026947921477763116) (lf 4228341787) (lf 4228341787)) (node (lf 16711885013) (lf 639585915219591176) (lf 16711885013) (lf 16711885013)) (lf 16980549853)) (node (node (lf 15944730714125) (lf 7379382255796850196496) (lf 15944730714125) (lf 15944730714125)) (node (lf 1564849) (lf 9150566947541339553850) (lf 1564849) (lf 1564849)) (node (lf 729169) (lf 90169483231246) (lf 729169) (lf 729169)) (lf 3162391)) (node (node (lf 12215238824) (lf 9372026936926361485336) (lf 12215238824) (lf 12215238824)) (node (lf 8560262142083443769540) (lf 17248092168) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 62129856929839) (lf 137449289236506) (lf 62129856929839) (lf 62129856929839)) (lf 3227973)))) (node (node (node (node (lf 40133852274697) (lf 3457359) (lf 40133852274697) (lf 40133852274697)) (node (lf 8560118009301034107016) (lf 7379472334386467536924) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 52232104501263) (lf 1157559254048997388) (lf 52232104501263) (lf 52232104501263)) (node (lf 1974385) (lf 13288128562) (lf 1974385) (lf 1974385))) (node (node (lf 25840603750411) (lf 3416479) (lf 25840603750411) (lf 25840603750411)) (node (lf 134702859460773) (lf 9297996769550045495326) (lf 134702859460773) (lf 134702859460773)) (node (lf 14832804037) (lf 1098968479837356068) (lf 14832804037) (lf 14832804037)) (lf 66528440393817)) (node (node (lf 963870386419859607) (lf 810740296400142376) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 8389107765) (lf 9150539919346505515054) (lf 8389107765) (lf 8389107765)) (node (lf 8389369947) (lf 9224263824355973709832) (lf 8389369947) (lf 8389369947)) (lf 2105599)) (node (node (lf 52228882915351) (lf 7527055287578597376016) (lf 52228882915351) (lf 52228882915351)) (node (lf 1459212463857246274) (lf 9371927886321861476428) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 1990891) (lf 9076842997451894620174) (lf 1990891) (lf 1990891)) (lf 3408159))) (node (node (node (lf 900803498022609028) (lf 3490145) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4094009357) (lf 9371765730346996776988) (lf 4094009357) (lf 4094009357)) (node (lf 8781650092566125265038) (lf 1157552657113350158) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 2056435) (lf 9224444001326417690692) (lf 2056435) (lf 2056435))) (node (node (lf 927837191354310794) (lf 837748700024881168) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 12819292311) (lf 7379508369780556333096) (lf 12819292311) (lf 12819292311)) (node (lf 135804250415303) (lf 17248583748) (lf 135804250415303) (lf 135804250415303)) (lf 69827377979483)) (node (node (lf 1269787) (lf 1144013269854871604) (lf 1269787) (lf 1269787)) (node (lf 8523341883) (lf 9372080995515052818484) (lf 8523341883) (lf 8523341883)) (node (lf 14832738461) (lf 9395650572) (lf 14832738461) (lf 14832738461)) (lf 3416479)) (node (node (lf 8191075032088930599054) (lf 7600977371862391160848) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 13826064583) (lf 9372026973210245202010) (lf 13826064583) (lf 13826064583)) (node (lf 136355549880488) (lf 15972810772) (lf 136355549880488) (lf 136355549880488)) (lf 3195179))) (node (node (node (lf 15944059559947) (lf 3375473) (lf 15944059559947) (lf 15944059559947)) (node (lf 1071961176731410574) (lf 8043735265026314502172) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14027448465) (lf 141303216979988) (lf 14027448465) (lf 14027448465)) (lf 139104664330421)) (node (node (lf 7674638256168252833928) (lf 900803493190197272) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 12416639129) (lf 9372062974519473537064) (lf 12416639129) (lf 12416639129)) (node (lf 5973401625) (lf 17248977012) (lf 5973401625) (lf 5973401625)) (lf 9372081034554964132026)) (node (node (lf 120407060603027) (lf 1144026463994478659) (lf 120407060603027) (lf 120407060603027)) (node (lf 17114325151) (lf 8855337977568157040698) (lf 17114325151) (lf 17114325151)) (node (lf 14967070879) (lf 1125977980355641358) (lf 14967070879) (lf 14967070879)) (lf 3375377)) (node (node (lf 160531650773029) (lf 7895981166252251250712) (lf 160531650773029) (lf 160531650773029)) (node (lf 110514274869385) (lf 1157502079175065608) (lf 110514274869385) (lf 110514274869385)) (node (lf 15772262573) (lf 882790193923768346) (lf 15772262573) (lf 15772262573)) (lf 3391797))) (node (node (node (lf 112711552868493) (lf 3342711) (lf 112711552868493) (lf 112711552868493)) (node (lf 16174686381) (lf 6862999530218191224862) (lf 16174686381) (lf 16174686381)) (node (lf 133055538446548) (lf 882794047985975322) (lf 133055538446548) (lf 133055538446548)) (lf 136905775538391)) (node (node (lf 47832447049751) (lf 918820090991370268) (lf 47832447049751) (lf 47832447049751)) (node (lf 8254873651) (lf 9150395804158429397038) (lf 8254873651) (lf 8254873651)) (node (lf 16711884953) (lf 78074452492296) (lf 16711884953) (lf 16711884953)) (lf 69827243729007)) (node (node (lf 51129237069837) (lf 6420169578360718196752) (lf 51129237069837) (lf 51129237069837)) (node (lf 1548465) (lf 9298239979323086733370) (lf 1548465) (lf 1548465)) (node (lf 1827033) (lf 1044913185855258638) (lf 1827033) (lf 1827033)) (lf 3293463)) (node (node (lf 1384489) (lf 6641539521041959993372) (lf 1384489) (lf 1384489)) (node (lf 8560262142083443769480) (lf 1098966828892192776) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 69826438094895) (lf 107763145932836) (lf 69826438094895) (lf 69826438094895)) (lf 3162439))))) (node (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 89464347826477860678565896) (lf 7822131141761518780444) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1495245659191222284) (lf 1157503178955145228) (lf 1495245659191222284) (lf 1495245659191222284)) (node (lf 140203907735759) (lf 9224263839749136498724) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 7526974222789667537028) (lf 3506553) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 168228903354419) (lf 7600878300367170224158) (lf 168228903354419) (lf 168228903354419)) (node (lf 1744981) (lf 1157552657918656538) (lf 1744981) (lf 1744981)) (lf 140204310421719)) (node (node (lf 87421443301523) (lf 1080949679992627228) (lf 87421443301523) (lf 87421443301523)) (node (lf 104466222637210) (lf 8043618181331607306286) (lf 104466222637210) (lf 104466222637210)) (node (lf 1558297154291458074) (lf 9126969352) (lf 1558297154291458074) (lf 1558297154291458074)) (lf 140204310388959)) (node (node (lf 85837127663781805736230924) (lf 8043483056850111528976) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 2105529) (lf 9371864833728054919240) (lf 2105529) (lf 2105529)) (node (lf 1810641) (lf 9076680867865308987406) (lf 1810641) (lf 1810641)) (lf 3473689))) (node (node (node (lf 1188989886728896521) (lf 3424597) (lf 1188989886728896521) (lf 1188989886728896521)) (node (lf 7181033483) (lf 7379481341585722294300) (lf 7181033483) (lf 7181033483)) (node (lf 100949364644900102929432590) (lf 693632410155433998) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13577380161131920359472) (lf 16375513138) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 96216999387275) (lf 3359103) (lf 96216999387275) (lf 96216999387275)) (node (lf 134153036538020) (lf 8043699237328807100446) (lf 134153036538020) (lf 134153036538020)) (node (lf 65426915254343) (lf 2105394) (lf 65426915254343) (lf 65426915254343)) (lf 136905775554745)) (node (node (lf 48929945329673) (lf 810743594935025710) (lf 48929945329673) (lf 48929945329673)) (node (lf 12685107357) (lf 9372026949020989390894) (lf 12685107357) (lf 12685107357)) (node (lf 8389369933) (lf 137448081276936) (lf 8389369933) (lf 8389369933)) (lf 3187075)) (node (node (lf 52228882882575) (lf 9371765723749927010320) (lf 52228882882575) (lf 52228882882575)) (node (lf 116561924391109) (lf 9298239990318203011150) (lf 116561924391109) (lf 116561924391109)) (node (lf 62129453998121) (lf 891802890870751252) (lf 62129453998121) (lf 62129453998121)) (lf 3178789))) (node (node (node (lf 1006739467) (lf 3228003) (lf 1006739467) (lf 1006739467)) (node (lf 11611185293) (lf 8043618171436002656284) (lf 11611185293) (lf 11611185293)) (node (lf 7583965263) (lf 88521021014036) (lf 7583965263) (lf 7583965263)) (node (lf 68727329169461) (lf 137452242026566) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 26939175854089) (lf 1116971880478695440) (lf 26939175854089) (lf 26939175854089)) (node (lf 3825655861) (lf 8855274917277769089064) (lf 3825655861) (lf 3825655861)) (node (lf 16577650887) (lf 13288874054) (lf 16577650887) (lf 16577650887)) (lf 69827243499579)) (node (node (lf 50031738724379) (lf 981886979388497978) (lf 50031738724379) (lf 50031738724379)) (node (lf 8523341871) (lf 9371864823832450269238) (lf 8523341871) (lf 8523341871)) (node (lf 8523604059) (lf 130851279847436) (lf 8523604059) (lf 8523604059)) (lf 3383707)) (node (node (lf 270367) (lf 6862891440528599253016) (lf 270367) (lf 270367)) (node (lf 57729259987013) (lf 9372063014101892137072) (lf 57729259987013) (lf 57729259987013)) (node (lf 1925227) (lf 84672461881366) (lf 1925227) (lf 1925227)) (lf 3391789))) (node (node (node (lf 42334217805837) (lf 3506545) (lf 42334217805837) (lf 42334217805837)) (node (lf 3288702993) (lf 9371927859933582409756) (lf 3288702993) (lf 3288702993)) (node (lf 14027399313) (lf 1157515274254319638) (lf 14027399313) (lf 14027399313)) (lf 1135043461982617780)) (node (node (lf 46731190542357) (lf 981868287690825752) (lf 46731190542357) (lf 46731190542357)) (node (lf 12416524441) (lf 8855220876281263800364) (lf 12416524441) (lf 12416524441)) (node (lf 8120901657) (lf 17249026170) (lf 8120901657) (lf 8120901657)) (lf 14020102025499227619388)) (node (node (lf 6862900449933387776138) (lf 1117012562409111619) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 499761) (lf 9371864826031473524794) (lf 499761) (lf 499761)) (node (lf 14966972575) (lf 693632411296284686) (lf 14966972575) (lf 14966972575)) (lf 3522833)) (node (node (lf 99517145063557) (lf 9371765728147973521432) (lf 99517145063557) (lf 99517145063557)) (node (lf 128106595147913) (lf 725164211529007112) (lf 128106595147913) (lf 128106595147913)) (node (lf 138554573144268) (lf 108861986488346) (lf 138554573144268) (lf 138554573144268)) (lf 3440961)))) (node (node (node (node (lf 11074084997) (lf 3375437) (lf 11074084997) (lf 11074084997)) (node (lf 15637749925) (lf 9150296715071022415900) (lf 15637749925) (lf 15637749925)) (node (lf 14027432077) (lf 738678858970333196) (lf 14027432077) (lf 14027432077)) (node (lf 131407411798191) (lf 135250937036836) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7527046286980976582788) (lf 3219847) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 29140480991253) (lf 7527109338470707314718) (lf 29140480991253) (lf 29140480991253)) (node (lf 64327672045589) (lf 1157560354500165658) (lf 64327672045589) (lf 64327672045589)) (lf 1144050661371822294)) (node (node (lf 118208171548823) (lf 810734798842003486) (lf 118208171548823) (lf 118208171548823)) (node (lf 137451705688218) (lf 9371846805035894243374) (lf 137451705688218) (lf 137451705688218)) (node (lf 16846151899) (lf 891787497708077064) (lf 16846151899) (lf 16846151899)) (lf 9445881521099197104318)) (node (node (lf 990879889489084556) (lf 7526983229984559317008) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 9445588753034933305504) (lf 9150539933640156676168) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 2105561) (lf 9076689875064563744782) (lf 2105561) (lf 2105561)) (lf 3293467))) (node (node (node (lf 110511187370117) (lf 3359067) (lf 110511187370117) (lf 110511187370117)) (node (lf 1342130966160048138) (lf 9371729701549977747484) (lf 1342130966160048138) (lf 1342130966160048138)) (node (lf 122609439662223) (lf 1157515273717448718) (lf 122609439662223) (lf 122609439662223)) (node (lf 16175145169) (lf 108864805060676) (lf 16175145169) (lf 16175145169))) (node (node (lf 113810124955787) (lf 3539327) (lf 113810124955787) (lf 113810124955787)) (node (lf 65425170161715) (lf 8043744273325080887326) (lf 65425170161715) (lf 65425170161715)) (node (lf 65427317907479) (lf 141303753916466) (lf 65427317907479) (lf 65427317907479)) (lf 9445854497302812360920)) (node (node (lf 84628054252200188107194376) (lf 918833285130903604) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 16980091061) (lf 7896026217641687826484) (lf 16980091061) (lf 16980091061)) (node (lf 14832853197) (lf 891789696731086860) (lf 14832853197) (lf 14832853197)) (lf 3252619)) (node (node (lf 86441664369572614550798350) (lf 7600959357463881646096) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1630279) (lf 9298239993616737894484) (lf 1630279) (lf 1630279)) (node (lf 1621357445551554600) (lf 137447141163028) (lf 1621357445551554600) (lf 1621357445551554600)) (lf 3309861))) (node (node (node (lf 122891) (lf 3178857) (lf 122891) (lf 122891)) (node (lf 7449468943) (lf 9371783744745506291740) (lf 7449468943) (lf 7449468943)) (node (lf 5436448785) (lf 10804936724) (lf 5436448785) (lf 5436448785)) (node (lf 136905641320629) (lf 137454523727976) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 82209907429036952849072136) (lf 711652308504789016) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 3825639449) (lf 9371846801737359360040) (lf 3825639449) (lf 3825639449)) (node (lf 122609976533143) (lf 1157552660871446598) (lf 122609976533143) (lf 122609976533143)) (lf 140204713140411)) (node (node (lf 50031738707979) (lf 981894675969933379) (lf 50031738707979) (lf 50031738707979)) (node (lf 12819325087) (lf 9371909859828724056118) (lf 12819325087) (lf 12819325087)) (node (lf 6376054815) (lf 693632409685622798) (lf 6376054815) (lf 6376054815)) (lf 3293449)) (node (node (lf 1319071) (lf 6641539518842936737816) (lf 1319071) (lf 1319071)) (node (lf 57729259970569) (lf 88520082333708) (lf 57729259970569) (lf 57729259970569)) (node (lf 1958123) (lf 108861718052886) (lf 1958123) (lf 1958123)) (lf 3457327))) (node (node (node (lf 112709673787531) (lf 3309941) (lf 112709673787531) (lf 112709673787531)) (node (lf 7583703057) (lf 8043537107742221467678) (lf 7583703057) (lf 7583703057)) (node (lf 14430150803) (lf 1044923634303172630) (lf 14430150803) (lf 14430150803)) (lf 66528440148023)) (node (node (lf 1243039678521868309) (lf 1143997876692082712) (lf 1243039678521868309) (lf 1243039678521868309)) (node (lf 33539064487963) (lf 7527172396562072010796) (lf 33539064487963) (lf 33539064487963)) (node (lf 16711885015) (lf 1157562559563251828) (lf 16711885015) (lf 16711885015)) (lf 16980599029)) (node (node (lf 8043618171440365453450) (lf 1135043453861691459) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 96718788214909369626001440) (lf 9371873833230728282170) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 778321) (lf 8559982882616152113166) (lf 778321) (lf 778321)) (lf 3277077)) (node (node (lf 98967322140804) (lf 7896107267041817853976) (lf 98967322140804) (lf 98967322140804)) (node (lf 119310502109321) (lf 891801246032773128) (lf 119310502109321) (lf 119310502109321)) (node (lf 138554572898476) (lf 130852219371546) (lf 138554572898476) (lf 138554572898476)) (lf 3547567)))) (node (node (node (node (lf 13221798021) (lf 3490125) (lf 13221798021) (lf 13221798021)) (node (lf 15637881001) (lf 7379454319987958022172) (lf 15637881001) (lf 15637881001)) (node (lf 14832738445) (lf 1157552656979132428) (lf 14832738445) (lf 14832738445)) (node (lf 1080995317913600174) (lf 13153894450) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 25840603766799) (lf 3342715) (lf 25840603766799) (lf 25840603766799)) (node (lf 64324987297813) (lf 8043618172535514284062) (lf 64324987297813) (lf 64324987297813)) (node (lf 102762974726248130400518164) (lf 17248321572) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 1144050111280234678)) (node (node (lf 819742003801809042) (lf 1080950779504255006) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 8389107771) (lf 9150512897748741242926) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 107761266884616) (lf 1810525) (lf 1810525)) (lf 1056893)) (node (node (lf 1302559) (lf 7379472327789397770256) (lf 1302559) (lf 1302559)) (node (lf 11953868503918762827842) (lf 9372062992111659581512) (lf 11953868503918762827842) (lf 11953868503918762827842)) (node (lf 9445732885817342951584) (lf 134149948997646) (lf 9445732885817342951584) (lf 9445732885817342951584)) (lf 3473693))) (node (node (node (lf 110512261177481) (lf 3408225) (lf 110512261177481) (lf 110512261177481)) (node (lf 3288702989) (lf 6863008536317934354460) (lf 3288702989) (lf 3288702989)) (node (lf 999913480378695822) (lf 10805690382) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 2007283) (lf 134153572876356) (lf 2007283) (lf 2007283))) (node (node (lf 927828394321764490) (lf 774698305241579536) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11437512784544570728470) (lf 9371927861033094037534) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564384967) (lf 13153894433) (lf 14564384967) (lf 14564384967)) (lf 9445854496202495295672)) (node (node (lf 972878685320454294) (lf 981883680853614644) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 9298010295745849426076) (lf 9150548929844295155764) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 16980353237) (lf 84671790792716) (lf 16980353237) (lf 16980353237)) (lf 3318163)) (node (node (lf 122606218076311) (lf 9150485859658302554128) (lf 122606218076311) (lf 122606218076311)) (node (lf 1468220762757849154) (lf 9372026971011221946454) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 132506789159081) (lf 1098987168514752532) (lf 132506789159081) (lf 132506789159081)) (lf 3506473))) (node (node (node (lf 10403045515) (lf 3211631) (lf 10403045515) (lf 10403045515)) (node (lf 12819226767) (lf 9371864809538799108124) (lf 12819226767) (lf 12819226767)) (node (lf 14027448525) (lf 1318932) (lf 14027448525) (lf 14027448525)) (node (lf 139104933028053) (lf 135256305746036) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 7674566190327676371080) (lf 810731500307120152) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 8120639513) (lf 9371927866530652176424) (lf 8120639513) (lf 8120639513)) (node (lf 5973401685) (lf 15973228654) (lf 5973401685) (lf 5973401685)) (lf 9372081034555501134042)) (node (node (lf 87421711769747) (lf 981896874993221699) (lf 87421711769747) (lf 87421711769747)) (node (lf 17114325175) (lf 9372062982216054931510) (lf 17114325175) (lf 17114325175)) (node (lf 14967070935) (lf 9529622542) (lf 14967070935) (lf 14967070935)) (lf 3211535)) (node (node (lf 1351717) (lf 7895918115857467949080) (lf 1351717) (lf 1351717)) (node (lf 114912455614661) (lf 134151224172660) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175161517) (lf 135249997512726) (lf 16175161517) (lf 16175161517)) (lf 3277107))) (node (node (node (lf 112709673787525) (lf 3252619) (lf 112709673787525) (lf 112709673787525)) (node (lf 16174686383) (lf 7379481342685233922078) (lf 16174686383) (lf 16174686383)) (node (lf 14698602643) (lf 1125988427595989014) (lf 14698602643) (lf 14698602643)) (lf 1684412239320891446)) (node (node (lf 30238650343447) (lf 810733699330375708) (lf 30238650343447) (lf 30238650343447)) (node (lf 8254906427) (lf 9372080991117006307372) (lf 8254906427) (lf 8254906427)) (node (lf 14564368537) (lf 5682236760618164142088) (lf 14564368537) (lf 14564368537)) (lf 16980549821)) (node (node (lf 33537051025429) (lf 7600743184681767469072) (lf 33537051025429) (lf 33537051025429)) (node (lf 1564833) (lf 9298140900131284402234) (lf 1564833) (lf 1564833)) (node (lf 1056849) (lf 882783596854001678) (lf 1056849) (lf 1056849)) (lf 3211543)) (node (node (lf 1425576) (lf 9372080980121890029592) (lf 1425576) (lf 1425576)) (node (lf 7969930299079227113608) (lf 1044923633363648520) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 69826572574799) (lf 9224443978236673507354) (lf 69826572574799) (lf 69826572574799)) (lf 3260741)))) (node (node (node (node (lf 40134926016521) (lf 3490127) (lf 40134926016521) (lf 40134926016521)) (node (lf 3959808045) (lf 7822194192156302082076) (lf 3959808045) (lf 3959808045)) (node (lf 61028197523471) (lf 1107974028415385612) (lf 61028197523471) (lf 61028197523471)) (node (lf 62129856913457) (lf 1098987168514752562) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 43433863667727) (lf 3441021) (lf 43433863667727) (lf 43433863667727)) (node (lf 103366442524836) (lf 9371783745845017919518) (lf 103366442524836) (lf 103366442524836)) (node (lf 16443482325) (lf 1157559255659610148) (lf 16443482325) (lf 16443482325)) (lf 113643749955258445950812216)) (node (node (lf 963870386419851410) (lf 900812289283219496) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 4094009373) (lf 9298113871936450363438) (lf 4094009373) (lf 4094009373)) (node (lf 6241869853) (lf 127552476479496) (lf 6241869853) (lf 6241869853)) (lf 2105597)) (node (node (lf 34636696870927) (lf 7379508356586416799760) (lf 34636696870927) (lf 34636696870927)) (node (lf 117111747322053) (lf 9372026965513663807564) (lf 117111747322053) (lf 117111747322053)) (node (lf 1982698) (lf 9224416950041839468558) (lf 1982698) (lf 1982698)) (lf 3440927))) (node (node (node (lf 900812294115631236) (lf 3514795) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 11068316686594672459788) (lf 7379535384781250838556) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1071978770998018190) (lf 1157559254183215118) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 2007157) (lf 127556637229126) (lf 2007157) (lf 2007157))) (node (node (lf 1187857) (lf 900799095143686160) (lf 1187857) (lf 1187857)) (node (lf 16577454263) (lf 9371765736944066543656) (lf 16577454263) (lf 16577454263)) (node (lf 119311441649815) (lf 1157552660737228868) (lf 119311441649815) (lf 119311441649815)) (lf 69827377979451)) (node (node (lf 17044376608779) (lf 1116992771199623222) (lf 17044376608779) (lf 17044376608779)) (node (lf 4228309039) (lf 8043618185729653817398) (lf 4228309039) (lf 4228309039)) (node (lf 16980353181) (lf 107761535320076) (lf 16980353181) (lf 16980353181)) (lf 3449251)) (node (node (lf 8191210140627843104918) (lf 9371864802941729341456) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 14362935495) (lf 9298276025712291807322) (lf 14362935495) (lf 14362935495)) (node (lf 131957033337000) (lf 16375513108) (lf 131957033337000) (lf 131957033337000)) (lf 3244331))) (node (node (node (lf 42332338626571) (lf 3408241) (lf 42332338626571) (lf 42332338626571)) (node (lf 3288719405) (lf 8043744272225569259548) (lf 3288719405) (lf 3288719405)) (node (lf 14027432137) (lf 141303619682324) (lf 14027432137) (lf 14027432137)) (lf 1135043461982863572)) (node (node (lf 10403111059) (lf 918817891968114712) (lf 10403111059) (lf 10403111059)) (node (lf 16711622839) (lf 9372080988917983051816) (lf 16711622839) (lf 16711622839)) (node (lf 8120901717) (lf 16510099574) (lf 8120901717) (lf 8120901717)) (lf 9298289549712696230074)) (node (node (lf 102814874558603) (lf 1117005965339246659) (lf 102814874558603) (lf 102814874558603)) (node (lf 516157) (lf 9150485882748046737466) (lf 516157) (lf 516157)) (node (lf 14967038159) (lf 5682272792713718054926) (lf 14967038159) (lf 14967038159)) (lf 3408145)) (node (node (lf 160532187643941) (lf 6715425574329711493144) (lf 160532187643941) (lf 160532187643941)) (node (lf 128107132035271) (lf 725157614459142152) (lf 128107132035271) (lf 128107132035271)) (node (lf 16980517069) (lf 891797393312727066) (lf 16980517069) (lf 16980517069)) (lf 3359031))) (node (node (node (lf 95118293049477) (lf 3408249) (lf 95118293049477) (lf 95118293049477)) (node (lf 11879653521) (lf 7379508364282998194206) (lf 11879653521) (lf 11879653521)) (node (lf 119861130461330) (lf 10335035418) (lf 119861130461330) (lf 119861130461330)) (lf 136905775538359)) (node (node (lf 1252030385236410391) (lf 927827290380328988) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 67623924949019) (lf 9297969756748374245422) (lf 67623924949019) (lf 67623924949019)) (node (lf 1794139) (lf 8559928836122088685576) (lf 1794139) (lf 1794139)) (lf 69826975227999)) (node (node (lf 51131384569877) (lf 6862891436130552741904) (lf 51131384569877) (lf 51131384569877)) (node (lf 1548449) (lf 9372026955618059157562) (lf 1548449) (lf 1548449)) (node (lf 1827025) (lf 1107963581577969678) (lf 1827025) (lf 1827025)) (lf 3326231)) (node (node (lf 26940786647049) (lf 6862900449926877265948) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443753096) (lf 1157559253780561928) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13503584177088541573166) (lf 9224254832549881741348) (lf 13503584177088541573166) (lf 13503584177088541573166)) (lf 3211591))))))
set_option maxRecDepth 524288 in
private def p31423 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x179c2f4871d0e422d5c2c9858f071a0e1c26d84df09c6139c5a78b4d168a279c237839f027604dc01784c900160fd40398b4a8f67171438e872316aa2cc455f826d0e422d5c16a8b430e26163c1c683871e361a8c2ba84e70c4e279c430813b0e7e00643d982068b8b2cc451e87230e3e179c5a1871d0e422d5c5ac858f0b1218fc3208b4d09460e7c2e28cd49e33164c1c6838b1e313c6e38e872316aa09b43908b5705aa1c7c51e85e70bd22d0c3898593071a0e2c44088850e7e1d0443087b50c4e081c22a8019134e3c6603e80dc9e2f1ebc3fcc8330ff12cc6391871f147a17a438e872116ae2d641c3838106f23c2c2cf863d05422cc43218f1b1e3d2d0e51e8b431e1718dc2cf4b438e3a1c8c5aa872116ae169455f8a3d0e3e2d641c385e905422cc4321859f1e1618f478d8b429e1b078c1544eed8e8a1e2a750c1e3053d28f6390871f070e0e042ce8a3d1e2e0a7c3304b538062002a5a3c5a319a928f61c383811d4228f4580c63f05452bae630869b18b528f65a38ea103ae174438e872316aa1c7c5ac87130b26163c2c4805b048e2bac2f78f2104d20c8411f84150f8e1f2439e874110be228437685730a5614743118627147a2d4c58085a11dda39f41ff4b479d4217442ce871d0e422d5c3918b550e3e2d6438985930b120e341c08195147a14ac19186ed11361cf442f8eab0cbe3c8477385ef168e078c2268abf04da16943134ea18b3a1c743908b570e3e2d642c4838d07022cc433086431e32317c60e81951d4228f4786817519153c8638e837907020c245a1872116ae1c8c5aa8b450b76168c675cca905fa33aa78fc30916853c760a386c319213c6e67782fd19593c6602d871d0e422d5c3918b550e3e2d64389858f0b123c5c0eb824715d617bc1348321047e10543e484a30e822d3445086410a461bb278bc71d0e422d5c38f8b59070e0e041548b310c863c5664f8c5f051e32b2789c3990fe3166c3f88f0f9116210a5a5c71d0e422d5c38f8b590e46164c2c4838b0702092c2f485ef0b3a16ec20c839f0cbe2d343208f0e96031c743918b550b2616041c583790be2097421d8b010bf62d2a750c71d070216241c68195147a307462f81751d42322a788c19514793c3638e858f071a0e1c1c080df054604dc62f8b3101ca279a750c71d0b120e341c08c5f032a28f4786800b1e1e1c742c7838d070e3a840078b4d0276039c4f34f0f983a1c741c583811e1e327a786cc1d0e3a164c1c6838b0702015c06c8f0d03f2269c106806104962baa787c24b04762baa786cc3f0e3a164c1c6838b17fe036c06089a69e170e041bc8f098c7a0c22783c05702e13c16391871f0b9e179a781c1b302d13c062c9858f002a00341ff474991161d2277fc4c907813bf6071805700153bee14b81e09df31c742b285969def0d3c0b081c09deb16d435b4a239dea0c5c1898a229deb286c1908a4c9de71c6426d85430af105b622f816c82bf0de42c081c082b7057c0ad800a9de301540444eef83a20642776c32d03a205740c84eeb8c6a167a0b6c39f07ed05ae0b6800902d53ba62ac8ee51dbd3b9e1cf853508313b96296852f075931266258c49071d3b8e3f2836e9ccb166c732822e9dbf116476f8596954311fc240863d0a2929de550809b013229da550caa1012e2c2a770c1e304393b7e1ec84369dbb01540424edb8e8a210276cc73f1101209644e8824907b1d0c41e85789daf0c8440b4ed58afa10da40bc527047e10243e58705907e205a163c2c70ce20dbc38287e3114f22a44534777911e1dda3eec36f0fba22743f24ed389f21ad23c6c8770f193b462e885ec9d9f16e435b4c118ba217aa607c2790656078c6088c0f071d3b3613c832b03c6092a765c1d30272163c1c74ec98c72167a150c1e306560a82099c1d302653b1e2e8859e9d8b0d2c1834ec390b61f0209cc1d3027106ee0e7834f03753b0643b87589d7f174c2cf47058e2a1c1275ec89d0f252e9e1b7886310ca1fa2564c877112120a64548828903322a440c4845908a166a3bdc85b0ef52b1e391871f0e3a2eb42fc8ba695831c8c3908ac91582168c56348039066200a75dc0510ffe39e25c7c7210b1e162431f84a309222e3a75cc72d0f193ade0298ea48f8b08d42f4473b8e761f123ffc7350f851cae39583930ffe0eda3abc88f0ead3ad6264811e8e671f5c39987318e62000a759c01100153ac61ce87278fe21c9c392c72500051efe3f8888b0fa11cbe3df81dd0e5e1eaa3d8c73b0f613abe2e58e6e9d5b078474d87ba9d570e1c1c082a29cff000c73f81e08ed3222c3b44ea9809205d40a94ea787b616ea749c59b1d260a2a752c01500153a8e0748c5e9d43163c2c4801709453a7e0ba80f2909321242cd4e9d8fa23a6e44587a69d333a5474bce930b353a5614882889d272124748c85b0fad1cb643b872c9d1f034c746c05301713a2e2d28cd49d130e041bc83069d0f1cb40014e8591161fc2741c7210e3a131c34747378b36212c39ac7370e6a000a740c1df000639fe3d3888b0e4939f60068e7b80a6002a73cc051046539de1db8e758ffe1cac394c729000539ce4228e71911e1ffa737c59b1cca08ca736c8770f7d39ae3978847908e166a734c4c90909399e2cd8e658f7e398e43b88469cc30e4c6654e5f88a209b42d386249cbb164c2c783b907e9) (q (ReplayFast.packedGroup 6 0x18ec74183f717263c8c5f64cd19e4e3342650c3790b020e3463082c11e71318638e872118c218ec3484c618b8a32bc38e87210e462f1c7a989f505ae139c0e5805b0e3e2f242c4838d070e0e04650800b0026003414f8b390c863d8407a8c6103223d8e534852b01ca32d45cd812a98c303d438f871d0e462f241c08caf1942002c1c38013053e2ce418e8c61001a1c845e38f5313ea0b5c27381cb0e26164c1c6838b0366036c4e08f630256314c6128be30f0a0abc063873f1ecb1f9c1b74f638e461c746578ca100160e041c38013053e2ce47a989f50e3e0394534807f010217ba7b0cb6718e63d7e5ff812318bd3ce607181be995f0e340298f389943038c2c0838d06f203840df41578b120e341c081570321318665787230e3a0e1c1c08013053e3284630828f16713a8e25182a917623a8c59c4f5d8b9e184a7adc5cf0c293d660e5812f01a23d563c288830ec13d4e7a88f550e461c743908bc7020e3d4c085810901be2ae45348bb70b8a1a543378f5d191d3d567aa8f5101ea016c391871d071a0e041bc800b00a6015459a815f14d22ae47ac8f5f0b8a04445db854f1eb61c7c38e872317920c8c29581c90e260e041bc81850f221e643a387430f36228c0d686e906761ae41858b7e9ebf1c7c38e872317920c8c29581c90e2616242c083411ebe06143c887990e8e1d0c3cd88a3035a1ba42a486b90a2a2ef27afc71d0e463d761c083791eb705041838b7e8fbf22a43ef4f598e3a1c8c38f8bc90e422f1c1c383810c7e190c1518b389eaf050c6424f558b1e0e341c3800d02753d4e2c4838d07023d4406f8190966b16241c6838116693d461c683870b1e04da7a7c5931e9b162420c4f4b910e3d2641f87889e4f2ffc1e48cc0803f169c00f4cbf822204e265ac323030d279e32189e697db3c9c5f68cb5079a32fa79ac7230e421c7c32f859d0bd12b3e391871d159e168c79a4acf8e461c745678b92973f16945cf4f478af23d163c2888310711d063a087629e8722a43cd4f41825e2e6c0c34f3f8cf23cf63e98875911e21d279dc20d03dd3ce602a815e9e6f01b40054f2797da0f3c7934f358b522b6a567c5a5159d007e00f8bf89e671c7c38e872117961c8c5e485930b1e0ffc5cc85a3003a2fe2796c7210e3e1c745e5866f17713c9e1e48cce9e4b1c8c39085c30e3a2f1c4fa8adb172616a40108bf89e471c8c39085930b1e0fdc2dd4ea38c863a8a677c3f1075133ae78b81de97ab1c8c39082190b792e863a28766973f006c5fc4b9d9ce6166a5c3c2ab050d2d9e390871f0c6e198259ac05503212c462c9838d071600dc06e4ad18e461c8410785bc94af210c2cd49bf89b61a8a17bc7210e3a2e843918b9f0e3e0e041bc85ef05ee26fc2f385d11d9a16f456883090b4a33ac5b349bf85ee3c9438f87230e3a1c845d08ba30b260e341c58b351e62190c60e89f10bce07bc2e88cef1e4e083406e8bff137e030477e8c3e93e31c7c3918f230bdd0bde792871f0e4617bc38e872117422e8c5cf87130b120e341c0805b048e27c400c8b9d16223cb459a831d05a23cc46748bd50b4616945c38ad1006e26fc137845501a21d7c3b1873d0e82226c3f486ed0dce0dbc29582f714ae06440ad8b669e631c8c390871f0cc23cbe2ce85e69e5b1c7c39185ef048e3ca61c38381053d2e76390871d17421c7c5d18387070218fc32182a916692e6e3c9889d0f0527c6390871d17421c7c5d189f10c863ca459a49f18e3e1c8c2f782470e3a0e2c1c38b11043a27c45684b118e3e1c8c2f7805b0e3a2e7c38985930b020e2c1bc85a10bce3c142e88b9d14ae01e44df81cd04de115431388670e861d94066809104ba10ec588809b17352e7638e871f17461c4c2c4858107020de40e4852b06461bb445187430f32061409e830b0a2a2d9c0a38b9c93e31c7c39185ef0e421c745d08ba3173e1c4c16a826d0b4a27c403c8a570a560c8c4d386ed0aea22843138f2b8e82218a4f8c7210e3a2e843918b9f0b4a09b416a87130b1e0e341c389bf08aa189c430873f11021a8c273813b13e13ca638f83870e4617bc12383810c7e0aa2793c6b90e3a1c7c5d185890b020e041bc830b0a2a2d9c3618b9c9e4b1c7c39185ef0e421c745d08ba30e26163c1c6838707023c9403f8a571e52003409d8f2713e22cd427382d7134e18fc00982a89e531c8438e8ba10e462e7c2d085a31e022e1a793c7210e3a2e84168871f1746190c389858f071a0e1c792807f14ae04ec4d384e713e13c96390871d17421c7c5d18723173e1c4c2c78589071a0e1c1c08f23001e07a40f28b3515a204ec0ca864305a216944f88a5709ce269a791c38b0702092a790c7230e4216f401c85ba993f1c8c3908ce9193e086c2e14bf18e421c743484bed97e22fb41e38bf89e3f038c0054f1b8d460f544428f1190ca20225abc2470bd12d56403888310c12d3e1ea839509452d363a287b896971c8438f83870702199c1d68017053d2d1606f800a96870e7c2514b319d0a1ff255fc26f08aa034251ec26f08aa189a4f3c31d0dd9269e191852b0d461bb443f87b3913a226a2e2c7230e3e28f42f385e916861c743908b5716aa2d643898589071a0e045988abf05aa09b42e287b30d4621fc440873d0e7e226c43086270ae6115437689a7064601f478847b38f66075c391871f147a) (ReplayFast.packedGroup 6 0x1c8c08341838392060a086c0c301ea1c8c38e858f0b020e341c38379027a06fc55c8143021a2ef209cc0c301ea1c7c38e872317920c8c2958721178e1c4c2c785890b020e341c383790c82137c0d4813d037e2ae40a18bbd0a2a1ae4374889f0e7e209c24a80e7027106a638e87210e462f1c38f8bc9018603d4191852b0b1e0e341c3813909be072416b80e7030704bc5cd818282bf030c07a8f50821b043409cc13713e9043638e872306f2160406180f5071a06fc55c80f908d62eda062c7230e3e17ba061c0c30e7a226c38f871d0e462f242958721178e1c4c08680c48223015c5a2410d821a18fc755410d8e461c74061873d1136041e38f8bc9064614ac38986ec818b279c59c40c38e3e1c743918bc9064607240368721178e1c4c2c9858f0b120e341c5878310fe030c59c80c513ea139c16b812d0256006407380dd1762270400d801d15b62e4c08681d703c62bd4030811107fe041c251411184ce0e541cf82f7089e205a086c71307160e1c1c082a9043a041e31f85a10d4503162c7838d070e04dc43f806d0e3a1c843918bc70e26164c1c6838b02222edc26d8107138203743378033006a2b6c2e182d5182e316c35081750189041e38e87210e462f1c0888bb701862ce40d5810d05aa041c56d410d8e3a1c8c0618b3902222edc3f281c90e3e1c743918bc906461c4c43f8721178e136c0d5836f106e163c1c68387070204ec083810d001e1e4c154863f0d4504361c683870b1e04ec05f871d0e421c8c5e384db0e260e0401f810d00163184151863f0d3d043638e87210e462f1c26d871f179214ac0e4806d0e26164c2c0810d1572153c1a28579164e113c22482f717523d3c05883dd086d0436391871d0b020e3408685c506720cfc5bf8b27015a3bda083c38d070e163c09d80190e3a1c843918bc709b620dc3af871f179214ac0e48713007200b45c984530af23bcc067854f177a024455c810702be058c00541118e3a1c8c3f2871f17920c8c0e48721178e1c4c087811115721714165834106de1c7439180c316721e740e4806d0e422f1c2c9858f071a0e2c1c3813b027206ac4e0803301b219bc2e1809118b6305c0ba81a8835701b4391871d04d6099c56d8ecd15e904e6391871d006a00e44e0826b15b5030e3f2879d0f061c7c38e872317920c8c0e4806d0e422f1c3898593071a0e2c168874713ea06ac2b684db09c62edc5c98f51021e044455c85c506820dbc0d8809101b2270460587230e3a163c1c3836304d6030c56d81b100722ae4087813898171c743918721178e06ac2718b9309b62edc2b687830e8e27d416887e50f3a1c7c5e48323039201b43898c0b021e044455c85c506820dbc0d8826b018e2b6c01c8bdc83571c743918721178e1e0c3a389f505a21c7c5e48643051a21fc3af81c90e26163c1c683870d463284075813b176200643c981ab0cde27047b08f5301a13d8603687230e3a113c22982f717260e7c7a74f5380da1c8c38e838b0702099c57a8f3b049519be0198035159d06ae1c683870e3a1c8c3908bc70f061d1c4fa858f194204dc168871f1792190c389887f0d3e1f943ce8323039201b42c9838b02ea03145db810f02222ae42e2834103520dbc04880c31ea5031641b879d0e3e1c743918bc90a5607240368721178e1c4c2c9838d071619bc2e2810d1572153c2bc81ab012203147a9c0d91381318638e87210e4631845e34ca18e3a1c843918bc70e3e2f24321828d16ce317a630c10b02122edc33785c48f2700bc0168ace8e8f0b440e484e701ca04aa036c71f0e3a1c8c5e48721178e016c7a989f50396139c16b806d16721e4c7b1879319421c743918c6115723d4c4fa81cb0b120e341c08191027a01540ad8f6100162dfc44c815d06761d1c5de879b0a9206b27b0c71f0e3a1c8c5e48721178e01b459c8643063a3284389805502b6002c5bf815d177a147436186e88f271c7c38e872317921c845e3806d1672190c6508c6115723d4c4fa82d709ce016c389838706f203d407b85c5058619a434f887f0e7a1e4c7938a69191f323c7a0c0551e3d3c9e0e5852b01ca32d2647c589071a0e040c84aeb990e1a6c647425f95d6317a036c7230e42097c2de806c80f321943da406d80da3c54755406d84be3c9c38e872319421c845e38f5313ea0b5c273805b0e3e2f242c9858f07160e1c1c0837907fe0fd400c803b01a607dc755829f03da01b403c825d001629a429583231e72039c5d886550b3e11bc30783c09e73072c7a04f2799423d4c0208f2484bf0e1c1c0829f0546075c568820d03c6097c78ac7210e3e128431b865e8f8f037c02a800a84bf1c7c38e872317922bd41908c6115721c845e38f5313ea0b5c0e5805b0e26164c2c783ff17262fb41de8f1503e62c9c1a2825f06de1f9439e87c7047d3c5638f871d0e462f241908c6115721c845e38f5313ea0b5c27381cb0e2617140fd80f706823c544e08267003a1f9e1b7812d0fce1e1644187849e2b164c1c6838b0156036a650c71d0e463d4c4fa83870702004c00a8ca11d470a7c5b34ca18e3e1c743918bc90e422f1c2c78589070e0e047514c61995e1c8c38e871f17921c845e3838707020de46308ca10586044c0058013053e2ce43218b671e2932866308caf0e3a1c8c2c9858f0b020e341bc82c1038632840058eb7001a))) (q (q (ReplayFast.packedGroup 6 0x1c743908bcb00da1c4c0e582d709ce1a8c44088830ec21d1455f89c28e8b1c840388085102e1c8c01b85bc880b134c5dc42698e421f32038c38d0b26163c1c383810276205c134807116ce0fdc061833f00260a7a19fc0e10992002c657811880e31c7c38e872117960e341c3858f027627dc27382d70c7e02142d087130d46221c41f8789039609a407a812d102e21fc44e88110b2616241c58381072a26fc038839f17460cfc0ca80dd14d6270c3a3801b167a2b7c76680c4867f01b4226871f0e3a0e342c4838100b61f1c0c88a6b0a521012038c71f0e3a205c4df87130c7e02142d0838d070e163c09d89f70e422f2c13480f50e8a16241c08bb5075a039c5358191032a01c406f833e937f0e841d18b4a84d3205c38f871d0e422f2c31f838d070e163c09d89f705ae02142d0871309ce1a8c440888310c227c426d89bf07722eb4036844716ce02142d0871f0e3a1c4c1c38381053e078c57b82690c4d26fe38e871f071a0e1c2c7813b13ee1c844df49f1902e163c2c98f1507ed2706390871d0d1d26fe0af86330d1d057e38f871d070e0de40af48178e4202143e6c7230b75021638f871d0e422f2c036838d0b1e16241c38381010a06440ca80550f9a04ec4fb88171732168c62d8bf9003a048c4e18c7100ea2d1240bc58f0f9a164c78a83fe8f9b0e042c4838d010a06540c887b580aa003478f4799973e2b7a042c71d0e3e1e6459e8721179601b41c685930b1e0e2c1c38f15010a04ec1ff89f717323ccc2d18bed1386316c5fc80c301b60084091805315be31c410e80e103ce002a042cf150e3a1c7c3cc8b3d14d607243908bcb00da164c2c78019102e0b5c27387b50b4616945cc8adf07ea00c401b80c31386016c137845501a21d743b188a910ca1f343c3812d010a002c6578abb01f203dc5dc8b591cba07cc5d68b2d01320d142fd8250810b0e1c1c080091d4202123dac7b50e3e1c743cc8b3d070e0e04106829e8f6b1c7c38e8721179618fc40b82d709ce1c4c351888510ca1ed400c8799167a01b41c3838115be09b410381d7053d205e00c8f150e3e1c7453581c90c7e1c845e5806d0e260e342c9858f070e27dc09b881707ea00d401c80c313862b7c02d826f08aa169416a80d10eca132441f8bb9110e26fa40bc71d0e3e205a44dcb471731205e5cc806d0e3e1c743908b4717951f9616a82d715be00e44fb47a588a2168c2718f1a8f330a345b3415f8586057c5ac401f803e2e623a1c52b196a1d0c37647938992046219fc7210e3e0e1c1c0800b074a005c14f866683d300441ee83a88187030c78a871f0e463d3c2f7415f8e3e1c74796833f1771030e0af80c307160e0412581e91e3d1d160e582d709ce04ac7a586a28e87228c36dc83f0f311a7e1c88f128a9f18cc2cf44db8e461c842de41e983d22d9a19fc0fb18e9057e744815e85970b2c5338a4f029a284a165c2cb153e050c5bc415f8b1216040af85150e3e1c7431a85d10db1057e0af871f0e3a18d436d415f821a16241c0838d0326057c642871d16f216041c6837902862a7c0df81a981c218dc734410d89b60c04086415f8e3e1c745358a67149e1b0c26d810d85f632ca061c63f0e3a16241c6838106f2030c0c981a9060e1cf439f869f02be0434056833f14ce293c509814d09b50cfe1c08379060e1cf439f854f067d057e1c08379060e16241c6819300da1c8c38e824d0c32057c3a28b6f0bf630643a18c888e8b16241c0838d03260de4183815f0e461c74126861900da136c0a38ba50bf630643a1c17518b9057e391871d049a1864036871f14d6296c5338a4f0bf6057a34fc38106f20c1c39e873f01221c7c38e80af0162043434f8a6b1426299c52786c3029a324239fc71f0e3a041a39ec71f0e3a16242c085150ba21b7631e86d88d3f0e041bc83070e3e1c7434f81070a9d1a7e0e4871f0e3a1c4c5c28b79153e14ac19186ed0a920d140a188a5035e19be3a287a48a9f1c7416584db99220bf463d433f8e3a2de47ab8a9e85ef2e9c31342d180da1c8438e8b830b4a2b32165c14702822ada0d4c0c300b1043638e810d145d060e180823082bf1b0c676410d8e3e1c745968b211e3a2c22061c7230e3e0e2c1bc805701863cc42f78ecd1e0a09740fb40c38b12164c086406d8e461c742c4838d070201b4061819514d104e61ee803c820f174436e40c380da1c743918593071a0e2c1c3838106f2030c07a810701ba3b2c4e089f502720bdc0318bdd0246302209cc71d0e421c8c5e3838b06f20e041c380c301ea041c76589f50b260e3403680dd13821c7c5e4813902be19043218bb116723b9c5c98f25003a2f740308f0d15e9057e09c871d0e460e2c1bc8381070e030c07a81071d963d7c4fa41398b2601b42c4810d9e2a1062083c71d0e4601b42c98589003204e45d881a9020e0bdc2508418820f01b438e872303921c7c5e4852b0646006409c8bb1021a041c0c2806715ea10040af89f50e422f1c27382d70306039459c81a90c7e030c07a8713070e0de44f886ed03c6226c39e887f0d3e19a40d5c2c303f106a638f871d0e462f242958323003204e45d8810d02be27d43908bc709ce0b5c0c180e51d562ce2083c71d0e46006409c8bb102be27d438f8bc90a560c8c0868721178e139c16b818301ca2ce41c3838116021e643a188a30e3a) (ReplayFast.packedGroup 6 0x1c7c38e801f003201b422a8033075e1c845e587131732168c27183d30e8e202a042c01900da115413781cd00660ebc38f871d0e422f2c02d80d10ece1d8c3f78865108220343c380851732168c27183d2810b006401980710e3e1c743908bcb00da1c4c1c6858f0b1216041bc83dd07ce128c5da84df04be069461f8ce9198216942468adf0af200e44fb833f05ae021409641a58e3e1c743908bcb00e2163c2c484a3176a05fe1c383810f49007e01980710e3e1c743908bcb0b1e16241c38381003e016c009817f1732069462f85c307b6128c3dccbb50f4b19143ccc2a31679170e038871f0e3a1c845e5825f84be15d631d8e82834b1c7c38e805b02fe2e641c683870b1e04ec4fb80bf006601c43908bcb00da16246478a6b01ce2ed425183db034a1e620bfc71d0e3e0e341c3858f027627dc0388721179601b400e87e517fe170c5f1401f8e3a1c7c1c683870b1e04ec4fb81d700e201b42c48381032a15d453580e701ca2ed459e84a302fe01840318af71746078c1cf8adf09b6007a0bfc3950e3e1c743908bcb00da0e1c1bc8bdd0fca006c5cc8adf073e303c06240338e3e1c741c685930b1e0e2c1c3803301b6270c0bf813b13ee15d420287a515a20ff23d2c17f0e3a1c7c2c9838b071a00cc06d89c30e422f2c0368b990b4609a461e8bf90182305a2bacc0917c60304612417f80661c7c38e838d0b020de40bf8abb038607042ba87c682ff1c7c38e817f14d6016c2c9838b071a00cc06d89c30e422f2c036858f0b020e1c09d89f70aea1ee41ca87e51732202400d8adf034a309404c87a4901300cc38e871f0b260e2c1c680db138605fc53587b90b1e01b43908bcb00b60e1c09d89f7072a1f945cc83fd0aea1c8c5f181a50b791f96273845504de07342d1801d01a20f543b387ef10191ee638e871f071a0e1c2c7813b13ee01c42c9858907ee128c5cc8bb5003a039c5f1457580e21c7c38e85930b1e005400983f70c4233445cc417f8e3e1c740bf8b350016020403f857515ed05fe1c685890702038c0c840338e3e1c743908bcb00da0e342c9858f0b120e0400c80330b42168c2d28b9915be10741fa8039006e00c44fb89c303960b5c27384550f7203447ac87650ece1d8c41f87ef10ca1fac4208787025a05fc0d28f4103210696038871f0e3a0e1c1c08a6b01ce03945da8b3d073e0aa40f1808e82ff1c7c38e858106f20e3407a81c315761c4c2c48381180e06540d281a714d60dbc0bf85788f731c7438f806d0e422f2c01985a515be083402d806d0e3a1c7c3908bcb0066168c5cc85a515be00e44fb84050f1301c438f871d070e0e0462f82a918962cf41488c52880b01c438f871d071a16241c38381032a0aa403dca6b01ca2cf2019c71f0e3a1c845e580330fca00cc20e840507e201ec38e871f0f72218c43288850e422f2c389878915be00e410d89f709ce188435147b980da1c4c313478983fa136a2bac71f0e4608d42f742d581ce149479c407b803201c438f871d0e422f2c036838d0b26163c2c4838b0aea15cc22a844d13862e8c06c8037006a01f403d805b15be27dc57b8a6b05aa0c7c79c80e7102d1016019841d00da1c7c38e87130b26160461e8ccf0f12101431284470f4b10dc5d64405806601c4674841d00321c7c38e872117960e1c1c0886310d221943f787b9080a27dc01c8adf05aa081c0eb878b98b60aa414b8b3c880b1e1c4428bd3199e1c7c38e872117961c4c2c7858105ae139c350812d0cd212c407a8404883b01b438f871d04da09bc56f8037138500ce00c80710e3e1c743908bcb00da1c4c5cc845109c610744fb826919d230f46678c5b0b860f54405883f10ce1e243128e5f04de2b7c01989c28f131c7c38e85930b0217c420f843d1759170e038871f0e3a163c2c483950922205a20ec7a501ea1c7c38e872117962e64271806d08a20064391871303960b5c09687890f1620fc3f78887101a1a8c1ea8395083a170c10d862180e21c7c38e87211796163c2c4838707020aa4251848b967a19145da441d8e3e1c743908bcb0e260b5c5cc84e300321e9407a81cb025a1e2441f806d08a21e2c3f7880d07a6210443385930b0230f42458579083a2eb421e85f10c41122e036871f0e3a2e6422880190e422f2c27180f503960b5c096878b0fde20341ea83950e261e2441f88870d4601c42c785890916205a3d2c71f0e3a2e6400c8071071a16041bc81c315763d444fb87a519d230f44048c708f4b1c7438f8f5113ee2e6400c87230e42170c10d88810e3e1c743908bcb05ae01c403687130b1e16241c3838105522cf443087a518be0e54074881691031c7438f8f5113ee16041bc838d03862aec5cc801900e2327c6338809185d218638f871d0b020de41c681c315760a5c6228c251013069c0e3871f0e3a1c845e584e300da168c22880710e26163c2c4858105ae03e45dc84d30cd21a844408885110e220c432883f107220243c4857907aa04bc2478395102f128c5da47cd907e1d923a2c26f08aa0332042c1c3034e2aea038c0850b4218fc38f871d0e422f2c3918713102e1d1403889f705ae139c3518881110621843e68b110b791f362d0806d0e3e1c743898a3d138501c60428f2100e11d1e41f886714791d1604280710e3e1c743a28f2113ed1d1602d8071003202142d0863f0e3e)) (q (ReplayFast.packedGroup 6 0x284e5098cd8949f0e4c1db8a2f9ce21ef2509c41f199527de1c983b28f4f07842cd8f0f0f4d27d6390871d00da2f042d28ad68f7316242c080e30a2917163dc87a50e3e17143dc86bf16a127c6391871f00da2eec35f8b72915b2b4c2d38b8a906314143808831107e22b23a3c7230e3a1d1a4e1c87710b1270644587a703b922463658e6b112126fe2d28b5e8fcb218c39187210fca1afc5608b7b0b522d723f2c7230e421c7c3f248638e421c740368acf10c6169c5cb49bd81be06cc08f49af896222024cec7670e461c745b585f916dd263e1558e9291371294440c3931ced218e390871d159e2b72430c6fd0c01215e25882b1169121363918721162e2c542d18b0a902f06cc05e480d911e215a404c84d0b351f965e28ad90b522e423dcc71f0b8a2cfc35e8b408f4b1b1c361801e8f370c0475d479995ce17dc572478b84620e44733478980e6179a3b3c5fd0bf601b23b2c99d137a027c4c747638132026c53c47598b3639cc1d9474796162e342fc8b888e7f29dc4d7472d83320294001872d0eb11c4e0e480e705a604ba312c3310329188638d826d0b4e189a13dc27b01b1170e2ad871089bf17fc2d2867487f711a414180da87f30fe42c683fa8917115c21b441d88be14bc2cb44058e3618921c6c46701b1098e1318622867f197429b86f884bf1c7c17286590d6506560e8819483230c8c375417f8c723b1a0afc01119dd0576276855f08b2165a0adc5cf0c35055e0e4831f00c2061a086c291052e36aa042c0031d72054203dc2d709ce15e47a2812a80e313c409b401f810a057c00f805301221c7c38e806d071a16241c080710032034c00589c3021a07341378455019e29ac3ae819102b6055c0ae88a9027a2e1455d8bc30f360cec2a481ae80e301c41c383810e3a1c7c2c7807b0b12128c5da872117961e9438e871f071a0e1c2c7813b13ee01c403d858909462ed40af838117fe317c073812314d631cc3e3819082bf01ec006801304bd02162c4859300f61064042410d80f601c438f871d0b1e16241c3838109462ed408680eb0f31043638f871d00e2163c03d858909462ed43908bcb070e0e043d28c5e810b1c7c042872307160e042f7824b041a1c7c38e8721179601b43918adf0b7a3a2a042c07b0e3e1c743908bcb00da164c2c7808507fe226a042c71f010a0e2c39183810bde0316568824a810b164c7a6807b803e024438f871d00da1c8c3908713071a164c2c7858907160e1c1c0807b0b420694062808500a6015c0c98a6b0392057c06e89c304de115451e8867107e1d94067874500c62e8c086813b13ee00740738b9902da2ed20afc3f10b75043600f80c5010a014c604807118be1c7c38e858900ae0e041c6819314d601ec0d287211796164c2c7838b070e037409d8be3138627dc00d801d00c6018456f8b9917462bdc0b68ecd09150316038871f0e3a1c845e5838d0b26163c2c4838b070e0e040088015002e065406e82a9027629ac4e18b3d13ee039462f8be30c8a00745da83a317310216005810d00f601c438f871d0e422f2c1c6858f070e0e040428c5f07e204ec4fb80c50f71043603d871f0e3a0e342c78589070e0e0404283f1027627dc0628bb501ce29ac6478194818b11cc23780e11382057a042c26900f7007c04880710e3e1c743908bcb00da164c2c78387070201ec0428bb509be03142d185a517322b7c1fe80370072006420e89c313ee073422a80cf05ae1d8c4328787025e03a43cc40c58e3a1c7c0428bb50e422f2c038817f19d102163c4808500f6007c048871f0e3a1c845e5806d0b26163c2d185a517322b7c1fe839f074600dc00c841d1746002c4e1844d039a033c3b387ef108211bc2388bb91786146c779408580f6007c048871f0e3a1c845e5806d071a164c2c785890702014c02b819314d607243a385a30b4a2e6456f83fd006e006420e8039138627dc22a82d709ce033c3b188650f0e04bc07380e5080a2ed459e839f03c6031203dc06d0e3e1c743908bcb00f62e642d180850e8e005c00580e300da1c7c38e872117962e642d18c8719521c7c38e838106f2188203dc01f0e3e1c741c0837907ba0cfc00b807b0016015c1838b85021a1cf439f407b81c601c438f871d071a163c2c48387070204ec2e18191054601ec4fb47479952007c38f871d07020de402b87468c430c1c310478980e233a438f871d070e0e0462d82a319520a4c59e4747860e321c310c2fb17090cfe38f871d0e422f2c036838b070e087456f85a50109069639187211d4d00ce12584190bdd007e00f8033034a0cfc1f383db04bf01c438f871d071a163c2c4838707020aa409d862109462cf44fb825f18bd0cfe0d2801f006601c438f871d0e422f2c036858f0b120e2c1c383810552021459e85a515be08741ee80390f12128c4fb825f81d22ed20d2c01f0e3e1c743908bcb00da2e642d18269010b01c46748c9b0e3e1c741c383810f15007e0eb803300e21c7c38e8721179601b41c6859307160e1c1c0801f1386036c06c800f010a2e642d18c9f034a0ea403e82a303e10216038871f0e3a1c845e5806d07ba0f9c01b81a515be1694674401f806601c438f871d0e422f2c036838d0b1e16241c0801f001e02140ca8a6b04be0f741f384a3034a2ed46748c5f183a03ac2d28061167a2b7c0f18af684bf) (ReplayFast.packedGroup 6 0x32f2574ce7719b100ce391871f0b2616241c5838100651e66578879915d12bc63b387230e3a2bc42fc8af28e8f1c8c38e87470ece2c342fb8b0e9d13012c1174e838476210a73dc3c71e2539de391871d1eb539d630887109ce70b7c35a4e6b8b0a15f427b84f11541399629685149cc7005c1d44e5f86b2070261ac03905ce04ea619cc33186a165a72ec63d0a26038c2414cef8d3616b2676c0bd016e33a613a80dc99a3093458a498f849a087c4c74ccf86a60b0a660c57d07f932d62b2843498e30f0c1df4c6f98e231bc1c74cb3823e045c278813a995f1ecc7714ca9855607e2650c24d05562b3a4c7c98f03f5327e2528c9b890e1202648c4a5191f144c0718bc899130df41c182a2990f0ac41454c7b837e02f263ac32b04e20e3a639c69b0b61319e34d864898c313dc09b4c5f851a07ba62ecd69079233da62dcd77079233e2629c45b0779312e10781f685370a6c0f74c45802639ea61fc21b07ce16fa61ec3c3094a0efa5ccc3f1173130be2648eff077e11641df8bc907c62fb2047c7bf0511022e0478005011530962148ba4983b14641ce4c1985be1aca60bc42907be0ef2607c39918173c5c0ee4c0984621f5c1444c0787ba0efa5ffc4a107592fe65e5848297db1424287859697c700541d44bdd89422f4e2408bcb800e0eb25e4c63d09092f1e3938398978b085c5e1c2b903f12ef61468286976b037c5da82b9027604640d981b708752eee40183b497731bec33c4bb7842607da0c5c16903a2062c2cb4bb583f2046c10b813a8eb71d6c3e14bb18d6616f25d6c011007d2ea61588b78974f0b5c3f64ba587ae0ef25d1c3db07792e7e1278e64973300441d54b9388ae0ea25c8c77702092e363d1836e903b20744184b8b87b60efa5c4cb9d07692e1600a83ab075213ac29a859696ff16fc2dd82e916f713bc3594b7985220a1a5b7c3c3090e0eaa5b6c3c707692dae069803e96cf0f341da4b5f85562d760fe81f896b31a6c3254b518246040c3bd873096971cd43ec8286860b0b6c161430386060c125a4c29b041607ba5a3c293050d0c16182838e8d9b1b342cf4b418a7e0cd40ca4b3d84aa2ce610481f68827104c1d64b358fb60a1a596c35503852c9e1438487051a198a590c3c907692c5e10081dc962b0aac0fd4b11894a106c1e04b0b83fa07da584c25b03ed2c061478ae68e5f07ec0fc824d03fa1cbc1174af78c3a185a57ac29115cf0a1c572ce9d03c12b7e17d89c095bb0774509c22f13cf07f44d3c24d03ed22a602a8ea4913b0bec447c28904620a3411a81f091171a6c441c84510ea19da43bc5d31dd521b600b83ac90d7005c0f848658e52216e73883b490a3004c3e3484f8c461d0e7958830858f0d0c163407b839601ea0e4c1c90e85212e38b89a6908317c450942d589c20b52389c4e10e25098e38d826283231c5c0c8483f8e32279a419c7211de9207e3908ece873b0e441ce46a38e321a8a350c7190d4106160e48184830307240c041878392061a380c7150e011c0e38a8702872f0e441cb439b87220e6a1ccc39107311b9e38b86e6876b0e4c1da40d1839a0342066c1cd0199189e38d8626825f072c097412b839604aa094c1cb025104b60e5812c8dd31c5c37446ed8e2e1bb2372c7170dc91bae38b86ea8c471c6c311480b907e207a3f0c83f10151e8e41f87a280071f8400147db8fc21f6a3bfc7e10efd1dce3f087728ea31f843a8478f90661e3a3bec8330ef91dc641987708eab20cc3aa474f90661d3a40ec8651039205643288148f9f21943e747c990ca1f22415c8831055209e4418826900f220c4034811913a2042417c8a9105d20ee42d886c8edf216c3b7475390ee1d4a274c88f09d120e644788508e97223c3a54837911621aa41ac88b109d166e425859a8af321042bc4831907615e2416c8390af11fae41b85788fd320d42bc44e9905a13a21b7c7eb06dd1ce63f4836e80071ce400146258e2e151c35e851d106106b60e381ac835f071c0d740cf839a033a1dbc393076d06c60e381b08c431144310407f80fe1892245c5590915170e38e85c2867f1c7c19f4adb8e423b4a13dc1d504f50e360ea838c80e3074c0384ad9802e0eaa3a2c1cd0e8928f638d8a3c95af003c79d416d89e605b2569c45f1dcd0a8617082a0958f1d9c56340dd83aa037206bc1d501ad036e0ea80da81b3075406c418f83a2063a0c9c1d10325070e0e781c2837f073c0df46318e4618c209dc1d3027504d60e98134826f074c09b46b78e421ada388c71d0e211ad639086b48d671c8435946b18e421ac2357c7210d5d06f60e781bc8383073c0e0470f8e3a1c3a386c71d0e191c2e38e870a8df31c7c37c43fb83aa0fea4e0c28b0fae08c23f6c36f0af23b6c3f648438b36270442147e38fc60dba3f7c36f0fde1fb2567c28b04661f5e76187d6959b10c41e0485981be06cc783481780ae205a21fc59b1cc6216221cc43f0afe10e2561cbd51e4521862e48860958339c43d44abf85560a2a55dc0e105852ae61fa8a8980220ff2509ca13187122462e486fd112129ae2e48cd894d339c43e943b39cea0eca3adc8330eb5299e25883b6934b2a2404c89a48e5b01343964a5b8d3619da456c677100221e642d88789127216c44948638fca218c2fb88ac937f1c844df8ac0915b1f94390871f115a1afc56185a516d9)))) (q (q (q (ReplayFast.packedGroup 6 0x3c142f48415046a30547448e6d108e252435f896e86171c8438f8f31073e199a168cce11e2a1a6c66e41e58e461c7c2f7839f1e69064e390871d133a2e0a056c7c50d72007c05687b9145e030c0f985c503260b440f28abe85a31c8438f87a50d7a2e040f2c66d19c1064e35c87c5015a28bc3dc871d14d607944b4819283cb1ae43e280ad0f7228bc535871d0f4a252c0c9c3970d363382061c9f105a102b62c785930b420fd400f81e507fe1ae42c4858107160e041bc800b0f12173c12e805300ae02b4019830b0a2a064c10689f101851e262d081e500162134391871f0f1217a20f2cf0103c90b4616887a513e927c639187210e3e27c43d286bd16fa2e042d28aca93e31c7c4f88abf0b4a2b5435f8ac4957f1c8438f8bbf0d7e2dd2061c0c314d61c740b582cb15d6322a535c7210e3a2f043d28b82945f0e041bc830893831c8c38f8b56909b1c8c38f85930b1210642f347c58f8a213465e8ce10d362e3c62c47c58f8a1c8c38f83bf145e173c4e085e8945f2134390871d19c2336434d86fd172d27064a7841507160e042ee824b0b3e11b456c494f8e461c7c1c583810bde398c1d480150495213666e86b907020de442687c50c6e0efc390871f0cbe11ac78a894f072d213618487a50e3e1c745b186bd16c11f16426879b1cc2007c12687230e421c7c38e85cd1012338439d869b172a2e5c37e86bf19b208b42e787c4909b213473083978b9a007c1268a5710123a1439d8cbd19ba0e5c11a822d133b0bf465343978e461c7c2f78f350802121c1cb484d99c2398400f824d0e461c8438f871d0d362e545cb86bb0d7e295c4048e850e7608b411a85ef109a32f2455c8ab0c451d661e3875892db200c4fb484d88020e623a3c04d0e691a2e3f8839a803f007c345438780263bf20f2c7230e3e164c2c78589083200cc0f285ee822700ac06e40318f661faa00fce7714d6044c00f803119c22fc41558ca7197a0bf41c88e928063044c00f80311cee19a43a3803303f61ae42c9858f0b1216041c38379058607dc77f80e1099210ec1df848500a62d4c28a8bb507fd1d1e334811300620e1c1bc81fb05862b442c9858f03ee08341ff85ad89920efa089c01f07020de42cf85d1061216b434581fb055607dc57486fd022621343a38cac909b007c01887230e421c7c33080c31e52078c3b3c4150bdd1d1e37e801f0b3e171c38e82fd12963a4a345c01f0c8f167c2e88ce6822716b433481128b5b33842ba803089b730f42d841138062007c2cf85d10b8e0694390871d19aa3384673869b0dfa25c434d86fd0cea01f643c8848803f2ba426d871f0e4616740fd82ab0bd208d400f8ca70b9601141278c3900ae2b7c642401f95d21c7c391859d0bce01f42f4803103ee0e0420a838b0496083478c8017109a18fc15081fd03f6136c73b800b0b96329c0d282ab0ece1c8c00f85f90c8e1a2c52b8835022616b466a41138e461c7c2c985810c8619145638113175d1a2e39187210e3e25ac321896c8c8f0a1c49c8e96803f0aac38e801f050e24f474b401f803e1c8438e85930b02190c3238bab1766044e21d839f016a0efc089868b0e8d213631b8cdc89b7136c03e879b9e2a337226dc07d006207dc0fd87230e3e16742f485e70e4218fc3cd868b05420efc1cf84db16522bfc3228b1e89b7213426d479b8e3e1c8c2ce85e700fa00c40fd8e770f35136e26d8b1c8f37164c2c48581070e0de4161879b1dfe03841df843b073e0e840888aa0909b1904426407d80fa32f2426c64715f91e6e34584c90e8d136e3218afa83cb079400784db07fd01f673b8031072a1c7c391859d0bce164c2c484190bd201f404180730f35210616181fa8f37002c2c9858106f23d0423c80e1037e0f0405a843a8f330e1c1c08ea28be717cc2cd474d85fa012c4e04747870e0de41614165908a20e42d840319cee33643908723006216f40fe85bb0786164c73b8581086a0e2c1c08ccb15a2059412587470ece093c61c8e8f1d1a2fd405f802713ee1d444024747870200c4568838b02ca092c11a85cb19961c8439185bd03fa16ec1e185931cee160421a871f17aa2b0c5fa84150bce174467387471872210402789f7145e08ba3a3ce8d03f602fc0138ca70e9a0bf410fce91157d05960188ad1192e1c8c2c98e770b0210d438f85ef02ca08ec60a841515850596391871d0f3101b611a82471d123052018c5931cee160421a87230e3e0e2c1c08cd9162600c42f4824b1606332c66a85930b1e2fd41fe83cd0e8d00c673b8cd90b26160421a838106f2174457985dd00622bc410f8309133900c62e88ce7162630540258e7719b2172c66a8e610b26160421a87230e3e00c43a3884d161e168c0368b23164900c62c98e770b0210d466c81f70ba2339c2e58e610b1e0ff4018803702ca02e402b879b19092bce5798b130b261c8c38f858f07160e042f7824b1cc60ff40fb838107161c8c38f85ef041a092a0b2c16519cd2c4e73b8af319b2164c2c084350e461c7c2c78015082a179c1d485d107fa339c747816598722104127816491573cac4554b03841a07da0b2c71f16321c7458d838106f21afc35e8b0316260c2c3dc816500152c8e35f8e6e961f1d9c39187210e3a2c8c2fb8b2a95e7164c73b8581086a163c1fa8ae915e61d1a586c5d11dd52bce66a8ccb078e) (ReplayFast.packedGroup 6 0x33545008a17144e07cc08b8a3901ee0a7c0e88a33051e31a2513c1d1039e280457c838503aa0dfc05a8a27012e30c414f828f14652be60ea81cf03a2074c5f481230036319408b8af91402285c0f980b519ba289a57cc1d3039e2fa40918c65022e006c0ea80e519b22af453f81f3016a2be466ec097185933661c2837f053d2f6e0ea81d303fa006c0218bda99ab039c0728798999700546094bef879e0f1c5f74cbd85c20b640fc4cad8b3a0cac19785ec99570e4439a4ca98026091c0f84ca782ce14cc0ca4c9787ce0ef2645c03b0082119c13d4c8585b207ba202c26f08aa101263ac2d709ce04b47aa80ce98bf0e447174c5983760d3c0e084c50aba1212629c4f309d60efa61cc515186b156426083c0985f15ec2c3843a982b0914120830c981f10ac2178b85061e0f641df433f865e0cfa5c2c3b9170a398c29a8ad88c330f0430b86190ba627c2605cb7d18a618c25fac3bd078213b41ff4bf184ee2b1c5be83bc97db0af40fd4be389220e6c07887730ff52f56106800f189607bc056838d83f20d4c16c801e818b003c06282dd03f1031601d838d01892f061ff83be977f35ec712841f1c392ed61ae856903812ece10782df03f11b562ad86d50e192ebe27c84f515b12eae1ad8b22973720bc2834b978aca2e561ab870c971f155c18784ed09d62b625c2c15d0abe2b64275830e961f155c5874b838a7a06525c0c3cf07312df6232863096d7003c1068b5696c7096c0fd4b618a6a0c3a5abc1ed065607ba595c20f03f12ca622b843a964b15943874b238aca39d258fc12300512c762438662963713ec61a4b199572040a589c21903ed170e34685c2961f13b420e4aff9ce619fc2cf4afd8a5e106257dc3550ace10e421d81c308b204541df4af389220e6a578c20f0b812bae0ea81d3001e083401d439d88020e72574c04f000527ce184816693af07540e781d313e625e404c89d695bf005c19785df067e0eb256ac5e90bd60cbc568c53b0df12b2e563845b0c6210d421c82830ace02d2563c45b0c1609dc3184ac388c218c255fc5990e51158e2b181bc95731dfc40243798b9a0de254fc12114e70aac08d4a71983219fc7634a6b8d0a3062526c4ef0d6928be07084cb0c76120240fc2e9103d287629587b31d7a1bac180818493e315844f849f5817602e42b1811506aa015c0df49f186ae1a3438649c189fa0bac09d49979382018c0338996938328740328980937f0a0c06e499d89da13ec08d496f89fa04da4a7c5d70b3d220e26883c090c72e6c095484d89fa1ada421c41517c51ffe31486168fcb18a42f540a58eae1ddc0528b1102091f1610b82bb03f1007e00f8c748f73007c61747a5803e2e120c5c01f03151e8600f8bec8607007c181441d803e10720aec01f02b9165e00f8ee8871f007c76f430f803e165a186c01f071d0a9e1868371061d0a96153837b05491c9e393839a8b8b171455a479b828629323cccceb07351e2610681f88ecf0e4439b475b86921c0a39ec2930b251c8e45387028e432954553814116c91c7e071851302d11c764fd8a73028e29c236ec0d300791b663a087968d3f20e443a85b116be19da348c01703d919ce18082328cc30c5c3f646478e7608c22e2cb770282299221fc2fd159d028e3ab80a280fb10fc430406d80fa01b22c9c8490b1f3a44143458998160e6a2c0c04f014515d61c9873687171d6c0524387952a2a1407d89d087031af454f437985fa3a4a168c2b1110509a63348700834b0c843f640c5801e083402040ad801e0692036c6fd0ce500ce41b8a56803f007c673863d0c8e007e13485cd018a335405683c3003e0934391871f108e202473687b105a217bc4a7823500da32f4019822f192e0f3c02781dd17ea30e40fe800d16d50b462e688090fb6211c73685cd003e09342c98589194e0bf42e282331cf210640278c8518720e1c3cc8c971d2a3372134c6b9018a3354390838106f20e447308cbd0aea0b44653830905fa25220f2c7410f41069610681ec818b02b41e1826881871ffc74440ad8716030c05683810e461c7c0d285e90bce105406241a583ca02b406187230e4216f40fe81a51cc2171c5688cdd192e20243d88c5906170a5c0ef41e5818602b439187210b7616f40f2830b03c63ca2056c0ad19a9030e0568cd50186100456887230e4216f40fe871f0b02171c2f48235197a303c64b45818186100434f8cbc81871c8439185bd15a207f438f85ef0bce08d42e38cbd0722210c64b40ad815a030c0c9c63b0b3d030e05685a1003e1c8438e85930b020e2c1c083790b3a173c2e8869104ba07cc1848ce701861cf42ba8efd086a163c43181931955163e2c9858f1571064e3f282fd137d02b60c980ad19ce32f41c885d1109a270464b86dd0ff61fe43d887db194e174438f871d0b36198417682230db2078431a829119b91b76391871f073210042f346618e421c7c1448e95051a337431a8660832702b4673871d0e3e17446708eeb19ba1a6c0c986dc8ccf32a414341938ba21c8c38f85e90bce105460a8235003e09341c5838105da092c025801704561ef43e08ca710723a442d8828903fa317a056c38106f21ae405683090325171600f824d0e461c7c119822d009608d43b38c14872f173c2cf41938b9a007c12687230e421c7c3cd8ce10d36064c37e8cd90b9e)) (q (ReplayFast.packedGroup 6 0x5045374c4998863122632c01b05a603440bd87ee989316441c286b503aa26ac0e989eb0c5216d42d98ac5188f010c00d8c039806300437e8bfa988716541c486330d4a0e5c3184c338b060ddc387870d16eb173c2a74a8597822a145ba45c59782073c0e885c4967f0cf43804a9d828228d2542c1cf03a22a7251bcbc1039e074459f8a85028628da618c1cf03a6001c08c469f8d361a7a614c5d10dbe1b84606c5d10d992fae2e786290c292f9e31d84c709092f861378622909f09bc22a884e974f139c5d34bd18dfa19e25e0c1cf03a205ac6404b8d843607b255bc6a50b790e061c086c30d7e2ada1c0c381152d2b960e881cf03a6271426e84e714121a04507475b9dda2e845724745839e0ee454685a319a50be62c18595098e10d20d1c5550eb504ae0d1845504de1fb41b7817902fa1f347a48745033204aa0d1c26f034501ee13784e705ae0c8c03d81a3834606840ce836f0f9a3d2417c407b864614ac22a826f09ce0b5c3f68579033e066c5d0874502ea01ea5c4c1cf152e07441a4834105961a0c59f4adf9e921f342728af893ab16440e782d3059e29bc541865b103d1bfe2c88385039e22bc45287010cd21acc31f865717111a062c88583070a0ddc34089d50d651ba634182ca8dab0b4c135801b06de1b543e68ade880b073c0e881410d060b2c0ea899108aa0c542c88385038a097c35a8c1914fe2ad408385a10c7e33c437488a111463cac41e86ff08091a0e2c8858306ee1a0c4ea8c1897131ba455a4af9803a114c572c12f15bf05d406846d5803609ac36a812e957b00641fe482b8cb6297225ac82d105612d2559c1cf03a205340a386c314212aa60ea81cf131609bc54c4a65839e074454d814314951e6e0e781d10f35298e0ea81cf131611542248a990c0e2a424e3c1cf03a2074c4e3814313a10be63a2817502550bce0ea81c503a2074c5238a6514c6261c4e68a6105e60be438b82d704de11543f788690c452a765318141156529fe0a0852b156927660e781d103a627640a089cc947303dc1648b8d036128ce0e781d10d8e1afc2e24a27839e074435e879b8f362a7250bc23b03b927ce4db8bc093db0e4c1e38b8893c30b8c4edc4f70275275638688770e212726172865b0d6d26ee02680029373014400149b7877e11641e049b3826a13c427b847c93630cac14f49a1866609c4125499f8c72264e2e886e087170e2c11949818ba218d437786de92eb20e43d448bf848e32a420a85eb15be17b2431c007000a3c0a3cfc5690e191e762e5859a88270054209479589320eaa3c9c4c707811e463b787ac8e3f0f6c2df46db800e021a36cc6d9008e013460646d9980a0124614465d894a04622e1c1cf03a6275407d8aa886bf013c61b41ad95ca0a220c2c1cf03a20dfc1bb818481d701140e7837701d607441bf818581c61c7c4f94181851e0a22092c1cf03a603843c940eb80a2320204ec63b0d2d024e2c881d5039e07442c581d3000a001c6658c1300260034049898112ea263404e80e701ca26c44cf84a30cb6197431f89b713720b5c27383230a5603ac2358169136a050c0c28c7d17ce31e43ca8cd51db2080435140eb83aa073c4c681d312ea07444c0838506fe0e241bb8119136603e46328be518d633540fe82010b8231ba04ec1d5039e024c4c681d312ea07444c08c13001a004c6658007000a0e141bf838906ee2f845e88c5518921b64092846b013a26c4621852509c2045c0c085c301d606b4623855502ce0d7c4dd40eb83aa22fc0e7898d03a625d40e88981038a04fc0758a7f05a607fc18d812b0dab1e147b245c38f3a1e7c75e8785030e0d94095435f8d1a1b520c0c35f06c2218c0c3412583aa073c4c681d1130205a44da8143188d02761c28c1306fe0ddc1c48013189200345f080050126332c62a809d03fa07dc12681ff03aa073c4c681d312ea049400386d917a222fc0e88981038a11ac4d8852503023a1c53f8e6d063607640c386db06de0cec115418183a2075404989811996304c00386d908d626c429283770026001462a809d03fa07dc0e7898d03a625d407b89a1027e06043c88f43009e308c12d85c313761c9e2aa8349035d02760ea81cf131a074c4ba80f713420dfc1c2838906ee31244c980eb03e602d44cd809d18451b660ea81cf131a074c4ba8119136603e462140eb872207540e88725178e3a6c2008a3903b9024e62b8ccb1972304c0098c95182600345f981d3039e285c4e981d11392332c60980eb027e024c009838506fe28cc1cd87f30ff61d2c3b9802901e209ac18d81d913b6020c4f68529089e061436c80cc81d700140038013001a289c0e981d1139223744f080eb0e4d27861c2837f03a6278253fc7251d3607540e88bc703c2100451cc2350115289e0e988dd17d6324c51382ed0e6a1f643928749005207f40fc82ab19460a3c1424a3381d6278614f89e0944f074c0e789d303a227240b389e9028231f250bcc13001a004c6658007000a2be450b8beb024631ac5138a33051e328a519c1d3039e045c155838506fe328c14f892d1695289e00381d3039e285c6658c13001a2fac0918c6b022e006c002801315f216442c1838503aa0dfc2ca858b19460a7c1478a7f157a024c0f980b51865285e00280071826004c0068a1700362fca50bcaf9070a073c0e8837f03a6) (ReplayFast.packedGroup 6 0x2f0403d814113b2074409582c905ae0b3c5458a8515061a0c165813f0b8a29fc0838a330322228c44c88a702ae15345578685136a1014530415783aa073c5e0807b028226440e2883d08aa1c045308669136904fe2c8837f0b16097c32c899f0df104ae0ea81cf178201ec0a08991062a27642c881c503a2165439c87ef1dc60dbc3e488151e56229475e8f4915be2a8c09586d5027e055c3f68a7f0a5205e42928721025e2ab42ef8019073e29841ff85a105ed055e5e0807b0282073c5378aa303aa264418a8595071215ac0bb862314c216dc31881570b8a1bac1c086070c121d8c555415783aa073c5e0807b0282264418a89d903a217842ef871d154e018411f815719aa10220bbc091039e2f0403d81410b0616542f8842108762aaa09fc1c500f60c54771812b0fde229439c8f2b0e8207540e78bc1028226442c181d106ee05dc066856b00c2018c38e87210bca178c2e28a610dd62f8435c83810be21c3a095c1d5039e2f0403d814113220c540e8844f08aa1c8453085df0bc6171438e8061143901ee5e081d5039e07140e885950712074c54b89eb135604fc18d818703922a1438c84e700f6260461982cb069204ac5b9836b0b4218c42f8817d16d22b1c5838261012e1ce43e7825082fb07145e081cf152e07544d581d313d60724542871909ce061c09f81d100f6260461982cb069204ac5b985550636112404c817704ce2bb42f085c50a5620f445186ec82ef1ce43f6874102fa033203dc1d313d6072454284e70e32061c09f81d51356073c54b8bc1038a07441bf858b02ee2dcc03d812b16ee0d2437c8653981a0b2a0bbc1cf152e2f042c181d106ee05dc1a4834505962c1c30481db8e1e05fc388417783a627ac0e48a8509ce1c640c3831b027e07544d581c503a216541c4836b0b4218c40bb87ef03b6229457680611836022c2ef85c50a561bb20bbc1d313d6072454284e70e320c6c09f81d51356073c54b8bc1038a0744133826115da2c1c0bb85e30c1217145b282cb0a561bb4227855500610dae38c884b0d462ddc44485e10fde099c57641c9830e0c6c09f81d51356074c4f58bc10b220e140e28b8903922f5c35b85a105ee2dcc41985b3158a010c00d8bfc83932f045c48187063604fc0ea89ab03a627ac0e78a97038a07444c08c3305961c540e48b7304de04ac3f7857109c222945b886ed0cae2dda0e4c1cf03a22f044c08c3318920b2a0c3c31b027e07544d581d313d6073c54b8bc1038a07441b582c905ae0b3c51b8a8516661a0c1658555030e196432d85c516e214ac27080e70dda0724451806100c620f4576872108aa178c5b9418783a627ac16b8a85059228dc1698ac506d216441c2837f0b1620cc5388b730df2061c2e2431b86fe162c31f831b16ee1be4321c5d1080f18f42cf431b8ca62a143208b710c862ccc0e989eb05ae101c0ea89ab06362bb403082670c7e04fc5e08591070a0dfc2c582a90946075c1cf823f16b62b7c3e546538c7e07544d5831b15da099c0c38b730e2e04fc0e989eb178216441c281c50d6e2e2441985b3158a2d6c1698adf06dd101e31f81d513560c6c5768267030e2dcc03081d313d616441c281d116ca022c2038a850d6e20cc2d98bdb1589101e0ea89ab089e0c6c576806104ce18fc2c8838506fe162c321864116662dc415484a303ae0e5476b431b8c7e07544d58591070a0dfc0bb85c503b609ac1378ac516e620cc54286431e1a2cca0edc1770b8a07544d581cf152e160c2ca818716e6178c5b2844f00c6076c3a080cd0122025c04c8b0716d20a86305843a83b707544d581770b8a061c5b985e316ca018c0e989eb070a0dfc3cb8f2705462cca0c3c52b0e2e04fc0ea89ab03a627ac0e78a97178216441c281c503a201ec22a8a850d6e2e242d08a3d10ce21a479587cd0fde31941648ac5146e207c3418b5b059613942aa883082ef04fc0ea89ab03a627ac2f085e516e62d94031852902ee1e5c0c381db01ca2cca0edc38506fe0a8a0bbc1d51356115440a8406827f2f040e78a97027e07544d581d313d60d941b3831f02f60c6c0bb832315da2ccc5bb85e116e6194c00d81db158a18fc150465383aa26ac22a81d313d616440688f590f9a1384273886716e22a1431385a11391076e57685db166607544d581d313d6251c00d8ac50e6a078c3d781db0b3e194c64e4c798dda113c01842f784de115417b4c4f83a207544c38a471782099c1378a210bc22982328c1d303a22734328865314ba28d40748c4e98df177c513474388aa1d0c51e4c6b889e018c3f58811080d311e0e78bc118061b940a189c70cae2a4c0738c568dcb2f0460189c7130218fc0e781d118660b2c37286570cb2291451880e918ad1b960e781d113fe0d242a481d512fe271c2c8838503a61e6c513851d0dca226445088a71e561c0438186690be21ad42d08a3d149216d42d98c471429300e4c0863f178216441c281d5039e07440e98147029a25ec4e28c3305961b1c2a3833d1806284418b86e7113222844538f2b0e021c0c33485f10d6a168451e8a0d0b6a16cc62389f89807073c0e981d1138a195c32c8a0713fa2ac60748c6294c3073c0e88a6102822ac24dac1cf03a22f042c183770e1a0b2c2c883850d6a27640ea81d30c5216d42d9804318d2300c00d8021136931a60e781d11432))) (q (q (ReplayFast.packedGroup 6 0xc3fd81491062146c60e414980f62f040e781d10a8e150c1658681141105060e781d114ca0534507413f80f616441c286e50d65031e03d8591070a07440638a4b0dca20ca063c07b178216441c281cf03a205345078c03106501ee5e08591070a07540e8807b148e261c09f826b04de286453080c7150a20cc2da8c430d69031e03d813f1782074452381d5130e09bc53080c704d628641308a2d06d2073c50581d3139a139c0a0812d01ee06c20a0c07b027e313c2e281d103aa261c1338a211782291c1378a610bc62954293844f06ce0db40e78a0b038a1e0c3c287b3105a1bac2a9814114b103260cc81a11e8e04b2063c1d103aa261c1358a1904c228b41338a2103a627341c285950712006400e80c9018e294c2db821d0c62091c12d8c04827f073c0e8807b1416074c4e681d5130e291c5e0838506fe05b40be80910332025c04c8a2d14b206740a4836506260bbc1888a21146a176c09f8a8509ce055c096801b1432078c15486510b3d055e0e8807b02da05f404881cf141607544c38097145a026452c819d148e05241888a35027e2a145e083131442178453082cb030e06840ab833b0f021e1c4538f2b0392189c2d28c688293073c0e88bc100f605b40be8091141607544c38097145a026452c819d05961c540c381a10332291c19d81d3139a16441c281c50292068c54281790fc63d9445387850e0204b433484e10d66195c52e41a389ce0b5c3f3419d87120ddc308825c8293061c0e8807b039e282c0ea898702fa025c5168bc1034205b452381490676074c4e68905038a006c00e8a1914a61cd40ce8a850e320b5c3f18f65114e3b640d185d103921b3416541c983a21c0433681b183e628ea0c3c1d100f6073c5058bc102da291c0a4890506fe162c0c3417d82da074403d8a471782073c5058149120a0dfc2c5817d030f1ae437c8c3305961b1439b417d83a201ec5238bc105e2074c0e8807b139a05b40ea898702fa006c50c801d14a6067454282d70e32291c5e081cf141605244828735067607141b787e31eca1e8c4538ed90346174436681d100f6291c0e78a0b0676074c4e68bc1070a07141bb82cb133e15540d88a3901ea061a0d1c1d303a201ec4e68a1914a6067454282d709ce214c52381cf14160cec4828bc106fe162c37c863f18661a8c16585550e0617cc2d7419d83a6074403d89cd0b22207c4c086590cae28d45588a5c82fb05b40ab81d100f6291c0e78a0b067607544c38591070a071406787cd02fa067454286b302f2097c4c08a3517b20c441b7419d83a2075403d898702ae073c50581d3139a0e141bb8c7501ea03dc0c3c2c3147505f60e881d500f6261c0ab80cf0eba229c3e68a47039e282c19d81d3139a2f04334817d150a31d407b80f9033a28ec52f87010d1a0b2a0bec16d03a201ec52381cf14160cec0e28179030e0dbc1898311144228d42ed817d027d061e0e88bc1039e1c543298bd882f3074c0e8807b139a0b241678a3b146a1a0c09f416d82ae074403d8a471782073c5058149067607544c385c502f215ac29385230e4229740c3816d0596041c0d18251019e1d740e488a704d109460e981d1139a07544c38905003a294c5e3823f873e330a0e4c18703a201ec52385c5062e1c5c0e78a0b0676074c4e68591070a07143af87cd0f660dbc37382d70c7e1acc54241a3839e074403d8a0b03aa261c2c185950122026452c843b00f607440e78a0b03aa261c04c8a59012e28b45e0816d0596061c0ab8a470be2182c0d188ab14c105b60e881cf00f6282c0ea89870b060ddc0e48a5902da025c516861116461c3c31c8c2882db01ec0e881c914b217140bc852314ba073c5e085270e4215ac52383170e2e055c505833b03a627340ea8987038a28e451d8683150a0b5c39c836f0e821e8c06781b10032007407c8a5314be0ee40b641c983a201ec2e281790a4629740e78bc10a4e1c842b58a47062e1c5c0ab8a0b0676074c4e681d5130e071404c8a3914761a0c54282d70e721d0406780cd003a016c5698a52830f074403d8a4706022f020bcc1d100f6291c2e283170e2e055c0e78a0b0676074c4e681d5130e2f040e281790d7e0b2c0a08a590132154c51c8ba714761a0c54241418d72160c1bb81cf03a22f042e2807b148e1afc165870d0e1e17c40a0860d05e605f633d859e82f3074403d8a47062e1c5c0ab81cf14160cec0e989cd178216441c281c50dd6226445188a5114e1fbc16482d7059e28ec5428a350d060b2c2aa8701107a19a4270882b0d65055e0e8807b148e073c505833b03a627340ea8987178216440e285770ae6113c22a84490e42298452c85e30baa177c2e28a2302821bac45287ef05a60b2416b8a1914762a142da8afe82832f042c181cf03a20ddc35c86bf02570b2c303870e80f72f0403d815702820bd4095414183aa073c5e0807b028226440e8871b0e2e298455a85df0bc22a9c0458063179d055e0ea81cf178201ec0a089910b0607441bb826704c209bc38e8a7914c2175c2f081570c121c3c38881778c721b7a0abc1d5039e2f0403d8141132209bc53081d104ce1c742f085c5020e0e0417d8cb08257073c5e0807b02820c544ec81c503a20dfc2c5812b0ada15c426e84e109ce13945578aad150a2a8c34089d505961fbc37f86b91466195c37c412b839e) (ReplayFast.packedGroup 6 0x73c0e28377028204ac50a81290af220c441e8ba1102a228c0b68a1b04ce034452085df02ae1e6c51186b90d7a1fb416583450e1e1824512416d828207441c2837f0bc21e6c41f8f0d146103460ea81d112fe16442ca826700ca03442048019003a0e5451f85b707fd055e0a081d10bc6177c51186eb0f3504a603d8bc1018e050c0e8812b142a07544bf806b138e0b5c38c81cf089e11242298a41148628fc2f185b7143604a413382cb0692055c08e412b978201ec0a1814103aa07444bf854900d6271c16b84e70e32160c0e781c506ee033c22784491482290c2ef879b02da1ae435e812a82db050c0e881d512fe07144e385490282033c2278a410bbe1e6c2f18a23003609ac08e86eb0336227c3c2812c8283074428e851b0f36177c52040cf803609ac064c0c90af22e84067411d83aa07444bf81c50ae6113c52085e30bbe288c3cd87ef114a1baa063c06b178201ec4e382d70b2207540e781d10b16262c4ff811d14da006c06382cb02da055c2278455151e2a642f185df0e3a041c18f806118420b5420a84a31525031e0e7811d14da07544c5806b00f62f042c18377018e113c22a8a63151e2a64388870f0baa177c0bb40c7938e073c0ea898b003609ac0e889ff0a3e0b5c2738719038a0dfc2c5875b114a15e428180c6823b073c0ea898b178207442ca8389023a2aa413382610e3a29d42f18a8f089e05b40a086090c61047603d81cf03a227fc28f81d5131601ac5e089c705ae139c38c81c5023a0b2c2a3814f151a05240ab816d089e11542248a8f15322a442f185df158e1c743cd8a75063e1bac1a38cae82db2f0403d81cf03a20b2c0ab854713fe147c03589c709ce1c640e2837f0b1620f445181910f361be42e8863d0dc1055e1bf858b0d721be45134149839e07544c581c50b4216dc0a4414f803a114c09fc75b0af1047603d81cf03a227fc28f81d5131601ac5e089c705ae139c38c81c5023a04fc2d0814102931d0c54c41418b060ddc31481da827f073c0e889ff03aa262c2c881c50b2a0e2409f8a990c6204a42f88a630c122a443f4857914ea20645d08eed0eb6026c2138af900320ebc1fe8a8c827f160c0e28377109e17c40ed411d839e2f0403d89c700d6160c1bb856f0a8a150c5488a95023a04a454c813f05f21c4209fc1cf03a227fc0ea898b05ae139c2c885950be21d145f0886710d22b7c3ad8abd151904a62ca83890c0e18c208ec1cf0a862a542b7858306ee168408e8627153218a4388870f0d0e3b1a08ec1cf0a0607444ff851f06fe162c42f87b3018f06443cd8c0d0df101ae03d8bc10b220e140ea81cf038a07440e9806b0286147c0a3898b13a22a6c08e8129103e1adc4198a8d0b42031c54c8aa909ca1c6c51e886715be20f416485470dd228da094c11d00f62f040358143039e051c54d851f03a216541c4863f130230cc62382cb0f36151c51383230dda2264453812906c62aa438185b50be218c2094c63f00d62f0403d81470286073c54d8c470f360c8c28f86ed11423cac44c88a703a2260461982cb144e151c08e81d5131616441c2812906c21c0433486b50b4216d40638627153104a631f806b178201ec0a38143039e2a6c623879b0646147c37688a503a2260461982cb0e2a04740e287ef02520d0c51b41298e2a073c0e287ef068e07cc53a411d80f62f040358143039e051c54d81d313a207544c5851f03a229b400d811d0c7e26046198c4705961e6c51383230dda227c3c287131526196c53e80e518c504765e0807b00d6051c0e981cf028627440ea898b003609ac54d8591070a074435986b7018e04a4068806100c61c7454785e50bba167c3cd867b0cfe19f431c8381070e047463b4129839e07544c583850b221adc06385a103a6274400d826b0b161d843e68785100e219c389862715262a642d98a8d09ca2d3a063c45508a62a642d98a8c80d701ec5e08591070a07540e881410dca04fc35b80c700d6271c4bf8129029211542298a490b6628fa0a4c1d503a225fc50a801b04d60524067412983aa07444bf8a15003609ac16981cf13fe0e142c886b70b4207141bf8091033202640cf8a43029e292438d8a3d05ee219c4348f49169a04a410381d7052a0aa4518414f8b0607542ca81d30b6618a4021843d17ca13441df414983aa07444bf8a15003609ac0e789ff0a920e142c886b70b4207142c581d30ec21f345d0880710ce189c52485b3008628fc5e684e507aa15e41ca851909462912035c3850b2201ec37286b70b4204fc3348bc103aa073c0e881d3029a25ec4e2814913f20b4c135801b00d628342d98629008628045fd814f0f6e08120a7c1d103aa073c4bd845303a6271427285830b2a1f343f080cf07a602441d7841f087a2812035c1cf03a607445e0807b029a27140ea897b003609ac16988f1029e071438d8455147a21744338869114e1f345a680d1040e1cc4743876f0ea601ac57282cb0d8e2cfa035cf4905a620f4097851b0a323a7c0ec806a818f2f0403d8141070a164437286b70b42031c40f815703aa073c0e281d1138e25fc47c89ff149228fc0a585490e36115451e84e5003a219c3f0883d07aa146c28c8eb082af0e142c8807b0dca1adc2d08bc103aa073c0e281d103a6053c0a6897b11e227145068a010e36115451e84e5003a219c79587e107aa)) (q (ReplayFast.packedGroup 6 0xf2467f42f78ff60bc63d887db05e10bd614882f085e71ebc3ec82f183be07f433342ef96ba077a16bc21900810b5617486b6859f0f841de42c7896e0efa15bc3c907350ad61f184bf077d0aa63a88854852b0e6c59883b484df0f9c1df426b8eee040a134c05105f6099e3998e9484c30aac34c869284bf184434b425180a222720e6c1cd18d501b62e4806c847f0e445e342078e2a0b1a0f1c04f0715062e02a818a818b0834062412988ae04a208ec6370239076e16d8c848393011c55f41b18ba63b220d1c00d0db906861c98a66833f0fb43ca419d81c239a20c8c5cf0ffd061e295819082fb13d44e4417986ba1e7a0bbc39318bd05b65758bd482af13e440f414f85d621320a5c4ef14d5052623489be828b0bac4b7407f8a7201fa0a0c3cf073504fe1738136825b18a42de412b853a07aa094c45907510476250848101cb001c1d540d189620ed2067c2c103f5032e29886f88193004c12381ec818f04b415b87df0f0101ee2ad870e80d7160c0e781d106ee2f0403d80c7028e053406582cb019e01ac2b5856f0a8a28140648a11062e1bac4508f2b01a21c3c38885d102ed03460e881d5039e25ec2f8860717c22832064c1cf03a22f0406582cb181a0dfc2c580c8819f0dfc2c586b91566032661986f880d72f0406382f5039e07445e080cb059601ac03d80c7028e074c0a689c509ce07544bd87190b060ddc067886901a21c741898267019215cc28e851b1422280c2ef8a0d0c4617c4606870e819322940e781c503a215e437580c9142103460e881d5039e25ec0e280d10af2113c22a8a030bc62832068c1cf03a20392067c06b178201ec0638147039e074c0e8814d138a0b5c0ea897b0e320714068871d019e039628e851b1422179450140cf978207440e7807b018e05340e2806b0e32051c0ea897b03a6271416b80d10e3a032c16584e70b060ddc0678a110bb61784506884f0be21b3438740d18626099c3f740cf80d62f0403d80c7028e073c0e981d1029a271416b84e703aa25ec38c81c5062e1bac3f788a304de099c41e8a0d0e3a113c2f18a02819701ac5e0807b018e051c0e781d303a205344e282d709ce07544bd8719038a1b1c2a3833d0196284428e83170dd6228c452883d0fde113c22a8267140628342f1871c8197031c19e807b0a8e1b1c0358bc1028e073c0e981d1029a271416b81d512f61c642c881c50b2a032c28d85191406281c2ef85e5141a1c74137831305ee1fbc2d085a3115e28043818701073e17dc33583f5140a0ee450440cb978201ec0638147029a03242a386c700d6073c0e981d1138a139c38c81c50fd220bc28240c983a207540e7897b089e115450185df1419031e035871900f62f040ea81cf038a07444e384e705ae031c31f89810192050c28f898b18660b2c2a380cb003a114c0a780cf107a0d9c13388a30dda1c742f0879a819701ec0e781d11782031c4c080c9028630cc165854703aa262c28f806b138e139c38c81c518d601ec5e080c90286073c0e880c7130230cc165854703aa262c0a2851f0c7e01ac4e382d709ce1c6454780cb019e178c2ea871d063e018479c80e514fa0b542cf86551525033e0e781d51316071454c8aa908aa04fa065c1cf151e2a3448981d51316139c38c85910b2a006400d8a6d0e6a2f1c0a480cf07fe21fc1cf88251526039c24b40c9818e26045e0807b138e07540e781d112fe23e44ff814b0192007451f80cb0a3614642808a41178e08fc52240cb80f62f040e781d113fe07544bf89c70192052c47c8735003a006c063898118660b2c1a485490c7e01ac16b84e70e32071406580cf110e222441e87ef089e11545208a490bc6177c51140cf90a60b5c2738719038a1a8c2d785f3109d032e0e881d512fe2f0403d89c70192006c50a81cf13fe031c4c08c3305960d242a4806b09ce1c640e2826f04ce09840658a49143628943f4883d0bc21f7c451879b107e04aa064c1cf03a22f04063898118660b2c03d89ff0a9207544bf863f00d6271c16b84e70e32071406780d1149203241b382671436178c2f08a4118f21e6a064c1d1038a271c0ea897f039e27fc2a480d114920d24064844f023a31bc52040d184de115406440cf9782031c4c0807b0a023392063c06b178201ec4e382d709ce1c640ea81c503a2031c2a4814312fe0344524826f08aa033c50d81290192147428d879b0bca2902094c1d100f62f040638143019e286c0ea897f01a2292422a854900d6271c27387190b2207142ca8019003a28fc094879b0bca290428d87431062168440a83ff072a100a094c07b1782031c0a181d1138e07544bf801b142a00640678a1b01a2292422a826f0a9201ac16b84e70e320e140e283890a3a1d0c2bc81290b421fbc10e831d03c628c2067c1d100f62f04063814306fe162c067851d0a361e6c52086f90bb2101a067c1d503a201ec5e080c7028625fc0688a4908aa09bc47c8549029601ac4e382d709ce1c640e280cf109e1fa441e8a150fbe04a41b78319025628942fa87368257074403d8bc1028623e40a5806b138e0b5c0f98735146e1f6407b8289056904a60358bc100f6271c27381d503a2031c0a1897f01a2292422a87190a92071416b80cf142a0d141a08a2503e628da068c1d503a201ec5e080c7028625fc2a4806b138e0b5c27387190b06) (ReplayFast.packedGroup 6 0x1452507c355023606f237cc32f0df1283622b84190a7617a2504c21104a607da503c47f08fa18ec55d428388d20a0a501c10900152806196819493ff127c4ec49fd85ba32fa4fcc04b0e510d2e16c834a93eb094c59c49eb84b22fb21a1c32306852796296855b061d218600b81ee8fc714bc28a467d901a2182188c0b50cfa02e2166c311059a1f8a4efc19502dd0a0e14180d893b318dc24149d5850e1f4c73880d093a30d4c13b830c939f13e435749cd8c5227262f585e7066614dc37c49c78c6e128424043b3879a0eca4e2c3ab075a2c3c24149bf87560ea42758b6093730aac18b454d81022e0a103c54d040d26d61c9873493570e4c1d9474d8b9a1d32062c3830189060e2e681828ce717343394139802204e24cfc63717b926462e58b9e8ae70ac42b9498f87ce17024c5c46509da0fda364c21903f10e761438ae70fb208d43fc839c8a070a2428186c88ddf1bbc76849878c5216ea3d3c5cb04761e9a4c0c5cb1c810e1e1c883868ae715cc643497f8cca197c1468699050e3cf433b488f9cda3a4444741cb857e095c0fd41c7838e072c07f496f809e08ca449c6330d4a197a3cdce9111260a243cd86c8830701440c149478b8e167a457c5cd0ecd22b62e68e46915738442e48e0a914f011c69e48a58ba238aa450c5cb0b9a395206dc27f01b5227e2b0870a913b172c71247218c661a94389431f88622b345b1825b0e420ef4276831f07fd226631485be9113140c365467b851e19ea443c49116b119ee02882fb0cf521fe02882fb0ec6321a388c35d0e210e761ce85ec8fc317243f046198c5218623dfc7bf168d1ece37787b3130121a62e58e52814b066405247cd8246040a213c5b70bdd042e3e6826f0436042c213485f841e07b242ec5cd1a4d214e0258d2a909f012c6a2484d8b9237d2425c24f046520fe2e68dc2907b0a342eb8662906710042f542218f621f6c0f082210511023e149849107360bf4047482b8b9a3762412c2fd0511207e3fc8140902b37642e48dd28fff172c6e947ef95aa07c2291c52303bd19ce0288672880f174c2034315862a17d2178c2f110111f9e02681990fce1cc23f6c4870fd91ab61f186ad0b751c5e38b868e8fdb1a6433147e78ef604123f0c84910f22f42308c2fb0c2109c657582708fbf18cc35286628faf0f0c58f47cf8d4a1a3a3e6c21b07ce109c0a285c084e32dac581820d015a07e40f7827106a632f4186447988f2167a3e5c733190d1f265ab82a2871b312c10781ef071a07b200fccbd003d1c4e349868f0e260f023d9c6d706a30d4438846198862096c30c8b628f47199432f82e585ca29323cfc2fd190d1e6e371828d0cc91e5e1498e048f230e443ce4787907216ba3c2c0e701fd1e0e0718d668f030efc0ab86928ec70e44399476183320bec12785cb03c511561498b86881f103c22a475f9426285a3aec4910eb7048c078475781c6379a3a9c3cf163d19ee144856f0fa207f433d474f885e10ac18744cd899a10bc1e04687851e1a1a0aac15505151d1e21683c080fb172403e45298b961c620e6c52903991d160248d2a8e87012c69e4741809a08fa39cc2fd051515de566843104b62d8c58487210aee27d2390cacd0862096c5b18b0913ea00dc1de471d809e2d2a25ec4bd06c91c6673382fb0ae2263c73c47178d261c4e1ab8b248e070ac45e84701897a0efa37fc0e11b951bb616f86b68dd30a5c6d646e781c63782372c81510611a1e40485930f621a1a36ec6e30c991b5640388128d9b1ebc3ec81df16be0a12363c2fb0ae21f5c74a46c581c2372235fc0e31bd915c602885708d4703846d1468d81c6369224ac82709291a2e1c98e7a8d0f2d7c2fa468389223ac2340c8ad01a119fe025823b1cfd19f62b381be8cf73a6c2fa466784763bea32cc7690fa1195617d81ad847606b2329c757014105560aa878f0fb119463ec828886930a4c1a442218442000a311c8350b611846127819903c517d614781de8be7013439b45e1809e1cda2ecc49b08f9175e34c85b08b8b0e4c3a345b59bca0bec70d458f83f60b6c0fb457784fe15b22b9cb910fa515c617d82308adf07e465081f68adb07dc2b5c1fb05b60872273c4e70f5115561588f3e8a4b0b040fc45238f2203c2282c29301e1140e3ed88968a030f2457941a389e204d209fc0d3000e068c09f803e89eb15ec2c38434892f125c01d44e78e96139a1e9c3d30615139e1e68201163d0d661ac81be892f04cc09b84fb007d115620b830e88a715647324427800e0f9c020442185ca1ada202c3cf080910262e68d9a880b08043cc42f9878e0be21f2c4eb09450f560ef802907a71d3c3d7438b87221a2a1c3c9b90703172c404436d97520dae79e8a5a84270f2411f41ab86ea0e0c10981aa86d32e74590434b86960c32182c1fb060a07da1a3c34b068d0d9e1b8837d06f60b0c10e81f8829b0d9c0a689fd028e2a0a0a6c14d15390d9e5188b33028629f21b2c3e5077d0d8e3d8824d1616077a1b0c5cb1b290d2617d8288868f0d340fd43458af615f42514343965e29ec07c89de868315740de432386462a0407b89e486630b7409b432381fa03ec4e74089810e0cc4044431f885218ac30c431d84ea036a18dc4b707c60efa18cc23501110c5e0ef83158b1e1eb2189c35b0e1d09260b3851484870924121830c85f3))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1cfc12789910db2160201ec78b06be015c0758393000620142c18595075e10dc03980050e56016c2c881d503a6337c26984b101a20dfc1e1803d0709092600a82488b17131c647437f83aa07440e989cb12f227744eb8061180908f6146886a846f18f423e4207800e25f20e7c00708e20eb20c5c00f171901ae0758cb9031601ac200868318ad062e66d858b0b2a01ac20c820700aa062c0e781d102ce0dfc1bb8b0d0611081e4c68b0d19b5062e0ea81d1000e0922035c06b1971021e0fe8a1680d7021c03585910b16320403986ef09463972043c06b00e61bbc03980870b22162c251804903aa074462b8cdb031605d4248865d130907162e48766824b06644894093809632aa043c1d503a201cc0458c12810708ec363406b86fe0ddc184806b0b06073c0e8858b010626340b380931422304c652807319ca177461b85cd05fa1cac03580eb09fe160c0e285950e6a1f0c3ec8895046208cc39c8c8705121b2c11b823d049a093c1038087024a337c26384368ecb12944f6472b80b631b236dc01700e607b236cc061145519760328a1e860f039c46b424980e63b72115c291062d0616400887914b504960ea81cf160a2a5404b89a8810f07540e781d1010e1d940928ae300c228a2092c09701362a9207bcea90f1a3a1a02dcca500b608aa049c0570309016e2ca85910db2049418383f500b6266c36d865c80b704940028249024a073c0e980e1022e0aac18380eb0db20e4c02d86db001e315c5a58857051e0f1c64c405b824a165461884cb0b221b6418383f50b16024c02d841901ee07540e8899714a226b40308aee860f0c1c3958005186211d446c472b81d61b6407081cf03a61cac08c8117094a0aac039885f0726315c0018735100a1f641438857051e2c845f447338b8e164a395c1d503a6086401d430786fe0ddc035830703a6073c07081d102d204644bb846d00d60dfc1bb8309000a075409286d9022e132c4bd803d0556129402b804505da167c2e98733024a1caa4bdc59103aa16540e98a3507ed216e42d87d2862b0a3c18a472b8e7e1caa432c39310c925de1bf837700d63c2424146d98db20f0c32ec39301c2073c0e980eb0006201432e83b48e6731041c9873500061f6443d8805050e19dc1da897b0d322bc44bb46d981c20e4c36c81d3039e045c15587328e571294145872b0fa51cce02289830942315c66d8733168d260e00283aa8db3061409280e1039e074c08b800b0556005c00a86d892fb0e9424146d98726092436c87350fb20a1c62b828f192925ee611828f185925de5ef83cd1875215e62a828f192521061ed83aa8bbb0e4465c418b99b6315c3418cb8810f07540e78087031617740338989013e26522eec1d5039e07444be809f12f5062e0e781d100ca026403189fa810f062c0318086831707540e8899900ce260a041c009031501ce4bb838906ee160c2ca8857086a268c12e884100e62bac2c88c4b07fa18ec2cf85dd1cc61b6c0418c36934721040ea81cf016e015c0bf898c90af215c4bbca051081215e42084c7078218ec03985830b2a10ec42b8c4b01622366763818a90af210426383c10c7601cc575859113e6215c763898c90af01cc00b85830b2a3bf41cb843a908303dc321898d00ae062a2e1c9d301fa27ba1c2cbf30246315a07bc0f706bf190c0c540f7870a0ddc07b884100e603dc6258aeb186e2fcc66985c30457049466340f7845603dc663812518d908ae07b8c6d0012073c0e9811702320aac66f84a5049a0d7c039823510ae1ef4117822b0b8e0bb42cf847500d5215e73888750cee1a6457583b517e60f0c1e68af119a5170e2c885830b2a0ebc1e6843707fa020a07bc38506ee03d41618ca519be0d7c0398aeb03a60ac407b84a517e6315c09188d916a103de158807315d60d7c07b80f515d6074c6638bf3077e07e41e181fd18ae28cc091874b11b21ca207bc0f50b22160c0ea81cf0b2a0ebc21b84d3147203dc66f82b10962269207bc59101ea160c1d784d303aa074c2e18a3710ae30046468055183e03044bb80f7134528e61c98bdf18820ac42588b511845281631d83968e7f331c20f8cd68db71cfc65c418b830a2632043c1cf03a228ac04b8a0480e707540e8837f0712092c03986db031600540434a378332170e0e785c3150d1b6e0ea81d100121b6a0c5c07307120dfc12581d503a2062c043c08700aa1e2e4c685d10b3e18f44c6418b81d60e241bf824b000a062c11a8cb9039e07442cf8ec70b8e26340b382ed0f1526362c1858b0a2a263251ac03b04320fd2519cc57163e31b2039c07306fe0e24125841519711a0e1c8868280e70e542ca858b00e61062041c1d5039e020a4cdc1d503a600f24c6c06b06fe0ddc184473f97de2fdc1e48ccc810729dc041899b013e2632041c1d5039e1cfa039c0730106177451942498b0607540e78595016a02dc12d84348317160c0e781d106fe162c1bb818b0c7a0c24124418b8b22160c0e7837f0b2a0ddc035818b060d28ce1bf83770b3e002c071847b060e01aa518c7fb0fee1fe43ed883b0b360a24360864c945b2ebc0ab83db08422182513c4f702691ad65d786b4944b048c5f14a2383f209cc0fd4a2189ee0cc250ec34d17d9286e00883ac943309fc06e4a1588b205741dc83f507fa00447724a138d6e2dd43184a1180aa) (ReplayFast.packedGroup 6 0x1b4628786d1147129c6003868294c7001c00480bd016e29ac5318ce894df048c6d84a6d8786210a535c009146e33b2310c00904b602f2228c4510b4e18845aa83d094d3156407187e294cf0bec73745278526149a532cb410bd91c6e276846704911bae3cb8e1f021a37e2293c28f1c2500c6293871b00621baa531c46307511e5e3cb828f052236da3cbc7971b4d29861478dc094bf0ddc5e443518ac20d42313c26d0c4d25fe13c8ee08a330ac44bf44958a32125252ec5850b1a106213ec27d0c6129662978557049129561928ec494a72eec51d4a51947e2936288824894970afc15d8240911322246434a49800e27141df40a5809a029233ec5c91096093c33e87bc830718ec242415383060c040a94a4785c631824b6c3cd12da28ea522c05301a60c42356c4b102460f3458c80d08273032420a8843048e25e443685eb0ba204e2354c3db0b761ab4354871e87670e4c1d9468387b61a0a1acc0b706b202e2391c009000a197219ecc8903d50b3638a833d0e460b322a6c32d0a99290e00b838c946b3a7c326877310e10dfe00a837e877710ac1eb83ba91070f1c5794795939e1e5435746d9800e0b0451544d19106134431d89e5145e067436c8a34948312844ec4a3b8726166a511c3c701a10d1e1928347144628ea51fc485090628f626080f7893a0922019c03316b1012602480f6947732f41204a398c6e12844368ad90cbe13e41af4a3788b2119c05b44bf878e12fc5b64683877e0ef434189c4946b314c4f9845381c2114a519c4a10c6e0e9c10383aa8263038425d8131023506564318859064e0652515c11b13821a4a2ebc5d70d251d7e216875e94531ca43bb810094431d243ba4a1f94b604143bfc77f10f9007e0fc81ef003e07da50bc25717d928562ab8514942318dc3314a0f85622752340c69b09620ac43404335811617b4778833486e30b0c1b882a293f7163476a403f843200fa329c0470182194c39449ef832e129408f49e5800e27762638829890a14b624083c1136e15642968c53049107962e4859a819b03340f281ae89ef13ec27b87e98b1a16141d5841886970c941a544b38fd220a425949d78ab2115c12449d18e16156c2b0847e939713e435949c58abe165a3ebc01104de2e640f48c9709d614d42af8683049119661ed84c7077d042617b8af2814f001c143806f0fa6121c3a587d7075501be14386590eb500fe0fb83f100222e640af8109007e118c00580a700de0362425c04f109506860d08a69190d05a60b88169064e2e0a4dfcc53075526b6148823b15cd059634d8164899f0ef41e083d9099e09221fac45f07f90e3e1de83bf08ae0e3a020c0410076119c1fa41c382d2070c0b746138c5610a430b835b0c2526a61e7820103be26964ba85b09347324470844bf894a326c1cd4365897e0d924d0c2b90481266e019864a9333265c6eb84c91c89265e26384cb1b9d0d761e089b7061906fe1ae81be887b163427783bf0879036613a80d8932b156421d498d8c6e2fe21adc35b0e19262614982890cb203b24c1c49d074e25f443685870b0a0ee420983ad17f225ec00280110b3a18f431d84f51306182c4c2c5e7134217aa4c1c587077215ec27a84371306052406e861506ea1c324c1c0b502f22faa4becbcb08fd1c7e753871f05d22dec5c546ef8b9e1bd4377497b875a2a241d34979850216dc5be49778b662b6a4b9c3b10845236600383a886770bf471841af867606ba44ac55d03810d3e09d824905ba157c08f41c3869e070a0dfc569037d218e431811090bf14d427ec45f04910bae27e82eb0d65215e192834d048107b600b81f703f2218400fc1ed06a6007a416c6291eb9209e24c82488feb117450c45558aaa321a3dcc4f908b209223d2cdd51b920a446e547a188d619923c5cd0d078e343a3bcc3cd079e3852303c60708b6092425f8cb48ebf10a4124474f882a0eb2061c23b01851cfe50781c082a71f0c3c781528e5736bc1488dc48ddf18a42f346e185f6378a2a1c827102512562a184d7092a20b236dc7fb0f621fd4736804504761d7a36cc5590a5a12642c08249061e2e4a035c119023e13dc03546c783660462229ceff033a13241c282b50ab2114c4db850b049114fe3bc877b1cda21240008232842b084410a8240866b14fc19a8eee8d07115c1f483a888a7120422984848cbb18dc250803c831700340c5821b02163cdc2f1437f875210341bf45e387ce00fa2eec4ff08fd00f6240803d1389007e01e801e8b2f00f44df4595807a27422c8c03d1429160e01e89e4869700f41a5440f807a103a1c6c03d0719160601e874e848700f41214427807a303a20ec03d18290e3e01e8b84871300f45c74385807a1ee21bfc03d0f490dde01e87a0860700f4181435f807a10720aec03d02b90c3e01e8596861b00f477c42d7807a0e3a124c03d061d090601e830c82131b2416b8109144107565dc86e083a7005c0f68e630bc616fa0e8c241050207b209ccca90192091c19f842681d706cc4de8073823201ae16e813a80b70f742d6403d8f1601ac0e881d504921e2c1af805700e6304c075806b0e5607540e98c37007a331c09c8bf3070a030445889730e5208ec3a58c95004607f436d403d8f160d7c02b8c370b2a304c075858303a20e241bb8393075e3a1c21b8ec1007a18ec1cb825d19ae)) (q (ReplayFast.packedGroup 6 0x263468c8477024626646e7899701ce27c40bc811681cf0e4c1c88e2f08160eb400a858701ce1bf41cb8e4081cf258c07480e7127a2804486446f87260e447178b0d1c8e12840bb82490826104437a8d4112f6263444986ef08ee14cc2858e451c8227446f386fd02ea2432131c36b00520e441c98e2f02ee390c131852104922ad42088e4712f60e9c1d6886d173211bc0038e011a320a5c0918999132e15844f885468ac30e4c1c88e2f173234640918dcf1c86380414b8e47022e05e42a3c82d1c821bf42a2c2a5127914861c883931c5e102c27483a710da34641e183e91c02048c71f8201052e0b244cc851f8d362692131c39306d600a41c88e2f02ee127423582490882102c2748d190246049c4cc8dcf132e098c1f485078c5e2dfa131c3931c8633146648177072238fc34d86af12ce256428d84030e0a204443387eb0a8e15242a289711232257c5d586070e2224a44b585f104c513a620583eb00220ea21b5c02907220e4c7178177094a15fc261855704ea13146e7836b094236d40918d1909c73874228c3931b6a390c6e783911c5e0ac4154803f1c7d0dae1c883931c5e38741588db5024634645cc8e3f0552390c31b8b0d13b21464071897b0726391c70e8de705fe36d41c88e2f082a35045a082a702ea23e2154c36b168d00a61c98db507220e4c7178177094a114434c80290822102c12484c304ea13146e780ef05623872077c1030efe19da014c4510d320e441c98e2f11be03bc47183a7075a21b429083c30022380468c846f11c2110c201870510ce138c71f82010b620aa401444e38b4216e42d988d10c4e23a2237c15d09ea260c23a839681df237c22886990726331466483911c5e05dc24e80ef11c205742af866d0752210c12485611199051e03f8b410bdd03be221839107261294243846f093a11ac23688e70a361514201880f1022206441787eb0846141c048813d028e03bc466876b031e29b42744147827a050c0a388cf18b2236a228c393198a33241c88e2f11d6114472185df090e127423588e709c6237c2cb866d11c2147c3ba87690a0a3872336c391072638bc0bb815d0abe210c1248d4108ba179603188b08b2f237c23588e7093a121c0bb80ef119a1dac3bb851f11c205742af83a9108609242b0c07f1682116c2f7451f8a360e441c984a50a8a110c201880f1022206441787eb0846141c34e899903320402271c8eb08a2177c23588e7090e0e4c72183911c5e331466484a5074a102c1cf8597138a23742a084c30ac209d426288e109c623bc34d8dcf088a19b41e881031e221dd441887690a3e03ba2efc3931c860e4471788e30c82191447688d709aa14ec20a86f91a822d0472e88cd02ea379a26ac86d054911461c883931c5e18dc58684a10cbe1bd422883a717f2073c46f85570a2a22a438d8d41168222c403188cc88a30e441c98e2f02ee10542058d41168229644668a4102ea1d5a0bbc3910726163426a84ed09de13ac27881770756210c56c83a7002212dc6a08d191b6a12ec6e7812311c6237455f86370cbe177c2f28b4111d2234c466845100c2234450c88b0957f23ac1c98e430c8a0a9446b4177896e05da55ec5b5054e1bf44a54abb8c6e0e5a13ac4c11c89044e0888057102e02dc13a8112956b18f4208849d0a122fe2559c63d04920ddc262848487c726dc1f183be8d131a245ca46db8b9a1b6a2dac5b515630c0417e8ddc87c70f8c1244aaf851e19fa556c20904160902555c23b00961ec439d8adc9117059461e888a955302c402c4aa7805e13ec1ff4aa5809a15d20c2c18516d92a8e2c38514953b0b245608b6695330d7434746a590b62de2301c045136916ee24f824889370f9429c816e80f718ec24084850a9e18cc03d86a50936180c2c183f30b7526f625289bc949f27c45cb83c08913107c527884a84430e4411043c589120f141cd44b38a960ec426c84b2952f015c05e40d788c6035a54ac2bb165509fe1ba827e8fcb173c3f24a9380961cda12fc1fb04be0f02548c39107010296127884b014a1ef24d7c49b097211f22fecacf135e17f42aa4a8f860219f2163c3d9058d28a60cc804d024628a2546ccd10e71021e04381f684ff09fc188470187b21c022b1c563037a159c1e0456d83f6163c2b6837505852a2e60383d902692a262e68e3a866313ec1984a87962a1ce2542c29300dd2a0e398876f0eb50d5e0278eae80f71a94319869306ae01ea540c2910591136e34d84db14b5284e004811a92ef0dec1be89770b66284a53fc55910be14bc55043f78d4a2adc2e0846507ed04a60088c0707ba04a44e283bc825304a45d249cd86ba1a5a164c20103bd030e02580c2818f0b240634991809e26420a9c05102a526fe31d8692887b13e421e437185b20dc23c5c3d9137d181e2b286068ef31de43c549738a9625ca075c0df01d525fe2e789cc8f6717443d9433f867e21aa3e7c4f316850b86170897e8c6718cc3e7498d89422632138c01104e1212e2e5884a8d8f037c36341d1802e074253ec5590fc529ee0078270870b03841c24a7988620ef24f2c63b13c9275e29789d690bf13cc42f47118ad21c423d9c6350f6529de35286330cbe0cbc3ef4a759086105412380c9195225e4608833e81b7119c01b80da94732fc40fb433f8d22005c1d68e63067e17bc2f685cf12f1) (ReplayFast.packedGroup 6 0x38cc015859f072e2dfc71a889f0baa1bf44ae895511de112c20182eb102625c4403869d07a103be252802901ee0e442648dcd098e38e406980691c6e1a6c13a80ee80d32c34034417b8dfa23ba034c39101ee18dc01484c71c7213246e684a51c2e01a424f86f50a31034e07b83910052131c71c84c91b9a1294069817b0c6e127c37a85191c2d05ee0698517003603dc1c88029098e38e41c9817b1c66190c71d802b0b3e0e5c5bf8e35113e175437e895d12aa112c27284030daa0f42015c0f7072238ec71b801b0052131c71c84c91b9a130470b82b1034e052c5bd837305d21c3444c802a834f0e4407b8029099237342638e391c2e0ac42368e3b003612944c38e35113e1bf4381897112c621f43228b3482f70e4407b8e3701a6145c00d8029098e38e42648dcd02ee12942d0869b0d5e254c27282e502f629e46c1839708da11d470b896112ce0ac41548a1f092606640d38b9b10450b9606980f7072200a42638e390992373425285d10c7a142437886d70dbe1bec17685551c2d034e00d80f7072200a42638e39099237342608177094a09240698e370a0e38cc357869b12a60ef42c0845b08ba09d46c1896b118e287c49f85a7012e248c0f98928834703dc1c88029098e006c2838e33098205ec2e7861282f703dc1c88e3b1c6e00a42638e3902ee38d444f810f8dfa168434d86af12e1034e586806981ee0e4471d8e1700d20e4407b81770052130412484c71c72106c2c084291b0638d405dc2fd0cf901a6014801b077900ae71a86fd1281006e07b83910052131c71c84c91b9a13040bb84a5077209d400d802b04920f840348d170f9a36c2015c4a502ee00a407b8391098213246e684c71c720ee413a801b017618dc24f86f50cbe199417283e7005502ee31b80ef02061a640348249093e1bd432f40698efa21ec33c86fb072211947ae8e3517a22c3471d402b94de345a00dc02901ee0e442648dcd098e38e413a83b9078613040bb84a51c6e006c68b8c9707c238cc4e782490d36287c52d851712be03bc0cb887b10e604843aa88350b6216ac0fe82d3088e09b405d802b118e00ec04c8005016e360a015c3911a7e02fc01580690122027c06c892880d3154c1c88cb7197600041c98d8308463bf440d880b1bc620440cd840306de05ec03440bb872200347a0803b1bc6034c0cc8d8280370e4407b8e37005213246e684c71c7209d41dc84c1196e32ec0bb84a50032006c12483ff0176145c321840f1b62068c087812311c2237c46780ef0886100c2a9869d0dc9006e1c88e37078638e41ef84671c66273c34d8a5b01de231c439801b0c4502ee1c880f71a7e006401484c91b9a131c71c8275077205dc25283ff0c8607fc08780ba84eb0e441588e16817703dc1c880290c8638ec1dc84c91b9a166425282750182360c05b80bb00ae09346f18db1060214fc3e6427581ee0e4471d8029098e38e445d89f1105a232c37e8e3483ff037450c814907062ec2087c3911c7638e40cb8179020a20b43be8e3510f62f4207bc02902ee03dc208840b0982092207bc02902ee07a407b810f074e0f6c1eb84c90982131c12481ff0c6e1bd43d141ff8a2e068c1d38391139e07fc6df8dc11b761a6c4af895912c223ac22184e10806150c24941ff874e273c0d183ad002a0f0c43681ff04ea0dac1008e4d1ba20a5c09184d511ad09d66858d251a46347c14b869b054a24ea0ffc1ff1a16349469182751a3d07fe0ff836b9c1a38246e48e0f04c71a6c09188ea83ff07fc1318dd51ba209d628f830a84c7048c58f88df11a21d2c50c87a91162077418580651a9107fe1c989991cae0f4c58f410f805205dc08783a907ae28f20d2c8cd0bca237a087c0f700520e8c1de407f80fe299207bc02907720e9c235802907720ea442183a701ee116c0a3845d03d2043c0d288c1116607fc6988cf3099211b44d98d33024622c20ffc067116e176c236859e834b043c2af802907720ea442183a701ee116c0a3842b0852001c002841b0992131c23681c30b3e176c2e8818700c3069403080631249069647e806511e5043e2af802907720ea442183a701ee116c0a3845d085610a42208007000a106c0f485e70b3a174408784c9098e07fc4d9870b11f62434482890b034a23320ffc4c9098e26cc0e1870b030e018c4ae8957129a256c46f81a58d7a007469341879a6e35346a58d47151e34aa087c0290722230446188b31192146c20187051146061c35e86c3119622f4263835081ef00a41dc83a70abe05dc07b40e9928622f403188f881cf0bec2b94071883a2ab42f6832f03e100a60bb8391072638bc01480710882102c2748d1913fa039c1d383ad10da04d422c83e908ce2c6c00280151c02043c71f80b71a8208046c580c11169039e1c98d190242331466483911c5e121c23584a1144e27844ed8e431b6a270407a810f058a0b9c4cc8e1d10c214141498e010ede1dc449b892b123a243c49d892f0f5a21bc15781ff0a921a7428d8efb034a1932038c02907220e4c7178177094a01c424e84a10492130c13a84c509c6289a038c02907260e44717817700e225ec5cc8135178a04ea038c02907220e4c7178177094a104412484c304ea131470e8071028a068c1718a1108a100a61c98db506d600a41c883931c5e098c31b8b0d0942391c237840b09d2))) (q (q (ReplayFast.packedGroup 6 0x11fa040c391072638bc00d846f024a373407083bf010229fc09f408187220e4c71781251b9a038400d88290c6e38dc2378457077e11dc20c88510f8e37f409f80811b621f3c15289d709f60c1a09fc0e108ee06a40a1412581ea0e4470b846f08ae006c1c98e2f077e049420c813f01c63d044148013010227946d886371bfa0a9471c8e370f9e0a3c13a8307066224aa0a1c7cf08fd04fe1c8802b1b06378c0cc83931c5e03d42b18e1708de106c2cc813f0c2238d209fc3911bc6385c1cb82fb0c7a1102092c391072638bc07a846f08ae006c0158d830b0a14d423b84d501c638ec6f1856315620a9c09240fd991e1b82034c44b116100ae00d806907220e4c0158e2f085e03f442f8431027e038c0a1859f08fa17445344143872238d431d863d1c721c2c55e8e3a827f0e440158db100d20e4c717842f01fa217c22b847709022a8420c83e30c6e3bf46228aa71c6e02046fe82a5060d03f61c8839300560efc717402b80d2115c1c9802b028604fc1d2839f0932128408789c51b6a390c2b38e1d052600fc1c98db5090e34640bd8dcf026a048c03788e501fa233a0bdc0e100d504fe00d806902f610cc0158b990726050c68c813f1c3a16141f6811d01ca2b645508797054a36d44c389c10d8e235c0918dce82f700ac5cc8393028634640348457086a390465a857d0abe156426a845108fa391c1758db50c76373c09a8e45024605ea0a1c02b00ef006c5c5402b80d2115c1c9801b005638fc218842f021e01da015c06908ae006c1c9802b159a10cc0878e1d027e16140a1819b138e12045508e430c7611ac7228d190d360f8456c87971c020a94100893b123a0ba435843e187423bf20cdc06908f63afc53441438726104c23f847d07c2390c6da80e10c7613e41f784fb1b9e39141318d18827f01a422b843308220922087c535104d00ae034845700360e4c0a1819b074a14d41cf8499094216044eb830d1c82387408780e1027e00aa087c3931c86060c52f8e45021e391a015c3931a8236d400480e31596379c0c7802a833701a422b801b072611440cd8069003601de03b8450828701a40a1807700d2115c00d8143073e0e4c0cdc43509ea38742be855907fa104c2358e43082a124a0a1c61d00d2115c00d8393023a114424383a50a6a12642c089d704920c346da8e411c86159c70e8293082a350423880e101c6373c2148de7031e039c3348175028628d40cd8625120911c61c98e4300d2006c005818300ae2aa472287950d360f9a228c45701ca11fc2ac89d7058e10d21f8c01b077d0c4e4b288eb04a303e448c407787b210442c0406988de006c03b81b900d214d41cf8415062504fe1c98e431b6a0a4c2438dcf0b32038c09f8de71a32289c3ad81230eda1dc446b8e6d0fb209441524313872638742508e431b6a0a4c2438dcf199233140488d4108520c4c07184711bce063c0ba8a3511fe240c47d89050a96136422289730a3a2072189c29308a212141f882ab16c61a5c2cf81fb0ab61b4c18943f185260e4c1f844298726373c2148e1c88a30e4c31d84299c8a0ac41f8c06f050e34643ec846b0ee23a7c6f3406980ee0e4c0dc8dcf1c3a006c237806901ca047456c84811c86380431d83ab1c8a005415889ad1a8101a603b83930372373c70e801b08de117c03483ed07e2346426a8e47082a10446a08249085211fc6da813501c6048c2288de688530e4c2cc84ff0aba156c2888a63105a379c2408e4105fe18ec2148e4489ab0ddc11b406983720e4c237801b09aa390c4e380e31bce104c2978db50e460e8422f80771b9e10545868d41031e01a428a81750aba240c47880b701f200d446644d583720e4c23783a108be387403b801b082a104403483ef1dfa124e1c98de71a8218fc71f8db5031e05d4149890111ee108448486410d360bec4858e4511f21be43678a550d2901a61fe857d1dfa2a8400480688373006c1e0407780360f0403b857f037101de237801b01c211dc205807688ef14bc29a847e80ef038412484991542015c40b81b300ee02da0dcc46f00360e4c07089c71c86387400085990af615f40dc8ab30232047c7238121055611dc05e824d087d11de1c98e1d00ae014c6f38d41084636d40ba898885d70e4c70e80e1138e0e7c1d0847f090228bc297863d1c8a04447238de715420bfc0dc855b054e04644a2894b05d619ac4a4446f80360e441c983c11c5d11ae0088efc80ef118c0058077083200446744451831e05d4466444b919e0264470431d88c60c72220c2a7122510a637e88888847108c17d83011c41108e6ef82fd1bd5054e0ba81528827128431b847c881f121423f86370689100e47488ef0bf223521f3c971125217e44b543e189320f4e072847e860f0a5c47b83071265050e48d890d028625a21e8c53d03850ee66cb8d231a920dac06088b086df18dc3d1853b0a6226321b5cdd51a46048c6df42e5834609220d3c01509422ffc0d184fd0755068e24e841282ef1f345108b1e81ef03dc4b589530b4e248a07bc0f7123e168c49040f78b5216944a840ef87ae0e9c22b8ba481cf0e4c6f38db51a82063c0ba88f081bb0f6c51940d38332039a034c35901ba33a41ba8c7a805705d4483402985562caa00dc0f7005205dc1c883930982131c71c801b01a601a471b86431c76068c124851701de) (ReplayFast.packedGroup 6 0x24457d80db185e0c340ac85f91196025c48d415982a6231404b891682a7006c12681f7027e01dc2f8802b12f20efc4cf83931c8604fc01580770be225e47318e011b6a0a5c1c9813f005601dc2f889791cc638040fe824d03f626e470e413f803609340fb81fd07220e4c71780770be209340fd83bf136e0aac4bc8e17027e167c414800701c2038c6d88b1b1b9a0c546fe8b03071a345c1ff81230b0a15f4279840308fa050e3698514827f01dc2f8897907220e4c717824d03f60aac2c781fd0c7618f431b8e39149e38dc4e583e70d3638cc107822b1bf901de1268391072601dc7178e3503ee07ec00d82ab07820efc2168e1701fa1f4c41c8407072e1a240fe83910b3a18ec31b86151c7238dc30e85b719de38ca07ec3910e720a2c07e8e3a821b038475a40cf8036267a03bc077049a0e4c72080cf021a29ec700410d872604346da849d0932121c015801117fe390c0af8e3f052e006c585830b0f5a20ec5ac864b1c8a1a6431d868f0e0e13a4124410d8056286a067c07707263904126802b1a3204347318e01027e38fc1d382010726121c2508db51c860a5c18587af0f5a1dc441d875b16b2373c0678e44827f00ac1d38407094225fa086c0770726390468c813f0056050c1f4801b133e390c0a9886d17a60eb47008e1d054a043431d8015125e07fc6a088b900ca030457a8d8b05562d8a0a9c077072639040a184070056006c4cf897e828701dc1c98d19027e0ff41c98e4108ca116412685cf0c2d04fe1c9802b093221b4700813f078613b41f684f9133e38fc7218e1d04022a0414887a9062e20e415585b10d3626fc722413f893200ac1d340818476054a03bc3f107ba0f5c01580d9049a006c4cf807710da121c24e824901ce0f040fd842d055639446908dbd1ba62a1471240778056093403b83f107ae0f7400d812501b202044d3856b06ea0df41c18279078207ec09f898312fa092418680e7058618ec347413f8056267c06c8377019617ba092c99f01b2273c35b89e50c760b7c1d68697093a0d7207cc63b1531039e070806b0ace3bfa06cc49907b20e9a040c24d01b2020403b801b077618c414081f681b301dc06c801b0056267c7288e4b1816301c14081d11a42382c1008e2519120a4448e40d981b213043a340d9984a0fc41ee82c70056092424e886d003625f428580d70136038403988950e7e0dcc09d407380e6047a06bc9e50759026e126856c8103006c566402b803600ac04d8081077e0266071847708be0e7c1ec8a4d08fd00ae00d83930102026c07180991482390c0158d8b191e11fc0c18e471c3a36d4243839f1c8a0a4c17e82890fa21f5441b8e6d0c962d6434c8e3f130e212c7204099872638741c9809b01c6020404c8e430036271a04cc01b0c7e026404d802b09160e4c6648cc501c6020407c84810c7639141588dcf013e035c6da829301cd026604d80e30036026431d80f9090102661c98e45013600ac2458cc9198a038c04089c71c8602640cb815901ae36d45a382930fa61ddc07c8ad901ce380415280ff02420c1a06bc09b02c6020407183a1001502661c980810136038c4e38e430a2200ac2458d8b01b202641d0835f033e13e41f784fb1c7e050c34d825081330e4c040809b01c6271c721802b0916362c6da829301f22b641528931121e0eac04c80150022035c45c40f98136144407c808081b30e4c040809b01c6271c72185110056122c6648cc51b9e36d414980d901ce03e6205810e81cf2b641528931126a24b44998445091e12ca06cc35f09f6046204fc2ab023d026e1c981250036020404d802b1b6a03e406c8e43082614bc24585150aba027a06cc393024a006c04080d9073e38746f380f91c8e0bfc0158d8b00020a4c09f82890fa61f643bb878f01ce13fc23f847d01c218ec6e78e4503320ac43c2815081cf02041c98ea901cd03e604080d9073e026c00d802b072604946c5863d09aa08dc287848113f60fbc27d80e11a32373c0de81230285036604d801b072604946f3802b1b16020408e8e431b6a036470e83d3090e04fc0878e470c7a2f240708dcf033203e42b481bb132503e61c98dcf1c8636d470e82931bce24544878c89148e233c07c82fb0696244a09fc29301020e4c17f82890fb21dc474f80e7882a350206cc0810036026c092813f0aba00ac245852f0102027e20a83931b6a379c0158d8b1a82063c073817511fe026404f88b301b223d209fc52f021e0394550409b824a0e4c040840d1a82118c22b857f0b0e379c0158d8b1b6a063c0ba88ff1166026404d80e71cbe23d2092c01b010200ac1e08125027e14bc2ac82d7077d04fe31d845717ce11f41cf8a48824b02045c58081024a04fc54583be827f02041e0802b024a098c6b182e9077e301c1ec835f08261abc09f42e9805636646c980810afa159c2ac84130d5e365c34d831284c7020460383c10056020409283bf073e0e84187823708fe158c20989cf04c60dac0bd8dc71b46372c6ec819b05260bfc49d894906e20d1a0bdc2e904a21a6c0bd425184a22592174cd1f024636ea131c8eb119e066c0cc8df30d7e1a6c6f8419b9bae374434d8dd482f734940918dc0828700ac47088cf0896027c458831d11a904fe0158d5719fa364c6cc8d6304c6365a07cc0fb01f22442092ceff01c213241df839f14fe)) (q (ReplayFast.packedGroup 6 0x38d430086fb0056027471c402b8722007401586fd1b9a38ec070899d14bd019e1c88393003a38bc03185990002019456782ab00360f0420d82330f823a445b18d83072e18ec0f18e39032e00ac0868dcc80cb0e4400e82fb05fa378c71d801b191d01861478db0808710ec4ca840e80570e4400e827501fa385a00ec067072600743218e46803b16640008063003a08cc033839305fa387200ec077046a018403280670726010c2508e431b6a121c00e8e4500561f0c3dd8771106e03cc3268b5902e61b8c71f808d011617bc0af805307f501de030806500ce0e4c02184a11c86121c00e8e4500c600ac0008599045e1eec74d883703c22d647008e3f0272091c3f24061803601940338393008636d42438063000216646a08061046a08bc3e187c10ee23a4474f8de7191e391c4128e1c80c3019c1c980431b6a12847218d4100ee199c700849d00560cfc43585d1140229ec0304077803601940338393008636d42438063005600042cc87af0f561dc47368e9f045e379c11a823b191e0cfc7004061805617ac0a4806080cb019c1c980430942390c6da82931c39010e03b8067072600ac4368e01003a391470e80431c860a4403281fd00360c5c15882a51b9e24d4070809f0ce205e449e40658726019c70e802b10da38040218e4305220a9448e892f00c6249c1d683a7002a00446a08d1903f208041558e3f15ce0fa40328ce9117101de015801b0c7a2f4a021c02b019d007600d806700560e4c2cc8db5003a010c0718e1d1bce032c33d8e0080870074015899f0c76060c24084990b06010c034c68f0dda1a5a021c0670726060c00e863b0902126424e824914be15642c1802b1b6a267c0af868f0d2e270402185b305820e4c68c802b1b9e048c4bf88e911c223bc2fb8e40808718ec2408183003a126403383930056127412485111bce36d44cf8e431cc60ea470080151a82063c1528076803b18ec0348481003a121c02140698b1a15fc03383931b6a00ac00488d901c2038c22c846707d6373c09a8359037a346409180691b15010e0338393005636d44cf8e4302be0fa468c8e631c020a5c04b81fd06161eb441d864b0d32010a04bc62f0b7d0076243802b133e019c1c98e3f003a0fac68c8097018e05f44308e010dd6080448e40c780ce0e4c0158db5133e010c7214097872616346da8e4305aa010e31d83931c3a1a4c14982ab058201bc6e7401d80ce0e4c71f84870b1a00ac6da899f1c8618ec7318e01052e025c00e81fd06161eb47488e1d08aa1a4a00ec067072600ac7318e0101ee11a400e812101e21dbc3d682c9175a346200ec3930086346410088b5123e007446840978726121c72186690d320b5435b814f02fa0b7c32588d7126a24b448e892b10e2387426e802101f61f6c1448339018d019e03389e5098e196401580d9075a0ea409280f880cf006c1e080d70056025c2c3849d130614c400d8b8b17a61674033827d0bd9019e015801b01b2025c24e83ad074e161c0334097805603642c0809701d2035c0fb81f906a60b0c1c1825c81d3035c01581e901b213240398eff0ace03a44db824881d300ac06c809703d201cc77f8c2f016607da06bc02b01b2035c3af81b880e71324070807281cf04ec09a82dd0219035e0dc809703ee182c307802b093a21b40d18984812f00ac00d8c071716025c1f88b1b0782035c0748acd085a0b5c4c1850b039e1cfc07381190c1615b2074c0d7012e00ac00d8b8b180e0f0406c80e901ea15b4139821d06e6051c2c0825c828f0fc44bc80e681af00ac00d8b8b01b2267c16a80d701f3127407c40e98056006c6038b8b012e0fc44bc899f054a0f0458d80d905aa03a4070811b00e62bec073858081d31e940cd893a81cf006c01583f107ae036424e80670759025e0158e631636006c4cf8c0710da0f5c06c849d0492039c0a38b8b002e025c1e0842707720b5407c856708361d1c0a9800b01c611cc0c78ec7030e0a9c074815902f6376417e8dca82b300ac0d241538056398c00d899f10da0f5c06c849d0492051c5c583c1084e1d1c1048c0b0012016452f8a510b3a27220a3c02b01b2006c73183d710da1274124874714e9025e00d809701b504fe11a833480c300ac03040918942267c0ae83a6811b0054046407782ea0a5c47b4063812205641c98e0102a604fc03b802b0036267c6da8e43052e06ec0e885fb054a24c4497845908ba0ea442183a7117235040a3806311ed07460488393027e006c0ac8e010056267c7218db5052e054c0e841bb812205641c98e01005604fc4cf8e431b6a0a5c0a981bb03a30a9449c41bb812205641c98e01005604fc4cf8e431b6a0a5c03b85fb0bf206ec1528930837702440ac83931c0200ac09f899f1c8636d414b80770be232d42a241598122054c09f80770be200ac1c980171cc621b424e84f31b6a29d46a0824f1b163bf46f3818f02ea241c2fd85f911fe243422c830c8197398c4368271148613cc1fe4091849a02440fb40978b020f02033c99f000e0e8c52f8bd312fa16742f585e70666032a030c061118222cc03388b68123006c1e08091027e0efc1ec85810056054c24e898317a614c47974091849a07ec00d83bf078226dc09f83d9012200ac603815300ee17c44ca8c2f087633f4186897d1636039c6ab84030246358a048c0770be2) (ReplayFast.packedGroup 6 0x354252805d01da132c15d8dc71bc201e46f1803f1a12369414787cd0eea1ddc3b487d30eb62d1c24381a71be101e602e8de10996371c0188de705761a1426184b90cd2168406a84a50286006410c8b1302ee37c41488af5050e0c5c13287d30fb21f443bb87f9106e040c1e282d3040a1edc03c8f49110a04bc35084910c9505de55b85c10b2a0fcc2dd8a7682870e546f080311bce03542528d090792050c3528df0828734242658dc709720354252803107ee07f40a141098002164a076c0011be6376c6f0805d01aa12940768df10296042431e8df50fc237bc6d2831503fa04b2084c0010b3e36942e3873c81db00046f080d5014f18dc2cf85c70211017606a8de100ba37c41488b5d062d017600086c91a12378406a84a50c6e029c2cf8de30b8e12840fd81f91b4a07f414781a51b8e2d4409181770f9a0f0c3ba83ab0e921da400a802301da017469b40d5855605ec3c4800102f612940188de71a1203546f880291bda2d9c1e687fd1ce220d442285c70376064c6f941bb85562d7463940d5806234240bd82ab01aa12e42a785c7165637b40dd8de3002e12845ff83f515b106ee01887651bcd03560bd82ab1bc237cc1588dc701c2131459580d51bc605f600b865c81ab12940188de71bda2d9c3fe8e850282121c06a417b80020aac6f08ddb02f618ec0fc81fd1b4a17d474d894714ad05ee0be8de3055637840bd81bb1bda37cc1588dc70062379c2528ddb1bc237c41488a9d1a120044070800b03f207f400080451be2376c6f082911d0106ee0008ddb1bc205f46f181bb1be612e42618da5155e34dc1bf83e905c906ee0008ddb02fa378c01f817b1be20aac6f082910562371c07084c509762f140fd81f903fa077c74d8a570b8e167c31e813b109a045c6f78b631cbd05ee0be8de31bb60aac6f084a50062379c2508da5051e06ec6f68a9d1a1200441d583c302f60ed20ddc2ab1bc205f46f186370942376c2cf81fb03f2171c10b81a51b8e0ac46f981a794ee0a7c3ef41a58002093426284bb034e030c69b417d9bb605f40d28dec837331cc4ba81de834b00c46f382ab1bc212945b687fd1d3607e40fe85f51b49035631b87a309062c3406a417d9bb60aac6f084a50062379c3648d09014e37c4148817c830f121c1c5417d85562c840bdc7fd1d360bba053c6c91a1212940188de70c6e029c2cf4171878e2db43fe8e8515e636920afc001052236940aec73d160208945a541598792036414a41538002266a092c0010e6611e206cc4911b49029e00085c706d100c600080d91bda00c46f18153077e301c09f83c31bc234246f881591bb607b40fe812502ca37cc31d80cb09a21e046d28dc705560a4c05341258b8e167c31e812482b3342454082010f521d2c41c8c731be613446d28b1f1b8d054e0188de301b237b425284c9098e031c6e38df31be237841588034827f104c4cf82c713ae0f02063c4c7098212dc250836f01de0922018c0d9072a00c406383bf0786378453d8d0913e616142be84f315421a340708dc7027e37c41498a24827f18dc5868c3908f9031e01880d91bda129426484c71b8e37cc6f082b1018e000415886371e1629ec2e38d0905a2166c2c983cf0d321fe41468b1d07350436000837881f718dc070852d0351031e6f8803585523692018cde11bb603646f68c7f021a0efc1e181491be20a4401a8dc7006237cc07d80ca8063000414882b10d362ea457385930fa61f643e8883910ea1a7c3fc88370b5619d425584af0732319c22686bb064200c201acded1bb604340a48df105220f0420d83bf01c2032c4148df30b3a18f434d8df5135203a46848def06ca15dc4f58747018e070423b811f02320aac017803514063694580813f00b1052600086370b3e36940a3c5c70d0d04366f68ddb094a13242638dc71be60ac4086836d1be104366ed8dc7021a3c2a0a1c1771b4901de03b83bc824b17346fa40f78ef603da06ccde101b2376c0928de3002e1a0a092c0d91bb604946e38a7b041e2cac625838d1a120aac1a989e50586369416c82df03d616f44a78637027337c409bc29301f1049600084c908a60ad41c283c10c7618dc6fa841b1be6083c5958c4b183209342de807d0c1637ba06cc0d90002131c6f984c91b8e0ac425281250c6e18f46f88df505222ea43f083170faa37bc0fe8e6d03ee2c241268d6d05fa17344b741258b3e043600085c7056204262c980fd851e369207bc7cd1b49036606c82911716378c07b8df3077e032c1e180fb82121a3207bcb8b1bc60364148826f1a1203dc2ce84531052371c34682b101f3124403740f780020a441e0841b0b3e18f46fa80e91bde2b346b680f71b8e0ac438e40f78e8e2b3418d826f13d6070403940e98002172403e8363101103666f880d91bc629c44e340d9800237c431b8da5051e0e5c6f782210701035e31b854f0c660fdc2c2857d028626ba06ac5310a29033e3ad8dc6819718ec4ee40c784921d7c167409f849e00041ab409d851e148a01dc0d5042200ea04bcd931c96107c71f408d8b1a04da045cca702e101de25b858080cf2084337872680cb159438540638e7e0462015c35502c6225200ec001049e3aba00dc73700030e4400e8e17072200741c98e2f00c600042cc8065159e08cc15587bd0f822034748801b078226dc1df841b00ce)))) (q (q (q (ReplayFast.packedGroup 6 0x44dd415d80021e720acc00115d1054e00082d080fb000403e406d800201b20a7c0011121052e000872882930004392414780023a1a0a1c0010e61050600088088273000442441378002295a098c001108d04be000859a824f000442240038002000a092c0010e590216000808481ff000474940fd894228cc08e83a70aae1f8a06ec3db094203745d18a7d074d03ee25089c714820dbc50a40c7818e04fa07bc191172e2faa079c0010e6903c60008e9881db132407d407780ee0efa06cc3c70371035e264819d01c214b206ac41d15aa21aa067ca750b9e22fa066c38f1cc502a600082fd009e099a04ec411074d02561e380011012295c1c587b1106a121c41e81de80bf00040fb81f9049a0aac03e8b110fc100d600085e0806307f40fb81f9049a0aac26f4029801e086c64b818b187e178c0548282804f009c53d8001013a18ec6f08027006a00c40538dc70052167c6d285c71486017c6f882930e7a0aac3498697175e053c21081bf0685017e00b8413023a267c77286d108be330428a4029806a02740538dc71a1218ec6f080311bce378c1e4802907f2369409180cf027200d404e863b014e371c68480311bce378c1e4802907f2369409180cf1bda37842a785c70002048c1e487590d1627b442287371d26110c256874b0eee1d4c01280ff0406025402f80cc819f0aac3498697028a06fc2e140299a12378c01a809d014e371c6f080270062083c06b8df1005204dc6d240a78c76038451782c103061a5c2cf855b0da6399204ec02714f637846f980270062379c684809d014e371c15884b11b4a1ab43e68ded0eee083c3e98bbd10c1029e0008027002e00c46f38d091bc200d463f8c8301c20e344e38ded001637c41e680450d36369414989ab00061cc44328b4b0a9621544388e91094e0ab41578c730b562d6463382890406111c2478660813b37cc6f18d090062379c1e48de1014e371c158809c814f00046848de10062379c6d280a70c6e18f46f88df5052614042488a30814f038401a8481090a01ac2ae8ec71cc9027625880f701a101be00087f10a0100fe25880d115721f32013cddb007e18ec6f080270d1a0a3c2cf85c700bb00041784027804e378401f863b1bb600d40188de703061204243805d1bda3694147806f1bc6271c24c806909d2160a037c3c705ee0e6a02ec035007e18ec24084870306009c6f08ddb00ba37c4148859f0b8e057c1308152804f37846ed80311bce34240378ded0402009c34680e10bea139c6e340278062379c684806f1bda0f346ed82011bc200fc31d8669006a31fc6418481090e369414785f5013a2a7420287a90f5e1eb409181271bc639c43a587711076271c4fb802701e637c42a58449096a14ac326406f8002376c6f0803f0c7601bc34681470b3d01ee209811d133e18cc2ad835e80df00fc6848de10c76376c01a80311bce12042438da5051e01ec6f189c709320a940538dc7026a01bc1558323037e1a5a053cbc50582035203dc3c9056e1e643fd81fd0ee61494067405d80f6153c3698632807f376c0188de71be6378402e8de3014e37c406c803f1bda03b46e382b109620db2076c0011bb637cc6f0805d1bc6029c6f880d9007e37b434d8011052200d4070800b008a0a945a580e1055604c408f86af166e19c459d871116c62ed206ccddb1bc237cc02e8de3014e37c414880311bce34240768dc701b237b410082c9079a147a076c291056212c45d48a0f062e1f4c010826a81b300046ed8de11be601746f180a71be20a4401a8bc51b4a0354155815c81ab038408d8e6b0275029e01a80311bce271c08e8da501c20f0c1478a0f1b8d01766f98de11bb600c46f3805d1bda0f1c0538df1052206e40fe81f9055636943df8882814f00d40188de70c6e36941478a0f1b8e0384240848707361fec3b987db01e22a7c143405d9bb6378402e86c90556029c6f88da500020a442488b470e7a1f442e3839d106e1b72053c001014d01766f080311bce37cc6ed8d09079205246f88291141e371c0708ddb1bc234240a48df1052200c46f383c9006a017415580d9052200c46f383c9056e0e2c3fd87f70fb620ec32182850c9a1b046fa405d83f2046c0fe812107a9010614780010c6e167c2e382f0806b00c46f384a501aa017401a84cb0972371c0768ded01fa3424007820d04e201046f1812116322db207ec0ed1bda00c46f380350996371c06a84a501f903b6076803500ba00c4107816d152a2cac0a58079002e1f2443040ed806a132c6e380311bce12e402e80d5094a29ec68480ed1bda03f65b380f781ee2002076ca7b041e290c1fb403581aa12946f980ed1be203f46f680351bc103f602e80fd1486378a07ec0ed1be237cc02e80d5094a00c46f380fd02da06146f640fd81da37c425280311bce056468440ed9be6017406a80311bce18dc0768de3002e12845a48a4315b200f46f086b5078603843318dc7051a2752076c05d14f60e5402e86370062379c6f980d5094a342459087fd10023a1474888791bc219dc34c80791bda2c9c0a04079841e16f44c58af080bb035425280311bce376c02e8ded00f237c40768de301fa2a7468480111bc20a1c09287d90c06002a07ec2911bc103b603c8df10062379c02e8ded094a05c203ccde11bb603f4000863701aa251c2c9405d9bb6) (ReplayFast.packedGroup 6 0xf0c20d8c2f00ca10ec4ca818f0a820b2c38a819907ce057c092814901e6051c0a5823f0ff6093474d87c30fb23b043bb839b03ee0f7405084d703fa071c5bc844f039a17d424a8a0a810b003432180cb0016011404280bb1c1637ec6e48d751c22383c77f82fd083619f205dc0cb014a07741df83c1136e0f0c20d899508fe121c12180bb1b05090e1cd87f902ba395436d8d46817738d471c80bb1c7507762648d33102a0aec6e94085810a382c6fd8d751c22027e17e809e810b0214052417387ae34aa042c0cb010a03cc00184a5105218dc17981b91ca1029669e8e2b1c4a172415d408581e61f6443d80851ca61e7c72a4085810a1724381821d1a95021618e8d4c801b0c8c0708f41004e190c00686ff0d46205433d8dc8801b3d0432182a70646038401383a5077e0f044db83c3083630bc21d89950afa029431d80990e260c1c4e6847d13e6051432d86a70cae0afc243800d0482090c19b817300a20f4c0cc815f010a1fec1cd85b4814b002405281dd1af6102433d8d5683bb0f0c02883e7024a03cc3a0824d0f5e10040fb81fd01b60c640ee43a580a2129426383de86473d0401386430196002c02283e3074a0f044db899508fe121c1d283c108360efc1e183e106460f9e71a8e39151e38ea1d2c4c907490f8e06583df094a20a41e089b70c6e265423f848707c202941ef84a5077e0f0c0af80f30ff60e6c70b82f31c6d02967058dfb1c1e0bec0528d7487bf0f7c1f0c40900350f7e0c880f305561f0c0fd824d07ba19cc71543dd8562394c72d82ff10950f662e482e887af36541b082ba87ab2c342e884a30a6e0d1a1e9cd7b03763652052c2b101490b0e4db82c313e504fe31d84c70cb204fc38089b70782167c16f806887a30bfc07f405b80c6016a1e2c301039d0006158800080c713243a38062826b18ec26383bb077e055c347405b80b6038426489b71dfe018c1638c2f0ace04d408c40dd8c6e037406343bd88160e9a1d2c81500350e3e38f859f07b618141de41c1898e0eec31940dd81ba0b1c1d240ef81de031a073c81f025d026632c863b098e0e3c1e040639dfe16b407084c900b60b1c04c806301ce070409d43bb8c76131c2cf83c1136e0b7a1dcc71f10822e2c316839e874b30941c143a3877e0ef425b875e86df07ec0fb82ab03fa0002191c39b02be1fea16fc5650c1a10ea132c0cb01c6131c4db83bf14f60b7c063826507fd0b7e31d859f098e26dc1df879305be1834307868f02ae07da16fc63b098e1c4c21d8995145a0c1a018c13113861a6c37e806d00620c8a161c57d087508f63da80268357004c7a0416d890e1772085c7d90f860bf41188289046a08f2014c029041e2cac1c689e5021607dc18d8bc51dfe03b403986b315f6182c2de410b9656083c0fb835303560b0c16f812d04b900a6085800f0052002a03cc16d00f10c1e31d830684ff12841b7427384e609fa10bc2170d5d00f6070803c873f126451e439d88ca25da150c45b05410d3e2be843c861b13b42c8403b8c6e0c32006c00d007504d61a7813484070144101438381c60e0a1cac79b028509f631b8379105212dc13e439385260742179c29105e50e4653886590d521c7c06e8637182e0e0a199c2b106650e3e4db8279132a0c1c21d404389920f044db8042870b25e451c438394a2142c51f42d7849a3a4454340998992016c163809900e6159c16b438185a6196404886290e3d085e3598c19042e07e21bcc0e306f10dfe147872a86f3142c4ff42d785ae142c4c140ef97162e8c25084c101de10ea048cb8b174613046178b290876116c048871e86ef309407183db17162e8c34184c1147a1d7c00283a70a160f421bacaab028103ae27d80ea86db10ac5d2436b8246008a1b4c62b08310d9628983571cb90d8e147826285330a646288c4d0fb90d7e028802686bb015c759427d898209f21acc4071c490d5e43185390329044e0d9811286a3030c69e43478dae0d4436f4345808e34fa175c3c9000621943fd84a519360ada01ec0110c7a13a455a803d09320baa1a1c06b09010ce66eb86591b990cce14781d086630aac4f74323894a31c46394321809a1d1218ec5cb04390c4e0258d288317172c0c541c186e60702187c15903710c3625b85d8860f130c1a2847c85ef172c178c05100350bbe14881be84cf099c18542eb81c22aca174c2fd055e043216ec2b101fd0b66158810c85ab18a42f44205852e0812169c0dd018d035e31e80d685a3094c5db42cf852203cc17942bb955606e2157ccd1039d029e26580a6855b05043d881391d220bd202ec28f00b90aa617e81ce850f08644c74285849a073a141c0f30fb10a0615881d084fb09241ef807684f3131c3904275852e05ea135c839024d09a615585d684cf1ec40a042658c7616142be8515135d098e079865084c31cec0a040018002222a019c001006509460008aae846f00043ac422180023a0a10ec0011525086e0008a2884230004740420580022a0a101c00114cd0126000804883cb00040f241ff8002194a0f4c0010f95059600081648187000406141d180022d2a0e7c0011cdd06fe00087a6837b00044fc41bb800214a20dcc0010701069600087e0833b000438c419180021f9a0c5c0010be5061600089908307000439e417b800239fa0bbc0010cfd05c6000826882bf)) (q (ReplayFast.packedGroup 6 0xac4047803b1af6024431e803b1b26003402d8d6303da167c06381fd0b8e00046cb4091807635ec0488d630076035c6cd82fd08120384264800d005229ec1df89f30272087c4ce4091807635ec1588643011d00ee048803b00b6026409f8dd681330244006803b00b6190c6ec85cd005207b406680c71ba207f41e181651ba9024601d8643027e0244714800d1cb6013c2e680f3021502463218063056200ec321809101ba02642e68dc31cb2013c1c9409985620212048c03b0c8604fc00680911cb6394c2e481410ea207b4066827103fa37041e18b1f1a49024632188a100760034048802903da03340778e2303fa0f0c0b28e268123190c04882b111420212048c0ef007501b600684c70c7627940e083bb026a1a3c023c1ef16ae1aac151403b801a00a401d40438b9a0aa201dc00d0c86099401d8e5b1c7238a402782fd0b9a32ac0e787d9151900ee01d86430086011c0368e171c4638ac7138dcb0b9a0dbc09884c91dfe0efc0278137049a2b1c3078e6d07863a141178399046a20ca036c00d00da13240708eff077e26dc3a38a7b08360ffc2c2899d09e613ec1558aa1023221440cb80910b9a0212048cd2703fe3532042c10d1cb2060c6e1406d9bb237446ea82fd009e173407a40478086011c031c0991c55011e2f882b1008e129425783bf0786018c02780a102b20a040f48ce31cb2215443e869b09b616ac33a826d0599011e02380638142393a023c2b10142056472c887d14b5010e78585c7006900ee006803b099229ec023403b8c8600ec334800d14f6011c25280431ba637640cd806c808f0b0c1e04043801a010c01381ab008e38947118e271c561a6c03640479142011a01dc643001a18dc53d859f0b8e00ec25280631ba6376404f8dca80c7010c01381ab008e229c00d4047856204bc00d877d008e040c698812319e5010e02680d31c2e38940e28e2a80770f044f989b7132a00ea006c00d0086016c32c864301220c6c1bb83808087010c0068063027e3662031c043001a031c6cb805b1ac6364c0318d95080e366c16c8d7a80c7010c006805b1ac6190c6cd805f0b9207f40008d7a8087010c031800d027e383a031c043001a190c02d8e111bf60b646e44043808600341d78643027e0b1c03187d707b602445c58d250b5a12944cc8dc106ee086c0134063801a04fc72d8e29018e02a472b40438cd2003402180e301c229c4013804d00c603b420381290136013404281731c550216026808503323762076ce251b7a0ccc6e940638086038c0c58026808719a4006804300c6190c1ed809101ba16b41dc838f17160e4400284b7098211d4236862d0386092429e83a680c7010c076864300c503c617e85cd01e1018e334800d00c622a4094856d049a06442e683510333173402782a8832338ac0c2cd4d04a2370a076c0ed001a38947258643009e395406385cd05fa03d472840ed8086003432180ed0b9222a402f81fd013e088469e40ed830a22a411d8d4c8087009c02180270cd2003407686431c56395415382fb00c603742b18dd91cb20b1c1c081990d5e393c34d8a9a81db009c32181bb1c55010e02685cd0035003600680431af6013c07640f5850a0dba076ce1700cb101c4578e2a8087010c6ba80f501ae03b4204806481eb00340218a051b32358c1588407011f04346cd4043808603d46e48dfd09920efc06b80ed07863844706808f1b5103d607a814d809e049207ac00d0086013c0a680d701e905362038dd881eb0b3c6ec80ed1cb1010e0068043029a279407a81c71c1e028470840f581ea279417e804f014203cc53086cc81eb279400280e301ea064472d8c8f0a26397426081c30a7221dc1f241918562013c0e88291080e06420a6c043001a05340e38e1101c6032c0508e0e838f37f431e85d30a2639742c584871c1e013c0ac81e90ff60bb41cd86df078614dc1d1414d8086038c006814d0196038c0058f41008a028405d8d4a829b038c065814d1cb60ac47a08d4d135a064655d8e58829b05347a08d4b02ee0a4443b8e56829b323c252851301c60ac42e9863d0016011407981e910f60bb40ea4043801a009c021804d080e384417f80f3029a1f64707828b098e18ec155825e80870034013804d03220bfc07987d905160aac02184c70c76097a0c8c04d001a101c0428a051cb5010e02680f30f5e0aac15881f903fa17d46e0400d801a35ec006830f1c4900360e38d95038e382c0e3800d000e06440218dd2832300344f281c71ca606440508e548323279472982b1000e18f441484a50982013c0c88281004e0a4428987b31ca1071e1878d75061e071a0e6c28f1aad071e1b0805d1aad00762e5801c831f01746e041738b9a0f120a6c04d05fe07a20a4c2891d2204e20a2c5cd06e904962e682e88177173411d872f05561d32050c2fd009e07a204cc5cd0069021607987d90502321c14782ff1b8501961568d9680c3205400ec05d1b450036006808501c6009c19080611c1637ec17d801d1ae9018604280e301c2158c32182a7004e003403284c70c7602643898793077e26dc2cf8385028a0d3c61783c3132a0b7c4f98069031e106423e86570cb6121c2f7814d046a322c0fe858900c2385a032c0e3004e038405280650d46205433d406582e602940718027064203842b182a7074a0f7c1df83c1136e) (ReplayFast.packedGroup 6 0x50c3bd89b50f86048c0038005004a093411982ed05fa384431e85131cba17440b7820700fd009620d8a970172065c05f810107620092017c5cb0146342c0a087db005e35d404f806c805f038475987231c1a11ac0178026814703842e580a5015235d4055800b049e013c2e580a31a72015401382fb159e122419881e281470304051814a8157005469c80ab1b5102a60708eb7015102ae02580e1136a22043e187d9094a02844e38e111c1a323c1a48026814b172c1d7841b083e35d40528efd00f902960708eb71a72012c0028da9028e1e34055824d0406029401382fd015e144c70840ab8096205c05e8027032e0bec0ba8150814b02ac08880a4815f037c1ab81b300ae05a40ca83a70b0e13d408940ab802a073c0258d388153087469c40a586be073a050c2fd04660b5c0a1409980a20a0c1a44089883e013c4d5408589fe2902039c41f009a26aa036c03d1c2101ae1e6886480d308ec6044047849e030a01cc23b046100be1a48da8803b173472c400d851e0522000c001003a009a000c02f001a132400086c701d60efa00ec02f001a038409e801d008e005c01c806b0015011e0178047003b00bc3218001001a03842648acd003a271c5c580691c5637ec7138e251c4634446d685c90402099a034c13d00720034070800100d6002c0cb84c9138e3adc3218acd07820efc163858101660e844508051010607ec4c182ff055613fc0aa401d8002003407080cb0c8600bc03484c9159a007477f841b00da38ac7148dfb1c4e389437480e880db01a43218001001a132456688a1178a0ad4070813b14e6021200ec02f003901ae0068001015e3bfa01cc00d01c2132408c8e6b00e500be00684c9077e0f0407080010072002c5a9802f03ee02cc08c4039801a13241df83c101c2000405780b1023200e40fb40698c86003407084c9000218dc0d48481186a39940d9806a808f003426480010782007415a8c4b016601ca00ec00d01c2132400083c1077e27cc217858518a613ec3638aa0801b000400e84c70c7613343c989e5159a0efc0528717001a01a427c804680d3000400e84c7014a18ec56683bf0f261c5c27c89e51dfa09e416980a113e50036000801d098e0efc26687930c762b3405287170f7213e44f28efd004e032c33480a9001a01a46e583390d4637541a4835f0ec501a600e80010f26131c31d8acd014a1c5c26683bf09f2279477e80cb0f72167c054800d0d5609bc32c8157004e171c004806900a202247138dfb1c2e34440368dac8113014404182ff0add020e7088e5901063532034c41700d1011e0068157008d01a60e5809903ee09040558088801b01a400686b6815318ec353849f0dea11f43328a7d053e26c41ce85ee814b05fc00e40a180021e4c25e85810c76167c4f28efd098e0efc56681cb141229ec1c280a106f6174438b8b250d6e1a5c37b849f140e199453e89b10bdd0286525821503f102762d985ee813706340b7409984a609cc0fb40938c8e0502048c8a100fb0d7c00d405b8b9a38aa01dc5cd1cb500c60718c8f0a26126c72e401d800200c41b6803b00b6007201dc00108622d8c203825b149e056a00ec01d1c4a00ec03bc643114100ee00e803100020db4163803b01c60e0c4548efd0c7a005c6a38e551c16017e02580ba8077031c0138e4b1ca6394417d805101e900c600080310c320074712801d1ba600c418d801d0076085c143805f0c8638d403b82b11ca501de6908e511caa1ce43ec8cab0096351c6de81ab0a4e03e202fce351ca621fc013403b8062007471a8e5301420ac458680271caa01443b187388063000418f801d1c4a000418f801d1ca60074000831f1ba600740188001063e190c45082b1014a043471e403180020c7c00e8dd300020c7c00e8e5300020c7c00e864311420ac401d810d1bed0076000801d06da00c402dc3db171601dc1cf809c8063024400e80c700020db416382f70be2009c071838311523bf4235859d002e15b41b3825317e2092c4c28ad10bd100760188dcb0062024417b801d0be2205401381ab1bb234cc17e804b011d007600e80318122026402d809b0062028402f81ab041e2cac6258371049a07ac11a82611d1234f202fc09b00be38a2036c4910409017e04c80310142026c04881b90f6238ac02f81fd1bf6389c1858dac8063026c0488099006206ac70b8e2b1a7a024c0f24031813638a404d80910132016c70b800100da15b41b3824d04a6095c12082c51c561bf402f81b900fa04e409381fd0ea21ec420d8879107220341e085ff094a06941598e231a2237ec018861f0ea62c5c0ef8239053101b62f887b500d90286071827d0001026e048809900b6026c0d580a11cb60ba40258d4a8143016c15880a1014b0ac405280848143043471d409b8122026404d809100b6063c707409b80b6028404d80a585620424146812f0ff20004071863706f220a403b84a50786054c3f6839a81430ac408681091bfe0a3c6d9409b8562043470882ad1cb1026617b8026803b00746e4409185ee18f40008091058e0db41c1802681230bdc0138e5d191e12dc289863d0be20f52047c2af01fd01b60528dfa80b717c4450403b85f60b72014c6fd0aa900361b9870e800300ec0008d990c8601b401d80011b3209940064001800200a40064001807635ec048805b1ac6))) (q (q (ReplayFast.packedGroup 6 0x364417e85cd001a355203ac0ed04763ab2034c0db066901863218001115a00d202ec5cd087d00e63af84ce805f00543a74025802a1972004c02902fe00bc01280e3007234f41af803901c200a431d859f1b9622942e380e30012072c0a5874b004e36b41e2824d03ee0c4452281fd017e0dac688402f80522814014863b004a167c2e38039005e229404983010dcd009602e8029007200bc06380251c560c040498d3d1d6e0182012c039018e00bc01480691b96009c01280619c2e031c31d8061136a0bac3d78d111cfa34f404380c280c3012c03a402580ae3adc1ae8d3d1a2236b411d804b0246050c13a80c3037a1dec713824d0e96009444d89c6807300a40bf80290c7600e42cf85c701c60d7c2ba4039807201765028028807301f4030803911420bf40498e7d00ba34c203ec0611cfa22840774069814e00b477e4061807200a445080610c7601746d880851a0d0186014803900c201f417e88a11d6e0374147828900d21f643e88e9119e61dc474d80d30eb60ab4243808f1a9101f6450863b1a4e01f40428e3a80fb3adc0c84061807200a403080a701523bf201cc029140a00ba014c6430052038c01c805b00f900e6014803901062d8c5848abb055607f418a883f0179020e0718090807300a407080011c1e02ac6e48abb056200e2014c0291bf6020c584805b03fa088403ac0751a79020e0148dfb1c4a38ac2e481b90e76040403ac0011c3a39f475b8d111b5a385c042806f0c6e389a014c0010052096c5b18b09157603dc15581fd007201d404188ad003a0a442e68a891cb603647274083862a04241488dbe80eb00a45b18abb05562c240fe80391d6e02d401380750456007203ac3d1010500e67068e110b9a060c6d44029800202ac45082ad1142027400080ab005239f401c8637021500e60a087db000200e417e81811b62341c0428db4807300047238e3b010a349a014c8a1000202ac04e80d7024e21d4097880302821cec03a8039005202540768d331a8e35040518d4a812b396c7238e4f1446376203ace5901da352201cc8a1000202ac04e81410fb61cec31b8075004e0bec2b882890072076469f8d45012a350203ac8a102622b240a0873b00ea13fc06582fd01da1b2c6a386fd1a95032e72a8d4d0196370a06bc8a1000202ac08588a1000202ac06b812700ba018443a8dc31b8236d40518dbc805338ec71c8e2f1c6a00a46e640d785a222845e28a1704821bdc06b80f51cfa014c31b81b300ea06240888343064a1e8206bc8a1000202ac06b84ff00ea03d206bc0eb028a0bf46a3814f1a95027600080ab013a22841488eb7026e3a6c02e81e1047634c204ec001015602747288e590b923adc6a4800101ae02aa04eceb7000218dc52084a1138e13fc2ab809d09a613bc331865f051a1b8c450819105fa140a04eca41138e155c25087230976027407d827f0366092451b83bc813b1284391865d0c6e0b445e28a1704821bdc332865f06560c94196811101fa0e8404e41118366059a063c5cb018d04360cf82e4821701746df409b8a1a0c0c04d41038b9638d205aceb706ba02d2080cd3d047608844f38e8881eb06740134087849a021a059c0b31c0503be10e8d4c81db0bf401c40eb9142353415d8e54816b096c07581b3016903ae0fd830506aa02d602b8a97016a1fd40fb40e983960b443e28a77048101a6025806881bb370c69880d785fa024e025809281a70b244278142819b0f3452940cb851e06fa01cc04b0071024e11d8092818f173471640bd821203fc17e837e817710742f540b38be20004055404981c20122058c0110cb902be0008e00815700bc70040a389621c0a017c02f0156382c6fd817f0d8a028c02882fb1c1e172c15884b10bf902ae01788ab05e2028e0718026811f1f140d3402f805e382a044c3c700fd02161e4807f824e39c41da8c9f071500b626582c10a4a00b4054407590b2218c1938a1d061100be01780751b9201fc6ba8dfb083e021203fc6431bf601fc6858e7d1a72012c4da879080ff0f2470885cb00fe12942588e0f0c76061c240407f87920ed43fe88010e923a446d480a30e7100a6258802880eb37ec03a8d75049e107c2e5820300fd01d66fd80751cfa34e402585cb0112009c17d808e811301d473e8d3900960d941ec8e10805b00b408d4075805e342c1e48075011235d203ac02f1a160f246fd80ab00a601240058e0f00ea02bc6478e5d094a121c14a40759bf6172c70882fd0dfa02bc03a84ff0d96223444b8e710fb62c84036828a80eb06cc029885910c60c9c03a8309069a02d2055c0ab015f0e1c01340ab9a163bf40548e0f01560d9470840ab8792172c17e8a530716053c252816c814302841db40a98c76132c36c402f805e37f2052c3c90111028e1558b5d163d00a617e80288143200c0ae406d855626f2017c02f1c15012631d82c1099628aa017cdfb005e012403640858ec201fe013804f013e268c440406d80da009c1af8da9028626ac4408e91078612941a4811d1c1901b62e580e3115234e402589b511021f0c25280a1191e3842024c5cb083e35d40248d0b08d606ec01340499b92012477e802706be0bec4da82030fb209346438e0f02fe2a1c7084049800e005469c8da9009626d43ec806d004e0bec1a48049010a3832036c0151a7236a40de874b0096) (ReplayFast.packedGroup 6 0x22b41e4802310ca12c401cca050075008e00c882a803b190c00c803d114222b402d8a051576002401d80d7003a034c077882a8033173400c802700ee008c203805b1b86026400e4023957601da010c0d90051007e15c80da803300f400c801f009200a200fc0f501be008c02a801f048e107415e81b5022e048450b81f903fa008200fc0f5007a006400f803904122c3419e403981be090415e81b51965007e00f80df0b8e0df404386f30bd217b4230803880ab007c07a80df0b8e27ac59e841d0482021c37985e90bda18ac01ccb45002e004c20c4023803e037c00588a113d603d459e8241083a00f42e380171512008c192832903d617a42f682d503fa187420080d3079e026c5c04023914203d44f5841d167a09040118013002e007c06f803d0032171c0b381b7007202ec50686171eba01241ad4039803e037c45080f513d6107459e82410046004c03f807d02de005c2e3859f0c3a18ac31480d315fa32b40f581fd000201c445640238026005c2e38b41031a17a41b485ec803f015402b8045000a03d406f803d0032171c1c6801f03fa082401182ab05820af40f980dd155a167c0f88cad051a0a74197832d064a17a430e8ac30c5601ac060841100720314321811902f206dc04a40c1880200f400c8a5d13e600f40608e3f0426074470c40c180e239140a181d11076387c6d588871c2901c601e83cd0006033a035c055022a05ac29783890831008e00f8209000a0e3402a8057008a03d406f803d0032171c0118a13022e12940b181b702c206d420e8aad03e20cbc2f685e9158618ac0fd86090542041c0698071049210445fa806b115901c64ce84eb0fd1008e00f8055000a03d406f803d0032171c09d84f709e2047c0da8070804300f401083610182008c3a581c8803f001400f40f584162f0a078c2e305ce07ba077c3cd0d0103b60008d4281d727ac5568b3d134207e2046c4971916023413d407380e60a8a04fc59f0c72027a06ec1db01b70af420e403d81b200f453d8028813f167c1078635025a2ecc04f403d90ba101c01e40d98b8e064a06bc20f10c20e5c0e9812d1766193c4e540d38b9a393a019c03316de0592067c8550b5d032e0278d8a818f08746964035806a362a041c261045d01ee03d84c3010502f632e8bff0942068c071840d017a0eaa034c0130192091c06784151086174403440c593c204ec27b83ac817f012c6a0406187920182050c5cd014102f605983fc804b013c01240b5879a0592059c57d09da145420940a9809634fa051c07d003502860a1814705fa223a04fc899139604b204ec04f1ac5026e3c387f2812b185430d8461086d024613585ae811f367c17e8d7c807330943c58038810f0dec04d4083802a0432018c005006101fe06f8110805b0384016407d809e214a039c0c500190026004800c805300a4006406583ae0032031c63b00020e5c05940618b9a01fa026c0011b9d00f62e58d20801b00346fd803d001a35d201ec00d0c8600f2023c4b110b6321a020c7fb100a12fa01ec14d1c2100862e58d46801b00346bd8021001a190c01e87b51b360514695403d881203d2006c021008e00343da8643008100360238021001a00f40268064801b00f4023800d00420ebc0268bbf004e018410c86c916260d4c12e82770b7e0f0c0398e2480c326ac1e38e22807b011c01e8e16808f011c55d80630019011e006803d0042013c023864311421d9a023c047136a040c097404d809a08f44534047809a08f41a2403d807a35ec01e802100c21ed402384070083016c0204047808e3892030c03d001a009c030840700b62a92030c027007a003444e8aa4807b020c01e8021157601f43da8d2b1b2e0a4403086431b3501f601e80831576101c204807c810700f4010808301c61ed40588d2b1b2a0bbc6cb4083807a365401381b905f61f6c041407d855a06746b8403d801a00f455d8063880e013c4da801b0f5e1f6417a801c807b0034010807d01c63acc02289b510de04bc0718eb3008a02c42e388a11d92323c2898e5d0c7a00f40318869068e121c14783330dc619346ea407d804e057c0a088a1161a05c40c58e5080c7323c252808f1b7900960288312804300840128d7a808304c47368100804b00843218062804301f401080411aad008603e8021001a013c01280e3161a013c31b8091013e021a012c63701c612840128a411cba13fc0c285cd05fa0e52043c637010e0bac55d8e34812338ec1758d2680fb01f46cb864301e2366a047c41f014101f6006804f02b226d43fd87d900fa00840068d23011e38dc15b84871cba007400d408f8042038c04788a91a91023e1288dbe80fb0a4403e8e9480eb352c6a381b11a9901862e680748043009c0308d7b004201840068b0d0b8a2aec0638a3a804301846bd8061001a1714688802106b2016c51d40478b96011c69e4021801a17143d7804d075e17c420f807308720ecc1528e270786388c6d68297061607f401085c11382278a030c02700c20d7c0a18e9105f6020e0e6828880c3003401380830b8a062c5868abb00c23952043cabb1a41020e00680270b8a05c4041801d1475020e0b8818b0c7a0e5c728407d82f6088c00d40618b9a04ba006c00d1bf60034030814d1ae9018600686431c210036000800d0c8638842e680351af10036000864300c2)) (q (ReplayFast.packedGroup 6 0x41b180191a5d009601780070e4618dc250800117fe263443683a7002a13fc2ab80090052003402b80e906f20c3438d80b9049a096c0558067017e0bf4012805b0f81019e0348d3a80af00bc25083a709da26342ab80070d7214540338531112500de0398028805f128431b8bd3082614bc00386b9138e29a4071811d00021454059855d005e01cc310800c805f271c0718071004e00040558413000e1ae4250863717a614bc28a855d09fe29a408e8723005e0d7c006800914d602dc211803700ae36ac0408d3a80e3271c071811d000e1ae4250863717a6104c29780b3000201ca033c0070d721284000898d154625ea003cb0d000e05f400080091c8d001e58684a10002001c07180e517fe019c0398009004e36e47038e21051e01c2039c45f148629ec1fe4067894203940718b0d00cd01c632a802f01d9006600c809280df006404240698032030a02dc0190f35016600c867a80af00642b740438032042201ec0190e5d00d600c8e7880670064116402b803203fa012c0190465007600c806e80370d7c0104005809e0082001c01b000a365c006801d071a000a00ec00d0c86004c03e83e0803700146cb800d001e0834056829b019208d404680dd03ea093402b4005801a18fc002820d15ae2dac0648072800b190c002801b1a02341467c82fd03721f6c144829319e9006e01e86430c7e006c002800d004a0384019801700d2002c03e8059006a226c0068069002e03840058059003a076c00f8691067e07c41048ac3018a1fbc08c859d0056121201ac019000a00f4006806901c2012400d83af012e2efc1e680cd094a0074155801f0d2207f40b281831ab5007600b811f023606d407880c5003900ce00c801b007a016c097880313ee00940068049075e001404b80a3019207f401a40258032006c01e800d0066016c097880313ee0ed42528d63003200f40978803003603440938839075e00140068097177e366431d80251952032414681fd04d2042201ec019001a083c01e401b8002006a01ac01902ca3662019c0690032028a00dc019006900160008d8b140a0064019800d000a083c0fe8a7b0b9e006c6ce8d03079a010a00dc0191576190c0068005041e365c019820b03fa29ec2e7801b19fe059403a83c305f2187467d80d50c2a185c00b83a915b21c2422b810e8037006400d8abb1b2e00140fe80b5001a32a4002820f00e1006e00c8abb0c860034002820f1b2e07f453d85cf051a0b8456a861d00ea33fc6ac806f1b0a35f4034807d003501d600c826b19dd01c600c80c6808725b420d8af700e100ce2e7859f0c6e00342e7800504160964019820f14f600040fe8a05003210744358d970272049c09b883b10723a14021807519de059434d861d017617a420086e30c921de41498d530d163552019c019001a00141058259083a2ab4126820f03fa00043218a7b0b9e0a340f3832f053a17a46cb861d140a00cc093813710723a140218cef00eb363467f8d850a023562021cd8f1ab636744418d86806700646cb806900fa01d40198da1008635fa03acd8d19fe35f400dc14b04c620e404783cd0b5d001600681ed03f2006400680770192190c2e781f704aa01fc00280070b3e01d41bd8245025607ac42b8ad5195a1534315801b15fa05ba03ac00d01d60c2403a808b165a15ec2ae89de80ff2d5c0ed824080ef09640fb40758032006a038c019012101ae1058cbd03d5015e03e801901050106025802080770064097402580fa26d2001c02501c605f431b8001072e00ec0228cfd1b16052c73880030002190c02d89f7012e2efc02080a11b1100ee78f80258c8600040128007071a00ec02b84a117fe2b6422f83fd00cf16140594057804a001c321800100ae36446bc806b1ad5015e00c8001004a001c1c6803b07f2190c0708b49026618dc02b8067184e30ac6b98d691a9e357c67b8d6f18ba1a2c4f680e7046e048c25284a9095a121c2468443027211f42bc84ff068219bc3cd81af13a5019e0008643004a0384003838d00762d24099805707f20a9c033806b80a20282033cd891aba34146b282f902460bec4f4405b87920f346c2405787f21e0c6a88d6119f2316c0918d81054e0c044f4403b804a001c5a480e1015a0834064808c804b0064321803b1b02359c02b838d1896004c12680250789015e0008d7902fa35dc31b80231af900ee0be8637000200ec6b48d6b00ae008c6b740578032190c6b9838d1896004c12680250551012653d804880ab00642ba403d8192028a01dc051004100e600c89ec8037009400d402380320222010c01b0033000400c80270c862284456805b0046015417d8047007100760f781f1048a2ab200cc01d004200ec00c803d1302032c1138229044a02fc5b1825b048e32a44fa834b15c100660108019013a012c1138229044a1ffc5b18b0904b634cc59e82db048e0c0c570403d807a00ec00e85cb009e012c35c8021003205fc03a88691b3232a45b18b0d06e100f601d801d027a00f402b83cd079601ac15884b10b96013c1148c87034215543e985510eee1094033810480d700842e3889d013e388a02bc03b003a03444008e910452321c203889c80770074456805b0046015401d8229008d0156010803d07860f241e68a8901a6083c0e9403b80762814450401d807a00743218a891142) (ReplayFast.packedGroup 5 0x600040028029001a003c70e4005804200140018001009e012c0128d3a800b000c32180011c8e00bc00181ab0021000e0038009001600140018049006d002e00a800900320bf40108045009e0144025800b0006004c00d80171a89006e0078039005601b40134019801e006400987c7003500663218018801b007c0064015802a18dc0048a7b000e007200ac009005a005453d8397004500560048a7b1a2200b400480a50006012400a401d803a389a016c0071c2d009602480028023013401040078022075c003800100ca00a4004803b003e003c37581771a75004601280110011009600880ae803f00b477e80a6803300840258d4c802f00240078b2b0556083c00f802503d5003e0188009001e0124001804f00a9003e00b804b001e005e02a8030801f011400580310012005c05480310012003c019803505fa33cc01880410792011c6a28d4b0c76006201acd4d1a8a18f400c40338062002400b800f0082000459582ab006633cc1e48d4d1a620d7c01f8c8f1a961a1403c4033806200246258b2b0556093400782fd0e721f547368033046a01ac6678cf30c760162018c0310042000405f8049019500c60578031051e00046da403180ae00040188abb006a0a243ed8e2f1522390201ac03500020bf47234035961a00c602b8065000200d4025823b035a195402f803d05da0aac57a8de91c9200c477e40358002390c02b80650082016c15581f903f607f4126805d00a6010c00581df0f5e1eac3d687711cda3a4401a8e9505da0bf40308031004d01860008d1d06761d746dc405d800201940ef87ab0f5a39b474880351d2a34d417682fd1dfa00c46a1405b80ca000402d8043062e07f40fb8643049a350c05f805c80b72de43ed805700ca0104000831703fa2c2402d8d151522346a02dc0011c5e03e46da405780ca00ec026805703fa07e415581d103ae001c00086ea80af001c0eb80010dd6019401d8211009b000405f4041808202740104041809a002402480411a65008e02b8d12803b344470b801d1b59006600c802280b300640304057803201ba024c0191889010e00c8e7c801b0124006403b80323ada005c019001500de0548020806b0bec01a402f86be0492012c28d00850066071801a802b00ec3a180f28023005c01080451e3e0d7a003c001094200bc0128015000e00040048e1c800f009401784a10002001c00880b10756038c2768019004e00246da80591c01006600880730755001e012802f09420004003801595b213b40394007804a001c35c84a10002006400a840d017a0eac0cf807b006d00660038001001200a405f82fd00c6))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok31423 : (runProg 6 (evenMask 217) (s31423,get4 s31423 0) p31423).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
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
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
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
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z580 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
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
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1052 := (m.upC 20 0 [21, 4, 52] (by decide))
  have Z1058 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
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
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2155 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2199 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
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
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2699 := (m.upC 52 0 [48, 60, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3107 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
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
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3850 := (m.bitC 58 0 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4051 := (m.poolC true [11, 13] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4059 := (m.poolC true [11, 19] [32] 0 0 (by decide))
  have Z4063 := (m.poolC true [11, 21] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4071 := (m.poolC true [11, 25] [32] 0 0 (by decide))
  have Z4075 := (m.poolC true [11, 26] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 35] [32] 0 0 (by decide))
  have Z4087 := (m.poolC true [11, 37] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4095 := (m.poolC true [11, 41] [32] 0 0 (by decide))
  have Z4099 := (m.poolC true [11, 42] [32] 0 0 (by decide))
  have Z4103 := (m.poolC true [11, 44] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4115 := (m.poolC true [11, 61] [32] 0 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4123 := (m.poolC true [13, 14] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4135 := (m.poolC true [13, 22] [32] 0 0 (by decide))
  have Z4139 := (m.poolC true [13, 25] [32] 0 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 35] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4159 := (m.poolC true [13, 38] [32] 0 0 (by decide))
  have Z4163 := (m.poolC true [13, 41] [32] 0 0 (by decide))
  have Z4167 := (m.poolC true [13, 42] [32] 0 0 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4203 := (m.poolC true [14, 25] [32] 0 0 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4371 := (m.poolC true [22, 25] [32] 0 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4423 := (m.poolC true [25, 26] [32] 0 0 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4435 := (m.poolC true [25, 37] [32] 0 0 (by decide))
  have Z4439 := (m.poolC true [25, 38] [32] 0 0 (by decide))
  have Z4443 := (m.poolC true [25, 41] [32] 0 0 (by decide))
  have Z4447 := (m.poolC true [25, 42] [32] 0 0 (by decide))
  have Z4451 := (m.poolC true [25, 44] [32] 0 0 (by decide))
  have Z4455 := (m.poolC true [25, 55] [32] 0 0 (by decide))
  have Z4459 := (m.poolC true [25, 59] [32] 0 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4503 := (m.poolC true [26, 59] [32] 0 0 (by decide))
  have Z4511 := (m.poolC true [26, 62] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4555 := (m.poolC true [35, 37] [32] 0 0 (by decide))
  have Z4571 := (m.poolC true [35, 44] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4663 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4671 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4683 := (m.poolC true [42, 59] [32] 0 0 (by decide))
  have Z4699 := (m.poolC true [44, 59] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4723 := (m.poolC true [59, 61] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 42] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 42] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5092 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 38, 42] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 42] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5875 := (m.poolC false [3] [15, 63] 1 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5943 := (m.poolC false [57] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6111 := (m.poolC false [6, 12] [63] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6189 := (m.poolC false [9, 24] [15] 0 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6191 := (m.poolC false [9, 24] [63] 0 0 (by decide))
  have Z6192 := (m.poolC false [9, 24] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6240 := (m.poolC false [10, 17] [63] 0 1 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6308 := (m.poolC false [12, 24] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6319 := (m.poolC false [12, 36] [63] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 36] [15] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 36] [63] 0 1 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6537 := (m.poolC false [33, 36] [15] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6539 := (m.poolC false [33, 36] [63] 0 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6571 := (m.poolC false [34, 36] [63] 0 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6618 := (m.poolC false [36, 57] [15] 1 0 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6625 := (m.poolC false [36, 60] [15] 0 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 60] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h21 h37 h50 h51 h57 h67 h74 h83 h85 h89 h101 h105 h114 h115 h118
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u37 := negOk (f:=f) (i:=37) (fun eq => h37 ((cell (p:=z) (x:=36) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := negOk (f:=f) (i:=101) (fun eq => h101 ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u19 := (R u83 Z936 83)
  have u32 := Z1625
  have u96 := Z1626
  have u41 := (R u105 Z2083 105)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have u97 := (R u113 (R u105 (R u65 Z1705 65) 105) 113)
  have good : Claims4 f s31423 := ⟨⟨⟨⟨⟨⟨(R u1 Z14 1),Z3647,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1005,Z5063,Z1005,Z1005⟩,⟨Z1924,Z6022,Z1924,Z1924⟩,⟨(R Z2813 u51 51),(R (R Z7531 u37 37) u101 101),(R Z2813 u51 51),(R Z2813 u51 51)⟩⟩,⟨⟨Z291,Z3860,Z291,Z291⟩,⟨(R u96 Z1245 96),Z5241,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u105 (R Z2133 u97 97) 105),(R (R Z6318 u37 37) u101 101),(R u105 (R Z2133 u97 97) 105),(R u105 (R Z2133 u97 97) 105)⟩,Z3031⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4163,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u21 Z1486 21),Z5531,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨Z2305,Z6744,Z2305,Z2305⟩,Z3234⟩,⟨⟨Z693,Z4758,Z693,Z693⟩,⟨(R u96 Z1651 96),Z5750,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2475 112),(R Z7127 u89 89),(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3432⟩⟩,⟨⟨⟨Z161,Z3688,Z161,Z161⟩,⟨(R u21 Z1050 21),Z5097,(R u21 Z1050 21),(R u21 Z1050 21)⟩,⟨Z1997,Z6098,Z1997,Z1997⟩,⟨(R Z2861 u54 54),(R Z7704 u89 89),(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨(R Z322 u3 3),Z3877,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨(R Z1355 u89 89),Z5269,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u105 Z2170 105),Z6396,(R u105 Z2170 105),(R u105 Z2170 105)⟩,Z3077⟩,⟨⟨Z565,Z4299,Z565,Z565⟩,⟨(R u32 Z1534 32),Z5580,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨(R u48 Z2359 48),(R (R Z6859 u37 37) u101 101),(R u48 Z2359 48),(R u48 Z2359 48)⟩,(R u112 (R u96 Z3309 96) 112)⟩,⟨⟨Z739,Z4839,Z739,Z739⟩,⟨Z1751,Z5815,Z1751,Z1751⟩,⟨Z2628,Z7172,Z2628,Z2628⟩,Z3464⟩⟩,⟨⟨⟨(R Z191 u67 67),Z3764,(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u118 Z1134 118),Z5139,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2030,Z6162,Z2030,Z2030⟩,⟨Z2958,(R (R Z7772 u37 37) u101 101),Z2958,Z2958⟩⟩,⟨⟨Z354,Z4015,Z354,Z354⟩,⟨(R u83 Z1406 83),Z5363,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨(R u105 Z2226 105),Z6560,(R u105 Z2226 105),(R u105 Z2226 105)⟩,Z3114⟩,⟨⟨Z621,Z4511,Z621,Z621⟩,⟨(R u32 Z1578 32),Z5661,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2401,(R (R Z7001 u37 37) u101 101),Z2401,Z2401⟩,Z3335⟩,⟨⟨Z774,Z4900,Z774,Z774⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),Z5867,(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2678 u114 114) u115 115),(R (R (R Z7270 u37 37) u74 74) u101 101),(R (R Z2678 u114 114) u115 115),(R (R Z2678 u114 114) u115 115)⟩,Z3522⟩⟩,⟨⟨⟨Z261,Z3828,Z261,Z261⟩,⟨(R u32 Z1209 32),Z5183,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u112 Z2070 112),(R Z6228 u74 74),(R u112 Z2070 112),(R u112 Z2070 112)⟩,(R Z2994 u114 114)⟩,⟨⟨(R u105 (R u65 Z447 65) 105),Z4091,(R u105 (R u65 Z447 65) 105),(R u105 (R u65 Z447 65) 105)⟩,⟨(R u96 Z1450 96),Z5420,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2255 48),(R (R Z6624 u37 37) u101 101),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3157⟩,⟨⟨Z658,Z4663,Z658,Z658⟩,⟨(R u32 Z1628 32),Z5715,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨(R u112 Z2433 112),(R Z7057 u89 89),(R u112 Z2433 112),(R u112 Z2433 112)⟩,Z3394⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4981,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1851,(R Z5962 u74 74),Z1851,Z1851⟩,⟨(R u118 Z2775 118),(R (R (R Z7436 u37 37) u89 89) u101 101),(R u118 Z2775 118),(R u118 Z2775 118)⟩,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3656,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u83 Z1016 83),Z5067,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨(R Z1950 u54 54),(R Z6036 u74 74),(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨Z2822,(R (R Z7540 u37 37) u101 101),Z2822,Z2822⟩⟩,⟨⟨Z296,Z3864,Z296,Z296⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z5252,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2150,Z6336,Z2150,Z2150⟩,Z3038⟩,⟨⟨Z541,Z4179,Z541,Z541⟩,⟨(R (R Z1514 u85 85) u89 89),Z5541,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R u105 Z2327 105),(R (R Z6785 u37 37) u101 101),(R u105 Z2327 105),(R u105 Z2327 105)⟩,Z3257⟩,⟨⟨Z705,Z4769,Z705,Z705⟩,⟨(R u96 Z1655 96),Z5764,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2479 112),Z7136,(R u112 Z2479 112),(R u112 Z2479 112)⟩,Z3437⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3716,(R (R Z165 u2 2) u3 3),(R (R Z165 u2 2) u3 3)⟩,⟨(R u21 Z1062 21),Z5106,(R u21 Z1062 21),(R u21 Z1062 21)⟩,⟨Z2009,Z6110,Z2009,Z2009⟩,⟨(R u118 Z2867 118),(R (R (R Z7710 u37 37) u89 89) u101 101),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨Z330,Z3881,Z330,Z330⟩,⟨(R Z1359 u74 74),Z5286,(R Z1359 u74 74),(R Z1359 u74 74)⟩,⟨Z2198,(R Z6512 u89 89),Z2198,Z2198⟩,Z3086⟩,⟨⟨Z586,Z4411,Z586,Z586⟩,⟨(R u96 Z1549 96),Z5584,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2363 48),Z6886,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3319⟩,⟨⟨Z745,Z4853,Z745,Z745⟩,⟨(R (R Z1761 u97 97) u114 114),Z5834,(R (R Z1761 u97 97) u114 114),(R (R Z1761 u97 97) u114 114)⟩,⟨Z2648,(R (R (R Z7207 u37 37) u74 74) u101 101),Z2648,Z2648⟩,Z3489⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3771,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u118 Z1141 118),Z5144,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u48 Z2039 48),(R Z6178 u74 74),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨(R (R Z2968 u50 50) u57 57),Z7795,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨Z365,Z4043,Z365,Z365⟩,⟨(R u32 Z1419 32),Z5370,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u105 Z2230 105),(R (R Z6571 u37 37) u101 101),(R u105 Z2230 105),(R u105 Z2230 105)⟩,(R Z3130 u57 57)⟩,⟨⟨Z632,Z4543,Z632,Z632⟩,⟨(R u32 Z1582 32),Z5681,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2405 48),(R (R Z7013 u37 37) u101 101),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3351⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4911,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,Z5871,Z1822,Z1822⟩,⟨(R u49 Z2692 49),(R (R Z7312 u37 37) u101 101),(R u49 Z2692 49),(R u49 Z2692 49)⟩,Z3531⟩⟩,⟨⟨⟨(R Z269 u2 2),Z3832,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R u32 Z1216 32),Z5189,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u112 Z2076 112),(R Z6250 u89 89),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z2999⟩,⟨⟨Z475,Z4107,Z475,Z475⟩,⟨(R u96 Z1457 96),Z5430,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2266,Z6664,Z2266,Z2266⟩,Z3181⟩,⟨⟨Z666,Z4707,Z666,Z666⟩,⟨(R u32 Z1636 32),Z5727,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u112 Z2437 112),Z7072,(R u112 Z2437 112),(R u112 Z2437 112)⟩,Z3412⟩,⟨⟨Z926,Z5002,Z926,Z926⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨(R u118 (R Z2782 u114 114) 118),Z7458,(R u118 (R Z2782 u114 114) 118),(R u118 (R Z2782 u114 114) 118)⟩,Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3672,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u83 Z1021 83),Z5071,(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨(R u118 Z1967 118),Z6048,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨Z2833,(R (R Z7545 u37 37) u101 101),Z2833,Z2833⟩⟩,⟨⟨Z300,Z3869,Z300,Z300⟩,⟨Z1316,Z5260,Z1316,Z1316⟩,⟨Z2156,Z6348,Z2156,Z2156⟩,(R Z3047 u115 115)⟩,⟨⟨Z548,Z4207,Z548,Z548⟩,⟨(R u32 Z1520 32),Z5558,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u105 Z2334 105),(R (R (R Z6831 u37 37) u89 89) u101 101),(R u105 Z2334 105),(R u105 Z2334 105)⟩,Z3262⟩,⟨⟨(R Z720 u74 74),Z4779,(R Z720 u74 74),(R Z720 u74 74)⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5784,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2483 112),Z7144,(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3451⟩⟩,⟨⟨⟨Z183,Z3739,Z183,Z183⟩,⟨(R u21 (R Z1067 u17 17) 21),Z5116,(R u21 (R Z1067 u17 17) 21),(R u21 (R Z1067 u17 17) 21)⟩,⟨Z2022,(R Z6126 u89 89),Z2022,Z2022⟩,⟨Z2891,Z7740,Z2891,Z2891⟩⟩,⟨⟨Z342,Z3975,Z342,Z342⟩,⟨Z1376,Z5303,Z1376,Z1376⟩,⟨Z2209,(R Z6530 u89 89),Z2209,Z2209⟩,Z3100⟩,⟨⟨Z600,Z4439,Z600,Z600⟩,⟨(R u96 Z1559 96),Z5597,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u112 Z2377 112),(R (R (R Z6909 u37 37) u74 74) u101 101),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3323⟩,⟨⟨Z749,Z4861,Z749,Z749⟩,⟨Z1770,Z5849,Z1770,Z1770⟩,⟨(R (R Z2652 u50 50) u51 51),(R (R (R Z7249 u37 37) u74 74) u101 101),(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩,Z3496⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),Z3794,(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R Z1173 u19 19),Z5148,(R Z1173 u19 19),(R Z1173 u19 19)⟩,⟨(R u48 Z2047 48),(R (R Z6191 u74 74) u89 89),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z2978,(R (R Z7812 u37 37) u101 101),Z2978,Z2978⟩⟩,⟨⟨Z379,Z4059,Z379,Z379⟩,⟨(R u32 Z1426 32),Z5389,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2235,Z6592,Z2235,Z2235⟩,Z3139⟩,⟨⟨(R Z639 u9 9),Z4575,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R u96 Z1602 96),Z5700,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2409 48),(R (R Z7042 u74 74) u89 89),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3359⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4926,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1839,(R Z5887 u74 74),Z1839,Z1839⟩,⟨(R u118 (R u113 Z2712 113) 118),(R (R Z7371 u37 37) u101 101),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩,Z3553⟩⟩,⟨⟨⟨Z282,Z3849,Z282,Z282⟩,⟨(R u96 Z1229 96),Z5211,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u105 Z2116 105),Z6272,(R u105 Z2116 105),(R u105 Z2116 105)⟩,Z3018⟩,⟨⟨(R (R Z483 u2 2) u9 9),Z4123,(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,⟨(R u21 Z1474 21),Z5484,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨(R u112 Z2275 112),Z6710,(R u112 Z2275 112),(R u112 Z2275 112)⟩,(R u118 Z3192 118)⟩,⟨⟨Z670,Z4727,Z670,Z670⟩,⟨(R u96 Z1643 96),Z5733,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2461 48),Z7079,(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3418⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z5028,(R (R Z934 u81 81) u114 114),(R (R Z934 u81 81) u114 114)⟩,⟨Z1860,Z5996,Z1860,Z1860⟩,⟨Z2787,(R (R Z7465 u37 37) u101 101),Z2787,Z2787⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨Z141,Z3680,Z141,Z141⟩,⟨(R u83 Z1025 83),Z5083,(R u83 Z1025 83),(R u83 Z1025 83)⟩,⟨(R Z1972 u101 101),Z6088,(R Z1972 u101 101),(R Z1972 u101 101)⟩,⟨(R Z2838 u115 115),(R Z7691 u89 89),(R Z2838 u115 115),(R Z2838 u115 115)⟩⟩,⟨⟨Z309,Z3873,Z309,Z309⟩,⟨Z1330,Z5264,Z1330,Z1330⟩,⟨(R u105 Z2164 105),Z6378,(R u105 Z2164 105),(R u105 Z2164 105)⟩,Z3052⟩,⟨⟨(R Z560 u67 67),Z4243,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1530 32),Z5564,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R u48 Z2349 48),(R (R Z6848 u37 37) u101 101),(R u48 Z2349 48),(R u48 Z2349 48)⟩,(R u48 (R u32 Z3283 32) 48)⟩,⟨⟨Z735,Z4805,Z735,Z735⟩,⟨(R (R Z1735 u2 2) u50 50),Z5788,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u49 Z2500 49),(R (R Z7150 u37 37) u101 101),(R u49 Z2500 49),(R u49 Z2500 49)⟩,Z3456⟩⟩,⟨⟨⟨Z187,Z3760,Z187,Z187⟩,⟨(R u21 Z1100 21),Z5128,(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨(R Z2026 u101 101),(R (R Z6140 u37 37) u101 101),(R Z2026 u101 101),(R Z2026 u101 101)⟩,⟨(R u113 Z2930 113),(R (R Z7746 u37 37) u101 101),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z349 u67 67),Z3999,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u83 Z1394 83),Z5309,(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u105 Z2218 105),(R (R Z6538 u37 37) u101 101),(R u105 Z2218 105),(R u105 Z2218 105)⟩,Z3105⟩,⟨⟨Z616,Z4455,Z616,Z616⟩,⟨(R u32 Z1573 32),Z5649,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2387 112),(R (R Z6951 u37 37) u101 101),(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3327⟩,⟨⟨Z768,Z4866,Z768,Z768⟩,⟨Z1796,Z5862,Z1796,Z1796⟩,⟨Z2674,(R Z7264 u74 74),Z2674,Z2674⟩,Z3515⟩⟩,⟨⟨⟨(R (R Z244 u85 85) u101 101),Z3821,(R (R Z244 u85 85) u101 101),(R (R Z244 u85 85) u101 101)⟩,⟨(R u83 Z1192 83),Z5167,(R u83 Z1192 83),(R u83 Z1192 83)⟩,⟨(R u112 Z2061 112),(R (R (R Z6204 u37 37) u74 74) u101 101),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z2985,(R (R Z7816 u37 37) u101 101),Z2985,Z2985⟩⟩,⟨⟨Z403,Z4075,Z403,Z403⟩,⟨(R u96 Z1440 96),Z5413,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2247 48),(R (R Z6616 u37 37) u101 101),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3153⟩,⟨⟨Z648,Z4611,Z648,Z648⟩,⟨(R u96 Z1606 96),Z5707,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2429 112),(R Z7047 u74 74),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3385⟩,⟨⟨Z894,Z4932,Z894,Z894⟩,⟨Z1846,Z5951,Z1846,Z1846⟩,⟨(R u118 Z2768 118),(R (R Z7376 u37 37) u101 101),(R u118 Z2768 118),(R u118 Z2768 118)⟩,Z3560⟩⟩,⟨⟨⟨Z287,Z3855,Z287,Z287⟩,⟨(R u96 Z1238 96),Z5230,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u105 Z2125 105),Z6294,(R u105 Z2125 105),(R u105 Z2125 105)⟩,(R (R Z3025 u51 51) u57 57)⟩,⟨⟨Z519,Z4147,Z519,Z519⟩,⟨Z1482,Z5511,Z1482,Z1482⟩,⟨(R u112 Z2285 112),(R Z6737 u89 89),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3207⟩,⟨⟨Z678,Z4745,Z678,Z678⟩,⟨(R u96 Z1647 96),Z5746,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2471 48),(R Z7119 u89 89),(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3425⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),Z5057,(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1867,Z6008,Z1867,Z1867⟩,⟨Z2796,(R Z7513 u89 89),Z2796,Z2796⟩,Z3639⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3649,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨Z1008,Z5064,Z1008,Z1008⟩,⟨(R (R Z1945 u37 37) u54 54),Z6026,(R (R Z1945 u37 37) u54 54),(R (R Z1945 u37 37) u54 54)⟩,⟨Z2815,Z7535,Z2815,Z2815⟩⟩,⟨⟨Z292,Z3861,Z292,Z292⟩,⟨(R u96 Z1247 96),Z5242,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u105 (R Z2134 u97 97) 105),(R (R Z6319 u37 37) u101 101),(R u105 (R Z2134 u97 97) 105),(R u105 (R Z2134 u97 97) 105)⟩,Z3032⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4167,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1502,Z5534,Z1502,Z1502⟩,⟨Z2311,Z6746,Z2311,Z2311⟩,Z3235⟩,⟨⟨Z694,Z4760,Z694,Z694⟩,⟨(R u96 Z1652 96),Z5751,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2476 112),(R (R Z7129 u37 37) u101 101),(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3433⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3707,(R (R Z162 u2 2) u3 3),(R (R Z162 u2 2) u3 3)⟩,⟨(R u21 Z1051 21),Z5100,(R u21 Z1051 21),(R u21 Z1051 21)⟩,⟨(R Z1999 u37 37),(R Z6102 u74 74),(R Z1999 u37 37),(R Z1999 u37 37)⟩,⟨(R Z2864 u54 54),(R (R (R Z7706 u37 37) u89 89) u101 101),(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨(R Z323 u3 3),Z3878,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R (R Z1356 u74 74) u89 89),Z5272,(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨(R Z2188 u74 74),(R Z6494 u89 89),(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3078⟩,⟨⟨Z567,Z4303,Z567,Z567⟩,⟨(R u32 Z1535 32),Z5581,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2360 48),(R (R Z6860 u37 37) u101 101),(R u48 Z2360 48),(R u48 Z2360 48)⟩,(R u112 (R u96 Z3310 96) 112)⟩,⟨⟨Z740,Z4841,Z740,Z740⟩,⟨Z1753,Z5816,Z1753,Z1753⟩,⟨Z2645,(R (R (R Z7180 u37 37) u74 74) u101 101),Z2645,Z2645⟩,Z3465⟩⟩,⟨⟨⟨(R Z192 u67 67),Z3765,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u118 Z1137 118),Z5140,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u48 Z2032 48),(R Z6170 u74 74),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z2959,(R (R Z7773 u37 37) u101 101),Z2959,Z2959⟩⟩,⟨⟨Z356,Z4031,Z356,Z356⟩,⟨(R Z1409 u89 89),Z5365,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u105 Z2227 105),Z6566,(R u105 Z2227 105),(R u105 Z2227 105)⟩,Z3115⟩,⟨⟨Z622,Z4519,Z622,Z622⟩,⟨(R u32 Z1579 32),Z5662,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2402 48),Z7008,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3337⟩,⟨⟨Z775,Z4903,Z775,Z775⟩,⟨Z1818,Z5868,Z1818,Z1818⟩,⟨(R Z2679 u115 115),(R (R (R Z7271 u37 37) u74 74) u101 101),(R Z2679 u115 115),(R Z2679 u115 115)⟩,Z3524⟩⟩,⟨⟨⟨Z262,Z3829,Z262,Z262⟩,⟨(R u32 Z1210 32),Z5184,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u112 Z2071 112),(R Z6230 u74 74),(R u112 Z2071 112),(R u112 Z2071 112)⟩,(R Z2996 u114 114)⟩,⟨⟨(R u105 (R u65 Z450 65) 105),Z4095,(R u105 (R u65 Z450 65) 105),(R u105 (R u65 Z450 65) 105)⟩,⟨(R u96 Z1451 96),Z5422,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2259 48),(R (R Z6625 u37 37) u101 101),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3158⟩,⟨⟨Z659,Z4671,Z659,Z659⟩,⟨(R u32 Z1629 32),Z5716,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2434 112),(R (R Z7060 u37 37) u101 101),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3395⟩,⟨⟨Z920,Z4983,Z920,Z920⟩,⟨Z1852,(R Z5964 u74 74),Z1852,Z1852⟩,⟨(R u118 Z2776 118),(R (R Z7445 u37 37) u101 101),(R u118 Z2776 118),(R u118 Z2776 118)⟩,Z3614⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),Z3658,(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97),(R (R (R (R u65 Z34 65) u67 67) u81 81) u97 97)⟩,⟨(R u83 Z1017 83),Z5068,(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨(R u118 Z1962 118),Z6040,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨Z2823,(R (R Z7542 u37 37) u101 101),Z2823,Z2823⟩⟩,⟨⟨Z297,Z3866,Z297,Z297⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z5253,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2153,Z6340,Z2153,Z2153⟩,Z3041⟩,⟨⟨Z542,Z4183,Z542,Z542⟩,⟨(R Z1516 u85 85),Z5543,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R u105 Z2328 105),(R (R Z6798 u37 37) u101 101),(R u105 Z2328 105),(R u105 Z2328 105)⟩,Z3258⟩,⟨⟨Z706,Z4773,Z706,Z706⟩,⟨(R u96 Z1656 96),Z5766,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2480 112),(R (R Z7137 u37 37) u101 101),(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3439⟩⟩,⟨⟨⟨Z180,Z3719,Z180,Z180⟩,⟨(R u21 (R Z1063 u17 17) 21),Z5107,(R u21 (R Z1063 u17 17) 21),(R u21 (R Z1063 u17 17) 21)⟩,⟨Z2010,Z6111,Z2010,Z2010⟩,⟨(R u118 Z2869 118),(R (R (R Z7711 u37 37) u89 89) u101 101),(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨Z336,Z3884,Z336,Z336⟩,⟨Z1360,Z5287,Z1360,Z1360⟩,⟨Z2199,(R Z6520 u89 89),Z2199,Z2199⟩,Z3087⟩,⟨⟨Z588,Z4423,Z588,Z588⟩,⟨(R u96 Z1556 96),Z5585,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2364 48),(R (R Z6893 u37 37) u101 101),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3320⟩,⟨⟨Z746,Z4854,Z746,Z746⟩,⟨(R (R Z1762 u97 97) u114 114),Z5836,(R (R Z1762 u97 97) u114 114),(R (R Z1762 u97 97) u114 114)⟩,⟨(R (R Z2649 u50 50) u51 51),(R (R Z7239 u74 74) u89 89),(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩,Z3491⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),Z3773,(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R Z1142 u85 85),Z5145,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨(R u48 Z2041 48),(R Z6180 u74 74),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7804 u37 37) u101 101),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨Z372,Z4047,Z372,Z372⟩,⟨(R u32 Z1420 32),Z5371,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u105 Z2231 105),(R (R Z6572 u37 37) u101 101),(R u105 Z2231 105),(R u105 Z2231 105)⟩,(R Z3131 u57 57)⟩,⟨⟨Z633,Z4551,Z633,Z633⟩,⟨(R u96 Z1599 96),Z5686,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2406 48),(R (R Z7014 u37 37) u101 101),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3352⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4915,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1825,Z5872,Z1825,Z1825⟩,⟨(R u49 (R u21 Z2694 21) 49),(R (R (R Z7345 u37 37) u89 89) u101 101),(R u49 (R u21 Z2694 21) 49),(R u49 (R u21 Z2694 21) 49)⟩,Z3533⟩⟩,⟨⟨⟨(R Z272 u2 2),Z3842,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R u32 Z1218 32),Z5192,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u105 Z2110 105),Z6254,(R u105 Z2110 105),(R u105 Z2110 105)⟩,Z3005⟩,⟨⟨Z478,Z4111,Z478,Z478⟩,⟨(R u96 Z1458 96),Z5453,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u112 Z2269 112),Z6672,(R u112 Z2269 112),(R u112 Z2269 112)⟩,(R Z3182 u54 54)⟩,⟨⟨Z667,Z4711,Z667,Z667⟩,⟨(R u32 Z1638 32),Z5728,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u48 Z2456 48),Z7073,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3413⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z5007,(R (R Z931 u81 81) u114 114),(R (R Z931 u81 81) u114 114)⟩,⟨Z1857,Z5990,Z1857,Z1857⟩,⟨(R u118 (R Z2783 u114 114) 118),Z7460,(R u118 (R Z2783 u114 114) 118),(R u118 (R Z2783 u114 114) 118)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3674,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u83 Z1022 83),Z5072,(R u83 Z1022 83),(R u83 Z1022 83)⟩,⟨Z1968,(R (R Z6070 u37 37) u101 101),Z1968,Z1968⟩,⟨(R Z2834 u115 115),Z7561,(R Z2834 u115 115),(R Z2834 u115 115)⟩⟩,⟨⟨Z302,Z3870,Z302,Z302⟩,⟨Z1317,Z5261,Z1317,Z1317⟩,⟨(R Z2158 u41 41),Z6362,(R Z2158 u41 41),(R Z2158 u41 41)⟩,(R Z3049 u115 115)⟩,⟨⟨Z550,Z4211,Z550,Z550⟩,⟨(R u32 Z1521 32),Z5561,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u105 Z2340 105),(R Z6835 u89 89),(R u105 Z2340 105),(R u105 Z2340 105)⟩,Z3264⟩,⟨⟨Z721,Z4789,Z721,Z721⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5785,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨(R u112 Z2484 112),(R (R Z7146 u37 37) u101 101),(R u112 Z2484 112),(R u112 Z2484 112)⟩,Z3452⟩⟩,⟨⟨⟨Z184,Z3756,Z184,Z184⟩,⟨(R u21 (R Z1068 u17 17) 21),Z5117,(R u21 (R Z1068 u17 17) 21),(R u21 (R Z1068 u17 17) 21)⟩,⟨Z2023,Z6130,Z2023,Z2023⟩,⟨(R u113 Z2921 113),(R (R Z7742 u37 37) u101 101),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z346,Z3979,Z346,Z346⟩,⟨Z1379,Z5304,Z1379,Z1379⟩,⟨(R Z2211 u41 41),(R Z6532 u89 89),(R Z2211 u41 41),(R Z2211 u41 41)⟩,Z3101⟩,⟨⟨(R Z612 u74 74),Z4443,(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1560 96),Z5603,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u112 Z2378 112),(R (R Z6924 u37 37) u101 101),(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3324⟩,⟨⟨Z761,Z4862,Z761,Z761⟩,⟨(R (R Z1788 u3 3) u51 51),Z5851,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨Z2671,(R Z7256 u74 74),Z2671,Z2671⟩,Z3510⟩⟩,⟨⟨⟨(R u65 Z221 65),Z3799,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u83 Z1180 83),Z5152,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨(R u48 Z2048 48),(R (R Z6192 u74 74) u89 89),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨Z2979,(R (R Z7813 u37 37) u101 101),Z2979,Z2979⟩⟩,⟨⟨Z380,Z4063,Z380,Z380⟩,⟨(R u32 Z1430 32),Z5395,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2240,(R (R Z6606 u37 37) u101 101),Z2240,Z2240⟩,Z3145⟩,⟨⟨(R Z643 u9 9),Z4579,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1603 96),Z5701,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2410 48),(R Z7043 u74 74),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3375⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4927,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1843,Z5930,Z1843,Z1843⟩,⟨(R u113 Z2718 113),(R (R Z7373 u37 37) u101 101),(R u113 Z2718 113),(R u113 Z2718 113)⟩,Z3555⟩⟩,⟨⟨⟨Z283,Z3850,Z283,Z283⟩,⟨(R u96 Z1232 96),Z5217,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u105 Z2119 105),Z6284,(R u105 Z2119 105),(R u105 Z2119 105)⟩,(R (R Z3020 u51 51) u57 57)⟩,⟨⟨(R (R Z484 u2 2) u9 9),Z4131,(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,⟨Z1476,Z5487,Z1476,Z1476⟩,⟨(R u112 Z2279 112),(R (R Z6723 u37 37) u101 101),(R u112 Z2279 112),(R u112 Z2279 112)⟩,(R u118 Z3193 118)⟩,⟨⟨Z671,Z4736,Z671,Z671⟩,⟨(R u96 Z1644 96),Z5743,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2462 48),Z7081,(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3420⟩,⟨⟨(R u83 Z967 83),Z5030,(R u83 Z967 83),(R u83 Z967 83)⟩,⟨Z1863,(R (R Z5998 u37 37) u101 101),Z1863,Z1863⟩,⟨Z2789,(R (R Z7466 u37 37) u101 101),Z2789,Z2789⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨Z158,Z3682,Z158,Z158⟩,⟨Z1031,Z5091,Z1031,Z1031⟩,⟨Z1977,Z6090,Z1977,Z1977⟩,⟨(R Z2839 u115 115),(R Z7696 u89 89),(R Z2839 u115 115),(R Z2839 u115 115)⟩⟩,⟨⟨Z310,Z3874,Z310,Z310⟩,⟨Z1348,Z5265,Z1348,Z1348⟩,⟨(R u105 Z2165 105),Z6380,(R u105 Z2165 105),(R u105 Z2165 105)⟩,Z3054⟩,⟨⟨(R Z562 u67 67),Z4251,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1531 32),Z5565,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R u48 Z2350 48),Z6852,(R u48 Z2350 48),(R u48 Z2350 48)⟩,(R u48 (R u32 Z3284 32) 48)⟩,⟨⟨Z736,Z4816,Z736,Z736⟩,⟨(R (R Z1736 u2 2) u50 50),Z5795,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R Z7151 u37 37) u101 101),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩,Z3460⟩⟩,⟨⟨⟨(R Z188 u67 67),Z3761,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u21 Z1101 21),Z5133,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨(R Z2027 u101 101),Z6146,(R Z2027 u101 101),(R Z2027 u101 101)⟩,⟨(R u113 (R u105 Z2933 105) 113),(R (R Z7747 u37 37) u101 101),(R u113 (R u105 Z2933 105) 113),(R u113 (R u105 Z2933 105) 113)⟩⟩,⟨⟨(R Z351 u67 67),Z4003,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u83 Z1395 83),Z5312,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u105 Z2219 105),(R (R Z6539 u37 37) u101 101),(R u105 Z2219 105),(R u105 Z2219 105)⟩,Z3107⟩,⟨⟨(R Z617 u74 74),Z4459,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨(R u32 Z1575 32),Z5651,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2388 112),(R Z6983 u89 89),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3328⟩,⟨⟨Z771,Z4867,Z771,Z771⟩,⟨(R (R Z1812 u97 97) u115 115),Z5864,(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,⟨(R (R Z2675 u114 114) u115 115),(R (R (R Z7266 u37 37) u74 74) u101 101),(R (R Z2675 u114 114) u115 115),(R (R Z2675 u114 114) u115 115)⟩,Z3517⟩⟩,⟨⟨⟨Z247,Z3823,Z247,Z247⟩,⟨(R u83 Z1193 83),Z5171,(R u83 Z1193 83),(R u83 Z1193 83)⟩,⟨(R u112 Z2064 112),(R Z6212 u74 74),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z2988,(R (R Z7817 u37 37) u101 101),Z2988,Z2988⟩⟩,⟨⟨Z404,Z4079,Z404,Z404⟩,⟨(R u96 Z1444 96),Z5414,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2248 48),(R (R Z6618 u37 37) u101 101),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3154⟩,⟨⟨Z650,Z4615,Z650,Z650⟩,⟨(R u96 Z1607 96),Z5712,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u112 Z2430 112),(R Z7051 u74 74),(R u112 Z2430 112),(R u112 Z2430 112)⟩,Z3388⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4956,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1847,Z5954,Z1847,Z1847⟩,⟨(R u118 Z2769 118),(R (R Z7403 u37 37) u101 101),(R u118 Z2769 118),(R u118 Z2769 118)⟩,Z3561⟩⟩,⟨⟨⟨Z288,Z3856,Z288,Z288⟩,⟨(R u96 Z1241 96),Z5235,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u105 Z2128 105),(R Z6308 u89 89),(R u105 Z2128 105),(R u105 Z2128 105)⟩,Z3026⟩,⟨⟨Z522,Z4151,Z522,Z522⟩,⟨(R u21 Z1483 21),Z5514,(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u112 Z2286 112),Z6738,(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3211⟩,⟨⟨Z679,Z4751,Z679,Z679⟩,⟨(R u96 Z1648 96),Z5747,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2472 112),(R (R (R Z7120 u37 37) u89 89) u101 101),(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3427⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z5058,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1868,Z6014,Z1868,Z1868⟩,⟨Z2797,(R (R (R Z7514 u37 37) u89 89) u101 101),Z2797,Z2797⟩,Z3641⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3651,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1014 u19 19),Z5065,(R Z1014 u19 19),(R Z1014 u19 19)⟩,⟨(R Z1946 u37 37),Z6030,(R Z1946 u37 37),(R Z1946 u37 37)⟩,⟨Z2816,Z7536,Z2816,Z2816⟩⟩,⟨⟨Z294,Z3862,Z294,Z294⟩,⟨(R (R Z1275 u9 9) u17 17),Z5247,(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u105 (R Z2135 u97 97) 105),(R (R Z6320 u37 37) u101 101),(R u105 (R Z2135 u97 97) 105),(R u105 (R Z2135 u97 97) 105)⟩,Z3035⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4171,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1508,Z5536,Z1508,Z1508⟩,⟨(R (R Z2316 u37 37) u41 41),Z6747,(R (R Z2316 u37 37) u41 41),(R (R Z2316 u37 37) u41 41)⟩,Z3236⟩,⟨⟨Z695,Z4761,Z695,Z695⟩,⟨(R u96 Z1653 96),Z5752,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2477 112),Z7131,(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3434⟩⟩,⟨⟨⟨(R (R Z163 u2 2) u3 3),Z3708,(R (R Z163 u2 2) u3 3),(R (R Z163 u2 2) u3 3)⟩,⟨(R u21 Z1052 21),Z5104,(R u21 Z1052 21),(R u21 Z1052 21)⟩,⟨(R Z2001 u37 37),(R Z6104 u74 74),(R Z2001 u37 37),(R Z2001 u37 37)⟩,⟨Z2865,(R (R (R Z7708 u37 37) u89 89) u101 101),Z2865,Z2865⟩⟩,⟨⟨(R Z326 u3 3),Z3879,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1357 u74 74) u89 89),Z5277,(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2189,(R (R (R Z6502 u37 37) u89 89) u101 101),Z2189,Z2189⟩,Z3080⟩,⟨⟨Z573,Z4335,Z573,Z573⟩,⟨(R u96 Z1546 96),Z5582,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2361 48),(R (R Z6861 u37 37) u101 101),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3317⟩,⟨⟨Z741,Z4843,Z741,Z741⟩,⟨Z1756,Z5831,Z1756,Z1756⟩,⟨Z2646,(R (R (R Z7194 u37 37) u74 74) u101 101),Z2646,Z2646⟩,Z3467⟩⟩,⟨⟨⟨Z194,Z3767,Z194,Z194⟩,⟨(R u118 Z1139 118),Z5141,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u48 Z2035 48),(R Z6172 u74 74),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z2962,(R (R Z7774 u37 37) u101 101),Z2962,Z2962⟩⟩,⟨⟨Z357,Z4035,Z357,Z357⟩,⟨Z1413,Z5368,Z1413,Z1413⟩,⟨(R u105 Z2228 105),(R (R Z6569 u37 37) u101 101),(R u105 Z2228 105),(R u105 Z2228 105)⟩,Z3120⟩,⟨⟨Z627,Z4531,Z627,Z627⟩,⟨(R u32 Z1580 32),Z5671,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2403 48),(R (R Z7010 u37 37) u101 101),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3339⟩,⟨⟨Z777,Z4904,Z777,Z777⟩,⟨Z1820,Z5869,Z1820,Z1820⟩,⟨(R Z2680 u114 114),(R Z7291 u74 74),(R Z2680 u114 114),(R Z2680 u114 114)⟩,Z3525⟩⟩,⟨⟨⟨Z263,Z3830,Z263,Z263⟩,⟨(R u32 Z1212 32),Z5185,(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u112 Z2073 112),Z6238,(R u112 Z2073 112),(R u112 Z2073 112)⟩,(R Z2997 u114 114)⟩,⟨⟨Z471,Z4099,Z471,Z471⟩,⟨(R u96 Z1452 96),Z5423,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2260 48),(R (R Z6626 u37 37) u101 101),(R u48 Z2260 48),(R u48 Z2260 48)⟩,(R Z3179 u54 54)⟩,⟨⟨Z664,Z4683,Z664,Z664⟩,⟨(R u32 Z1632 32),Z5720,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2435 112),Z7067,(R u112 Z2435 112),(R u112 Z2435 112)⟩,Z3397⟩,⟨⟨Z921,Z4985,Z921,Z921⟩,⟨Z1853,Z5966,Z1853,Z1853⟩,⟨(R u118 Z2780 118),Z7452,(R u118 Z2780 118),(R u118 Z2780 118)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3660,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u83 Z1018 83),Z5069,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1963,Z6042,Z1963,Z1963⟩,⟨Z2827,(R (R Z7543 u37 37) u101 101),Z2827,Z2827⟩⟩,⟨⟨Z298,Z3867,Z298,Z298⟩,⟨Z1307,Z5258,Z1307,Z1307⟩,⟨Z2154,Z6342,Z2154,Z2154⟩,Z3044⟩,⟨⟨Z544,Z4187,Z544,Z544⟩,⟨(R (R Z1517 u85 85) u89 89),Z5547,(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2331,(R Z6829 u89 89),Z2331,Z2331⟩,Z3260⟩,⟨⟨Z707,Z4774,Z707,Z707⟩,⟨(R u96 Z1657 96),Z5767,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2481 112),Z7139,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3445⟩⟩,⟨⟨⟨Z181,Z3726,Z181,Z181⟩,⟨(R u21 (R Z1064 u17 17) 21),Z5110,(R u21 (R Z1064 u17 17) 21),(R u21 (R Z1064 u17 17) 21)⟩,⟨Z2020,Z6114,Z2020,Z2020⟩,⟨Z2872,(R Z7729 u89 89),Z2872,Z2872⟩⟩,⟨⟨Z340,Z3885,Z340,Z340⟩,⟨Z1364,Z5293,Z1364,Z1364⟩,⟨Z2207,(R Z6524 u89 89),Z2207,Z2207⟩,Z3092⟩,⟨⟨Z590,Z4431,Z590,Z590⟩,⟨(R u96 Z1557 96),Z5586,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u112 Z2375 112),Z6895,(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3321⟩,⟨⟨Z747,Z4859,Z747,Z747⟩,⟨(R (R Z1763 u97 97) u114 114),Z5837,(R (R Z1763 u97 97) u114 114),(R (R Z1763 u97 97) u114 114)⟩,⟨(R (R Z2650 u50 50) u51 51),(R (R (R (R Z7240 u37 37) u74 74) u89 89) u101 101),(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩,Z3493⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3774,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1148,Z5146,Z1148,Z1148⟩,⟨(R u48 Z2044 48),(R (R Z6189 u74 74) u89 89),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7805 u37 37) u101 101),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨Z377,Z4051,Z377,Z377⟩,⟨(R u32 Z1424 32),Z5372,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2232,Z6578,Z2232,Z2232⟩,Z3132⟩,⟨⟨Z634,Z4555,Z634,Z634⟩,⟨(R u96 Z1600 96),Z5692,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2407 48),(R (R Z7015 u37 37) u101 101),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3355⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4916,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1828,Z5875,Z1828,Z1828⟩,⟨(R u49 (R u21 Z2699 21) 49),(R (R Z7354 u37 37) u101 101),(R u49 (R u21 Z2699 21) 49),(R u49 (R u21 Z2699 21) 49)⟩,Z3536⟩⟩,⟨⟨⟨Z276,Z3847,Z276,Z276⟩,⟨(R u32 Z1219 32),Z5197,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u105 Z2112 105),(R (R Z6262 u37 37) u101 101),(R u105 Z2112 105),(R u105 Z2112 105)⟩,Z3006⟩,⟨⟨(R (R Z480 u2 2) u9 9),Z4115,(R (R Z480 u2 2) u9 9),(R (R Z480 u2 2) u9 9)⟩,⟨Z1466,Z5459,Z1466,Z1466⟩,⟨(R u112 Z2273 112),Z6700,(R u112 Z2273 112),(R u112 Z2273 112)⟩,(R Z3184 u54 54)⟩,⟨⟨Z668,Z4715,Z668,Z668⟩,⟨(R u32 Z1640 32),Z5729,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2457 48),(R (R Z7074 u37 37) u101 101),(R u48 Z2457 48),(R u48 Z2457 48)⟩,Z3415⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z5012,(R (R Z932 u81 81) u114 114),(R (R Z932 u81 81) u114 114)⟩,⟨Z1858,Z5992,Z1858,Z1858⟩,⟨(R u118 (R Z2785 u114 114) 118),(R (R Z7462 u37 37) u101 101),(R u118 (R Z2785 u114 114) 118),(R u118 (R Z2785 u114 114) 118)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3675,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u83 Z1023 83),Z5077,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨(R u118 Z1969 118),(R (R Z6072 u37 37) u101 101),(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R Z2835 u115 115),(R Z7688 u89 89),(R Z2835 u115 115),(R Z2835 u115 115)⟩⟩,⟨⟨Z304,Z3871,Z304,Z304⟩,⟨Z1324,Z5262,Z1324,Z1324⟩,⟨(R Z2159 u41 41),(R (R Z6370 u37 37) u101 101),(R Z2159 u41 41),(R Z2159 u41 41)⟩,(R Z3050 u115 115)⟩,⟨⟨Z557,Z4231,Z557,Z557⟩,⟨(R u32 Z1522 32),Z5562,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2345 u101 101),Z6839,(R Z2345 u101 101),(R Z2345 u101 101)⟩,(R u48 (R u32 Z3274 32) 48)⟩,⟨⟨(R Z723 u74 74),Z4799,(R Z723 u74 74),(R Z723 u74 74)⟩,⟨Z1712,Z5786,Z1712,Z1712⟩,⟨(R u112 Z2485 112),(R (R Z7148 u37 37) u101 101),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3454⟩⟩,⟨⟨⟨Z185,Z3758,Z185,Z185⟩,⟨Z1095,Z5122,Z1095,Z1095⟩,⟨(R Z2024 u101 101),Z6132,(R Z2024 u101 101),(R Z2024 u101 101)⟩,⟨(R u113 Z2924 113),(R (R Z7744 u37 37) u101 101),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z347 u67 67),Z3987,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R Z1381 u19 19),Z5305,(R Z1381 u19 19),(R Z1381 u19 19)⟩,⟨(R Z2212 u41 41),Z6536,(R Z2212 u41 41),(R Z2212 u41 41)⟩,Z3103⟩,⟨⟨(R Z613 u74 74),Z4447,(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1561 96),Z5624,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u112 Z2385 112),Z6937,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3325⟩,⟨⟨Z762,Z4863,Z762,Z762⟩,⟨(R (R Z1789 u3 3) u51 51),Z5852,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨Z2672,(R (R (R Z7257 u37 37) u74 74) u101 101),Z2672,Z2672⟩,Z3512⟩⟩,⟨⟨⟨(R u65 Z225 65),Z3800,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u83 Z1181 83),Z5160,(R u83 Z1181 83),(R u83 Z1181 83)⟩,⟨(R u48 Z2050 48),(R Z6194 u74 74),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z2982,(R (R Z7814 u37 37) u101 101),Z2982,Z2982⟩⟩,⟨⟨Z391,Z4067,Z391,Z391⟩,⟨(R u32 Z1431 32),Z5410,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2242,(R (R Z6608 u37 37) u101 101),Z2242,Z2242⟩,Z3147⟩,⟨⟨(R Z644 u9 9),Z4587,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1604 96),Z5704,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2411 48),(R Z7044 u74 74),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3378⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4929,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1844,Z5942,Z1844,Z1844⟩,⟨(R u118 Z2763 118),(R (R Z7374 u37 37) u101 101),(R u118 Z2763 118),(R u118 Z2763 118)⟩,Z3557⟩⟩,⟨⟨⟨Z284,Z3852,Z284,Z284⟩,⟨(R u96 Z1235 96),Z5224,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u105 Z2121 105),Z6288,(R u105 Z2121 105),(R u105 Z2121 105)⟩,(R (R Z3021 u51 51) u57 57)⟩,⟨⟨Z512,Z4135,Z512,Z512⟩,⟨(R u21 Z1480 21),Z5505,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨(R u112 Z2280 112),(R Z6731 u74 74),(R u112 Z2280 112),(R u112 Z2280 112)⟩,(R u118 Z3201 118)⟩,⟨⟨Z676,Z4741,Z676,Z676⟩,⟨(R u96 Z1645 96),Z5744,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2465 48),(R (R Z7087 u37 37) u101 101),(R u48 Z2465 48),(R u48 Z2465 48)⟩,Z3422⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z5053,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨Z1865,(R (R Z6000 u37 37) u101 101),Z1865,Z1865⟩,⟨Z2791,(R (R Z7467 u37 37) u101 101),Z2791,Z2791⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨Z159,Z3684,Z159,Z159⟩,⟨Z1041,Z5092,Z1041,Z1041⟩,⟨Z1995,Z6092,Z1995,Z1995⟩,⟨Z2840,(R (R (R Z7697 u37 37) u89 89) u101 101),Z2840,Z2840⟩⟩,⟨⟨Z314,Z3875,Z314,Z314⟩,⟨Z1351,Z5266,Z1351,Z1351⟩,⟨(R u105 Z2167 105),Z6390,(R u105 Z2167 105),(R u105 Z2167 105)⟩,Z3055⟩,⟨⟨(R Z563 u67 67),Z4263,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1532 32),Z5569,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨(R u48 Z2351 48),Z6855,(R u48 Z2351 48),(R u48 Z2351 48)⟩,(R u112 (R u96 Z3300 96) 112)⟩,⟨⟨Z737,Z4817,Z737,Z737⟩,⟨(R (R Z1737 u2 2) u50 50),Z5810,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u113 Z2515 113),Z7161,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3462⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3762,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u21 Z1103 21),Z5137,(R u21 Z1103 21),(R u21 Z1103 21)⟩,⟨Z2028,Z6148,Z2028,Z2028⟩,⟨(R u113 (R u105 Z2936 105) 113),Z7765,(R u113 (R u105 Z2936 105) 113),(R u113 (R u105 Z2936 105) 113)⟩⟩,⟨⟨(R Z352 u67 67),Z4007,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u83 Z1403 83),Z5342,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2223,(R (R Z6540 u37 37) u101 101),Z2223,Z2223⟩,Z3108⟩,⟨⟨Z618,Z4467,Z618,Z618⟩,⟨(R u32 Z1576 32),Z5652,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2389 112),(R (R (R Z6984 u37 37) u89 89) u101 101),(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3331⟩,⟨⟨Z772,Z4868,Z772,Z772⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),Z5865,(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2676 u114 114) u115 115),(R (R (R Z7268 u37 37) u74 74) u101 101),(R (R Z2676 u114 114) u115 115),(R (R Z2676 u114 114) u115 115)⟩,Z3519⟩⟩,⟨⟨⟨Z249,Z3826,Z249,Z249⟩,⟨(R Z1198 u85 85),Z5173,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u112 Z2065 112),(R Z6220 u74 74),(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z2991⟩,⟨⟨Z405,Z4083,Z405,Z405⟩,⟨(R u96 Z1445 96),Z5416,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2249 48),(R (R Z6620 u37 37) u101 101),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3155⟩,⟨⟨Z651,Z4619,Z651,Z651⟩,⟨(R u96 Z1608 96),Z5713,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u112 Z2431 112),(R Z7052 u74 74),(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3392⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4960,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1848,Z5956,Z1848,Z1848⟩,⟨(R u118 Z2770 118),(R Z7434 u89 89),(R u118 Z2770 118),(R u118 Z2770 118)⟩,Z3564⟩⟩,⟨⟨⟨Z289,Z3857,Z289,Z289⟩,⟨(R u96 Z1242 96),Z5236,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u105 (R Z2130 u97 97) 105),Z6310,(R u105 (R Z2130 u97 97) 105),(R u105 (R Z2130 u97 97) 105)⟩,Z3028⟩,⟨⟨Z531,Z4155,Z531,Z531⟩,⟨(R u21 Z1484 21),Z5518,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u112 Z2287 112),(R (R Z6740 u37 37) u101 101),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3222⟩,⟨⟨Z680,Z4754,Z680,Z680⟩,⟨(R u96 Z1649 96),Z5748,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2473 112),(R Z7122 u89 89),(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3428⟩,⟨⟨Z989,Z5060,Z989,Z989⟩,⟨Z1869,Z6018,Z1869,Z1869⟩,⟨Z2807,(R (R Z7523 u37 37) u101 101),Z2807,Z2807⟩,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1015,Z5066,Z1015,Z1015⟩,⟨(R (R Z1948 u37 37) u54 54),Z6032,(R (R Z1948 u37 37) u54 54),(R (R Z1948 u37 37) u54 54)⟩,⟨Z2821,Z7538,Z2821,Z2821⟩⟩,⟨⟨Z295,Z3863,Z295,Z295⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z5250,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2136,Z6328,Z2136,Z2136⟩,Z3037⟩,⟨⟨Z539,Z4175,Z539,Z539⟩,⟨(R (R Z1513 u85 85) u89 89),Z5537,(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R (R Z2317 u37 37) u41 41),(R (R (R Z6756 u37 37) u74 74) u101 101),(R (R Z2317 u37 37) u41 41),(R (R Z2317 u37 37) u41 41)⟩,Z3254⟩,⟨⟨Z697,Z4763,Z697,Z697⟩,⟨(R u96 Z1654 96),Z5760,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2478 112),Z7135,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3436⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3710,(R (R Z164 u2 2) u3 3),(R (R Z164 u2 2) u3 3)⟩,⟨(R u21 Z1058 21),Z5105,(R u21 Z1058 21),(R u21 Z1058 21)⟩,⟨Z2002,Z6109,Z2002,Z2002⟩,⟨(R Z2866 u54 54),(R (R (R Z7709 u37 37) u89 89) u101 101),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z329,Z3880,Z329,Z329⟩,⟨(R (R Z1358 u74 74) u89 89),Z5280,(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2197,(R (R (R Z6504 u37 37) u89 89) u101 101),Z2197,Z2197⟩,Z3082⟩,⟨⟨Z580,Z4371,Z580,Z580⟩,⟨(R u96 Z1548 96),Z5583,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2362 48),(R (R Z6862 u37 37) u101 101),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3318⟩,⟨⟨Z742,Z4848,Z742,Z742⟩,⟨(R (R Z1759 u97 97) u114 114),Z5833,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,⟨Z2647,(R Z7206 u74 74),Z2647,Z2647⟩,Z3488⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3769,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u118 Z1140 118),Z5143,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u48 Z2038 48),(R Z6174 u74 74),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z2965,(R (R Z7775 u37 37) u101 101),Z2965,Z2965⟩⟩,⟨⟨Z359,Z4039,Z359,Z359⟩,⟨(R u32 Z1414 32),Z5369,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u105 Z2229 105),(R (R Z6570 u37 37) u101 101),(R u105 Z2229 105),(R u105 Z2229 105)⟩,Z3121⟩,⟨⟨Z628,Z4535,Z628,Z628⟩,⟨(R u32 Z1581 32),Z5679,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2404 48),(R (R Z7012 u37 37) u101 101),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3341⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4910,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1821,Z5870,Z1821,Z1821⟩,⟨Z2681,(R (R Z7299 u37 37) u101 101),Z2681,Z2681⟩,Z3528⟩⟩,⟨⟨⟨Z267,Z3831,Z267,Z267⟩,⟨(R u32 Z1215 32),Z5186,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u112 Z2074 112),Z6240,(R u112 Z2074 112),(R u112 Z2074 112)⟩,(R Z2998 u114 114)⟩,⟨⟨Z472,Z4103,Z472,Z472⟩,⟨(R u96 Z1456 96),Z5427,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2261 48),(R (R Z6628 u37 37) u101 101),(R u48 Z2261 48),(R u48 Z2261 48)⟩,(R Z3180 u54 54)⟩,⟨⟨Z665,Z4699,Z665,Z665⟩,⟨(R u32 Z1633 32),Z5724,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2436 112),(R Z7071 u89 89),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3399⟩,⟨⟨Z923,Z5001,Z923,Z923⟩,⟨Z1854,Z5970,Z1854,Z1854⟩,⟨(R u118 (R Z2781 u114 114) 118),(R (R Z7453 u37 37) u101 101),(R u118 (R Z2781 u114 114) 118),(R u118 (R Z2781 u114 114) 118)⟩,Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3671,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u83 Z1019 83),Z5070,(R u83 Z1019 83),(R u83 Z1019 83)⟩,⟨(R u118 Z1966 118),Z6046,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨Z2829,(R (R Z7544 u37 37) u101 101),Z2829,Z2829⟩⟩,⟨⟨Z299,Z3868,Z299,Z299⟩,⟨Z1315,Z5259,Z1315,Z1315⟩,⟨Z2155,Z6344,Z2155,Z2155⟩,(R Z3046 u115 115)⟩,⟨⟨Z545,Z4203,Z545,Z545⟩,⟨(R (R Z1518 u85 85) u89 89),Z5550,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨(R u105 Z2333 105),(R Z6830 u89 89),(R u105 Z2333 105),(R u105 Z2333 105)⟩,Z3261⟩,⟨⟨(R Z719 u74 74),Z4775,(R Z719 u74 74),(R Z719 u74 74)⟩,⟨(R u96 Z1658 96),Z5771,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2482 112),Z7143,(R u112 Z2482 112),(R u112 Z2482 112)⟩,Z3447⟩⟩,⟨⟨⟨Z182,Z3733,Z182,Z182⟩,⟨(R u21 (R Z1065 u17 17) 21),Z5114,(R u21 (R Z1065 u17 17) 21),(R u21 (R Z1065 u17 17) 21)⟩,⟨Z2021,Z6116,Z2021,Z2021⟩,⟨(R u118 Z2878 118),(R (R Z7733 u37 37) u101 101),(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z341,Z3886,Z341,Z341⟩,⟨Z1373,Z5298,Z1373,Z1373⟩,⟨Z2208,(R Z6528 u89 89),Z2208,Z2208⟩,Z3099⟩,⟨⟨Z591,Z4435,Z591,Z591⟩,⟨(R u96 Z1558 96),Z5592,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u112 Z2376 112),(R Z6908 u74 74),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3322⟩,⟨⟨Z748,Z4860,Z748,Z748⟩,⟨Z1765,Z5848,Z1765,Z1765⟩,⟨(R (R Z2651 u50 50) u51 51),(R (R Z7247 u74 74) u89 89),(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩,Z3495⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),Z3793,(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u21 Z1164 21),Z5147,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨(R u48 Z2045 48),(R (R Z6190 u74 74) u89 89),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z2976,(R (R Z7807 u37 37) u101 101),Z2976,Z2976⟩⟩,⟨⟨Z378,Z4055,Z378,Z378⟩,⟨(R u32 Z1425 32),Z5381,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2233,Z6580,Z2233,Z2233⟩,Z3135⟩,⟨⟨Z638,Z4571,Z638,Z638⟩,⟨(R u96 Z1601 96),Z5697,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2408 48),(R Z7038 u74 74),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3357⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4924,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1834,Z5879,Z1834,Z1834⟩,⟨(R u118 (R u113 Z2708 113) 118),(R (R Z7362 u37 37) u101 101),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩,Z3540⟩⟩,⟨⟨⟨Z277,Z3848,Z277,Z277⟩,⟨(R u32 Z1221 32),Z5203,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u105 Z2113 105),Z6270,(R u105 Z2113 105),(R u105 Z2113 105)⟩,Z3009⟩,⟨⟨(R (R Z481 u2 2) u9 9),Z4119,(R (R Z481 u2 2) u9 9),(R (R Z481 u2 2) u9 9)⟩,⟨Z1472,Z5464,Z1472,Z1472⟩,⟨(R u112 Z2274 112),Z6708,(R u112 Z2274 112),(R u112 Z2274 112)⟩,(R u118 Z3189 118)⟩,⟨⟨Z669,Z4723,Z669,Z669⟩,⟨(R u32 Z1642 32),Z5731,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2458 48),Z7076,(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3417⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z5015,(R (R Z933 u81 81) u114 114),(R (R Z933 u81 81) u114 114)⟩,⟨Z1859,Z5994,Z1859,Z1859⟩,⟨(R u118 (R Z2786 u114 114) 118),(R (R Z7464 u37 37) u101 101),(R u118 (R Z2786 u114 114) 118),(R u118 (R Z2786 u114 114) 118)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3677,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u83 Z1024 83),Z5078,(R u83 Z1024 83),(R u83 Z1024 83)⟩,⟨(R u118 Z1970 118),Z6080,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R Z2836 u115 115),(R (R (R Z7689 u37 37) u89 89) u101 101),(R Z2836 u115 115),(R Z2836 u115 115)⟩⟩,⟨⟨Z308,Z3872,Z308,Z308⟩,⟨Z1327,Z5263,Z1327,Z1327⟩,⟨Z2162,(R (R Z6372 u37 37) u101 101),Z2162,Z2162⟩,(R Z3051 u115 115)⟩,⟨⟨(R Z559 u67 67),Z4239,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1523 32),Z5563,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2348,(R (R Z6840 u37 37) u101 101),Z2348,Z2348⟩,(R u48 (R u32 Z3280 32) 48)⟩,⟨⟨Z724,Z4803,Z724,Z724⟩,⟨(R Z1734 u2 2),Z5787,(R Z1734 u2 2),(R Z1734 u2 2)⟩,⟨(R u112 Z2487 112),(R (R Z7149 u37 37) u101 101),(R u112 Z2487 112),(R u112 Z2487 112)⟩,Z3455⟩⟩,⟨⟨⟨Z186,Z3759,Z186,Z186⟩,⟨(R u21 Z1098 21),Z5127,(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨(R Z2025 u101 101),(R (R Z6138 u37 37) u101 101),(R Z2025 u101 101),(R Z2025 u101 101)⟩,⟨(R u113 (R u105 Z2927 105) 113),(R (R Z7745 u37 37) u101 101),(R u113 (R u105 Z2927 105) 113),(R u113 (R u105 Z2927 105) 113)⟩⟩,⟨⟨(R Z348 u67 67),Z3991,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R Z1385 u19 19),Z5306,(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u105 Z2217 105),(R (R Z6537 u37 37) u101 101),(R u105 Z2217 105),(R u105 Z2217 105)⟩,Z3104⟩,⟨⟨(R Z614 u74 74),Z4451,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨Z1570,Z5640,Z1570,Z1570⟩,⟨(R u112 Z2386 112),(R (R Z6938 u37 37) u101 101),(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3326⟩,⟨⟨Z763,Z4865,Z763,Z763⟩,⟨(R (R Z1791 u3 3) u51 51),Z5859,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨Z2673,(R Z7262 u74 74),Z2673,Z2673⟩,Z3514⟩⟩,⟨⟨⟨(R u65 Z231 65),Z3820,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u83 Z1191 83),Z5164,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨(R u112 Z2058 112),(R (R (R Z6202 u37 37) u74 74) u101 101),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z2984,(R (R Z7815 u37 37) u101 101),Z2984,Z2984⟩⟩,⟨⟨Z401,Z4071,Z401,Z401⟩,⟨(R u32 Z1432 32),Z5411,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2243 48),(R (R Z6614 u37 37) u101 101),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3152⟩,⟨⟨Z645,Z4603,Z645,Z645⟩,⟨(R u96 Z1605 96),Z5706,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u112 Z2428 112),(R (R (R Z7045 u37 37) u74 74) u101 101),(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3384⟩,⟨⟨Z883,Z4931,Z883,Z883⟩,⟨Z1845,Z5943,Z1845,Z1845⟩,⟨(R u118 Z2764 118),(R (R Z7375 u37 37) u101 101),(R u118 Z2764 118),(R u118 Z2764 118)⟩,Z3559⟩⟩,⟨⟨⟨Z286,Z3854,Z286,Z286⟩,⟨(R u96 Z1236 96),Z5225,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u105 Z2122 105),Z6290,(R u105 Z2122 105),(R u105 Z2122 105)⟩,(R (R Z3023 u51 51) u57 57)⟩,⟨⟨Z518,Z4139,Z518,Z518⟩,⟨(R u21 Z1481 21),Z5508,(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2281 112),Z6733,(R u112 Z2281 112),(R u112 Z2281 112)⟩,(R u118 Z3202 118)⟩,⟨⟨Z677,Z4743,Z677,Z677⟩,⟨(R u96 Z1646 96),Z5745,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2468 48),(R Z7118 u89 89),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3424⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z5056,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨Z1866,Z6006,Z1866,Z1866⟩,⟨Z2795,Z7485,Z2795,Z2795⟩,Z3637⟩⟩⟩,⟨⟨⟨⟨Z160,Z3686,Z160,Z160⟩,⟨(R u21 Z1044 21),Z5095,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z1996,Z6094,Z1996,Z1996⟩,⟨Z2847,(R Z7702 u89 89),Z2847,Z2847⟩⟩,⟨⟨Z320,Z3876,Z320,Z320⟩,⟨(R (R Z1354 u74 74) u89 89),Z5267,(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u105 Z2168 105),Z6392,(R u105 Z2168 105),(R u105 Z2168 105)⟩,Z3075⟩,⟨⟨(R Z564 u67 67),Z4275,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1533 32),Z5570,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R u48 Z2352 48),(R (R Z6857 u37 37) u101 101),(R u48 Z2352 48),(R u48 Z2352 48)⟩,(R u112 (R u96 Z3306 96) 112)⟩,⟨⟨Z738,Z4828,Z738,Z738⟩,⟨Z1749,Z5813,Z1749,Z1749⟩,⟨(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),Z7162,(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115),(R (R (R u113 (R (R Z2521 u81 81) u97 97) 113) u114 114) u115 115)⟩,Z3463⟩⟩,⟨⟨⟨(R Z190 u67 67),Z3763,(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R Z1121 u54 54),Z5138,(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨(R Z2029 u101 101),Z6160,(R Z2029 u101 101),(R Z2029 u101 101)⟩,⟨Z2946,(R (R Z7770 u37 37) u101 101),Z2946,Z2946⟩⟩,⟨⟨Z353,Z4011,Z353,Z353⟩,⟨(R u83 Z1404 83),Z5362,(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2224,Z6548,Z2224,Z2224⟩,Z3109⟩,⟨⟨Z620,Z4503,Z620,Z620⟩,⟨(R u32 Z1577 32),Z5658,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2390 112),(R (R Z6993 u37 37) u101 101),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3333⟩,⟨⟨Z773,Z4875,Z773,Z773⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),Z5866,(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,⟨(R (R Z2677 u114 114) u115 115),(R (R (R Z7269 u37 37) u74 74) u101 101),(R (R Z2677 u114 114) u115 115),(R (R Z2677 u114 114) u115 115)⟩,Z3521⟩⟩,⟨⟨⟨Z251,Z3827,Z251,Z251⟩,⟨(R u32 Z1203 32),Z5178,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u112 Z2067 112),(R Z6224 u74 74),(R u112 Z2067 112),(R u112 Z2067 112)⟩,(R Z2993 u114 114)⟩,⟨⟨(R u65 Z443 65),Z4087,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u96 Z1446 96),Z5417,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R u48 Z2254 48),(R (R Z6622 u37 37) u101 101),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3156⟩,⟨⟨Z652,Z4639,Z652,Z652⟩,⟨(R u32 Z1627 32),Z5714,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2432 112),Z7053,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3393⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4979,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1850,Z5958,Z1850,Z1850⟩,⟨(R u118 Z2774 118),(R Z7435 u89 89),(R u118 Z2774 118),(R u118 Z2774 118)⟩,Z3572⟩⟩,⟨⟨⟨Z290,Z3859,Z290,Z290⟩,⟨(R u96 Z1244 96),Z5237,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u105 (R Z2131 u97 97) 105),(R (R Z6317 u37 37) u101 101),(R u105 (R Z2131 u97 97) 105),(R u105 (R Z2131 u97 97) 105)⟩,Z3029⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4159,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨Z1485,Z5519,Z1485,Z1485⟩,⟨Z2295,Z6742,Z2295,Z2295⟩,Z3228⟩,⟨⟨Z690,Z4757,Z690,Z690⟩,⟨(R u96 Z1650 96),Z5749,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2474 112),(R Z7126 u89 89),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3430⟩,⟨⟨Z1001,Z5062,Z1001,Z1001⟩,⟨Z1870,Z6020,Z1870,Z1870⟩,⟨(R Z2809 u51 51),Z7530,(R Z2809 u51 51),(R Z2809 u51 51)⟩,Z3644⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p31423 ok31423)
