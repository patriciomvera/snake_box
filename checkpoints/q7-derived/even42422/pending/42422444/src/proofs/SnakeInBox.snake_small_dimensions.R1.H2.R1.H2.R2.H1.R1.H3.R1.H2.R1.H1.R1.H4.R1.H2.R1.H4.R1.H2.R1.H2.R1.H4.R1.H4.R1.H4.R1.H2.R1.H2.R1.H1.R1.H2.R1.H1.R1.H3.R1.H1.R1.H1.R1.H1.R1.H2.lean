import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s36662 : Store4 := (node (node (node (node (node (node (lf 1138823) (lf 734173610343907344) (lf 1126029659147812972) (lf 1138823)) (node (lf 4228243471) (lf 7600842268271616311320) (lf 4228243471) (lf 4228243471)) (node (lf 5302214727) (lf 1080976069211586636) (lf 5302214727) (lf 5302214727)) (node (lf 138554908508340) (lf 1157560360539963508) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 1098968479367594020) (lf 43432789811215)) (node (lf 1515577) (lf 7379535385880762466334) (lf 1515577) (lf 1515577)) (node (lf 1108007568621101254) (lf 1157562552315494408) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 114852675792889672121417788) (lf 1044950571398529032) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 120409073901723) (lf 100066497855542) (lf 1098987168514752550) (lf 120409073901723)) (node (lf 12819226783) (lf 927836089694666796) (lf 12819226783) (lf 12819226783)) (node (lf 14967038159) (lf 17248698516) (lf 14967038159) (lf 14967038159)) (node (lf 3522847) (lf 9002893890470824935436) (lf 3522847) (lf 3522847))) (node (node (lf 1324114369164148775) (lf 7895909104260166680592) (lf 1324114369164148775) (lf 1324114369164148775)) (node (lf 57729796874309) (lf 927841587252805686) (lf 57729796874309) (lf 57729796874309)) (node (lf 16846250187) (lf 1157554857613033508) (lf 16846250187) (lf 16846250187)) (node (lf 3424599) (lf 1062964970310696974) (lf 3424599) (lf 3424599)))) (node (node (node (lf 1188989886728962057) (lf 878288798956634136) (lf 108862657576996) (lf 1188989886728962057)) (node (lf 7583703057) (lf 1134990677437808664) (lf 7583703057) (lf 7583703057)) (node (lf 5436465225) (lf 1080980467258097748) (lf 5436465225) (lf 5436465225)) (node (lf 113039213253971786519593014) (lf 9002650693891923230728) (lf 113039213253971786519593014) (lf 113039213253971786519593014))) (node (node (lf 113811198697607) (lf 963862690173468712) (lf 1126007669317910596) (lf 113811198697607)) (node (lf 833265998702641304) (lf 8855220874082240544808) (lf 833265998702641304) (lf 833265998702641304)) (node (lf 14564368585) (lf 1157532865769537548) (lf 14564368585) (lf 14564368585)) (node (lf 1056893) (lf 8707502790911056789516) (lf 1056893) (lf 1056893))) (node (node (lf 103914386137229) (lf 963880282359513160) (lf 1126015368717877316) (lf 103914386137229)) (node (lf 2105533) (lf 7600896323561772761134) (lf 2105533) (lf 2105533)) (node (lf 942183) (lf 13154656324) (lf 942183) (lf 942183)) (node (lf 3162411) (lf 115458654191630) (lf 3162411) (lf 3162411))) (node (node (lf 128104447385737) (lf 774698309201002512) (lf 128104447385737) (lf 128104447385737)) (node (lf 128107668906121) (lf 8855364999165921312826) (lf 128107668906121) (lf 128107668906121)) (node (lf 139104127393965) (lf 134151224066086) (lf 139104127393965) (lf 139104127393965)) (node (lf 3309923) (lf 15570468968) (lf 3309923) (lf 3309923)))) (node (node (node (lf 9597722763) (lf 981874339165716504) (lf 14094467140) (lf 9597722763)) (node (lf 942133) (lf 819740902544556060) (lf 942133) (lf 942133)) (node (lf 64327672045637) (lf 1135039055949430896) (lf 64327672045637) (lf 64327672045637)) (node (lf 113643749955258445950812216) (lf 108860778528776) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 97316510998665) (lf 1135001675037114412) (lf 1099008061786194028) (lf 97316510998665)) (node (lf 4094074909) (lf 9298059825442386935848) (lf 4094074909) (lf 4094074909)) (node (lf 138003407855819) (lf 141297580097550) (lf 138003407855819) (lf 138003407855819)) (node (lf 3178761) (lf 127552744914956) (lf 3178761) (lf 3178761))) (node (node (lf 999903581619609754) (lf 113260637438030) (lf 9003056054142271029322) (lf 999903581619609754)) (node (lf 178125984563269) (lf 8043708253324154880046) (lf 178125984563269) (lf 178125984563269)) (node (lf 843815) (lf 16510099574) (lf 843815) (lf 843815)) (node (lf 3473729) (lf 137448483930126) (lf 3473729) (lf 3473729))) (node (node (lf 3288702989) (lf 1080943083862753296) (lf 3288702989) (lf 3288702989)) (node (lf 129206375243915) (lf 8855355999663247949896) (lf 129206375243915) (lf 129206375243915)) (node (lf 1648386739695894574) (lf 909835981346619425) (lf 1648386739695894574) (lf 1648386739695894574)) (node (lf 3457393) (lf 115459727982628) (lf 3457393) (lf 3457393)))) (node (node (node (lf 95117487743115) (lf 89620667678748) (lf 15839412332) (lf 95117487743115)) (node (lf 846777897163456660) (lf 1080949680932519964) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1098997070630109332) (lf 10805641224) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 139105067163867) (lf 945846090828382216) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 10330573028833030774792) (lf 900818892459933748) (lf 945864784405381156) (lf 10330573028833030774792)) (node (lf 1564735) (lf 7527055302971760164908) (lf 1564735) (lf 1564735)) (node (lf 8389369933) (lf 1044923633766301710) (lf 8389369933) (lf 8389369933)) (node (lf 3408153) (lf 7453223273088327909388) (lf 3408153) (lf 3408153))) (node (node (lf 1315079681447624741) (lf 10939777144) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 113812943986823) (lf 819754096684089396) (lf 113812943986823) (lf 113812943986823)) (node (lf 66527500509225) (lf 141303083122796) (lf 66527500509225) (lf 66527500509225)) (node (lf 3457353) (lf 882783596853903374) (lf 3457353) (lf 3457353))) (node (node (lf 846773498580074636) (lf 7379409281792660979736) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 100344827939109294114947140) (lf 1135017065582624840) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 8255365235) (lf 1157562556744679498) (lf 8255365235) (lf 8255365235)) (node (lf 3187075) (lf 115462009684038) (lf 3187075) (lf 3187075))))) (node (node (node (node (lf 1597579) (lf 783715955024183312) (lf 11007115300) (lf 1597579)) (node (lf 104465417232526) (lf 819738703521300504) (lf 104465417232526) (lf 104465417232526)) (node (lf 5302214671) (lf 963883578411368526) (lf 5302214671) (lf 5302214671)) (node (lf 2023543) (lf 666609719791681544) (lf 2023543) (lf 2023543))) (node (node (lf 87420906365067) (lf 1134996726899245086) (lf 108861986488358) (lf 87420906365067)) (node (lf 8120639543) (lf 7600959365160463040542) (lf 8120639543) (lf 8120639543)) (node (lf 5973401673) (lf 141297177427980) (lf 5973401673) (lf 5973401673)) (node (lf 139105067180221) (lf 1126015364691345416) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 981886983952629915) (lf 900822190994817082) (lf 135254024044582) (lf 981886983952629915)) (node (lf 466993) (lf 981879285223211052) (lf 466993) (lf 466993)) (node (lf 761937) (lf 141303619944564) (lf 761937) (lf 761937)) (node (lf 3309861) (lf 9224263826554996965388) (lf 3309861) (lf 3309861))) (node (node (lf 22542605918217) (lf 6420178585559972954128) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135164195684672269221896) (lf 8855419040162426601526) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 68727060930605) (lf 107756703236129) (lf 68727060930605) (lf 68727060930605)) (node (lf 3318163) (lf 8707908115977032499214) (lf 3318163) (lf 3318163)))) (node (node (node (lf 92919001325703) (lf 878296495538143256) (lf 135250937036836) (lf 92919001325703)) (node (lf 16174686383) (lf 7379409283991684235292) (lf 16174686383) (lf 16174686383)) (node (lf 7583965261) (lf 1080981566769725526) (lf 7583965261) (lf 7583965261)) (node (lf 16577773750) (lf 738671711876317192) (lf 16577773750) (lf 16577773750))) (node (node (lf 7600842263877932630150) (lf 1134999476013858856) (lf 1098987171065266246) (lf 7600842263877932630150)) (node (lf 138001394393243) (lf 8855256902879259574312) (lf 138001394393243) (lf 138001394393243)) (node (lf 1794139) (lf 115459526590476) (lf 1794139) (lf 1794139)) (node (lf 2105585) (lf 84672328597516) (lf 2105585) (lf 2105585))) (node (node (lf 846764701413228684) (lf 109962102554696) (lf 1062964974068793414) (lf 846764701413228684)) (node (lf 1450145) (lf 9297996778346138517550) (lf 1450145) (lf 1450145)) (node (lf 1892515) (lf 13288611910) (lf 1892515) (lf 1892515)) (node (lf 3326251) (lf 1107966881724022798) (lf 3326251) (lf 3326251))) (node (node (lf 1044936280432255140) (lf 8855220860888101011472) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1044953874296242312) (lf 8855401027962940342330) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 1135037413930401964) (lf 141304022384678) (lf 1135037413930401964) (lf 1135037413930401964)) (node (lf 3228009) (lf 16778428538) (lf 3228009) (lf 3228009)))) (node (node (node (lf 13624270987) (lf 89620399243288) (lf 14094483526) (lf 13624270987)) (node (lf 942139) (lf 900805695837372444) (lf 942139) (lf 942139)) (node (lf 119311307530437) (lf 141300532297761) (lf 119311307530437) (lf 119311307530437)) (node (lf 69827377979507) (lf 134149546344456) (lf 69827377979507) (lf 69827377979507))) (node (node (lf 792721505079378056) (lf 837765199141748782) (lf 1126035157108605046) (lf 792721505079378056)) (node (lf 8389107741) (lf 927833890268758056) (lf 8389107741) (lf 8389107741)) (node (lf 1126021967331868874) (lf 88520215805966) (lf 1126021967331868874) (lf 1126021967331868874)) (node (lf 3244301) (lf 137448349712396) (lf 3244301) (lf 3244301))) (node (node (lf 270367) (lf 981902377450422358) (lf 1108013065775792232) (lf 270367)) (node (lf 954875284611965122) (lf 927837189206294574) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 16577798375) (lf 90170288537633) (lf 16577798375) (lf 16577798375)) (node (lf 3178821) (lf 891797398144729102) (lf 3178821) (lf 3178821))) (node (node (lf 7315234853) (lf 6420169582758764707864) (lf 7315234853) (lf 7315234853)) (node (lf 8634058123378647646346) (lf 8855365006862502707272) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7584161873) (lf 1044943976006484038) (lf 7584161873) (lf 7584161873)) (node (lf 3178869) (lf 1125990076729212964) (lf 3178869) (lf 3178869)))) (node (node (node (lf 112711552835723) (lf 878296495940796446) (lf 134155988795496) (lf 112711552835723)) (node (lf 1098981675319459988) (lf 7379454321087469649950) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 12618104422856315822150) (lf 1157532865501102088) (lf 12618104422856315822150) (lf 12618104422856315822150)) (node (lf 138555311341754) (lf 891787497707978760) (lf 138555311341754) (lf 138555311341754))) (node (node (lf 119309428007061) (lf 963869287243235380) (lf 1062964971787092004) (lf 119309428007061)) (node (lf 8523341883) (lf 783720901618548780) (lf 8523341883) (lf 8523341883)) (node (lf 6376087639) (lf 1157560353694859278) (lf 6376087639) (lf 6376087639)) (node (lf 3522841) (lf 9224110704167666089996) (lf 3522841) (lf 3522841))) (node (node (lf 1315079681447624741) (lf 5756068777307456864272) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127008023109831) (lf 927840487741177908) (lf 127008023109831) (lf 127008023109831)) (node (lf 13282196222757367775272) (lf 141303754211446) (lf 13282196222757367775272) (lf 13282196222757367775272)) (node (lf 3195211) (lf 1044913185855160334) (lf 3195211) (lf 3195211))) (node (node (lf 1062952877763625100) (lf 6862945483724127797272) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 112713566560397) (lf 9298086866831360507980) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727597867123) (lf 135254024134774) (lf 68727597867123) (lf 68727597867123)) (node (lf 3391869) (lf 1107994369917370438) (lf 3391869) (lf 3391869))))) (node (node (node (node (lf 13355835527) (lf 900809545336029200) (lf 13557252170) (lf 13355835527)) (node (lf 3288719405) (lf 900803496814116888) (lf 3288719405) (lf 3288719405)) (node (lf 122609439694991) (lf 9298239990318203011150) (lf 122609439694991) (lf 122609439694991)) (node (lf 69827109511223) (lf 945832896688652296) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 96216999387271) (lf 878297596123529256) (lf 135250265948198) (lf 96216999387271)) (node (lf 8120639529) (lf 1080950780041494558) (lf 8120639529) (lf 8120639529)) (node (lf 8120901717) (lf 141297580081164) (lf 8120901717) (lf 8120901717)) (node (lf 8523833463) (lf 9003074032256896827400) (lf 8523833463) (lf 8523833463))) (node (node (lf 1279055281669775372) (lf 981886984287633466) (lf 945864786552864836) (lf 1279055281669775372)) (node (lf 1564861) (lf 810743598894448686) (lf 1564861) (lf 1564861)) (node (lf 663585) (lf 2105498) (lf 663585) (lf 663585)) (node (lf 3227943) (lf 1108000966450266124) (lf 3227943) (lf 3227943))) (node (node (lf 57727112224777) (lf 7526983229984559317008) (lf 57727112224777) (lf 57727112224777)) (node (lf 128106595147973) (lf 100064014827574) (lf 128106595147973) (lf 128106595147973)) (node (lf 1639378441600868396) (lf 141300532297766) (lf 1639378441600868396) (lf 1639378441600868396)) (node (lf 3473761) (lf 9224480000436622770190) (lf 3473761) (lf 3473761)))) (node (node (node (lf 110511187435657) (lf 878300893584719896) (lf 13556596774) (lf 110511187435657)) (node (lf 11879653521) (lf 711654511084814364) (lf 11879653521) (lf 11879653521)) (node (lf 7583965201) (lf 1080983765390327898) (lf 7583965201) (lf 7583965201)) (node (lf 66528440393833) (lf 909808497716707336) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 1187857) (lf 819749701120606252) (lf 129756466200684) (lf 1187857)) (node (lf 1126004373065261210) (lf 9297996775047603634216) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 1558312547588472923) (lf 1157559254048997388) (lf 1558312547588472923) (lf 1558312547588472923)) (node (lf 3318163) (lf 115458654175244) (lf 3318163) (lf 3318163))) (node (node (lf 1288081174635479071) (lf 1080976071694614604) (lf 8707908146763358076998) (lf 1288081174635479071)) (node (lf 1614019) (lf 900815591039369262) (lf 1614019) (lf 1614019)) (node (lf 128658297077922) (lf 1720481) (lf 128658297077922) (lf 128658297077922)) (node (lf 3326259) (lf 9529769998) (lf 3326259) (lf 3326259))) (node (node (lf 8560118009301034107016) (lf 9297996761853464100880) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 181424653697099) (lf 981886981804605498) (lf 181424653697099) (lf 181424653697099)) (node (lf 7584145455) (lf 115461875572804) (lf 7584145455) (lf 7584145455)) (node (lf 3244397) (lf 108861987127366) (lf 3244397) (lf 3244397)))) (node (node (node (lf 24740957921293) (lf 774708756574732316) (lf 135253218738246) (lf 24740957921293)) (node (lf 7852171301) (lf 927827293601644572) (lf 7852171301) (lf 7852171301)) (node (lf 117112149942421) (lf 141303619682337) (lf 117112149942421) (lf 117112149942421)) (node (lf 68727731871803) (lf 882790198487318536) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 117110136316053) (lf 927848737299611694) (lf 1044925280483065892) (lf 117110136316053)) (node (lf 16980091067) (lf 9298140890235679752232) (lf 16980091067) (lf 16980091067)) (node (lf 1126020317460381850) (lf 1157532865903755278) (lf 1126020317460381850) (lf 1126020317460381850)) (node (lf 3244303) (lf 891797398010511372) (lf 3244303) (lf 3244303))) (node (node (lf 1319071) (lf 119857707204698) (lf 1126029663308562540) (lf 1319071)) (node (lf 1630279) (lf 8855419035764380090414) (lf 1630279) (lf 1630279)) (node (lf 1908841) (lf 107762945310788) (lf 1908841) (lf 1908841)) (node (lf 3293509) (lf 1107970180258906126) (lf 3293509) (lf 3293509))) (node (node (lf 90673421238059478307602444) (lf 7895909108658213191704) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 59928820162635) (lf 963880279473832008) (lf 59928820162635) (lf 59928820162635)) (node (lf 132507057856689) (lf 1157560357452955718) (lf 132507057856689) (lf 132507057856689)) (node (lf 3252619) (lf 127553281785894) (lf 3252619) (lf 3252619)))) (node (node (node (lf 112711552966797) (lf 878300893987373086) (lf 137455329034356) (lf 112711552966797)) (node (lf 4228309031) (lf 7822194193255813709854) (lf 4228309031) (lf 4228309031)) (node (lf 122609976631495) (lf 1157536164036034568) (lf 122609976631495) (lf 122609976631495)) (node (lf 138004414546106) (lf 945863683014688776) (lf 138004414546106) (lf 138004414546106))) (node (node (lf 7969822190145161560200) (lf 98966986276916) (lf 9076843009546522525732) (lf 7969822190145161560200)) (node (lf 4228243487) (lf 7527172396562072010796) (lf 4228243487) (lf 4228243487)) (node (lf 6376054863) (lf 10805788820) (lf 6376054863) (lf 6376054863)) (node (lf 3473693) (lf 1044912086343532556) (lf 3473693) (lf 3473693))) (node (node (lf 98967322140834) (lf 6862873421732043227152) (lf 98967322140834) (lf 98967322140834)) (node (lf 8486430125394151096454) (lf 1080962875072053300) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 132506789159081) (lf 141298250334244) (lf 132506789159081) (lf 132506789159081)) (node (lf 3342667) (lf 945863683417341966) (lf 3342667) (lf 3342667))) (node (node (lf 401455) (lf 7379472332187444281368) (lf 401455) (lf 401455)) (node (lf 112713499443340) (lf 8855401037858544992332) (lf 112713499443340) (lf 112713499443340)) (node (lf 66528305913909) (lf 1099005863232700520) (lf 66528305913909) (lf 66528305913909)) (node (lf 3506557) (lf 129756466151532) (lf 3506557) (lf 3506557))))) (node (node (node (node (lf 40133852274697) (lf 1134996725959720976) (lf 16510042230) (lf 40133852274697)) (node (lf 3288702993) (lf 963853891597418520) (lf 3288702993) (lf 3288702993)) (node (lf 113813011087502) (lf 1135020364251758670) (lf 113813011087502) (lf 113813011087502)) (node (lf 65428660084791) (lf 6051171642093026263048) (lf 65428660084791) (lf 65428660084791))) (node (node (lf 113811198713999) (lf 900812295390167080) (lf 1044942876025094212) (lf 113811198713999)) (node (lf 12416639129) (lf 6862972514117985091624) (lf 12416639129) (lf 12416639129)) (node (lf 8120901657) (lf 88520081588236) (lf 8120901657) (lf 8120901657)) (node (lf 8523800639) (lf 693632417335984140) (lf 8523800639) (lf 8523800639))) (node (node (lf 10478164998020239958028) (lf 102265521160250) (lf 9076707919149887209540) (lf 10478164998020239958028)) (node (lf 2105535) (lf 819750797746552878) (lf 2105535) (lf 2105535)) (node (lf 1826977) (lf 1318950) (lf 1826977) (lf 1826977)) (node (lf 3424553) (lf 84672328613902) (lf 3424553) (lf 3424553))) (node (node (lf 97318121808009) (lf 7379454313390888255504) (lf 97318121808009) (lf 97318121808009)) (node (lf 128106595147913) (lf 8043699252721969889338) (lf 128106595147913) (lf 128106595147913)) (node (lf 130307900154029) (lf 127554154201126) (lf 130307900154029) (lf 130307900154029)) (node (lf 3162467) (lf 13154549828) (lf 3162467) (lf 3162467)))) (node (node (node (lf 900803498022609030) (lf 900809545872900120) (lf 16375513126) (lf 900803498022609030)) (node (lf 3959873589) (lf 774704906270769180) (lf 3959873589) (lf 3959873589)) (node (lf 119860996235458) (lf 119855224127578) (lf 119860996235458) (lf 119860996235458)) (node (lf 66528440295481) (lf 1125981279830884360) (lf 66528440295481) (lf 66528440295481))) (node (node (lf 82209907429036952849055752) (lf 954857689941966892) (lf 1062977065743908968) (lf 82209907429036952849055752)) (node (lf 4094124085) (lf 7896107275837910876200) (lf 4094124085) (lf 4094124085)) (node (lf 122610245066907) (lf 10805690382) (lf 122610245066907) (lf 122610245066907)) (node (lf 3482023) (lf 9395552268) (lf 3482023) (lf 3482023))) (node (node (lf 122606218076303) (lf 112163273293900) (lf 1062964974337228874) (lf 122606218076303)) (node (lf 1613893) (lf 8043699246124900122670) (lf 1613893) (lf 1613893)) (node (lf 7047274567) (lf 15839010924) (lf 7047274567) (lf 7047274567)) (node (lf 3350935) (lf 127552879132686) (lf 3350935) (lf 3350935))) (node (node (lf 19998916652) (lf 8855364976076177129488) (lf 19998916652) (lf 19998916652)) (node (lf 129206509478091) (lf 1135009369001230394) (lf 129206509478091) (lf 129206509478091)) (node (lf 8523669551) (lf 1157554859760517188) (lf 8523669551) (lf 8523669551)) (node (lf 3309935) (lf 135250266194038) (lf 3309935) (lf 3309935)))) (node (node (node (lf 1207006483456327693) (lf 900809546141335580) (lf 134153975529546) (lf 1207006483456327693)) (node (lf 134702591025301) (lf 963856090620674076) (lf 134702591025301) (lf 134702591025301)) (node (lf 134704738771093) (lf 630578723279699976) (lf 134704738771093) (lf 134704738771093)) (node (lf 67627683373115) (lf 1062934183582466056) (lf 67627683373115) (lf 67627683373115))) (node (node (lf 116560313385109) (lf 1135002774548742190) (lf 7305793448880598712356) (lf 116560313385109)) (node (lf 12684992669) (lf 1080956278002286632) (lf 12684992669) (lf 12684992669)) (node (lf 6241869853) (lf 909815644944941070) (lf 6241869853) (lf 6241869853)) (node (lf 3457297) (lf 1098962980869931020) (lf 3457297) (lf 3457297))) (node (node (lf 1351843) (lf 131952335110256) (lf 9076861061328427384936) (lf 1351843)) (node (lf 1468229559387750471) (lf 1080959576537169966) (lf 1468229559387750471) (lf 1468229559387750471)) (node (lf 66527500754985) (lf 141300801421386) (lf 66527500754985) (lf 66527500754985)) (node (lf 3227975) (lf 945846091231035406) (lf 3227975) (lf 3227975))) (node (node (lf 103915460010125) (lf 6346391613663047041048) (lf 103915460010125) (lf 103915460010125)) (node (lf 59929625469003) (lf 981894678385999944) (lf 59929625469003) (lf 59929625469003)) (node (lf 1153054011597586608) (lf 1157552661139882058) (lf 1153054011597586608) (lf 1153054011597586608)) (node (lf 3449251) (lf 891820488291565636) (lf 3449251) (lf 3449251)))) (node (node (node (lf 918828892453707914) (lf 900809546275553310) (lf 891802896508174372) (lf 918828892453707914)) (node (lf 135252682408119) (lf 7822203200455068467230) (lf 135252682408119) (lf 135252682408119)) (node (lf 9076798002144061571270) (lf 1098966828892192776) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 68727732084797) (lf 9002902895471056437256) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 120407060603019) (lf 927841589735833654) (lf 1044942872669356070) (lf 120407060603019)) (node (lf 12819325103) (lf 918828890037256236) (lf 12819325103) (lf 12819325103)) (node (lf 8523603999) (lf 107762945261636) (lf 8523603999) (lf 8523603999)) (node (lf 3408159) (lf 1125976880844161036) (lf 3408159) (lf 3408159))) (node (node (lf 56628540203047) (lf 684626316653428752) (lf 56628540203047) (lf 56628540203047)) (node (lf 57729259987013) (lf 900819989085880374) (lf 57729259987013) (lf 57729259987013)) (node (lf 128108541313192) (lf 1157536165915082788) (lf 128108541313192) (lf 128108541313192)) (node (lf 3424597) (lf 8707773007988211138574) (lf 3424597) (lf 3424597))) (node (node (lf 385063) (lf 8043555118842196099096) (lf 385063) (lf 385063)) (node (lf 44535523139655) (lf 9298140910026889052236) (lf 44535523139655) (lf 44535523139655)) (node (lf 13724936101522781667380) (lf 1157562558757945448) (lf 13724936101522781667380) (lf 13724936101522781667380)) (node (lf 3506559) (lf 1099005862360285288) (lf 3506559) (lf 3506559)))))) (node (node (node (node (node (lf 1335431) (lf 878288798419763216) (lf 1108019658684809332) (lf 1335431)) (node (lf 104465417232526) (lf 7895990173451506008088) (lf 104465417232526) (lf 104465417232526)) (node (lf 43435743043599) (lf 1135019264605880396) (lf 43435743043599) (lf 43435743043599)) (node (lf 16443408564) (lf 1157562559563251828) (lf 16443408564) (lf 16443408564))) (node (node (lf 43433863553039) (lf 954870333990141982) (lf 1107975678622351396) (lf 43433863553039)) (node (lf 3825655861) (lf 7527109338470707314718) (lf 3825655861) (lf 3825655861)) (node (lf 1108007568553951430) (lf 639588115115261964) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 114852675792886373586534460) (lf 1062964969908043784) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 120409073868939) (lf 1135007172595253302) (lf 1126008766681628710) (lf 120409073868939)) (node (lf 860289795624386718) (lf 963864886713696300) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 14967038111) (lf 127553281785889) (lf 14967038111) (lf 14967038111)) (node (lf 3178789) (lf 9076680866765797359628) (lf 3178789) (lf 3178789))) (node (node (lf 1324114369164197927) (lf 702640715162943504) (lf 1324114369164197927) (lf 1324114369164197927)) (node (lf 57730333745221) (lf 954863185017077814) (lf 57730333745221) (lf 57730333745221)) (node (lf 137454793089226) (lf 1157559255659610148) (lf 137454793089226) (lf 137454793089226)) (node (lf 3359067) (lf 1098993767329726478) (lf 3359067) (lf 3359067)))) (node (node (node (lf 84122371432583) (lf 756694357796782104) (lf 111061680865316) (lf 84122371432583)) (node (lf 11879702701) (lf 6198817663272125448220) (lf 11879702701) (lf 11879702701)) (node (lf 7583965263) (lf 1135023662652391508) (lf 7583965263) (lf 7583965263)) (node (lf 113038991888536552793096246) (lf 9224011622776840503304) (lf 113038991888536552793096246) (lf 113038991888536552793096246))) (node (node (lf 113811198828687) (lf 981877088682983464) (lf 115462009733190) (lf 113811198828687)) (node (lf 1531963) (lf 783718702192640040) (lf 1531963) (lf 1531963)) (node (lf 14564368537) (lf 891801246301208588) (lf 14564368537) (lf 14564368537)) (node (lf 1056889) (lf 9002650696090946486284) (lf 1056889) (lf 1056889))) (node (node (lf 6936696433977169445004) (lf 1080973872671359048) (lf 9002920943954426413126) (lf 6936696433977169445004)) (node (lf 1515697) (lf 8043618181331607306286) (lf 1515697) (lf 1515697)) (node (lf 23757471846) (lf 17248583748) (lf 23757471846) (lf 23757471846)) (node (lf 3195179) (lf 1044916486940721166) (lf 3195179) (lf 3195179))) (node (node (lf 128104984289417) (lf 6862972500923845558288) (lf 128104984289417) (lf 128104984289417)) (node (lf 1044953874296258756) (lf 9298086856935755857978) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 1135039063399416012) (lf 141303619682342) (lf 1135039063399416012) (lf 1135039063399416012)) (node (lf 3342691) (lf 15838904428) (lf 3342691) (lf 3342691)))) (node (node (node (lf 10403029131) (lf 1080953530968047640) (lf 127556503011396) (lf 10403029131)) (node (lf 483383) (lf 837755300651417628) (lf 483383) (lf 483383)) (node (lf 1531274456747122756) (lf 138546921832568) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 113643749955258445145505848) (lf 111059801817096) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 6493974569610265067656) (lf 94568939765804) (lf 1108015261040951404) (lf 6493974569610265067656)) (node (lf 8389107765) (lf 900812292907139112) (lf 8389107765) (lf 8389107765)) (node (lf 120410684874907) (lf 738668406630522894) (lf 120410684874907) (lf 120410684874907)) (node (lf 3211529) (lf 129751768203276) (lf 3211529) (lf 3211529))) (node (node (lf 8191210140627843104910) (lf 963886879429279828) (lf 9076897073632771997770) (lf 8191210140627843104910)) (node (lf 178126521434181) (lf 8855364992568851546158) (lf 178126521434181) (lf 178126521434181)) (node (lf 7986798663) (lf 17248993398) (lf 7986798663) (lf 7986798663)) (node (lf 3506497) (lf 738675010813853710) (lf 3506497) (lf 3506497))) (node (node (lf 7315267629) (lf 79173293899792) (lf 7315267629) (lf 7315267629)) (node (lf 8634058124478226456770) (lf 918844283200045128) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1974385) (lf 909835987185123398) (lf 1974385) (lf 1974385)) (node (lf 3482023) (lf 1044925283436396580) (lf 3482023) (lf 3482023)))) (node (node (node (lf 112709673787531) (lf 756694358199435294) (lf 16376283252) (lf 112709673787531)) (node (lf 1098981675520925860) (lf 85770363666460) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 1098997070629994644) (lf 141297580048392) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 139105067032763) (lf 8560027915313891016712) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 10330573028833030774792) (lf 918833290969448500) (lf 8560181053094384680996) (lf 10330573028833030774792)) (node (lf 4228341815) (lf 7600842279266732589100) (lf 4228341815) (lf 4228341815)) (node (lf 6241755165) (lf 1157552657113350158) (lf 6241755165) (lf 6241755165)) (node (lf 3424537) (lf 945846091096817676) (lf 3424537) (lf 3424537))) (node (node (lf 160531650773029) (lf 13087260792) (lf 160531650773029) (lf 160531650773029)) (node (lf 127008023060679) (lf 7527172400960118521908) (lf 127008023060679) (lf 127008023060679)) (node (lf 13282196226605860044872) (lf 134151224377460) (lf 13282196226605860044872) (lf 13282196226605860044872)) (node (lf 3490121) (lf 891790796242862094) (lf 3490121) (lf 3490121))) (node (node (lf 1062952877965025444) (lf 8043492068447412797464) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 100344237589254090412032012) (lf 109959619477576) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 974963) (lf 141302815146088) (lf 974963) (lf 974963)) (node (lf 3219847) (lf 1044943975134068806) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 106663500660870) (lf 810737552788455440) (lf 1261606) (lf 106663500660870)) (node (lf 104465417232526) (lf 7379535382582227583000) (lf 104465417232526) (lf 104465417232526)) (node (lf 5302181903) (lf 9298140911126400680014) (lf 5302181903) (lf 5302181903)) (node (lf 69827109511283) (lf 76974940848136) (lf 69827109511283) (lf 69827109511283))) (node (node (lf 96216999387275) (lf 89620801896478) (lf 14094123046) (lf 96216999387275)) (node (lf 3825639449) (lf 900806795349000222) (lf 3825639449) (lf 3825639449)) (node (lf 8120901719) (lf 10805673996) (lf 8120901719) (lf 8120901719)) (node (lf 1153060609606975676) (lf 8707908112678497615880) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 981886983818403978) (lf 927843788759089210) (lf 1062977062656868390) (lf 981886983818403978)) (node (lf 466977) (lf 1080958477025542188) (lf 466977) (lf 466977)) (node (lf 761889) (lf 141303754162294) (lf 761889) (lf 761889)) (node (lf 3326245) (lf 1044950571666964492) (lf 3326245) (lf 3326245))) (node (node (lf 57727112241189) (lf 6641539514444890226704) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 981884782781349942) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 62129722466349) (lf 107762944606246) (lf 62129722466349) (lf 62129722466349)) (node (lf 3375457) (lf 9003056021156922195982) (lf 3375457) (lf 3375457)))) (node (node (node (lf 110511187370119) (lf 783715955561054232) (lf 137449960325156) (lf 110511187370119)) (node (lf 11879686313) (lf 7526983236581629083676) (lf 11879686313) (lf 11879686313)) (node (lf 5436448785) (lf 1135024762164019286) (lf 5436448785) (lf 5436448785)) (node (lf 16577642678) (lf 81372987572232) (lf 16577642678) (lf 16577642678))) (node (node (lf 7600842271574581174410) (lf 92369916510248) (lf 1107994370320023622) (lf 7600842271574581174410)) (node (lf 138001528610971) (lf 819747499211669544) (lf 138001528610971) (lf 138001528610971)) (node (lf 67626206978123) (lf 141301338177548) (lf 67626206978123) (lf 67626206978123)) (node (lf 3187075) (lf 738671712144752652) (lf 3187075) (lf 3187075))) (node (node (lf 846764701413179532) (lf 109964250038344) (lf 1098993771087822918) (lf 846764701413179532)) (node (lf 2105521) (lf 837765196658720814) (lf 2105521) (lf 2105521)) (node (lf 1925315) (lf 17248600134) (lf 1925315) (lf 1925315)) (node (lf 3391789) (lf 1125981280233537550) (lf 3391789) (lf 3391789))) (node (node (lf 1044931881915941000) (lf 783705508455759888) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1663051) (lf 8855419042361449857082) (lf 1663051) (lf 1663051)) (node (lf 1135039063399170220) (lf 1157533969039278148) (lf 1135039063399170220) (lf 1135039063399170220)) (node (lf 3309929) (lf 90170289455140) (lf 3309929) (lf 3309929)))) (node (node (node (lf 13624369291) (lf 734173611149213724) (lf 127556637229126) (lf 13624369291)) (node (lf 1378164162030911540) (lf 7822338307344378200092) (lf 1378164162030911540) (lf 1378164162030911540)) (node (lf 134704738771155) (lf 141300800765985) (lf 134704738771155) (lf 134704738771155)) (node (lf 69827377979483) (lf 135249057988616) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 792721505079361672) (lf 900815593925050414) (lf 882795691481808932) (lf 792721505079361672)) (node (lf 12685107381) (lf 927833890671411240) (lf 12685107381) (lf 12685107381)) (node (lf 999919527894007962) (lf 141296773939214) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3293453) (lf 738675010679635980) (lf 3293453) (lf 3293453))) (node (node (lf 270365) (lf 117658683899990) (lf 1126027464285306984) (lf 270365)) (node (lf 112163609419970) (lf 8855401021365870575662) (lf 112163609419970) (lf 112163609419970)) (node (lf 15638257863) (lf 10805788710) (lf 15638257863) (lf 15638257863)) (node (lf 3195205) (lf 115459056844814) (lf 3195205) (lf 3195205))) (node (node (lf 7315365933) (lf 6862891440528599253016) (lf 7315365933) (lf 7315365933)) (node (lf 8634058124478159274122) (lf 927851482454802504) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 7584161841) (lf 1157552660871446598) (lf 7584161841) (lf 7584161841)) (node (lf 3277173) (lf 107762072191014) (lf 3277173) (lf 3277173)))) (node (node (node (lf 95118293082253) (lf 783715955963707422) (lf 135255500439656) (lf 95118293082253)) (node (lf 9002857885867424645268) (lf 6641602572536254922782) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 119311441748167) (lf 891801246032773128) (lf 119311441748167) (lf 119311441748167)) (node (lf 138555311210682) (lf 115457848033288) (lf 138555311210682) (lf 138555311210682))) (node (node (lf 828750302635262088) (lf 1080962877555081268) (lf 1098993768806121508) (lf 828750302635262088)) (node (lf 4228309039) (lf 819749698637578284) (lf 4228309039) (lf 4228309039)) (node (lf 6376087631) (lf 1157562552718147598) (lf 6376087631) (lf 6376087631)) (node (lf 3375389) (lf 882782497342275596) (lf 3375389) (lf 3375389))) (node (node (lf 99517413531813) (lf 5829855753602429288464) (lf 99517413531813) (lf 99517413531813)) (node (lf 127008023044231) (lf 963869284760207412) (lf 127008023044231) (lf 127008023044231)) (node (lf 132506789404873) (lf 141304022646906) (lf 132506789404873) (lf 132506789404873)) (node (lf 3244363) (lf 1098956382188912654) (lf 3244363) (lf 3244363))) (node (node (lf 8707709976289488437388) (lf 7379454317788934766616) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130305886871693) (lf 927853681880711244) (lf 130305886871693) (lf 130305886871693)) (node (lf 64329148440629) (lf 141303754670198) (lf 64329148440629) (lf 64329148440629)) (node (lf 3416479) (lf 1126008768426885190) (lf 3416479) (lf 3416479))))) (node (node (node (node (lf 108861181722759) (lf 918823943845543952) (lf 1720474) (lf 108861181722759)) (node (lf 3288719401) (lf 918817895323631640) (lf 3288719401) (lf 3288719401)) (node (lf 122609439662223) (lf 1080977168723214414) (lf 122609439662223) (lf 122609439662223)) (node (lf 66528440148023) (lf 8559919828922833928200) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 113809185431687) (lf 810740302842593320) (lf 137449289236518) (lf 113809185431687)) (node (lf 8120639513) (lf 1080950780444147742) (lf 8120639513) (lf 8120639513)) (node (lf 5973385241) (lf 738667307118895116) (lf 5973385241) (lf 5973385241)) (node (lf 8523833439) (lf 9224479997138087886856) (lf 8523833439) (lf 8523833439))) (node (node (lf 1279072873855819788) (lf 1080966176089964602) (lf 9002902928456405270596) (lf 1279072873855819788)) (node (lf 1564857) (lf 6863008546213539004462) (lf 1564857) (lf 1564857)) (node (lf 106390194915959185433296928) (lf 11006148641) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (node (lf 3309863) (lf 1126015364959780876) (lf 3309863) (lf 3309863))) (node (node (lf 57728185999369) (lf 7822131135164449013776) (lf 57728185999369) (lf 57728185999369)) (node (lf 110514274869385) (lf 1135007170112225334) (lf 110514274869385) (lf 110514274869385)) (node (lf 1639371844329504812) (lf 141300800765990) (lf 1639371844329504812) (lf 1639371844329504812)) (node (lf 3490145) (lf 1261716) (lf 3490145) (lf 3490145)))) (node (node (node (lf 110512261177481) (lf 819744752580083736) (lf 1720358) (lf 110512261177481)) (node (lf 16174686377) (lf 711654511487467548) (lf 16174686377) (lf 16174686377)) (node (lf 120410953392339) (lf 9298239996915272777818) (lf 120410953392339) (lf 120410953392339)) (node (lf 66528440393817) (lf 115458654142472) (lf 66528440393817) (lf 66528440393817))) (node (node (lf 9346855575561) (lf 837764099630121004) (lf 134154512711796) (lf 9346855575561)) (node (lf 137451571470490) (lf 837761898123837480) (lf 137451571470490) (lf 137451571470490)) (node (lf 12765696389844770185290) (lf 1157560353560641548) (lf 12765696389844770185290) (lf 12765696389844770185290)) (node (lf 3350935) (lf 1062930885316018188) (lf 3350935) (lf 3350935))) (node (node (lf 10551960982613844549646) (lf 112161125761100) (lf 9003074066341757288518) (lf 10551960982613844549646)) (node (lf 1630403) (lf 900815591442022446) (lf 1630403) (lf 1630403)) (node (lf 1892455) (lf 2105554) (lf 1892455) (lf 1892455)) (node (lf 3391797) (lf 107761669537806) (lf 3391797) (lf 3391797))) (node (node (lf 3959808045) (lf 7600959357463881646096) (lf 3959808045) (lf 3959808045)) (node (lf 181425459003467) (lf 1080966173204283450) (lf 181425459003467) (lf 181425459003467)) (node (lf 8523751503) (lf 115461875310660) (lf 8523751503) (lf 8523751503)) (node (lf 3211631) (lf 127553684799592) (lf 3211631) (lf 3211631)))) (node (node (node (lf 42333143965709) (lf 783715955829489692) (lf 137452242026566) (lf 42333143965709)) (node (lf 11363716799950966136868) (lf 9298113862040845713436) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 134704470319253) (lf 141303753916449) (lf 134704470319253) (lf 134704470319253)) (node (lf 69827243696219) (lf 891797397742075912) (lf 69827243696219) (lf 69827243696219))) (node (node (lf 117110136348821) (lf 954858789453594670) (lf 1062939679260983332) (lf 117110136348821)) (node (lf 12685058221) (lf 981877086199955496) (lf 12685058221) (lf 12685058221)) (node (lf 6241869909) (lf 891790796242821134) (lf 6241869909) (lf 6241869909)) (node (lf 3375377) (lf 115459056828428) (lf 3375377) (lf 3375377))) (node (node (lf 1319069) (lf 131952335061104) (lf 1108019662845558900) (lf 1319069)) (node (lf 47834058006599) (lf 981880384734838830) (lf 47834058006599) (lf 47834058006599)) (node (lf 66528037642343) (lf 141300398768196) (lf 66528037642343) (lf 66528037642343)) (node (lf 3342661) (lf 738668406764765198) (lf 3342661) (lf 3342661))) (node (node (lf 97318390243469) (lf 8855139800492854706200) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458688581) (lf 8855419050058031251528) (lf 51132458688581) (lf 51132458688581)) (node (lf 140753663525096) (lf 1157562556476244038) (lf 140753663525096) (lf 140753663525096)) (node (lf 3277175) (lf 134150351650854) (lf 3277175) (lf 3277175)))) (node (node (node (lf 774704907479523466) (lf 819744752982736926) (lf 137455463252086) (lf 774704907479523466)) (node (lf 7986405415) (lf 8855211861385427648542) (lf 7986405415) (lf 7986405415)) (node (lf 135804653068499) (lf 1044923633363648520) (lf 135804653068499) (lf 135804653068499)) (node (lf 2072701) (lf 8560172030501967134728) (lf 2072701) (lf 2072701))) (node (node (lf 102815008792731) (lf 837769597188259894) (lf 9224434976534976888868) (lf 102815008792731)) (node (lf 8523341871) (lf 900814491930394668) (lf 8523341871) (lf 8523341871)) (node (lf 6376054815) (lf 90169885884449) (lf 6376054815) (lf 6376054815)) (node (lf 3490077) (lf 1062926485121449996) (lf 3490077) (lf 3490077))) (node (node (lf 98967590576290) (lf 7526956208386795044880) (lf 98967590576290) (lf 98967590576290)) (node (lf 8486466154191170060422) (lf 98964503199796) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131957033582792) (lf 882795691481792545) (lf 131957033582792) (lf 131957033582792)) (node (lf 3391821) (lf 8707745986390446866446) (lf 3391821) (lf 3391821))) (node (node (lf 3288719399) (lf 7527046284777389129752) (lf 3288719399) (lf 3288719399)) (node (lf 129756131049612) (lf 9298122895628379537484) (lf 129756131049612) (lf 129756131049612)) (node (lf 68727329169461) (lf 1157559260223012968) (lf 68727329169461) (lf 68727329169461)) (node (lf 3539325) (lf 134154512662644) (lf 3539325) (lf 3539325))))) (node (node (node (node (lf 40134926016521) (lf 734172511369134104) (lf 16778477690) (lf 40134926016521)) (node (lf 7583703085) (lf 8855419023669752184856) (lf 7583703085) (lf 7583703085)) (node (lf 122059683872910) (lf 963886876946251860) (lf 122059683872910) (lf 122059683872910)) (node (lf 69826975162455) (lf 639585916427550728) (lf 69826975162455) (lf 69826975162455))) (node (node (lf 113810124955787) (lf 918826693899681832) (lf 1062957274534608964) (lf 113810124955787)) (node (lf 12416622761) (lf 7379481348182792060968) (lf 12416622761) (lf 12416622761)) (node (lf 14564384981) (lf 141296639721484) (lf 14564384981) (lf 14564384981)) (node (lf 115457138711704186634616894) (lf 6051171644292049518604) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 86322065875085) (lf 918844286085726280) (lf 1044950575425060932) (lf 86322065875085)) (node (lf 1548473) (lf 819750798149206062) (lf 1548473) (lf 1548473)) (node (lf 2105561) (lf 1056806) (lf 2105561) (lf 2105561)) (node (lf 3457321) (lf 882786900355088398) (lf 3457321) (lf 3457321))) (node (node (lf 128104984289445) (lf 756683910691487760) (lf 128104984289445) (lf 128104984289445)) (node (lf 128107668906181) (lf 9298077849736501100602) (lf 128107668906181) (lf 128107668906181)) (node (lf 139104396091597) (lf 141302814277670) (lf 139104396091597) (lf 139104396091597)) (node (lf 3195235) (lf 13288767558) (lf 3195235) (lf 3195235)))) (node (node (node (lf 900812294115631238) (lf 918823944382414872) (lf 16509747238) (lf 900812294115631238)) (node (lf 450613) (lf 6862972507520915324956) (lf 450613) (lf 450613)) (node (lf 119861130453186) (lf 1135026961321525338) (lf 119861130453186) (lf 119861130453186)) (node (lf 66528306077785) (lf 90169080578056) (lf 66528306077785) (lf 66528306077785))) (node (node (lf 79724190736521) (lf 963864889196724268) (lf 1099005862762938472) (lf 79724190736521)) (node (lf 4094124061) (lf 8043681228427855724584) (lf 4094124061) (lf 4094124061)) (node (lf 138003676356811) (lf 17248141326) (lf 138003676356811) (lf 138003676356811)) (node (lf 3514795) (lf 108861046964236) (lf 3514795) (lf 3514795))) (node (node (lf 122608365592731) (lf 954876381639639118) (lf 1098993771356258378) (lf 122608365592731)) (node (lf 46734412161093) (lf 8855355985369596788782) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047274535) (lf 17248911468) (lf 7047274535) (lf 7047274535)) (node (lf 3375425) (lf 129751902421006) (lf 3375425) (lf 3375425))) (node (node (lf 19998916654) (lf 927820696531877904) (lf 19998916654) (lf 19998916654)) (node (lf 113813212455051) (lf 102263038083130) (lf 113813212455051) (lf 113813212455051)) (node (lf 8523472943) (lf 1157559257807093828) (lf 8523472943) (lf 8523472943)) (node (lf 3342703) (lf 90169885900836) (lf 3342703) (lf 3342703)))) (node (node (node (lf 1207006484530069517) (lf 918823944650850332) (lf 135253487173706) (lf 1207006484530069517)) (node (lf 103915996881045) (lf 8855419025868775440412) (lf 103915996881045) (lf 103915996881045)) (node (lf 134704470204565) (lf 725157614459142152) (lf 134704470204565) (lf 134704470204565)) (node (lf 13946306041455445950522) (lf 1107970179856252936) (lf 13946306041455445950522) (lf 13946306041455445950522))) (node (node (lf 116560313417877) (lf 95668451393582) (lf 945863684893736996) (lf 116560313417877)) (node (lf 16980091053) (lf 1134999473396580392) (lf 16980091053) (lf 16980091053)) (node (lf 6241820749) (lf 1157536164438687758) (lf 6241820749) (lf 6241820749)) (node (lf 3490065) (lf 1107970180124688396) (lf 3490065) (lf 3490065))) (node (node (lf 1351717) (lf 131954482593904) (lf 9224480056511715786868) (lf 1351717)) (node (lf 1468229559387799623) (lf 1135002771931463726) (lf 1468229559387799623) (lf 1468229559387799623)) (node (lf 66528037642313) (lf 14094180506) (lf 66528037642313) (lf 66528037642313)) (node (lf 3293511) (lf 8560027918612425900046) (lf 3293511) (lf 3293511))) (node (node (lf 130304812884133) (lf 6420178589958019465240) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132458688525) (lf 1080973869785677896) (lf 51132458688525) (lf 51132458688525)) (node (lf 7986913395) (lf 1157554860163170378) (lf 7986913395) (lf 7986913395)) (node (lf 3473785) (lf 115461875466308) (lf 3473785) (lf 3473785)))) (node (node (node (lf 918828892453732493) (lf 900827138461597726) (lf 115459728031780) (lf 918828892453732493)) (node (lf 16510288055) (lf 8855220868584682405918) (lf 16510288055) (lf 16510288055)) (node (lf 999917878962176198) (lf 1157559253780561928) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 68727732019293) (lf 9224263824355973709832) (lf 68727732019293) (lf 68727732019293))) (node (node (lf 120409073885339) (lf 954863187500105782) (lf 909835981346619430) (lf 120409073885339)) (node (lf 12819325087) (lf 9298077842039919706156) (lf 12819325087) (lf 12819325087)) (node (lf 14967070935) (lf 141300398719044) (lf 14967070935) (lf 14967070935)) (node (lf 3440927) (lf 7305793435686459179020) (lf 3440927) (lf 3440927))) (node (node (lf 1324087980348211239) (lf 5829873768000938803216) (lf 1324087980348211239) (lf 1324087980348211239)) (node (lf 40136939708425) (lf 900819989488533558) (lf 40136939708425) (lf 40136939708425)) (node (lf 131957033337000) (lf 115459727065121) (lf 131957033337000) (lf 131957033337000)) (node (lf 3490133) (lf 9002920913168100835342) (lf 3490133) (lf 3490133))) (node (node (lf 516143) (lf 774702707247513624) (lf 516143) (lf 516143)) (node (lf 5436465227) (lf 981896877409255500) (lf 5436465227) (lf 5436465227)) (node (lf 139104664330421) (lf 1157559260491448428) (lf 139104664330421) (lf 139104664330421)) (node (lf 734170311808974864) (lf 1108013061615042664) (lf 734170311808974864) (lf 734170311808974864)))))) (node (node (node (node (node (lf 1597575) (lf 756694357259911184) (lf 1126034057194324084) (lf 1597575)) (node (lf 12752126127) (lf 8043564126041450856472) (lf 12752126127) (lf 12752126127)) (node (lf 6375989323) (lf 112158642733132) (lf 6375989323) (lf 6375989323)) (node (lf 138554908508340) (lf 1157562559697469558) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 43433863667727) (lf 963859941058854942) (lf 1125990077131866148) (lf 43433863667727)) (node (lf 3825655849) (lf 7822257243650597011486) (lf 3825655849) (lf 3825655849)) (node (lf 1777753) (lf 725157614727577612) (lf 1777753) (lf 1777753)) (node (lf 139105067245805) (lf 1098993766927073288) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 837756402579759242) (lf 100066497904694) (lf 127557442535462) (lf 837756402579759242)) (node (lf 516157) (lf 8855419034664868462636) (lf 516157) (lf 516157)) (node (lf 14966972575) (lf 141302814638184) (lf 14966972575) (lf 14966972575)) (node (lf 3195173) (lf 945864782794768396) (lf 3195173) (lf 3195173))) (node (node (lf 1384489) (lf 6198817656675055681552) (lf 1384489) (lf 1384489)) (node (lf 57729259970569) (lf 8855401025763917086774) (lf 57729259970569) (lf 57729259970569)) (node (lf 1941613) (lf 1157560355171254308) (lf 1941613) (lf 1941613)) (node (lf 3391835) (lf 1108000966584483854) (lf 3391835) (lf 3391835)))) (node (node (node (lf 92918464454791) (lf 878294296514854936) (lf 14094204964) (lf 92918464454791)) (node (lf 11879702697) (lf 6346391615862070296604) (lf 11879702697) (lf 11879702697)) (node (lf 5436465169) (lf 116556689244244) (lf 5436465169) (lf 5436465169)) (node (lf 113039213249465437307715638) (lf 9933225992) (lf 113039213249465437307715638) (lf 113039213249465437307715638))) (node (node (lf 6420178585566483398790) (lf 1080956280485314600) (lf 1044943975536721990) (lf 6420178585566483398790)) (node (lf 8254906427) (lf 783718702595293224) (lf 8254906427) (lf 8254906427)) (node (lf 14564270233) (lf 1157533965281181708) (lf 14564270233) (lf 14564270233)) (node (lf 1056881) (lf 9076437672385918910476) (lf 1056881) (lf 1056881))) (node (node (lf 720662262378037388) (lf 109962102505544) (lf 9076707920249398837318) (lf 720662262378037388)) (node (lf 1515681) (lf 8855274920576303972398) (lf 1515681) (lf 1515681)) (node (lf 1925351) (lf 13288128545) (lf 1925351) (lf 1925351)) (node (lf 3244331) (lf 1062930885450235918) (lf 3244331) (lf 3244331))) (node (node (lf 128105521160329) (lf 7379481334988652527632) (lf 128105521160329) (lf 128105521160329)) (node (lf 972888033719779464) (lf 927843786276061242) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1135039063399415980) (lf 135250735710246) (lf 1135039063399415980) (lf 1135039063399415980)) (node (lf 3178857) (lf 16375775348) (lf 3178857) (lf 3178857)))) (node (node (node (lf 13624254603) (lf 89620399194136) (lf 135253084520516) (lf 13624254603)) (node (lf 7718002743) (lf 9297996768450533867548) (lf 7718002743) (lf 7718002743)) (node (lf 1531287651155116117) (lf 141296773898254) (lf 1531287651155116117) (lf 1531287651155116117)) (node (lf 113643749955257345633878072) (lf 14093975560) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 720655664502898824) (lf 810743601377476654) (lf 1108019659087462516) (lf 720655664502898824)) (node (lf 4094009373) (lf 918826691416653864) (lf 4094009373) (lf 4094009373)) (node (lf 138003407855771) (lf 738678859104550926) (lf 138003407855771) (lf 138003407855771)) (node (lf 3293449) (lf 134149814779916) (lf 3293449) (lf 3293449))) (node (node (lf 999903581619609742) (lf 116559172272212) (lf 1062977069502005352) (lf 999903581619609742)) (node (lf 178126521466949) (lf 927837188803641390) (lf 178126521466949) (lf 178126521466949)) (node (lf 7986798631) (lf 16778215457) (lf 7986798631) (lf 7986798631)) (node (lf 3522881) (lf 84671925108750) (lf 3522881) (lf 3522881))) (node (node (lf 4094009381) (lf 1134986279391297552) (lf 4094009381) (lf 4094009381)) (node (lf 8043708269824413548682) (lf 9298077857433082495048) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 7584194665) (lf 1157536168196784198) (lf 7584194665) (lf 7584194665)) (node (lf 3506545) (lf 1062939681945911332) (lf 3506545) (lf 3506545)))) (node (node (node (lf 95118293049483) (lf 878294296917508126) (lf 16510500982) (lf 95118293049483)) (node (lf 1098981675520925844) (lf 1134992876461064220) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 1761367) (lf 88519813152776) (lf 1761367) (lf 1761367)) (node (lf 138004481663163) (lf 9224110701968642834440) (lf 138004481663163) (lf 138004481663163))) (node (node (lf 101715094446217) (lf 927840490224205876) (lf 9224263839749136498724) (lf 101715094446217)) (node (lf 4228341807) (lf 8855220876281263800364) (lf 4228341807) (lf 4228341807)) (node (lf 8389369885) (lf 1157554856136638478) (lf 8389369885) (lf 8389369885)) (node (lf 3473689) (lf 8560027917512914272268) (lf 3473689) (lf 3473689))) (node (node (lf 160532187643941) (lf 138549404876924) (lf 160532187643941) (lf 160532187643941)) (node (lf 118210990497927) (lf 900818889976905780) (lf 118210990497927) (lf 118210990497927)) (node (lf 13282196226605860044840) (lf 141303619993716) (lf 13282196226605860044840) (lf 13282196226605860044840)) (node (lf 3539273) (lf 909805195020779534) (lf 3539273) (lf 3539273))) (node (node (lf 1062946280693858444) (lf 8855148807692109463576) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100344827939109294114897932) (lf 1135017065716875336) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 1007731) (lf 141303083581548) (lf 1007731) (lf 1007731)) (node (lf 3244411) (lf 1062958373643583558) (lf 3244411) (lf 3244411))))) (node (node (node (node (lf 9597689991) (lf 819744752043212816) (lf 13154598980) (lf 9597689991)) (node (lf 12752117902) (lf 7600896311467144855576) (lf 12752117902) (lf 12752117902)) (node (lf 122609439695047) (lf 981897976920883278) (lf 122609439695047) (lf 122609439695047)) (node (lf 69827109511271) (lf 6051162634893771505672) (lf 69827109511271) (lf 69827109511271))) (node (node (lf 113809185431691) (lf 774711505823563816) (lf 127553684439078) (lf 113809185431691)) (node (lf 8120639541) (lf 9298077834343338311710) (lf 8120639541) (lf 8120639541)) (node (lf 5973401625) (lf 17248124940) (lf 5973401625) (lf 5973401625)) (node (lf 1153060609606910140) (lf 9003056017858387312648) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 981886983952621706) (lf 954865386523361338) (lf 1099005860212703270) (lf 981886983952621706)) (node (lf 401441) (lf 94566456688684) (lf 401441) (lf 401441)) (node (lf 729169) (lf 141304022597754) (lf 729169) (lf 729169)) (node (lf 3162407) (lf 1062964970176479244) (lf 3162407) (lf 3162407))) (node (node (lf 31338833174537) (lf 6862900443329807499280) (lf 31338833174537) (lf 31338833174537)) (node (lf 99135754527527676485861384) (lf 1080963974181027894) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 68726792233005) (lf 141300398063654) (lf 68726792233005) (lf 68726792233005)) (node (lf 3408225) (lf 9076897040647423164430) (lf 3408225) (lf 3408225)))) (node (node (node (lf 110512261111943) (lf 878297595049787416) (lf 13153894438) (lf 110512261111943)) (node (lf 11879686289) (lf 7600770212876601507868) (lf 11879686289) (lf 11879686289)) (node (lf 7583965257) (lf 117656200872022) (lf 7583965257) (lf 7583965257)) (node (lf 135805122822326) (lf 882786899952435208) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7600842271574581174406) (lf 783720904101576748) (lf 1126008768829538374) (lf 7600842271574581174406)) (node (lf 104466222637210) (lf 819747499614322728) (lf 104466222637210) (lf 104466222637210)) (node (lf 67626341195851) (lf 1157552656979132428) (lf 67626341195851) (lf 67626341195851)) (node (lf 3219847) (lf 81373256007692) (lf 3219847) (lf 3219847))) (node (node (lf 1302559) (lf 954875282128011340) (lf 1108000970342580294) (lf 1302559)) (node (lf 2105505) (lf 7600959373956556062766) (lf 2105505) (lf 2105505)) (node (lf 1925283) (lf 13557309514) (lf 1925283) (lf 1925283)) (node (lf 3457325) (lf 10335928334) (lf 3457325) (lf 3457325))) (node (node (lf 1044936279962452104) (lf 810727106220032016) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 50033081294923) (lf 981886981401952314) (lf 50033081294923) (lf 50033081294923)) (node (lf 8523751527) (lf 1157536168062566468) (lf 8523751527) (lf 8523751527)) (node (lf 3342697) (lf 10335977510) (lf 3342697) (lf 3342697)))) (node (node (node (lf 909811796654784651) (lf 878288799225069596) (lf 129755660517446) (lf 909811796654784651)) (node (lf 1482805) (lf 9298077833243826683932) (lf 1482805) (lf 1482805)) (node (lf 119311307530389) (lf 141302814277665) (lf 119311307530389) (lf 119311307530389)) (node (lf 69827377979451) (lf 137448081276936) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 99516339658901) (lf 918829992434565166) (lf 891802890870767652) (lf 99516339658901)) (node (lf 12685107373) (lf 8855419032465845207080) (lf 12685107373) (lf 12685107373)) (node (lf 1126021967331868826) (lf 882783596853862414) (lf 1126021967331868826) (lf 1126021967331868826)) (node (lf 3326221) (lf 84671790891020) (lf 3326221) (lf 3326221))) (node (node (lf 270361) (lf 117658683949142) (lf 1099008065544290412) (lf 270361)) (node (lf 116561655931074) (lf 963865985822670894) (lf 116561655931074) (lf 116561655931074)) (node (lf 16577781959) (lf 17248239654) (lf 16577781959) (lf 16577781959)) (node (lf 3227973) (lf 1044919785475604494) (lf 3227973) (lf 3227973))) (node (node (lf 7315234829) (lf 7379400274593406222360) (lf 7315234829) (lf 7315234829)) (node (lf 1679437) (lf 927851482857455688) (lf 1679437) (lf 1679437)) (node (lf 62129722695729) (lf 1157554859894734918) (lf 62129722695729) (lf 62129722695729)) (node (lf 3309941) (lf 108861583835174) (lf 3309941) (lf 3309941)))) (node (node (node (lf 112710479126669) (lf 878297595452440606) (lf 135255768875116) (lf 112710479126669)) (node (lf 1499191) (lf 7379472335485979164702) (lf 1499191) (lf 1499191)) (node (lf 135804250415315) (lf 1157533965012746248) (lf 135804250415315) (lf 135804250415315)) (node (lf 1135045110511911098) (lf 1044909887320277000) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 972878685320454292) (lf 98966986227764) (lf 1126015366570393636) (lf 972878685320454292)) (node (lf 4228309023) (lf 8043618180232095678508) (lf 4228309023) (lf 4228309023)) (node (lf 8523604059) (lf 1319060) (lf 8523604059) (lf 8523604059)) (node (lf 3391773) (lf 891789696731234316) (lf 3391773) (lf 3391773))) (node (node (lf 810742502202319010) (lf 6346364587667236257808) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 8486466157489772093634) (lf 8855419039062914973748) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 132506789404841) (lf 90162503909409) (lf 132506789404841) (lf 132506789404841)) (node (lf 3260747) (lf 1107963581577871374) (lf 3260747) (lf 3260747))) (node (node (lf 1433647) (lf 7822176175558769311768) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 9298113888429124780108) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727597867093) (lf 141304023105658) (lf 68727597867093) (lf 68727597867093)) (node (lf 3441021) (lf 1098989369685868618) (lf 3441021) (lf 3441021))))) (node (node (node (node (lf 1122313) (lf 963859940119330832) (lf 15570518120) (lf 1122313)) (node (lf 3288719377) (lf 927825094578389016) (lf 3288719377) (lf 3288719377)) (node (lf 122059683872966) (lf 1135020364117508174) (lf 122059683872966) (lf 122059683872966)) (node (lf 69826975260759) (lf 8707493781512778776584) (lf 69826975260759) (lf 69826975260759))) (node (node (lf 96217938927759) (lf 819747502097350696) (lf 891820488694218820) (lf 96217938927759)) (node (lf 12416639157) (lf 86869875294238) (lf 12416639157) (lf 12416639157)) (node (lf 8120901705) (lf 738678858970333196) (lf 8120901705) (lf 8120901705)) (node (lf 8523833407) (lf 666610819571761164) (lf 8523833407) (lf 8523833407))) (node (node (lf 1279072875734892573) (lf 102265521111098) (lf 945866985576153156) (lf 1279072875734892573)) (node (lf 1564849) (lf 7600878309163263246382) (lf 1564849) (lf 1564849)) (node (lf 1827033) (lf 11007172644) (lf 1827033) (lf 1827033)) (node (lf 3326247) (lf 8707908114877520871436) (lf 3326247) (lf 3326247))) (node (node (lf 89464347826477860678582280) (lf 8855148803294062952464) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 128107668906183) (lf 8043681238323460374586) (lf 128107668906183) (lf 128107668906183)) (node (lf 1639378441399271468) (lf 17248698406) (lf 1639378441399271468) (lf 1639378441399271468)) (node (lf 3514795) (lf 11007066148) (lf 3514795) (lf 3514795)))) (node (node (node (lf 110512261243017) (lf 837759151089598488) (lf 15570108454) (lf 110512261243017)) (node (lf 16174686353) (lf 7379454319987958022172) (lf 16174686353) (lf 16174686353)) (node (lf 981902380739748034) (lf 1080983765792981082) (lf 981902380739748034) (lf 981902380739748034)) (node (lf 66528440393785) (lf 1044916486538067976) (lf 66528440393785) (lf 66528440393785))) (node (node (lf 82209907429036952849072140) (lf 900814494413422636) (lf 135254024339574) (lf 82209907429036952849072140)) (node (lf 137451705688218) (lf 7527172394363048755240) (lf 137451705688218) (lf 137451705688218)) (node (lf 122610245066955) (lf 1157562552583929868) (lf 122610245066955) (lf 122610245066955)) (node (lf 3416479) (lf 1098959682335047692) (lf 3416479) (lf 3416479))) (node (node (lf 10551960982613844549646) (lf 1135019267223158860) (lf 9076897071433748742214) (lf 10551960982613844549646)) (node (lf 1663171) (lf 7600977388355065577518) (lf 1663171) (lf 1663171)) (node (lf 860263) (lf 15570575464) (lf 860263) (lf 860263)) (node (lf 3424565) (lf 111060204470286) (lf 3424565) (lf 3424565))) (node (node (lf 163831125229612) (lf 900799098767605776) (lf 163831125229612) (lf 163831125229612)) (node (lf 181425459019851) (lf 9298239979323086733370) (lf 181425459019851) (lf 181425459019851)) (node (lf 8523751471) (lf 141301338636356) (lf 8523751471) (lf 8523751471)) (node (lf 3244399) (lf 129752708055148) (lf 3244399) (lf 3244399)))) (node (node (node (lf 42334217707533) (lf 810737553593761820) (lf 14094516298) (lf 42334217707533)) (node (lf 101716973625493) (lf 954848891365916700) (lf 101716973625493) (lf 101716973625493)) (node (lf 134704738771141) (lf 141304022384673) (lf 134704738771141) (lf 134704738771141)) (node (lf 69827243696187) (lf 115459056795656) (lf 69827243696187) (lf 69827243696187))) (node (node (lf 98966516727957) (lf 1080959579020197934) (lf 1098968476816818212) (lf 98966516727957)) (node (lf 12685058205) (lf 1080956277599633448) (lf 12685058205) (lf 12685058205)) (node (lf 6241869901) (lf 891801246435426318) (lf 6241869901) (lf 6241869901)) (node (lf 3408145) (lf 1044919785341386764) (lf 3408145) (lf 3408145))) (node (node (lf 1319065) (lf 1135039058432458864) (lf 1126034061355073652) (lf 1319065)) (node (lf 12027736550504854519879) (lf 1080959576134516782) (lf 12027736550504854519879) (lf 12027736550504854519879)) (node (lf 62129454243913) (lf 141300532985926) (lf 62129454243913) (lf 62129454243913)) (node (lf 3162439) (lf 7305649321597894688782) (lf 3162439) (lf 3162439))) (node (node (lf 130304007577765) (lf 702645113209454616) (lf 130304007577765) (lf 130304007577765)) (node (lf 59928551710789) (lf 981894677983346760) (lf 59928551710789) (lf 59928551710789)) (node (lf 140753663525040) (lf 141301338685514) (lf 140753663525040) (lf 140753663525040)) (node (lf 3408249) (lf 135249863295014) (lf 3408249) (lf 3408249)))) (node (node (node (lf 918820095555379338) (lf 837759151492251678) (lf 90170288554020) (lf 918820095555379338)) (node (lf 12752191671) (lf 7379481342685233922078) (lf 12752191671) (lf 12752191671)) (node (lf 135804116164807) (lf 1157552656710696968) (lf 135804116164807) (lf 135804116164807)) (node (lf 68727732084845) (lf 9002893888271801679880) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 120407194837147) (lf 900819991971561526) (lf 891820483057057830) (lf 120407194837147)) (node (lf 8523341855) (lf 7600977387255553949740) (lf 8523341855) (lf 8523341855)) (node (lf 8523604047) (lf 10805739558) (lf 8523604047) (lf 8523604047)) (node (lf 3522845) (lf 1098955282677284876) (lf 3522845) (lf 3522845))) (node (node (lf 30239724216359) (lf 7600743184681767469072) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486466157489704943750) (lf 837769594705231926) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131957033582760) (lf 891802890870751265) (lf 131957033582760) (lf 131957033582760)) (node (lf 3457357) (lf 9076689875064563744782) (lf 3457357) (lf 3457357))) (node (node (lf 4228243495) (lf 7600833261072361553944) (lf 4228243495) (lf 4228243495)) (node (lf 129756131000460) (lf 8855419052257054507084) (lf 129756131000460) (lf 129756131000460)) (node (lf 13724936103172250681428) (lf 1108013062487457896) (lf 13724936103172250681428) (lf 13724936103172250681428)) (node (lf 3383707) (lf 135254024290422) (lf 3383707) (lf 3383707))))) (node (node (node (node (lf 40134926082057) (lf 878287699444989976) (lf 11006165028) (lf 40134926082057)) (node (lf 3288670225) (lf 1080947481909264408) (lf 3288670225) (lf 3288670225)) (node (lf 122059683840142) (lf 981901275455766612) (lf 122059683840142) (lf 122059683840142)) (node (lf 69826975031351) (lf 8559928836122088685576) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 113811198697611) (lf 927833893154439208) (lf 1098986071553638468) (lf 113811198697611)) (node (lf 12416622745) (lf 7600842277067709333544) (lf 12416622745) (lf 12416622745)) (node (lf 14564384969) (lf 882782497342234636) (lf 14564384969) (lf 14564384969)) (node (lf 2105473) (lf 639588115450806284) (lf 2105473) (lf 2105473))) (node (node (lf 103914386186389) (lf 927851485340483656) (lf 1098993770953605188) (lf 103914386186389)) (node (lf 1548465) (lf 7379535394676855488558) (lf 1548465) (lf 1548465)) (node (lf 1777825) (lf 2105382) (lf 1777825) (lf 1777825)) (node (lf 3506473) (lf 891794099609845774) (lf 3506473) (lf 3506473))) (node (node (lf 101716168319113) (lf 7527046280379342618640) (lf 101716168319113) (lf 101716168319113)) (node (lf 119310502109321) (lf 918836587021303866) (lf 119310502109321) (lf 119310502109321)) (node (lf 139104396091565) (lf 141303082745894) (lf 139104396091565) (lf 139104396091565)) (node (lf 3228003) (lf 13557203018) (lf 3228003) (lf 3228003)))) (node (node (node (lf 900812294652502150) (lf 954852741401444376) (lf 16778215462) (lf 900812294652502150)) (node (lf 7717969973) (lf 7600842270470639566876) (lf 7717969973) (lf 7717969973)) (node (lf 1744981) (lf 1135039055815180400) (lf 1744981) (lf 1744981)) (node (lf 66528306077753) (lf 9127116808) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 97316511015053) (lf 1080958479508570156) (lf 1108013062017695848) (lf 97316511015053)) (node (lf 8389107771) (lf 8855337967672552390696) (lf 8389107771) (lf 8389107771)) (node (lf 122610245001371) (lf 84671925067790) (lf 122610245001371) (lf 122610245001371)) (node (lf 3547567) (lf 111060070252556) (lf 3547567) (lf 3547567))) (node (node (lf 855771900802187406) (lf 1080977171206242382) (lf 1108000970611015754) (lf 855771900802187406)) (node (lf 1459212463857270853) (lf 9298077843139431333934) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 974951) (lf 16375881844) (lf 974951) (lf 974951)) (node (lf 3408193) (lf 134149948997646) (lf 3408193) (lf 3408193))) (node (node (lf 1417261) (lf 954842294296150032) (lf 1417261) (lf 1417261)) (node (lf 129207314784459) (lf 1135009369135480890) (lf 129207314784459) (lf 129207314784459)) (node (lf 1648386740367179822) (lf 1157560357318737988) (lf 1648386740367179822) (lf 1648386740367179822)) (node (lf 3408241) (lf 882795696850763812) (lf 3408241) (lf 3408241)))) (node (node (node (lf 1207006484530167821) (lf 954852741669879836) (lf 137452510462026) (lf 1207006484530167821)) (node (lf 134702859460773) (lf 981870489130188828) (lf 134702859460773) (lf 134702859460773)) (node (lf 1098997070630109380) (lf 1157503178686709768) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 13946297033705831219258) (lf 7231862342004387381256) (lf 13946297033705831219258) (lf 13946297033705831219258))) (node (node (lf 1253401) (lf 819754099167117364) (lf 8560172045895129923620) (lf 1253401)) (node (lf 16980091037) (lf 92367433433128) (lf 16980091037) (lf 16980091037)) (node (lf 8389369941) (lf 115459526606862) (lf 8389369941) (lf 8389369941)) (node (lf 3522833) (lf 7231862344203410636812) (lf 3522833) (lf 3522833))) (node (node (lf 29140078370853) (lf 138549404860536) (lf 29140078370853) (lf 29140078370853)) (node (lf 118211393167559) (lf 95665968316462) (lf 118211393167559) (lf 118211393167559)) (node (lf 66528037642281) (lf 17248698522) (lf 66528037642281) (lf 66528037642281)) (node (lf 3342663) (lf 8707601871202370748430) (lf 3342663) (lf 3342663))) (node (node (lf 130303739076749) (lf 6641539518842936737816) (lf 130303739076749) (lf 130303739076749)) (node (lf 59928551710733) (lf 9298239987019668127816) (lf 59928551710733) (lf 59928551710733)) (node (lf 8255348851) (lf 1157559258209747018) (lf 8255348851) (lf 8255348851)) (node (lf 3506553) (lf 1098986071150985284) (lf 3506553) (lf 3506553)))) (node (node (node (lf 1171471) (lf 918823944785068062) (lf 1044925283839049764) (lf 1171471)) (node (lf 135252682408119) (lf 783713205037154334) (lf 135252682408119) (lf 135252682408119)) (node (lf 1108007568621101266) (lf 1107974028146950152) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 68727732019261) (lf 945866981549621256) (lf 68727732019261) (lf 68727732019261))) (node (node (lf 102815008776331) (lf 963870386754863158) (lf 115462009045030) (lf 102815008776331)) (node (lf 12819292335) (lf 918828890439909420) (lf 12819292335) (lf 12819292335)) (node (lf 14967070927) (lf 14094073889) (lf 14967070927) (lf 14967070927)) (node (lf 3473695) (lf 945863683283124236) (lf 3473695) (lf 3473695))) (node (node (lf 10847144912193109426215) (lf 7526974222785304559632) (lf 10847144912193109426215) (lf 10847144912193109426215)) (node (lf 57729796874311) (lf 918834387998048310) (lf 57729796874311) (lf 57729796874311)) (node (lf 16846266603) (lf 141301338374180) (lf 16846266603) (lf 16846266603)) (node (lf 3539285) (lf 9076707889463073259534) (lf 3539285) (lf 3539285))) (node (node (lf 385039) (lf 7379481339386699038744) (lf 385039) (lf 385039)) (node (lf 44535523139599) (lf 1080976068808933452) (lf 44535523139599) (lf 44535523139599)) (node (lf 16913440980) (lf 1157560360003092588) (lf 16913440980) (lf 16913440980)) (node (lf 878285499884830736) (lf 1126027460124557416) (lf 878285499884830736) (lf 878285499884830736)))))) (node (node (node (node (node (lf 1335435) (lf 774708755769425936) (lf 1126035156705951862) (lf 1335435)) (node (lf 11812593806) (lf 6862999526919656341528) (lf 11812593806) (lf 11812593806)) (node (lf 52232104534031) (lf 1135019264740130892) (lf 52232104534031) (lf 52232104534031)) (node (lf 138554908508340) (lf 5239505895649074839560) (lf 138554908508340) (lf 138554908508340))) (node (node (lf 1216014783430770703) (lf 89620801847326) (lf 107762474844198) (lf 1216014783430770703)) (node (lf 3825655833) (lf 837756400565698590) (lf 3825655833) (lf 3825655833)) (node (lf 5973401685) (lf 1157503178955145228) (lf 5973401685) (lf 5973401685)) (node (lf 139105067245757) (lf 1108000966181830664) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 981871590655615114) (lf 107214598553654) (lf 134154512400422) (lf 981871590655615114)) (node (lf 499745) (lf 9298140892434703007788) (lf 499745) (lf 499745)) (node (lf 778329) (lf 141303083073644) (lf 778329) (lf 778329)) (node (lf 3227941) (lf 9002902897670079692812) (lf 3227941) (lf 3227941))) (node (node (lf 31338833174565) (lf 6346391609265000529936) (lf 31338833174565) (lf 31338833174565)) (node (lf 57729796874249) (lf 963870384271835190) (lf 57729796874249) (lf 57729796874249)) (node (lf 68727060930637) (lf 1157562554194542628) (lf 68727060930637) (lf 68727060930637)) (node (lf 3539291) (lf 1126015365093998606) (lf 3539291) (lf 3539291)))) (node (node (node (lf 110510650499207) (lf 774708756306296856) (lf 127554355527716) (lf 110510650499207)) (node (lf 11879702673) (lf 6420178592157042720796) (lf 11879702673) (lf 11879702673)) (node (lf 5436448841) (lf 1080981566367072342) (lf 5436448841) (lf 5436448841)) (node (lf 16577773782) (lf 84672328564744) (lf 16577773782) (lf 16577773782))) (node (node (lf 7600770206283894702214) (lf 92369916461096) (lf 1062958374046236742) (lf 7600770206283894702214)) (node (lf 1007675) (lf 7379517376979811090472) (lf 1007675) (lf 1007675)) (node (lf 977398781112287384) (lf 1157536164304470028) (lf 977398781112287384) (lf 977398781112287384)) (node (lf 2105597) (lf 9933258764) (lf 2105597) (lf 2105597))) (node (node (lf 846764701413228692) (lf 1135017068199903304) (lf 1044950575559278662) (lf 846764701413228692)) (node (lf 2105529) (lf 837765196256067630) (lf 2105529) (lf 2105529)) (node (lf 1892547) (lf 13288874054) (lf 1892547) (lf 1892547)) (node (lf 3309867) (lf 1098959682469265422) (lf 3309867) (lf 3309867))) (node (node (lf 828759099802157192) (lf 7600842263873569800208) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1044953874296258696) (lf 8855392020763685584954) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 1080994218401956012) (lf 141303753916454) (lf 1080994218401956012) (lf 1080994218401956012)) (node (lf 3211625) (lf 16509993078) (lf 3211625) (lf 3211625)))) (node (node (node (lf 10403045515) (lf 1134996726496591896) (lf 111063962566726) (lf 10403045515)) (node (lf 942135) (lf 837755301054070812) (lf 942135) (lf 942135)) (node (lf 12544308438262711230532) (lf 141300398063649) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 2056315) (lf 127552476479496) (lf 2056315) (lf 2056315))) (node (node (lf 792721505079378060) (lf 819750800632234030) (lf 1126034057596977268) (lf 792721505079378060)) (node (lf 8389107757) (lf 8855364989270316662824) (lf 8389107757) (lf 8389107757)) (node (lf 138003407790235) (lf 1157515273717448718) (lf 138003407790235) (lf 138003407790235)) (node (lf 3178765) (lf 135249326424076) (lf 3178765) (lf 3178765))) (node (node (lf 1318945) (lf 1135023665269669972) (lf 1099005866521034856) (lf 1318945)) (node (lf 117111747322053) (lf 9298086850338686091310) (lf 117111747322053) (lf 117111747322053)) (node (lf 6912794663) (lf 17249026170) (lf 6912794663) (lf 6912794663)) (node (lf 3547567) (lf 882790198889971726) (lf 3547567) (lf 3547567))) (node (node (lf 3020201997) (lf 5829873772398985314328) (lf 3020201997) (lf 3020201997)) (node (lf 8634004080183119200394) (lf 918844283602698312) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584194641) (lf 141301338652742) (lf 7584194641) (lf 7584194641)) (node (lf 3539313) (lf 1098968478964940836) (lf 3539313) (lf 3539313)))) (node (node (node (lf 112710479093899) (lf 774708756708950046) (lf 16778936442) (lf 112710479093899)) (node (lf 1098979476296204436) (lf 6346436652957855711262) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 1540295950055702615) (lf 141296371286024) (lf 1540295950055702615) (lf 1540295950055702615)) (node (lf 138555311341786) (lf 882780298319020040) (lf 138555311341786) (lf 138555311341786))) (node (node (lf 119307280490633) (lf 954862087988478004) (lf 1044950573277577252) (lf 119307280490633)) (node (lf 4228341791) (lf 9297942734051098345516) (lf 4228341791) (lf 4228341791)) (node (lf 1826911) (lf 1157559254183215118) (lf 1826911) (lf 1826911)) (node (lf 3490073) (lf 8707601870102859120652) (lf 3490073) (lf 3490073))) (node (node (lf 160532187676709) (lf 138551552360572) (lf 160532187676709) (lf 160532187676709)) (node (lf 127007083520135) (lf 918833288486420532) (lf 127007083520135) (lf 127007083520135)) (node (lf 13282160193960348811304) (lf 135250736005238) (lf 13282160193960348811304) (lf 13282160193960348811304)) (node (lf 3162443) (lf 115458250686478) (lf 3162443) (lf 3162443))) (node (node (lf 1062952877965025420) (lf 711652312464211992) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 130305886871749) (lf 8855365009061525962828) (lf 130305886871749) (lf 130305886871749)) (node (lf 2007157) (lf 141303620452468) (lf 2007157) (lf 2007157)) (node (lf 3277179) (lf 1098987170662613062) (lf 3277179) (lf 3277179))))) (node (node (node (node (lf 13355786375) (lf 837759150552727568) (lf 13288816710) (lf 13355786375)) (node (lf 1450033) (lf 7896044216647034552344) (lf 1450033) (lf 1450033)) (node (lf 113813078204559) (lf 1080977168320561230) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 630578717172793352) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 87420906365063) (lf 783718705078321192) (lf 134150754304038) (lf 87420906365063)) (node (lf 3825541145) (lf 8855364983772758523934) (lf 3825541145) (lf 3825541145)) (node (lf 5973385289) (lf 84671790850060) (lf 5973385289) (lf 5973385289)) (node (lf 1153060609204256956) (lf 9076842994153359736840) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 1286173) (lf 963872585778118714) (lf 1108019656671526950) (lf 1286173)) (node (lf 96718788214909369626001440) (lf 1135001672554086444) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 729121) (lf 1319066) (lf 729121) (lf 729121)) (node (lf 3211559) (lf 1098993767195508748) (lf 3211559) (lf 3211559))) (node (node (lf 57727112241161) (lf 7379409277394614468624) (lf 57727112241161) (lf 57727112241161)) (node (lf 119310502125765) (lf 1080963974583681078) (lf 119310502125765) (lf 119310502125765)) (node (lf 1639378441600868428) (lf 108856349081633) (lf 1639378441600868428) (lf 1639378441600868428)) (node (lf 3440993) (lf 9224470993237368012814) (lf 3440993) (lf 3440993)))) (node (node (node (lf 92919001391241) (lf 810737553325326360) (lf 13288128550) (lf 92919001391241)) (node (lf 16174686381) (lf 8855148809891132719132) (lf 16174686381) (lf 16174686381)) (node (lf 5436416017) (lf 1135024762298269782) (lf 5436416017) (lf 5436416017)) (node (lf 135805122822326) (lf 891794099207192584) (lf 135805122822326) (lf 135805122822326))) (node (node (lf 7600842271574514024582) (lf 810742501865848876) (lf 127557442945128) (lf 7600842271574514024582)) (node (lf 137451705696443) (lf 8043618178033072422952) (lf 137451705696443) (lf 137451705696443)) (node (lf 1558297154291458122) (lf 1157554856002420748) (lf 1558297154291458122) (lf 1558297154291458122)) (node (lf 3252619) (lf 882786900220870668) (lf 3252619) (lf 3252619))) (node (node (lf 1288063580436160526) (lf 981896879892283468) (lf 1126015368852095046) (lf 1288063580436160526)) (node (lf 9445588753034933305504) (lf 8855337970971087274030) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 1597603) (lf 17248632906) (lf 1597603) (lf 1597603)) (node (lf 3277107) (lf 90169483231246) (lf 3277107) (lf 3277107))) (node (node (lf 1044936280432255112) (lf 819734305474789392) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 1486237360290627659) (lf 9298140900131284402234) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 7584145487) (lf 115461874810913) (lf 7584145487) (lf 7584145487)) (node (lf 3178861) (lf 107762475499588) (lf 3178861) (lf 3178861)))) (node (node (node (lf 1155085) (lf 756694358065217564) (lf 134153707094086) (lf 1155085)) (node (lf 4094074917) (lf 918820094346887196) (lf 4094074917) (lf 4094074917)) (node (lf 134704470319301) (lf 141303082745889) (lf 134704470319301) (lf 134704470319301)) (node (lf 68727732068443) (lf 84671522455560) (lf 68727732068443) (lf 68727732068443))) (node (node (lf 117108525703317) (lf 927837191689322542) (lf 115459727081508) (lf 117108525703317)) (node (lf 12685107357) (lf 981877085797302312) (lf 12685107357) (lf 12685107357)) (node (lf 1126021967331803290) (lf 882794047180668942) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3211535) (lf 882790198755753996) (lf 3211535) (lf 3211535))) (node (node (lf 270353) (lf 1135026963804553306) (lf 1108015264799047788) (lf 270353)) (node (lf 116561924366530) (lf 963865986225324078) (lf 116561924366530) (lf 116561924366530)) (node (lf 135255501365446) (lf 107762474844193) (lf 135255501365446) (lf 135255501365446)) (node (lf 3260741) (lf 1062934183985119246) (lf 3260741) (lf 3260741))) (node (node (lf 59926403915789) (lf 7600761203478323494936) (lf 59926403915789) (lf 59926403915789)) (node (lf 44535388921925) (lf 954873080621727816) (lf 44535388921925) (lf 44535388921925)) (node (lf 111225898279994892218925104) (lf 1157559257941311558) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (node (lf 3211639) (lf 14094073894) (lf 3211639) (lf 3211639)))) (node (node (node (lf 112711552868493) (lf 810737553727979550) (lf 135256305746036) (lf 112711552868493)) (node (lf 3825655847) (lf 7527046288075924013086) (lf 3825655847) (lf 3825655847)) (node (lf 135804250415303) (lf 909815644542287880) (lf 135804250415303) (lf 135804250415303)) (node (lf 1135045110511911098) (lf 1125974681820905480) (lf 1135045110511911098) (lf 1135045110511911098))) (node (node (lf 972878685320454280) (lf 1135006073083625524) (lf 8707908128071660404772) (lf 972878685320454280)) (node (lf 8523341879) (lf 837764097147093036) (lf 8523341879) (lf 8523341879)) (node (lf 6376087583) (lf 2105492) (lf 6376087583) (lf 6376087583)) (node (lf 3440925) (lf 115458116468748) (lf 3440925) (lf 3440925))) (node (node (lf 94569275629730) (lf 6420151563962208682000) (lf 94569275629730) (lf 94569275629730)) (node (lf 7896134315035445444742) (lf 981883683269722164) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 128108608430249) (lf 90170758316068) (lf 128108608430249) (lf 128108608430249)) (node (lf 3293515) (lf 7453367389375915655182) (lf 3293515) (lf 3293515))) (node (node (lf 3288719399) (lf 756688308737998872) (lf 3288719399) (lf 3288719399)) (node (lf 129756131049668) (lf 954875279644983372) (lf 129756131049668) (lf 129756131049668)) (node (lf 68727597867061) (lf 1157554862176436328) (lf 68727597867061) (lf 68727597867061)) (node (lf 3473789) (lf 127557442895976) (lf 3473789) (lf 3473789))))) (node (node (node (node (lf 22541666230281) (lf 89619862323216) (lf 15838953580) (lf 22541666230281)) (node (lf 3288703017) (lf 954846692342661144) (lf 3288703017) (lf 3288703017)) (node (lf 999912930287337614) (lf 113258154360910) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 69826975260727) (lf 78074452492296) (lf 69826975260727) (lf 69826975260727))) (node (node (lf 113810124972175) (lf 837761900606865448) (lf 115461875515460) (lf 113810124972175)) (node (lf 12416639145) (lf 1134993975972691998) (lf 12416639145) (lf 12416639145)) (node (lf 5973286937) (lf 1157515273583230988) (lf 5973286937) (lf 5973286937)) (node (lf 8523800671) (lf 78074720927756) (lf 8523800671) (lf 8523800671))) (node (node (lf 10478164998020239958028) (lf 1135009371618508858) (lf 9002920942854914785348) (lf 10478164998020239958028)) (node (lf 1564833) (lf 7896026214343152943150) (lf 1564833) (lf 1564833)) (node (lf 2105567) (lf 311329) (lf 2105567) (lf 2105567)) (node (lf 3408169) (lf 9933275150) (lf 3408169) (lf 3408169))) (node (node (lf 89464347826477860678565896) (lf 9297870661063897497616) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 119310502125705) (lf 900822188511789114) (lf 119310502125705) (lf 119310502125705)) (node (lf 139104127639757) (lf 127550328455201) (lf 139104127639757) (lf 139104127639757)) (node (lf 3539297) (lf 1212454) (lf 3539297) (lf 3539297)))) (node (node (node (lf 756688309946753158) (lf 878304192119652376) (lf 15838576678) (lf 756688309946753158)) (node (lf 8855234388183685070992) (lf 756690507761254428) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 117661972979906) (lf 1135026961187274842) (lf 117661972979906) (lf 117661972979906)) (node (lf 66528440295513) (lf 1098959682066612232) (lf 66528440295513) (lf 66528440295513))) (node (node (lf 82209907429036952849072136) (lf 918828892922937388) (lf 137453047595130) (lf 82209907429036952849072136)) (node (lf 1548349) (lf 7600959370658021179432) (lf 1548349) (lf 1548349)) (node (lf 138003676356819) (lf 141297177444366) (lf 138003676356819) (lf 138003676356819)) (node (lf 3449251) (lf 10335911948) (lf 3449251) (lf 3449251))) (node (node (lf 105014032031887) (lf 112161125810252) (lf 1044950575827714122) (lf 105014032031887)) (node (lf 1728707) (lf 7896125293534955274286) (lf 1728707) (lf 1728707)) (node (lf 7986815079) (lf 17248878696) (lf 7986815079) (lf 7986815079)) (node (lf 3506485) (lf 14094024718) (lf 3506485) (lf 3506485))) (node (node (lf 19998818348) (lf 918813497277120528) (lf 19998818348) (lf 19998818348)) (node (lf 120410416455883) (lf 1080966173606936634) (lf 120410416455883) (lf 120410416455883)) (node (lf 7583948847) (lf 1157552660737228868) (lf 7583948847) (lf 7583948847)) (node (lf 3285391) (lf 134150754566260) (lf 3285391) (lf 3285391)))) (node (node (node (lf 42334217805837) (lf 819744752848519196) (lf 127556905664586) (lf 42334217805837)) (node (lf 134702591025317) (lf 8855401011470265925660) (lf 134702591025317) (lf 134702591025317)) (node (lf 119311307415701) (lf 725156514947497992) (lf 119311307415701) (lf 119311307415701)) (node (lf 69827243499579) (lf 1044919785072951304) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 116558702772373) (lf 95668451344430) (lf 1125990074983694372) (lf 116558702772373)) (node (lf 16980091061) (lf 9298239969427482083368) (lf 16980091061) (lf 16980091061)) (node (lf 8389369947) (lf 1157533965415399438) (lf 8389369947) (lf 8389369947)) (node (lf 3440913) (lf 1062934183850901516) (lf 3440913) (lf 3440913))) (node (node (lf 1319057) (lf 1135039060579942512) (lf 1126035160866701430) (lf 1319057)) (node (lf 1468229558850879559) (lf 9298239972726016966702) (lf 1468229558850879559) (lf 1468229558850879559)) (node (lf 66527500755017) (lf 111061009776673) (lf 66527500755017) (lf 66527500755017)) (node (lf 3211591) (lf 7453223274187839537166) (lf 3211591) (lf 3211591))) (node (node (lf 130304007577741) (lf 6198817661073102192664) (lf 130304007577741) (lf 130304007577741)) (node (lf 42336231399437) (lf 9298140907827865796680) (lf 42336231399437) (lf 42336231399437)) (node (lf 140753663492272) (lf 1044946175029739594) (lf 140753663492272) (lf 140753663492272)) (node (lf 3424633) (lf 137448886583334) (lf 3424633) (lf 3424633)))) (node (node (node (lf 918828891648401546) (lf 878304192522305566) (lf 882795697253416996) (lf 918828891648401546)) (node (lf 135252682408119) (lf 7527055295275178770462) (lf 135252682408119) (lf 135252682408119)) (node (lf 135804653068487) (lf 1157554855733985288) (lf 135804653068487) (lf 135804653068487)) (node (lf 68727732084829) (lf 8560181037701221892104) (lf 68727732084829) (lf 68727732084829))) (node (node (lf 102814874558603) (lf 918834390481076278) (lf 115461874810918) (lf 102814874558603)) (node (lf 12819325111) (lf 8043699245025388494892) (lf 12819325111) (lf 12819325111)) (node (lf 6375989279) (lf 17248190502) (lf 6375989279) (lf 6375989279)) (node (lf 3359007) (lf 1107962482066243596) (lf 3359007) (lf 3359007))) (node (node (lf 56628003282983) (lf 8855121781696298680336) (lf 56628003282983) (lf 56628003282983)) (node (lf 1646665) (lf 8855337975369133785142) (lf 1646665) (lf 1646665)) (node (lf 1080992019110232232) (lf 1157533966891794468) (lf 1080992019110232232) (lf 1080992019110232232)) (node (lf 3391829) (lf 945866981952274446) (lf 3391829) (lf 3391829))) (node (node (lf 3154436111) (lf 7895981166252251250712) (lf 3154436111) (lf 3154436111)) (node (lf 1695823) (lf 981896877006602316) (lf 1695823) (lf 1695823)) (node (lf 13724918087124272185396) (lf 1157560359734657128) (lf 13724918087124272185396) (lf 13724918087124272185396)) (node (lf 3441023) (lf 137453047545978) (lf 3441023) (lf 3441023))))) (node (node (node (node (lf 1188989886728896521) (lf 734173610880778264) (lf 107763145932836) (lf 1188989886728896521)) (node (lf 7583703081) (lf 83571340410904) (lf 7583703081) (lf 7583703081)) (node (lf 5436465229) (lf 9298239993616737894484) (lf 5436465229) (lf 5436465229)) (node (lf 113039213253971786519593046) (lf 8707502788712033533960) (lf 113039213253971786519593046) (lf 113039213253971786519593046))) (node (node (lf 113810124955783) (lf 954855490918711336) (lf 1107993270808395844) (lf 113810124955783)) (node (lf 12416524441) (lf 7895990182247599030312) (lf 12416524441) (lf 12416524441)) (node (lf 14564384921) (lf 882794047046451212) (lf 14564384921) (lf 14564384921)) (node (lf 1056895) (lf 945833996468731916) (lf 1056895) (lf 1056895))) (node (node (lf 103914386186381) (lf 954873083104755784) (lf 1108000970208362564) (lf 103914386186381)) (node (lf 1548449) (lf 7527109347266800336942) (lf 1548449) (lf 1548449)) (node (lf 140752388292768) (lf 13153894433) (lf 140752388292768) (lf 140752388292768)) (node (lf 3522857) (lf 909808498119360526) (lf 3522857) (lf 3522857))) (node (node (lf 128105521160357) (lf 7600833256674315042832) (lf 128105521160357) (lf 128105521160357)) (node (lf 128106595131529) (lf 8043708259921224646714) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057627309) (lf 134148203528225) (lf 132507057627309) (lf 132507057627309)) (node (lf 3260771) (lf 1720468) (lf 3260771) (lf 3260771)))) (node (node (node (lf 900812294652559497) (lf 963859940656201752) (lf 108864805060676) (lf 900812294652559497)) (node (lf 483381) (lf 783712105525526556) (lf 483381) (lf 483381)) (node (lf 64327403610181) (lf 131949852033136) (lf 64327403610181) (lf 64327403610181)) (node (lf 113643749955258445950943288) (lf 107761266884616) (lf 113643749955258445950943288) (lf 113643749955258445950943288))) (node (node (lf 97316511015049) (lf 94568939716652) (lf 1126027460527210600) (lf 97316511015049)) (node (lf 4094074925) (lf 900812292504485928) (lf 4094074925) (lf 4094074925)) (node (lf 138003676356763) (lf 88521021964302) (lf 138003676356763) (lf 138003676356763)) (node (lf 3383707) (lf 14094008332) (lf 3383707) (lf 3383707))) (node (node (lf 999887088878043278) (lf 113260637388878) (lf 1126015369120530506) (lf 999887088878043278)) (node (lf 1459212463857270853) (lf 918829989951537198) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 843847) (lf 17248977012) (lf 843847) (lf 843847)) (node (lf 3440961) (lf 135249460641806) (lf 3440961) (lf 3440961))) (node (node (lf 3288703013) (lf 9298239956233342550032) (lf 3288703013) (lf 3288703013)) (node (lf 120410282221707) (lf 7896125307828606435400) (lf 120410282221707) (lf 120410282221707)) (node (lf 1648379043114500142) (lf 1157562556342026308) (lf 1648379043114500142) (lf 1648379043114500142)) (node (lf 3441009) (lf 891802896105521188) (lf 3441009) (lf 3441009)))) (node (node (node (lf 86321394720907) (lf 89620667629596) (lf 15570976872) (lf 86321394720907)) (node (lf 134702322458773) (lf 1080949680529866780) (lf 134702322458773) (lf 134702322458773)) (node (lf 972894631594852500) (lf 141297177395208) (lf 972894631594852500) (lf 972894631594852500)) (node (lf 13946306040905085960250) (lf 7305649318299359805448) (lf 13946306040905085960250) (lf 13946306040905085960250))) (node (node (lf 1261056277933719577) (lf 837768497676632116) (lf 8707745998485074772004) (lf 1261056277933719577)) (node (lf 9298010295745849426076) (lf 1134999473530830888) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241820701) (lf 141301338193934) (lf 6241820701) (lf 6241820701)) (node (lf 3375385) (lf 7305649320498383061004) (lf 3375385) (lf 3375385))) (node (node (lf 1315079681447624741) (lf 138551552344184) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 127007486189767) (lf 1135002772065714222) (lf 127007486189767) (lf 127007486189767)) (node (lf 62129453998121) (lf 141302814687336) (lf 62129453998121) (lf 62129453998121)) (node (lf 3408201) (lf 9002749776382260445198) (lf 3408201) (lf 3408201))) (node (node (lf 130304812884109) (lf 6862900447727854010392) (lf 130304812884109) (lf 130304812884109)) (node (lf 59928551661581) (lf 1080973870188331080) (lf 59928551661581) (lf 59928551661581)) (node (lf 958579) (lf 1157560357721391178) (lf 958579) (lf 958579)) (node (lf 3539321) (lf 1126007668915257412) (lf 3539321) (lf 3539321)))) (node (node (node (lf 25840603766799) (lf 918841536971112478) (lf 1062939682348564516) (lf 25840603766799)) (node (lf 16510337207) (lf 819742002056183838) (lf 16510337207) (lf 16510337207)) (node (lf 1108004270019068102) (lf 1157560353292206088) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 114852675792889672658288700) (lf 9002920909869565952008) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 120407194820747) (lf 1080963977066709046) (lf 1044943972181000230) (lf 120407194820747)) (node (lf 12819292319) (lf 8855364991469339918380) (lf 12819292319) (lf 12819292319)) (node (lf 14967070879) (lf 14094180500) (lf 14967070879) (lf 14967070879)) (node (lf 3490079) (lf 8707745985290935238668) (lf 3490079) (lf 3490079))) (node (node (lf 1324114368627277863) (lf 7600761199080276983824) (lf 1324114368627277863) (lf 1324114368627277863)) (node (lf 57729259986953) (lf 8855364996966898057270) (lf 57729259986953) (lf 57729259986953)) (node (lf 15906726091) (lf 1157552658589745188) (lf 15906726091) (lf 15906726091)) (node (lf 3359063) (lf 1044950571801182222) (lf 3359063) (lf 3359063))) (node (node (lf 3154436111) (lf 7527055291976643887128) (lf 3154436111) (lf 3154436111)) (node (lf 52232104534087) (lf 9298239989218691383372) (lf 52232104534087) (lf 52232104534087)) (node (lf 16913440948) (lf 1157562559026380908) (lf 16913440948) (lf 16913440948)) (node (lf 734172510832263184) (lf 1099008061383540844) (lf 734172510832263184) (lf 734172510832263184)))))))
set_option maxRecDepth 524288 in
private def p36662 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2e2e2bf86a90d4e0cac19081e10b560fc45c58d8388b617f25c5d2b91b0529fe3538327064229fc2fe826294ff15f42bf86a71726145c190831901a2034c5048a7f0562133c5ba8b8b257719446b552b997221a9c5c9832706424aea53fcb9109320a4c0a686a71726290427282c9022a1bb435a86e101c600543c686a9171e2414483869d065a0cac021800b257216645be8075085203242898093011e2e0427b8a7ea573005435486a70a360cac19385ab25720fb41d481b116f6007455652c9a59215f4027858517221aa45c786a717262414190831902b60774575817304360b1c0e8872d055e1ae45ba86f1259617b45c180d101a62824520814d259b139408c52cb854e380a964c04f0b0a2e443548b8f0d4e2e4c34e851b258e056c0ee8aeb0b56086c16381d107da1cb423186b917061fbc2f684dd0d054b1e5c886a717260c9c190826b16c24af62f78d08a5734ae4027855117221a9c5c986a90d3a2bac2d285ab058e14942be83cd07da15cc3148377257a4b0c2fe85ff01a2034c5048a41029a0a4c24c84e5258b191408c92270fa94b0e7008dbb1c06178429e83412583148c3a492bf8fc21e6295ecb910d4e2e4c19383210bce4aee2f7826316c14ae65c886a717261aa4195832103c216942d585250afe15cc1f883470bfa2e0c2f68d82a56f32bc0e38d80a56b1aa45c7851706560c64104841b163616dc5c052b38a360cb419380ec9b0732c419583211b0607840e38aeaa56324144838d110016368c1958319008e339c10181f716354abe0fc8d9ca55b10046e952ab8d522fdc2c38c30a553011c08652a78086002a360c7e10d814a9635392a38cce47d62628d108e2b1c548fa8358a5430cac18c801104054a7e023800aa53b03e409440fd85f603f40a1529b85d60a0c187529989b213a492c5297845605ac0d352958d46122c2748512a527122c351828905d6184c187864324b61cfa948c33306e9496692c8118a51f145c20e528d8632145c0a1528b81ee002a944c04300ed49462899251088d49ee0a9927aa50f1ccc129528582a60b3c17b832ea5070bf413a5281864649fe1898202a4fb0d1c1d2527b89fa147a934c4a108c1328619884fd24d2147c1db84a1069d327e64f8ca1065d49e628b8519065d49de1a383f08bb31aa42ec5275876e105a939c73d061d45b6291916d036d49c62e285350b7d49a6934851e95132a24041808114e92a26544807f165949be198834ca4db05ac0d8526b82b2069a934c38f082d499e1998361001549962c18530a4c7010c03952618d3e1a8c50f525f8d7a1e5a92ec69f0d462b7292dc6b70fad496628986ed0fd61e3291cd2390221495e0a98071025149562899253888649463c6924f8fd61dda3c9c6bb0f26144a926c3b70995492e2be85a8a45748ac39652498afa169a923c22b05a605ac0f0524582aa48bc28d832ea487046412986ef24831f6439a523f82d648f6169826281d70554075413d82a204f291dc57d0a6148e6379830f0d761d0a91bc2f7055948d606a923501b5488e1989222a46b128c9175233876246ce8d981b8a463055425280eea45f055407751db8a46476c0bf5229859248a2916c0870e221b463e886d086db0ccc1b6522b8f861bc2914c6a109ca0c3c08c873d244f1fac3765225861e1f043e18740a447114421c52218fd61ef290fc7d10fc9487628987830fea1e2a90dc33107220db290cc7210f5f1f843d75217a3660eca90ac6ab0f5e163a909c25f02e5484635486a7183216d4608520f8d4e2b9c59e520d8d521a9c5af8b590b0e2cfa905c5dd0a4548268f683568eb71e243ad51838f3a1abe3579182a40f07dc0dd520582ca1ca68e4870c8d671acc39452038d661d4a900c3b523ff46cc0dd51fda3520d5a8fdc18323f31acc38a51f78e2a0d6c8fac6b30eb91b3e3f186cea3e7100c8cc51f18a8e1aa42b9857506ee06148f7c35702fe47b63ad87890e2547ae1bb8379069636f25c6c6a90abe15845c65199a332148a3b5c7d10ed547a6359870aa3cf0cd41f4834ea3cb07248f1c16723c347243904b7f8b7616d45bf51df83f206da8eec52323b71c3c3f1879aa3b307fc0c151d784e6350a8eac4011ba1474e193831923a309d431451cf8d52146c8e6c54b074a15ea8e5c44f0bf947263f08702a38f1a9c19383210bfe46fc13051c58fc21b1a8e1c6b1076547068b5876aa37f1a9c22985fc8e5f1edc39751bd817600348ddc041015146e630e8b5ca3331e848d883b495cf1aa4353919915cd46de1908319055946d61ea83b323460d028d9c72723631e243b746b18ede148c35887a0a2c715040fc919522c52b563548add15aa16d455151af808246b6008800aa3570d6c8d4d1850ed1469e1ea91a587660d148d1c76723431f843a4519f88ea189a8cec041017602a28cdc18502fd466635486a70b1616345ab4ae795ce161c5725197880216fa8cac7230d5a1c3c0bf51938a5a14ac8c8c041231f0034005518d8082002a8c5c3d506894626291835b230f1e6c8c2c7e30ead460e39281b8a303148c8b681baa2ff1f44392517d837645ee2a39168a2f31abc8bbc79d0a4545d66e784011bb945ce23d8626a2e3458c8b7c52322db1c948b5c7d10f3945a60c191678e4645963f1870ea2c707e40dd516183f2060a8afc4010769457619583270351) (ReplayFast.packedGroup 6 0xcac19081eb1a1205ac30352f78d4e2e4c5c88b830bda07cc3548b8f06560c846578cb10b12181c575816b03d54bd63548b8f08622e4424c814d25e7013c978c0b925df1b5c96ec6b70dc60382627c06700151cb60f986a9171e1a9c5c98c4f0b12161c5758b7d25da4b7439683f5009e01bc03889af1482053c11084e505920c2436a86b50dda045a976cb910a360c9c14992df25d748bc50452e980d2002a96ecb9117061a9c5c985ed25ba17f463d52dd97222e0c24886a7172617b434e86450fb61ae438d87d70d6e1b5c3548b8f189e161c5be858915d607cc195832125b20c241fa81eb073e056c6f981970c0e05ac5564309809e01bc4d7814f0611313e0f98b910d522e3c3538b930d3a31dc6f78399073e4b6496e87bf0d6e1f5c96f8c4f170617b42488644989f2e440f98c7725be37bc1cc839f0d522e3c96c92dd0f7e1adc38c8db91b9a0ddc21e8c4f091612645048035155a0654973c54725cb0d64971c34325c346843aa52df85220a4c55680351411313e0f98c771bde0e641cf86a9171e4b6496e87bf0d6e1f5c3718c4f17221a9c5c9869d0a3619142f385ef08c62d8407080d114114b760f986a9171e1a7428b85cf0852108c2188b7d170226bc1fa80bb08394b6610f8221155a00cc4d752d58a360c9c917472d83e61aa45c786a717260d1c5be858718ee0e7c6f74309886202e20f9c72d17221aa4353851b0b4607cc1848491092a12645c18b7b14120d1c22e845f01a217fa230c2210b9d0c263538b911726118418485ed0bde2e0c5b080d101a62824520814d09ca0b2496a86b50dda045296acb9105260534958c6e101bd0c26958858517221aa45c786a717261a74196832b25aa29040a584e505924b4c341830905220a4c3f487f1155a282435a86bb0f7a1bcc2e78119085a10c40278b7b135e00d406552d588c21aa4353872d0b461694958858517222e3c34e92d50c8a1f543eb87dd0d6a1adc35d87e90f7e1b9c96c8a09029a038c00a92c3135e4b6e11084310b9d4b663538b930d3a033c0668b8316c2137496bc2c30d054b56149828d141203345b0446183e61aa4353872d0b461694196832108c24b54520807102554b56958858517221aa45c786a717261a7428d832d064e1394164868325a61fa4184829105261ad45568a090f7a03c42e78035085a2dea230cb910d4e2e4c28d85e70bda11845c152d385921394322868325a31f54964c7eb0fd10cf68b781b883e72e440f98aad05221aa4353872d0b4616949588b930d3a146c1968327247e2e0c19e92c925a219142f78b6125a64b5496189af002e282406880f0a5870cb419592c2a5ab1aa462f8c7508a2473e8e78574a5a71aa45c7821f17220a4495885850d3a00540cb87190e361adc35c87bf0dca173c288842d0862038c5bd89af00622822968c69d0d4e2e4c5c892b103e62ab4148923f067a2e0c3548b8f043e1cb42d18585120a241c28d850d091612542e78b8716f61efc1a386b70a621c641b18197002a0e92964c6a9171e087c5c882910d4e1cb42d185a52562161434e832d06561f5c3ed86b70d721efc38d85cf032e10c400a89af258701bc065523f8bda124426e8645088a493c3ea433d83e61aa4353872d0b460f342d281bd25622e445c98b83067a341422984511be636dc2f78cfba47e0d1219ecb8317220f343538b930d5215d42a4857b0a660ddc1a3833d049a17bc2ff92a525850cf619e8cfb237e4a946dd8dbf24161e6495ec6ab0e06059a19ec33d247f1d4c8f4816683e71aa4353872d0b4a0c9c19081f30bfe46fc901c16b04c12c6e39481808ea31c24385c7890ea107ce95e86a90d4e1cb42d2832703e648fa0b0cd7f1b6e05843859203068907ce5c88b7b092a1aa45c7842d0d4e4ac42c28b930d3a0cac18c85ef051a19143eb8da30d6e1efc2e781f3040a2c6a95ec72d120a241c95e856f8ade14c295ec907120a1cb435486a70b4a4af49588b9117260c9c6f985ef247f48fc5b052bd8a6215bc95e52b18e5a2e443548b8f0d4e15442ae8aad25624af42d252b18d522e3c5c8855d155a15441958327035e2e443538b930d522e3c2ae8aad064e1cb42d2923f16c217bc2ad8b7b005a4ac2963c7d90fd934263538b9317222e0c2f686a9171e156c5bd855d155a00d492380d91a111ba635e86e8a57b1a9c19583270bfe05ac0d44a7f868e17f2396c3210e5a0c9c53f86a7258e09842ff52b5805a002a396ca7f064e0c8495e872d0bce0992396d2c902b615f42bf85250b0a1aa45c786a717261a7428d804f03ba2bac2d592d104360b1c0e883ed0e561cb435a86b90f7a1fbc34185090b9e4ad42a8919307514b2695e8a7f0afa15fc292858517221aa45c786a717261a7419683210256290427282c90d061fa435a87bd1a1217f496892770b562df40b58429155a087c2ae85cea57b29fc5c886a717262d842ff92bc94ff16145c886a71726241434e8a7f02b64b245b081730bde0b0c146859904a62df439a84e10d6e1fb434152c994fe4ae4964857d0afe14945c886a9171e1a9c5c9832106320abc5ba92cb0bda2e0c96892770b5605ac55685750aba4b3a968c31906420abc5ba8b910d522e3c5bd85730ab64b3e1538df8a5731a9c5c5c25f0bfd29fe2be8b910d4e2e4c1908319171629fc5b085ff0bde380c15382af16e9)) (q (ReplayFast.packedGroup 6 0xc642d1857f2326082420d8b3f0b6e2faa135c6ed0fd61b8208bcc050d4e301c3548c01022e17bc5b38bfb04d6157456241178d4e1aa42d581dd180a30041958327022e06c4562855d1be6168c2be857f0bfe37e494380431721045e35386a90b56013c2c28c010d3a145c19583190aa2168c2bf8117149e01ac4db814f044210c42e787c50d761b6c05a807d0412106c59f808317d5045e3538c070d3a052c27282c90d061fc435d86f3022d4a1e35386a90b5616146028c0718021a74148821f0aba4a1c0358a4f09ca0b2496986830a1a1fbc2e786b90f814a1e60286a91802157410f82910b0a1a7428d832d064e26dc03a84310b9e1efc35b87d70c8a124424c8bef1426034c078426b8d4e1aa42d581dd009e161449c8937180a301c600869d065a0cac19383210bce17b41358bef01a603445278a1302961394164811909320a4c37686b50dc21ef40718bfb158a087c00b85cf136e108c03080c917d6024c0054bfb8d4e0c9c35492970b552e4632386a7180e145c19083190562133c5ce865117f52e3e24c92d2970f0cac190800b170605ac01d806103cd2e0e195832103c52df608781bd0b12014403d8cae96f71aa42ba80350ae52d8635486a7188630fc586858700de3012556c54915592bae6368c6906f231d2556cc6704e631fa504c645071a241e3ed87618f861d82184c025001507ce045800a82f70cac193918f035d05863548b8f02f62dec2168b910ab61a9c5c9816115d6162434e821b0b9e1efc35b86e3120e2824149814d092a037a0b0c6a9171e2e440bd8b7b0ab607cc3538b9306560c840b085ef16c20c245be85871bde078c520c6a902d615ea4d7c14d25ba1efa184cb91120e2824149814d02f62dec24a86a9171e2904556806f135e08849778308955b29045c886a7172605842f78b61120e282414986a9171e05ec5bd855b092a10b40f9832b06420fd40f5833902b605ac1c68aad0eca087c0cb871f8d7a1c7a0b0cb91120e282414981610d522e3c0bd8b7b0ab6125421681f30d4e2e4c34e8dfb0c8a161c3ed8b7d0d721d84520838d170e0ce41fa4a41920e28240bd8b7b002a006496189ae920f241c3548b8f172205ec5bd855b092a07cc3538b930d3a0cac19092c525b24acc06880cf16c22904161828d0c8a2e0c3ea81eb0d6a056c94352d9920e2e443538b930bde34245b052c582c2241c3548b8f172205ec5bd855b03e61a9c5c989050a360cb4193832115d616246f78dfb0bde2d84068826b01e206840b74161920e1aa45c78b9102f62dec2ad8495085a1a9c5c9869d0a360cb419385e70bfe0584575821b0b120b1c2e787bd0f7e1ad435b87e90fae1a0c32284e50526290450480d301d905860b086a70d5205ec2ff857b0bce241c0f9832b064e0c8494b816b002a07ac5c38a091a1303449594b87809e1aa45c78b9102f62dec2ad8495085a1a7414986450fae1adc5c1814d0dae290403589af044202e25c1c04f0d522e3c5c8817b16f6156c24a86a717261a7496992c50b0e26bc0378b7c82c3179c483843d0d522e3c5c8817b16f6156c24a81f30d4e2e4c6f785890b0e2bac5be8b8307ea013c0378071135e29049628291051a2ab45b0816b02c12e0e483845b0d522e3c5c8817b16f62e062ad8d04920f05ec483834d0d4e2e4c5c88b830bda1aa45c7817b16f6156c0f98905120e146c1938b8116fa0fbc1fa8045009e0cfc6fd858915d601bc03889af148234241488293155a28240058029245d2e062c3833b1b711cb68c680c882f71aa45c786a7172605ec5be858703e634ea0bdc72d002a07cc48289070a360cb4195832706420c640bd8aad17020d1c93e83ef07ea01140058011019249144d7801714112e063548b8f02f62ab439680150d4e2e4c28d83271702162457592c3135e005c9754b818d4e2e4c5c88b830bda07cc19f8dfa8c0f097c683417b8c0e07cc5c38dfb067e0d1c0bd83f4867f1a9c2fe417b83e6181c0c283cd0e5a00541bb851b087a0d1c93e8db907de0cfc02287490e961aac356870d0d8605ec4828907001505ee396837703e600441b0801f19ca36745c0808302f52e1e396801503e62e443538b93120a241c28d832d06560c9c2f385ed0bde2e0c5b0834724fa118c06983ef07ea0114005801101924a5c03946078e5a00540f98b910d522e3c3538b930a360c9c2c492ed15d64b0c4d7860707de0fd41d483a5008a013c038855114822e1c96285ef252e2d825c3cb91120a241c2458b8706ca002a962c6a717260b24272814f17221a749624d098d4e2e4c16484e5029e2e4434e85ed09224b12303c6a717264bb45c8869d06720d1c5c185ed0922137430385510c8a1f5435a8777088d181e3538b93068e2e0c5c885ed0d522e3c39680150b122bac1958327036205ac30385c51be51cb60f98b910d522e3c3538b930a360cac193872d0aa215745568d0918ee0ea40d885890b0e2bac5be816b068e2d8430385ef18f534263548b8f17221cb42ae8aad25b24b7c01a8033141226bc0a68499086234245be92f30d522e3c3538b930b0e07cc1958321195e01540f38aea9a131aa45c78b910e5a15745568033135e00d4504802d25be4b640f98905120e0cb419092f507ea0fcc1a392f71a122bac0288a4125f704a497cc04b001534263548b8f1722157455681f30d4e) (q (ReplayFast.packedGroup 6 0x284296fc01b18e94b3e50f861314314b363538c430d52310428d83a917ca156c00c8c74a563350c240924293df30144f75299a486161c61f92878c2630a2921c6a71886184c617522181a617f28e0c58b161d27be8e0800d001e1a9c4f786a91882145c1958319239f082c20e8de6a38327bc19391c104be48d28e0c0010402470403a8bfb15f9470635386a918820cb419580c9230702440498de796be16dc60c4afd8d4e1aa4620832d06560c8406581eb138a2c3c02a858b195d27be195832706420c644f780d701b6097c922800104020cac190802300ea2fec57e49ef93de2e4257ec1eb1a762b163548ac493df114c5e385e70402097c0688afd13dd35962ad8aeb1b6e2e3e1bd8dca946f1aa428d83a50af62f8c50f8add003a2baa4f7c6a90a360cac19381a713de473c1d449ef864e0cac0d386a90af630042c389ef17c6287c56e855f16c127be193832b034e3004354857b0d3a27bc5618a4914220a442ae8b8e93df0c9c19581a70d3a12542ad8d7f1b3631d40c48a3713de302614992d298031aa42bd8c3f143a2b645ef856116c3007463a4afd978e000410086a90d4e0cac193832118022d840d48d6515fa15ca5b0c327063209d40b0800f0a36145c23d862b1a86003419681450002080435486a70d3a0cac01f80c7009e01e40de8b611a76168c2be857f041610742648de7085230243098be3143e298c61c8497029a0b2494c4c09969e16dc6044de78d521a7461f8c29152629845ef8c3509160524164842725312d86354857b0b0e2d8456c8bdf0ac234da600c00f0002080435486a70a360cac190802d004e0e8c2ba807515fb14942d18d3b03d62b162c3858d1615080635486a71802301c08b8201158a16245c18afc9acb2d9c03a8c058d4e0cfc06985fe97df0cac19381a6978f116c19f4b6786560c9c01281a6967f17bc6f34ac58402045c60286a7180e0c9c1908ac504c64a1c6fd4ac58402045c8e38de4949f0e7c1a54a138ea205924dbc6bd0db91cce00b8c74840308045628c050d523004195832706321ccc2bd857506ee14cc2a58549040a09dc59f816102ea369c6c885b70bc6184c1aa8939a30e148a399c733167e24de195831904091cce60286a918020804562855d0e5707e46cd46078cd2148c151918284030804027815b180a1a9c60386a918021a743038bc7085a156c3958afd02d62d9c2f78b911be64b642b9472b8436162416381d10b9e488439546078402013c0ad86a7180e1aa46008607002a00cc4db814f044210c405c86d50d6a1cac3998b6702d62bf42c482c703a11cce3038035142600cc4db8c050d4e301c2f787328c0f080408b8c050d4e301c3548c010c0e17bc2f68b6717de05ac57e85890e6a034c6834735865a0cac03d807900820322303c201009e056c60286a7180e0cb41958735136e03240208607149e01e427282c902d62d9c146814b2485181e1008117126e1a9c60386a9180201ac57e85891bf6181c0b947358402045c3538c070d523004196832101621cd40b58afd00f601dc2c480431bf6097c0934735829e0804027815b180a1a9c603851b065a0c9c5b382c3051a1ccc50980f104a61cd435b86ef12724b3452749398d4e046c06786011ac91cce6028499051a1a9c60382c3029e056c12987330d6a4ac2100c15b022e30143548c010402156c2ae8bc7158a1ab44db91c1029e4b3c0b58b67127217146834939980a0a343538c0705861aa4600855d158a156c5e381171272094c39986b50dc24b7c00a803514264bae24c80e2a5bf154428d83a9069e116c2e28dfaa5bb0cac193802d035d4b3e8e08c050d523004100855b178e157456286ad136e045c49b86a7180e0cb41908afd0b1232bc6fd8051149e484c09551c1980a1aa460082010ab62f1c2ae8ac50d5a26dc08b86a7180e0cb419085ef0bda2d9c5f7816b15fa2df452780d302551ab6196832b0066032a100c117180a1a9c60386a918020cb419086ad16ce08048e0816b259e2bf45278589025637ec06985ed17dd470608b893706560c840f3816e8e2f36741398dfc840347043568b6702b63014354832d0642179c12f812b149e4b3c562857b05221a9c6038321065a04ac52782c909ca052c28d832725ba26dc1008015002e03c450942018d523004218821f0d4e301c34e832b0632065c38b87190d6a1adc3f486d70e7e1a0c05b830f00fa0804105920ca5bb1aa4600821f180a1a74196832b01960054018819714261c6c24c86b90fb61912967c6ad16ce470408b86a7180e1aa4600832d065605ac0d08afd01962df44db52c5a59e3672356c6a7049a17fc8e08c050d4e301c2f792c525b21ab429185e323a6380296cc327063215246d18e01259f09dc3a4c27302c11ab63cd86ad0eae1c3c3cc86ab0e9230143538c070bde314416191c10d523004196832b0aea15cc0c281a106ee032c6d189b702fe06041108341252636ec1ac83911b9d4b162a08da2a50f17bc5b351c18642045c19586a918021a9c6038def0b12079c57e4b9d8a4647041d84117980a1aa460086a706420c642d58117250e168c292857d248e15d456282af0aba4b3c5ce52878d4e30146038b67172217bc1958319040a368c0fc8b3e97f71a9c35485ab06560c840f04beb86821d440b14b918d4e17fa08bc6a70d52045c60085170656) (ReplayFast.packedGroup 6 0x27be2b9802d0ae9258e69b87338d521ccc2ad92fc8e671aa49768bde8d7f0cac193926c8d57157439944438d521a9c2d243ff8d521a9c2b985250b4903fe07f89ef09ba10f4354851b187e25844b183ff0886287c24986bf0002035c06c86ab18c6013c1f5807100da046c58689c304362a540068c4f074a28dc0bd8cb18a4a15ca54ac69d0a2e0cb49468417152a305c27b80810a2602d463d879098c71aac00089630d3a0cb4195832107e204a42bf8c4f251e031c1e58c17138603d407d8a95177613dc04082e70a2604cc3bb878a989f1aa43538327001a28dc94b85a48d571aa461f832d0656108c21886ab182e270c1f58093018d1afe4f786bf12c6258421e83f1065a0c8497d80d68ef31b8c3ec878e8d7f258c4b089ef189e10f406b444387fe258c4b080ff13de1374196844314c60b2435f800b18c62a54658877907e201a4031926300824a32658c517065a0c6400a8cb10282012c1f84c63865a0cac631801519620fc402583bb0092330460b80c70102270a658c6a9187e013c034806302322c344e186f1043610c405c8c7b8d721b62631c6a9187e1a7428d8517074a2f8c247842d0ef20fc4027804124b2105c27b8c168ef3146c1d28be30096354c6aa837b18c51afe195832706420c649228c2d152a00045318517001a1de460b8417076e0fac08386be985b146c28b832d064e0c64917800d02891afe1f883ab0d7e2a546168c17076e30e42778115095f1bd42578c518d7a1e1a616c32b064e0c8418c92450ef31aa461f8023001a00ac01489c317c62b742bd80810abe338a35fc517065a0c640a045078d061fc435d86f30229110e4b18961065a0c846b280cd16e617cc221800b00ce0fc402581288887373c6dd851b088600ac1d244438d522f8c1bd837918f637cc014857a87ff052c0a68a63143e35940668c510be62dca07fc9ef087a0cb4195833107da0d341ff80ff029a053c50f89c30062032a07fc3ff12c20cc421e834d13de0fb41f384dd0a36145c19683270642110c2838487092630b450f8d1108f648bc01580310872002c4e180ff253a040c0238a9514c62eec20b82e70592045460b86eb01021afc37b81328eef1fd437b444387fe25843548c3f13de0f9c19c833109ba1a7428b8cb108864954289444393de0cc419c83e707fe1ddc21e834d0886258428b8779187203fc54a84f72533105460b40ff8a360c9c07f80f50016035c015922e8ef3258428b84eb09de305c54a8417013e026c005444389ba1a7428b92991872133c32384430d024b1c3bc52998a2e0cb418c84ef02822a5292ac42308621aac60b89c3082e494e046800a99631374929477792c2137434e832105920af41638a6317762c3492b80fb01e64a2c61c8a9509de4954355c6a9187e145c2118431182e270c049841687ff10f44f783ed07ce0ce41e684dd0d4e1a742f68491088e1ddc3bc86b50d6e1e343f68683060e0b2416385fd0d3a373c6ee8cb107fe0ec43b386ab0d8e01721ffc3f907fe144a4f7c43d13de4706198834e93df057c35386a90b56080421e85170b461494295852d0afe10548e085ed0be6305c5b9929913de36ac2008daca5331aa428d85750ae6491c1d28b7b005a035c032800aa383145c20a851b1b9e36ec6ee833b08022f341d18da303f247c26c0c6430c1212024f7c51b06720cec1d18be28f9f038c13581188e6b1f8c3e7415f867e080435486a708a6057c295895b12ce168c2c38de482bf057c5f7816108a62f1c39a89ef04021aa4353851b0a2e4ae46be847d1a86360496285a30afe2fec292919308364a426bec54d0c5131a6021928c97df0c9c18c827482bf114c21e8bc704021aa4353851b17de0ddc1d1815f0a9217fc2ba824d04be06146be8b8318d135f635486a70b5606f46be415f978e114c21e82010d521a9c28d8517064e0c6423c827702c2350c6918d81258a16ac5c885a3037a093412f85250aea06140af91d71ae13606354929897df08044f78bc70e6a2fbc5c884530d520cac193825f01a200f46c085290ae606a26c0cb8718d32b146f24bef8d521a9c2d58b910b46097c068852d17f600e45b0c06100151cd6354851b06560c9c39a83a515fa2d845c58bdf17c62e4412f81b1237e2b0c5c7c55d1bc52e2e5758385171d2d8639a8afd0a360e94354832b064e31a46d58db706fe2f7c5f1855d25ee2b0a57ec51b074a1aa4353857b17162fba39ac6a70bfe08045b0854b0d5215d42b9837725aa1cd46dc8ac504be2e0a562c6a90d4e2b148e08c408e6b0cac0c282010d4e0cb42ff85fd180a093412f843d17061cd40658afd1b0232bc0af805700aa260a57ec32b064207ac5628afca6070594980c24d0bfd4bfe022800aa5ab061435486a70b562e440de824d04be46fc2fe843d1afb36d46be815f82be1d463a88342a58b37f4193831925892d864f782010a360ea497f92d516c14bf62b08ad882e305640b84b6186660cac193832116c249ac0d8825f02e6002c06a806503cd2d8628d83a90d4e300497e858718862f945108adf0ab62d8297fc3330d521a9c28b832b064216ac5c885a30afe097c292852d03c20dc48c6841aa5fb146c1d48def1b7231dc1c292ed17c54bde95c81b0a5eb37f4979cdbd07aa377a976c55d1585359635380cf019a1802508c51b07521aa450e8a1f1aca)))) (q (q (ReplayFast.packedGroup 6 0x2b1495b4aeb8b0a0cac190804b03ce0fcc56282009527012400546b582d6342401f449189221ad437686a90d4e310416484e50f7b052c08a44918d52052c61f86e10922287424c829301bd1246354849116e21a9c28d832d064e03b43de80d10bfa34fa248c6e10d4e1aa46208c3f0bde2bac50e8a93092212546108bdf0e7a1aa44ac895b0a360cb4195832706420c6407692451a7e057c22d802b0d7e002a549c6a9187e0a343538c410bde1a743ea86410c121b845758a1d15264aca585cc290c260582549c6a70d52310461f85ef049a0c9c18c8d3f0c02114c549827502c12bae146814b0932037a561c6e50e371f0c38d47cf829a1f3a549c6a9187e146c28b8d4308fa4a1a545c6a723951cfe18780e10e7e29563ec86e294930cb40208c688e7b1cf4354895912b6002c0218d10946f0cac18c820a942f000435489590a2e0cb41958327063200440a281af1526152c2b99267182628460408cba8f83000435489590a2e0cb418c92670022304c62e814501022a4a39eccef0d5230fc39e8a1d0526126402786a718821a743e0850909ca13742708a6118420804069807100da2dc458589c10bde086435d86450aa226f400c801717be4b7456c49bd829a4bc24d6c6e30fb21b5a4b1c4990d7705343ee86bb0dce037a495cc2101a62dc23e0c6a9187e1cf450e82930932053402786a71882037c37086b50dda2bac530811b1a211dee35d877a8f7b1a9c3548c41187e17b42f78c2101a22dc239ec32b064e0c8418c92450d5225644ad8c3f0e7a002c014802b0af6258a39ec32d064e146c07686a70d52310461f8517063201040a28a930e7a29840678d6500ce019461082010b562c2c2f6858d1bf51cf60a48043009e1a9c3548c41187e1a7419084e505922bac37686b50e7a1f0458587bd15b20a4410b830f05da0b9c0b09237176d1ef63548035005e2f7c4e082190f791f0635386a9188213940a4804f15d61bb435a86d500820054195831900c201a44e08201085602e410a820316b11ef6354842f02961b5428d83270172005400c922f14391afe354832d06560fc4024804b0776031c9468c1313822a4c0408cc08d730a4c320846181c60ffe3ee81d18f2a1b9a08bc3e101fe0de439540ff83f23642048c6a90d4e1a7428d832b064e0c6451b8117074a02442a885730af60ffc29285490b464a5c10292c301fe074461f89c316e62d74216814f04420b0c2e787c10d721d0494d827d02c1074628d83a501fe0c64195820508c2074458883e106f607e463343e183f236320e8c5ef25b103fe18c832b040a2f8c5b28b330bde07e46d140918a36045c1d28a3701fe1aa4196832b152a24a44958bdf17c62f3c1f08c4d1be617bc5b280d301a22924508829303a22b0c10f86ab136a032c064804f008248a4005808f01222a2c1788b3283a3045c54a851b074a2f8c51b83e11be617bc5b286a90d4e0cac19381b10d7e07442d243e1822e146c1d28a9517c60cac19381af0e65074607f851b022e0e945e78be3146e145c2bf8415179a07445b285ef22e907460ad86a917be1a9c069816b149216ac579814b09ca0b241f8821b009e07449158aea822f146c1988117074e0d2c1a683e708a20f845f18de3135a31b428b87bd253126b61bf8dc68fdf157c96f43e18662146c08b83a706960f9c28b841507c11fa60ac800a87c3045c28d83a706620cac196834b07da032c1f38327035e0f823dec37f080231c235bcdcb080237621f0c51b074e1ccc6e58c751bb210045e68acb003626ea08bc331146e1aa428d851706560c9c18c811706960d342b9857b07fe0f9c2288549082a4a5c23c820507c2118435b87bd0b6e2f7c1a98c288f7b2cfc5b446b796662d241a98b4e88c30c6419582051b9e36442f781f916210f863548c3f182e16dc5ae411781fe1aa4353851b0a2e045c612927d08a208042d1857d0afe10542648c1718720eb46ea41178aa203fc354869d0a360cb419583270fd20f8408b83ed24fa032c6108c1b137a10c411085cf0f7e1adc3eb87bd0fde0a4c23047ef8d3a146c28b8d808f7b146c193849908c348bc50b43e18aa20ce41988a370d521a9c28b832d06560f342d5834f0b461144292857d0afe10542ba84c9183a0f8435a87bd14aa1fbc065924708c217bc6e78ddd1b4607e420091f088c31aa434e89ad08c22dc23f7c4e10d3a146c28b804f07ca1dd435c86f10fde2e2c575847b16d6034c52c4aeb8592046252ac517082a1aa434e830d1892312c2e7840118251fa607f855106720cc435486a70a36145c196832b14aa49f422882010b56168c27085250a5a15f42bf84150aea132460e83e10d6a1e343de87e9019601840ee8b6700151fa624586a90d3a1fa42788513029e0c342e789c08fd330344dd814f15d50f8660e84e10d3a1dcc3f48b8b16de0f941f0804f075a491c5b44c1d8d5210a420f8c1296df1aa461a8b6f0852491c02783e494ab119419886a90d4e1a7428b832d065630841a783e707da032c4de814f086208842e787bd0f821ad435c86ed0f222bac60e84370992132c2be866901f6295427282c902292e2e2f792d695d7135c94a4a378d4e360c28d83a515fa2a5451b8be2952b2e2c5758dab06fe36da51bcafd01fe0cac19392f70a360e945e7845315fa1ccc6f140ff81fe17b421e833f1a7d) (ReplayFast.packedGroup 6 0x12be5c78ade888710b42ad84951411057e5c08be480e301c435389652426471c3538967095e179c038815f178e110c283804f12ca145c0058c05008a018c53284cb0dda2712257c0710d4e2594196832b064e484c2578011001e069c06489c50782266a336cbe50ab634da257c51b0a2e46fc3e0836b88f60cfe5f7862a80e31a9c03885fc826709e419f4071826601c40af86a712ca259c229845b07ea1664298836b013b1a9c28d851708f62fbc5c9862b01390dae353854d17de0dac19fc09d172504ce038815f0d4e25944b3833f08b60fd41f885990016044e353832106320efc02582ad177a19b44c1407182be1a9c4b2896700d201c400541118a9214c2038c15f02660fac353806f138a01c4532804f06560c8436983ab029e1a9c6168a97022230641db8c3b09b213bc257811282230244218822102211b4e06a825f03c504ce04886a702be01bc4e28431044201c45328069009e25944b3832d0a2e0c644fd800b0fde04cc1828c190222051454b43058a2e106a099c32d0a360c9c006801101de2bf422d80d68223053c04084f7016a1b4c36c87f50f861bdc3788133060a04423f7c6a718860244196851706560c9c18c899b0fde00340d48417028a2b7c60c8a970aba020467149fb8d4e077412f83ef08b61802376cc3b012210c4110814f0d4e145c26c81131ab21bb43f586d5016a102403e841b18311fbe04886a70a360cac19381b1074e2b7c3f78be493371a9c6218091065a146c1958327001e06a40778adf0d562882430c1c91afd1f063538c430a36145c193831908fa09e4617899b02c1141e04886a70d3a010c08d800b12ca2184461814b0b12141a04dc6a701361f040af8d83088526d635486a716ce08023e0c7c117de05824d0c33307260d2a3e0c09b0f822a2c2218201158a1a9c35489a108870fc41fa857f088526862d58d3a8f8309b46be832d0a360c84095809b0122145c23e809d134216243e08a63133629624d0cb0d1606266e3098d428f8309b46be851b0a2e11f42f3809b06420cb4095832701da1f0404e814d0d3a141a3e0c0910d4e1a744fd89d5143e288450c92cf058e1394144858909162cfc341409b81360ccc19583210fd20782379c14d0526126406f83ff0c89141e27282c90a0d1ad63f887950de50dd6199851b06ea0dbc248c54b07510f06354854b0ae902769218d428137179c196832b06421ad409483c1009212440f3809b13420c8419581e706320ab450e87c1130635745458d5f1336270204dc32106320ab40248a1d0f8201f4353809b013a24ac4da8a6514ba4aec52347c18d4e1f0250ec6a70a2e133c4e1c57d0cd126d61908319055a161435389b50f82260a4dac14b0d4e1a745de8bb1150e1394164868309de0bc43f981330d7b1af43804983854e35aa248c3c100921244190832d0d6a04a42f383330d521a9c28b8319130614942fe8a1d0b0a16ac2be9277099e0ac41b8808d013a24ac51c8a4119220244353869d0a360cb41938a3f01e201444e189c5136a25e42ad8495181129063538b0f16124aec5774a3f8a360cb419380ed007128e651c81b3148d28760248333065a0cac1f982010d7e2b14065808d1bb632bc1b883d7072636e24c1c049088628721e0c321065a1ad409486a90d4e0cac18c80c71306013435f83bb0782082452085a5147d2906190832d025202443538a4114ca162451c4a41865a0cac06380910d4e29042c489c516be30640288083190d29060488b010b6e2ba251fc32b0632082419680c7195e33940fe89ab147e014457446bf8d521a9c10085ab158a1afa50ec3f304022b146b04a17a44a173a4e0c0911776157455949a186661aa42a5857506e20e444cdc3f1133605ac5c8499b86560c845fd81ea93070cac18c832103ce1ad4026857f0d521a9c2d183bf055a19b41958319041224ac4adc1f91a9924ae3538b5f16a64aec59546b58d521a9c28b832d06560c8418c8aeb0096011c063849102561ad410086bf172216ac92385a30a4a106c104857517de0584314892b12b6014c64d82731965256e0488a510b6e28fa495c0911386266c4d5855d02ea366a35fc32b064232bc0f386bf1306015c4d046bf80a6015451c46b5865a012c1958047018e001c35486a707e60cfc93b86bf0b4a1ad42ff46bf8666145c292841b06e11ad6199832b064216640f092470a62290435a854d17de058435f87330e7b366c1398df68d7f02445f189c30fde2b72248c15f178e0fc2048c6a9065a0cac190895b12b21cf42488a61025604a40488b6b1aca057c495800f0016011c35f80c7072600e2495c6a9187e0c8439e832d09222984095892b16d6359450e814d0122005434e84990d72182428d8517064e0c6413e848116151f062be866c81232dac5b4873d0d5212445308321065a04ac4ac86a71882256c6b289c10c02116c1fa86bf01221f0400549c18d52124453083210e7a0cb409580d3067d1f063548a1d06560cb439e80cb1382285c56c8c01002e1f025b5c92b1a7d2da65b4892b86421cf419686a90922298409586a7188230fc2f685ef12552da639e8321065a1aa42488a610256057c69f4b678b562b14657426b9ab20f7464841158296038c135811496cb07842d240918b0a02425acc2c909ca19fc59fd2d10c812c46190832b03c21aa435382010b56)) (q (ReplayFast.packedGroup 6 0x156c2ae8be515be0e4c0d841138d5202762a583910ae501c6099815f00e21a9c621832d0656110c28480e3013a2714064839906e90276099809b188a024434e8551013a044c02785850166037496d44438266337a04ec6a7026602744b28967190e110c672800b0266026c66086a90d4e0cac190804b08d307841f885aa82671a9c195832d02be19b423483990192271428b83270632051454b808118320d74369813288d3026c3538c43012234dc2ae915d15bd0dd6354850d02bd038e6738ce30c6233a204dc0e30d4e0cac196809b019227140a7815f06a2146c28b8327063203bc0a28a21152e00645f2837506ba284460c43758d4e310c24c8293064e0c6461784f301be1b7c3fa877f08d21824921827d1725038e195809b0632082462e86a70db9026e0ad86a71886024400a866d03d6026c019803115be28842ae82910d5a053424c8ac301c5026e03886a706560c641ba8da30136339a1bac6a70cda310c04886ab0aba2b7c01a8a21138a053c1ba81eb002a0cac18c863d0c76038c37187d90dae02dc10586dd83fa2d7a221c04f0d4e25944b3858508860fd45328053180d1ab614881968d57057c33683991a6d026e0ff809a8cdb057c35580910d4e19b462146ab8d5214362a585728a1315348cf44d98802335a257c3e9008a01d2230c6dd0e8e1d92221c32d064204a4575800a8847137c3e74375802a1a9c6218091065a0cac2868509086210a44e28c07018e00cc018806f00da013c56f8a21161e299414882c50f9d07ae04886a7043e088456f80331389044e66386a717062c3c0e48ce4813b145c18c809d001e0cac089409d8d4e02745f2832d0a36145c1958327063203244e280ef028a288454b801918ba01fc04d415f8656145c18c8113883a082c3538c190fde024204ec1eb0d4e027460c40dd8f8a1e5436d409d8d4e0dd4048409b84162d7a038c6a71886024434e85e700e2057c2a8809b256628840a68293093219143eb87d90dae027402780dd022627141108431017200645f281eb18320dd651b87ee83d7145c1b0841c82271aa4196832b0192009c012857a81bb027402786a71886179c038809b25662884149815f0aa21a7424c86450fae1f6436b814d012201f40599183138902ce1108431016902763538c430bce01c404d92b314420a4c0af85510d3a126432287d70fb21b5c0a68091065a146c19383210256299404e89c5044210c406e80b300fa004405a80b700a2014c00c8017161e301c5f28adf252e49f430040b38d4e026c04e89c500e2044c64480b3196d044e353809b013a271406e807118bd037604882210d3a1a9c62185e700e2026c9598a210526057c2a884990c8a1f5c3ec84310dae0534196851706560c6400a800f001a02dc0a2841d04162a5c60c808516bd0276196832b01960034063409b82be154403885e70d4e310c354869d065a146c28b832706420c6404d80dd07320dd40958a650226288414984990c8a1f5c3ec86d70f7e027435685750a9212ba04ec14b002a154404886a70d3a0cac19089c5006e088421892db0342027405c41138d4e0c84038832d06ea04ac532814b02be026c06e839f002a1544621896512ce2dec01880350a4a271456f85fd0522002c0f58053180e044c93b41eb812210c4110869d06560c8405c86db0f2a1c743e2819725b6056c2c281eb07ea26d21bac15f0136037400a85510d4e310c4b2896701220cac18c804f06ea28840188035138a2b7c0a7822108620a4405c86db00161e54020871d040606540fc8b5e86eb1a9c62184990526026c00a814d0bce057c2a8846081bb057c04d80710d4e0244354851706560c642b9854b01ba4acc01c80bb239d037603886a70dda057c04d86a90af6068435385ff17ca00542f38c4312ca259c048869d065a0cac06e82930072110c06383390016012492383f116222c3a04ec0510b0a07ac587409b8d561a9c62185e7065a0c9c038851b01e22884149815f0aa21a7424c86450fae1f643c7814d12ca259c0488321013a026c1c8837506ba306421185fd08be10cc61d800b09d6010c289812709b229921bac15f013a1aac1c8809b0d4e25944b3851706ea002c022804108350276355851b074a2a2c04e46d38a92189a355c6a7064e146c0af86a90a2e0c642b985490a9612be13b92b11725057e257832100e20cb40af812b024e010c283c6a712ca259c00544af8d4e310c048866d0a0e003c3538c430122146c1d1802d151612ba283c6a700e24acc5108c4301220cb428d832b0f822f9496e83a715be004435580c91389057e03886a718860244196832b0dee4acc510815f0f821b4c5f280cb25ba27143558ade82bf1a9c62180710dee0244007815f0a36141c1d146d38d4e01c437b92b314420004196851b06561cb43e08be5074e1b4c00880c900e91f06353807118862e04048472d8d4e0cb428d832b07524b345f289c5152a004406446f78d4e01c44b28967065a146c19583270a0e1bdc07883a914422f949668a95138a1cb404d46f78a0e1a9c532814b1886024428d80150dee0a4c24c87c10ab615745f28adf074600cc04d89c5009e088421892f08fdf16dc5af47c18d4e310c37b849905260054532814b0bce118634e84610c891bde35380710ddb0cb428d832701da2882369c6a714fd141e54580711a01) (q (ReplayFast.packedGroup 6 0xcac18c82090a661aa42a4854d1bb2371420583571686156c5a247b980e22d4c3288b2a8777012c6f0851709922a2c9058ddc81c70cac026807d0632082429286a90d4e0cb419082b10f72169451c8045018e04a407183bb136607f44c189a281c70c841968045025201f419580c706320ac410486a90d4e26a41df81fd01c624ac50f89a7147a2c845238051196926a6190832d025201f419580c706324a3410486a90d4e1afc0fe8a1f13522d0c5a389a716fa28f24d4c5b31352020453d4a1f95ca16cc57147b9809a01f429286a90d4e0cac19087b9060a01141dd8a1e8f7328dc19083190562013403e832b04121a9c51d892b01c62d1c3dc8b2081c724ac35480e30b662d4251dc1fd009928e60778d58946f149435486a70a2e0cac19084cf077e011450fc5a303cd268e5928a3b16522df44d14a09993607346ce49b39a9a07dc5708ae71ac103be026807d0d4e0cac18c83ab1412082450f8043133603bc51b8a3f03fa26cc5a48b470c962d0251bca1f0086013429286a90d4e0cac19081bd03ce168c1e68a3f142328dc1d840ef809a01f4195832d143e010c063899b06320eac1048a090a4a1aa43538321253a040c51c85a501de28fc52089b31422291e0d9864d168d29063548aff0b6a2b8a51fc409009928e650f84a90086013429286a90d4e0cac19081bd03ce168c1e683b3146f1dbc3c48727144307f40db4a1f809a282429286a713f619a433382a30952287620483b50ede1e243938a1983fa06ea4fdc32b00fa0c641048321056227ec2048a1183fa2c824fdc6a703fa10245a48b470f7319346b5404d8f7201344fd8a0987561ee4182404d8f7201344fdccdb009633024e2c379068101363dc804c81632bb43268b06809b01341958319041202c429286a90d4e169467283ab19960fcc64381f9039a0f74570404d809a0104058c043198101360de83ab0a4a1aa4353832b0642079c2d183cd07e2013405886690cce0a8c25486c7a42e06e2058c32b06320814023851706420c64158832d0d521a9c292832b03ce168c1e681bd000227143b387e10d8e050405680b100b632424e2c3ab0a2e133c1d983b101c7038c4dcc5bb0b6e0242071c6a9125616cc59286571ad501361d5832b06320134104899b19d626e41d8840119be335c545854b0a9a332c67480e303f21a445ae49b98ede1e2439389b5854e06e24d9ccb50a4a1aa435385a507e637fc1ee87ee9337149435386690206199a4b3cbf917ea162457b49658a46461c1ab47ef84021aa43538be70b662bd42c48be880c3292435486a716862a3c608807f1372018c0308be70b1a2bfa3ebc3ed0b451f065968bcd0b6a2f223dcc0471a211dfe54489b28ef3006410c805113791cb6352821f0abe173a380c5bf07621bde8d887b88ddb2c648dc8b4c81cb039406c46e7846a0322372c2dd0d191b8e2fd868a8257054c09546dd845a079a36dc2c90d011b663bb86de8d5b0a6404d46ab893a140428f43e58676109c1f2466d826212c46288700869f16841a7450d82960b1402881188a0f1a8426e85f30d0513ce19b84530871110e149849907c3144c3bc80de82bf01141e2409b893e03b2038c09b00e21aa4353851b06560c9c18c815f001a00441d28be5152a08145af857307c203fc2a4837b04fa2ab45c9415f82be01c4020850682bf026c22183f100e201240af800d0a0d110e038815f001a1a9c4b28967065a0cac1908c070886079c58789b500ae299494f8128888702443538c070852057c62186a906560c8418c85850b5607842d185250afe110c4e284f3006606845f282050ab61cac5af44f381361a9c62180910d522b7c2ba855d0a19110e0af801500e201f43538c4301221a740a78221016e1b6c36c87950f861f1437292db0ab615745f28adf006a288414992ea82bf026c3538c4301221aa4196851b06560c8406589c502be301c27981e708860ea42d18be50afe156c286cdd91b6e0f5c65644f38d4e301c58780551369110e2a886a702be301c195832d019627140a7809b00e201f404886a90d3a0c642c292db0b461f142bf8795040a1b6c5af80b307c20f5c1bac1f91b25057e195832d0196026c038831907e20fd4024815f0022103c10280a882bf161404886a706560cb406589c5086208840a7809b00e201f4621869d0a360c641d28be50ab64b6c3e282050f2a2d7c36d83e101fe0dec05b40ef86560c840f383f30d7d026e04886a7065601c4077809b0092044c28b8319040a10546f340ef8d4e25944b380ef001504ce2a38715030103be353832d064e01c428d800d01de288404d855118860c6413a8b9309320a4c0a6869d01be347437382730f2a1f74321409b8d4e310c4b289670122146c04d813302be04cc04d86a712ca259c00580710d4e0cb428d832b064e003463a83a7035e03bc5f28adf003a28820f5c00b001a0e9a0afc55b0aba2f9456f92b5074d04ce04d807100fa1a9c6218091065a146c1908041008e04a4532814b0266156c2ae8be515be0e9c019801503d600d44e28a2108620a4c24c92ef016d026e03886a7188625944b380910022057c5f2855b0136002a0afc6a71886024419583270726057c2ae81af15bd057e03880110d4e25944b3800b026701c404dc0471abd01c63538c4301220cac193815f013604cc038811319c6) (ReplayFast.packedGroup 6 0x149c29286a7064e0c841578ae515c62b1c5a48b4716421c3c32685491c0a09dc56f4ae586420c6415781eb03fa145c03e841d0656080c4c18aed16411c3e3878d9a94a31aa4528436786560c640f5807d04060134294852715ca07f41b34ae59a660cac18c81eb00fa080c02685270a4a145c577841d03fa2b945704aef8aa20cac18c81eb00fa080c0fe8aee95eb1a9c5f0864b17a9291e2e28dcc8eaf1aa452387570ac215745e447578d52303c2af8bca8e1f07ac5638d330a4a4a94299854f1b9637e46ec864b076a1da43f187570e1e0d6c8ec846504da18aa577c51703d601f420e8aed15c2357a576c1eb08163552575c18f03012b965638ae389860f2a56fcb15169218445a247d38f6e1f4a3f3c7b70fcd2b766cd8da715c22b7c56e43678e2e0d9c0054ae18d522a745a2855d16852b7e354860f0b662d5256ec09116ba15745524acb8122305c2ae8aca8e7b1cf46fb4ad9835e2b3e007800a948f1aa45234aa3898e199a3a4d16f240d1c5e38b87491546156c54d4a7b94f62aee567855b15752b5e35486a7168616245a34ad386b62b368c28722959307240dc4ac78812102c6e24ac582ce1c0e29192bf0e0529762a68319064e09dc2a5836314b22972561ca5902c12ace0488c390aba2b4a556c6a90d4e0244619864d17552aae1ad85bf154f2a3c3ac479d8bba19d4291865d243e1e7254fc5c50b7d1f0635487c0953348240c14a9794ca1d62547c7d10f6929f62f0869114f92a1e8b2874a94ff4b041a24a7d8cbe1f968bc87e494f71aa45e98c310ac22b3238bc6a90e2d05a60c5816894cb1f443da85c094bb292469b499b982e2d142da8c0e86d72dfc0b041eb8632266c2a685250d4e07ac33486670a36145c19082ad098a0daa520c6a9184e18445c2499b8a4a1a9c0f586670cd229044cd80110a960cac18c8205009a14a42938327064209dc1568101015e05ec1af836914b2292439586ed1bed266e29286a70cd2199c1958319040a1aa428b8327064209dc15684c7082a29640b08b7f13362c548ea8dde94b3475c68e4a418a4a07ac9528cde93471aa435389a292b71d6c1ad473381221ccc520855f17c51dbe3548a5c8e9315742af8b308e2f2d545508561165d07ae4ad81eb009a14a4293832b064e0c6438b854d040a09dc3b791ad06320c9c13b8ccb19d21a443a4476f8a9a013429385250a36145c6758a3f1c0a103c37683cb098611f238bcbef03d6256c1908319055e0cac1028d470e2e15243b7804d0a52149c354851714b20a9c5958b27164a15742d98a99164205ec20e4a61876e168a52cc7170c5607ac4ad832106320abc19582051a8e15243b786a90d4e146c28b82a714c216d45da864b1756130c23d476f8d4e1cac1538b2b1652192c59184c31bc51c5e0f5832106320abc19582051a8e1dbc153871714b129765a68a9f0aba2d2a4adca5d06560c64102855106420ac402685290a4e1aa4193898312b62c9c592855d0ab62a6458e92b5035d29862a8851b01222eec53085c50ab64abc5cb83e70745298e4dc86a9174216d45d24a5d94ba15246af4a5d86560c641028321056207ac4c18d6b14ba256c38b4a61812201c429286a90d4e168c1008587255d1c5e18c832704ee149435486a716562ca45928b130c962c8c1db85a3163e161c38b4a5d94b228dc34889b9174929663548b2114a32cac2d98b248f3f1e7c2914a498d5229245c68b770aba2de2524c6a915522aac2ad8aa6935347740c041eb83d634ba4cdc51b0a2e0c9c18c84810e7b09f437641eb8a2e1cf42a4854d082a266c4d481ea94771a9c5a48b470c9a192c90041eb86560c6410285170a9a10542a48321055e07ac51d8a49147210046954a498a2e105435b82a7164126a62a4854d1336013429485270d521cac0bd81eb137226a42da8ac7181e15845e44a47958e2b242ad8ab694831ccc56e4a3f83f236a24cdc32b0632081435486a719d6338c6658cd703f210045a48b47168619342e2899b19c928ee6fc92ad14731aa45a28b430ab62cb24d4c733182d1cf628d851706560c9c18c82050e7a152c240827d0ede350c376c6ed135218443078b1693531bb40b08613169d1dbe0fc8d1c8e7b0cac18c820513521dbc39e86a9064e0c8418c82af04ee0a9c5958b25162616cc2e2899b0e2d1cf66fb86910e791ece3f187b28e7b0c9c18c82770e7a05823b7c9a90a66149435486a70e5628dc2f089b90d2202442e28523255e1e842d18789079a1dbc1d84a3783f2369a4d9d1f7030526a66d481f91c0a26a46d449ab9c0237ac5458dbc935314cc13985e323ba060a3d1c7a30a451e6e3cd8522934730f456b856117b907ae02685290a4e146c0f5499b8a4a1aa435385a30b4a0f340de92329257195c32880708f7303f4606864d18151c961e691c2877710046e6432d937248443268c0c860b149c1a540fd8d4e2e7c5d2864b174503be35382011736192c5cc40e387aa354a026c04d13363442026c32b009a01f418c820901de149435486a701c6010c0258ca7060a07f407e85a507e6376c90681cd143d03f607780e3009601340fe8de100fa0c14195832d0086031c18c82090a66149435486a70a2e0c840de81e7036e168c391872507e21f8c3e887570f3a0eec4958ddf0d222d244d587b9010203f453e492b809a03bc0fe807d060a))))) (q (q (q (ReplayFast.packedGroup 6 0x34761ea8d09a2ee148c3b5870b1a030ecc677c4a91981337e2328358998310e421e8344996f0e54648c4b708763226238851e8cdb13bc3364c87898a10e2634c44f2381318e2288c5f886e10e423584b696970ddc5a54b738e4e45fc38591b122ee0d041d8853316e53176232843a988311946204be3a382113c5f14c5186ee0d2a25bc4b70a3d30365988c0c989f0ca418f815302ae078c03d4c49893a10da5e6c3f7179931161c8834a98870ed4620c4a9087530fe12c860296d7010c08d87f5020e035c06d82a9055605445b54c3d86ee0dc24adc5230806256a61dc401173930d62ea8572985f17142b34c2d820e054c28f4c29873e49ba33fc5930b1e072c33f49398b8a148c8bb91b122fe1e941d981bb0b1e12a41518938984f1e6c8bb87a10f6645fc3d28192984b1acc0db4c21872649ba60ec2930e89306e2a5839106e12fbe2c789398ce619aa3b0c18902c50f4649c8c0a87133cc429e81fd22d90b962a58bee832714f42e282e50712070c0e583d903250e2629e81fb0d3216f2172c5c50a7a06e40db85910b260b940f884e1057a064e1e887450f1e18e43b085630aca064c1c44c1987ba301a609cf6316623bb2606cef116fa383a605c40106b530262008354980f0ec42db8592980b07247b48c050b8a26841e68592980b3da45be8e1a98030044797430f8dfe0c3a5fdd167036d1fde92d87f697df0e441b94be592720d625f1cbc722012f7e1ea8b9c97ab4b045844bcfa4de126c28f4bcd95320ec25e5d1e1036d2f1e1288166977b468c1d84bbb887a49ba5dbd17703ee2eae8bf81b6974b06248ed4ba383ee06da5d0c37106ee2c225cfc1bd172e2e660c2816e972f0f342c5834b06ee159a5a6c3cd23820d2c21e837716992e4e1c28e52971f18c42fb4b4d8a6e2d325c6c40323560ec25c2c2a917092e2e1fb8b9c970b0aac1974b8185ba04aa5bfc2a303711f563ea92c90cfd2df60e48b7a96972d2c1b84b7b8322058a5bcc24d0e0e059a5bbc2db0d1d2dce1bb83f706e12dc60db8b6fa3c2058a5b5c29d065d2da63a687a50b292d9e0218b5f8662002a5acc6310f361cd43114b53859a079a2e6c5cd0386164a5a7c1cd07ba16525a6c6310bea161c2b14b4b87ee0ec2571c40306b246a41d84aab87620ddc54cc3cd069529060ac85308feb010c08d810a8fd7100c1ad47e38236036a3f0c45b238119b60a4866c8fb3052c91c4779885e1de23e8c53f15551f2e3508b588887053422147c98d424b4a35cc6a30d711f0e14b92828847124c21147b78d4248fa3d8c04d23e11e560258ae28f13151c54c476394820242379c6a30de50d3e198834e87cb136c1f246db8d421b6a3a3c6a31715191635186448c871a8c321463f8d4618fa08cc14b02311a6e34f869a8c831a8c32040b9829e02e205ac14f0169173e35285ce81bf053406f40e1829a038233fc6a10cfd1a0e35086828d031a8434046f58e8e1bd239cc7950ec51bfe3ca86fe8e631ce439846cd8e721b32365c7890d951b163c486c48eeb1f0c3ba47818fb21e023c2c7eb0f091dce3f587728f071fd43c147a78f6e1f2a3d2c7d10f611b263e886c88f431f8c3d346c38fc61b0a3cbc7e10f911e463f087a48a471e8429145138f2e144a3c7c7910a251e363c785128f171e3428947438f16144a187c743061d1d063a0830e967f1a4429e85c096630cc48c64131829204c2097c149025d02de0a780b6826b052409a49b38b0226ca396c42d0e592cb627e92749653151c0c146e38d4e1b8a372c6a70dc9026e0aa809a82bf0cd40af45078586141a059c14f01652c9e35292da9647128493e4b1f85364a5a58ec9b92421032e0ab80ca818b055c06240c382ae030a064c1570191049e0a9812686970cc41a540c782ae031a092c1530249048e0a981228253054c09443c7866a0f1a0a2c151028905060a881408baf1aa42eb45d58d5217522e9c6a90ba510de19b8436886b0cdc21a434986620d221b9c33306e50dbe199836e86e30ccc1b84439866e10e21e1c33507850f2e19a83ca81e3055407840ed82aa03b21e2c33507890f2619a83c88d1f1a9c347416f82b205ba58cc54123b105b60ac816c82e705640b9413f82a204fa0a1c15102851a36353868c8d171a9c34546e782ae1b9a527c331149d1ab60aa86ac962f0b6492b47198fb21c623a2c30f0a26497c3a24b1383921c0a39dc73b061d2c4618787470e892c3e0089290961b010405d80769617178c2f291568f6b148c8b587b4841b07e47b44207840e0c541064b0987aa0d02583c43d06852bbe583843a8e071c0c0b147998f32148a358c6b1076a12a4577843b866e10ea583c4a923312c0e0488c170ab62f3257ec53f23112bde563840119b52bbe232918895db46a41da4ae58a36145c23d4adf86f22b66971835695474b841a047b98d4e19a207ec0fd12561a9c3dc432d92560cb252ec04d23a526ce3538aa28e7b013428d851722e50d9e916818283d7151c4d9404d86560c9c2938529009a0d9c0f5854b15b107ae69981eb00fa013429385250a2e0cac190831904062b7c157841d03fa1cf43538b2116922d1c3268d468e7b2b1c5718d108e1f26e43ab436783d601f419583270632080c1b38adf0e1e152c2a68a5d03fa1cf256fcd330a4a4a92387c1eb03fa145c03e841d06560c641018d33009a) (ReplayFast.packedGroup 6 0x45fc0db81cd1eaa056460943fb84fe16141d58c950a7a0d3413f91770f3645fc8b281b7037a05bc0c2817d069a14f48bb917f036e073434b840904fe064c0ac8b4d12723da45988ef0869b0d340fe81f904fe14f40ac91770ed61e941fd84011ec62cc477681cd18310fee13f8193069a14f43cc87970a461d6c8bb876b22fe07e42c283b5076212a41e68c6907f632240dc82a30cfe05cc5bb866a8cff16146b2866a87f72aac880434d8756161413f8193192a07f40fc81ed0a7a056432391770f361dac3d287a1169a0ec460383b307ee10141fd85b7137206f40e6858f02de05cc8ae84d7030a0a6c5e6834d0cfe1fc47ac8ef08fe318c42b2467f8b1e1a84886867f1b3e30bc2b287f1092a1e4a1a6cd4b06992f366648f69069a15943188f6a969b1e643cb879b0f4205641ee915d079a31a48468b4d211d2e861bb85768d2f45dc8bf876b151e2f3231bc2270195064e13f81930a7a148c385863717be0fdc20085bd174243f231bc53d04fe360487b85bd83f23d520c9c53d1b02148c3859177230e1e943b58cc703260f545ef83f719ea24e485741938a7a1e6c3d09177230e2a3c3d2917f223636cc6d790f71ee217140fc85bd0b7e24e40db869708020f341ee8193037a3bf431b80411ce1331e29e8d810a461c2c8bb91870f4a1dac663919707aa2f7c1fb840119ea24e489351978a7a45dc547911b21ee468c2e281f9232d331e29e8d810a461c2c8bb91870f4a1dac8bf827f02b20d4419991a307aa2f7c1fb8cf5127206dc0e68cc699eb0f540f681f9180e3d9c88281cd18c633d477751a38a7a1e6c3d09177230e2a3c3d2917f223636cc6d790f71ee217140fc80470b7e24e40db8405079a0f740c981bd1dfa18dc738c0770aca02ec0c78e70a33f10041d8519d9a6e34d41974d818a7a45dc8c3827f066205640058d81037a07340b7818523363bbc0208f669b0314f46c09176a33707e48ed5189a59249ca8c3ca8f0ed645fc20481fd179b2f340db518383ee3d528bcc1cd16e606e264ac15918360b941c88501192a0d2a8bac2fb055945ce232916d887a10da644c1bd02e609341e6858d238210f42fc434d866e113c1a6838f096e322421a516b898a10ea5ccc1bd173145767b090d91d39436e16582ac9a030f5468050d9866e4a9a7b0c337253d3d668ce91bb017a06ba655cd650cd132a66558ca9065d356e6ae8d5b065d05f6139817c9eab45dc3cd917f22ca3b960db81bd233605ba76fd17f0ed606dc1d881bd07ee05cc1b8829b1bcf0e4c0d74da3894603b26c1c22f0ba935be90e84b09a7f06f40dc4cf788060ec267ad19d1cd5331e9538f0a99830dec72b4c9587e63246598841a98c70e145844b7f837a2dfa627c29b035d309e0cf8c2584ae05c2606c10f00b930060ac83dd07aa2fbe775918d1ec12e5e0d083990aed0e261bb846506e509fe13f83890a7a45dc291917f0ed62a3c3ad9025181a2e5c0db8bcd081230048104b9783f207f486680111ea52d46612877084ff2d4429e85230e1645dc3b5827f172e0e245f783b1076610042548cc121b12fbe5a8853d0a461d6c8bb876b04fe2e5c1c483d5181a43625e6c3b10b1616fa5a8c53d22ee2a3c3b5917f04fe0e245a881b7037607341518bcd07620ecc200840909523d5476f8b310a5a19c25e6c53d0b1616fc200902096a314f4291875b22ee1dac13f8b97071207e460690cc84ff2e5c1c4853d22ee148c3cd917f0ed61e94385873504fe2d441d883b307ee12a45e681bb12720a8c5f785b3184e10ec23282730c49309e8658ba121a12f3629e91770ed60ecc25485230e1607e466090ca96a309fc1c483d5203d09fe29e879b22ca45dc3b5838904fe2d441d8893907ee306c868827303052d4629e917722fe09fc0db81cd151e2e5c1c48585079a162c2df85bd07ee101420483ad0d3e2d4460d83cd172e0e242c28bcd1dca0e242c28b97079a2f3464b8c93192a0ce429e8351184e12146484bcd96622f34627852d071e4a946484b51840e33146638bcd07220e3c2e984b716a12f36182837084ff2e5c1c481f91ade35c413f844919212e5e1c48b97179a4382602c1b70f771acc3dd4bcd8a7a10045ef90db22ee148c3b5875b15552e5e1c490cf03f20e2429e85230e162e5c86d83d517be24e41fb90e71743152c5d04b97871207e429e916f036e0734771879b22ca2f8c7ac8b3103f245bc0db879b0f4245dc3b58529179a439c49c8b97079a063c4d08e6097c709cc58c43898a7a07248bb852322fe1dac3ad81b703f22f8c8198389181a40ba1c4c01107112f8e5f1853d22ee1dac0e487a522fe06dc60383d503f240b25f1cd83180a14f48bb876b03921e948bf81b70f324724291875b0392301c1e681f917c6303620083b5095210ec2328c0a980b360c29e91770ed607243d2917f036e301c1ee83cd03fa07e43cc91c918c614a42a58c0513423032631cbcd18c62df469f8451089233dc67a8c909a7f10dc69f846b18ce31946484c639b3636646318fd09b0714f48bb81c91b0345fc0db81f9206535f621e918a9ad719c433382d10d1d359616b868e9aa70ed42548438979b0e445e683709a9b0ddc0c28bea9a87100c55546af8d5e1c1a69fc39306e20fdc1d883cd069109fe9378439086e127425b427b84fe0c4c13d4aab95560d5a660c3d51981)) (q (ReplayFast.packedGroup 6 0x15742ad8aa51bce2cca50acda904e63812386c3b709911b166f586911bd91b060fe8ce686eb34343488d0a865b37e43488df6857b2c6c0b141178a7e47f41d84103822e1aa4026857319a20af41ba839f020615d40c283770a2e1054362870d142a07e429f86a90d4e326c63383570eaa1d64360917f0ed6007c1d883b5079a015425485a3037215f41968da8942b1c3408b86a9009a15cc1bb8575030a040c15e8cd106ea0e7c3628517082a1ec451d8f711b511c3608b86a9009a15cc1bb8575030a040c15e8cd106ea0e7c3628517082a03fc7b8870c8d8b1aa435389b9080236446368ca50a8205fc38987110d8a46c48bf801f036e06ec0de80550b4a0ecc2be892b2559136620484d8937707f40fc8cca8e1b03fc51d8dd286eb1aa402685750ae6146c1d281a108d10af608186a9009a045c2ba81850ae60ddc6688517082a1a9c15e81a1237a0e7c1ba854103f205fc4dd87130e1a36ac66b8d770e16472456383431afe39c451d8b47168a17b47014375822e1aa402685730aea0af428b8cd1082a46f40818d910802332c0fe8a3b1ce236a215ec6a90d4e146c1958327074a069c1f681dd0b55040e66883750642334408b82bd0656040c0f08dc50a2e10546c989bb8d5201342ba832b064e1ec40d391bd15ed040e6688117057a35e46e286a9009a15d42b98517082a1a9c28d85ab0b4a14ac2be8de10fae071c65383ed074a364c8de802d03f22bdc08147d78d522ba215ecdc50a7e1aa40268575030a15cc1bb86a70a3606846c983a503f205fc38987110eb645fc1ac8465057a16ac1a384371ba90af60de81b6822f013408b83310dae14c46688517082a0c8418c857d142a166415e8aff03660abc53142bd99a20af42be8de11bb214d428b84150d521a9c3eb87c1147236cc2ad80911eaa2d5a3ebccd10a2e105408b82bd1376329c50a8599143e15f4198851b074e4b7401987d70152011c6ac4a1f8d5205bc6c98d7903f2071c50f4a1599a2045c15e857d1bc226ec6ec85351b8a145c20a804d0d521a9c2d581bd06960ddc50a8d9303f22b840db8db30e4646148b283590306119430986271bbd285635486a70b5614d40c292471722364c6ee81f90bba476a3ebcde11b8a1f5c6ec49bb99a2045c15e8dc51bb20cc428b84150d521a9c28d83ed0b460d2c2be83a71bc246f43ebccdb15ee07f457092dd02051b5e35486a70a5a1f5c4dd42bd822e0cc46688517082a146c7ac87c1074e0af4204840119ae46f400686d7001626ee35486a706560c840ac852d16c91b5e0238d54857b045c198804d0d521a9c1958321057a15f42d185a507da2cba15ec2bd03f2145c6688415163a146c7ac87c1074e3bc436b872b1b52443456546d783fa07c428b8cd1082a2c7400a8033006a28fc8868091182e26ec50a8431016e0a4c24c86d70e7f295407042bd822e146c28b8cd1082a3d643e083a7002a0cc435486a70d3a2d245a18b47168a440457085cb25ba00cc01a89a71402053c14984991ee2040c5a08b21057a0ba439f4b41919e0cc4190831905460ac40dd928b0e4e28f495391b1196a014c1d841038d4e2d1c5a488cf06420c64326864b16422d04158810300153dc628b8cd1082a233c7b851018a2e334420a915c9eb3334428b841506ee3d6420091011472457651d8e711bf14406395851719a2105458e8f5908020ddc7788117160616d48808a3f221b19243259198a2031aa449e8f718662013491d4f5986ee3bc428b8cd1082a372c7ac80ff14713d6635486a7137236cc2ad809116ae39c46e98f558c9219348c04e718d521a9c2be85a30b4a0f340de8e71036d36ce4dc86a916aa16cc5ae41178a2e334420a851b07461f0408b8b3a9b5f15f45204b3b9bb237141bc8dac822f3bc435486a716760f346d98401022e36dc6d78df90afa168a08bc51b0746145c66884150f82045c51c4db38a360e8c28b8cd1082a1f0454a8dcb1b5636cc51c83d708122c048de8cd69de314fc29a8dca9677146c1d1851719a210543e086a71676367c2be8db31ce206ec15186689ce31a9c39391b1076612a43334d9f9ba636fc1bc8df89677146c1d1851719a210543e08a950d52367c6d78db31476102466b91bd07e208042d98b3a9b67146c1d1851719a2105408b87c09b5f146c1d1851719a210543e0840106f21cac51d4d9f8a360e8c6d58db7080228e458183b1163a1dac6c0c64922ed193e327865300e135fe353930288d31aa4353832b064211a2574caff143f287c5744b0186560c9c1908319195a32941bc8c9e95ff26e43548aff0b6a2c0267ac57f008a0fac1e34cd18afe0cd4667c04d0d521a9c19583210b4a168c1f58b2f94820782387c70f0e2d1f0635487c113722cbc2d98b328e07071c3814cc797f605fa64ac37915453226970835695472a8c1ab49658a72259263acd711afe07e438b4c6998d231d40c58c6698d306240c88d9a9833003401d4c138afe0f1a603c12502520b5406c4c01859e04a25f7c2d903cd2f3611485d4969b0c040a147f18942126c1b64697871e49ba33fc7a522ed0fee20481fd0d2d0d366678cd10a3d064e1a681930a7a09fc0ac917722fe461c1fd81b7039a3d5419b8bee87f714f48bb91870f4a1dac19b815903f20fec60381cd17dd0fee19b8c00869b14f413f834d0d2e100420483fb22ee) (q (ReplayFast.packedGroup 6 0x255c1a580e314b61254213867b0d3a1e2c50d922714ad296e62383d51895038e0718d5894af191c1bb8555071202444ab864b0cf619f452d86750aa201343538a57070a0f5459d8ddd18e217f40078a3b06e5295e048804d0d521a9c6d68dbb07ba17f408c8a3b0c4e295c30792f294b70f343548a5b069604641ef83dd1b59286e1c489570cf6125434e84270f2615842c686750aaa0244325864d06ee286c4ab8389079a1554048864b06ee1aa4193831914f603ec1a592f30c2209f45c44a7b879a0e244ab86750aaa0244325864d0c8e0ddc35486a7155a0d2c979860f175228ec2fe8ba7067636ea50dc7dd0c8e040c02686a90a2e18243208293051a286c26480fb066e244c9324a1b8d520c9c1908a7b160a286c5b680cd24052ac635e851292af1a9c354855512ae255456543898aaa191c081804d0d521a9c1c4895512ae49921c4c1031bb6155404886470c960e242e5495f8d222b521c4c1030d52145c29c85370aae37346fe83891861172e324864b0c9a172c8bb455595620ddc2aa855b12be17145744b0386ee040c1bc834b1b712ba608186470a2e160c57483bb082a44345814ae9809a0ccc568910d12c214c2570c5091bc92b6e08185e115ab37942848dfc947f013451f82a495a301341fb8a3f1b65257e2ad86a712be2574565c647020601349324ac382063792559c16b03c52ac62ad864706ee1544081804d0d4e0c8418c8ab1167636b41f78333070a31c400783731566300c19d8c23147630dc49582af17712ace0818ddb0c8e1a9c2c486750b0e2be46ee89330402192c9558a3b170e1802558c1031bb62ac4559855b0aaa0ddc3cf87a724de10f42fa8790956717743c84ab18cea1e42557c2a703752a968ff83b09533062c0bf4a5186ee1a9c4d1855f0ab62b6a51fd2a106e128ee28b843309911eb68fc87ac94732d441d84a158c6237724e0ca15138224ac5594a158d521a9c50a892b0c962ed45dc855d156128563538aad13661574568864d155d26ce3538c370c9a2eb239ec5dd0e79040e49b8102933714dc8bb47b98d4e2e545ec864d17ad1e466ee8a8b1ba91cf62f089aa8daf013466f86268c770c8418c863a8cef176c39e8dea8c771ee44d982ac8c4314e46954469838e06da1e0c5350a7a37da0b0c5350a82366a081c1610afe040c1998cce84f307fc0bf41f18a1209e20b0c1030a36145c195832702c2188431d8677034e0f041d481f108361c3c6f141f1865618841938677034e040c1e0851b02c20ea463a8c690dae1a9c0f8857d0cce145c31d84cb08d20ccc00892a68daf1aa433cc8a5115616d444746778d4e07c42be86690cce145c31d84cb0202058431084690086040c19986a9001e4a9c2d185a500de029420d89bb119e18f646d85b311a918ee35381f10afa4a8a0f8c62102060134354832b064e07c41e085730732069a0f8c62103e2361c081804d0d520cac1938df91b5206a40fc818b0e2e2a8456a8aa50b662b841ae86270ede183c7024635a326106a310c10303e20ccc0ac804d0a6215f430f81610c421e8c8fc863b0c6a45fc6f086a90d4e0cac1938da903f206dc0de85ab079a0fc40b79183173a06bc67583f7237918ee31083c1030a36a40fc817e8c6b07c4081833302b20134298857d0c42187c8bb46218a8236a230fc5e30c41172e8bf876b037612b64dc83b488532dbc0dc43898a12132206ec3330656031c0648043159d02ce59380dd016507ee960834283e3191c1908319055e07c42e583891bbe179415381fb0d52294459285ad08510e262e58ddf0bca0a9c59581fb937216c421441f18c120c9c18c82790c121a4456141618c3e05842f083890a6e040c199804d0dae14c43488a1f137207e425641618c3e18241c481030666013436b85310afa07c40fd8a151c06058454586c483e3040c199804d0dae14c42be826d03e218ce7018a8b1bd907c630f860903e1187e0818333009a1b5c298857d0c3e188670285091bd9187e1c481030666013436b85310afa0c8418c82af0b96179429a8ddf054e369c0fc8a510851172e08185091a650e260818333009a1b5c298857d06420c641578113071237dc202c5091bc50e2608181131bf20a9c2f28dd90a7a1a4459589b9085107ee02686290a6a040c19986d70a6215f431885db1b6607c40fd8011095a1e6c1528db3009a044c19583270f660e243768b3f06ba37848bb871703522a6476f43898e6a1e84026840502ea187c1c48568895b15f46d484291b2510163488a3e854b36cc354899a83f736cc28b841b13762d120f8c1030666013436b85310afa044c0f882a51bbe07ec6f042a58a6a040c199804d0dae14c42be86a90d4e0a9470285db0c621e8c3cf87991b661acc3e98791173a18841e685ab037a06dc2da8c510ac50a9629a86a90d4e17740fd8c530f461acc21489b91b6610140dd863d0c760a94256864d0b9316cc5ab44ad8d3a024403885cb0b9219dc33c87448853148c8d887a30d661aa43538b9d076a0f344958d3f0b5507ee2ee85350c621a4431087d30f3d07c6026869d189a37646fb8df90a7a1784348879f012201c43e986770cf2188431286350c6611940f883f708124a440088ce283e314f42f09177151e148c8d88b9d076a2cfc21484ad03f607c43a245b18b7216c40484a1f82262d74048832b064e) (ReplayFast.packedGroup 6 0x2f7223cc6a90d4e2f042c48bc48713064c15282c70d4e17f42a886a90d4e146c28b84150b8a0e246088bc90b1a0e8c1a38be6871310046e342c7858e064c28b84150aa2146c29a917722fe06dc0f68387074e1f02163c2a503261544026851b0a2e148416383a3074e10542e28091070e06dc39187a10f66158c54f860b23aa0e24313438782060cac19081ed15fe079c8de89ba858f11e402681930d4e17fc16383871ba2189c15285c502061aa41c483ef1b560f545e0447983260a941ecc6a90a2e1714200841517910f065598ab487132a2c572438782061aa4353851b0a2e182430a860b17a22f6c5f084790b0e2a2c1f78bc2858f040c19583210e662acc57942a5854a377c2f18dc50a720a946ef879b230a1e8429c81031bb6064c2e280910ac6183c1ac42a59b8a14e40c986d70eaa46148d0879b009a189c353851b0a2e11ec2ef8ddd151617f45838dac8327064c163851706560c6420a82050549064e1c48d4705e6064c1638377070e178c52e8dea870f2b4429a9177151e2a7c0fc8d948327154428483c105e60b1c1bb838707b2013428b85c515a228fc20d91770f36004454787a10e6a0dcc54f856508ca188c0ba8d9317be064a1ecc2f30a120e1c8bb8a8f058e0ddc5688a37153d0e1e1ec85df0a12377c17982c706ee040c3548e01135624dc54583d5070e0fbc10085b517f90f661bb855106560c9c26b867b06ee0b1c49b8db307b2154428b832b064e06a420d81591ec2344226bc509064e0c64399861704fa29221ecc5510c6a1d5a1c3c5510d521a9c5ad8b550e2e161c2c4863507ee28e2179c1031a7507c6193831903e10b1e1c483770206013435383270632156c2b083d909520b1c17985911bfd0bce163855b01220f6427685570ac20e241bb85510d3a0cac19385cd18aa187c6d48387035e320452884d705e50e1e6f0804d001e0e1c5c583708b9b12a402686a7064e0c642c8c66b23a215441908319055a181c02686a90a36145c1958327063209dc52c8aa90c6a06bc007841b06e63d8423e4387879a26843c842f38aae1e8c8fc84950ac20e1c3c991db03021fe417986110d35163e95b81c9039a325a163ca5d058d14ae0f686c1237a0fca289c1fd16850df635486a7182217a45ce42c7871215441638d9f1c0a18c431942c78d4e0f64254866b0546156c04885570cce14ac28986310c22182c1638dcf0bfe09343d1873104950b1e295851306fa0de42ad80910c16183c31c8517082a1a9c1ec84a90cd60a8c2ab849506ee154428d87a30f361e6429186b3230a1ebc8d882c71606163c3f581b903760d2c0e681ed152a0d348de8b008b1f0ddc1a58b3a858f024427681030d3a0f348cf8ddb1896163c2e685930d32135c16387448a27145c20a855b01220f642768557092a0e2435486a70d3a314c6ef8dd123aa0df48f58c11079a135c380879305e61fe434d43d98ab602442ab81030a2e0f64305851314ba377c6e8837906fe36f463f833123d60f341f9841523aa1c040f681fd237a33a22aac12b0209144e2ad809107b2182c2898ddf0a123752289c3d90ab6155c048860b0a260e241bb8a5d1c0a16442aa46078d520cac1938159035222922c8c60707ee0ed43b886b30d4e164433582a3146e06ea303c551009a18d41b892a10e1d1646026851b0a2e106c0088373086611f22aac0910c16040c35486a724de17f41f792f31c0217a45ff4513820601346fe86290c4e2b8423281031bb60ddc28d85171b9a0de41bf8b031b7231dc1e683f324de2e34672800d017600e4356845108f50f6608183d91bb6155c2b0855b06ee1544081804d0d52144c29191b1076a0fdc31a837100224a8467281fd1541144e2ab81031b9a1c9458143d98ab602442ab849506ee154435486a70d3a146c28b832b064e0c8418c855513461e6429187af2362163c2c883cd084e0d2c52d81c3039a181c1ea83d9193e0ed41fb84f50a2626dc31a8a951b5600548f980b9069a02ec4df4635809a0cac193867c8c0f15441bb83cd06961aa43538c33009a2cec6d68385067631c460f800f06e610cc6ea45558712155c2b083770aa2013428b8555079a16341a587910c0e255c2568dad070a0f7c3d18c71194e47a4007816306e235e40ac86350a6112b63d185230d6646c425681b692af2cec29183d52362457c6d546078d4e14ac30347919bc20f546df45558aae470c2aa467d86e219ee00781ae8aab156c1bb81030aaa0fbc9378791009a179c31885ef1bbe189c6ea86a9064e0c84219845104ca2db22aac55b06ee154402686a90d4e2fd41a58b3b1b5a0e14638800f06e6375428484330bfa28546ef43898d4e191c2aa80910712255c326864b0c9219ec33e86751436297c2ab8a7b1522470c2fe8ddc95231aa408183ef0f3246845fa8091009a10f451d862717e2183c1a28dbc94f729ec54591c31ba929ee8e18ddc94bf024408186a90a2e30c45d98bfd099e03ec08083f314be2a4402782f509f2046437587770261286e4ab85550122193432386a914362ecc52bc32106320aba50dc3770aaa0f344ab83890696155c33a80910d4e286c27a8a7b07aa295c9808ddc94f702448868dac94af0e242a883770aaa0f344ab858d0696024407185570c920e141ea83df1676329c6388ac50666010c00787e91af1286e1c48377079a)))) (q (q (ReplayFast.packedGroup 6 0x1aa428d85750ae60cfc0ac81a1074a045c5048b311b22040c6ce832b0632080c665840306a9045e6c881031b3a0c641958d2f022e080c665840306c307f423c41179a5e040c6ce811707ba326c354804d0aea0cfc0d085730a360e940ac80051661045e6c886a9009a34bc2b983770802045a19fc1031b3a1aa4026857306ee15d40c2832b064e35c40d381c9073e188c6c6417ba54e3582099c46504da04ca002c17b002226ec0bd800f254200140de8d2f06560c9c0db87270e16158c2b48d9b035e0d9438b846506c20cfc56e45698206367402686a90ae6044c1bb8b091b19158e00281bd036e1c8c8b2817b001e4a84195851b064e158c0d78d3706ca1c5c29d8465075205fc0c1833f143e063c30e8c7e8ac700140de81b70e46459402686a90aea06141ddc54102fd05ee1958319040a00140de80ff877634bc152817b009a1aa43538517082a11e439580ff0ae60ddc0fc85b106ae1d648bf876b03720ed415184a9125619ac6d444798d521a9c0b08b4687770a94697804d0d521adc2ba81850802364407f8541198d05ee0818def1b9a0eec0818d9d255e1ec20b0ca390b0e2d0a002c17b08f20cac1938319040605842328005067e09f42b189bb0dd9158e0818562800b0584232817b06560c6410184790002040c193816f000a003c19f80c9035e09f408983ef00ee26ec376870e800b05bc0bd832b0632080c23c81030a2e0c9c1528417137615a40d780051b9a335c5638ad6800b05ec4dd816108ca00146ca8af70f6115a6195832706420c640d0919c82c305840bd8479009a1aa42b482a50e4a27bc2b2456986560c64101800f0ad21c944dd83658e2e0d943b7416182f60cac18c820308f200046978103009a1aa4193816f02c2003c06481af0ae6044c1b283ef00ee18c450481f9166d05860b7817b06560c641018d2f02060a942c181a119c637bc6e5872b02c22b9c5c6458382f6004a002c0050006040c0268531087647d42c1417b88f200140018001009a1aa428d851700220034152872502de06140bd86d70ae60ddc3998a5d09011cce08186a7064e0c6419f827d0e6a1d8c695854306b21ccc3ad8d9d0b12148c038860b18551cd66d38dd10e6729640994725809a1aa419583270aca069c2ba470f820637f40e68cb28daf00442328d33001a146c354804d000a0004001816f02f615cc1d28a8b02e60c9c190843708a2099223cc32b0632081423c80110a2e10543eb46c18a8e05fa34cc2a7230119f62f08522869b040c28d851719ca0f541a6467b9ac243646f245e98bd22ff233bc2a3125618e6353820117f2193407740b18b1602c231ac553173918ce35486a712cd18c6195832706420c6431883dd193e0f54318c1031b720f5c657462387aa2faa23cc51706560c6420d847888c311841c54621a54e0ac230fc79923920592303c5b3173917a63538c030b122be22e6c3d71739172659f85e10f691646021811b00f115a61958327001e069a2b2c10310c237ba2b1cdfd039236122abc53906ad14ae03886a90d4e17245a345138a8245da26bc0910b0e01c2256d1dd163111ee0068f6088f308243eb43d9808a0fa41e343c18b1616245cd4387803226f21bec32b0632082428b841b06aa0f34508435583fa2b5a163c7a1185d0a961638557054a064c0818517082a0d541f9837d08f60f74652437d86560c8408181e70c421544354851b08021fbc1e08387074d0d5628b8415058e0d54152855703261544354851b06fa0e9c1a583cd0782188408186a90d4e291c5ee8bdb07b22f221bec62102061aa4195831906fa0e1c523847919ae0824204851288f30cac18c8478870f1aa435385c50802303c608858d0bd245dc5478387153d0df6310837c88f7188408186a90d4e291c5fe8bff17ce0f6633a85e9137224e4956437d82060cac18c83d9148e0df42048cd708f308148de437d8d520df21ecc6a90b8a10041bec37d181d0b1e1528557058e154408186a90a36145c6e7853907b20e9c23c84150b8a10045f3852b0e0111e62a8851b07b20e9c15282c71b9e14e42ab86a90d4e145c20a85c5080230442c68387180a2a7a1ecc2c7054a155c0c983d91b9d0f062e2840117910d561528557058e064c2a881030d52146c1f783a306aa11941e08dbb07aa17145e043c182060fbc28d8551074601341e083d508f236ac29c847b0bb6189c979447b8d4e45dc256917f095206e4151892b0cd61e421aac1930aae040c1f7851b0aa20e8c16382a508f6158c1e083d51b5611e42ef853906a911e635486a709ad0d563cd84ad230a0eb41aa43c182061aa4353832b06422f045e28bc308f217bc2ae8af107822d8a2b1c3370a3615441d181030d520cac1908dcf1b7614e41ea8bc11786246c23c8ae30aba2bc46738ab503ce01040bd447b8a3615441d185170ac636ec1ea847b177d158e2b185391b8d158e33b879b230a0d646e34557858e064c0818dfb0aae040c6e6853906b246142ef879a8aaf146c2a885570746040c1638dfb054a373429c8193009a145c23286271bfa18c42ed879b0f4215a41dd8185082a1d5a2abc103058e37ec6e685390326177c2ab84651a0e379422884368aaf040c5f28dcc858f040c1638ac3237e341a1c4c16b0bfd0b1e0c9855102061aa4353851b058e0e2454583ef074611e426bc58b0b1a) (q (ReplayFast.packedGroup 6 0x199c080866882f702ec01c4161800a040c1f98b3107dd045e17980ff0666001402686a9064e0c64005811704ea18a452c88b10b1223fa08bc0ff06660014081800b02b22e0a071cc7b0de102c607f81030162044c1f780e3022e257c10041179a5e03fc05881130c62040c07186a9009a15cc1cc832b064e15d49358333000a05ea071c10301fe02c408983ef1a5e03bc34880e3020603fc058811307de03bc34886a9009a15cc1bb8575030a34bc323851702c2045c26485091b7a369c1a085410e961d348b2876b02fe26e41d74161820603fc058811307de03bc34a86930d5201342b98d2f0d4e1a7419583190956192c5ff8c030b6a171c2d98b3d17d2082c051835d00fa2a345f98149026a122c558411781de1aa4195831917ea16d41028b3881df135c10040e3a5e6142415240b18c8e040c1908319016212a449580e3055e045c0778de4822f02c4254811701c635740b080ff0666001495340ef9a5e040c195832706420c641f98ca907ba03ba071c11701c614dc05880ff02061a9c19583210a1235a419f819307e6079c38782010c962bea0c9c0b1022e038c29b80ff0a1235a42548161000a4362071c117016212a40b0864f1256064c323800501c645dc3cd917f0f4206e419681f11382061461781030cf50cb6058810307e603fc4d0832d0656032c19081e70b1e05cc8e0834d0d7e0d56069812a869b0c8408183f31256191c18c864b055e040c35486a713622ed402a83c1195d0cb6190892b0952191c18c82af01dd038e058864f1a5e040c35486a707de038c31882010c96181c5ff40e382060fbc08b80b1095205844958d2f0c8e00140f880ef054a43640718d60854b040c15241f181fe0ccc0028321063218820b0c64706560c9c190831902b20abc0d489c08163045c697864701fe001435485170162133c2648509065a058419f85e122ee1dac1da83f7069a18c486c893703e229641b588c6869b02c432380ff000a013469781170a2e13242678509065a058419f85e122ee1dac1da83f7252228ec1e691c0867f05841e68d2f01fe0ccc00281031bfa0f741ea92f319661cf44d092a70f3231fc0ac91c916fa3612196c0ff0a1234bc2f291c302c314ec29b8da68163045c69781030d521a9c05883ef02c20ecc1008bf717ea2fe43b585531b0105860588d2f02060584152cde507aa36d20b0c0b1022e03fc081850902c214dc97a4161822e00143238d2f016218c40c98a5713821ee428d83a900662ab408183ef02c2056486c85c5020635820b0c1030c62191c195832103c62c34944834d0bca45dc3b583b507ee27ea058c11701fe34bc081832b06420ce415283cd067e2684284873d06aa079c06580b1054610e4228816102560cb435f416187ba058429b8cb281630cac07f82a5079a26841aa80cb0642040c0f3833f0d4e2ab48e0845102561afc058832c86ab03fc15283cd13420cfc08b8647000a1a9c195832714ae2704556926b21b2260c5d88baf0b0e0cb2152c647000a040c195832106320d5419682a50c6618e4497836103cd0a9608b835506ca191c081832106320fcc1a382a5055e27021b2c1931a5e03fc002804d0d521a9c1b88bd715ea2f4c1fb86490c690a961aa81171a5e191c07f800506560c9c190831924de0e4c93585e523860a941b0cb6705610d5608b8d2f012230e42a985e523850cfe081833f09ae379219fc117067e0cb608b80ff1a5e2b6c153832d22ee172c90f865c867f34bc002832b064e0c8418c83dd19520cb419f85e502c305848bb433f8d4e0cac1938321063219346ad894f16cd0cb6323832106320abc152caad0aa626ca0b0d21f22fe06e42c6865c822f045c0b083cd2382378c2288d0482c303fc08b8339067e0cb40818def1a5e191c00286a70a2e0ecc3b387af1abe05842648509151637dc6f9867523862d3c038860d195a257486c41619a5e0cb41d98d5f0ee21acc3b687e701fe045c19c833f000a040c35382a502c219dc32683f3129e43646f1433f880a1cf208bc32d000a03fc026811707ee0dc41bb81031bde34bc8da8db6865b001407f8117020637bc69786a7075a24ac3278de31abe142419683ef1b6e08043259179126a4364656432d820637bc3238a8b1be619d41968070822f040c6f78d2f0c8e001435383210632045c1d883b51abe135c1ee892b0c9632b46f190d9055e245a08bc1171bc50a960818def0c8e0c8418c865d037216241578aac82c3040c6f780ff066600144a884d704020fcc9538d5e822f1dc435987670f2e1dac0818def01fe1a9c2848df70bc245dc0b08a8b022e37cc33a80710c1a30520b0c1031bde34bc35486a707de36dc1ea82010c1a300c5fe864d0b1206e208bc0ff0a1237dc2f081031bde1a9c5458df30cea01c4306861b185617d41ae8bba81ff045c1aa8d11008e0a94002851706560c6420a8205015205842b280fe82c30134354832b064e15d42b98033034d045e08b8d2f0a2e105c19f836106560c6410181030d521a9c4dd87b116862d1c6e6858902c10d8626c8d2e867f0cac18c82030a2e105c1528d2f020637bc35b872b15ae0cfa1aacd1106aa056415280051ec2378a1aac04702b2001402686a90a3615d42b981a116be0e9208bc517082a0a9408b8d9a867f040c6f7832b0632338c1048360822f00146978103009a) (ReplayFast.packedGroup 6 0xde44d14a51893e0362524c37b25cd291e2608a3f86ea0f2a51dc53b146f062c514c7a323d208ee8fc81650476060250fc00f07320dca50dc475086d285e128879f0f4629fc3d391e90bf216340b34a158a720de40fd4a1387aa3cea508c2a70392478c5644a098b060f2a4fdc22904051ec60a687b0854b1a7c152430f829a0c3a370c4930dc11fbe0a787ee8e5714e439542f380860bca3a0c2e30e81163e2c783c693df176c5c749c18a6a30ba3bcc4970ef1110e35184428d73053435c460b852e182a33bc3e70ced1a9e0ac86a6937f14ec54c417d8a8a05f24ddc53f181126e629f8c0a90c3126443049b38a9215ca2bac5490ae91b8e2bf86e2835b116c93741ab835a0c8c0d5467f873619fa303c4990c0d1a5602286948b8f01142e349b1853203b24d5c1cd036d09e62a082789347151c1ac499d8a962e5a3cac3370f291b6e27286da93370bfc38b4635809218d20f4c54b03d1260e0ac921292cf0e141a1495f84a23c9a4abc315064609d2312c5e10c4925465478710929f12542ad86429273088c101493783ba05ba3a0c2b905061d02497c22512570bf4101491b86460c7413048618526190a370c0e1088e493c37047ef844210c450b47d7808a0f223eac1c715891f361e68a7e8a2707e45d585128f8311d421d47b98f7617023dac329062e082235ac6b502311ec624c8c1c8c4b14f434886248f5715fc02283eb07911e8622784388f2f0cd419883ee821305440a981091a1d1e4e2f1899a81c7038c05c4791834205ba3c6c28b08451e060f680a48edf1024508476d802202923b1c7d50c89119e3c6878108cd1d5e63d87408e8b47e4594430f850e0c3c09a473d8a8e060239ac1c702c51cce0a5814f029225ec0188a288e570de45f2472583fa16fa38bc50302811c3e01e80c88de3128c22e46ed88aa064a371c3e707911b5e16d822303c11b162be86708d7f15f4342866e8d6f0e140c88b7b0ace1abe3d087048d570cdc52046a9887a036a353c1e5116d1a76261843a8d2b0fa41e244918a2a4a44248836e8d2716046b5437588760dd421c467f889249ba33dc5350f3119de1ae866b89fa0f22332c53522ee2a3c54f465f87de1922327c205014919260ab815300e919060ab815106520c5c31dc205015518e61bb83568c6b055c0a88011081e029a319c72902c518c633f85948c4713e417a81348c43055c0aa8185002e00fc62b461b87ee029a306c38506f231aa056c1dd02e502ae0558001015907a61cc800f06e107960f2831d03d1182e14a817089af135c01e448381c226b405b447f8906145423f460785261902182c3e906090766250849b06e507560ed81d502c1074e0e981d902c117d616b86e28bd31c2c3d545cb8d0a19a21a7c34f0c01172627e841c8b8f0fac0ee80768b631d641ab45af844e026406345ad845217622c7d1c107920d2c25084fd0325160e27d84d68ad30f5c1a04565853209d22b1c3d7177a0d122a9c173053605ba295c19d02e1147e1c283408a3705bc16981708a2f0dec1a0450989fa140421d44d9898210ea26bc49d032512de20483b489570bfc281814489170bfc282814488f30bec0a24405855e04121e0c5a507730b5c34543af8452175a1bec3570eb61eaa09fc503027d0dd624d836b8a02064a1b2c3d507610d8617d84ff020205021aec3e718250d3616d85a10d190cfe11a80ca8243048406a432f8a5215d2196c4c108710cae1f6834a864f01e403a822d019100160028cb6864300145b54319800a2f3a179c00518590b1e0028c5e856b001425b42b3800a2e12134c0050d55099e0028ca083e3001493d41b5800a4a120c9c0050a3d0586002832e822f0acc18882b4809b09a418d8266800b001402685810c75044e3338669098e0ab2081cacd06ad03f629e85c8809b013417940ef8b822a3c28940918d5e059a038c70b0f9901366a38005066a040c02686a90d4e0cac190831902c224ac038853102b2078c15788b31226162448b40719a8e058449584a902260014190831900e2192c04880ef0b120ee41578a6301fa06d42d7916e80e301c46a381611256044c00286a90d4e0cac18c81f1040a064c5ab83b90b5a483c0de811683e3351c038816112561aa43538321063216d41578bb483272c7429541619a8e05841908319055e0a9c33a80710d521a9c5da85ad0f39058652e816103e2351c153819283e3150429e8da68327044c6a39177243e197c36291bf06e905866a38e01259614f453e4117a2de06d2089c5e51a8d03fe509834281bb0fdc1ab40b187d2293a002c0b1000a351a030c8a9114a1624446400585e634bc1638117000a03740b083271975001617980ff1a5e0cac18c83dd07aa323469180410226001465d82091a6e10242e2806081bb045c697851706560c6406e80411976106c104840903fa2cd206ec2f301de0b1c08b80dd02061aa4195832103ce07c42f440dd85e603fc69781030a2e0cac19083190086011c1f98c8d03ce051406e8cbb07ba064a193c40906f90016002851719210b1e0038116854b13e417a874484d71994082411781fe0ccc002804d0d4e0c9c18c8117001609d4481862914b1082e29a82c70f350806262810683e31a9c28b91b70cd612a426580ff0a120bcc6978d6904d6183430591c283270734537899d010201fc51c417f8a5a))) (q (ReplayFast.packedGroup 6 0x5340a489d90062019c09283f1019e49ba033c14900ca01240208a6f191e355c1eb834b1a9d01960a48c4d00ca019c017803102460334067816d10ca017c4338a6d14e221b41a48a6f0676347a436cc39063a031a433cd13038e323a432c065189a019c0178123019a05b40118149094a219c4328c1d10e1219e0a48065189a019c0118123094a00bc066816d001621bc616886282473134033802300ca049402f80c102460a640da814910ce06cc434c87510ee002a433c149094b219c434800a8247019c0928c4d0046017c06084a50532051c0a4816105fa048a252cc4d00ce0494060805f004605241888203024721b4435800a80cf01940a78149130e019c252812306220c741678c14894b019c0a7814900ca261c62680cd094a24bc4c481b318022632252c149029e262c611898680cf053c0a48065130e200c4008c4d094a26440338c51019a262c0058029184531460a78149094a26440338065130e2b7454a8311063a30564c681b304062622252c14f0292129460a898c983f05746bd4b17867633340fb8d88894b01941e680770002053c0a48987189a06cc4c4892f130a00ec25289b1019a307c4c54065989a0b6458b8c51025201940a781491322200c4008127019e002c4c9802b131e0d2419d8d4e989b05340a7814912d63134628c2d900d604a2626c14f029205344b589d9182a277c0d989db05fa2972625c2cf0559311e0ae8cc303ee35b261dc1b313b530e60368128986f00dc14b8c1298670bfc09e4c3185fe03cc09e4c2fa5a21912616c15d1a9130ae3e18c23930a307e0b68c1d82ba344a60cc2991b461ab421b8cfc98270b640b0822b1825305e1158bee982b0b3c91b4c13845a00da608c2d502552b0e14c8ac28477062c29d837906ae1d543ae91c904752a6614a8a98877707e41dd49c38d0a270a5a8cb51036d303e2a585308e5306240b287290d81302e06880ec9813167c6c1447d88fe11f424e8370980b17bc3e44c03846a031a353c6a7086d2ffe03a8093064d2ff62d385a305b61a2a51fc525147d2f9624d836a926b126c27d8192926317f416b82608d4f2f949374589926a1a9c2c4893097f30f5c1d94bf785f60aba5fac5790ae608cc9354bf385fe09da5f8c11717d70abc17d810697d3001c08d810697cf14e41ac4be58b0610e25f0c297034d2f76294829b0af12f6e47088e506a623a25ecc10509fe042a5ebc3e906952f560fc91fb0ef92f4e12f8170857b14ec15e4bd182362aca187c2ed061d2f3e29c8c948fdf1a943f74b5b866a2d6a523c581148d2bae29d8aea966b153459a46778afe19da0bdc00d02f52ce60258b38960b012c5824a1f8a96287a5e4c0bb18312f1619a80111525282619a8011009228225e1c11b02092f0614e8262825b021c25482a3025a04325dfc4bd07952ef619991ae977708ac16d81e697730b341564a09941214a400542bd83160af2567c333159d2e860d0817096df15241cc8b6e94130124207801114112c3e2078b0e972b2e545d04bb58d0a492a553d271154e0d5a5d9c6850b492e862a3918522ca0d5c5d086c09673160459c4b058b022c125d8c49b0c59196e34f86a10cb52ebe2bf85d4975b150487d4a61971e1a145304bab8d0a168a5d4c23101912e9e34285fe974306145d04b9b8a7a1e8a5cbc03d007208c40d446258a7a18925cac5c30b7d2e460de85a6971f1a143334b8d899604225c5c10903252e261eb81c70d8d2e1e1268602970b0a9c9004b838bc640ea383c70702c52dee23a906694130dc45049290942309445084b03849a2c0a5b7c9b316db15e43e9c2330ba918963cf87d30c492dae29a90d0941318d42078a0896cb097c4c18171037a06146634b6383f23b925aec37706dd2d6e2c0853096af178c2f2900696ab0b2c13249078c86241c1c54b51a432164a5a5c1c9036d2cce2a08b32961b38ac5868eac8efb14d43d146af8d5e270237ac6f50ef92d262098192968f1c2438591b116960d025a0c4c70f552cf618a81e29677102429a91989673131c1e44b3788121c0259ac46f072e0dca599c5c515c92cc628a814487ff21841ff80e0961314e458440dd81ba46f2597d16516512cae0e681b8964b062c39a4633831618cc4df4b0996121e62590c231018d1fce06380368dd31ba43f94b1d832a1f1e38f87c6961346844e24b078bbe17948aa4b05898e0f2a57ac37b15e92c0e3398aa0960317948a547d183fa102c3e84aff8da2021a57dc5470a7243e257cc0bb006d108e05d807285770aec2114af78316270257acc890a2d2bce1bc8e6295e30dec1ab4aef8072353401b47078e0e164a574c5e51f0d2b9e075803695cb16fc4a889be95c7089c0b04ae186020502075c0eb01da129401d4adf8936117a56ec12700e52b6e27e84ce95af062c0c48e1c95ab046c06b4ad1845e08d403b4acd85a6078a565c5411ecd2b262a08f52958f098c16a80d6958b0a74561c49f245d03fe1c2819101fd2ad60a9815700e52ace06480729563126c2314aad8596098a554c53915bd0a960a482a49543059c2ca87078f4a1c1a54fc4650c592a6617b8160952b0b3c0934a9186f62f52546c3d518750dae1b583ca951714542314a7d88022b6253dc7770269298e0aa815301a9297e11380c894bb089c10446bd8d7a1f7a52dc1f9137d29662328aee94af) (q (ReplayFast.packedGroup 6 0x306186830b032a065c0fb81c7190502260a4814b0b6628ca033c06709160194014814b029e05244bd8733005e030451180890aa2157c2eb8a2e8113052c014814900ca053c4bd802f0182008c3998067002a0224495815e8113052c0a48a2310962134288850f061a0c2c0ca871d0e720e2c1a892ff0831019e03280290296053c0a48089024600bc0338a230e6604f409281e9040e365c0afc1f9144d04960448d25029605240148065029e048c0118067024a28b209ec561146104960a4814b109a212c953840b1979048e4bd84ab13010226232808900ca00a40a5814901f21ccc51683531a4903e603380648113019414c8029001e0dbc94883770a9a2fcc3994065829a00a40a58149138e019417f813d095627440a285050112010c0a789690182273c07c8203139103e60a6814b1036053c4b4881d0016003c01389cd06a6334c0fb8d8e8113052c0a689cf13aa053c4b48c030b66274a032c029029605340a489c7029e25a4044800d10362074005405f852a09d2014c05f00ca00a202fc15f024a048c02f802906460a5c3f980f901e6300207cc037012a02240a6808b01ef03dc07c800a82bf0494091805f00520bfc0a6814f001a04f40798275064624ac063896f12da06cc4b8412580520bfc02f82d9024a09d20a3c5250b450496191860b03c1048e01480678532019617f827480bf00a417f856500ca05340a7805f017601043fe87fb0015017e01482ff028e019c060805f02c2047c09e405f8052019c618805f00d601940a68295052e05b4619808b0246002c86c8829104a307c4184123a50203e641381b3105503de41481b31059022e41a88370015019e032802905fe05340a3814f186e00dc4b68297125e25bc0d9897101e606d40a182330a0a25dc2db897480cb255c01482ff001a04f408d81450a2a26c408f80f30a0a13fc255814d029e24ac93c8295052e01944ba89790b7625ba032c00f029a01ac036802702da057c045806513fe28045018a0500ce27f2045c14d13f227d44fb89f313e2019e1d683531b8101960a681b3141627a45038a0f141a05740334029829a051c0a7814900ca00a44b580f7023e01ac05d80c113b2022c49589db0366277c54c8025029205344ee89d913ae05b4623408b829a00a40a480f700ca010c04540f7829e05240a6802912d6208440f806501ee056c305812313b20b6436e822d0b0a06d40f8814d029200a407b860b029e25ac09189d9045a0b644f381b513be1b74410881f00ca009407c89e30cae1b146a24123829e05240a6802912d6208440f80650246009494589df024a30ea091c1bd02de03de0a78149029a00a44b58821103e01944ab80f713b2048c08e82cf05aa277c4ee81b313b6049425289d6824b0094092892e824701940148149029a255c07b89d90fda053c4b58821103e051c12981b515324a2c14b89dd004e275c0ae812313c1094e0328029029205344ab80f713b21fb40a7896b1042207c0a389df0366276c2238295052e27744eb815d03e3048c4f08027018e049607c92a8824705240a689d7029e25ac00a8377069200f44f2800d180503de16c81e080cf0d4c6ba402985321f1c0328c190052046c08e812310ce019c0a38299088e00c401180cf01ce05240da88770bd604340f880af018d00a607b8c19019e0334287850b06160c1c0a781491316264c4cb85f30052056c12987370ef61112014cc19019a05240a7898b01ee265c06789930be6200c4008065023a046c092802925161c7c4c3822b03c10496285830b060e053c0a48985071a261c3f6815d024a1a0a1c6c29910c903de60c80cd00ca047408d8299029e052407b8765130e0e3401a817110cb07843e3c31504e90e360a7814901ee1d944c38c19019e264c0668065023a046c288850f002a263c1c6926f02e200a4115887b17de011c3e185a113122c5c4c8438d83c20794117822b0b0a16844ca89850e5a26442af87c506761ce41c6476581ee0a643af871f837a053c60c8149019a262c4c681b3185626221a4c30d0616157c39687c7032d03de60c80cf019a019408e811b0532051c0a4802f006221c40b68067088e0d2407b85eb10ed0d260a382990062008c073834903261c7c086875f85ee09d238fc4bf0d1612f40d683f08bd7052407b804b24de21b41f88864888f0bf45714067806200bc01180cf019a046c288850f0a160c341858149002a019c02580471806299c5368a7114d629cc2af8875071a1d7c3b2924f0e3e111c0ca85eb0a2521d619c833b07e229ba438c22d02460782433c22d03c12196432833b10cd12960ae8cf281f303e4005406782920334252887b05b208b4035802f02e20782032c06700ca003443880bb10f521c643a829910e121f6188827490f7053c0a488011006002a1a4c1bd029200bc018816d069221b443d8883067621f443f800a9107220c440800a90f721e443d800a90eb019c0328149029a208440f918e8117208440f800a80cf01940a6814f02920104033887512d6022c4ed81b31802277a43bca81036629d243ac06505320104438c275062204a2436cc9d038e35ca433ca85036629e2432ca7703662a0a3f6c1c9039a324a092c7ed2482094a033c0650082053c0a48067024a261a033c0650082019c092c2d90251048e01780cd02e1019e03280490082) (ReplayFast.packedGroup 6 0xd7c1b48109007210dc25484cf035e10f433481710d0a1684126834b18c208246d28da11b1601c46cc420983f206dc391872722ca46c41dd83b5031e375a0d8c14703620824135827d808e32e2104c209063e0ca40f381b1028e0ccc13e804719b909f6089851902a2054c0838daf099108260d8833302260564021826b04fa0824005427d8a321324158426b82a2054c18f8317040210120d8c14706520c5c1028333022614640ab8151063e0ab408484cf1b5e079c65f80410ed9051e28c81470a9a0c9418f831704ea06c4157862f021211d426441b1828e0c9418b82750a9a0ccc089831f065206c423a826b04fa36bc0f3427d8a32010c22b426b828e15341998325062e09d40d8847504121fa408942098226056429880010a3205440a9831f065215f40f382f304d6132a0d8c54d0c5d051e18b851903fa01f420d8329040a0c9413e8221162a35041398d18822706f4192815702a60c7c19481e303c2044c0b58331065601d4003804300820e242be85310f6a06c40d3814707220d7c2eb820903fa08841b78b43153a2d142ae8c728443102469641478afa0cc4298851d074e04442b581470d0a08821b7c15702aa28044d38017153908866b38d6308be352a0d8c15702a601d4000832b064a0ca40aa839f044105ae1d1811306520c7c0f081e3037a0c940ab815302aa01d400080070012010c02083890afa14c40b581b1044306a401b41b18f6a147428c8325065206c41d4836f088e105c1108cc518b633646708cd50322100455b436f8f6a1464194854d0bae106c0a38685041208841b7838508c231921b7cd991bea117c6f8420986de33120b5c329063e0784089815702a601d4020800903c6010c1c4857d000e14c41d181bd064a10c41df84a9034e05ac33482a30a96082424591b30769122e200840919a9118663e8c7908bf176c289445789960bca218c15702a601d402183890afa0024003800102aa00e42b780368413370c66c8519082e14741948317074a31bc1bd820904410efe194831f03c6078419282b10afa48ec0d3866702d716740b543ad83ee18ca1d1c11306520c7c0f08649008635421c4c519099e0ac2089c11306520c7c0f081e307da0c940a9831f02aa36c467c8a6301ae114c1314363855a2e321adc40b06b50c1e1bd85471545044e089831f065201a419c83f103c20cd40ac831f062e002c03383bf060d05ae28e91cc8227044c1b1838902d50e2e08382ac8713318469a818f1a3108860ab8151075905ae18f832900d2079c089836306720fc42d0859f0b0a08841928329035e0ce428e83a9062e18d4223820502d5088618f832900d2079c192811306c606bc19c83f10b42167c28e83a90b0a0c5c49c816b18c20e1469a416b82ae05440a98155157a27ac5348a3515822afc4cc8a9b0d4a088414984e5059210c417887b10fde13bc27b8abb076e2ada089c06906720fc418f832903ce16642d0859f06c60e2419a81e1074605ac531833907e2115c18f831702260e2a22bc51d067211821d1c51d239a29021c4c329063e07840f38389062e00040a88153063e05c412f848b063e0c5c5308669160a0ab21c5c0010a3a14640a88153063e0c5c1578b8b020a13321b1c33900d20fc418f832903ce07841c5833502b2166428e815702aa129401c80370016115c0d083bf08be0e8c3558363087512960ac81f30b3214640078cff083a1e54678448b855e0414678446188c6118421c4457866a056400583bf087233fa0f9c33503e50e2e194831f03c20e2c12f8a62871706f468c8d3d0617177c2894069861601a40a88153063e0c5c22b838b09160424158820105590ac6084851d0a32054418f83170561122e0ee83390cbe11862618cf087170f34034830b03ba1e5c19c865f071605640a9815501ae10f42988533037a0d143a6870b22fe148c12481b888af0ce467f851d02a6055453180d704be1172223c60d18e60dec6e4438b8a3a14640a8831f062e0ef42c0838a875b2a241d689a5010a263a1d6c15702a21dfa185c30b063e0ca40f183eb1a590e363b78cb885e7147428c8151063e0c5c08482f305590e2e08482b185e60ac2185c33907560fc403483ef03ba0f341d5851902ae05441948317040a0c2c05280ab00221052185c1bd071a0c2c1c5438d8ede33121c5c76f06df316c66481f917961d82185c1bd0616003c006834986921dbc66a43498ede3324186c1f9080228e2185c15702aa2bba183c2ad02110b6612986970325094e22b819280e3259c03889ee83e7003454941f187ae46920cbc4fb0871065624f84a3086d05b62518c0a82bf47041d1413d8462032a092cf6508023d8a091c49b032503e6189831104c1030614e80cd01d9026e067809a8113125400d856108c202da033c33525f101961d684d50f161e14259402981f2019c00680290296053c0a4897b109a212c0f9814b005205240a7897b00ce02fc0068089145e048c032860904f50196014814b0292289c032814f12f600bc511850f061a0c2c00a80c10fb6190c51840c18e360302091c5510bad02260a58149144e053c044897a818307e40ca4089909621342db92531459019e03280290a220c340a5814f0292005403380f912f61ccc0178c03144628bc2af8089145a031c2d7822d144e289406087190f7e173c0fe81cd1905)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3e628c815901f20812399cc8702811b5647e835311e91a062508c488847419434081930e721cdc34086d503261ce421e903b20a2151c0ac902904f60ddc19c83a506862b64399870b080606f40e385231e7e3b1c12384231f4e034c12088dc8e73065c21b473386861ccc3a6917f047e06e239bd04508a23e9a36ac68120ca064c001852908e24a4427e843a8d03128424e843720c910ae21584e1016a1a0496486d48e671d440b3471f92ba251c2f888ee8e3b0564026829d12611c6e07380d68e3305647dd8fbd1c523f0c1c2818f11311c5645288a70ab62262376c22b24d51b66001803902b22b340f180d506360b6c0d38819124e17fc47788a900361182362c003000e04e408380af020a12fc17c86b785a20aba35acfc5039a3aaa353c493052617b43e4468382b208ac341469782b21a0e16681e08cbf167c0f2464984a23fe2320c28b01c118ee02986b48c730a343a385ef185d167616d81590b3a08bc0f1463584a23ffa310c2230409186e0e38ef28c1b06e4305c72123922f1a211c007084517de00382cb17e117ae11a85d48b9f05640e48edd07aa3b822ccc917122a17b4486458f839243022c1c85d0676216a01ac03524d515be45c80571259107e0288053116d0196275841f00c9159652a80de8ab3072477145379e1a071c874451982b2246a288c2fb21b5055600181590a5214540ec88b902aa127424f846f117e22d4413827b1162144418f8039046206a414d80e5115e180c1cbc5f11f490556294800303b21a5c0ac88bb06e60e5c45f81ab111a055431688b10a32184c2ae8559208a392c35b90288a3b2b54130415582aa09ea28cc8bf117614a431688b10c2641aa288c159035622342b0801d0a1f39b41398e8e8a17106c3d585d489df0c74191826489af11441df44cb89fa064a259c1c7178d12be0e38166894b041c16782ae89170b7409344619c52094471b445f9d1a094473144578a020ad2223cadb0875110e19b923a8863003c19981590f2206845b084178732003c01d4407854e42da07bc0f701161bcc48a40f7880e03dc0d986f3117d101e41586f311ad10161fe83c900da035a129c54723ee1b02034c06904a5048e034812285b301a416c43fd80d22f921b5c06906d50efe03486a6874701a451f438d80d224d21c4c06915310dd60348c1286df01a45a4432980d2291a192c0690dd9074e03481d283ab01a40ea431f80d2135a18cc0690b050c5e0348374858f01a42c7400580d2001215ac06906310ace03482c684d701a415a426980d20aca133c06904d108860348266832701a40c9416180d205820abc0691836055c000893507950826547917f081607f439281b70b862e420d8c53714fd05ae25c843a82af152c90d41558a9a189a0a9c64d0f95054623a916a821346c48cf4071887a4692034c07100d234f420b844f02a901c60848d2d00e20f340ab81531a420f5c1ea8c8b1a7201ec0ee816a80e301c46968109888e343a038c109075601c40ab815324c6343a084c10904120e32084c209075614640d8815702a2088408484a907661dc43598d0f036e011c3c0422182ae054418f831705460ab491980470c35082664583ab00e201a469e81c71a2a260c676415588b633fa034c155191601a40218d0e80d3055c0a98069156a0dbc69041b1802208220aac2211972343c0d884a90746179c1928153063e05541328d3101ae0efc194843d1a5a07c46904221886208841358405009e0e8c126815702a6055406b85df1a62343c22883891a4234b41f8840707fa0f5c4be8973068a1d3c3d385f90bee13942214431887a115c110ccf119fe09ac1c4822084d70e8c2f38325063e09946878447082e10f4202807d00e2117c3b391a104d60d142188d2084d71464135445f9a5a01c428c83b104d7106c135441782a6055420b445782a6055406b441781ae33b2202c15302aa101406b8d0f082e111e1c48d30882f101420b843188a234c220bcd2d087a013c69083f107ae0d143a6917f0ed605440a983b10102020c5158051036d10161d185e7064a0c7c132438982a2054c1c443bf898606c21d1ca6319d90e26261804b020d0dbe257807086d31b6409741818a8a0602152c2bf05490d8e59485470e2906c60a8815303610d7e0e486308227044c9034349838e0242034c15702a62ad403480748653054c0aa845101ad0bce1f3834a8417063c10542b1872249ba13ec53716b109ae0ab8153133e015c4bf41b1808e041a055c1fd01f901c668c80ab00e206f428c83171a5a349c2a3826b1272105c65c81f7080606c2135c0710a3208260ab815106520c5c20a863a836300040ab8155036e28044d38723230a0d5c1bb8019007231820a3cba30227459c8ec40ab822602ac0ee851900e2105432081bd1a5a0d241948317040a055c0a9848b028e332464281f9147a014c4d3414786520c5c102815702a605540fe81b7147a28044d3872300a646148b28c9919461b042a086390c4102ae28c8071082a190419481bd02ae054c18f81e700ea0f341a48d2c80e3051c03880ab04fa0ca418b820502ae05443b68cb88157146418f831706c501c60a38329062e08140ab815100e209ac3b68cbe80e30c5c28c81b10a9a152c29281470652081408981bd064a055c0a8831f02aa000465c8041008e02ac0f382ad07ee) (ReplayFast.packedGroup 6 0x40ba1e7c15914aa46447988a571a2e346c2018a67079e298481a43cf96120de429c872b07a60f3c56c9199090e119a533c15914aa46447988a570806150c5ef8523206e1d6c0ee83570f220de481a4a6382b2295400792a720150c260228159126e0c242e34a6194be295c3c8843103ba40bc546903694bf14d429f9035086240ba52bcf9714ae177c819903908a6180a52bc25f0bbe40e252ac3372065294e0fb91951745293625e86949497046c9314a47877628fe8b391de830309cc0c045bf8d0a0fca13cc40b04f207fc3888a8f0b7d27fe20682d88b630e444ff4209881614fc2bf82f307ce0ddc10485b0947b195c2e047bb814e2b84054470d83fa28843dd92708d5347148d0805d068a043c35446e9831206447e846418a2a1c32283c6410dd2141a51cca39147a137426f8a4c947b28e452584e517d928e626d84e109c6294a51bc59b07dd28d62dd88c4832f12040cb847e87cb108434f84f507c928ce4f687cb070a0dec8714641892619024f6ce5d21ba063c86547db9c6a1f6c71449319c1a384c0c58e0e8f1f123c24b89ec8eeb109c26d893087cb136c247878f0eea0f9243dc1f910f528c67e082511fe5165e2cb868c848b3bd47778ead1df225d4766423d847a0914048497f92fe1da2192cbd7064a479a517c379113128b629d818b133128ae29289b30af208cc0d34a278afa2e3a3cac04b096a1e541e2857f07e919f62a1867c944b097c3014a238236035250dc525196208cc2bc4a0f80920ca2506c43b08e311c40c94a0b88ca26e2071c21901c5281e29092e4940b0de49718a5694070c4c18d82ae9403100457689b893ff0dcc22b837088f3140c23c49fd897211ca4fcc2f705fe04124fbc37913eb14e42058aa693e701ec2d492890915066e0cd816e93e3153423a843b086e27be94884fd03b2064a4f5cfcf03123f0206fc28701bd0e26165838893d3287c61481e90936279e280819293cb0ccc60743c9808a0ca2192c581064a0d1c25d83c893c70fb4527427f8bb609fa4f0c459187d0b961728c1b0722140439b49df886e11b40c949dd821a041c167812a93b70cc4005852903b249ba081c53f1442102c08149d98132297a4ebc22524fe069a13bc29504ee2756188826293a709cc57549d18bc6177c8a949cf83ba16424e6c401179d272681981f91f3e14d44e4902516ca418c2ef918104862f524e4c18b137f28dc4df82412409271e123824113311cde034926e8e0b1c1439b46998bca1a624d8c5e30bbe43124d3c9a706f233024d3cb93214926962609222933f2b1c06c4999963605920e7c3df039e2a824cbc5e30bbe41ba4cac10708f2042a4c9c04302361fd45de8479020d26467cd84751f4d0d661ac8522931f071c4da498d8bca177c8ad43598eb61c2c1ac834388ca45b41a1498b839a0cf2038c437095201c24c4c31d0646098a4b2c40112c9261e3ad8556930b4384128912a930307f48c0497fa30a26e24bec451143525ee2288c8692f3416c23a904692ef3e9c4bac453190d25ce60380d692e3127c06b450d82362ffa1fec43b07fa10e2071c50d00a2038a4b7c1e71b5e07824b6c02701910f860a684df07c10a362f8828c8fef1cb400d855f163913b614f81a685df13b417786110d361fdc321496b89ee04d24b4c019050e125c07049678f163e5a36bc5a30dae169a4aec49d032524f61688160851710bc24b828a9273114c21b4935975e0edc2d44571846615c2498c48f06764942497c39b24dd0a3614686448ae315c42eb441388260e92248c2e70269104e2098490806300c4918492d8b36175248dc59b0bb230a41fa44e9850e0382233c4e908cd00ae015923090ff127c0c9428b85160e1a239c473087521ee0fe8f668f4b073c1ee87078b8a1c1a2c9c5c51382164c3d287a890ef2b1406b435d86ba1b8c11082f28ca319440dc46af83221abc5be4875880207e4900487197f6060a1dfc44f077d212e425886d904238f2425c1591096237240cc8290f8f1f1c40c87fa90cb0c8c2eb484d919e24f42da89408edb1db441942c385720b0c48b40179056005c40440b391fe02cc406484b9c7609447244837a0520944837483180322262416c89b114a2014003852d00ee22342d380550b163852414c1591052391a40ec159103a143c414ce3b031638f240ec159103a4074412c191206920760c4881c904309cc725481d831e09cc8784819803620e2401cfbb031e3f0a3fec3cd000e14b40ac81bd02ba01542c680770b523b9a3f7c01910091fb60c58e6706f239a23edc18b1c551f2e72f8af31cb91f2644e889906a622823e3c017003a20423dac493092e247a15dc89311c22154473801d05751ec61538e6e8f2f223c0ae88ac8f1709cc7d34785912a007447a4781a07e412c1c28e408eff0624712477b91ca16ec478476f862608123b6c82302ea20aa15dc82f0576237a3b2c8b100d6215a39dc15d1f81087e352821f0e7505ae0b5874f89fa140421d906482d71d3c80c816b20c91d3e00180070e8e140c05784fb0a5a1d3c33882a30006001c05781ed03761c8c8b2917f0a52108c1b890510a8e2ca412391768e9f140c27d874f0ea3001c08b82f909491d3e28184fb000e043480c4747840e1d1c00185290e9e3dd421183708e9f07dc20488ce8e8f081c0fc8401119d1cde0b282410f35)) (q (ReplayFast.packedGroup 6 0x223416481e481730b1410c805101721d5c70742c98b0a16742cf88a911361384164863b0db5014e0ac881710be014c02889330cbe22fa0c3c0030b9e00e429481850af2206202ac0030b9e00e444e81590a5215cc02a882d0b0a1f143e3855d0fde39b47318187038e22f44b4872d12621efc422883324b609cc4a74969934222d245ec9a1117924c624b89af0e591f16001803902b214a42b981ab112a226441188050e2a229459387c503a225a2416c003007205642948573035607944168899104622344028715109e00640288e12905b05640f285290ae6000c01c87c70fde15747368e8b039a22c473181cd047a144a3f7c15912610156001803902b214a42b981ab16720d2c57081e500aa107c54988990fde20b2570c003007205642948573035614bc29685a312a6169c344896f1312035422fc6e908bd201e2fd80d680ab05640f28827104620ec02a87fa8b9f230c281895c80ab01542e78806913b230c281895d1186266c13d894b05fe09d414c829501aa000c2818297063e27ac0c94065913a497403249eb8a5215e424d846f08da180c52f89eb11252b6e15682cf0596035235dc2930d76181a563c1590a5249ac0d582330ae527ae0ac81ab08c227b40ac8fc113d619241bf88988b7723e446385bb12092b1630781949583056402682610d0e17f2071c857116223d447d880d085e137c00c80e2957f0b5c334414f829e05343fd4abd8006001c116822301512aee3448668956f11643f6495f840e257c49f88cf0be207f4793495f82b227b431ac159081610044af8f5680c3224c0308634956b081c31e48318f8e2014418882291df23b441788ef11ce1a9c42a4aad8b3a18f222fc5290af2000c01e81591046224c44c8715100a006422f4aa78bae18f2551c5290c5a2a8c48088dd11f617c48014aa38f1640ea54ed051106e2f6a4a3c78b2065217614088a71126213c454871500c23012272c28110ba251c4a284e50bde1d8a54dc5291533189c13d4a938f8e24c2544c1c907aa0c3213cc54104f12a1618d83130a5a19a4333810105592a0e0ac8bc09503252c2454a75863a08124d0c52d0b4219a433382fb02022ee22c5c15906222cf220fc58b083e22da35ac1590d69254e2968baa929714b407a80f30ce1228e0c5885b838e291a307c60f1342252a307c60f129a184447e455d8aba254c2af89248abb15742b089228ccb0a4c3324851803a29d2032c8a7100a208c44d88a30932019207bc003000e03da20fc58b083e21423ffcf791ee60f5c750458b8ffe01442c547ff8ffe015442d46b58d6a071c0e48eb294db29b44064065829e019253cc14114e314b407a8a70902744c41bd8e8a8b17107c40945878b16161a403c1591de63b9c0c48e14883f107c02b880694ef201c00c8826805f0564118802f034d29d60ac8561146629ce0e48e8a845308a410248c1800605644604a7181e619ba460c29f007206aa2c3c8bd0b0e2302537c825100929b611c880e8eaf09c43ab480183f23cc2041ca6d10d6020c4004a6d810a02044044a6b914a22742db888e94d340ec0fb8f3e832b14a4316819520c9299e30180e70e3905ae0b58f7c8e7f1cfc37d44238846416a531c27320c9089e0018007040a081c11380a694c3000c0ac8b96904b29844148189104929860ac8829203a063c8134a5f82b21ba252bc15914ae063c0c88f5294af05647ad81891ed128c60ac82d504c248841314a21a01628361399018918721344618a0d129a09ec47e861112952836461884d04f6183c4d049ed9f7e09447f349a382b228c2307c60f0c2624124d0c9610c3a24024acc29b115525560b5905a84d709ac21d48c3909a40648b5906481bf123406f484d8a52189a2c6c0fb1895162e2c5858d12a918d60ac86351f891ff63fe88cc8c7b213431e85bb0b6e25623fec88f118a22b440487fd11b122ae0ac8aac8e77056445588c30e7623c2244c48f0912250a352c6a50d46254a401c1591466200c0c8818921f1200e0ac87cb1ce519ae003852d083a19ac20c47ed8d0a17f21f2c53112de226c44e889f113222ac02783e48fb70be433447cb8fda1f2a3bfcf970efe3e52374c7db0dd2200a4b1c22f0bad21de34f84f989f21dd2430c4fb03251ea652582608e8f3e5c7cd88751f391c36884874722791c0627e924c8cf7175c18a82ac8cef00744f68e730316399a332c96310c114e620580aa890f102c57e44678a9a11d41b643cf941a12e40c9439d86f6268a0b6c877086d057e74d81cd1eb901ee1f386770065018e75a82511d5500fe33d85c5242900ce03491c0805b056452a91911e620f3c8168063205e119c818803f206a00b40218033080614e4243903680670cac1f680ad03ba24dc1ce815f006601ec16a80d3024d00b61e7902d02b22954005816d206e0cac016893682db0f3c8168665007f293c614839f0f222e840d0806f007e0a740b6466588ce40c452a8159079e40b4031902f23223cc420190350a72121e0fe91870b8a1c343d48b9f0e01119e0ac8a5523223cc41e7902d00c640bc022835d07d22f5c81b8a4f06ee40d40fe89f4879f056452a91911e62295c1e79031008a0c240059037001e40bc52f840b03fa1e8c33286b3206a28840de879080c7295461089a10726003c0ac800b25d2018c0b9855302da00e21e7c3cf14c6) (q (ReplayFast.packedGroup 6 0x2fc02781590a5202cc11581ab0dda2c7c2b983130b3a175411488d90b0a202446588d31056231400c8506816714a42bc821d0446188410385d70b160bf403e85850c5202ca148c55d0e29087641888091196235c415888f043a10bc14889bc8a23232c46b8561111d143e0fc8f528593230c4f382c885df07e47b542c9859216740288003000e0bba270c9e7118512660a18e6d092b15040a3c147048e144a164c2fb03250aee29686670b1a19a2145c1591eb609447c5422f8006230c24f80390936036411740bf85160b2405f815903ca168415d82fb118614b424a842d076e199a24ac00700a2000c0538207017e05640f285a10576167c197445f88de064a197c00300760cbc00380a501060cfc535442d856a0fc219fc55d02850bee461852d09f6199a177c0a715690b260ac81e5017e168429682c8851705640f280bf0b4214b4116828a85931a0c334422f974e08ba15dc8c30a5a0c64333422f82b214a42b981ab08bd02fe29680bf0b3a08bc145c6970cd102fe0ac81e5118614b436b80bf0a0218f205fc52f0a5205640f2852d0b460b6c4b78323017e254c46181930246127c24e8ae1030f267c0954083810607f4467414394ae3872028c1870286227446180030a5201442628503027f18a423e40519186014409f418780a2230c09f88c30a0601440a184c7083505fe0c9849f018e0314118831e82870144461852d08f219c205fc15905b6219a028c051012e025431e8051012e05644618143093605fc05f80950a5217543f6849f0006140c18f85d7034a267c44e862912ce16ea0bfc051012e025429488c30286127424f849b000e18f411a833f0bae15e41428ac701b22a14540859d125a01e20a1c8c30a06064a069c5290ae61574409880280a3230c281887f00a10156314848080a3014402a814305aa05640698127009a17ec53841438b9e000c01c815900aa0a140d5883100a20b54126889d0a5249bc0a18313062a098c1308a310c521fb433985d902fe225438a850e82ff15740e741439186140c39988c30a06064c2e7926f000600e40ac8055050a06ac418814302fe17f43398186850b14a45ee8bf4830f05fc242805100aa0b5412680030b9e00e444e8159050a09840e785d30aba061a0e7c1591cc639cc74581cf1c26046c72b418782b206ac4118895114e1c541498186850b000c01c815903561214191828113c2176452f8823112a229c38a818787fe39b20bfc05100aa230c2818d6514f1050e2e7805100aa0b540018039113a05642c287ed1312098c5ee85d70f8a1f1c2ae8e8082033a741398ea48167000c01c87c50f8e157428780b280ab01444a5805100aa230c281848b0246036205cc8230202229a02ac0510a5a29c433482fb15b62a52028c0030b9e00e444e88c30a06001c0ac852900a201d40398055028605fc30280b9045e167c0f185d906361bb42bc40b981aa02e20bfc1231185050e02a800700a201cc03a804f0b9e2274461850302b2167416d85a103c6083c11581230a5215dc06a8003007205643748823112a229444c88050f1e0a1c216838680ab001c028807300ea173c02a86730b421b645bb88070a3101560bf80548203126435d405382b2035c2fe804c80a3230c281815900a6014408081428283071c731410180a2173c00180390202227446185030a5202a40a085fb105a15e406b85190bb10506029805100ab1444296866880a301542e7889d01aa01440a080b90fda1ad205cc003007205642948573017206ac15041419186038e281812280a3230c28181230c06014402a81bd113a173c071828701aa050400180390a5a05640c3831106260bec0d386690d1e166c20f80630575061e02987171185050602988c30a06050205cc003007205642948ac70af2117a02ac0531186140c05c805502830c540a040b980a6000c2e780391186140c45a8a770172389a0a1c04d0173048c4b940a99186048c3f640558a5e14b40ac852903ca25bc34b8aba80a3014c00185cf0072053c44e88c30a0614bc0ac85290c8e20cc41c87fb1036014441381e50b0a01544178283058202a44b7869706361a2441a81a7108e0b8c41186a10db608748c440a9841e08ac111822f10461db43fb884280ab05640f288c30a06000c00382d322ea078418a8989044614640a187ed0d7e02a422c84ca80a320e43fd842f1036000c01c814f00a202e408088230f8e0a1402a410185362b1a05cc7fb1036014410c8839085e000c01c814f01aa20bc70487c7104602e493583130636050c8ba884500fa20d435180b518f61d0205cc31d22ea08e441a405598b202e2029c0030b9e00e444e852f02b214a43238055030e0b2456381ab04660c6c14d855112de03542708053124a20e447a88591022014432f8eac80a722742e7864700aa061c164800300722b1c14d81590356154429782330a520c6c4b784e10202211440b805311da08641454101913a000c2e780390c8e01540c382c9158e0a0414d81590356154429782330a520c6c4b784e10c76035424a86f3105e08e441a810110820bbc42446f382b2197c75681c71f75197e13986648c7720cc406877910ad0ffe13983fe89c30354001803902b222fc45a88af104e29dc71482510de50b260018039029e056445388951132208c402884f0d460a4c00c842f0172) (ReplayFast.packedGroup 6 0x230c03785010326127c24d826702b214a4036803902ea267c5608ac7106215e44f5846111ba2074449417580a2000c00383130646193c0ba4073918601bc2808193093e126c06b8073027f321c7cf4073918601bc13385010326127c059849b01ae115c003807307e20ca47cf4073918614040c9849b04ce01ac003852d02b214a40398231027e0c4c18d82ad02ea02ec0d585730baa24b41f5866f082a0acc38041759186140420d83b707d61a4a09fc23102b214a456381a9017615cc20d850b0baa24b449a40b38936127c0ac80d7009a000c294831f0af227ac3748967112901be02888c30006001c29681590a5201bc1038227014e0c44189831505f21f6c131821d0ce225740c982b5071a127c09f899f065202cc1f8892d017615cc56381258dd21c641488649112502ce294862912ba259c43988f911ba241447a88fb120223dc0a484f70d3e17c43ba406f80d601440018007015e01bc0598125115a21ac46788c710120bb427b8425043204d437e8c7b016a071c111412580de014414540c391be06cc45740b380de02cc582800700a2000c057806b1186030c0868105043a12a40ba8125020105d64ae800302b2231c4648239118a01344c482d504c60a6c5ee80cd063e223c2eb833e824b14a4001895d06e20bbc10f85df042e05d40928f651ec614fc8cc417582f205d430f4217916206cc47940c3800e014400180af016601bc15480c304362a0c40082168517001c00180af1001085e0038051000602bc111806b115a21ac46788c7042e235c41584f70d460714187422382b23cba061c2a3000e014400180af00de05640618f5f1592040411140c3818601bc059800700a2000c057806b043e22b443588cf118e085c46b8797057e13dc351829f061e20aa10fc25105dd086e3bd88c4818701bc059800700a2000c057806b115609a4118823501860bbc080825111d616dc472410182b2143a061c8ad10d6233c46388c5111e23540a482ed09ee0a0c15f8a7b043d01be0288119010602cc0038003015e056408082a304720414037804d13120b54541826302360a6c3f980c2820302cc0fe8100842f01ac456820f042e086c134888f11aa1b9c0d285d68203233c4648b051186000c294840b0812040417d895d06e2448c5d682238bbe4602080c0510106001c00180af02b2198c31e86e7046a300c2eb8be903d201344f6806e8167001c0288003015e230c0ac85290166087431e822301060464373823512ba064c2eb849b093e15e40d2899f15820402111c00700a2000c0578f2c82030404037421d918614b427d8670820307f405fc239119102ce028806b118602fc05981010c790486145820d118904060038003015e040403c8c030106107c74c4101859e2a5415683131156064c24d8a50816702fc059805100d6230c23282fb05a218f4003867b0b8616ec00180af0a5218a4080812900ee1b9c0f4821d02421f448174121800e000c05781250241087613989548243001c00180af1002233a080c007000602bc03c8c030106107c08040bf817e0bec31e82d10b361a3a05fc0b31186056429481930936127c24e842d0b7618a405f82ad0626267c4b340bf859604844b340b39186000c003852d0a520ca41e584bb027d01be46288e5010a21ba035c0511186001c29680bf016601ac0378267093a064c27d82fb0ce2041c2ce82db055a0be431e411990e623e404288c680df02fc059806b00de08b4461800302b20d2c10e81190446298401e831b0536078c14680d5174e2ac2146c003043a088c01e811914c20a5c05f80b300d601bc46180d7053606f400a8281051a064c24282c112ce11b47cf42c1809e1d9447b883311ba138c16087ce851b000c29485010e720dc4314847e844702fc059821d0176230c24f81930a020bec1038aac823314a42b98551017e02cc10e80bb00de01ac11681bd1186167417d81930936127c38d82070baa161408c866b08de09ec4b382228233230c05f80b3043a0bec0c9849f093601ac02988ef0e36121400a806f009e014400180070a5a14a41b883c702320a8c33384a90e8d088e480876511f620cc35389028233014c3018a3905860d2c0ac822302323ef41288fdc844720e442c878d123d04662c181190dd61bbc3bb925b04462204469893b121a021427b849084470cec146421d84460b24376821d062608a2164c5290af202fc059822313b214a4037806b045a230c297852d02b2175c31083110626162c17c87db0b0a1a14338923d071a0a4406d8a5f1a060f92111c0b3045a032405f80b300d601bc116804f00a2230c001800702b214a432380af0a02064c24d849f01ae088c16485790dd2035c1a5889f1132226c19d84e48593127c24d80d7090a0d2c0ac81ab0dda2c7c10e85510b3a175451c858511de139416489250c72249a272c1f91f950b2651c85830582046427286ef0676496c146c28d1265088e03580d700de0d2c0de8159119a232c46988d710560cec7de8fcb1c5a007444786330dda197c14b88c6843b05642948573035502ce05f80511186000c00385290592145424d849f093a00e405981ed014a08742bc8573050a08ac3768c090baa036418d8075024e2d0420d808310010876001800703da02940ac81ab12c60a440fe820c8167000c46182c9093a127c01c849b090a)))) (q (q (ReplayFast.packedGroup 6 0x434486e81cb03860dec43c891d10720d8c27b830e80cb05640d586e700ca0a447c481c91eb5030e24e852900060dc428a82b5093e001c0ac80a700720a140d588310186020c0328e1f03923862061c159093a0a140d5824d0a2a0ad42d69281052209840e7807680af005c03580c3176a0404270805700fa01440c9821d024a17ac04140c38202138402b807d0186005c02888c3000e14b4294886103260dac17d821d144e28dc2e981270dce04940414127873e15e2080c4e100ae01f455a40579186279c0288003000e015c0c9821d156a02bc17c822680af064c02b801700d601444618003000e056427384fb144e2f342ea88ad10d602bc46788db041e08d417a8809084a04d437e8c7b016a013c080412585f227ea080c15f038e0724750406582b2223445a814314ae1f2a02bc00700a207b400184e1015e07f406188c30a5a064c27d82fb043a015c1b581250c7a230c00b84fb144e015c03580070baa0c54568806502021f840954125802e289c003805103da000c057806b02b216fc1f78125068e18f42ea8315064608d415687a90c05049629485790ba60a441064101820205e40e388b70ffe0f741ef8f6e81cb12ec0c940c38186005c46181930a0213ec51387d30c79030e112820505f208740c940798292053440f406f80de1c7c2f688ec80ef126c4b84073887211f2037c5f30e3d019602888c3000e13ec03b405785f60b4410e401780d6230c00181590a52015c037807306260c8c14b8299002e0bec15d831f03260354242849d0af21ba42eb885c802f01cc1918313040a015c14c82970636230c037806b00a2000c003852d0a521a3c00b80650b4e175c2bc826712ba02bc10e80c9018e0ab4527807902362a2c39c873b134628d44724065840a01444618003000e019405780c9018e1c3c18f806d063201de1c5821c80cb000c1338501007a064c09180d913d609ea00bc07306361a3c1918313040a015c461806f002e166c31e82670a0208bc0c9401780a2000c03983230626081400380a500ae0a5c14c8037118601bc035852d0a52191c2d380770bae15e4133849d0106064c27d80650186005c08082ef043e177c47881790b721f52061c1591c32381c70d8e210167071c185407380ae255c02b88c302b201cc0b082f7043a02cc0c98123093e267a059c0730a5a015c0b082f70cd21a3c338821d05fa01bc461806b00a2056429480b3024e04ac26380e50b4e27cc4ae85d7024615e493580bb083607a4061895f13da18d449d40c381862312072c003000e056429483190b3601b42b980a50352106c19740b38d5a0564294838d01660c642cd926f0ae606a45308124816714b42d3800700f21ab423280030a52064c2eb849d0af20614935803902fe02bc1fb827b08de11b47e78fe103f2094a039c87d00ad01be296815913120a541c48abf04c5015e03588c30006001c0ac806f04ce1404039805700ee01e40c9849b093e02cc20d8b3901ca03644cf898905361c3a072c12709160c4415d40b380d6001c039805700f202cc18882dd057502ce02b88c300de099c280806b000e01cc03b8193093e05ec05e80790a5a056405980e5009a0a1408d85d715b6169c6554121803a3a02072c06f00d6001c0398057118614040c9849f093601e406c813f024d02ce02b88c300de1404035800700e601dc0c9849f017a018c028849b00f20564189899f024e09a41814061904a0182031c099040d015e461806f04ce056402b8063131206cc1028bdd13a9018e32388c300d601bc03980e500ae018c133834b00a2001c29680d501b6127c22e8433040219c417c8a750559018e103807d0b5e099c0ac804d083e0d2c7568eb51d563abc2a080630bbe1e7c457880b11c2215447187a7058a07240df833b085617e202bc0e5118601bc13380730a0201ac0018121002a064c24d849f01661c6c01c818502fe061c1a5821709ca086c2b782230676015c45a422382b2013447183971265086e2c18858842f22b442980571199061e5868eb50a8207e42ef91da82f307f40fc8e9c82430394461806f0a02099c09080b3032504a60e485128243039403988c300de140403580510006001c0ac813d083e029409084ed034e0a6c06a841b16723aa2090c06f1186099c1918ac681cb01cc461806f04ce014400180070242039409e8175014a2b1c4618501063604a459c841a82eb0564112876f034d0396090807300de01ac46180030a5a0564294850104ce064c24d849f007208c40ba81a906360a6c072812a82eb15cc0d285d5133e2e042d44121918601bc28080030242050643f831e82430564461806f02ea05e4039826700d6014400180070a5a14a42bc8187036602940a082d505ba1ff42d485d5052207f4090414180e6230c037850100a204a459c8140836701cc035852d075e08142d383110d1e1f6a0c3c8c300de099c294857902b205d40bc80730a0201ac028852d062a0c740948b3902820ebc2d3868f057505e628081930196126c24f831d030d05d603988c300de1404028831306460c6c10281291672032c0a0c003000e029420d4073918601bc280826700a2000c003815908ae064c24d849f00e605d460383f107ea0edc2c2810d13ba0aac4cf80d906460a6c5ee82050bae0c7c14880cb106202943e284990282384a0bac0730006) (ReplayFast.packedGroup 6 0xd614f803482c714a43e18628812b071c0b1406389aa018a045c2d705aa014a031c0630a52022c317808b002e045c51088f281172a6c031d00b002e045c031891909c201f400380030a0621a431186ff0ff21bec92d850109c623241138315121616cc48985d70aa20bf4479831105ea13ec48884e704e609bc34d864b122e1a2c2f3863f1229018e0c98017022e138c4648003000e0564242849f093a022c48a890905260c7c479809500c604944078039075e00640d5829107fe38f204ac003002e045c00384e311920c7c29486290936138429687bb08fa025421c8227099e0c4423083c7187201da18fc017022e138c46482fd1336089c24d849f0a02099c001827b04ea0a5414b80d9063e27aa272c003000e279c05744e383f2402a270c4d5040e005c08b88c903fa200226fc5e50e91135600b82a7203512d64ab892a893305643748e351c5e28bc716448b8daa23e2230c52900061a041b88017022e2424485846109160d4c487846d0931118600b81170896118424cc27b0927259c4794125800614a42bc812502e9123629485730b36040219dc8cd11a60cec465448b82b2013400b8117085627b446f445588aa479a237ce6b1d02062c730446193be12d421c43cf8afe2ff21b6c47104d60f3c223836c884b180c21285fc812b02545a6438b88920e2a13ec5c503f209f222fc34d0d1a0b5c0b944359f0e19d47c144339f0e1a447c2442b854e42b2212c2d70d19079e27782d303cd107e04b809f0071106e0b9855316a9104e2358470839b14dc0e68558845708ac5a9440584ce2f5a1f2c15903550f860e48a5287bf11dc22f43c3802e303a1dbc0170a96110a1d1c4fb0a020f0a1cbc44f0fd90d9e4bf919e85871dc4161407188ea01c43e042e783ee476408983670e260b9c8d883b50762135433643638a960d8c1b943958096130c1d14393872606b21c7ca870a3d0e2e25a8192870f063c29d856686d7066c0b04363872a064a0b1c1f922f6477a00dc1c707ae006c234405b8c062c0c2fe401b8e4e1c84365870b2392016c1a0801b02c50d6e06380cb001a00f2077c54101dd0d1e2a0853d1ded0cfe0e48428864b17843d1430f831614ec0fb91da861717743cc43098a7606448cd42fba3160f545b442f188ca04fa177c40b15a6286216dc04b06510b261eb8b470e690b162a38af085871d4c68042c1893e218215fc2f912790aee448888f00150ad624b848d15710ab602380ae855317845cd428d8a8a12b2145c04317850a1e19a92fe84fb07345a84235894208be2088192844b112c23684348447063c1dd421f8bbe3fca10ec5df0bc644d210bc2730a8a085a0b6c2a30ce1036e0b680da841f0944107421b83fe2cda10bc1891331052e0a584df0e8505360a6834716460044209421188a249ba107c19102c9083624983e0840b116430141cf8bb609f20e5c045064907161c789da8387010c28641bf8bbe285a044c42f011101ae035817280df10f403741b38a822daa0c3c335061105e632084ca82bf178c4c6414d8942064a0a4c00f1669050e29d8ae4827f178431241358bfa0b5c30140a986560fb40ee8937015a15c4924806b82de47041a585f50ae216aa032c1c90e122f1a02bc54b0b61014629f835a802f230c00b80570936180c02880f900a2019400b88c300ae126c2fe86730c061454054849d056a127c4f08077024e2764563883100d5049e001812580c600e2035c24d050a2b1c2d68291039d014603280171186015c24d85fd0d0e180c03585150152127415a849f090a001c296815900a222b446b882b11960a4c09288cd07de0fd41db804f024e09842028809085e08641c34127919620ac001815905362f7418f888f0a22007409041259186015c24e80511196127c415849b11a6005c3018515056a000c0ac833b024a2b0414d8bdd063e19dc44741259186015c24d805111a6136c24e88cb0676127c41588d70526005c2f389e10dc2005400e8ac7111d014600b88c300ae126c24f86030a2a02a424e80030a52014414d8ac7007229841188c3481a701e440f8839107a498442484f91075030e14382931201014602888c300ae127c03c849d090a145400b85e700d6000c0ac85290af20c7c06181550422034c3528291104a218c453882305e20a4c32287df204e0714588412194e6398a069c0571186127429485790a2a005c05485d28187230c02b849d0a5215e400b85150152174c33c800700ae145403284150652230c24e85290af2005c03580a90ba60a44001849f063e030c45a8121104d030e4618057093a000c24f8515063e14a42bc801701520ad40ac80c301a6072451940c39186015c24e89230b6a24a2032c0171186015c03585150152127415a849f000614a41b88065024a030c18f81fd0a5215e445688d71056232c428888e8187230c028806b00ae005c28a80a90936180c2fe86730d0e030c24e81590a520a6c11881a90fa615ca092c06500fa081a032c8c300a201ac02b80170a2a02a424d86030bfa19cc34380c3093a14a424f806502032db42b94065849a0ad4232800300ca0c7c14d8a6080cb14a40018371000e05640d58065015e07b42d686a5052204048988e8b22161ca4877410182b206ac294800306e2040444688b51172200c519833b154104060ac852900060dc40e490e31cc6)) (q (ReplayFast.packedGroup 6 0x1c0bd841f0aa90266014843b00c6130c284852900060dcc20a409784f614a4014862680c300a454d806100fa000c01e85290052026404b8121104a208c44a8863056a028c317802911422264294800306e6055430988a682ab41ac1bf9050824314a42bc40998a5215e4418806100fa000c01e80290a5229bc04c862f1062000c01e886d112a231c47a883304260a3c24b842f09050266001803d005214a41d7862f10da02647234061800600f403088310a5200a41b980171c82393471e8e170a8e022615384de80c314a4001802906e6005c0648315063a0abc20e805580c6001c27e8505021900a603180170006001c29685290a0200a402a8193093e126c2bc803d011205fc06486e715aa0c5418e822d0a3205141578603021a1a2c09085a300c102260148055000614040c9849f007a14a42bc883101120ebc72385111c7a07dc70b40899062000c01e85290af2022202ac50110fe01520a0c52d0b4e161c2c440558a02064c014850100c6000c24d805515aa03640bf829b025f00e45634121965a11ac0bc40bf80c6001c0828303017d0156014805480db232c415801910110156280841d08d63e7a014c063002e001c0ac806d03da015413d8957024a18242678121052e069c13a80150052107c0bd831109ca4aa40828485093611b40bc812b133e179c06986b912c2221c492894510ee24ca090c05504f6255c267806d03da14040318003000e05640c9849b023e0a5413a8311026e09840528ad506b5047e24d8003007a03644f5409991ea22542af88fe80ab058c02a40898522391a02ac05500da01f428085290326121424f8099158e15e40448115023e0bac09088251045048656385290af2030c4128863025e159437d411f8f0a20ca08ac5290af221b4414889481130154280819301322b1c24f806d00fa115c04b8831022a0d444368895042623d448088950112203208ac529158e15e424d806308fe10e407a8077093102fe08f8160813314040c9849f00aa01b40f6841f022a0c0c18885290326127c5308573000600f40d1855102f6005424d848500fa02644ac85e70bfa246c06980c301c21b7c0e887770fba19144b08623110d02660c9849b093e121403e8063002e001c06c860302561a2c0838099098610b40a080c301c202fc36f80a30eee188c48241158a02064c24f8003007a015453081a30aa205ec20f80150936121403e8063000e058415b812105960b4416781070132130c2168a39022a050641e806f01a5045606180bf022a028c42b41218a02064c24f841f00c64aa404c81d90986105205fc003000e221c44187b71111026600b852d08fe282426440558a02018c001800706360f8c02a8193093e126c20f803d02f6041414d80d90255015602a83e306360c8c03681ed0a02018c00b8003000e14b40ac8529017e0a842bc81630326126c04c807715aa09641ad81e1014a20c407a843908fe175c0aa82910782048204cc1590dd2225c44a878b013102fe02a83e30a0214a41f2829b0aa2064c31484850936036405f878b0636005c301868b07c60a0448088f311ba241447d8903057217c432684dd0ec502fe2498099802e0a9c81e406d8132232c036829300aa20ac0ba88c70282071414d83e3017e23120e2c01702b2069c18a831d04620abc40488c900321ec20bac15912ae2f840a0c8cb0006001c29482bb0af2144400e8e6c824b0f8c3af40a385da0da4274406d80da140423283f70006094c0c2814108ca0fdc0368253030a14a42bc8824813301b423283f7000614a404c80a303d6094c1368185007601543e386291041028e04c82f500aa028c4188e3c814704941f2405595860152036c1c505ea089c0e280a305f214b4504809900da0154734817510610be6254850107ee005c26481d922062e1487d41d988d60dba051c0a300c60be495441c5844e14040318003000e14a403688c700aa40bc1b783df038a076419d88d711b62b543088fd480ab1404294849f06de015219dc49b0a5a2824235842d067643da113c2270527005403e82f51196133c415841f092e21ac46b829311b61cfc31143e3802e280a17ac5010006026443f8038844f01b428080170a5a064c24f83e305ea2824235822709920be4465882b118e208400e8019111e20241188a0324d50be600b80a30ea10bd628081930936127c23082f91192026417a42f98a02064c24d83e308fe10e424f845700c6056407d8077084e06ac26a809905f20ffa26ac7811195109e0ac8285024a180c4f688c487c701b40b1c5290c5101b600b827b07be01b417b82af063609d2036c4d512ae09ec26785010326121424d846d00da0f8c0b182fd024a0ffe418822907fd0f8e13d860900c6000c00388cb11ae20ac0528809052604dc217801904ea241c14b851080db01f40318017000e026404b80cb1196236c43588d325520414027806d0c461324466833b0df20eac21384db0ee60f8a26ac95704f6133c304807d00c6000c0ac841f007a4aa43e1829703520e3446b882b11b621ac2a887b50526188c35e8642899f140443f44618546089c18f43ff852239da18fc017054e414a17ac00302b200e4720883107ca0a1409288c501b2180c4f642278a02018c00b852d14120dbc23583df0992127c13d92a90146025c20f88cb1056231c40480191041) (q (ReplayFast.packedGroup 6 0x5c003810505ba1a2c09781930262048c301805f002e001c0318115020a0b7434586030262127c24e84850bce006406980790146020400e893f0c22250200ec01d00fa021410380cc8103221c308888a803b0b8c040896b0d7a0072051c9150c222462040c9250c2224a200ec529000600641b88081108a028c00a801d050a0f9445340818c220a24322884901460dfc18f407980f2005c0038063022a041416e868b0bce1b9400c88f910662404479890510e623ec47a84f501861a8c210808109221bec3bb925b0e86191426d855b02810206439801911f201f4040811914ba2032069c5290c52034c2548673027a40ea0a0c8f70b3623fa09ec529000600641b8801720e641442f282a70cba151c3f241318bce006400b8003000e14a4313827b0c1e0654839903b054e245441a890f11e621a4485860709e209c435e8130825f00a4069812b89f6032a08ac0170d6d034e0318017000e041c08682dd055d00a600c80630006001c2948313062a04bc01481930242034c06584fb021a0afc17b80af0c52031c04180e102d63db2070c8010199032e294862704f6032a069c3150626018c003852901a60bdc08684fb1531034e03180070a5218a406584fb021a2fa415f8967003216ea066c8db11ae184446340cb8a5200ee3148121013100a6097801706221a2c346801900c6001c29485150052126c22c844b007633d4264810d05ee02e65d8807f8c1e3e9a01dc12f00c6000c014849b002e0c443458459062a0c4c00c80070a5204ac08282bf05ee02bc5d8860f018e020c79f4029890a04bc066801706221a2c2f383150626018c00181590c06098456a80290076031c01c828502b20c4c18a80030072069c418801900fe0bf42eb832e80ff14a431481148077033403183110626056400b868b0c06098456a812f0bce0c5417080190006001c03e80a7055a032c17e801514c2154424680d30186038436f81d10eee1f74322893f12d6221a014c01900c6000c294849d005200ec15682fd0c5e183c03f80b88077000c18a87f30a52189c13d860f007602e2097c0cd002e0c4434583150626018c0018159027604dc0c9812f027a128401486030a3a1fca09ec2ff027a14a400b83110602018c09d81930c52033434584a708b2112c4a3903303f2231a09ec12f00c604ec0c98137019a005c188868b062a0c4c0018159093a048c01c86030a3a031a097c017062214a4031813b03260bfc3148137019a1a2c18a831302b2069c064812f093a033a097c159034e14a4314801900c6001c296860f019e1284301826101ae049e07a83cb0845033e4188114819b018c066813b025d033600b83110d160c4c093813d032603346d180cd0242005c188868b0032018c0038529019e114c3628105020e0bdc0a040cd8242005c188868b062a006403180070a52180c39c871d019a1b1408281070712050627d862d0c1e1c3209ec4a314cd049e093812f8326127c05f412786261454917406d80da048600c8063000e14b45df406f88021732017c06f005e239a076c297158d0306252810c814b0c5418e82ae812f005c02ac2cb055d00be037871f0bde251200cc5290032099c54c801904ce14a4317801904ce183c017801900aa01fe0ac903b205200ec0c583a120d501563a781928077056481d90290312392a017c01904ce00bc307801904ce0ddc1fb8017207641cc21185e5054e00ec835805520a2151c8f74055800610341b1403b8a764602017c01904ce183c0fc903a805305641898315034e0e840d44019807601540938683005214a404b862f00320a7c01781850006018c00b8007024203b40c984cb0a0a142408387510182033c052812f027a05044068873118e01fc2194141a0661874763815910b640a209ed033120a236c1398a68825f248440a88fd129a250c47489491176221421784890506134c10c82a4824f006401d829f00c604840768193099614145f44121812e00640148ac480ab015404b801900522b140c9403b803200a405f803b024a048201dc03b0052006405f80170182064c27e85f700a900ee01485290c5e006405f860f007648bc1f1812180aa064a01dc5290af200a400c80bf00c6005c00180070a5a00ec0c984fd0a0a015408383e3059e03b415780cf02360c549378603018e1a5c345822f07e2175c0a085a70522456205fc5290c4e09ec56240998c1e01b64aa903a8033006409280290a5218bc04c80618c1e419200cc01900c2056403682310352069c04c802900c6005c00180070a5a14a4426827b0242058405f841f021a04140bc837505ba16a408040bf80aa08c40a28b21040602fa090c06d00aa006403081590462069c294800300520dcc031827b024e0c0c09b841c80db00640308003025d00660308029002e000c2948313052e0f8c14d862d0c1e0484114813d007223042a88155003221b474982a711e50066036814f11ea20cc00c880c829f053c0ba883f0ff6211441a821502c505d65368019042a2484492890902c70ae49494155800600e446e88e1105e202c00c886c827b018401482970a5218b4307829b00c605540d2813d14463e9a0aac865024300a41f1805500c2064c2538297002e14a4316860f01322c2c001837302b215cc0d5841d02f6048422c8837207640a476385410fa904861f1831b00c6) (ReplayFast.packedGroup 6 0xf5405c826d153e0d9a08cc4750da5045626b8fac81e7148c8d880f30765043626b8faa81ff171420081f9028503f62a2809881f747848ef40f9887203de21b80f58952119450040f38392194431840ed83f22aba063c0c72031038e0018337018a464476d40e1854e0cf206bc54703f2100406b80e10caa19642e086f70769038620081f90a8e21d40dd86530f71035e0fc91812332195c07740d580060cdc8c880c51d99025e0c5809681a7340483f40c38006030a063c0c72015033e001867d0eb6150c19b85e10a7210047a285cd15e23b348c88e4e819b07e420080fc818f09cc06340cb849605744d440c78bc615143cd916522c103161eb8d0881873d2472991911da102fe59481eb0e22185453240b988020d940fc8b2f0ed1014e008805306e502be0018442814f178c4d440a383920c3204dc27300bd02660c4809784e626a2046c1891351021612f898308b60d3a041c7a303f647a421e8b8702c9020622d8a2480ff000c2a48331022228ac2bc82970c5101e60d081e90862267420b808d180501de18d923480e7000c4f2406d80060442031c25101fd018629f82ee80bf2e6c0fc874480a707641b8404d84aa14aa01ec003159d00e64dc8401152d00d62a486851366270c2ff85d1071218a2018c1ff13e900be2048bde8053000c143401d87aa01c200cc0032475002e001800a802f100c9004003800600ba003c27320b5000e00b8063003a127c0c98503000e13ec08683e3020e14a401481b50c52000a00bc01d093e064c27d850300c6001c086810707c6026a001c5290006006400b8371003a127c0cb401780720074031849f0326140c00384fb021a00a401a83e3020e006400b8751013648bc018843908fe105c553403980c6007424f81930a06001c27d810d07c6041c2948029036a18a2017c5290c4e09ec307801d032a01b40c94029802e029200ec01d00c6000c0ac85290052017c01c82ff024a09ec13a8297052a17fc02681390326014c017849b094215e401e86e900c1014e24285ff0c12005c0ac8fd3200a3f1c1538915106a225c0c486b8809b09ec294803b8956189a01cc05f00520074294803b09fe064c02685ff00f2013402f803b09fe064c1b08029003a00e41c6807e807317fc3078aa3094200e2026c05f007613fc0c9848500c603d41b08029003a0564294804d00a6179c225838d1762183c8198a6310662404481890511e6215c06181528077017c014801d02b214a401d804d0bfa01cc0c9849b017101ce0318529027618a404b8076807700742ff805f005214a403985290a0600ea039c19300e601e65d8808080e714b400c8007079601cc21d860f0846251c03c405f803a00640318017000e14b4294805f0796041c086875107c60b3c51882af0bfe0bdc314808300da064c03984230071020e00c8003000e02bc06681fd01c1017e02f838d003a056401485fd009a02060178fa480ff14a431481590bfa013400b807f0f16240448188f3120a23742f7864d200901fe2fe80171fa63f5c153859880bf14a454c805e80c305640268019000614a494888930f9227b202fc0290a5218b403f40398032000c294929102b22a72014c01d00c605642948029023a046c02f80610072020c2fe80d9133e262414a81e106320202041c03900c212841c680cb032500e6031802900c203d408d801d0032000c0038529007200f42bc8085014e20c404c8083250228c406c85ff071a12d4316884a8133005c0ac8e071c32388c70d8e1d038e062c045c2a70851021600c80630006031431b82ac8073018c014806101ea017c08d811d003a00640018159007208c443380c7055a02141c685fd01b20a6c4cf40858a521f0c040c62d0c1e020201cc0630052018407a805f0236047400c8003000e056429480a7007203b44eb8ac70356020c191829b0aa2078406c838d0c5a3cbc07b825102a90186031805f000e04342948061010a189c314850304ea064c14b8295093a047a042c06300be001c08680610052046c08e801904f601dc0c9814500e6183c0428abd010102160ac81e1010101ce00c80030a52126c0394081802e056483990291d8e0a9c0e388b280ef09ec0318007021a14b400c83cb0a060262030c0630052046c00e80030a520c4c18a813b026e0bfc5188193018e18a406c84a100722b1c067405f80c600a408d811d0032005c00180070a5203cc07d82af0ea20c5417b80af0c52031c04180e11e7d00a600b80d50052064c02f812b0bed017e031800717b100a606b80d500ee1164226884d02b209dc030401d803a017c04080290a06064c24e849f0a52000c00c85030c52018c23e843901ea021406b8529003218a43c588f91066240448288fb11ea215c21080c30d4613d4106408581ae3e5a014c0810a52017c31484370c1e40cc014812112a900a602f860f010210dc00c85290c520074014811500c6001c2968193017e129c0428603024e005c045868d0032018c003852d0216035c26483c70b3603e431e4085802e0ee406c8aa28103017c00e80e30c1e006400185292522005c2fa8629005204540ac907320a20a9c487890b11be0d4c41b890901020484211408183260814250896700f3006400185292522122c7f4405f803a00a4294827500be038c54c405f802e0c6c14a86030d150076014811500c6))))) (q (q (q (ReplayFast.packedGroup 6 0x74808908521061784093907902c603ba05fc09b20290236808801d0136034c04680bf0a9a03b451d85df01fa03d47d783bf02e903d629384d7024603d2076ca3b025204ac7d880d701da429a05fc08d2022007404d80bf01a503d626b909b213a035e22987ec817f28ec50682411459023604d9011003a023405f90a50bbe42ec0668fb2817f023405f90a4811b034c29985270a9a423407a90bd0bc61e6c8b2827317c602347a68e57025e031476a40d381de41f4093907906f2259483c83790802155c3ac876b0eaa46842ef908101ae034a093c5330a9a420c83a80ef04e6178c83e87930f321e6c3b591a122ca2c647a181411d9604861eb8cef17f1030e04d801d2022402406180f502ba04540c885250bbe048426b8fb7072e0692090d09d080207e40908127028606f484d85c3176506460c5853323350576808801d2012026c06180f502ba045608a908682bb05742a680fc82bb05744d885e3213e0e5c09390c282bb057407ed09509ae3ec207ac0fd2131030e80a80c306f214cc10940c38186153480740c3a02a030c130853322ee45fc29280831c9e03547a280f51675020e29987992392083c1c281910106423a061c0c3031605b612491628187062c2998527061e1c0c0ae830901850576299818b0e060c3c0ae410d87ee2d740fd40fd89ae3eca07cc3790a66148c50a875b087a10dc23289ba81eb2864254816c81df043483b40d78fda10f455440cf83fe2cfa066c4f301ea24e205fc5330369026e04d908b003a152404d90b5003a03342999011080207e405f805e819b00742a590a30137404400e809b09ae15247dc84d7019a3eb202fc1f90802017c29180ef0eb618744dc40cd8a6615242a584d7019a3ec420081f901f2113c0da85db035202543c4887104320ddc195858e819b41d483c840103f2420c1398b2903d61c4c23291b11885026e808801d0a96026c0668195211503362a58549019e421c84f9095019a4282067c54b0a92035c84880cf2111035e2a5854901fa035c2a4854b045203f685590ad03f2074206bc0d72191033e0679092813700742a4809b216a03f4114908a81fb00742a590a2817f06a405f409ba02200742a585490a66026c07e81b504c2100432385e31ea2091c17341a98c32185c01c40fda11242ac7a480e38bc609cc146409b8a96152404d9087213e08a484a409b8a96152411d852700fa03f40d4812f0a92038c04d42618bc64242071c5e3049209041a48eda813701f407e81a90a9214cc06a809b01c506a62a484010352393c1148e5a81fb152c2a485330a4e422485585e301fa0314061423ba0ea420c83c82298bc6026a113c1c70a25086676c85db1db506a6299837b035100be29e802e842710040d4cad903520d5a106c53f151908162f290848407100c29f8a59090d07ce20089b918820ed20f0c6b3058507663d186b30f361ecc0fe8a191676102451e41d185521acc55741c58a7e06d620086b0803b007480540f788a203dc91141a98eb210f43b58d52834b049c7da4135866201b43f0845b026a165c2fe41978022015a00ec01d032e404a03fc9e9072201fa0cbc4d71f2505d62ef8fb682bb3adc0a08f2c803b00748064123831614ec2e284010f4a09e47678f47025e39441bf837d15ed03b60ae8337214a062c1ea85c50f4a086c061838518c617a41c340c78bca177c863401d803a031c804812302ea40440ae819701da04a40d140eda2ee45fc09480ec832f42fc06b90a482eb05ac8094123818e00740ba9011032e068c0fc80350e46048a0d1c5e52159065e2a0879b22ee45fc01a80ed81da42b20cad0b701ae428a0bac175023205fe2f290b682eb05d420381798a8245c20bac475086e111c21e846706ee15040fd416b88ea10ec21b844713de119c3f8800f0751058e1bc896482bb151c29d90a48007000c5af4159800611ea0aac0031325054e001929e829f000c0f940678006019a0a4c003231905060018bbc827b000c5e2413180062d6a097c0032321047e00190d881ff000c7b040b980062d9a051c003254d016e0e4805a806b07e4200811e803b404c80880c7006a02e400e8003066e14c42be80a32136425407f9098814704bc1ea80a30316072438340a381464292097d0b9214e04a6200823a803b404406380350172000c19b85310afa007484d9099024f0724090ca3f14b5007623a801d024e052413540b9a0ee41f4057907f07aa00744e69078806b00d4809406587aa019438591b123160d041b283b3087e110421084eb1add00d601a80c7202202e40948120824b100457a4121824a04841ea81c9061a144c095c5df215104960018443024904a680880c7006a000c23a8a1f088602e4093801d0252177c84e41278006426c72c81f90312006c1dd8ed70e2610ec8d88bbd095212dc7a740b9a0ee000c221907f07aa07e400e90790802467c08f8768806b031c80880b9212e00d483d405b87aa016c21e82fb19f619cc9804035824e428c01a8a89216100d62a387ed006a10f41bb8a7c824f000c199923b21622dbc0fc8e5503922d2c8f087608173000c06390110886046405c81250222403c5448fae8223000c19b811108a613cc33085fc824b429c2a3840103f2047c391879b024709240dd4121a12a07e42008b4b0e46047e2a387b3172902e683b907f20f2) (ReplayFast.packedGroup 6 0x7e02d81bf003e3e7c05a854701be073e0c48163938e28a206fc047028e391205ac0fb209100f6145808f149500862a38bac803f00f472290410312016c03e800320aa058c824854706f6073438291850d864594162839d0042007c39e86c107f2037c10a89ad0169058e0c4805b0022152c0a082c91d7d00f682081cf00b606fc7cf803d039a058c75f41cd8a8e073402e403d80b606fc023803d2091058e08d816303b3064c0c1c047097e04e4083412b8a8e1e6c8c091650486060a088c5e30bbe4464088911680a7100409583ba800b152c0028052837f000c04141a58a96014a0b6c5df2285051e19880f481f70044172405f831614ec4d4405b80be016c79b808789ae3c5a03fcad70e06381a02fc05b0006191c02f81bf010d017e02d80030106017c03f80fb0252054426b8fa68253272482f40fb8bc60c3c82f84d71f41021e82a84d71f3901fe03f84d71f3501fe893818b02da0c3a02fc00300be043c071807f20c9017e19880e300be152400c808703921252043d12909ae3f9202fd12d09ae3fa202dc0871e6603ec0018083010e3cd40d2805f00b604a48b58c87012e119421e8a051e4504a60948f7e80b7177c2f1805b012e3c5a02dc3511f0a3e0c2a4805b1f020064103841903f21004468405f8006020c0d28a3b00be3dfc04b8f2280bf151c291875b0006020c0a385470f36017c7c280358a9200d202fc54700bd06960d285df039a3a7c75189751d2907360e38249048202420d2c5470a4601743ad8e9f028f282c8b540fb810e3ccc0018083010e03ec78b80971e6d03ee0018083010e3cd407d8e97038e0f5c0a3824d047e06e43548720828f33ec21e8c871e6d01763d185230d9a47a438591b100b903ee0018083010e3cd478e80fb0bc63c840a88f2881f73c8474a8151018a15147944087810e000c041814701f63e6404b904081f707dc00180830c8e073407181bf01f6417c8b580971fc611d47fd40fb81c6000c04180fb22d6025c4c840fb83ee3e7c0ec80fb034a1c9c126870b1afa1f8a0ecc0e320920ccc832906103a315f403641479f3a415404bc11b008613148b5820108f21fd2043c003010e051c04b81f71d8207360c5853b137d025e0fb809708d21c9c39086cb0e1646c48e4805d2085051e75e809720ad021e0018647010e3af40a381bf8a8e100c17381f7048e090c8c041478006020c0e680871d7a051c77e8efb22d625d423a83b71e023c0c13f8efe828f000c0418ebb1d7e45ac643897508ea0edc21e8ec51d860d1c0df408783ee000c0418647038e051c0db87230e4e1c8436791650d961c2c8d891c917c601740e8840319ee2ca41da808707b609c433641d1a08245ac81f84752089051e0e381d10a8e051a0e8c1c70006020c0e7916b12f2178c28941cf800641520e6cea7000607dc7ce84690e4e1c84365870b236247247cc805d838e0f5c5fc816700ba0d141a084d304a2093c3de848f0dea11120dac5e31fe906ae19583ed004e01d20d4c7e314460fb437841a5a3ca2d2a0d1c409076105d61bd821282af094479e41559e723cfc0e78f3c825747b4162410f8a960e44159844906d903a625487c081b327a41cf81ad225503562a48578817f09b458c4095831211ba001c003012a0ca4025900881670e6c5eb40a1870a082a04ad025000705540d18003098e2ce41f48b05062e0f3420783f70286410482483071c89000e0d184c7160a0c5c0aa83f7009202cc04a80bf0dc6000c78581751e19000e0d184c7160a0c5c04a8155009202cc05f86e30ba607940e6814f03562c142088b390326131c18b83cd009204ac03480030142027c04982372552041c134810f01d2017406c86c916f102fe77e88a32235025605981a3098e2c1418b8155081e10442c080bf012a064c1cd873702563afa04ac5471dfa071c04a8243048e0cf205fc3351e0a071c28985e302ad02ce19c81a3098e2c1459c8317079a055420783f700920cd406a80bf060e03d470880b31d0902fe7828985017d068e0aa8a0f202505560d183c91e6e068c8098b410b020cd40aa81a50a8e41840e4814682ab2c1420684c702aa3e7a0d2d12903920eb4893814700da151489641a383462c14263831703523cdc2a38b05098e0c5c0d28ebe8353068c2638b05062e3cdc58284c7062e3afc2c08335012e41241e1905e8347068c2a38f2d1d6e06960e3814683473cb475b80970262403c2a59014832b06240c8c541233505ee2a6813081fb03f4158417583f22cca0b1c3a101ce05ea072c0450b0208bc07283ca82bb177c7c1415780da41920a1c335025d04ae42d8189029e38ca093c4650a8e102c56991de824707245db41159efe2c9474f40fd93fe055a07dc1f7169503e607c830507d20f6411087d681f30c148f3823507b103d6006800a81df07e45d240ed8826136206aca2707e9034e260843b0872126c2c083e70746064a063c00f0051030e2608692817f071c07d8166812f071c1d64083a02600760618097003a1794849401d8186025c063801d010615340d19011040a02fc09483bf0bca428204bd011003a020c2a680bf012e422407c8114812f02fc51d90088107404400e80c3017e034c04b80ed212604540418e4f0a6603540ec8f4481db178c2f290c8812f40642f1901901a602fc00e8533012d034e05f80c30136)) (q (ReplayFast.packedGroup 6 0x1642f180b7008e052c7c2854d1b5e09f47c0414b8492091c08940b7800a0ccc85a854d1b5e09f485840598a760f5c0078015000a2dcc3d187992386057c5ce86cd23f24684275854d06820d148c183810706134c25887870f0626dc0fc91df037a07040b780b7030a01640be8de90295068e1998005001e002c03c8ed31e16011c74f80e31e2215346d7810f1e1905de002800f0666028c809405d800a05240aa81a3036607941eb81f100ba43b487382a703d20fdc0fc8aa480bb003c002805d16162c042a6839901aa0614164405d87ae2dcc02e84690a6605dc16441f1800a228c87685e5021907960028ebe839b179451d41b3803e06c600290248347003c19980a3010505e6002901282d715f486f415f87ae148c5ce870b07ee30f42b44155800a40ca0a8c1c70371052600290408233068c8d880be822f177c5839107003e43aa087c3d50b8a0792017c5e3223d0016017801113e2001207fc5dd032102361c78aea800b05440aa808d0a8207e4002869920e50016002802e811b05540a8802f0022178c139854501fe043c023833303f2046405187e922ee45fc046410f82a2055407f827b022e09cc80d82a70d222dd207fc02f002203fc0af901102be043c80683b7005e178c008833303f2405c1ea814916e626ac75b415f805e00440b5854b08e22c3a0aac02f002203fc8054151805e004407f9019201609cc2f181472029023681584691d9100be046802f1e590236046802f20360554805402f805e104c34e40ed839a03a2046c0ed005f02340178f3481df1314513408d81de054404681558bca15040434151805e0d4407780e312f245ac80840ef805e40c2039c57f00e502ae261804b07f90236017905c810f0a9c4c0407188a62892017c0ab01de15340468333010e3ccc0178daf00e100be0558f410bca00bc086c2a702f103be077802f0156150479f85e302a23cec08680d71e2d0436055802f0a823cfc13985e302a23cec1db8f3902aa11943d191f91e2e274c21d843709ae385c254843d1e66003c08641518156148c38591b11e2e340426b8f3281df03bc05581b0823345a455740ef815600bc2a0808d02be03ba043c0ab010d03be79f8f4104e60c94153873104960cf412681bd02e502fe3898727037d02ae05f8119005e02ac077808d02a2035c7d34151932e04fa08cc02f011a178c09f40ef815604640778977203103be017815109ae15040774151805e04640a89044823302ac01781b3077e178c08c8f9912ea40320d9c02f0a8a09cc4cb84ac82a3265c08c40ab815602fe2a68475005e1f0425484b70ed2459405f862e827f15048c141198a821e648bb879b23421dac8b28d0117c641b2074c171182e05ca06fc25502e1023601780df003e3cbc01780df075603a40a8808c81d300bc06f801f01c640a2038ca1300e1037e0f880df027e11d449c8f1681bf07c409f802f023211d449c80df036603a42f2902a81bf037c7d041f1815604fc0d8c02f1e2e3d0479f893904e60bc20b2c5e30bca3e42055c0ab0421055e0eb896c827f082c09f802f03e206c40178f390efa3cbc0c591e902ae0592105c13f005e057c105815f041d082e7978a3b1e7104fe09f802f08ea287c0f881b11e5e065470b41f1840a082a09fc15f005e084479f8f3d1e5e3d041398251027e085c23281f0842300bc107c5410f461acc2568243240d082e2a080e9881203a2102c5e50bbe41c2074c0e9233107c650f8e16836317942ef8f8e82d714542358362821b04348cc40ef9f4e3c5c7d185e307f502ae2f185e520e5018e15381c7067900be031802f02a2402a017c063005e3e5c81d903520162e0c26b8097190e40b475c843d07ae06c2031c02f0756018c055854d08ea1f0421b84a91f2e10f44be816b1f2e40b40f891a5234e3ae41e689cf206d018e07780ab08ea27c421b800f1f2e10f42288939205a407471e80632071080626b8f9683ff178c2ef8f8c83f7178c2ef910e805f0ccc0fd802f08ea01b43e08437095210f48d390370afa40f479882a7143900be0fd833901560edc5c1802e83f73e5c8168391042101e6199800f00f2002a01cc53f007102560ad809483d7010c5e8414d894205320f2c541043507662be8bb2839b0b541aa401f82b6007a0dfc54116c5051e29d8bd482230a9c0e3860c81df40d408c80aba07a3cc4055903a805f3cc4816903b005e40da055c409015502d600f902480b70eec3d689c080570964015401f81de06fc02d80df003e417c4ba81590a8241a405a8e4681df037c00f8fa081bf14ec0c58162815f056404140a7808e051a032cd830ae9007e0df805b0006007c8b58c8708ca10f424d80a702b225ec4ba80df00ca07ac4bd81591c7e0734643815922d6126c705811b03b10196643916b093611c44ba897b02b2390481f81890c8e413c6948d2500ca41340b18533015d037e238846501be151c7218a49022203ba06fd12304a2037a053c1bf003e45ac23284c500b6011c00180a7021e051c3d081e51f3638940f5c18903f2100412941e5804238c47f680b58bbe03ba053c1bf003e016c0018f9d014e02d47cc916b08ca321c21e8a491c4902d619b812f1f32073475340a780b6007c05a81bf1f361dfc0a88fa70f16151405340b5816a3e6a0d2c1c707ae33ea06fce43042e25e205ac3990349) (q (ReplayFast.packedGroup 6 0x20c3d191e90ec203847444083960e04d4585402b8a8209fc015807f0116116c3f083cd019e07243cc87a306be472435986730106452c07991368117072458387992392022c02fc05f02d208e40e0408ba29628448a3408382d20934300407fa28a07348a8402b805609fc03f80830a8e44a48978a1101b1020e830807f073e06b45838a4f079a09fc19887990f5e01640068153013501fe015827f00fe15142a39129010604d489640838106062419f82a7225d020e73c8a111cf501fe13f807f026a1f841e68b0b0106453c04c8e8281072c2c3d186b30f3247240e487611d1203cc73e407f84fe41845838799239207243b08e8514223a2202cc123086a07f2015c02b027a027413f80590a82020c0d6839306ee05ac2f2807e810709fc04e802b00b204f412980fa80b30fa43f0813d018e150404a81e922a203fc8a6402b816e027413f802b02be094c04a808a8057027413f8197005614ec02c9136805704540158082822b02dc08a419780b244e208ac331032e07a207dc11503e2062c52980fa83e3451c2ee914a822b1e645db91c9022901fe03f81f115ae1c0c75041f1976e0c3c0f8407f8f3247240e481230ec201fa0f4c09507c22c4c07dcf830bba3e1a04ec39101f603f404e8a1b175d03ee1c881ad13d203ec0fb81e9013507de1f98c44810b04a4042833103ee15fc1f382f3079e15ac52041f7a09206ae82a81198a8e02fc200875b23622aaa039c119025201cc0d54119825231141e680fb1e6e046482a4197802207da09fc01102a502ce09f9025025216141438197045603ec5839067051e1e8c80986b301660a3475f422b8b0a0a1c0cb8f871f062b2c2ee917722fe0a3474f80b31e9503a60b9817101d208ac085428d854e2caa0cbc197051a0a3e2a39048851b404c8338b071e6e415483182a7008e19d4185879d22ee1ebc254917f169e06e475f81bd02361fd40b9810705962fda144c2a71315065e09481971e6d04fe09f827e850f116c3f0825f08be180209fc081160e04fa142c1bd030a294a0d5c54b072204020abc33102ad02ee00680ba82bf00140af416d8bc605b2000c00103550a0e0018fbe833f003457c40df833e037a110c4cd00ce1322015c3330056028a0abc0a306560fb408d804300ea055c2c841e98236086c0f48220850301a4497819284ff000c13ed025000a408213cc02b017109de27f8144815f1d4c3ae80ae84e31794789426d8bbe3c3a019c6d1006509ae2ef911c84cf150c3d142618bc6419212ac5e5227d094e0e4853683d30fb41958043066207a408d80a3043625b403a424f80960d72121c5e51f51090629f83d081f3149407c423b8bc63e1211bcad517821f8a015c45b035a1f8c0158ad4846b113c8f3422989861a742028694844307ac03bc1e3159a01da10dc323131248d210cc111209d085e3f184a3144508562638b05020e14144ca41258a7e0492109c4010ac508462618225041f11cc0c9420b86f645ac6438465087a281a104d2c10a3d02f605e8adc840709645d341fd839216520fbc153010507c60e38f1483d30fb43f041c183920cf20afc15f227d05ae0b5914a80df14fc03741b3855e0b2c03b40bb81762b9a0b5ce890d5e4542067c5e520cd02be1bc834317cd018628a84c880730dec1ac401d97c625440674003838202bc0d9902500063cbc00e80392011007629f801d0876119403087eb05461d64338918702d5070605781b3204a3cbc81585e5040500e60fe8647080245ac232806114020d9c4dc803905d20f4c3ac866d15fd00761d584c5003902be0d99025000607041d580ae8383407c71d81758a7e05d20d9d023204a0704804804b0652130c8158f2f054e06cc21d41c1a0120124812833701ea07020f2c4c3087210ec24d84810a021e520e0d025141e07040f29025098601240e0853f0bca10ec21c849b087a08bc3e683c483cb130c732837b0a7e10ec21c8465087a4b920e0c003203d06ce2328060825b0e9408040878b222dfc3fa407b871a12042818106806745fc3b5812c8007000c81280f71f29000e811800309ae4092001cfab000607047e04003a03a021c001807b009601241048f428007021c0fc80030a7e00cc0d985df03ca43cc3d186b3135642140598ee883cb07e429f86988367135c8754087800614fc7e4803f83f21a62019cf950a7e021c86a803321a601ec02482091ea500ce2ef9177151e43442e281b31ea600cc86b89a5219d00ce02485df054e1e7433a84a9007e0f341e284110065021e001902b1f2a14fc26b907b204e012c2f283310322021c0c78e3b01ea3cba0e0c4c30f4102ce05880b30382064c2088a4c819f102c06741c180960fa408d83268367102c39241b187ee1a5202bc00100ad068e002906482ff1794744415f80b206c20a4cc0d0209016602c8155031215040b14059875601640a4412d896e10240fe812d143105260028e44816f016403cc00520a9016602c89e900bb00140944059800a05240aa800f0666017403c800b02ee02dc0af905f06660014007800b0a7601642f2817f0296011c7c34059821a01620afced31e163c4c023853b01123a7a05bc333000a003c0058079034602dc85780471efe057c0bec5210295057e0fb83d7000a0ccc0718b73229226ac2a68daf228902de1eb864706660014007800b0a76) (ReplayFast.packedGroup 6 0x1f47cc4045808a0fa45eb82c706ee025c0d8835680fb479c224822f07161a52027c541014e01e403e804f016501f600285df019e413a027c0b7009e01ce19b812e80e30de42008072809f02dc015804f00e202b449b81dd0afa00dc277829b189e09942b682d70b4901c6002802b00fa3e6c01580711c4a00e47cc40718056177c0458fff00e23f72045c5df1d22022c73a407d800a03e2027c0b7009e00ac49b8185017a0642027c005016e00ac06980bd00fa389402790011fd62a447ef404f805602f43d191f9000a1e7c3f38e25009e0a9c34c833d0cb607bc0fa81bd1f3605cc2a980d904ca0adc16a82cb05ae1f645228fa3152219d47ee407d805602f4027879f0e5e1f9c7d482a70d3201f419e865b03de07d40de841b02e605bc2a9824d09de099412581af056e0b5433f80f101c209bc3ec40e19396199452140d3805602f43d191f90446389205ec5df0bca401205bc541001d00de2be86aa805f061c017400d834202ec0068036805f00bc2e3893702822ea204bc3bd069649a48e0408d8a76151c7f1408b87aa0382024c12f1e6d010602081d3017a0582007c049001e022c05b80050bc600ac04b80050bca178c8ab854d02962dec5878f868117003c06980790056022c04640d3809201e4007802b02963e6c067901102b23c7a01bc1a10f222e8428d80370dba0a7407540c3834201943c840a780563e72007c0950092003c05380b3a306019e0158f16801f012405980b7001e019c0bc40b380563e64061802b010e02cc7cf802b019e3e7426c82db08ca1cac7d940b38092030c0438791037a02cc01580cf1f3a053c26c82db024e3c62061c02b021a3ea2059c02b010300cc7f04049816601242ef802b1f3e0efc7d240498126012407980810056028407d80e90186460c79040c381a6030a074c0fb009200ac5078f9e8163460c78e4049809203ea035c04b01d1012601580811f3201240359183016103a626180e903ce304420d810a81633a5479582891e4901ae1f382f3049e01ac1bb8f191f6206f40814049809202c47d48ea705123e8a07dc08100563e6407cc02b1f3604647ce40f3816600ac1df8f9e81b309bc0c6873c8167020405040b18afe0f9c16340a180563e6204bc17b1fe9024e0028078810302040158087000a3e7a043c02b1f350206043808100f2024c105809580563e4a049c081011b00ac121408b85b63e4a040c081010f00ac7124081807201e203fc1f922f901e60158f9e806f05bc28d86dd006d00ae2a0802a80e30f5428b874b0e9a46143b5839d18820eca015c07900e200ac10285bc80fb09cc4d48b99067901b619b806c80f300ac03c80f3160d01e6086802b20cd015e08d804317d61fd2015c09b005601c402b832d089a283c04b8521029607fa02bc02b00e2026c015800500ae05b4067821c80af00ac04d80570bbe0014827405780560cdc03c857d00da004404d85df00ae177c0679141012a02ba03cc02b0136177c002904f00f20044015809b0bbe015c19b80cf00fe39fc097807d1ef501fe105901080f30044015809b0bbe015c00280791e0e44cc89181f901b101e6015809b0bbe033c82c4057800a444c0679116805700ac04d852100ae260c5e9825f00fe02840588079047501fe01583350115015e04d802b0b020cd404089d0805f01fc0148cf50126171a015c057005e026c01585210bbe052c0ae80b3216500be02b802e806b091c046402f805e004404d826b0bbe44ec8a38379017e10044c3402f8136274401785df227600d407084010e461da41e683b5216612a404340f38a4207e45b2402f805e015e5e98185130606f4523402f805e026c2ef89c9228d00be0088351005e015c130809a805f026c0088351005e177c136913b07ae038608480be805f00bc135805784be2e9c02b40978982083a03ec07d012e404206cc1e11355033e05f875b236207ca059c333027d02c612f8ba6814305c414281728027004c014409da0d6392c050906c80ff33d42e487aa80f3180c2ff845901ca2eea02bcbd30342097c2a4860308b204b2019c1f90255004626b80108057177c895401180fe00ac1988011016100ae094807f005600cc2c080fc806701fc1c8854b013a15e40c2805703460604388901300f200cc79b40b182a6404a04ec07f0a9a0b6423b862680ff01fc824409b8a8216f204cc2ab04d207540cd40958d6647e40df407f8056007c812802b00fe404c0d58b0508220a04094408b8b020206036812880ff00ac00f827f0102022c0ae802b2026007c13f80810116007c13f85470bbe02fc20583510eb646c41ab8d4306ee44ec179807e811700ac00f827f1e6e151c8c1407f80fe10745824085846606ba041c0f9026101fe25d869280e70d5c3ad80be80bf07541b5402b89ae00aa02cc5450a8e4492015c02b00b201cc0424059825209fc015808300b2020c4f181951c89016608682271e2500ae015815b01664182015c54104fe016403f8059005609fc0e4808b00be2c1c58081ad012a1f8202fc12300be053c7bf405f8f4647a40e4805e812b0ddc1e6818b0b25022e0e4809516262c1c58081ad0fc20ddc1e6859280b3022c1cf81ad005602c402c827f22a245340888f0c81170164041827f032a3a0a02cc083005609fc3cc87af01160e7c52781ad079a053c02c408b8392)))) (q (q (ReplayFast.packedGroup 6 0x2b5451184592479000608d804300ca00b416682af042a00041e680650106046c021802d059a0abc0288f31054606f4818805d02ae09e403b8177003a48ca02ec11b0086019403981bd005a0a8c16682af00a200041e690310d8e12a44ca851507de075c513845d0641000603280730106046c021802d059a0abc0288f3104fe06f403a805d064e2ce40f1816102ee004c05180232062000456a8a23049a096422e8515132a12a40b3870923620ed420190fc80d301cc264805680cb019414582a300d209340de8091010d01ae00f808680cb04e40c9806b00f6020c01d8069163e0b4c126811b0086019455b8237094201f403a808f01460214043c0730106409203ec141037a167c2bd807c810b007c52a407d810601cc08b802f00f90196041811b00ee2b3413c806480f70214014406b827201cc041806905a600ec08d804300ae1324014808f013e01d467a834d032601dc22c85fc80d300ec041811b042e01a491a83230636078c10182af00f60a2a034c03b010601cc08d807703be06a43f1811b008601d403580b900d2023c0c182af051501ae3f1807300d5021604f8b0481070034040c073206501f63d191e902ce409203dc139032501e62ef8a7e80ef086c03b4073808601cc22680050236064c25c847300f610ea017c541005d01ce3f18ad5053a047c08d804300e6019c08382c1086d01ce039811b01b501ce64387e305a6015c25c8ad501ce064a038c7e300d71bc451140678236010c525800b011e2acc9178315166101961f7805d8236010c03a822d0b21002e0218a4b0046002a02dc1c90c3500ee009812e8017004c005402d821609dc082401380260034016401d8816102487d401394aa00260098313003a016c0288067052a0a6401d8009066e0cd42688a231f3d0026028833700120304809403b8a4e00ea02dc52700b618a200ec06b0a8a0cdc812801f0bc600d48334013803a0cdc02e806516160ccc8248a630025007602e806500d60cdc19990491e6e0074833406b866e4192032c3370169017602e800900ce09d44fc811b00c9019e293862880cb0cdc7cf405d866e404a02dc299052e067a029c4c300960efc26b86e3045201aa028c00d003e09fa027c68903b6096c08e82de808b07543c840419fee0044890403f84f60c0a01ac7a304e60a9c3598731019626d2018c155205d00be29a853f21fd00ae0e38b708033011c07a40138a8e1e6c4d4918522ca06145948bc903da0ddc06e400f803e00340088282801b024c0158f9f001a00ac7cd801900ce02fc04a875b09863174028400d80f200c419c800f016e004c00c802b1f2600bc613800d072a130c21c844b025900c603c800f003202dc11a80a08027024c0098019066a00c42c0854f148100c601880130a8216f40a58164806300c40158fa0806302dc0a0802b1f3e006400980b7066a003c11a854f026200c40978019002602dc0178035013a09cc0a340358322063c71f403180562d5a009c019016e004c063802b00623fbc018802b003202dc0178013006a050c7f88fe11fb621ec4fb8f20806b00ac00c80b7001e072c0228080806300ac00c80b70a820f24018803f1ff900c600c80b707921504009803f003202dc007823500fa00bc01590011fd63f7c1bc803100b63cac0c280ba8027017405b8019002600ac00c80b7001e00d402780e500823fba027c02b006a07e47f18ffd0bca04aa01ac02b1f3e00ac0078019016e00d4712818f042200ac00c80b7005e3ebc7da89a700b501062608224806b2f5c22a83a68033029c01a80b70082013c199854b003224dc0c2802b000a014c7fb404f80ba01060078035016e00ac054804100ca013c3f68adf0da606d40198f9a80cb010401a80b703ba24dc007804f006e15b40ec404f805600d402080b703ba1e4449b81850152013c029c2a722c5013e7f58fdf00a638e2020c02b001e02dc01a80850082011404d404180560104046800f016e00d404280a9012e179401980b08083003c01580b7006a24dc056825704ba07740398c4f062a08c40209289079a00ac00780b7006a021405480970bca3e847cc8b091f3501162f28ff6806b029c0228093006a01940438083006a013c0388547001e309c01580b31522460c719808b1e4101c602785471a3a0282032c02b1f3600ac0678065036900d602e802b1f4600ac027808d006a3f6c7f080711fdd00d60278083005600d403980cf1fb23f8c0878f1c806b00ac04680cf1c5e3f647f183d50069025e015808d1fbe3fac0388ffc80cb025c0c280648107024c022804f0056020c7f080bd07ba04a401580b3024a38cc06181b5041902f60158eb0816700ac7ed4083809e020c0434035806a0822041c0b30056020c7cc40b380563a9a027c04f00f1020e1ea840101060d9a04bc549012e0ddc08040978a921b4c099862880cb01940b740858afa1a14056893703ba025c2d282570109025e2be8685126e07742d281990bad022e3c881dd0019020e8b9856280fb0674612404f877e003a022c02b1f45003e2a0800f008a00ac027821f23063c5c0a08f9a809f00ac0028f9a808b013c007804500f200ac03e9183007238940a78f1680fb0f2405e4045801e013c03e802b01061e6c8c280451f3101f6015807d0107177c05e80831fb901f6015918300fa3c6c1148f1880fb) (q (ReplayFast.packedGroup 5 0x76643803712ea10f429980792071004e0089031001e001c3238eeb1dde45ac01b84650a6609142ef895b00723cc40ac8e0e80233ae4818800f203a0044003801d21ee004c08b806e803b003c2be916b00da03bc23281fb0481004600380112072004c7e5897521ed004600780070bbe0944037801080271fb421e8213001d004657d87d4801f055487e800f219a001c87a82db098a00dc818853300223bb40098a272071004e2ef80c48023321c8b5849b098a001c0418a2708c5003e00390f521fa0b6c6439031087a003c0d28eed00023f32007c2511f9a035c81c4007801e001c008801f1f29003e819800509ae003c7cb4007800e135c005c00d1f2d001e094833103a2001c06f8099009e017c140813b097e4aa4103803e800f00347e740018002292c00e8023000e288c010800b05160294064801306260192009c0070002288c005811b004200740d9828a800f008c00e80011496015c0c984ff0516280c02a8315000e002c03280c8800f010c08d801d00ae00040118591032613fc145805513f20c540418a030596098c4308073079a2b5421e845b0c562c2c0038141007605340d380250af200bc00940258a66004e53f9040800f007403980011496008c2c8805710c2064c021811b09fe0a2c02a89f90106280c165826315aa18ac58584bd08b610f418a82a309520f340f581770026028c0138025000e00a42998a7f21ee21d488840298af200bc8e14023803a00042c880730a2a085c02b806107d200f4011828b005a2b5422c8029028900b6011828b00e600740008515042e015c0168220804700f4039801d0002145410b80570442292c0418a0305960154131831508b207ac0118ad4807b01cc00e80010a2a085c02b82210106016401e8ad514060b2c22c826280af00743fa82cb00ad016610b80d100e6020c0008515003a1644030822107d600f41658425046d00b614e8066804300045258a23042e002c0c9813901920c8c917401d80d60202000c001062200743fa82ab00ad00760418073005a13fc14582a300b201cc04181bd003a12a401684ff05160a8c02e83cd000201a4188831503c60fb425f851506261f8c511843d004205dc91740218d8e09540108a7f222901a6363903080bb000401684ff05160a8c28a80830086046c189807300ea0164511806500ba0c9a032c03b245d01660de824d03721c8495e9024800f40c402c800702263dda02ec0130046028a016c01d01060004188831503c601a4155857d051604dc0ab85cb00530c4c188808300e6098c038401d81060004188831503c60c4c08d804300521eac1f58cf5097a01d40e180230326) (ReplayFast.packedGroup 4 0x402c0198249048e01fa001c00500063e6c001827d09ae000c00080051d7640fc00387710ea604848238395098604c4279821920a5000e001901d1f2e008400387710ea6003c26b902d015e048481a90310a9204c481e853f0021003e5c182672075001e8f486b3095e08fc0a8400383f2000c0958249048e45f2001c00304fe001c00f8e2b08d21c848e484b320720efc27989751cce12a42618023171240c2003cf970002003c003897500b640e430581b6801f000481e82a703761c848e480152062130c75c84f3001d005681e82a703761c848e4833700323cc400b84a909e640e425980208007000c00a801b05b640c410081752059000e2a381cf0005006e80e802303761c848e48f97004212cc81c83bf09e640b4261801b2061008e153903d04920a9c0068005025639ec2158feb21ca00040c4802b1e11007e00f8e0e80433e5c0008eb8803f0004715401d8bc200d2004c00d0011004e006903080231794031400f896640e2003c051000e0b6c8194007a062001c0088a27001e40e42ef81c500023f3a008c001098a3f3a003cf97002240c40038f312066003c8b5803712ea119429990390bbe256a003c013002240c4003902d001e0f5c00e919f0ece47148d089c5220a007c0928e6a803f011c0268791008a02640de81370291))) (q (ReplayFast.packedGroup 3 0x240bf8e891caa1e8c71986b30002263c70840098016000c0028013001200540448048802b0044001906680270014006800b0006004400987530f46179413881c7047a058c0be8041057a06145748b0101aa053c1bb856904a9004e0068003000e3afa008c0510015003e0018f36801b09fc001800d206500162a081550009002e0019032800b14fc8248003800600340188003001a3e5c0078021000a004c06680f7207240b42ef806e800b00140058002800b003c16d800300a6130c0258005066e0004008857f03ca10e44fe80ed021626540838019026e06ca008c0ab001f000c006900a80070014001900f0006) (q (ReplayFast.packedGroup 1 0x1e8c0b180070312005400e8e8700763c42007c001000600440058005001e02240719156801300040018260800300340058005039e0044002800d0006) (ReplayFast.packedGroup 0 0x4800d000a002c0018001001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36662 : (runProg 6 (evenMask 217) (s36662,get4 s36662 0) p36662).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z766 := (m.upC 14 1 [12, 30, 46] (by decide))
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
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z909 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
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
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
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
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1264 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1273 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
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
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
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
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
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
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1800 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1832 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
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
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2227 := (m.upC 42 1 [40, 46, 58] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2317 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2514 := (m.upC 48 1 [50, 16] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2636 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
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
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2895 := (m.upC 56 0 [57, 58, 48] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2904 := (m.upC 56 0 [58, 60, 48] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2911 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3164 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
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
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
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
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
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
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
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
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4228 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4260 := (m.poolC true [19, 22] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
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
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4392 := (m.poolC true [22, 38] [32] 0 1 (by decide))
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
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
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 42] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 37, 42] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 37, 44] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 44, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 44, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 38, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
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
  have Z5755 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [37, 38, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [38, 42, 62] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [38, 44, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [38, 44, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [42, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [44, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5882 := (m.poolC false [6] [15, 63] 0 1 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5918 := (m.poolC false [34] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5934 := (m.poolC false [53] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5950 := (m.poolC false [60] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 12] [63] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 53] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6029 := (m.poolC false [5, 6] [15] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6040 := (m.poolC false [5, 10] [63] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 12] [15] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [63] 0 1 (by decide))
  have Z6061 := (m.poolC false [5, 33] [15] 0 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 36] [63] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 10] [63] 0 1 (by decide))
  have Z6109 := (m.poolC false [6, 12] [15] 0 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6129 := (m.poolC false [6, 33] [15] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6133 := (m.poolC false [6, 34] [15] 0 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 10] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6205 := (m.poolC false [9, 40] [15] 0 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6216 := (m.poolC false [9, 53] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6236 := (m.poolC false [10, 12] [63] 0 1 (by decide))
  have Z6237 := (m.poolC false [10, 17] [15] 0 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6241 := (m.poolC false [10, 18] [15] 0 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6243 := (m.poolC false [10, 18] [63] 0 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6253 := (m.poolC false [10, 33] [15] 0 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6256 := (m.poolC false [10, 33] [63] 0 1 (by decide))
  have Z6257 := (m.poolC false [10, 34] [15] 0 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6264 := (m.poolC false [10, 36] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6276 := (m.poolC false [10, 53] [63] 0 1 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6284 := (m.poolC false [10, 57] [63] 0 1 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6289 := (m.poolC false [10, 60] [15] 0 0 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6309 := (m.poolC false [12, 33] [15] 0 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6317 := (m.poolC false [12, 36] [15] 0 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6438 := (m.poolC false [18, 57] [15] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6612 := (m.poolC false [36, 53] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6636 := (m.poolC false [40, 53] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6647 := (m.poolC false [40, 58] [63] 0 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6662 := (m.poolC false [51, 57] [15] 1 0 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6666 := (m.poolC false [51, 58] [15] 1 0 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 9, 40] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 9, 57] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 10, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [6, 36, 57] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 10, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 10, 57] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 12, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 12, 57] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 34, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 36, 57] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 40, 53] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [9, 40, 57] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 53, 60] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [9, 57, 58] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 57, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h9 h21 h25 h50 h55 h66 h75 h83 h85 h89 h104 h110 h114 h119 h121 h124 h127
  have u9 := posOk (f:=f) (i:=9) ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mpr h9)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u121 := negOk (f:=f) (i:=121) (fun eq => h121 ((cell (p:=z) (x:=56) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u9 (R u1 Z5 1) 9)
  have u3 := (R u9 (R u1 Z9 1) 9)
  have u5 := (R u9 (R u1 Z12 1) 9)
  have u17 := (R u9 (R u1 Z15 1) 9)
  have u33 := (R u9 (R u1 Z16 1) 9)
  have u73 := (R u9 Z406 9)
  have u10 := (R u25 (R u9 (R u1 Z414 1) 9) 25)
  have u11 := (R u25 (R u9 (R u1 Z420 1) 9) 25)
  have u13 := (R u25 (R u9 (R u1 Z423 1) 9) 25)
  have u41 := (R u25 (R u9 (R u1 Z426 1) 9) 25)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u55 (R u49 (R u21 Z2694 21) 49) 55)
  have good : Claims4 f s36662 := ⟨⟨⟨⟨⟨⟨(R u65 Z24 65),Z3982,(R Z7286 u10 10),(R u65 Z24 65)⟩,⟨(R u55 Z1168 55),Z4971,(R u55 Z1168 55),(R u55 Z1168 55)⟩,⟨(R u55 Z1989 55),(R Z5813 u127 127),(R u55 Z1989 55),(R u55 Z1989 55)⟩,⟨(R (R Z2995 u121 121) u124 124),Z6704,(R (R Z2995 u121 121) u124 124),(R (R Z2995 u121 121) u124 124)⟩⟩,⟨⟨Z309,Z4226,(R Z7408 u13 13),Z309⟩,⟨Z1413,Z5258,Z1413,Z1413⟩,⟨(R Z2240 u75 75),Z6028,(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨Z3182,(R Z6863 u41 41),Z3182,Z3182⟩⟩,⟨⟨Z660,(R Z4502 u124 124),(R Z7602 u83 83),Z660⟩,⟨(R u96 Z1606 96),(R Z5487 u127 127),(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u112 Z2432 112),(R (R Z6208 u10 10) u41 41),(R u112 Z2432 112),(R u112 Z2432 112)⟩,⟨Z3467,Z6998,Z3467,Z3467⟩⟩,⟨⟨(R (R Z960 u3 3) u17 17),Z4762,(R (R Z960 u3 3) u17 17),(R (R Z960 u3 3) u17 17)⟩,⟨Z1830,(R Z5686 u127 127),Z1830,Z1830⟩,⟨(R u113 Z2724 113),Z6384,(R u113 Z2724 113),(R u113 Z2724 113)⟩,⟨Z3719,(R Z7153 u41 41),Z3719,Z3719⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z4056,(R (R Z7311 u11 11) u75 75),(R (R Z165 u2 2) u3 3)⟩,⟨(R u32 Z1221 32),(R Z5056 u127 127),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u48 Z2035 48),(R Z5849 u127 127),(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3021,Z6745,Z3021,Z3021⟩⟩,⟨⟨Z345,Z4290,(R Z7452 u13 13),Z345⟩,⟨(R Z1463 u124 124),Z5336,(R Z1463 u124 124),(R Z1463 u124 124)⟩,⟨(R u112 Z2279 112),Z6064,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z6896,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z714,Z4566,(R Z7753 u41 41),Z714⟩,⟨(R u96 Z1651 96),Z5534,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u49 Z2496 49),(R (R Z6254 u11 11) u75 75),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3517,(R (R Z7046 u10 10) u41 41),Z3517,Z3517⟩⟩,⟨⟨Z1031,(R Z4812 u127 127),Z1031,Z1031⟩,⟨Z1864,Z5728,Z1864,Z1864⟩,⟨Z2780,(R Z6438 u83 83),Z2780,Z2780⟩,⟨Z3773,(R (R (R Z7182 u10 10) u11 11) u75 75),Z3773,Z3773⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4102,(R (R (R Z7355 u11 11) u41 41) u75 75),(R u65 Z221 65)⟩,⟨(R u25 (R u9 Z1264 9) 25),(R Z5137 u127 127),(R u25 (R u9 Z1264 9) 25),(R u25 (R u9 Z1264 9) 25)⟩,⟨Z2153,(R Z5871 u127 127),Z2153,Z2153⟩,⟨Z3075,(R (R Z6770 u11 11) u75 75),Z3075,Z3075⟩⟩,⟨⟨Z391,Z4362,(R Z7480 u13 13),Z391⟩,⟨(R u32 Z1531 32),Z5380,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2338,(R Z6112 u13 13),Z2338,Z2338⟩,⟨Z3351,(R (R Z6926 u11 11) u75 75),Z3351,Z3351⟩⟩,⟨⟨(R Z773 u75 75),(R Z4646 u127 127),Z7805,(R Z773 u75 75)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),Z5561,(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u55 (R u49 Z2588 49) 55),(R (R Z6286 u11 11) u75 75),(R u55 (R u49 Z2588 49) 55),(R u55 (R u49 Z2588 49) 55)⟩,⟨Z3617,(R (R Z7067 u11 11) u75 75),Z3617,Z3617⟩⟩,⟨⟨(R u21 Z1098 21),(R Z4900 u127 127),(R u21 Z1098 21),(R u21 Z1098 21)⟩,⟨Z1907,Z5757,Z1907,Z1907⟩,⟨(R u55 (R Z2813 u53 53) 55),Z6569,(R u55 (R Z2813 u53 53) 55),(R u55 (R Z2813 u53 53) 55)⟩,⟨Z3829,(R (R Z7208 u10 10) u41 41),Z3829,Z3829⟩⟩⟩,⟨⟨⟨Z276,(R Z4186 u127 127),(R (R (R Z7378 u11 11) u41 41) u75 75),Z276⟩,⟨(R Z1354 u89 89),(R Z5189 u127 127),(R Z1354 u89 89),(R Z1354 u89 89)⟩,⟨(R Z2185 u110 110),(R (R Z5966 u11 11) u75 75),(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨Z3139,(R Z6799 u41 41),Z3139,Z3139⟩⟩,⟨⟨(R Z590 u11 11),Z4430,(R Z7532 u41 41),(R Z590 u11 11)⟩,⟨Z1572,Z5422,Z1572,Z1572⟩,⟨(R u48 Z2362 48),Z6146,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3433,Z6951,Z3433,Z3433⟩⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R (R Z4726 u124 124) u127 127),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1798,(R Z5597 u127 127),Z1798,Z1798⟩,⟨Z2648,(R Z6332 u13 13),Z2648,Z2648⟩,⟨Z3656,(R Z7097 u83 83),Z3656,Z3656⟩⟩,⟨⟨(R Z1142 u85 85),Z4927,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1945,(R Z5786 u124 124),Z1945,Z1945⟩,⟨(R u49 Z2904 49),Z6628,(R u49 Z2904 49),(R u49 Z2904 49)⟩,⟨Z3866,(R (R Z7258 u10 10) u41 41),Z3866,Z3866⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3994,(R (R (R Z7293 u11 11) u13 13) u75 75),(R u65 Z30 65)⟩,⟨(R (R Z1198 u85 85) u119 119),(R Z5001 u127 127),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u55 Z1993 55),(R Z5827 u127 127),(R u55 Z1993 55),(R u55 Z1993 55)⟩,⟨Z2999,(R Z6714 u10 10),Z2999,Z2999⟩⟩,⟨⟨Z328,Z4246,(R (R Z7414 u13 13) u83 83),Z328⟩,⟨(R u32 Z1420 32),Z5269,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u48 Z2247 48),(R Z6036 u10 10),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨Z3193,(R Z6868 u41 41),Z3193,Z3193⟩⟩,⟨⟨(R Z667 u73 73),Z4514,(R (R Z7616 u41 41) u83 83),(R Z667 u73 73)⟩,⟨(R u32 Z1636 32),(R Z5502 u127 127),(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R u48 Z2462 48),(R Z6224 u10 10),(R u48 Z2462 48),(R u48 Z2462 48)⟩,⟨Z3495,Z7008,Z3495,Z3495⟩⟩,⟨⟨Z992,Z4770,Z992,Z992⟩,⟨Z1840,Z5698,Z1840,Z1840⟩,⟨Z2749,(R Z6409 u83 83),Z2749,Z2749⟩,⟨Z3756,Z7158,Z3756,Z3756⟩⟩⟩,⟨⟨⟨Z175,Z4064,(R (R Z7318 u11 11) u75 75),Z175⟩,⟨(R u96 Z1236 96),Z5063,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2044 48),(R Z5859 u127 127),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R (R (R Z3047 u121 121) u124 124) u127 127),(R Z6750 u10 10),(R (R (R Z3047 u121 121) u124 124) u127 127),(R (R (R Z3047 u121 121) u124 124) u127 127)⟩⟩,⟨⟨Z349,Z4306,(R Z7458 u13 13),Z349⟩,⟨Z1502,Z5359,Z1502,Z1502⟩,⟨Z2295,(R Z6074 u41 41),Z2295,Z2295⟩,⟨(R u112 (R u96 Z3310 96) 112),(R (R Z6902 u10 10) u13 13),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨(R Z721 u110 110),(R Z4586 u127 127),(R Z7777 u41 41),(R Z721 u110 110)⟩,⟨(R u96 Z1655 96),Z5540,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2514 113),(R (R Z6259 u11 11) u75 75),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3525,(R Z7051 u10 10),Z3525,Z3525⟩⟩,⟨⟨(R Z1037 u83 83),Z4822,(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R Z1870 u104 104),Z5739,(R Z1870 u104 104),(R Z1870 u104 104)⟩,⟨(R Z2785 u114 114),(R Z6448 u83 83),(R Z2785 u114 114),(R Z2785 u114 114)⟩,⟨Z3795,(R (R (R Z7187 u10 10) u11 11) u75 75),Z3795,Z3795⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4118 u127 127),(R (R (R Z7363 u11 11) u41 41) u75 75),(R u65 Z233 65)⟩,⟨(R u25 (R u9 Z1273 9) 25),(R Z5156 u127 127),(R u25 (R u9 Z1273 9) 25),(R u25 (R u9 Z1273 9) 25)⟩,⟨Z2164,Z5918,Z2164,Z2164⟩,⟨Z3106,(R (R Z6776 u11 11) u75 75),Z3106,Z3106⟩⟩,⟨⟨(R Z404 u104 104),Z4378,(R Z7488 u13 13),(R Z404 u104 104)⟩,⟨(R u32 Z1535 32),(R Z5394 u124 124),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R Z2342 u110 110),(R Z6118 u83 83),(R Z2342 u110 110),(R Z2342 u110 110)⟩,⟨Z3375,(R (R Z6931 u11 11) u75 75),Z3375,Z3375⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4674,(R Z7821 u41 41),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1759 u114 114),(R Z5565 u127 127),(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u113 Z2603 113),(R Z6293 u13 13),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3632,(R Z7073 u13 13),Z3632,Z3632⟩⟩,⟨⟨(R u21 Z1102 21),Z4907,(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1922,Z5764,Z1922,Z1922⟩,⟨(R u55 Z2846 55),Z6578,(R u55 Z2846 55),(R u55 Z2846 55)⟩,⟨Z3842,(R Z7214 u10 10),Z3842,Z3842⟩⟩⟩,⟨⟨⟨Z283,Z4196,(R (R Z7385 u11 11) u75 75),Z283⟩,⟨(R Z1358 u89 89),Z5198,(R Z1358 u89 89),(R Z1358 u89 89)⟩,⟨(R Z2214 u11 11),Z5992,(R Z2214 u11 11),(R Z2214 u11 11)⟩,⟨(R (R Z3153 u121 121) u127 127),(R Z6809 u83 83),(R (R Z3153 u121 121) u127 127),(R (R Z3153 u121 121) u127 127)⟩⟩,⟨⟨Z607,Z4446,(R Z7547 u41 41),Z607⟩,⟨(R u32 Z1576 32),(R Z5430 u127 127),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2402 48),Z6164,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3439,Z6958,Z3439,Z3439⟩⟩,⟨⟨(R (R Z909 u2 2) u50 50),Z4733,(R (R Z909 u2 2) u50 50),(R (R Z909 u2 2) u50 50)⟩,⟨Z1808,(R Z5631 u127 127),Z1808,Z1808⟩,⟨(R Z2652 u50 50),(R Z6344 u13 13),(R Z2652 u50 50),(R Z2652 u50 50)⟩,⟨Z3663,(R Z7101 u83 83),Z3663,Z3663⟩⟩,⟨⟨(R Z1146 u85 85),Z4941,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1957,Z5794,Z1957,Z1957⟩,⟨Z2947,(R Z6647 u41 41),Z2947,Z2947⟩,⟨Z3874,(R Z7263 u10 10),Z3874,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z127 65),Z4010,(R (R (R Z7299 u11 11) u13 13) u75 75),(R u65 Z127 65)⟩,⟨(R u32 Z1203 32),(R Z5020 u127 127),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z2018,Z5833,Z2018,Z2018⟩,⟨Z3006,(R Z6724 u41 41),Z3006,Z3006⟩⟩,⟨⟨Z332,Z4260,(R (R Z7421 u13 13) u83 83),Z332⟩,⟨(R u32 Z1431 32),(R Z5307 u124 124),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R u48 Z2254 48),(R Z6044 u13 13),(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨(R u55 Z3222 55),Z6875,(R u55 Z3222 55),(R u55 Z3222 55)⟩⟩,⟨⟨(R (R Z692 u10 10) u13 13),Z4534,(R Z7734 u41 41),(R (R Z692 u10 10) u13 13)⟩,⟨(R u96 Z1643 96),(R Z5520 u127 127),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2469 48),(R (R (R Z6236 u11 11) u13 13) u75 75),(R u48 Z2469 48),(R u48 Z2469 48)⟩,⟨Z3501,(R Z7020 u41 41),Z3501,Z3501⟩⟩,⟨⟨Z1005,Z4775,Z1005,Z1005⟩,⟨Z1847,(R (R Z5706 u124 124) u127 127),Z1847,Z1847⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z6416 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,⟨Z3761,Z7172,Z3761,Z3761⟩⟩⟩,⟨⟨⟨Z185,Z4072,(R (R (R Z7324 u11 11) u75 75) u83 83),Z185⟩,⟨(R u96 Z1244 96),(R Z5070 u124 124),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2050 48),(R Z5863 u124 124),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3054,(R Z6756 u10 10),Z3054,Z3054⟩⟩,⟨⟨Z353,Z4322,(R (R Z7469 u13 13) u41 41),Z353⟩,⟨(R Z1516 u85 85),Z5371,(R Z1516 u85 85),(R Z1516 u85 85)⟩,⟨(R (R Z2318 u13 13) u41 41),Z6092,(R (R Z2318 u13 13) u41 41),(R (R Z2318 u13 13) u41 41)⟩,⟨Z3326,(R (R Z6910 u10 10) u41 41),Z3326,Z3326⟩⟩,⟨⟨(R (R Z747 u11 11) u13 13),Z4606,Z7782,(R (R Z747 u11 11) u13 13)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z5548 u124 124),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R Z6266 u11 11) u41 41) u75 75),(R (R (R u113 Z2521 113) u114 114) u121 121),(R (R (R u113 Z2521 113) u114 114) u121 121)⟩,⟨Z3561,(R (R (R Z7055 u11 11) u75 75) u83 83),Z3561,Z3561⟩⟩,⟨⟨Z1041,Z4857,Z1041,Z1041⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),(R Z5746 u127 127),(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨(R u55 Z2794 55),(R Z6542 u41 41),(R u55 Z2794 55),(R u55 Z2794 55)⟩,⟨Z3813,(R (R Z7193 u10 10) u13 13),Z3813,Z3813⟩⟩⟩,⟨⟨⟨Z261,Z4130,(R (R Z7368 u11 11) u75 75),Z261⟩,⟨(R u25 Z1316 25),(R Z5171 u127 127),(R u25 Z1316 25),(R u25 Z1316 25)⟩,⟨Z2171,Z5942,Z2171,Z2171⟩,⟨Z3115,(R Z6783 u13 13),Z3115,Z3115⟩⟩,⟨⟨Z501,Z4392,(R Z7495 u83 83),Z501⟩,⟨(R u96 Z1549 96),Z5410,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R Z2346 u110 110),Z6132,(R Z2346 u110 110),(R Z2346 u110 110)⟩,⟨Z3385,(R Z6937 u13 13),Z3385,Z3385⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z4706 u127 127),(R Z7826 u41 41),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1765,Z5577,Z1765,Z1765⟩,⟨Z2628,(R Z6310 u13 13),Z2628,Z2628⟩,⟨Z3639,(R Z7080 u13 13),Z3639,Z3639⟩⟩,⟨⟨Z1121,Z4915,Z1121,Z1121⟩,⟨Z1927,(R Z5776 u124 124),Z1927,Z1927⟩,⟨Z2879,Z6596,Z2879,Z2879⟩,⟨Z3854,(R (R Z7221 u10 10) u83 83),Z3854,Z3854⟩⟩⟩,⟨⟨⟨Z293,Z4204,(R (R Z7396 u11 11) u75 75),Z293⟩,⟨(R u25 Z1371 25),Z5215,(R u25 Z1371 25),(R u25 Z1371 25)⟩,⟨Z2226,Z6000,Z2226,Z2226⟩,⟨(R (R Z3157 u121 121) u127 127),(R Z6841 u41 41),(R (R Z3157 u121 121) u127 127),(R (R Z3157 u121 121) u127 127)⟩⟩,⟨⟨Z617,(R Z4466 u127 127),Z7555,Z617⟩,⟨(R u32 Z1580 32),Z5464,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2406 48),(R (R Z6174 u10 10) u13 13),(R u48 Z2406 48),(R u48 Z2406 48)⟩,⟨Z3455,(R Z6965 u83 83),Z3455,Z3455⟩⟩,⟨⟨(R (R Z933 u66 66) u114 114),Z4740,(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨Z1814,(R Z5649 u127 127),Z1814,Z1814⟩,⟨Z2673,(R Z6352 u83 83),Z2673,Z2673⟩,⟨Z3670,(R Z7130 u41 41),Z3670,Z3670⟩⟩,⟨⟨(R u55 (R u21 Z1152 21) 55),Z4956,(R u55 (R u21 Z1152 21) 55),(R u55 (R u21 Z1152 21) 55)⟩,⟨(R (R Z1972 u104 104) u110 110),Z5803,(R (R Z1972 u104 104) u110 110),(R (R Z1972 u104 104) u110 110)⟩,⟨Z2962,Z6662,Z2962,Z2962⟩,⟨Z3878,(R (R Z7273 u10 10) u41 41),Z3878,Z3878⟩⟩⟩⟩,⟨⟨⟨⟨Z159,Z4042,(R (R (R Z7305 u11 11) u13 13) u75 75),Z159⟩,⟨(R u32 Z1215 32),(R Z5046 u127 127),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R (R Z2026 u104 104) u119 119),(R Z5837 u127 127),(R (R Z2026 u104 104) u119 119),(R (R Z2026 u104 104) u119 119)⟩,⟨Z3015,Z6734,Z3015,Z3015⟩⟩,⟨⟨Z336,Z4274,(R Z7447 u13 13),Z336⟩,⟨(R u96 Z1445 96),Z5329,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R u48 Z2261 48),(R Z6050 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R u55 Z3229 55),(R Z6886 u13 13),(R u55 Z3229 55),(R u55 Z3229 55)⟩⟩,⟨⟨(R Z697 u10 10),(R Z4550 u127 127),Z7746,(R Z697 u10 10)⟩,⟨(R u96 Z1647 96),(R Z5529 u124 124),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u112 Z2476 112),(R (R (R Z6242 u11 11) u75 75) u83 83),(R u112 Z2476 112),(R u112 Z2476 112)⟩,⟨Z3510,(R (R Z7038 u10 10) u13 13),Z3510,Z3510⟩⟩,⟨⟨Z1027,Z4789,Z1027,Z1027⟩,⟨Z1854,Z5720,Z1854,Z1854⟩,⟨Z2770,(R Z6426 u83 83),Z2770,Z2770⟩,⟨Z3765,(R (R (R Z7178 u10 10) u11 11) u75 75),Z3765,Z3765⟩⟩⟩,⟨⟨⟨(R Z189 u66 66),Z4082,(R (R (R Z7329 u11 11) u75 75) u83 83),(R Z189 u66 66)⟩,⟨(R u25 Z1255 25),(R Z5101 u127 127),(R u25 Z1255 25),(R u25 Z1255 25)⟩,⟨(R (R Z2134 u73 73) u121 121),(R (R Z5867 u124 124) u127 127),(R (R Z2134 u73 73) u121 121),(R (R Z2134 u73 73) u121 121)⟩,⟨Z3061,(R Z6763 u10 10),Z3061,Z3061⟩⟩,⟨⟨Z379,Z4342,(R Z7474 u13 13),Z379⟩,⟨(R u32 Z1520 32),Z5376,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2334,(R (R Z6106 u11 11) u75 75),Z2334,Z2334⟩,⟨Z3335,(R (R (R Z6919 u11 11) u75 75) u83 83),Z3335,Z3335⟩⟩,⟨⟨Z765,(R Z4620 u127 127),(R Z7798 u41 41),Z765⟩,⟨Z1712,Z5554,Z1712,Z1712⟩,⟨(R u49 Z2578 49),(R (R Z6274 u11 11) u75 75),(R u49 Z2578 49),(R u49 Z2578 49)⟩,⟨Z3613,(R (R Z7062 u11 11) u75 75),Z3613,Z3613⟩⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),Z4879,(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1900,(R Z5750 u124 124),Z1900,Z1900⟩,⟨(R u55 Z2805 55),Z6552,(R u55 Z2805 55),(R u55 Z2805 55)⟩,⟨Z3824,(R (R Z7200 u10 10) u13 13),Z3824,Z3824⟩⟩⟩,⟨⟨⟨(R (R Z269 u2 2) u5 5),Z4150,(R (R Z7374 u11 11) u75 75),(R (R Z269 u2 2) u5 5)⟩,⟨Z1349,(R Z5182 u127 127),Z1349,Z1349⟩,⟨Z2178,Z5955,Z2178,Z2178⟩,⟨Z3124,(R Z6788 u13 13),Z3124,Z3124⟩⟩,⟨⟨(R (R Z509 u66 66) u73 73),Z4414,Z7522,(R (R Z509 u66 66) u73 73)⟩,⟨(R u96 Z1559 96),(R Z5414 u127 127),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2352 48),Z6138,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3395,(R Z6943 u13 13),Z3395,Z3395⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z4718 u127 127),Z7835,(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1789 u3 3) u33 33),(R Z5583 u127 127),(R (R Z1789 u3 3) u33 33),(R (R Z1789 u3 3) u33 33)⟩,⟨Z2637,(R Z6320 u13 13),Z2637,Z2637⟩,⟨Z3645,(R Z7088 u41 41),Z3645,Z3645⟩⟩,⟨⟨Z1138,Z4922,Z1138,Z1138⟩,⟨Z1932,(R Z5782 u127 127),Z1932,Z1932⟩,⟨(R Z2892 u104 104),Z6608,(R Z2892 u104 104),(R Z2892 u104 104)⟩,⟨Z3861,(R Z7248 u10 10),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4214,(R Z7402 u13 13),(R Z298 u66 66)⟩,⟨(R (R Z1409 u75 75) u89 89),Z5228,(R (R Z1409 u75 75) u89 89),(R (R Z1409 u75 75) u89 89)⟩,⟨Z2236,Z6018,Z2236,Z2236⟩,⟨Z3165,Z6853,Z3165,Z3165⟩⟩,⟨⟨Z653,Z4482,(R Z7591 u83 83),Z653⟩,⟨(R u96 Z1600 96),(R Z5478 u124 124),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2411 48),(R Z6194 u10 10),(R u48 Z2411 48),(R u48 Z2411 48)⟩,⟨Z3462,(R Z6970 u83 83),Z3462,Z3462⟩⟩,⟨⟨Z954,(R Z4750 u127 127),Z954,Z954⟩,⟨Z1821,(R Z5669 u124 124),Z1821,Z1821⟩,⟨(R (R Z2678 u114 114) u124 124),Z6372,(R (R Z2678 u114 114) u124 124),(R (R Z2678 u114 114) u124 124)⟩,⟨Z3710,Z7147,Z3710,Z3710⟩⟩,⟨⟨(R u55 (R u21 Z1161 21) 55),Z4961,(R u55 (R u21 Z1161 21) 55),(R u55 (R u21 Z1161 21) 55)⟩,⟨Z1978,Z5809,Z1978,Z1978⟩,⟨(R Z2971 u50 50),Z6672,(R Z2971 u50 50),(R Z2971 u50 50)⟩,⟨Z3885,(R Z7280 u10 10),Z3885,Z3885⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z3984,(R Z7290 u10 10),(R u65 Z26 65)⟩,⟨(R (R Z1195 u83 83) u85 85),Z4973,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z1990,(R Z5814 u124 124),Z1990,Z1990⟩,⟨(R (R (R Z2996 u114 114) u121 121) u124 124),Z6708,(R (R (R Z2996 u114 114) u121 121) u124 124),(R (R (R Z2996 u114 114) u121 121) u124 124)⟩⟩,⟨⟨Z310,Z4228,(R Z7409 u13 13),Z310⟩,⟨(R u32 Z1414 32),Z5259,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R Z2241 u75 75),Z6029,(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨Z3184,(R Z6864 u41 41),Z3184,Z3184⟩⟩,⟨⟨Z664,Z4506,(R Z7604 u83 83),Z664⟩,⟨(R Z1624 u127 127),(R Z5498 u127 127),(R Z1624 u127 127),(R Z1624 u127 127)⟩,⟨(R u112 Z2434 112),(R Z6209 u10 10),(R u112 Z2434 112),(R u112 Z2434 112)⟩,⟨Z3488,Z6999,Z3488,Z3488⟩⟩,⟨⟨(R (R Z962 u3 3) u17 17),(R Z4767 u127 127),(R (R Z962 u3 3) u17 17),(R (R Z962 u3 3) u17 17)⟩,⟨Z1832,(R Z5692 u127 127),Z1832,Z1832⟩,⟨(R (R Z2731 u85 85) u119 119),Z6392,(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,⟨Z3733,(R Z7155 u41 41),Z3733,Z3733⟩⟩⟩,⟨⟨⟨Z172,Z4058,(R (R Z7312 u11 11) u75 75),Z172⟩,⟨(R u96 Z1229 96),Z5057,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2038 48),(R Z5850 u124 124),(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3023,Z6747,Z3023,Z3023⟩⟩,⟨⟨Z346,Z4294,(R (R Z7454 u13 13) u41 41),Z346⟩,⟨Z1466,(R Z5337 u124 124),Z1466,Z1466⟩,⟨(R u112 Z2281 112),Z6066,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R u48 (R u32 Z3283 32) 48),Z6898,(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨Z718,Z4574,Z7773,Z718⟩,⟨(R u96 Z1652 96),Z5537,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),(R (R Z6256 u11 11) u75 75),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53),(R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u53 53)⟩,⟨Z3519,(R Z7047 u10 10),Z3519,Z3519⟩⟩,⟨⟨Z1034,Z4815,Z1034,Z1034⟩,⟨(R Z1865 u104 104),Z5730,(R Z1865 u104 104),(R Z1865 u104 104)⟩,⟨(R Z2781 u114 114),(R Z6440 u83 83),(R Z2781 u114 114),(R Z2781 u114 114)⟩,⟨Z3774,(R (R (R Z7183 u10 10) u11 11) u75 75),Z3774,Z3774⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4106,(R (R Z7356 u11 11) u75 75),(R u65 Z225 65)⟩,⟨(R u25 (R u9 Z1266 9) 25),(R Z5145 u124 124),(R u25 (R u9 Z1266 9) 25),(R u25 (R u9 Z1266 9) 25)⟩,⟨(R (R Z2158 u10 10) u41 41),(R (R Z5872 u124 124) u127 127),(R (R Z2158 u10 10) u41 41),(R (R Z2158 u10 10) u41 41)⟩,⟨Z3077,(R (R Z6771 u11 11) u75 75),Z3077,Z3077⟩⟩,⟨⟨Z400,(R Z4366 u127 127),(R Z7481 u13 13),Z400⟩,⟨(R u32 Z1532 32),(R Z5381 u127 127),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2339,Z6113,Z2339,Z2339⟩,⟨Z3352,(R (R Z6927 u11 11) u75 75),Z3352,Z3352⟩⟩,⟨⟨Z774,Z4650,Z7815,Z774⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),Z5562,(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2589 49),(R (R Z6288 u11 11) u75 75),(R u49 Z2589 49),(R u49 Z2589 49)⟩,⟨Z3618,(R Z7068 u13 13),Z3618,Z3618⟩⟩,⟨⟨(R u21 Z1099 21),(R (R Z4902 u124 124) u127 127),(R u21 Z1099 21),(R u21 Z1099 21)⟩,⟨Z1918,(R Z5758 u124 124),Z1918,Z1918⟩,⟨Z2840,Z6570,Z2840,Z2840⟩,⟨Z3830,(R Z7209 u10 10),Z3830,Z3830⟩⟩⟩,⟨⟨⟨Z277,Z4190,(R (R (R Z7380 u11 11) u41 41) u75 75),Z277⟩,⟨(R Z1355 u89 89),(R (R Z5191 u124 124) u127 127),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R Z2188 u110 110),(R Z5972 u13 13),(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨Z3141,Z6800,Z3141,Z3141⟩⟩,⟨⟨(R Z591 u10 10),Z4434,Z7533,(R Z591 u10 10)⟩,⟨(R u32 Z1573 32),Z5423,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2363 48),Z6148,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3434,(R Z6952 u41 41),Z3434,Z3434⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),(R (R Z4728 u124 124) u127 127),(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1799,Z5608,Z1799,Z1799⟩,⟨(R Z2649 u50 50),(R Z6338 u13 13),(R Z2649 u50 50),(R Z2649 u50 50)⟩,⟨Z3658,(R Z7098 u83 83),Z3658,Z3658⟩⟩,⟨⟨(R Z1143 u85 85),Z4932,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1946,(R (R Z5787 u124 124) u127 127),Z1946,Z1946⟩,⟨(R u49 (R u25 Z2908 25) 49),(R Z6632 u41 41),(R u49 (R u25 Z2908 25) 49),(R u49 (R u25 Z2908 25) 49)⟩,⟨Z3868,(R Z7259 u10 10),Z3868,Z3868⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u73 73),Z3998,(R (R (R (R Z7294 u11 11) u13 13) u75 75) u83 83),(R (R (R u65 Z34 65) u66 66) u73 73)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5002,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨(R u55 Z1996 55),Z5830,(R u55 Z1996 55),(R u55 Z1996 55)⟩,⟨Z3000,(R (R Z6715 u11 11) u75 75),Z3000,Z3000⟩⟩,⟨⟨Z329,(R Z4250 u127 127),(R (R (R Z7416 u13 13) u41 41) u83 83),Z329⟩,⟨(R u32 Z1425 32),(R Z5276 u127 127),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R u48 Z2248 48),(R (R Z6038 u11 11) u75 75),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3207 u110 110),Z6869,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨(R Z669 u73 73),Z4522,(R Z7618 u83 83),(R Z669 u73 73)⟩,⟨(R u32 Z1637 32),(R Z5505 u127 127),(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R u48 Z2464 48),(R Z6228 u10 10),(R u48 Z2464 48),(R u48 Z2464 48)⟩,⟨Z3496,(R Z7016 u41 41),Z3496,Z3496⟩⟩,⟨⟨Z993,Z4771,Z993,Z993⟩,⟨Z1843,(R Z5701 u127 127),Z1843,Z1843⟩,⟨Z2750,(R Z6410 u83 83),Z2750,Z2750⟩,⟨Z3758,Z7160,Z3758,Z3758⟩⟩⟩,⟨⟨⟨Z176,Z4066,(R (R Z7319 u11 11) u75 75),Z176⟩,⟨(R u96 Z1238 96),Z5064,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2045 48),(R Z5860 u124 124),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R (R Z3048 u121 121) u124 124) u127 127),(R (R Z6751 u10 10) u83 83),(R (R (R Z3048 u121 121) u124 124) u127 127),(R (R (R Z3048 u121 121) u124 124) u127 127)⟩⟩,⟨⟨Z350,(R Z4310 u127 127),(R Z7459 u13 13),Z350⟩,⟨Z1508,(R Z5360 u124 124),Z1508,Z1508⟩,⟨Z2303,(R Z6076 u41 41),Z2303,Z2303⟩,⟨Z3318,(R Z6903 u10 10),Z3318,Z3318⟩⟩,⟨⟨(R Z723 u110 110),(R Z4588 u127 127),(R Z7779 u41 41),(R Z723 u110 110)⟩,⟨(R u96 Z1656 96),(R Z5541 u127 127),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2516 113),(R (R Z6260 u11 11) u75 75),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3528,(R Z7052 u10 10),Z3528,Z3528⟩⟩,⟨⟨(R Z1038 u83 83),(R Z4825 u127 127),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨Z1871,Z5743,Z1871,Z1871⟩,⟨(R Z2786 u114 114),Z6536,(R Z2786 u114 114),(R Z2786 u114 114)⟩,⟨Z3799,(R (R Z7188 u10 10) u13 13),Z3799,Z3799⟩⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4122,(R (R Z7364 u11 11) u75 75),(R u65 Z238 65)⟩,⟨(R u25 (R Z1276 u17 17) 25),Z5158,(R u25 (R Z1276 u17 17) 25),(R u25 (R Z1276 u17 17) 25)⟩,⟨Z2165,Z5922,Z2165,Z2165⟩,⟨Z3108,(R (R Z6777 u11 11) u75 75),Z3108,Z3108⟩⟩,⟨⟨(R Z405 u104 104),Z4382,(R Z7491 u83 83),(R Z405 u104 104)⟩,⟨(R u96 Z1546 96),(R Z5396 u127 127),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R Z2343 u110 110),(R Z6120 u83 83),(R Z2343 u110 110),(R Z2343 u110 110)⟩,⟨Z3378,(R Z6932 u13 13),Z3378,Z3378⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z4682 u124 124),(R Z7822 u41 41),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1761 u66 66) u114 114),Z5573,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u113 Z2604 113),(R (R Z6298 u13 13) u83 83),(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3633,(R (R Z7075 u13 13) u41 41),Z3633,Z3633⟩⟩,⟨⟨(R u21 Z1104 21),Z4910,(R u21 Z1104 21),(R u21 Z1104 21)⟩,⟨Z1923,(R Z5765 u124 124),Z1923,Z1923⟩,⟨(R u55 Z2847 55),Z6580,(R u55 Z2847 55),(R u55 Z2847 55)⟩,⟨Z3847,(R (R Z7217 u10 10) u83 83),Z3847,Z3847⟩⟩⟩,⟨⟨⟨Z287,Z4198,(R (R Z7386 u11 11) u75 75),Z287⟩,⟨Z1359,Z5209,Z1359,Z1359⟩,⟨Z2217,Z5994,Z2217,Z2217⟩,⟨(R (R Z3154 u121 121) u127 127),(R (R Z6811 u41 41) u83 83),(R (R Z3154 u121 121) u127 127),(R (R Z3154 u121 121) u127 127)⟩⟩,⟨⟨(R Z612 u75 75),Z4454,(R Z7549 u41 41),(R Z612 u75 75)⟩,⟨(R u32 Z1577 32),(R Z5453 u127 127),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2403 48),Z6168,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3451,(R Z6961 u83 83),Z3451,Z3451⟩⟩,⟨⟨Z920,Z4734,Z920,Z920⟩,⟨Z1811,(R Z5642 u127 127),Z1811,Z1811⟩,⟨Z2660,(R Z6348 u13 13),Z2660,Z2660⟩,⟨Z3665,(R Z7104 u83 83),Z3665,Z3665⟩⟩,⟨⟨Z1147,Z4942,Z1147,Z1147⟩,⟨Z1960,(R Z5795 u127 127),Z1960,Z1960⟩,⟨Z2956,(R Z6648 u41 41),Z2956,Z2956⟩,⟨Z3875,(R Z7264 u10 10),Z3875,Z3875⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z139 u75 75) u83 83),Z4014,(R (R (R (R Z7300 u11 11) u13 13) u41 41) u75 75),(R (R Z139 u75 75) u83 83)⟩,⟨(R u32 Z1206 32),(R Z5028 u127 127),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2021,(R Z5834 u127 127),Z2021,Z2021⟩,⟨Z3009,Z6725,Z3009,Z3009⟩⟩,⟨⟨Z333,Z4262,(R (R Z7422 u13 13) u83 83),Z333⟩,⟨(R u32 Z1432 32),(R Z5309 u127 127),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R u48 Z2255 48),Z6045,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R u55 Z3225 55),Z6883,(R u55 Z3225 55),(R u55 Z3225 55)⟩⟩,⟨⟨(R (R Z693 u10 10) u13 13),Z4538,Z7738,(R (R Z693 u10 10) u13 13)⟩,⟨(R u96 Z1644 96),Z5521,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2471 48),(R (R Z6237 u11 11) u75 75),(R u48 Z2471 48),(R u48 Z2471 48)⟩,⟨Z3505,(R Z7021 u41 41),Z3505,Z3505⟩⟩,⟨⟨Z1009,Z4777,Z1009,Z1009⟩,⟨Z1848,(R Z5707 u127 127),Z1848,Z1848⟩,⟨(R (R Z2757 u50 50) u53 53),(R Z6420 u83 83),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,⟨Z3762,(R (R (R (R Z7173 u10 10) u11 11) u13 13) u75 75),Z3762,Z3762⟩⟩⟩,⟨⟨⟨Z186,Z4074,(R (R (R (R Z7325 u11 11) u41 41) u75 75) u83 83),Z186⟩,⟨(R u96 Z1245 96),(R Z5072 u127 127),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨Z2110,Z5864,Z2110,Z2110⟩,⟨Z3055,(R (R Z6757 u10 10) u41 41),Z3055,Z3055⟩⟩,⟨⟨Z354,Z4326,(R (R Z7471 u13 13) u41 41),Z354⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z5372 u127 127),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨(R Z2319 u13 13),Z6096,(R Z2319 u13 13),(R Z2319 u13 13)⟩,⟨Z3328,(R Z6912 u10 10),Z3328,Z3328⟩⟩,⟨⟨(R Z748 u13 13),(R Z4610 u124 124),Z7788,(R Z748 u13 13)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z5550 u127 127),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨Z2575,(R (R (R Z6268 u11 11) u41 41) u75 75),Z2575,Z2575⟩,⟨Z3564,(R (R Z7058 u11 11) u75 75),Z3564,Z3564⟩⟩,⟨⟨(R u21 Z1044 21),Z4860,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z5747 u124 124),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨(R u55 Z2795 55),(R Z6543 u41 41),(R u55 Z2795 55),(R u55 Z2795 55)⟩,⟨Z3820,(R (R Z7196 u10 10) u13 13),Z3820,Z3820⟩⟩⟩,⟨⟨⟨Z262,Z4134,(R (R Z7369 u11 11) u75 75),Z262⟩,⟨(R Z1333 u10 10),Z5176,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2172,Z5946,Z2172,Z2172⟩,⟨Z3117,(R Z6784 u13 13),Z3117,Z3117⟩⟩,⟨⟨Z504,Z4394,(R Z7496 u83 83),Z504⟩,⟨(R u96 Z1556 96),(R Z5411 u127 127),(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2349 48),Z6133,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3392,(R (R Z6939 u13 13) u41 41),Z3392,Z3392⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z4710 u124 124),(R Z7830 u41 41),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1770,(R Z5580 u127 127),Z1770,Z1770⟩,⟨Z2633,(R Z6312 u13 13),Z2633,Z2633⟩,⟨Z3641,(R Z7082 u83 83),Z3641,Z3641⟩⟩,⟨⟨Z1133,Z4917,Z1133,Z1133⟩,⟨Z1929,Z5779,Z1929,Z1929⟩,⟨(R (R Z2887 u104 104) u119 119),Z6600,(R (R Z2887 u104 104) u119 119),(R (R Z2887 u104 104) u119 119)⟩,⟨Z3855,(R (R Z7224 u10 10) u83 83),Z3855,Z3855⟩⟩⟩,⟨⟨⟨(R Z294 u66 66),Z4206,(R (R Z7397 u11 11) u75 75),(R Z294 u66 66)⟩,⟨(R u25 Z1375 25),Z5218,(R u25 Z1375 25),(R u25 Z1375 25)⟩,⟨Z2227,Z6006,Z2227,Z2227⟩,⟨Z3158,Z6842,Z3158,Z3158⟩⟩,⟨⟨Z647,Z4470,Z7560,Z647⟩,⟨(R u32 Z1581 32),(R Z5472 u127 127),(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2408 48),(R Z6177 u10 10),(R u48 Z2408 48),(R u48 Z2408 48)⟩,⟨Z3456,(R Z6966 u83 83),Z3456,Z3456⟩⟩,⟨⟨(R (R Z934 u66 66) u114 114),Z4742,(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1815,(R (R Z5651 u124 124) u127 127),Z1815,Z1815⟩,⟨(R (R Z2675 u114 114) u124 124),Z6361,(R (R Z2675 u114 114) u124 124),(R (R Z2675 u114 114) u124 124)⟩,⟨Z3672,Z7132,Z3672,Z3672⟩⟩,⟨⟨(R u55 Z1155 55),Z4957,(R u55 Z1155 55),(R u55 Z1155 55)⟩,⟨(R (R Z1974 u104 104) u110 110),Z5805,(R (R Z1974 u104 104) u110 110),(R (R Z1974 u104 104) u110 110)⟩,⟨Z2965,Z6664,Z2965,Z2965⟩,⟨Z3879,(R (R Z7275 u10 10) u41 41),Z3879,Z3879⟩⟩⟩⟩,⟨⟨⟨⟨Z160,Z4050,(R (R (R Z7306 u11 11) u13 13) u75 75),Z160⟩,⟨(R u32 Z1216 32),Z5047,(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R (R Z2027 u104 104) u119 119),(R Z5842 u127 127),(R (R Z2027 u104 104) u119 119),(R (R Z2027 u104 104) u119 119)⟩,⟨Z3016,(R Z6735 u83 83),Z3016,Z3016⟩⟩,⟨⟨Z341,Z4278,(R Z7448 u13 13),Z341⟩,⟨(R u96 Z1450 96),Z5330,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u112 Z2269 112),(R Z6052 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨Z3234,Z6887,Z3234,Z3234⟩⟩,⟨⟨Z702,Z4554,(R Z7748 u41 41),Z702⟩,⟨(R u96 Z1648 96),(R Z5531 u127 127),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u112 Z2482 112),(R (R (R Z6243 u11 11) u75 75) u83 83),(R u112 Z2482 112),(R u112 Z2482 112)⟩,⟨Z3512,(R Z7043 u10 10),Z3512,Z3512⟩⟩,⟨⟨Z1028,(R Z4798 u127 127),Z1028,Z1028⟩,⟨Z1858,Z5723,Z1858,Z1858⟩,⟨Z2774,(R Z6428 u83 83),Z2774,Z2774⟩,⟨Z3767,(R (R (R Z7179 u10 10) u11 11) u75 75),Z3767,Z3767⟩⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4086,(R (R (R Z7330 u11 11) u75 75) u83 83),(R Z190 u66 66)⟩,⟨(R u25 (R u9 Z1257 9) 25),Z5104,(R u25 (R u9 Z1257 9) 25),(R u25 (R u9 Z1257 9) 25)⟩,⟨(R (R Z2135 u73 73) u121 121),(R Z5868 u127 127),(R (R Z2135 u73 73) u121 121),(R (R Z2135 u73 73) u121 121)⟩,⟨Z3066,(R (R Z6765 u11 11) u75 75),Z3066,Z3066⟩⟩,⟨⟨Z380,Z4346,(R Z7476 u13 13),Z380⟩,⟨(R u32 Z1522 32),Z5377,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2335,(R (R Z6108 u11 11) u75 75),Z2335,Z2335⟩,⟨Z3337,(R (R Z6923 u11 11) u75 75),Z3337,Z3337⟩⟩,⟨⟨Z766,Z4622,(R Z7800 u41 41),Z766⟩,⟨Z1723,Z5555,Z1723,Z1723⟩,⟨(R u49 Z2579 49),(R (R Z6276 u11 11) u75 75),(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3614,(R (R Z7063 u11 11) u75 75),Z3614,Z3614⟩⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z4882 u127 127),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1901,(R (R Z5751 u124 124) u127 127),Z1901,Z1901⟩,⟨(R u55 Z2807 55),Z6560,(R u55 Z2807 55),(R u55 Z2807 55)⟩,⟨Z3825,(R (R Z7202 u10 10) u83 83),Z3825,Z3825⟩⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),Z4154,(R (R Z7375 u11 11) u75 75),(R (R Z270 u2 2) u5 5)⟩,⟨Z1350,Z5183,Z1350,Z1350⟩,⟨Z2182,Z5958,Z2182,Z2182⟩,⟨(R Z3127 u53 53),(R Z6791 u13 13),(R Z3127 u53 53),(R Z3127 u53 53)⟩⟩,⟨⟨(R (R Z510 u66 66) u73 73),(R Z4418 u127 127),(R Z7524 u41 41),(R (R Z510 u66 66) u73 73)⟩,⟨(R u96 Z1560 96),(R Z5415 u124 124),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R u48 Z2359 48),Z6140,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3397,(R Z6944 u13 13),Z3397,Z3397⟩⟩,⟨⟨Z883,(R Z4720 u127 127),Z7852,Z883⟩,⟨(R (R Z1791 u3 3) u33 33),(R Z5584 u124 124),(R (R Z1791 u3 3) u33 33),(R (R Z1791 u3 3) u33 33)⟩,⟨Z2645,(R (R Z6322 u13 13) u41 41),Z2645,Z2645⟩,⟨Z3649,Z7089,Z3649,Z3649⟩⟩,⟨⟨Z1139,Z4923,Z1139,Z1139⟩,⟨Z1933,(R Z5783 u124 124),Z1933,Z1933⟩,⟨(R u49 Z2895 49),Z6612,(R u49 Z2895 49),(R u49 Z2895 49)⟩,⟨Z3862,(R (R Z7250 u10 10) u41 41),Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4216,(R (R Z7404 u13 13) u41 41),(R Z299 u66 66)⟩,⟨(R (R (R Z1410 u75 75) u83 83) u89 89),Z5231,(R (R (R Z1410 u75 75) u83 83) u89 89),(R (R (R Z1410 u75 75) u83 83) u89 89)⟩,⟨(R Z2237 u75 75),Z6020,(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3166,Z6855,Z3166,Z3166⟩⟩,⟨⟨Z654,Z4486,(R Z7597 u83 83),Z654⟩,⟨(R u96 Z1601 96),Z5479,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u112 Z2428 112),(R Z6196 u10 10),(R u112 Z2428 112),(R u112 Z2428 112)⟩,⟨Z3463,Z6992,Z3463,Z3463⟩⟩,⟨⟨(R (R Z957 u3 3) u17 17),Z4751,(R (R Z957 u3 3) u17 17),(R (R Z957 u3 3) u17 17)⟩,⟨Z1822,(R Z5671 u127 127),Z1822,Z1822⟩,⟨(R (R Z2680 u114 114) u124 124),(R Z6373 u41 41),(R (R Z2680 u114 114) u124 124),(R (R Z2680 u114 114) u124 124)⟩,⟨Z3713,Z7149,Z3713,Z3713⟩⟩,⟨⟨(R u55 (R u21 Z1163 21) 55),(R Z4965 u127 127),(R u55 (R u21 Z1163 21) 55),(R u55 (R u21 Z1163 21) 55)⟩,⟨(R u55 Z1980 55),(R Z5810 u127 127),(R u55 Z1980 55),(R u55 Z1980 55)⟩,⟨Z2991,Z6680,Z2991,Z2991⟩,⟨Z3974,(R Z7281 u10 10),Z3974,Z3974⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z27 65),Z3986,(R Z7291 u10 10),(R u65 Z27 65)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z4974,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R u55 Z1991 55),(R (R Z5815 u124 124) u127 127),(R u55 Z1991 55),(R u55 Z1991 55)⟩,⟨(R (R Z2997 u114 114) u121 121),Z6712,(R (R Z2997 u114 114) u121 121),(R (R Z2997 u114 114) u121 121)⟩⟩,⟨⟨Z320,Z4230,(R Z7410 u13 13),Z320⟩,⟨(R u32 Z1418 32),Z5261,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2242,Z6030,Z2242,Z2242⟩,⟨Z3189,(R Z6866 u41 41),Z3189,Z3189⟩⟩,⟨⟨(R Z665 u73 73),(R Z4510 u127 127),(R (R Z7612 u41 41) u83 83),(R Z665 u73 73)⟩,⟨(R u32 Z1627 32),Z5499,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2436 112),(R Z6212 u10 10),(R u112 Z2436 112),(R u112 Z2436 112)⟩,⟨Z3489,(R Z7002 u41 41),Z3489,Z3489⟩⟩,⟨⟨Z989,Z4768,Z989,Z989⟩,⟨Z1834,Z5694,Z1834,Z1834⟩,⟨Z2734,Z6396,Z2734,Z2734⟩,⟨Z3735,(R Z7156 u41 41),Z3735,Z3735⟩⟩⟩,⟨⟨⟨Z173,Z4060,(R (R (R Z7313 u11 11) u41 41) u75 75),Z173⟩,⟨(R u96 Z1232 96),Z5058,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2039 48),(R (R Z5851 u124 124) u127 127),(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3025,(R (R (R Z6748 u10 10) u11 11) u75 75),Z3025,Z3025⟩⟩,⟨⟨Z347,Z4298,(R Z7455 u13 13),Z347⟩,⟨(R u21 Z1481 21),(R Z5339 u127 127),(R u21 Z1481 21),(R u21 Z1481 21)⟩,⟨(R u112 Z2286 112),Z6068,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u48 (R u32 Z3284 32) 48),Z6899,(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R Z719 u110 110),(R Z4578 u124 124),Z7774,(R Z719 u110 110)⟩,⟨(R u96 Z1653 96),Z5538,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2511 113),(R (R Z6257 u11 11) u75 75),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3521,(R Z7048 u10 10),Z3521,Z3521⟩⟩,⟨⟨Z1035,Z4816,Z1035,Z1035⟩,⟨(R Z1866 u104 104),(R Z5731 u127 127),(R Z1866 u104 104),(R Z1866 u104 104)⟩,⟨(R Z2782 u114 114),(R Z6442 u83 83),(R Z2782 u114 114),(R Z2782 u114 114)⟩,⟨Z3793,(R (R (R Z7185 u10 10) u11 11) u75 75),Z3793,Z3793⟩⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4110 u124 124),(R (R Z7360 u11 11) u75 75),(R u65 Z227 65)⟩,⟨(R u25 Z1267 25),Z5146,(R u25 Z1267 25),(R u25 Z1267 25)⟩,⟨(R (R Z2159 u10 10) u41 41),Z5882,(R (R Z2159 u10 10) u41 41),(R (R Z2159 u10 10) u41 41)⟩,⟨Z3078,(R (R (R Z6772 u11 11) u41 41) u75 75),Z3078,Z3078⟩⟩,⟨⟨(R Z401 u104 104),Z4370,(R Z7486 u13 13),(R Z401 u104 104)⟩,⟨(R u32 Z1533 32),(R Z5389 u127 127),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2340,Z6114,Z2340,Z2340⟩,⟨Z3357,(R (R Z6929 u11 11) u75 75),Z3357,Z3357⟩⟩,⟨⟨(R Z775 u75 75),(R Z4662 u124 124),(R Z7818 u41 41),(R Z775 u75 75)⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z5563 u124 124),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u49 Z2590 49),(R (R Z6289 u11 11) u75 75),(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3619,(R (R Z7069 u13 13) u83 83),Z3619,Z3619⟩⟩,⟨⟨(R u21 Z1100 21),(R Z4903 u127 127),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1919,Z5759,Z1919,Z1919⟩,⟨(R u55 Z2841 55),Z6572,(R u55 Z2841 55),(R u55 Z2841 55)⟩,⟨Z3831,(R Z7210 u10 10),Z3831,Z3831⟩⟩⟩,⟨⟨⟨Z281,Z4192,(R (R (R Z7381 u11 11) u41 41) u75 75),Z281⟩,⟨(R Z1356 u89 89),(R Z5192 u127 127),(R Z1356 u89 89),(R Z1356 u89 89)⟩,⟨Z2189,(R Z5978 u83 83),Z2189,Z2189⟩,⟨Z3151,Z6805,Z3151,Z3151⟩⟩,⟨⟨Z605,Z4438,Z7538,Z605⟩,⟨(R u32 Z1574 32),Z5427,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2364 48),Z6152,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3436,Z6953,Z3436,Z3436⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),(R Z4730 u127 127),(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1800,(R Z5616 u127 127),Z1800,Z1800⟩,⟨(R Z2650 u50 50),(R Z6340 u13 13),(R Z2650 u50 50),(R Z2650 u50 50)⟩,⟨Z3660,(R Z7099 u83 83),Z3660,Z3660⟩⟩,⟨⟨(R Z1144 u85 85),Z4933,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1950,(R Z5788 u127 127),Z1950,Z1950⟩,⟨(R u49 (R u25 Z2911 25) 49),(R Z6636 u41 41),(R u49 (R u25 Z2911 25) 49),(R u49 (R u25 Z2911 25) 49)⟩,⟨Z3869,(R Z7260 u10 10),Z3869,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4002,(R (R (R Z7297 u11 11) u13 13) u75 75),(R u65 Z115 65)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5004,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨Z2014,(R Z5831 u127 127),Z2014,Z2014⟩,⟨Z3004,Z6717,Z3004,Z3004⟩⟩,⟨⟨Z330,Z4254,(R (R Z7417 u13 13) u83 83),Z330⟩,⟨(R u32 Z1426 32),Z5283,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R u48 Z2249 48),(R (R Z6040 u11 11) u75 75),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3208 u110 110),Z6871,(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨(R Z670 u73 73),Z4526,(R Z7620 u83 83),(R Z670 u73 73)⟩,⟨(R u32 Z1639 32),(R (R Z5507 u124 124) u127 127),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2465 48),(R Z6232 u10 10),(R u48 Z2465 48),(R u48 Z2465 48)⟩,⟨Z3498,(R Z7017 u41 41),Z3498,Z3498⟩⟩,⟨⟨Z997,Z4773,Z997,Z997⟩,⟨Z1844,(R Z5702 u124 124),Z1844,Z1844⟩,⟨Z2754,(R Z6412 u83 83),Z2754,Z2754⟩,⟨Z3759,Z7170,Z3759,Z3759⟩⟩⟩,⟨⟨⟨Z177,Z4068,(R (R (R Z7322 u11 11) u75 75) u83 83),Z177⟩,⟨(R u96 Z1241 96),Z5065,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2047 48),(R (R Z5861 u124 124) u127 127),(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R (R Z3049 u121 121) u124 124),(R Z6754 u10 10),(R (R Z3049 u121 121) u124 124),(R (R Z3049 u121 121) u124 124)⟩⟩,⟨⟨Z351,Z4314,(R Z7460 u13 13),Z351⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z5362 u127 127),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨Z2309,Z6080,Z2309,Z2309⟩,⟨Z3320,(R (R Z6904 u10 10) u83 83),Z3320,Z3320⟩⟩,⟨⟨Z724,Z4594,(R Z7780 u41 41),Z724⟩,⟨(R u96 Z1657 96),Z5543,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u113 Z2517 113),(R (R Z6262 u11 11) u75 75),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3531,(R (R (R Z7053 u11 11) u13 13) u75 75),Z3531,Z3531⟩⟩,⟨⟨(R Z1039 u83 83),(R Z4837 u127 127),(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨Z1873,(R Z5744 u124 124),Z1873,Z1873⟩,⟨(R u55 Z2792 55),Z6540,(R u55 Z2792 55),(R u55 Z2792 55)⟩,⟨Z3800,(R (R (R Z7189 u10 10) u13 13) u83 83),Z3800,Z3800⟩⟩⟩,⟨⟨⟨(R Z244 u85 85),Z4124,(R (R Z7365 u11 11) u75 75),(R Z244 u85 85)⟩,⟨Z1307,Z5163,Z1307,Z1307⟩,⟨Z2166,Z5930,Z2166,Z2166⟩,⟨Z3109,(R (R Z6778 u11 11) u75 75),Z3109,Z3109⟩⟩,⟨⟨Z497,Z4386,(R Z7492 u83 83),Z497⟩,⟨(R u96 Z1547 96),Z5408,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R Z2344 u110 110),Z6129,(R Z2344 u110 110),(R Z2344 u110 110)⟩,⟨Z3380,(R (R Z6933 u13 13) u83 83),Z3380,Z3380⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z4690 u127 127),(R Z7824 u41 41),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1762 u66 66) u114 114),(R Z5574 u124 124),(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u113 Z2615 113),(R (R Z6300 u13 13) u83 83),(R u113 Z2615 113),(R u113 Z2615 113)⟩,⟨Z3635,(R Z7076 u13 13),Z3635,Z3635⟩⟩,⟨⟨(R u21 Z1105 21),Z4911,(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1924,(R Z5767 u127 127),Z1924,Z1924⟩,⟨Z2853,Z6584,Z2853,Z2853⟩,⟨Z3848,(R (R Z7218 u10 10) u83 83),Z3848,Z3848⟩⟩⟩,⟨⟨⟨Z288,Z4200,(R (R Z7390 u11 11) u75 75),Z288⟩,⟨Z1360,Z5212,Z1360,Z1360⟩,⟨Z2218,Z5996,Z2218,Z2218⟩,⟨(R Z3155 u127 127),(R Z6812 u83 83),(R Z3155 u127 127),(R Z3155 u127 127)⟩⟩,⟨⟨(R Z614 u75 75),(R Z4458 u124 124),(R Z7551 u41 41),(R Z614 u75 75)⟩,⟨(R u32 Z1578 32),Z5459,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2404 48),(R (R (R Z6170 u10 10) u11 11) u75 75),(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3452,(R Z6962 u83 83),Z3452,Z3452⟩⟩,⟨⟨(R Z931 u114 114),Z4736,(R Z931 u114 114),(R Z931 u114 114)⟩,⟨Z1812,Z5643,Z1812,Z1812⟩,⟨Z2661,(R Z6349 u83 83),Z2661,Z2661⟩,⟨Z3666,(R Z7105 u83 83),Z3666,Z3666⟩⟩,⟨⟨Z1148,Z4945,Z1148,Z1148⟩,⟨Z1969,Z5800,Z1969,Z1969⟩,⟨Z2958,(R Z6652 u41 41),Z2958,Z2958⟩,⟨Z3876,(R Z7269 u10 10),Z3876,Z3876⟩⟩⟩⟩,⟨⟨⟨⟨Z141,Z4026,(R (R (R Z7301 u11 11) u13 13) u75 75),Z141⟩,⟨(R u32 Z1209 32),(R Z5035 u127 127),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R (R Z2024 u104 104) u119 119),(R Z5835 u124 124),(R (R Z2024 u104 104) u119 119),(R (R Z2024 u104 104) u119 119)⟩,⟨Z3011,Z6726,Z3011,Z3011⟩⟩,⟨⟨Z334,Z4266,(R Z7444 u13 13),Z334⟩,⟨(R u96 Z1440 96),(R (R Z5311 u124 124) u127 127),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R u48 Z2259 48),Z6046,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R u55 Z3226 55),(R Z6884 u10 10),(R u55 Z3226 55),(R u55 Z3226 55)⟩⟩,⟨⟨(R (R Z694 u10 10) u13 13),(R Z4542 u124 124),(R Z7741 u41 41),(R (R Z694 u10 10) u13 13)⟩,⟨(R u96 Z1645 96),Z5524,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2473 112),(R (R Z6238 u11 11) u75 75),(R u112 Z2473 112),(R u112 Z2473 112)⟩,⟨Z3506,Z7022,Z3506,Z3506⟩⟩,⟨⟨Z1014,Z4780,Z1014,Z1014⟩,⟨Z1852,Z5712,Z1852,Z1852⟩,⟨(R (R Z2759 u50 50) u53 53),(R (R Z6424 u41 41) u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,⟨Z3763,(R (R (R Z7174 u10 10) u11 11) u75 75),Z3763,Z3763⟩⟩⟩,⟨⟨⟨Z187,Z4078,(R (R (R Z7326 u11 11) u75 75) u83 83),Z187⟩,⟨(R u96 Z1247 96),Z5078,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R Z2130 u121 121),(R Z5865 u127 127),(R Z2130 u121 121),(R Z2130 u121 121)⟩,⟨Z3056,(R Z6758 u10 10),Z3056,Z3056⟩⟩,⟨⟨Z377,Z4330,(R (R Z7472 u13 13) u41 41),Z377⟩,⟨(R (R Z1518 u85 85) u89 89),Z5373,(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2332,Z6100,Z2332,Z2332⟩,⟨Z3331,(R Z6914 u10 10),Z3331,Z3331⟩⟩,⟨⟨(R Z749 u11 11),Z4614,Z7794,(R Z749 u11 11)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5551,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u55 (R u49 Z2576 49) 55),(R (R Z6270 u11 11) u75 75),(R u55 (R u49 Z2576 49) 55),(R u55 (R u49 Z2576 49) 55)⟩,⟨Z3566,(R (R Z7060 u11 11) u75 75),Z3566,Z3566⟩⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),(R Z4867 u127 127),(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z5748,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨(R u55 Z2796 55),(R Z6544 u41 41),(R u55 Z2796 55),(R u55 Z2796 55)⟩,⟨Z3821,(R (R Z7197 u10 10) u13 13),Z3821,Z3821⟩⟩⟩,⟨⟨⟨Z263,Z4138,(R (R (R Z7370 u11 11) u41 41) u75 75),Z263⟩,⟨Z1347,(R Z5177 u127 127),Z1347,Z1347⟩,⟨Z2176,Z5950,Z2176,Z2176⟩,⟨Z3118,(R (R Z6786 u13 13) u41 41),Z3118,Z3118⟩⟩,⟨⟨(R (R Z506 u66 66) u73 73),Z4406,(R Z7498 u83 83),(R (R Z506 u66 66) u73 73)⟩,⟨(R u96 Z1557 96),(R Z5412 u124 124),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2350 48),Z6134,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3393,(R Z6940 u13 13),Z3393,Z3393⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4714,(R Z7831 u41 41),(R u112 (R u96 Z822 96) 112)⟩,⟨(R Z1786 u33 33),(R Z5581 u124 124),(R Z1786 u33 33),(R Z1786 u33 33)⟩,⟨Z2634,(R Z6316 u13 13),Z2634,Z2634⟩,⟨Z3642,Z7086,Z3642,Z3642⟩⟩,⟨⟨Z1134,(R Z4920 u127 127),Z1134,Z1134⟩,⟨Z1930,(R Z5780 u124 124),Z1930,Z1930⟩,⟨(R (R Z2890 u104 104) u119 119),(R Z6604 u41 41),(R (R Z2890 u104 104) u119 119),(R (R Z2890 u104 104) u119 119)⟩,⟨Z3859,(R (R Z7225 u10 10) u83 83),Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4210,(R (R Z7398 u13 13) u83 83),(R Z295 u66 66)⟩,⟨(R (R (R Z1407 u75 75) u83 83) u89 89),Z5225,(R (R (R Z1407 u75 75) u83 83) u89 89),(R (R (R Z1407 u75 75) u83 83) u89 89)⟩,⟨Z2229,Z6008,Z2229,Z2229⟩,⟨Z3163,Z6845,Z3163,Z3163⟩⟩,⟨⟨Z648,Z4474,(R Z7588 u83 83),Z648⟩,⟨(R u32 Z1582 32),Z5473,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2409 48),(R (R Z6182 u10 10) u83 83),(R u48 Z2409 48),(R u48 Z2409 48)⟩,⟨Z3458,(R Z6968 u83 83),Z3458,Z3458⟩⟩,⟨⟨Z941,Z4743,Z941,Z941⟩,⟨Z1817,(R Z5662 u127 127),Z1817,Z1817⟩,⟨(R (R Z2676 u114 114) u124 124),Z6365,(R (R Z2676 u114 114) u124 124),(R (R Z2676 u114 114) u124 124)⟩,⟨Z3675,Z7143,Z3675,Z3675⟩⟩,⟨⟨(R u21 Z1159 21),Z4958,(R u21 Z1159 21),(R u21 Z1159 21)⟩,⟨(R (R Z1976 u104 104) u110 110),Z5807,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,⟨(R Z2967 u50 50),Z6666,(R Z2967 u50 50),(R Z2967 u50 50)⟩,⟨Z3881,(R (R Z7276 u10 10) u41 41),Z3881,Z3881⟩⟩⟩⟩,⟨⟨⟨⟨Z161,Z4052,(R (R (R Z7307 u11 11) u75 75) u83 83),Z161⟩,⟨(R u32 Z1218 32),(R Z5053 u127 127),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R (R Z2028 u104 104) u119 119),(R Z5846 u127 127),(R (R Z2028 u104 104) u119 119),(R (R Z2028 u104 104) u119 119)⟩,⟨Z3018,Z6742,Z3018,Z3018⟩⟩,⟨⟨Z342,Z4282,(R Z7450 u13 13),Z342⟩,⟨(R u96 Z1451 96),Z5332,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u112 Z2273 112),Z6061,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨Z3264,(R Z6888 u83 83),Z3264,Z3264⟩⟩,⟨⟨Z703,Z4558,(R Z7751 u41 41),Z703⟩,⟨(R u96 Z1649 96),Z5532,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u112 Z2483 112),(R (R (R Z6244 u11 11) u75 75) u83 83),(R u112 Z2483 112),(R u112 Z2483 112)⟩,⟨Z3514,(R Z7044 u10 10),Z3514,Z3514⟩⟩,⟨⟨Z1029,Z4804,Z1029,Z1029⟩,⟨Z1859,(R Z5724 u127 127),Z1859,Z1859⟩,⟨Z2775,(R Z6432 u83 83),Z2775,Z2775⟩,⟨Z3769,(R (R (R Z7180 u10 10) u11 11) u75 75),Z3769,Z3769⟩⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4094,(R (R (R Z7331 u11 11) u75 75) u83 83),(R Z191 u66 66)⟩,⟨(R u25 Z1258 25),Z5107,(R u25 Z1258 25),(R u25 Z1258 25)⟩,⟨Z2136,(R Z5869 u124 124),Z2136,Z2136⟩,⟨Z3067,(R (R (R Z6766 u11 11) u75 75) u83 83),Z3067,Z3067⟩⟩,⟨⟨Z382,Z4354,(R Z7477 u13 13),Z382⟩,⟨(R u32 Z1523 32),Z5378,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2336,(R Z6109 u13 13),Z2336,Z2336⟩,⟨Z3339,(R (R Z6924 u11 11) u75 75),Z3339,Z3339⟩⟩,⟨⟨(R Z771 u75 75),Z4634,(R Z7801 u41 41),(R Z771 u75 75)⟩,⟨(R (R Z1733 u33 33) u50 50),Z5557,(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u55 (R u49 Z2586 49) 55),(R (R Z6282 u11 11) u75 75),(R u55 (R u49 Z2586 49) 55),(R u55 (R u49 Z2586 49) 55)⟩,⟨Z3615,(R (R Z7065 u11 11) u75 75),Z3615,Z3615⟩⟩,⟨⟨Z1095,(R Z4888 u127 127),Z1095,Z1095⟩,⟨Z1905,(R Z5752 u127 127),Z1905,Z1905⟩,⟨(R u55 (R Z2809 u53 53) 55),Z6564,(R u55 (R Z2809 u53 53) 55),(R u55 (R Z2809 u53 53) 55)⟩,⟨Z3827,(R Z7205 u10 10),Z3827,Z3827⟩⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z4162,(R (R Z7376 u11 11) u75 75),(R (R Z272 u2 2) u5 5)⟩,⟨Z1351,(R Z5186 u127 127),Z1351,Z1351⟩,⟨(R Z2183 u110 110),Z5960,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R Z3130 u53 53),Z6796,(R Z3130 u53 53),(R Z3130 u53 53)⟩⟩,⟨⟨Z565,Z4422,Z7525,Z565⟩,⟨(R u96 Z1561 96),(R (R Z5416 u124 124) u127 127),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2360 48),(R Z6142 u41 41),(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3399,Z6949,Z3399,Z3399⟩⟩,⟨⟨Z894,(R Z4722 u124 124),Z894,Z894⟩,⟨Z1796,(R (R Z5585 u124 124) u127 127),Z1796,Z1796⟩,⟨Z2646,(R (R Z6324 u13 13) u41 41),Z2646,Z2646⟩,⟨Z3651,Z7090,Z3651,Z3651⟩⟩,⟨⟨Z1140,Z4924,Z1140,Z1140⟩,⟨Z1934,Z5784,Z1934,Z1934⟩,⟨(R u49 Z2898 49),Z6620,(R u49 Z2898 49),(R u49 Z2898 49)⟩,⟨Z3863,(R Z7254 u10 10),Z3863,Z3863⟩⟩⟩,⟨⟨⟨Z300,Z4218,(R Z7405 u13 13),Z300⟩,⟨(R (R Z1411 u75 75) u83 83),(R Z5234 u127 127),(R (R Z1411 u75 75) u83 83),(R (R Z1411 u75 75) u83 83)⟩,⟨(R Z2238 u75 75),Z6022,(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨Z3167,(R Z6856 u41 41),Z3167,Z3167⟩⟩,⟨⟨Z658,Z4490,(R (R Z7598 u41 41) u83 83),Z658⟩,⟨(R u96 Z1603 96),(R Z5480 u127 127),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u112 Z2429 112),(R (R Z6205 u10 10) u41 41),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3464,(R Z6994 u41 41),Z3464,Z3464⟩⟩,⟨⟨(R Z958 u17 17),Z4759,(R Z958 u17 17),(R Z958 u17 17)⟩,⟨Z1824,(R Z5679 u127 127),Z1824,Z1824⟩,⟨(R u113 Z2712 113),(R Z6376 u41 41),(R u113 Z2712 113),(R u113 Z2712 113)⟩,⟨Z3715,Z7150,Z3715,Z3715⟩⟩,⟨⟨(R u55 (R u21 Z1164 21) 55),Z4969,(R u55 (R u21 Z1164 21) 55),(R u55 (R u21 Z1164 21) 55)⟩,⟨Z1981,(R Z5811 u124 124),Z1981,Z1981⟩,⟨(R (R (R Z2993 u114 114) u121 121) u124 124),Z6684,(R (R (R Z2993 u114 114) u121 121) u124 124),(R (R (R Z2993 u114 114) u121 121) u124 124)⟩,⟨Z3976,(R Z7282 u10 10),Z3976,Z3976⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z3990,(R Z7292 u10 10),(R u65 Z29 65)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z4980,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨Z1992,(R Z5816 u127 127),Z1992,Z1992⟩,⟨(R (R Z2998 u114 114) u124 124),Z6713,(R (R Z2998 u114 114) u124 124),(R (R Z2998 u114 114) u124 124)⟩⟩,⟨⟨(R (R Z326 u3 3) u5 5),(R Z4242 u124 124),(R (R Z7413 u13 13) u83 83),(R (R Z326 u3 3) u5 5)⟩,⟨(R u32 Z1419 32),(R Z5267 u127 127),(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u48 Z2243 48),Z6032,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨Z3191,(R Z6867 u41 41),Z3191,Z3191⟩⟩,⟨⟨(R Z666 u73 73),(R Z4512 u127 127),(R (R Z7615 u41 41) u83 83),(R Z666 u73 73)⟩,⟨(R u32 Z1634 32),Z5501,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u48 Z2457 48),(R Z6216 u10 10),(R u48 Z2457 48),(R u48 Z2457 48)⟩,⟨Z3491,Z7006,Z3491,Z3491⟩⟩,⟨⟨Z991,Z4769,Z991,Z991⟩,⟨Z1837,(R Z5697 u127 127),Z1837,Z1837⟩,⟨Z2748,Z6400,Z2748,Z2748⟩,⟨Z3741,(R Z7157 u41 41),Z3741,Z3741⟩⟩⟩,⟨⟨⟨Z174,Z4062,(R (R Z7314 u11 11) u75 75),Z174⟩,⟨(R u96 Z1235 96),Z5059,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2041 48),(R Z5857 u124 124),(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R (R Z3046 u121 121) u124 124) u127 127),(R (R Z6749 u10 10) u13 13),(R (R (R Z3046 u121 121) u124 124) u127 127),(R (R (R Z3046 u121 121) u124 124) u127 127)⟩⟩,⟨⟨Z348,(R Z4302 u124 124),(R Z7456 u13 13),Z348⟩,⟨(R u25 (R u21 Z1484 21) 25),Z5353,(R u25 (R u21 Z1484 21) 25),(R u25 (R u21 Z1484 21) 25)⟩,⟨(R Z2292 u124 124),Z6072,(R Z2292 u124 124),(R Z2292 u124 124)⟩,⟨(R u112 (R u96 Z3306 96) 112),(R (R (R Z6901 u10 10) u11 11) u75 75),(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨(R Z720 u110 110),Z4582,(R Z7776 u41 41),(R Z720 u110 110)⟩,⟨(R u96 Z1654 96),(R Z5539 u124 124),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2513 113),(R (R Z6258 u11 11) u75 75),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3524,(R Z7050 u10 10),Z3524,Z3524⟩⟩,⟨⟨(R Z1036 u83 83),Z4818,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨(R Z1869 u104 104),Z5734,(R Z1869 u104 104),(R Z1869 u104 104)⟩,⟨(R Z2783 u114 114),(R Z6444 u83 83),(R Z2783 u114 114),(R Z2783 u114 114)⟩,⟨Z3794,(R (R (R Z7186 u10 10) u11 11) u75 75),Z3794,Z3794⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4114,(R (R Z7362 u11 11) u75 75),(R u65 Z231 65)⟩,⟨(R u25 (R u9 Z1270 9) 25),(R Z5147 u127 127),(R u25 (R u9 Z1270 9) 25),(R u25 (R u9 Z1270 9) 25)⟩,⟨(R Z2162 u10 10),Z5914,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨Z3105,(R (R Z6773 u11 11) u75 75),Z3105,Z3105⟩⟩,⟨⟨(R Z403 u104 104),Z4374,(R Z7487 u13 13),(R Z403 u104 104)⟩,⟨(R u32 Z1534 32),Z5393,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2341,Z6116,Z2341,Z2341⟩,⟨Z3372,(R (R Z6930 u11 11) u75 75),Z3372,Z3372⟩⟩,⟨⟨Z777,Z4666,(R Z7820 u41 41),Z777⟩,⟨Z1749,Z5564,Z1749,Z1749⟩,⟨(R u49 Z2591 49),(R (R Z6292 u11 11) u75 75),(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3620,(R Z7072 u13 13),Z3620,Z3620⟩⟩,⟨⟨(R u21 Z1101 21),Z4904,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1920,(R Z5760 u127 127),Z1920,Z1920⟩,⟨(R u55 Z2843 55),(R Z6576 u41 41),(R u55 Z2843 55),(R u55 Z2843 55)⟩,⟨Z3832,(R Z7212 u10 10),Z3832,Z3832⟩⟩⟩,⟨⟨⟨Z282,Z4194,(R (R (R Z7382 u11 11) u41 41) u75 75),Z282⟩,⟨(R Z1357 u89 89),Z5193,(R Z1357 u89 89),(R Z1357 u89 89)⟩,⟨(R (R Z2212 u11 11) u41 41),(R Z5980 u83 83),(R (R Z2212 u11 11) u41 41),(R (R Z2212 u11 11) u41 41)⟩,⟨(R (R Z3152 u121 121) u127 127),(R Z6808 u83 83),(R (R Z3152 u121 121) u127 127),(R (R Z3152 u121 121) u127 127)⟩⟩,⟨⟨Z606,Z4442,(R Z7546 u41 41),Z606⟩,⟨(R u32 Z1575 32),Z5429,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨Z2401,Z6160,Z2401,Z2401⟩,⟨Z3437,Z6954,Z3437,Z3437⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),(R Z4732 u127 127),(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨Z1801,(R Z5624 u127 127),Z1801,Z1801⟩,⟨(R Z2651 u50 50),(R Z6342 u13 13),(R Z2651 u50 50),(R Z2651 u50 50)⟩,⟨Z3661,(R (R Z7100 u41 41) u83 83),Z3661,Z3661⟩⟩,⟨⟨(R Z1145 u85 85),(R Z4936 u127 127),(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1956,Z5792,Z1956,Z1956⟩,⟨Z2946,(R Z6644 u41 41),Z2946,Z2946⟩,⟨Z3870,(R Z7262 u10 10),Z3870,Z3870⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4006,(R (R (R Z7298 u11 11) u13 13) u75 75),(R u65 Z118 65)⟩,⟨Z1201,Z5006,Z1201,Z1201⟩,⟨Z2016,(R Z5832 u124 124),Z2016,Z2016⟩,⟨Z3005,(R Z6718 u83 83),Z3005,Z3005⟩⟩,⟨⟨Z331,Z4258,(R (R Z7420 u13 13) u83 83),Z331⟩,⟨(R u32 Z1430 32),Z5288,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R u48 Z2253 48),(R Z6041 u13 13),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3210 u110 110),Z6872,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨Z671,Z4530,(R Z7630 u83 83),Z671⟩,⟨(R u32 Z1642 32),(R Z5508 u127 127),(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2467 48),(R (R (R Z6234 u11 11) u13 13) u75 75),(R u48 Z2467 48),(R u48 Z2467 48)⟩,⟨Z3500,(R Z7019 u41 41),Z3500,Z3500⟩⟩,⟨⟨Z999,Z4774,Z999,Z999⟩,⟨Z1846,(R Z5704 u127 127),Z1846,Z1846⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z6413 u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,⟨Z3760,Z7171,Z3760,Z3760⟩⟩⟩,⟨⟨⟨Z184,Z4070,(R (R (R Z7323 u11 11) u75 75) u83 83),Z184⟩,⟨(R u96 Z1242 96),Z5069,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2048 48),(R Z5862 u127 127),(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3051 u121 121) u127 127),(R Z6755 u10 10),(R (R Z3051 u121 121) u127 127),(R (R Z3051 u121 121) u127 127)⟩⟩,⟨⟨Z352,Z4318,(R (R Z7468 u13 13) u41 41),Z352⟩,⟨(R (R Z1514 u85 85) u89 89),Z5368,(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R (R Z2317 u13 13) u41 41),Z6084,(R (R Z2317 u13 13) u41 41),(R (R Z2317 u13 13) u41 41)⟩,⟨Z3322,(R Z6907 u10 10),Z3322,Z3322⟩⟩,⟨⟨(R (R Z745 u11 11) u13 13),Z4602,(R Z7781 u41 41),(R (R Z745 u11 11) u13 13)⟩,⟨(R u96 Z1658 96),Z5547,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2520 113),(R (R Z6264 u11 11) u75 75),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3559,(R (R Z7054 u11 11) u75 75),Z3559,Z3559⟩⟩,⟨⟨(R Z1040 u83 83),(R Z4848 u127 127),(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨(R (R Z1892 u33 33) u53 53),Z5745,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨(R u55 Z2793 55),(R Z6541 u41 41),(R u55 Z2793 55),(R u55 Z2793 55)⟩,⟨Z3810,(R (R Z7192 u10 10) u13 13),Z3810,Z3810⟩⟩⟩,⟨⟨⟨Z247,Z4126,(R (R Z7367 u11 11) u75 75),Z247⟩,⟨(R u25 Z1312 25),(R Z5164 u127 127),(R u25 Z1312 25),(R u25 Z1312 25)⟩,⟨Z2170,Z5934,Z2170,Z2170⟩,⟨Z3111,(R (R Z6780 u13 13) u83 83),Z3111,Z3111⟩⟩,⟨⟨Z498,Z4390,(R (R Z7494 u41 41) u83 83),Z498⟩,⟨(R u96 Z1548 96),(R Z5409 u124 124),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R Z2345 u110 110),Z6130,(R Z2345 u110 110),(R Z2345 u110 110)⟩,⟨Z3384,(R Z6936 u13 13),Z3384,Z3384⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4702,(R Z7825 u41 41),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z5576 u127 127),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R (R Z2626 u83 83) u119 119),(R Z6309 u13 13),(R (R Z2626 u83 83) u119 119),(R (R Z2626 u83 83) u119 119)⟩,⟨Z3637,(R Z7077 u13 13),Z3637,Z3637⟩⟩,⟨⟨Z1114,Z4913,Z1114,Z1114⟩,⟨Z1925,(R Z5773 u127 127),Z1925,Z1925⟩,⟨Z2866,Z6592,Z2866,Z2866⟩,⟨Z3852,(R (R (R Z7220 u10 10) u41 41) u83 83),Z3852,Z3852⟩⟩⟩,⟨⟨⟨Z289,Z4202,(R (R Z7395 u11 11) u75 75),Z289⟩,⟨(R u25 Z1362 25),Z5213,(R u25 Z1362 25),(R u25 Z1362 25)⟩,⟨Z2223,Z5998,Z2223,Z2223⟩,⟨(R Z3156 u121 121),(R Z6817 u83 83),(R Z3156 u121 121),(R Z3156 u121 121)⟩⟩,⟨⟨(R Z616 u75 75),Z4462,Z7552,(R Z616 u75 75)⟩,⟨(R u32 Z1579 32),(R Z5463 u127 127),(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2405 48),(R (R (R Z6172 u10 10) u11 11) u75 75),(R u48 Z2405 48),(R u48 Z2405 48)⟩,⟨Z3454,(R (R Z6964 u41 41) u83 83),Z3454,Z3454⟩⟩,⟨⟨(R (R Z932 u66 66) u114 114),Z4737,(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨Z1813,(R Z5646 u127 127),Z1813,Z1813⟩,⟨Z2664,(R Z6350 u83 83),Z2664,Z2664⟩,⟨Z3668,Z7129,Z3668,Z3668⟩⟩,⟨⟨(R u21 Z1149 21),(R Z4951 u127 127),(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨(R (R Z1971 u104 104) u110 110),(R Z5801 u127 127),(R (R Z1971 u104 104) u110 110),(R (R Z1971 u104 104) u110 110)⟩,⟨Z2959,Z6656,Z2959,Z2959⟩,⟨Z3877,(R (R Z7272 u10 10) u41 41),Z3877,Z3877⟩⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z4038 u124 124),(R (R (R Z7302 u11 11) u13 13) u75 75),Z158⟩,⟨(R u32 Z1212 32),(R Z5041 u127 127),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R Z2025 u104 104),(R (R Z5836 u124 124) u127 127),(R Z2025 u104 104),(R Z2025 u104 104)⟩,⟨Z3012,(R (R Z6732 u11 11) u75 75),Z3012,Z3012⟩⟩,⟨⟨Z335,Z4270,(R (R Z7446 u13 13) u41 41),Z335⟩,⟨(R u96 Z1444 96),(R Z5312 u127 127),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R u48 Z2260 48),Z6048,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R u55 Z3228 55),(R (R Z6885 u11 11) u75 75),(R u55 Z3228 55),(R u55 Z3228 55)⟩⟩,⟨⟨(R Z695 u13 13),Z4546,Z7745,(R Z695 u13 13)⟩,⟨(R u96 Z1646 96),Z5526,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2475 112),(R (R (R Z6241 u11 11) u75 75) u83 83),(R u112 Z2475 112),(R u112 Z2475 112)⟩,⟨Z3509,(R (R (R Z7037 u10 10) u11 11) u75 75),Z3509,Z3509⟩⟩,⟨⟨Z1015,Z4782,Z1015,Z1015⟩,⟨Z1853,(R Z5716 u127 127),Z1853,Z1853⟩,⟨Z2768,(R Z6425 u83 83),Z2768,Z2768⟩,⟨Z3764,(R (R (R (R Z7175 u10 10) u11 11) u75 75) u83 83),Z3764,Z3764⟩⟩⟩,⟨⟨⟨(R Z188 u66 66),Z4080,(R (R (R Z7327 u11 11) u75 75) u83 83),(R Z188 u66 66)⟩,⟨Z1250,(R Z5087 u127 127),Z1250,Z1250⟩,⟨(R (R Z2133 u73 73) u121 121),(R Z5866 u124 124),(R (R Z2133 u73 73) u121 121),(R (R Z2133 u73 73) u121 121)⟩,⟨Z3060,(R Z6761 u10 10),Z3060,Z3060⟩⟩,⟨⟨Z378,Z4334,(R (R Z7473 u13 13) u41 41),Z378⟩,⟨Z1519,Z5374,Z1519,Z1519⟩,⟨Z2333,(R Z6104 u10 10),Z2333,Z2333⟩,⟨Z3333,(R (R (R Z6917 u11 11) u13 13) u75 75),Z3333,Z3333⟩⟩,⟨⟨Z764,(R Z4618 u127 127),(R Z7797 u41 41),Z764⟩,⟨(R u113 (R u65 Z1705 65) 113),Z5553,(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u49 Z2577 49),(R (R Z6272 u11 11) u75 75),(R u49 Z2577 49),(R u49 Z2577 49)⟩,⟨Z3569,(R (R (R Z7061 u11 11) u41 41) u75 75),Z3569,Z3569⟩⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z4875 u127 127),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1899,(R Z5749 u127 127),Z1899,Z1899⟩,⟨(R u55 Z2797 55),Z6548,(R u55 Z2797 55),(R u55 Z2797 55)⟩,⟨Z3823,(R (R Z7199 u10 10) u13 13),Z3823,Z3823⟩⟩⟩,⟨⟨⟨Z267,Z4142,(R (R Z7371 u11 11) u75 75),Z267⟩,⟨Z1348,Z5179,Z1348,Z1348⟩,⟨Z2177,Z5954,Z2177,Z2177⟩,⟨Z3121,(R Z6787 u13 13),Z3121,Z3121⟩⟩,⟨⟨(R (R Z507 u66 66) u73 73),(R Z4410 u124 124),(R Z7500 u83 83),(R (R Z507 u66 66) u73 73)⟩,⟨(R u96 Z1558 96),Z5413,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2351 48),Z6136,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3394,(R Z6941 u13 13),Z3394,Z3394⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4716,(R Z7832 u41 41),(R u112 (R u96 Z823 96) 112)⟩,⟨(R (R Z1788 u3 3) u33 33),Z5582,(R (R Z1788 u3 3) u33 33),(R (R Z1788 u3 3) u33 33)⟩,⟨Z2636,(R Z6317 u13 13),Z2636,Z2636⟩,⟨Z3644,Z7087,Z3644,Z3644⟩⟩,⟨⟨Z1137,Z4921,Z1137,Z1137⟩,⟨Z1931,Z5781,Z1931,Z1931⟩,⟨(R (R Z2891 u104 104) u119 119),Z6606,(R (R Z2891 u104 104) u119 119),(R (R Z2891 u104 104) u119 119)⟩,⟨Z3860,(R (R Z7226 u10 10) u83 83),Z3860,Z3860⟩⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4212,(R Z7401 u13 13),(R Z296 u66 66)⟩,⟨(R (R Z1408 u83 83) u89 89),Z5226,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2232,Z6012,Z2232,Z2232⟩,⟨Z3164,Z6850,Z3164,Z3164⟩⟩,⟨⟨Z652,Z4478,(R (R Z7590 u41 41) u83 83),Z652⟩,⟨(R u96 Z1599 96),Z5476,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2410 48),(R (R Z6184 u10 10) u83 83),(R u48 Z2410 48),(R u48 Z2410 48)⟩,⟨Z3460,(R Z6969 u83 83),Z3460,Z3460⟩⟩,⟨⟨Z943,Z4747,Z943,Z943⟩,⟨Z1818,Z5668,Z1818,Z1818⟩,⟨(R Z2677 u114 114),Z6368,(R Z2677 u114 114),(R Z2677 u114 114)⟩,⟨Z3708,(R Z7145 u41 41),Z3708,Z3708⟩⟩,⟨⟨(R u21 Z1160 21),Z4960,(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨Z1977,(R Z5808 u124 124),Z1977,Z1977⟩,⟨(R Z2970 u50 50),Z6668,(R Z2970 u50 50),(R Z2970 u50 50)⟩,⟨Z3883,(R (R Z7277 u10 10) u41 41),Z3883,Z3883⟩⟩⟩⟩,⟨⟨⟨⟨(R (R Z164 u2 2) u3 3),Z4054,(R (R Z7310 u11 11) u75 75),(R (R Z164 u2 2) u3 3)⟩,⟨(R u32 Z1219 32),(R (R Z5055 u124 124) u127 127),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u48 Z2032 48),Z5848,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3020,Z6743,Z3020,Z3020⟩⟩,⟨⟨Z344,Z4286,(R Z7451 u13 13),Z344⟩,⟨(R u96 Z1456 96),Z5334,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u112 Z2275 112),Z6062,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6894 u41 41),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨Z705,Z4562,(R Z7752 u41 41),Z705⟩,⟨(R u96 Z1650 96),Z5533,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 (R (R Z2487 u104 104) u110 110) 112),(R (R Z6253 u11 11) u75 75),(R u112 (R (R Z2487 u104 104) u110 110) 112),(R u112 (R (R Z2487 u104 104) u110 110) 112)⟩,⟨Z3515,(R Z7045 u10 10),Z3515,Z3515⟩⟩,⟨⟨Z1030,Z4805,Z1030,Z1030⟩,⟨Z1860,Z5727,Z1860,Z1860⟩,⟨Z2776,(R Z6437 u83 83),Z2776,Z2776⟩,⟨Z3771,(R (R (R (R Z7181 u10 10) u11 11) u41 41) u75 75),Z3771,Z3771⟩⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4098,(R (R Z7353 u11 11) u75 75),(R Z193 u66 66)⟩,⟨(R u25 (R u9 Z1260 9) 25),(R Z5114 u127 127),(R u25 (R u9 Z1260 9) 25),(R u25 (R u9 Z1260 9) 25)⟩,⟨Z2150,(R (R Z5870 u124 124) u127 127),Z2150,Z2150⟩,⟨Z3074,(R (R Z6769 u11 11) u75 75),Z3074,Z3074⟩⟩,⟨⟨Z385,(R Z4358 u124 124),(R Z7478 u13 13),Z385⟩,⟨(R u32 Z1530 32),(R Z5379 u124 124),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2337,(R Z6110 u13 13),Z2337,Z2337⟩,⟨Z3341,(R (R (R Z6925 u11 11) u41 41) u75 75),Z3341,Z3341⟩⟩,⟨⟨(R Z772 u75 75),(R Z4638 u124 124),(R Z7802 u41 41),(R Z772 u75 75)⟩,⟨(R (R Z1734 u2 2) u33 33),(R Z5558 u127 127),(R (R Z1734 u2 2) u33 33),(R (R Z1734 u2 2) u33 33)⟩,⟨(R u55 (R u49 Z2587 49) 55),(R (R Z6284 u11 11) u75 75),(R u55 (R u49 Z2587 49) 55),(R u55 (R u49 Z2587 49) 55)⟩,⟨Z3616,(R (R Z7066 u11 11) u75 75),Z3616,Z3616⟩⟩,⟨⟨(R u21 Z1096 21),Z4899,(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1906,Z5755,Z1906,Z1906⟩,⟨(R u55 (R Z2810 u53 53) 55),Z6568,(R u55 (R Z2810 u53 53) 55),(R u55 (R Z2810 u53 53) 55)⟩,⟨Z3828,(R Z7206 u10 10),Z3828,Z3828⟩⟩⟩,⟨⟨⟨Z275,(R Z4178 u124 124),(R (R (R Z7377 u11 11) u41 41) u75 75),Z275⟩,⟨Z1353,(R Z5187 u124 124),Z1353,Z1353⟩,⟨(R Z2184 u110 110),(R Z5964 u10 10),(R Z2184 u110 110),(R Z2184 u110 110)⟩,⟨(R Z3131 u53 53),Z6797,(R Z3131 u53 53),(R Z3131 u53 53)⟩⟩,⟨⟨(R (R Z588 u10 10) u11 11),Z4426,Z7526,(R (R Z588 u10 10) u11 11)⟩,⟨Z1570,(R Z5417 u127 127),Z1570,Z1570⟩,⟨(R u48 Z2361 48),(R Z6144 u41 41),(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3432,Z6950,Z3432,Z3432⟩⟩,⟨⟨(R (R Z904 u2 2) u17 17),(R Z4724 u124 124),(R (R Z904 u2 2) u17 17),(R (R Z904 u2 2) u17 17)⟩,⟨Z1797,(R Z5586 u127 127),Z1797,Z1797⟩,⟨Z2647,(R Z6328 u13 13),Z2647,Z2647⟩,⟨Z3653,Z7092,Z3653,Z3653⟩⟩,⟨⟨Z1141,Z4926,Z1141,Z1141⟩,⟨Z1943,(R Z5785 u127 127),Z1943,Z1943⟩,⟨(R u49 (R u25 Z2902 25) 49),Z6624,(R u49 (R u25 Z2902 25) 49),(R u49 (R u25 Z2902 25) 49)⟩,⟨Z3864,(R Z7256 u10 10),Z3864,Z3864⟩⟩⟩,⟨⟨⟨Z308,Z4220,(R Z7406 u13 13),Z308⟩,⟨(R (R (R Z1412 u75 75) u83 83) u89 89),(R Z5257 u127 127),(R (R (R Z1412 u75 75) u83 83) u89 89),(R (R (R Z1412 u75 75) u83 83) u89 89)⟩,⟨(R Z2239 u75 75),Z6024,(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3181,Z6860,Z3181,Z3181⟩⟩,⟨⟨Z659,Z4498,(R Z7599 u83 83),Z659⟩,⟨(R u96 Z1604 96),Z5484,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u112 Z2431 112),(R (R Z6206 u10 10) u41 41),(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3465,Z6996,Z3465,Z3465⟩⟩,⟨⟨(R (R Z959 u3 3) u17 17),Z4760,(R (R Z959 u3 3) u17 17),(R (R Z959 u3 3) u17 17)⟩,⟨Z1828,Z5683,Z1828,Z1828⟩,⟨(R u113 Z2713 113),Z6380,(R u113 Z2713 113),(R u113 Z2713 113)⟩,⟨Z3716,(R Z7152 u41 41),Z3716,Z3716⟩⟩,⟨⟨(R u55 Z1167 55),Z4970,(R u55 Z1167 55),(R u55 Z1167 55)⟩,⟨Z1988,Z5812,Z1988,Z1988⟩,⟨(R (R (R Z2994 u114 114) u121 121) u124 124),Z6688,(R (R (R Z2994 u114 114) u121 121) u124 124),(R (R (R Z2994 u114 114) u121 121) u124 124)⟩,⟨Z3978,(R Z7284 u10 10),Z3978,Z3978⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36662 ok36662)
