import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s20741 : Store4 := (node (node (node (node (node (node (lf 1138821) (lf 1080958476085739564) (lf 1138821) (lf 1138821)) (node (lf 16711622825) (lf 135250735710246) (lf 16711622825) (lf 16711622825)) (lf 8389369885) (lf 3506497)) (node (node (lf 82209907356971112272592904) (lf 8855355999663247949896) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 9445588753034933305504) (lf 945840589646282760) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 8389533741) (lf 6862891436130552741904)) (node (node (lf 720662262378037388) (lf 141296639508488) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 8634058123378647646346) (lf 1044913185855143950) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 9298276040563618382004) (lf 6862999529118679597084)) (node (node (lf 3154436111) (lf 81366276644884) (lf 3154436111) (lf 3154436111)) (node (lf 1098997070630109380) (lf 945863679390810148) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69827243728991) (lf 8043744273325080887326))) (node (node (node (lf 40134926016521) (lf 9372026947921477763116) (lf 40134926016521) (lf 40134926016521)) (node (lf 4094124077) (lf 1157555959406379078) (lf 4094124077) (lf 4094124077)) (lf 761945) (lf 3473761)) (node (node (lf 99516071190661) (lf 8043735291414593568844) (lf 99516071190661) (lf 99516071190661)) (node (lf 125908377247941) (lf 111055640772616) (lf 125908377247941) (lf 125908377247941)) (lf 132507192090799) (lf 9297933711458680799248)) (node (node (lf 270353) (lf 141302814277640) (lf 270353) (lf 270353)) (node (lf 114362968260748) (lf 693635708891643924) (lf 114362968260748) (lf 114362968260748)) (lf 1117028513516011702) (lf 981870486714171420)) (node (node (lf 11879702697) (lf 1157532866709061658) (lf 11879702697) (lf 11879702697)) (node (lf 16577650887) (lf 1071964470836232230) (lf 16577650887) (lf 16577650887)) (lf 2105473) (lf 9371765736944066543656))) (node (node (node (lf 112709673787531) (lf 9298276001523035996206) (lf 112709673787531) (lf 112709673787531)) (node (lf 4228341791) (lf 1157562557281550418) (lf 4228341791) (lf 4228341791)) (lf 1876163) (lf 3539321)) (node (node (lf 14362591384) (lf 1144046255204073550) (lf 14362591384) (lf 14362591384)) (node (lf 57729259987013) (lf 693631310845132812) (lf 57729259987013) (lf 57729259987013)) (lf 1153054011328954544) (lf 7527046284777389129752)) (node (node (lf 57727112241161) (lf 891801246301208588) (lf 57727112241161) (lf 57727112241161)) (node (lf 7583965201) (lf 891797393312612378) (lf 7583965201) (lf 7583965201)) (lf 9445854497302006923448) (lf 9297933719155262193694)) (node (node (lf 64325255864357) (lf 10804838436) (lf 64325255864357) (lf 64325255864357)) (node (lf 14564368537) (lf 1098993765584617510) (lf 14564368537) (lf 14564368537)) (lf 3408145) (lf 8855392010868080934952))) (node (node (node (lf 2080514063) (lf 9372080996614564446262) (lf 2080514063) (lf 2080514063)) (node (lf 466993) (lf 76968364179464) (lf 466993) (lf 466993)) (lf 61579698176040) (lf 878304192388087836)) (node (node (lf 120407060603019) (lf 9372081016405773746266) (lf 120407060603019) (lf 120407060603019)) (node (lf 8560262142083443769540) (lf 1071933684510408716) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 68177774944340) (lf 8043492070646436053020)) (node (node (lf 1417261) (lf 141296773939214) (lf 1417261) (lf 1417261)) (node (lf 1089990970954113218) (lf 7748515301152875118618) (lf 1089990970954113218) (lf 1089990970954113218)) (lf 9372081034555501002938) (lf 837756397344473118)) (node (node (lf 3825655861) (lf 141303619682340) (lf 3825655861) (lf 3825655861)) (lf 138003407855819) (lf 3359007) (lf 9297942734051098345516)))) (node (node (node (node (lf 13221601413) (lf 9150539918246993887276) (lf 13221601413) (lf 13221601413)) (node (lf 8254890043) (lf 1157533969039278148) (lf 8254890043) (lf 8254890043)) (lf 6376087583) (lf 3424585)) (node (node (lf 97316511015053) (lf 1117002666804363336) (lf 97316511015053) (lf 97316511015053)) (node (lf 1728707) (lf 1125984577425457160) (lf 1728707) (lf 1728707)) (lf 8322416684) (lf 6862900443329807499280)) (node (node (lf 34636696870927) (lf 2416189448) (lf 34636696870927) (lf 34636696870927)) (node (lf 5167996997) (lf 891790796242862094) (lf 5167996997) (lf 5167996997)) (lf 2023543) (lf 7379535384781250838556)) (node (node (lf 7449468943) (lf 1157540562887917588) (lf 7449468943) (lf 7449468943)) (node (lf 1761367) (lf 1071965570347876388) (lf 1761367) (lf 1761367)) (lf 69826975227999) (lf 9371927861033094037534))) (node (node (node (lf 13624254603) (lf 8043618181331607306286) (lf 13624254603) (lf 13624254603)) (node (lf 8389107765) (lf 945866983227408458) (lf 8389107765) (lf 8389107765)) (lf 1827033) (lf 3375473)) (node (node (lf 117108525670533) (lf 8855401037858544992332) (lf 117108525670533) (lf 117108525670533)) (node (lf 8412634141899923931268) (lf 134148203528200) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144046262788374702) (lf 8043618164838932889616)) (node (node (lf 1319057) (lf 141303753916424) (lf 1319057) (lf 1319057)) (node (lf 52232104534087) (lf 909808493555646484) (lf 52232104534087) (lf 52232104534087)) (lf 66528440393817) (lf 9150566931048665137180)) (node (node (lf 16174686381) (lf 945844442769276954) (lf 16174686381) (lf 16174686381)) (node (lf 5973401625) (lf 909835981346619430) (lf 5973401625) (lf 5973401625)) (lf 1056881) (lf 9150422822457658785832))) (node (node (node (lf 86321394720901) (lf 8043618184630142189620) (lf 86321394720901) (lf 86321394720901)) (node (lf 4228243487) (lf 1126027460996972648) (lf 4228243487) (lf 4228243487)) (lf 133056612303042) (lf 3473789)) (node (node (lf 10330573028833030774804) (lf 9298239993616737894484) (lf 10330573028833030774804) (lf 10330573028833030774804)) (node (lf 48933166948361) (lf 76968364376076) (lf 48933166948361) (lf 48933166948361)) (lf 2007283) (lf 9298275989428408090648)) (node (node (lf 89464347826477860678582280) (lf 1157540562351046668) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 16174948497) (lf 1071941381091786778) (lf 16174948497) (lf 16174948497)) (lf 69827377979451) (lf 8855220868584682405918)) (node (node (lf 12416622741) (lf 107762944606244) (lf 12416622741) (lf 12416622741)) (node (lf 51133398278219) (lf 1126027458379579430) (lf 51133398278219) (lf 51133398278219)) (lf 3522833) (lf 9371927866530652176424))) (node (node (node (lf 43433863667727) (lf 981886979388588090) (lf 43433863667727) (lf 43433863667727)) (node (lf 1564849) (lf 891790796242665480) (lf 1564849) (lf 1564849)) (lf 136905372803241) (lf 107212987547678)) (node (node (lf 981886983952629915) (lf 9372081032898448162936) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1663051) (lf 7748515293456293724172) (lf 1663051) (lf 1663051)) (lf 139104664576213) (lf 9371657643955939688476)) (node (node (lf 499757) (lf 909815644944941070) (lf 499757) (lf 499757)) (node (lf 64327672045651) (lf 9224263834251578359834) (lf 64327672045651) (lf 64327672045651)) (lf 2072701) (lf 8855274911780210950174)) (node (node (lf 3825639449) (lf 107756703236129) (lf 3825639449) (lf 3825639449)) (lf 1126021967331868874) (lf 3522857) (lf 7527109346167288709164)))) (node (node (node (node (lf 581641) (lf 9150548925446248644652) (lf 581641) (lf 581641)) (node (lf 67624193450011) (lf 1157552660737228868) (lf 67624193450011) (lf 67624193450011)) (lf 6375989279) (lf 3539279)) (node (node (lf 1220629) (lf 9150566955237920948296) (lf 1220629) (lf 1220629)) (node (lf 5100863557) (lf 111055640756232) (lf 5100863557) (lf 5100863557)) (lf 69826572574799) (lf 9297870661063897497616)) (node (node (lf 86441664369572614550798350) (lf 8657354760) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 51132458639373) (lf 1071934784022036494) (lf 51132458639373) (lf 51132458639373)) (lf 65978684325942) (lf 7896044218846057807900)) (node (node (lf 1071961176731410574) (lf 1157559254585868308) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 14564384979) (lf 1044950569250865188) (lf 14564384979) (lf 14564384979)) (lf 115457138711704186634616894) (lf 9372080983420424912926))) (node (node (node (lf 1155085) (lf 8855337970971087274030) (lf 1155085) (lf 1155085)) (node (lf 12685107357) (lf 1157555959674814538) (lf 12685107357) (lf 12685107357)) (lf 1777873) (lf 3506545)) (node (node (lf 954862087519273109) (lf 9298239989218691383372) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 5302198343) (lf 1071964470836232200) (lf 5302198343) (lf 5302198343)) (lf 1974385) (lf 5829873772398985314328)) (node (node (lf 3489988645) (lf 1157506477490077708) (lf 3489988645) (lf 3489988645)) (node (lf 61028197556239) (lf 891794094777745428) (lf 61028197556239) (lf 61028197556239)) (lf 66528306077785) (lf 9372080982320913285148)) (node (node (lf 16308953269) (lf 1071945232335880218) (lf 16308953269) (lf 16308953269)) (node (lf 8120901705) (lf 1098987168514752550) (lf 8120901705) (lf 8120901705)) (lf 2105585) (lf 8043681228427855724584))) (node (node (node (lf 112710479093893) (lf 9298276004821570879540) (lf 112710479093893) (lf 112710479093893)) (node (lf 12819292335) (lf 1126030759531855982) (lf 12819292335) (lf 12819292335)) (lf 134155989721284) (lf 3383707)) (node (node (lf 972878685320454292) (lf 9372026971011221946454) (lf 972878685320454292) (lf 972878685320454292)) (node (lf 99135754527527676485861384) (lf 945832893064970252) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 16846315731) (lf 6420178592157042720796)) (node (node (lf 15570698409) (lf 1157560353560641548) (lf 15570698409) (lf 15570698409)) (node (lf 5772050515) (lf 891797393312628762) (lf 5772050515) (lf 5772050515)) (lf 69277487677498) (lf 8043591150937750011934)) (node (node (lf 1098981675520925844) (lf 108862456250404) (lf 1098981675520925844) (lf 1098981675520925844)) (node (lf 52232909905995) (lf 8560181070686570725444) (lf 52232909905995) (lf 52232909905995)) (lf 3490073) (lf 9298275998224501112872))) (node (node (node (lf 95668115996815) (lf 9150566947541339553850) (lf 95668115996815) (lf 95668115996815)) (node (lf 1548449) (lf 81366276538376) (lf 1548449) (lf 1548449)) (lf 1117024664621449384) (lf 1144021519950659638)) (node (node (lf 15944730714125) (lf 141300398063649) (lf 15944730714125) (lf 15944730714125)) (node (lf 6040420427) (lf 666610812726706190) (lf 6040420427) (lf 6040420427)) (lf 139104933028021) (lf 7527046286976412385308)) (node (node (lf 11812577420) (lf 1157555955648282638) (lf 11812577420) (lf 11812577420)) (node (lf 64327135043605) (lf 115454224154660) (lf 64327135043605) (lf 64327135043605)) (lf 8389615677) (lf 8043681222930297585694)) (node (node (lf 8120639513) (lf 108860308766758) (lf 8120639513) (lf 8120639513)) (lf 1126020317460381850) (lf 3424567) (lf 7896107278036934131756)))) (node (node (node (node (lf 1677860873) (lf 9298140892434703007788) (lf 1677860873) (lf 1677860873)) (node (lf 12819325083) (lf 1157562556342026308) (lf 12819325083) (lf 12819325083)) (lf 17114587351) (lf 3539291)) (node (node (lf 46732801187861) (lf 9372062992111659581512) (lf 46732801187861) (lf 46732801187861)) (node (lf 125907840344261) (lf 134148203511816) (lf 125907840344261) (lf 125907840344261)) (lf 69276749652046) (lf 6862963493724590800912)) (node (node (lf 1318945) (lf 111061479538696) (lf 1318945) (lf 1318945)) (node (lf 114912724082829) (lf 7305793436785970806798) (lf 114912724082829) (lf 114912724082829)) (lf 136905775308983) (lf 9297996768450533867548)) (node (node (lf 3288702993) (lf 84664945745946) (lf 3288702993) (lf 3288702993)) (node (lf 135804116164807) (lf 1071984262045827108) (lf 135804116164807) (lf 135804116164807)) (lf 140204578824415) (lf 8043555127638289121320))) (node (node (node (lf 42334217805837) (lf 1135002771931119662) (lf 42334217805837) (lf 42334217805837)) (node (lf 12684992669) (lf 1157552661676752978) (lf 12684992669) (lf 12684992669)) (lf 1712289) (lf 3424633)) (node (node (lf 14429708441) (lf 1080980466318344270) (lf 14429708441) (lf 14429708441)) (node (lf 117661167575234) (lf 9224011624975863758860) (lf 117661167575234) (lf 117661167575234)) (lf 7584161841) (lf 6862900447727854010392)) (node (node (lf 29689901285415) (lf 141296639705100) (lf 29689901285415) (lf 29689901285415)) (node (lf 5436465169) (lf 1098959680723795988) (lf 5436465169) (lf 5436465169)) (lf 136905775554793) (lf 6862963501421172195358)) (node (node (lf 16241868980) (lf 1157560354500165658) (lf 16241868980) (lf 16241868980)) (node (lf 14564384969) (lf 1044946171204288550) (lf 14564384969) (lf 14564384969)) (lf 3514795) (lf 8855355982071061905448))) (node (node (node (lf 7527046286980976582794) (lf 9371864823832450269238) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 516157) (lf 1126035157578367094) (lf 516157) (lf 516157)) (lf 62129453998121) (lf 3506559)) (node (node (lf 50031738724379) (lf 9298239996915272777818) (lf 50031738724379) (lf 50031738724379)) (node (lf 128107132035271) (lf 891789696731234316) (lf 128107132035271) (lf 128107132035271)) (lf 68727597867093) (lf 7526983236581629083676)) (node (node (lf 3892690988) (lf 1157509776159227918) (lf 3892690988) (lf 3892690988)) (node (lf 133605361361107) (lf 1098962979258679322) (lf 133605361361107) (lf 133605361361107)) (lf 140204578857179) (lf 9297978755151535980574)) (node (node (lf 1396149973103861798) (lf 141301337702436) (lf 1396149973103861798) (lf 1396149973103861798)) (lf 67626072694811) (lf 3440925) (lf 7527055302971760164908))) (node (node (node (lf 26939175854093) (lf 9372026955618059157562) (lf 26939175854093) (lf 26939175854093)) (node (lf 2105529) (lf 84664945688584) (lf 2105529) (lf 2105529)) (lf 16040943819) (lf 6420151563962208682000)) (node (node (lf 85837127663781805736280076) (lf 141303619682337) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 129206375243915) (lf 8559982882616152113166) (lf 129206375243915) (lf 129206375243915)) (lf 139104664330421) (lf 6862972507520915324956)) (node (node (lf 1433647) (lf 1157560353694859278) (lf 1433647) (lf 1433647)) (node (lf 134704470319301) (lf 135247849373732) (lf 134704470319301) (lf 134704470319301)) (lf 140754468946108) (lf 981871586225799198)) (node (node (lf 16711622839) (lf 141301337702438) (lf 16711622839) (lf 16711622839)) (lf 6241869853) (lf 3375425) (lf 8855355984270085161004))))) (node (node (node (node (node (lf 1597579) (lf 1135001672419491884) (lf 1597579) (lf 1597579)) (node (lf 16711622809) (lf 141303753916454) (lf 16711622809) (lf 16711622809)) (lf 6376087639) (lf 3522881)) (node (node (lf 82209907429036952849072140) (lf 9150503904843137646664) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 1614019) (lf 1044919782924828680) (lf 1614019) (lf 1614019)) (lf 7583932461) (lf 702640711941718032)) (node (node (lf 846764701413228692) (lf 88520215609352) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 1053962173196812426) (lf 1071934784022020110) (lf 1053962173196812426) (lf 1053962173196812426)) (lf 9150688575524852891828) (lf 8043591149838238384156)) (node (node (lf 7449468967) (lf 1157532866306408468) (lf 7449468967) (lf 7449468967)) (node (lf 972894631594852500) (lf 1044942872669356068) (lf 972894631594852500) (lf 972894631594852500)) (lf 69827243728959) (lf 8855419026968287068190))) (node (node (node (lf 40134926082057) (lf 9298276000423524368428) (lf 40134926082057) (lf 40134926082057)) (node (lf 4094124061) (lf 1157559257941311558) (lf 4094124061) (lf 4094124061)) (lf 1056857) (lf 3490145)) (node (node (lf 117108257235077) (lf 8855392030659290234956) (lf 117108257235077) (lf 117108257235077)) (node (lf 117111747289221) (lf 115454224154632) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735727) (lf 7379481334988652527632)) (node (node (lf 1319071) (lf 141303216979976) (lf 1319071) (lf 1319071)) (node (lf 114362968211596) (lf 693635709025861652) (lf 114362968211596) (lf 114362968211596)) (lf 1144050661371592886) (lf 8043735265026314502172)) (node (node (lf 11879702673) (lf 1157533966220705818) (lf 11879702673) (lf 11879702673)) (node (lf 9076798002144061571270) (lf 1098986069003108390) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 1056895) (lf 7379535391378320605224))) (node (node (node (lf 95118293049483) (lf 9372062977818008420398) (lf 95118293049483) (lf 95118293049483)) (node (lf 8523341883) (lf 1157555961688080488) (lf 8523341883) (lf 8523341883)) (lf 1990891) (lf 3375485)) (node (node (lf 117659959279768) (lf 1135043453861691470) (lf 117659959279768) (lf 117659959279768)) (node (lf 40136939708425) (lf 693631310979350540) (lf 40136939708425) (lf 40136939708425)) (lf 16577896691) (lf 9371765728147973521432)) (node (node (lf 26940786647049) (lf 1157533965281181708) (lf 26940786647049) (lf 26940786647049)) (node (lf 14027432137) (lf 909811792090529818) (lf 14027432137) (lf 14027432137)) (lf 9445854496202495295672) (lf 9371720695450234617886)) (node (node (lf 64324987297813) (lf 8657354788) (lf 64324987297813) (lf 64324987297813)) (node (lf 14564270233) (lf 1126015363751493670) (lf 14564270233) (lf 14564270233)) (lf 3440913) (lf 8855419032465845207080))) (node (node (node (lf 25840603766799) (lf 8043681238323460374586) (lf 25840603766799) (lf 25840603766799)) (node (lf 96718788214909369626001440) (lf 1125976880843948040) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132506789388489) (lf 981891931620196380)) (node (node (lf 120409073885339) (lf 9298276037806919712880) (lf 120409073885339) (lf 120409073885339)) (node (lf 972891882211819716) (lf 1098955282677284876) (lf 972891882211819716) (lf 972891882211819716)) (lf 68177774944308) (lf 8855148809891132719132)) (node (node (lf 401453) (lf 882794047180668942) (lf 401453) (lf 401453)) (node (lf 1744981) (lf 8560172040397571784730) (lf 1744981) (lf 1744981)) (lf 9372081034554964132026) (lf 7822257243650597011486)) (node (node (lf 3825655833) (lf 141303753916452) (lf 3825655833) (lf 3825655833)) (lf 120410684874907) (lf 3408159) (lf 9371729710346070769708)))) (node (node (node (node (lf 13221666949) (lf 9298113870836938735660) (lf 13221666949) (lf 13221666949)) (node (lf 67624059232283) (lf 909834887673495620) (lf 67624059232283) (lf 67624059232283)) (lf 8523604055) (lf 3457353)) (node (node (lf 7674638256168252850316) (lf 1135017065582280776) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 1613893) (lf 2550431752) (lf 1613893) (lf 1613893)) (lf 7516815404) (lf 7526983229984559317008)) (node (node (lf 52228882915343) (lf 10804822024) (lf 52228882915343) (lf 52228882915343)) (node (lf 42336231399437) (lf 909805195020779534) (lf 42336231399437) (lf 42336231399437)) (lf 69827109511255) (lf 7527109337371195686940)) (node (node (lf 91277957943850287122137102) (lf 1157552657516003348) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 65426915254355) (lf 945866977925742628) (lf 65426915254355) (lf 65426915254355)) (lf 69826975227967) (lf 9298239963929923944478))) (node (node (node (lf 10403045515) (lf 9297996778346138517550) (lf 10403045515) (lf 10403045515)) (node (lf 4094009373) (lf 1157540566511796298) (lf 4094009373) (lf 4094009373)) (lf 1827025) (lf 3408241)) (node (node (lf 117110136348821) (lf 8855419052257054507084) (lf 117110136348821) (lf 117110136348821)) (node (lf 8412670170696942895236) (lf 135247849373704) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 131957436268718) (lf 918813494055895056)) (node (node (lf 29140078370853) (lf 137449758998536) (lf 29140078370853) (lf 29140078370853)) (node (lf 61028197556295) (lf 1044916484390027284) (lf 61028197556295) (lf 61028197556295)) (lf 66528440393785) (lf 9298140883638609985564)) (node (node (lf 16174686377) (lf 1157540563290570778) (lf 16174686377) (lf 16174686377)) (node (lf 5973385289) (lf 945864778902454310) (lf 5973385289) (lf 5973385289)) (lf 2105599) (lf 9297996775047603634216))) (node (node (node (lf 112709673787525) (lf 7822338320538517733428) (lf 112709673787525) (lf 112709673787525)) (node (lf 8523341855) (lf 1157562558757945448) (lf 8523341855) (lf 8523341855)) (lf 16443580645) (lf 3506557)) (node (node (lf 10330573028833030774792) (lf 9372026969911710318676) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 57729259970569) (lf 882782497342259212) (lf 57729259970569) (lf 57729259970569)) (lf 16846348531) (lf 9372080980121890029592)) (node (node (lf 89464347826477860678565896) (lf 1157552656979132428) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 1728595) (lf 1098962979258662938) (lf 1728595) (lf 1728595)) (lf 68727731871803) (lf 9297942726354516951070)) (node (node (lf 16443187381) (lf 107760797122596) (lf 16443187381) (lf 16443187381)) (node (lf 67626206978123) (lf 1099009158747635750) (lf 67626206978123) (lf 67626206978123)) (lf 3408153) (lf 9150666016837537234984))) (node (node (node (lf 783713206245908618) (lf 8043735281518988918842) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 1564833) (lf 1044913185854963720) (lf 1564833) (lf 1564833)) (lf 132506789159081) (lf 981891931754414110)) (node (node (lf 981886983818403978) (lf 88520216551438) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 50033081294923) (lf 8560181039900245147660) (lf 50033081294923) (lf 50033081294923)) (lf 139104664576181) (lf 6862945485923151052828)) (node (node (lf 368653) (lf 1157536164438687758) (lf 368653) (lf 368653)) (node (lf 64327135158341) (lf 107756703236132) (lf 64327135158341) (lf 64327135158341)) (lf 8389615733) (lf 9150422816960100646942)) (node (node (lf 8120639541) (lf 141300398063654) (lf 8120639541) (lf 8120639541)) (lf 999919527894007962) (lf 3359023) (lf 8043618180232095678508)))) (node (node (node (node (lf 319503) (lf 9298122878036193493036) (lf 319503) (lf 319503)) (node (lf 8254873627) (lf 1157555959272161348) (lf 8254873627) (lf 8254873627)) (lf 8523603999) (lf 3391829)) (node (node (lf 29139004497941) (lf 9298239987019668127816) (lf 29139004497941) (lf 29139004497941)) (node (lf 5637734469) (lf 115454224138248) (lf 5637734469) (lf 5637734469)) (lf 69826572574767) (lf 9371657637358869921808)) (node (node (lf 10551960982613844549646) (lf 141300398063624) (lf 10551960982613844549646) (lf 10551960982613844549646)) (node (lf 5167947789) (lf 1098956382188912654) (lf 5167947789) (lf 5167947789)) (lf 69277219209270) (lf 8043618171436002656284)) (node (node (lf 3288719401) (lf 1157562553120800788) (lf 3288719401) (lf 3288719401)) (node (lf 14564384967) (lf 1071972167417741348) (lf 14564384967) (lf 14564384967)) (lf 115457138711704186097745982) (lf 7379472340983537303592))) (node (node (node (lf 24740957921293) (lf 9371846805035894243374) (lf 24740957921293) (lf 24740957921293)) (node (lf 16980091067) (lf 1157559258209747018) (lf 16980091067) (lf 16980091067)) (lf 2105561) (lf 3539313)) (node (node (lf 954862087250813060) (lf 9372026965513663807564) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 5839069255) (lf 1107994367903711240) (lf 5839069255) (lf 5839069255)) (lf 7584211049) (lf 6198808653873847435288)) (node (node (lf 3490021413) (lf 725164211797442572) (lf 3490021413) (lf 3490021413)) (node (lf 100949364644900102929465358) (lf 909808493555662868) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 113643749955258445950812216) (lf 6862945487022662680606)) (node (node (lf 16308986037) (lf 1157555956453589018) (lf 16308986037) (lf 16308986037)) (node (lf 5973286937) (lf 1107994367903711270) (lf 5973286937) (lf 5973286937)) (lf 3416479) (lf 8855337967672552390696))) (node (node (node (lf 112711552835717) (lf 9372080995515052818484) (lf 112711552835717) (lf 112711552835717)) (node (lf 12819292319) (lf 1157562559160598638) (lf 12819292319) (lf 12819292319)) (lf 1908841) (lf 3408255)) (node (node (lf 1269787) (lf 9298276023513268551766) (lf 1269787) (lf 1269787)) (node (lf 114912455614661) (lf 1071933684510392332) (lf 114912455614661) (lf 114912455614661)) (lf 2056435) (lf 6641539521041959993372)) (node (node (lf 15570763945) (lf 1157562552583929868) (lf 15570763945) (lf 15570763945)) (node (lf 6040485971) (lf 909811792090546202) (lf 6040485971) (lf 6040485971)) (lf 140204713140467) (lf 8855247890182446678046)) (node (node (lf 1499191) (lf 108860308766756) (lf 1499191) (lf 1499191)) (node (lf 67626341195803) (lf 8781541999571487998020) (lf 67626341195803) (lf 67626341195803)) (lf 3522841) (lf 9372062974519473537064))) (node (node (node (lf 95668115988618) (lf 9298140900131284402234) (lf 95668115988618) (lf 95668115988618)) (node (lf 2105533) (lf 81366410756104) (lf 2105533) (lf 2105533)) (lf 1117020815994978472) (lf 981891933633462330)) (node (node (lf 51129237069845) (lf 141300800765985) (lf 51129237069845) (lf 51129237069845)) (node (lf 6040436811) (lf 693632410356760590) (lf 6040436811) (lf 6040436811)) (lf 136905641074869) (lf 8043555121041219354652)) (node (node (lf 103365905588364) (lf 1098966829294845966) (lf 103365905588364) (lf 103365905588364)) (node (lf 102762974726248130400632852) (lf 127550328455204) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 8389566557) (lf 918821190637289502)) (node (node (lf 12416639157) (lf 111061479538726) (lf 12416639157) (lf 12416639157)) (lf 6241869909) (lf 3359035) (lf 918828887218683948)))) (node (node (node (node (lf 4899086345) (lf 9371927868729675431980) (lf 4899086345) (lf 4899086345)) (node (lf 16845856923) (lf 1157536168196784198) (lf 16845856923) (lf 16845856923)) (lf 778329) (lf 3375457)) (node (node (lf 46182978256917) (lf 9372081006510169096264) (lf 46182978256917) (lf 46182978256917)) (node (lf 125908377215173) (lf 137447141048328) (lf 125908377215173) (lf 125908377215173)) (lf 69276749652014) (lf 7527046280379342618640)) (node (node (lf 270367) (lf 141300800765960) (lf 270367) (lf 270367)) (node (lf 112713566560397) (lf 8781532962685419290638) (lf 112713566560397) (lf 112713566560397)) (lf 140204310192311) (lf 9371783744745506291740)) (node (node (lf 3288670225) (lf 88521021112346) (lf 3288670225) (lf 3288670225)) (node (lf 14430134471) (lf 891820483057057830) (lf 14430134471) (lf 14430134471)) (lf 9445881521099733975230) (lf 8855211866882985787432))) (node (node (node (lf 24191134990349) (lf 9150666020136072118318) (lf 24191134990349) (lf 24191134990349)) (node (lf 16980091037) (lf 1157555960211685458) (lf 16980091037) (lf 16980091037)) (lf 1153043564894748832) (lf 3449251)) (node (node (lf 14429905049) (lf 1080983764853276750) (lf 14429905049) (lf 14429905049)) (node (lf 13423403202) (lf 666609713080860684) (lf 13423403202) (lf 13423403202)) (lf 111225898279995991730552880) (lf 8043492068447412797464)) (node (node (lf 1384489) (lf 88520081588236) (lf 1384489) (lf 1384489)) (node (lf 5436448841) (lf 1125981278890672148) (lf 5436448841) (lf 5436448841)) (lf 136905641238745) (lf 7527046288075924013086)) (node (node (lf 16241868982) (lf 1125988427864424474) (lf 16241868982) (lf 16241868982)) (node (lf 14564384921) (lf 1098989367538040870) (lf 14564384921) (lf 14564384921)) (lf 3547567) (lf 9298077839840896450600))) (node (node (node (lf 7527046286980775231620) (lf 9371900852629469298742) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 516153) (lf 1157562559697469558) (lf 516153) (lf 516153)) (lf 66527500509225) (lf 3539327)) (node (node (lf 50031738740763) (lf 9372026973210245202010) (lf 50031738740763) (lf 50031738740763)) (node (lf 128107668906183) (lf 909804095509151756) (lf 128107668906183) (lf 128107668906183)) (lf 68727597867061) (lf 711654508266242076)) (node (node (lf 376876) (lf 88520215789582) (lf 376876) (lf 376876)) (node (lf 981902380739748034) (lf 1107970178647638042) (lf 981902380739748034) (lf 981902380739748034)) (lf 138004481663163) (lf 9371765731446508404766)) (node (node (lf 1515703) (lf 127554154201124) (lf 1515703) (lf 1515703)) (lf 67626072629275) (lf 3473693) (lf 783720898397323308))) (node (node (node (lf 44531361898509) (lf 9298276008120105762874) (lf 44531361898509) (lf 44531361898509)) (node (lf 1450145) (lf 882790193923571720) (lf 1450145) (lf 1450145)) (lf 16846250187) (lf 5829873768000938803216)) (node (node (lf 85837127663781805736230924) (lf 141303753916449) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 1053962173263995074) (lf 78067876003854) (lf 1053962173263995074) (lf 1053962173263995074)) (lf 134705544077493) (lf 7527055294175667142684)) (node (node (lf 3288719399) (lf 1125988427059118094) (lf 3288719399) (lf 3288719399)) (node (lf 117112149942421) (lf 137447141064740) (lf 117112149942421) (lf 117112149942421)) (lf 140754468896956) (lf 1080950779504345118)) (node (node (lf 12416622761) (lf 141302814277670) (lf 12416622761) (lf 12416622761)) (lf 8389369941) (lf 3408193) (lf 9150503889449974857772))))) (node (node (node (node (node (lf 13020250244) (lf 1144008871808450604) (lf 13020250244) (lf 13020250244)) (node (lf 1531963) (lf 141304022384678) (lf 1531963) (lf 1531963)) (lf 6376087631) (lf 3547567)) (node (node (lf 82209907429036952849072136) (lf 9298077857433082495048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 1630403) (lf 1098962979258581000) (lf 1630403) (lf 1630403)) (lf 8389238829) (lf 8043483056850111528976)) (node (node (lf 846764701413228684) (lf 141296773742600) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 1679437) (lf 1098956382188896270) (lf 1679437) (lf 1679437)) (lf 9298262528114529304756) (lf 6863008536317934354460)) (node (node (lf 4228243471) (lf 909815645347594260) (lf 4228243471) (lf 4228243471)) (node (lf 1098997070630109332) (lf 1071964470836232228) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 69827243663455) (lf 9150566932148176764958))) (node (node (node (lf 9597722763) (lf 9372062976718496792620) (lf 9597722763) (lf 9597722763)) (node (lf 8389107771) (lf 1157560357452955718) (lf 8389107771) (lf 8389107771)) (lf 729121) (lf 3514795)) (node (node (lf 117110136316053) (lf 9150539935839179931724) (lf 117110136316053) (lf 117110136316053)) (node (lf 125907840311429) (lf 127550328455176) (lf 125907840311429) (lf 125907840311429)) (lf 140203773485231) (lf 7527055287578597376016)) (node (node (lf 1319069) (lf 141303619682312) (lf 1319069) (lf 1319069)) (node (lf 44535523139655) (lf 7305604288900155785236) (lf 44535523139655) (lf 44535523139655)) (lf 2039929) (lf 8855401011470265925660)) (node (node (lf 16174686383) (lf 909815645750247450) (lf 16174686383) (lf 16174686383)) (node (lf 5973401685) (lf 1107993268392067110) (lf 5973401685) (lf 5973401685)) (lf 1056893) (lf 8043618178033072422952))) (node (node (node (lf 112710479093899) (lf 9372080992216517935150) (lf 112710479093899) (lf 112710479093899)) (node (lf 4228309023) (lf 1157559260223012968) (lf 4228309023) (lf 4228309023)) (lf 1925315) (lf 3391869)) (node (node (lf 14362787998) (lf 1144050653250650190) (lf 14362787998) (lf 14362787998)) (node (lf 57729259986953) (lf 7748326142271943819276) (lf 57729259986953) (lf 57729259986953)) (lf 16846332147) (lf 8043618169236979400728)) (node (node (lf 57727112224777) (lf 909815644810723340) (lf 57727112224777) (lf 57727112224777)) (node (lf 16174948553) (lf 945840589646364698) (lf 16174948553) (lf 16174948553)) (lf 2056315) (lf 6862972508620426952734)) (node (node (lf 11363716799950966136852) (lf 17247289380) (lf 11363716799950966136852) (lf 11363716799950966136852)) (node (lf 16711884953) (lf 1071984262045827110) (lf 16711884953) (lf 16711884953)) (lf 3457297) (lf 9150566937645734903848))) (node (node (node (lf 43432789811215) (lf 9150485882748046737466) (lf 43432789811215) (lf 43432789811215)) (node (lf 1564861) (lf 78067741605896) (lf 1564861) (lf 1564861)) (lf 128108474212521) (lf 878297595452440606)) (node (node (lf 837756402579759242) (lf 9372063014101892137072) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1044953874766045382) (lf 1107962482066243596) (lf 1044953874766045382) (lf 1044953874766045382)) (lf 65978550091828) (lf 9150296715071022415900)) (node (node (lf 3020201997) (lf 891801246435426318) (lf 3020201997) (lf 3020201997)) (node (lf 48933972369477) (lf 8560181047596826542106) (lf 48933972369477) (lf 48933972369477)) (lf 9298289549712696230074) (lf 7896044219945569435678)) (node (node (lf 8120639543) (lf 137449758998564) (lf 8120639543) (lf 8120639543)) (lf 138003407855771) (lf 3490079) (lf 9297978762848117375020)))) (node (node (node (node (lf 122889) (lf 9371900847131911159852) (lf 122889) (lf 122889)) (node (lf 4228341787) (lf 1157536168062566468) (lf 4228341787) (lf 4228341787)) (lf 6376054815) (lf 3359055)) (node (node (lf 936845490254913678) (lf 1144024264971239496) (lf 936845490254913678) (lf 936845490254913678)) (node (lf 46734412161093) (lf 107756703219720) (lf 46734412161093) (lf 46734412161093)) (lf 8322121772) (lf 8043492064049366286352)) (node (node (lf 52231030431771) (lf 2550407176) (lf 52231030431771) (lf 52231030431771)) (node (lf 6241755211) (lf 945833992576614414) (lf 6241755211) (lf 6241755211)) (lf 66528440148023) (lf 837755297832845340)) (node (node (lf 104465417232526) (lf 1071945231933227028) (lf 104465417232526) (lf 104465417232526)) (node (lf 65427317907539) (lf 1071967769371164708) (lf 65427317907539) (lf 65427317907539)) (lf 115457138711704186634747998) (lf 9372026940224896368670))) (node (node (node (lf 13624270987) (lf 9371783754641110941742) (lf 13624270987) (lf 13624270987)) (node (lf 8389107757) (lf 1044946175029739594) (lf 8389107757) (lf 8389107757)) (lf 2105567) (lf 3457393)) (node (node (lf 810733705035423876) (lf 9298140910026889052236) (lf 810733705035423876) (lf 810733705035423876)) (node (lf 8412670172895966150788) (lf 137447141064712) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 139654084812974) (lf 9372026932528314974224)) (node (node (lf 28590255439909) (lf 141304022384648) (lf 28590255439909) (lf 28590255439909)) (node (lf 43435743043599) (lf 1071938082556903444) (lf 43435743043599) (lf 43435743043599)) (lf 66528440295513) (lf 9371927859933582409756)) (node (node (lf 16174686353) (lf 1044923634571608090) (lf 16174686353) (lf 16174686353)) (node (lf 8120901717) (lf 1044943972181000230) (lf 8120901717) (lf 8120901717)) (lf 2105597) (lf 9371783751342576058408))) (node (node (node (lf 112711552868493) (lf 9298239976024551850036) (lf 112711552868493) (lf 112711552868493)) (node (lf 12819325111) (lf 1157559260625666158) (lf 12819325111) (lf 12819325111)) (lf 15638241477) (lf 3539325)) (node (node (lf 84628054252200188107194376) (lf 9372081013107238862932) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 99135754527527676485877828) (lf 891789696731217932) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 16577880275) (lf 6198817663272125448220)) (node (node (lf 12349472937) (lf 1157555955514064908) (lf 12349472937) (lf 12349472937)) (node (lf 50033618231379) (lf 1125984577425539098) (lf 50033618231379) (lf 50033618231379)) (lf 69827243499579) (lf 9371729702649489375262)) (node (node (lf 12685058197) (lf 141300398063652) (lf 12685058197) (lf 12685058197)) (node (lf 51133398212635) (lf 1126030756914511910) (lf 51133398212635) (lf 51133398212635)) (lf 3424537) (lf 9298239969427482083368))) (node (node (node (lf 86871083442314) (lf 8043744288718243676218) (lf 86871083442314) (lf 86871083442314)) (node (lf 2105535) (lf 1098956382188716040) (lf 2105535) (lf 2105535)) (lf 136904835670185) (lf 1080971123556745246)) (node (node (lf 981886983952621706) (lf 88520619204628) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 49483258363979) (lf 9002902897670079692812) (lf 49483258363979) (lf 49483258363979)) (lf 139104933028069) (lf 8043537106642709839900)) (node (node (lf 3020201997) (lf 945844441963970574) (lf 3020201997) (lf 3020201997)) (node (lf 46734814781461) (lf 108856349081636) (lf 46734814781461) (lf 46734814781461)) (lf 68727732084797) (lf 9297996769550045495326)) (node (node (lf 3825541145) (lf 108856349081633) (lf 3825541145) (lf 3825541145)) (lf 1126021967331868826) (lf 3424565) (lf 9297996777246626889772)))) (node (node (node (node (lf 581647) (lf 8855419034664868462636) (lf 581647) (lf 581647)) (node (lf 11585104751533025091610) (lf 1157559257807093828) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 14967070935) (lf 3424597)) (node (node (lf 46731190542357) (lf 9372026963314640552008) (lf 46731190542357) (lf 46731190542357)) (node (lf 5637767237) (lf 127550328438792) (lf 5637767237) (lf 5637767237)) (lf 62129856700463) (lf 6420223621556246741008)) (node (node (lf 10671579279) (lf 108862456250376) (lf 10671579279) (lf 10671579279)) (node (lf 6241755149) (lf 1107963581577871374) (lf 6241755149) (lf 6241755149)) (lf 140204444672215) (lf 8855274910680699322396)) (node (node (lf 3288719377) (lf 84664811528218) (lf 3288719377) (lf 3288719377)) (node (lf 16577667287) (lf 1098993765584617508) (lf 16577667287) (lf 16577667287)) (lf 115457138711701987074490430) (lf 7527046293573482151976))) (node (node (node (lf 42333143965709) (lf 1080959575597367342) (lf 42333143965709) (lf 42333143965709)) (node (lf 12685058205) (lf 1157560357721391178) (lf 12685058205) (lf 12685058205)) (lf 1777825) (lf 3375481)) (node (node (lf 954862087519248516) (lf 9298276018015710412876) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 5839118407) (lf 1071984262045827080) (lf 5839118407) (lf 5839118407)) (lf 7584211025) (lf 6862891440528599253016)) (node (node (lf 30239724216359) (lf 1157509776025010188) (lf 30239724216359) (lf 30239724216359)) (node (lf 100949364644900102929432590) (lf 945837291111497748) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 113643749955258445145505848) (lf 8043537107742221467678)) (node (node (lf 12483739828) (lf 1098966830100152346) (lf 12483739828) (lf 12483739828)) (node (lf 8120901657) (lf 1126008766681628710) (lf 8120901657) (lf 8120901657)) (lf 3449251) (lf 9298059825442386935848))) (node (node (node (lf 112711552966797) (lf 8043618185729653817398) (lf 112711552966797) (lf 112711552966797)) (node (lf 17114325175) (lf 1157560360539963508) (lf 17114325175) (lf 17114325175)) (lf 66528037642313) (lf 3441023)) (node (node (lf 32437673631771) (lf 9372081014206750490710) (lf 32437673631771) (lf 32437673631771)) (node (lf 119310502125765) (lf 1098955282677268492) (lf 119310502125765) (lf 119310502125765)) (lf 1990867) (lf 6862900449926877265948)) (node (node (lf 127555698294953) (lf 1157506477624295438) (lf 127555698294953) (lf 127555698294953)) (node (lf 6040502355) (lf 945840589646381082) (lf 6040502355) (lf 6040502355)) (lf 140204713140459) (lf 6863008537417445982238)) (node (node (lf 65424767508519) (lf 141300532297764) (lf 65424767508519) (lf 65424767508519)) (node (lf 67626072694859) (lf 9224317900536851087428) (lf 67626072694859) (lf 67626072694859)) (lf 3375389) (lf 9372080988917983051816))) (node (node (node (lf 1187857) (lf 9371927876426256826426) (lf 1187857) (lf 1187857)) (node (lf 1515697) (lf 1044916484389896200) (lf 1515697) (lf 1515697)) (lf 1117024664621220008) (lf 1144046259834699888)) (node (node (lf 85835946946058649289785356) (lf 141302814277665) (lf 85835946946058649289785356) (lf 85835946946058649289785356)) (node (lf 129207314784459) (lf 693632410490978318) (lf 129207314784459) (lf 129207314784459)) (lf 139104664461525) (lf 9297933718055750565916)) (node (node (lf 12617883788) (lf 1157559254183215118) (lf 12617883788) (lf 12617883788)) (node (lf 102762974726248130400518164) (lf 130849265991716) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (lf 8389566525) (lf 8043699237328807100446)) (node (node (lf 12416639145) (lf 141300800765990) (lf 12416639145) (lf 12416639145)) (lf 6241869901) (lf 3391803) (lf 7896125292435443646508)))) (node (node (node (node (lf 22541666230281) (lf 9150666019036560490540) (lf 22541666230281) (lf 22541666230281)) (node (lf 1126004373065261210) (lf 1157540566243360838) (lf 1126004373065261210) (lf 1126004373065261210)) (lf 778321) (lf 3408225)) (node (node (lf 99516339658901) (lf 1080976068271784012) (lf 99516339658901) (lf 99516339658901)) (node (lf 117111478853765) (lf 107756703236104) (lf 117111478853765) (lf 117111478853765)) (lf 61580100878382) (lf 774698305979777040)) (node (node (lf 270365) (lf 115459526115336) (lf 270365) (lf 270365)) (node (lf 114362968260804) (lf 9224254820455253835790) (lf 114362968260804) (lf 114362968260804)) (lf 1144050661371822294) (lf 8043681221830785957916)) (node (node (lf 7583703081) (lf 141297579245594) (lf 7583703081) (lf 7583703081)) (node (lf 16577650899) (lf 909834881834975270) (lf 16577650899) (lf 16577650899)) (lf 9445881521099197104318) (lf 9150359772062875484200))) (node (node (node (lf 41784394776589) (lf 9298239972726016966702) (lf 41784394776589) (lf 41784394776589)) (node (lf 4228341815) (lf 1157559258746617938) (lf 4228341815) (lf 4228341815)) (lf 1925349) (lf 3473785)) (node (node (lf 14429905055) (lf 1117024657037197390) (lf 14429905055) (lf 14429905055)) (node (lf 14362927298) (lf 666609713215078412) (lf 14362927298) (lf 14362927298)) (lf 1153054011731804368) (lf 8855148807692109463576)) (node (node (lf 22542605918217) (lf 882794047046451212) (lf 22542605918217) (lf 22542605918217)) (node (lf 7583965257) (lf 84664945770522) (lf 7583965257) (lf 7583965257)) (lf 9445854497302812360920) (lf 8043555122140730982430)) (node (node (lf 1482805) (lf 1157562553523453978) (lf 1482805) (lf 1482805)) (node (lf 14564368585) (lf 1126010965704917030) (lf 14564368585) (lf 14564368585)) (lf 3383707) (lf 1080956277062484008))) (node (node (node (lf 7527046286980976582788) (lf 9372026953419035902006) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 516145) (lf 639588113840177160) (lf 516145) (lf 516145)) (lf 65978214719560) (lf 878288798419763216)) (node (node (lf 102815008792731) (lf 9298276025712291807322) (lf 102815008792731) (lf 102815008792731)) (node (lf 128107132035269) (lf 945832893064986636) (lf 128107132035269) (lf 128107132035269)) (lf 66528305913909) (lf 7822131141761518780444)) (node (node (lf 475180) (lf 141296773922830) (lf 475180) (lf 475180)) (node (lf 1089988771796639938) (lf 1125984577425555482) (lf 1089988771796639938) (lf 1089988771796639938)) (lf 9372081034555501134042) (lf 7379535385880762466334)) (node (node (lf 1564855) (lf 141302814277668) (lf 1564855) (lf 1564855)) (lf 104576584825608357357895706) (lf 3490077) (lf 8043564137036567134252))) (node (node (node (lf 26939175854089) (lf 9372062984415078187066) (lf 26939175854089) (lf 26939175854089)) (node (lf 2105521) (lf 891797393312530440) (lf 2105521) (lf 2105521)) (lf 137454927306954) (lf 6346382602065745772560)) (node (node (lf 86322065875085) (lf 137449759055994) (lf 86322065875085) (lf 86322065875085)) (node (lf 981896882577490058) (lf 882783596853886990) (lf 981896882577490058) (lf 981896882577490058)) (lf 9298276040563618513108) (lf 783712102304301084)) (node (node (lf 3288719375) (lf 1157562552718147598) (lf 3288719375) (lf 3288719375)) (node (lf 134704738771141) (lf 891820483057057828) (lf 134704738771141) (lf 134704738771141)) (lf 2089087) (lf 1134993975838097438)) (node (node (lf 12416622745) (lf 141303216980006) (lf 12416622745) (lf 12416622745)) (lf 6241820701) (lf 3440961) (lf 9298077842039919706156))))) (node (node (node (node (node (lf 10000375941) (lf 8855392013067104190508) (lf 10000375941) (lf 10000375941)) (node (lf 4094124059) (lf 891820483057057825) (lf 4094124059) (lf 4094124059)) (lf 8523604059) (lf 3375433)) (node (node (lf 82209907429036952849055752) (lf 1080973869248528456) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 1663171) (lf 1107970178647539720) (lf 1663171) (lf 1663171)) (lf 8322416716) (lf 6346391609265000529936)) (node (node (lf 846764701413179532) (lf 141297176444936) (lf 846764701413179532) (lf 846764701413179532)) (node (lf 5436448843) (lf 882783596853903374) (lf 5436448843) (lf 5436448843)) (lf 9298276040562678857908) (lf 9371765730346996776988)) (node (node (lf 7449600047) (lf 1157536164841340948) (lf 7449600047) (lf 7449600047)) (node (lf 1098997070629994644) (lf 1044943972181000228) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 69827243663423) (lf 9298140884738121613342))) (node (node (node (lf 10403029131) (lf 9372080991117006307372) (lf 10403029131) (lf 10403029131)) (node (lf 4094074909) (lf 1157562556476244038) (lf 4094074909) (lf 4094074909)) (lf 106390194915959185433296928) (lf 3539297)) (node (node (lf 99516339626117) (lf 9298113888429124780108) (lf 99516339626117) (lf 99516339626117)) (node (lf 8412670172896167502018) (lf 130849265991688) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 139654084813034) (lf 9371765723749927010320)) (node (node (lf 1319065) (lf 135250735710216) (lf 1319065) (lf 1319065)) (node (lf 61028331806795) (lf 81366410887188) (lf 61028331806795) (lf 61028331806795)) (lf 66528440393833) (lf 8855419025868775440412)) (node (node (lf 11879686289) (lf 1157536165243994138) (lf 11879686289) (lf 11879686289)) (node (lf 8120901719) (lf 1126007667169984550) (lf 8120901719) (lf 8120901719)) (lf 1056889) (lf 8855274917277769089064))) (node (node (node (lf 112711552835723) (lf 9371765743541136310324) (lf 112711552835723) (lf 112711552835723)) (node (lf 8523341879) (lf 1157560359734657128) (lf 8523341879) (lf 8523341879)) (lf 1990851) (lf 3416479)) (node (node (lf 48932092846101) (lf 1144052852273938510) (lf 48932092846101) (lf 48932092846101)) (node (lf 44535120437257) (lf 8559982881516640485388) (lf 44535120437257) (lf 44535120437257)) (lf 16443662547) (lf 9372026936926361485336)) (node (node (lf 57728185999369) (lf 945844441829752844) (lf 57728185999369) (lf 57728185999369)) (node (lf 14027399313) (lf 1044919782924910618) (lf 14027399313) (lf 14027399313)) (lf 69827377979483) (lf 8043564129339985739806)) (node (node (lf 93091568025198314593222676) (lf 107756703219745) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1794139) (lf 1099005860212703270) (lf 1794139) (lf 1794139)) (lf 3490065) (lf 9298140890235679752232))) (node (node (node (lf 43433863553039) (lf 8043699252721969889338) (lf 43433863553039) (lf 43433863553039)) (node (lf 1564857) (lf 78067875823624) (lf 1564857) (lf 1564857)) (lf 136905372803273) (lf 878304192522305566)) (node (node (lf 981871590655615114) (lf 9372081028500401651824) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1044953874766045380) (lf 1125976880844161036) (lf 1044953874766045380) (lf 1044953874766045380)) (lf 68177573347380) (lf 9297870667660967264284)) (node (node (lf 368677) (lf 1157533965415399438) (lf 368677) (lf 368677)) (node (lf 48933972369429) (lf 9002902905366661087258) (lf 48933972369429) (lf 48933972369429)) (lf 9372076526007534436538) (lf 8043618172535514284062)) (node (node (lf 3825639465) (lf 141304022384676) (lf 3825639465) (lf 3825639465)) (lf 138003407790235) (lf 3424553) (lf 9371765739143089799212)))) (node (node (node (node (lf 319497) (lf 8855401020266358947884) (lf 319497) (lf 319497)) (node (lf 8254906427) (lf 1157540566109143108) (lf 8254906427) (lf 8254906427)) (lf 8523604047) (lf 3457359)) (node (node (lf 936845490254913676) (lf 8855419050058031251528) (lf 936845490254913676) (lf 936845490254913676)) (node (lf 46184589230149) (lf 108856349065224) (lf 46184589230149) (lf 46184589230149)) (lf 1957999) (lf 8855148803294062952464)) (node (node (lf 10551960982613844549658) (lf 10804838408) (lf 10551960982613844549658) (lf 10551960982613844549658)) (node (lf 5167996941) (lf 1044913185855160334) (lf 5167996941) (lf 5167996941)) (lf 69277286588502) (lf 7822257242551085383708)) (node (node (lf 130854635831471) (lf 1157555956050935828) (lf 130854635831471) (lf 130854635831471)) (node (lf 65426781003847) (lf 1126010965704917028) (lf 65426781003847) (lf 65426781003847)) (lf 115457138711704186634747966) (lf 9298275992726942973982))) (node (node (node (lf 13624369291) (lf 900815588220796974) (lf 13624369291) (lf 13624369291)) (node (lf 8389107741) (lf 1157552661139882058) (lf 8389107741) (lf 8389107741)) (lf 1826977) (lf 3482023)) (node (node (lf 954848893111279748) (lf 9150666036628746534988) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 1630279) (lf 945863679390810120) (lf 1630279) (lf 1630279)) (lf 139654017663150) (lf 9372080975723843518480)) (node (node (lf 2953117733) (lf 1157503178955145228) (lf 2953117733) (lf 2953117733)) (node (lf 61029271330891) (lf 882786895388786708) (lf 61029271330891) (lf 61029271330891)) (lf 66528440295481) (lf 9372026939125384740892)) (node (node (lf 12550856885) (lf 1157552657918656538) (lf 12550856885) (lf 12550856885)) (node (lf 5973385241) (lf 1071965570347876390) (lf 5973385241) (lf 5973385241)) (lf 2105593) (lf 900812289685913640))) (node (node (node (lf 95118293049477) (lf 9372026952319524274228) (lf 95118293049477) (lf 95118293049477)) (node (lf 12819325103) (lf 1157560360137310318) (lf 12819325103) (lf 12819325103)) (lf 16443547845) (lf 3359103)) (node (node (lf 14563877013) (lf 8855419057754612645974) (lf 14563877013) (lf 14563877013)) (node (lf 99135164195684672269221896) (lf 909804095509135372) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 2023667) (lf 6346391615862070296604)) (node (node (lf 127555698294953) (lf 1157559254048997388) (lf 127555698294953) (lf 127555698294953)) (node (lf 49483795300435) (lf 882790193923670042) (lf 49483795300435) (lf 49483795300435)) (lf 68177976049722) (lf 6862999530218191224862)) (node (node (lf 16443154581) (lf 108856349065249) (lf 16443154581) (lf 16443154581)) (node (lf 67626206978075) (lf 1126034055449444390) (lf 67626206978075) (lf 67626206978075)) (lf 3473689) (lf 9372026945722454507560))) (node (node (node (lf 95667176464522) (lf 8855419042361449857082) (lf 95667176464522) (lf 95667176464522)) (node (lf 1548465) (lf 693635708220506120) (lf 1548465) (lf 1548465)) (lf 1117024664621449416) (lf 1135014319085289502)) (node (node (lf 1286173) (lf 88521021857818) (lf 1286173) (lf 1286173)) (node (lf 5235114059) (lf 9224317869750525509644) (lf 5235114059) (lf 5235114059)) (lf 139104933028053) (lf 6862963500321660567580)) (node (node (lf 12617908397) (lf 1157552657113350158) (lf 12617908397) (lf 12617908397)) (node (lf 64327135158293) (lf 111055640772644) (lf 64327135158293) (lf 64327135158293)) (lf 8389615709) (lf 9371783745845017919518)) (node (node (lf 8120639529) (lf 108862456250406) (lf 8120639529) (lf 8120639529)) (lf 1126021967331803290) (lf 3359031) (lf 7527172396562072010796)))) (node (node (node (node (lf 581671) (lf 9150566939844758159404) (lf 581671) (lf 581671)) (node (lf 12685107355) (lf 1157560357318737988) (lf 12685107355) (lf 12685107355)) (lf 14967070879) (lf 3391835)) (node (node (lf 46732801155093) (lf 9298276015816687157320) (lf 46732801155093) (lf 46732801155093)) (node (lf 117111747322053) (lf 130849265975304) (lf 117111747322053) (lf 117111747322053)) (lf 69826438094895) (lf 6420241635954756255760)) (node (node (lf 8191210140627843104910) (lf 141300532297736) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 114912724082885) (lf 1125977980355788814) (lf 114912724082885) (lf 114912724082885)) (lf 140204444672183) (lf 9150422815860589019164)) (node (node (lf 7583703087) (lf 88521021095962) (lf 7583703087) (lf 7583703087)) (node (lf 14967038163) (lf 1126015363751493668) (lf 14967038163) (lf 14967038163)) (lf 140204578889967) (lf 7822194198753371848744))) (node (node (node (lf 42334217707533) (lf 1116988373153202222) (lf 42334217707533) (lf 42334217707533)) (node (lf 16980091061) (lf 1157562556744679498) (lf 16980091061) (lf 16980091061)) (lf 2105553) (lf 3408249)) (node (node (lf 12282224793) (lf 9372081008709192351820) (lf 12282224793) (lf 12282224793)) (node (lf 47284235075655) (lf 639588115450806284) (lf 47284235075655) (lf 47284235075655)) (lf 7584210993) (lf 8043483061248158040088)) (node (node (lf 3154452519) (lf 76968230133772) (lf 3154452519) (lf 3154452519)) (node (lf 5436465229) (lf 1044916484390043668) (lf 5436465229) (lf 5436465229)) (lf 113643749955257345633878072) (lf 6420241643651337650206)) (node (node (lf 16241836212) (lf 1157559254988521498) (lf 16241836212) (lf 16241836212)) (node (lf 14564384981) (lf 945866977925742630) (lf 14564384981) (lf 14564384981)) (lf 3482023) (lf 9371846801737359360040))) (node (node (node (lf 7526974222789667537028) (lf 9371846809433940754486) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 17114325167) (lf 1157562559563251828) (lf 17114325167) (lf 17114325167)) (lf 66528037642281) (lf 3473791)) (node (node (lf 50029859676187) (lf 9150666044325327929434) (lf 50029859676187) (lf 50029859676187)) (node (lf 128106595147973) (lf 882782497342275596) (lf 128106595147973) (lf 128106595147973)) (lf 2007157) (lf 7379409283991684235292)) (node (node (lf 3959808045) (lf 725164211931660302) (lf 3959808045) (lf 3959808045)) (node (lf 120410953392339) (lf 1044919782924927002) (lf 120410953392339) (lf 120410953392339)) (lf 139105067163835) (lf 8043600158137004769310)) (node (node (lf 65425170161703) (lf 141300800765988) (lf 65425170161703) (lf 65425170161703)) (lf 50033349713947) (lf 3391773) (lf 6862972516317008347180))) (node (node (node (lf 9346855575561) (lf 9298239979323086733370) (lf 9346855575561) (lf 9346855575561)) (node (lf 1515681) (lf 84664811470856) (lf 1515681) (lf 1515681)) (lf 16846282987) (lf 1144052856904466556)) (node (node (lf 85837127663781805736280084) (lf 141303216980001) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 120410282221707) (lf 7231817309306648477710) (lf 120410282221707) (lf 120410282221707)) (lf 139104664461493) (lf 9371720694350722990108)) (node (node (lf 103365905588364) (lf 1107974028549603342) (lf 103365905588364) (lf 103365905588364)) (node (lf 119311307530389) (lf 134148203528228) (lf 119311307530389) (lf 119311307530389)) (lf 114852675792889672658288700) (lf 8855355976573503766558)) (node (node (lf 12416639129) (lf 115459526115366) (lf 12416639129) (lf 12416639129)) (lf 8389369947) (lf 3522875) (lf 8043699245025388494892)))) (node (node (node (node (lf 40133852274697) (lf 9298239971626505338924) (lf 40133852274697) (lf 40133852274697)) (node (lf 4094124085) (lf 1157552660871446598) (lf 4094124085) (lf 4094124085)) (lf 778273) (lf 3440993)) (node (node (lf 117108525703317) (lf 1135019264605536332) (lf 117108525703317) (lf 117108525703317)) (node (lf 125907571875973) (lf 108856349081608) (lf 125907571875973) (lf 125907571875973)) (lf 140203907735787) (lf 8043555114444149587984)) (node (node (lf 270361) (lf 141301337702408) (lf 270361) (lf 270361)) (node (lf 936861435992506508) (lf 8560181040999756775438) (lf 936861435992506508) (lf 936861435992506508)) (lf 1144050661371822262) (lf 8043699236229295472668)) (node (node (lf 7583703057) (lf 882794047985975322) (lf 7583703057) (lf 7583703057)) (node (lf 14967038151) (lf 945863679390810150) (lf 14967038151) (lf 14967038151)) (lf 9445881518900173848766) (lf 9297933724652820332584))) (node (node (node (lf 95117487743115) (lf 9372026949020989390894) (lf 95117487743115) (lf 95117487743115)) (node (lf 4228341807) (lf 1157560358258262098) (lf 4228341807) (lf 4228341807)) (lf 1990885) (lf 3506553)) (node (node (lf 12215107736) (lf 1135039055815114830) (lf 12215107736) (lf 12215107736)) (node (lf 1646665) (lf 7305577262904345001996) (lf 1646665) (lf 1646665)) (lf 1153054011731607728) (lf 9297870665461944008728)) (node (node (lf 57727112241189) (lf 1157532865769537548) (lf 57727112241189) (lf 57727112241189)) (node (lf 5436416017) (lf 882790193923653658) (lf 5436416017) (lf 5436416017)) (lf 9445854497302812229816) (lf 9150359766565317345310)) (node (node (lf 31339638464533) (lf 2550431777) (lf 31339638464533) (lf 31339638464533)) (node (lf 16711885013) (lf 1044950569250865190) (lf 16711885013) (lf 16711885013)) (lf 3375377) (lf 1116985074618318888))) (node (node (node (lf 1171471) (lf 9372062982216054931510) (lf 1171471) (lf 1171471)) (node (lf 1056831) (lf 693631310173929480) (lf 1056831) (lf 1056831)) (lf 65978214719528) (lf 878288799225069596)) (node (node (lf 102814874558603) (lf 9372063002007264231514) (lf 102814874558603) (lf 102814874558603)) (node (lf 128107668906181) (lf 1044912086343532556) (lf 128107668906181) (lf 128107668906181)) (lf 68727329169461) (lf 7895918118056491204636)) (node (node (lf 475182) (lf 88520215805966) (lf 475182) (lf 475182)) (node (lf 1089990970819895490) (lf 7305793443383040573466) (lf 1089990970819895490) (lf 1089990970819895490)) (lf 9372081034555501134010) (lf 7527109338470707314718)) (node (node (lf 2023607) (lf 141303216980004) (lf 2023607) (lf 2023607)) (lf 138003676356811) (lf 3522845) (lf 8855220876281263800364))) (node (node (node (lf 44531361898505) (lf 9372080998813587701818) (lf 44531361898505) (lf 44531361898505)) (node (lf 2105505) (lf 909811792090447880) (lf 2105505) (lf 2105505)) (lf 8389533773) (lf 6420169578360718196752)) (node (node (lf 6936696433977169445004) (lf 88520081375240) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 1053954476615417994) (lf 891790796242845710) (lf 1053954476615417994) (lf 1053954476615417994)) (lf 9298276040563618513076) (lf 8043564128240474112028)) (node (node (lf 7449485359) (lf 725164212334313492) (lf 7449485359) (lf 7449485359)) (node (lf 134704470204565) (lf 909834881834975268) (lf 134704470204565) (lf 134704470204565)) (lf 69827243729007) (lf 8043735266125826129950)) (node (node (lf 16711622837) (lf 141303619682342) (lf 16711622837) (lf 16711622837)) (lf 8389369933) (lf 3473729) (lf 9371864818334892130348))))))
set_option maxRecDepth 524288 in
private def p20741 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x216c02686a7033e170462c412d8b7617a202ac5ab00a61b0c0518857003e314c353405380a616ac2d7885f04fa09cc31c8c5500aa029404f88470e0e07ac096817680ab16ac2d8885d0b5a218402a847f10b218e4029867108660e1c3d38005008e313262ac05500a616ac2d7885f0b5a218413c827309b6211c3f3c0a503a118e62d585b110ba16b45f0886080ab16c42d780a318ae0152096c0310b5616c442e85af10be028c42b8455076216b4430863908fe1a9c026885880ab135c2d585b110ba16bc42f80a310ae11541d885ad10c210dc240847f0fce216462a83230062013402a86a70e0e18e40f781eb025931562d585b110ba16b443085af10be028c42b845508fe216424087e709ae014c1d8843304fe09e41bf8c4d0062013402a86a70e0e315431c485b84fa09cc0bb40538b5616c442e85af10be028c42b84550b5a2184338885b09b2014c60e87a717c130761558c1d089e2912029c4370b5616b443085b110ba11fc42c8323063a00a4338848100a61f9a632c5b10b5e315e225846e814716ac2d8885d0b5a21840518c5c8f4316bc2d6844f099213f2051c5ab0ce216c42d784370866315c0518297063a0c8c173802908e2112c1c3875b800e0012051c5ab0b6221742d7885f18ae1e8422b81ef014616b443086710b4210dc219827f04f2216c26c83ad07f614dc31b85b30c2612043f38c530d4e007436180d101220dd4145875a98c700a40024c578b5616c442e85ad10c219c421b84810fce315c3adc31d064600a4029c053000918e62d685ab10c208bc20085b110ba0d040cf81210b5e217c2d0827f0a6e18dc31c85b30b6a175c2e1861f01f2020c21380d30216017c61d875a98af16ac2d8885d0b5a218424087e718c616bc42f85a1086609fc13c827305160a5c42d84d9075a0fec63084530a6e18dc2d9861306ea024406886c3012a315a630c27d04f20552051c5ab0b5e217c2d8885d04fa09e4051845308ae05543d04c5f820a316e01780048b83170c2da85cd0195028e2d585af10be16c442e85ad10c210dc240847f0fce21646318c6118be0c8c018804d00aa1a9c3838121033e10041178c590b8216cc2eb80f901f6316c1da80a30d85318e2d585b110ba16b4430847f10b212043f385af10be19c4219827f04fa09e413981f103d61b0c42380d1014205dc023800498c316ac2d7885f10b60eb42d6886109b216c442e847f10b212043f385a104fa09cc29b86390b6a170c62986a7033e05dc62cc031009a1a9c0908c58814716ac2d8885d0b5a21843388437086609fc13c80d10146120423f80050fce2164023832298bf16ac2d8885d0b5a218414b8c5d88fe216262dc0d30b5616bc42f85b110ba16b443085a1086e10cc13f827301220e1c08184d70e0e14dc0788639090211fc2da87e710b2170c191804d0d4e067c62cc341010d315e3838055020d31560f88c548c8b191c3224c5581a21b0a629c43704fe09f4026808e98a316bc2d88470825b04b44ee45d38b76174a627c93f043931362d585b110ba16b4430827d04e612040b987e69897134c10d81ba989310fc0dd4c47944e0cac52940ed805603b2622c21b01c9310e08a80e698830c2c1784c3f886e10cc00482e6987b0e6c15e46f580560012377c1c3026503860708104845b08b411282210de908b6377822d0e310af614282bc987709b4216811681bf037c0024c39884e1644327861a927f009c00244c18b620d14260493d927a24fc1404c378b62130261ac5fb04c530ce259849c98630d6c1ae84d107dd30be14182aa984330841314c2d850a0012615c447000930a62dd8626984f16d431c4c25884e175c323861c9847191c30946238b72188c2134c218bf2193e328864e983f2e5c1eb8b8e939327344e48280983b11341554c1b875a0dd260cc46d0a8527964f289e70501071e07d81c70bb217b631d85ec981b0a0c60645f38ca217ca60bc47708910ae614282b88b2b168c2ca4c158b4a100413180fb0bf6304e32385d6982316a425d82630c5a18bc2ff4c0f8b4a16a42444c0d86f60d7a605c6510c191ea62d885ad0b56231c24988be8f4f09f4139800902ed1e8e2d885af0f521e8c22a87a6981306040af439d98020e72603c32d05e5301616289289807131427e4c0188ee11162d885ab094d0e762d685ab088a0e74269855c97c312043f3439d885a0e741f58287088a2f845ffc4d308912f8622285ad0b5610fc5f0855e97fb0a1c004831b05592fee1b5835297f3002c0024bf787120d525fac18302b52fce1b5829497e3142c1aa4bef94aa0dac50b439d888a16b42d584d107c20e742af4beb802e286a5f2c00900092f8e04b8990813703c404d47e1804a01ba3cec5b10b5a2f943f0439d840a2f5c144844914620f1c1ce85af04fa09e41398a4f05e20c24509844f089a05bc4ef814f149a290c0b38527027e1e72222c5ad0b56110c23d8be10ac22f8c1e3826d04fa063c22282f106120c3c5f581830302284c4a6897117db00245ee4beb97ca056a5f4c30905e10e662d785ab073214725f3c29706390e762d785ab073a14725f2c5b10b5a120c242883c97c728c40c1815b02ce275a3f0c7e108fe1f7a5f0c20517ae05745efc16713bd2f76012800497b726cc51883d714752f66241848511b12f5e0c1815e867b0cf40ce84590975) (ReplayFast.packedGroup 6 0x24404a807e814b16ac2d8843704fa09fc01f808f0d5a16b4473822f08020474219827901f62404048801f00ff0344363407d8646182a026c5ab0b62047401f85af11ca10dc13f827d0b9618dc03e884f009a1b1c1da81f101960324048808f0d5a00743e785a104fa09e413981d102aa135c2298536809b00fc2d585b1086e09fc13e8c4d0b5616bc2d888e5014a23441d3861d0bc616b44738401023a00fc2d081c704b6079402680b70f1a1034213811300fe01ec48041c78c6e16ac2d8807d109e16bc47280a511a20e9c46085fb0b5a239c117811d0b42098c0e385b90a66143402680b70f1a09040d78878918316c42d5843304fe09e4130819b0f9e03442d585af0b6223942d085b903d614da052c5ab0b6201f442786370bf616b4473822f023a00fc2d788e50b4210dc13f827d017202ec3c6804d03ca091413181c70b72029404788cb0d5a0eb40cd85370f9e07ae2298c60838f10cc13f827901a101f62fd85e30b9616b42d585b111ce08bc08e803f0b5e23942d0843704fe09f40f588c10d8e071c20d83a711a202e405d878d009a0914131811300be022c35688db00f925861bf896091b716c42d5825d00f2044c05c878c80fb16ac2d885af11ca071c1d388d10836172c46086c703d617ec2f185ad11ce08bc08e803f0b4202e405d878d009a0914131811300fa24020e3c5ab0b6216bc47285cb11821b1c219827f04f2071c04880d0838f16ac2d785b111ca07ac2d688e709b6168431b85370b962304363843304fe09e406888db038d2586639800491b7114c2d585af0b6223940de80ef007e10dc13f827d04f2023c35680350c16236c0aa809e91b710dc21982e700160a5c05a41c788a616ac2d785b111ca07ac2d688e709b608bc200803f04fa09e40e3890102aa05143e748c183d604741da80930191211e08f8401012627ea41fc5af0b5a0de43ffc4c709f9173631d85cc8e0f31c4511432d8bfa098a020c27f004a315a01fc5b10b5619d419680050b6216ac13f827d04da00940138707031a30ec41f878d00c61ab4020803f0b931ffc316432d8b5616c419686c70b5a239c2d788e5086609f413c8273000e00240a68847187e11c4225838703a2232c2e4884e8e0f16b42d585b111ce10b4139826d004a009c0148961073a08741f7897d10f2152c46d4643889a11ba2f7c11f019a021c2dec5cd0c76170a1c2c8cb0156213a196c03118ea16c42d585ad11ce19d42d788e5086e09fc002832d004a009c0148707012230ec397878d023a10044fd85d90b6a18542dc85ef070a01345f180bb063a2344145837f074e0dd446545b98b5a16ac2d888e70b5e239426c84db11960294427432d98ea00c42d885ab0cea10b413f827d04da0014012802700521c1c61d872f0f1a0cb42f7804d0176234420685b901ae035446d887907de0e742ad818d12c220fc254818913f916e62d685ab0b62239c1178401023a1684139826d01f217542ee85bd0b721784325810f0aee09042a2821d10f117be2d685ab0b62239c1178401023a168421682450bde03e42ea85dd0b7a16e42f0864b021e15dc204854507de236a2f7c2450b5616bc2d888e503ca16b4473822f0802168421680d711b60fbc2a2839d0aee076432186510bdd0e162d585b104fe30ec3c6842d136e035c46d83ef073a27fa196c5ab0b6209fc61d878d0b5a239c33a85af11ca10cc21684d709b2136c465884f070a135419680c506c206bc1f78879073a03544ce432d8b5616c413f8c3b0f1a0d5c1cd88db01ae23044ac89a7065a268a63ac43304fe09e400380d08e0f16b42d585b111ce011402187070c59309661280f898e716c42d5843704fe09f4139831f05ee00b401788db0116041461d88c10d5a1cbc3c6806501ae25622e8c6250ba131c649282c3142931be0168004922f116448b4a09943e28bc1958a4293f708bc07d45018a02282204fc5b10b56027c22a89fa813f16c42d5809f11291a9e22b86a698db31a430d4c5f84fe09cc62f80ae98d7173431d861e8b6f16dc2e24c698ca21782504ca0914220b144894c6780160ab2632c39b06b931762d785ab0986147462cc38906a1215e2d785ab10ad315e0138c3a90af0e8428e42b385660a4a280c5010596215a42cc433086e0b8c63247ff8b6216b42d587ff10b2239a62ac1770ffe2172629c3d506a9313604786ac97c718b451ac5ad0b5628d423f848317c3141c4134a358b6216b42d588e70a0e1ffa4fdc45b0f9d1ede50b83091469027e22b87b6813b16bc2d6809f013a015248bc021124122ce2d785ad0b5623a428688d490bf109c29b8c270c3d21762d685ab0b62239c13e827302ee216624188268fff16c42d587fe90af0b0c50f48478b6216bc23a85ab11ca1b1c3e7889508b6008c49047ff88fe1c1e24288208b93136c5f145bb8b761722316c5070c591b0e09e89fa8d4f00744904671840a057231cc43704fe09f402e805b004a02320e3c11d038d18b62d585b1116616b445b84810ffd182e139827d0b5616c445985ad116e12040b987fe8bd316dc31645c1807e0012283c27d04e605ba280c91712260b0449040a38c5e182a02ac507087e1402026c5b10b5a16ac430885d17c216ac2d8885d0b5a21840268c5c80a702441c3404d8b5616bc42f80530d8607c408f80a310ae0ec42d8885d00aa)) (q (ReplayFast.packedGroup 6 0x1fc2eb8025005a10dc13e8273038d01fe03f85ad0b5616bc474827f086e10cc13e827904e600240058107011e074406887310d5e214c36580931322241c26e801f119a0a7444d40518b6216bc16b864280830be402085ad0b5619dc2d7827f086e10b413e826d01ea040c16b808d0d5e052c02882a3022e02e405b88610a4622cc494807712a20e1e003893e854709fc2d585ad086e09f404686af04da1e44031818d1089014613c827d008203d408185ab0b5a1b2c21b827f011a1abc16b82a300a200740a687d4854730f4020414b80fe16b42d5827f086609e413981d101a216d41c388530d96264404b88cc820716b42d585af11d200fc2dc85ad0b5609f413c89dd1242055436187d481eb16b42d580410cee0aea028c91300fe24942d685ab0866247c1c0836b1199013e0f7814a808713341cc4041808216ac2d6843704fa09fc04686af054611340814041808210dc2d685ab0646217445b40418b5a16ac33b827f085a09b40218791022e010449f875b009d010e2d685ab0cee01440038c6300a202442d685ab00861cc4018803f086e09f413f808d0d5e0d040cf85b1085a231c03280f512d6034c06b80d511c221fc1f789670656156c253897080a316b42d58043086e09f413f808d0d5e10cc13c80d10d96171c4aa8065118d013e03f85ad0b5610dc219800905c616d4383889a808716b42d5867700860014028804f0b82209a021c5ab0b5a00fc0218045104e120c45b45c7812201fc2d685ab04f209cc0e887310126214a2e0c5ab0b5a22dc241803e8b6b01fc2d685ab0b5e23a4219827904e607441c3885309ba233217cc95d0b5a16ac2838167104d0bde31285c68223067c1a0808280ff01fc08882ab84fa040e13c814d18a102a6261851c80ff02a42d685ab0b5e23a433b803f04fe10cc13c827300fe040c083802701a21b2c155889b08aa248400f86af00920012155c5ad0b5609fc054827300fe041c08180270cee30fc002407f8b5616b405485af11d200fc13f8437086609f413c807f01a20b9c365889b08aa0aac490407f8b5616b4054807f113600fc2d685ab0b5e23a422a827f086609f413c80d112421b2c155c0230b6901fe2d585ad0e6202a42d788e90cee00fc13f8437086609e406882e50d9601fc00482ab0c7231843ea86a70b821aba155c40d022202a42d785ad0b5610b414b831b119a13f404a84c51312264c4c383e907aa2382088c5ad0b562f842d585ad022213ec429844b089e16b42d585af11d210dc219827d04f2055417387d5013e04ac4ee41118b5a16bc225844f0b5623a401f84370866141c413811105c2226c22a85d8822310fc08885ad0b5619dc63241118896113c05485ad0b5616bc474803f086e10cc1c188cd02221154173889a8223262c508836d147102a62d685ab0cee10dc5f180a9087a10fc22782f9063a001c63140a9822202a42d685ab0cee10dc21982f705ca226c280837f00160aaa17bc111015216ac2d6882717c619dc2d78433085a2164206837f0016233427e84c509860e8c46a82f711c20d342eec16713b10bde1f482f700090446088885a8b8b028400245bf89860966225844882232f8c02380070bad03d609080650822020c2df85c50ca218bc2f085db0222096407a45d78b5a16ac2e5c67700090a8e01f85ad0b5610dc219827d04f2055417287d5122e226a054cbe300fe00c42d685ab054600a402280a9104e175c2e585d982ce27722ebcbe30b6216bc21b844b08de0b5c18e45cb8b5a16ac2d788e9007e16e613e827908ae16d60aa87d4815300fc2d580a917c6024426b803f0b5e16ac21b811d080208bc07d85d9090216d418e88250c2a0a2c1bf8c1b10190a8e142875b00ff216c03f8285054617222d9c39b01810a8e2d9844f0b5e16b426484fd054600122d9c43706451036227883e870b18942ee42f9886e0be42244375889e112204ec09d0e5a1c6c06d86e8813b02743b780d710e90be6227832281570a14224408b852e0c8a03fc27d04e605cc045802d00fd022e1ba827d04da216c03f85c905ee0be4222819104e609fc082803f0b5a16ac04587310153120437b408b84fe30ec21b827d011600fc2d685ab015212043578845118e00cc033892e815300fc2d588050fc61d0c40d849501ae26ca03fc43700fd029601f85af0b5621f422b87ac813b036406a8788809b084c0ae403f870a00fc02680a5129d0136206803f0b5616c4026872f04e609fc08385ad0cea16bc054809d12c2015204ec5ab0b6201343978273007e09fc08380a9013a103433a84370156317c19040a98b5e16b405380a900a9029620685ab0b6210dc13e827f007e023c356838504e601343978107124a01dc4ba80a500160c8a052c5ab0b6209fc01f8273009a1cbc082802b01490e16139803f04fe16ac2d8804d0e5e041c2d688e70b5e239426c84db070914364d3830f1269029633a800480fb09cc136847b04390136206804d0b66175c01f85b10b5610dc191850d00fa02944658297112914362d585b1007e09cc13e8177104210dc13f80331899103601f827d04e60e9e62a862c86eb10dc13e8273005e071e0b9807f8642172203ec5ab0b6210dc13e827f007e023c35686130bae16b44738401023a16bc47284d9075a01fc4fd8375006a0a2c03e407f8b6216ac219827f04f2) (q (ReplayFast.packedGroup 6 0x59c0994be186c60d3a448c15d091a0814448499d82d60c3c4ce815a97a30aec15f88ca883f089420f44e58a4e1392582c1270246030256ac11500d528261b18350940b2f445b289ff86120f5c17848db871e2f4446d830f06122bac4838bd093f70f1405949af8476041a4d1c077007926860b38986933b00f403382ee9333073c46a441f8a2614442d182430a5e08542f985f50bf2194c20f85929327241c4b58b7c93170c241b68294926b0dd449a8ad4930f0514097496b8612236e46d829492cf04ec0974961915a18ea4aac1cf08a1191e09982050c8d24d60138be492530afc148492586de0d4243cc15b091605e443c491f86da0d4248bc30905dd241e0138009050600121bac283098a0dd2474c36b06a112e625c81630915239e311865891cb0afc15d48c789a6231a470c67701da05e432148df8a1e11742be84b1094d236e1a682f091b30c2414a488f82d60c3c246411f91662dd408f8b3d111e18ea08fc4d308ee086c62581d3111e047a46ac4d3043606e2468c2b705de0afc18282a881d7009c07e80ea919b0a1449f48cb86120a42463c21b1896074c08f48c598962662460c4d3037522de23b84ae9167059c0ae820509a62252456c3890579226e26981b8913306f409948958266191e0de81b88c770f5c1aa411f8a260d542be83c70acd01fe08f807e8c5f0a246184627823a3052312c28318390f8e01783e286c30ebc1b04621823a27ea302c5af183114de2d385368a6b169c29a40f9823a03e207bc11d01ed03ee08e80fa8b23168c2c845938b46164a2c6c5a30b19163e2d1858e8103048404045338b4e14ca043c121010d020e0908082819b047c06640c9823e0322065c11f019515de2d285768bef18142fb45df8c0a177a2f2c6250bc9183e317860e8c1318ec30445f18c7617c230bc6470c2d17d632385f4884f189c213461f8c42109a30ec61f084d186e30e84268c03186c21342638c02098a2ffc5ff04c5046e1418bec821f046c087408582420212089c11b0225040e14481028223048408847a98506319a070c12501c117f62ad87a8811f04a404742a985060aa2080c125020103fe09280fe820b049408242ff850e0bfa25fc5b1097d12f62d884bc855b0a0c156435d85120d721adc28906b50cf62d4833c854f0a0c15342bb850a0aea1afc28906bd0bee14382fa86070a1c18140d1824e034217ec28705f90c0614383008af716b42bd45438b5e150a2cfc5ab0b3d15062d785408a7f16bc29f453d8b5e14f208bc123022d16762d5859c8b3716ac2cd45798b5a15e22f3c2630bfa18ec2f348918ad21592301c263084e30a4301488f87120e3c15e8b6c8c0f059c0ad40b982be08140ad80170026003c05c83d70c0d04d609a812e8bf317e4131488d84c618143014651801e2a4a306c11500d9181e1e38477111a144c288857d0a4e159c2628b4b01da2c1205cc35506a60bc4179838d07160c1c186830909060cd4307860d0c5e19443108607059e117448480b8911b0f1c1c48a6511130af443fc0ed168121f633b8b4090f312c42554865801e2a5209bc16702b604dc0974861827e21760b3812e8cef00ac33b46298c5217ae32885ea90b7004449148598aba0f1c17948458b5e16ac42248538ad62912076c11501d9213e13e827902990b8e2d885af086e10cc13e8279029a0b8c23a4845899e20fe0ef851e906f10dc219829905c109fe2d785ad112e151c448408d84fe10dc13e808c906b12cc51047b588ae1ed2417c5270a21209e2b584e08d4b16c4352882708b6115c44348278b6216bc45e845911110f8e1f18302904316b42d583e10ab920361f3839c8fe71f3c52746a58b6216bc35247df87ce1572383c5af0e0e1e8a3e9ca270fa6296a38dc5af0e351ec6139826d073a087238dc71b0f8a11543d847db8b6216b441a848110711f560b3815c8fa70e3c52047cf94420e3c51d47c98b5e16ac01f88df08ae1f223e1c5b10b5a00fc46c854910dd1efe1e383548f7b13643e047af8ad6153a1ccc5b10b560e622a8c57f0aa11eb623f862c8e630afc09d84748e5f26bc51783db05e51cb61ec83548e3716c42d7888f11ae116c3e1470788ae219237bc8c5106e124c45e46cb82ca0572363c38309f91b0e0bc815e8d5f28bc50482f28d1705e425646398b6216bc2d68638813f16bc2d5803f013e1a2c22c88988d5b045406246ab8926057a353c54705e51a963de87bf08aa1eba345c5af0b56027c3e94677822a01ca33aca55147e103450b4643840a057a31cc8e30f9a116c44946378a9a152c020461586122682309c0171409182e3ef84910fb5178e2d585e3100917ee0c0815a8bc710dc17483210b621fcc40087db092616e22f0c5470fd9175e18282ee8b972fac4fa45c785820a422e0c16b129916e6187894c8b6b1fac2a488188ab7125c24a803e8a4726cc1098a5289eb1a9435580690d1513a603280670e8d133645688ab09021fda25dc62d0b6216b444e83a789221fcc240889e873320bc4468493110d0d8608e809503da033217cc4e909ea1122151c3430875071e2d484ba829716b40ff84f10a7d041e09281068207133c1b040f5884e31b408940b98b4e0eb4213407f83e20ed42138c6b0191010605c85ab0b5a01fc02080250b9501fe03f8007029502e613e8273074e10dc191807f8082) (ReplayFast.packedGroup 6 0x18ec17882ef02b6057c1e3816302d605a4102841f0b52124428981d703aa08542f985e70bf2247c4ca893701d62602167c389057a143a0dfc11f017204d41848187801e2a320bfcb8506120bc41e383d7002e2d245c4817f123e2cb40c3815b02be05ac10280eb15a5061e0c088e1160505fe18482f107120d3415c82bf051d04d608f816702b60574102817f05e212341e3856907fe15f409a811f02ce056c0c180b9009e0e241c7896b057a2f4a0bfc167023e056c0c181970172013c1848ab0823f02e4027811f16ea2dac184845e823f02e40b3811f02b60b7c0b3815d040a0c240bf8b9b06560e3c31d891682ff059c0ad830913d20c3c56b8307061a0574102817f030e303c23188ad0c762d3c0df8b2f0f7e03aa0dfc35102660d9c0df821f0c0502e602780b911660b3c1c584950756143e0c182ef0656143a24ac38b0929143e17782f102be0cc41e383d7040a21fc57f44b98966126c178815f090e15f41e382050ad20ffa24ac38f11110f2616982ba87170e2c0c1863b02be08141d582ef05e20cc41e3841f096622dc1e4441f890e126c2b4857d07ff158c221856087932d1c0768b008757060c0ad8483158e12721c5c3890306264c1c584b310c90e2e1c4849b0a160ae400782bf08ba2a52167c8b3059e005c5c442cf915a22cc31d88b7169215145cc8c4b120e074c569816b061e223c0ae84b9083d065e09e812e828f06240ad40b9809e02e45ba814716da0e3c19582ef0c760c3c59e89071591051e02780b916ea0e2c157828b028e22dc5b94147809e2dd423189c3137e12cc1ff83ab059e065c0b1816905de0bc419383c9028d118e1e8832f05e50eae296845d07560d421c5c2af138626fc145838907160e344c98b7308be065e25982cf07fe058c0b4819688bf0bbc1788331078e0f5c49a8afa832f0c340cb43ff830e162c24d42cf896605740ad8489091608fc0bf83ff044a065e18381478c06187c29780a308ba117c0a382ce8173059c24a843d017205740ad823f08c6114c0cb815b071e2ebc0c48b0902362b6418782de88c7059c0ad811f0a1e0b7c187846306562344004801114c1143e1c78462817322dc45680b8892b143c0b3849502ba056c11f80b908a611340cbc19705be0c14187835106c60ab41538009057e231456c4197975e0d5443e82ef091600541928197038e18a40c5487d90fa0bac15f82b6918b0cac15b44958a1e22dc05c42df85de125424540b982ce056c08f818902f218ec16f8677017121f6182830f05520024570450f871e22b446d8463975a268454f42df96ae0b764d08a7881732c3c4d08a66809f02e428788c510fa118c16f816902c60b742a2863b02be0814009804f002e2df457f830915f221fa027c63b08a60aec15f804f03ae075410a85f31196179e4e589c70bf1013e09c85130a22003c2d1824303de013c48485e690fb118c16e838f0712057c1028013057a2df457f830905e20f1c1eb887e8bcb17941314463802e0b744e7818102f218ec231887d15fd118e23b8285057612ac2318bfe939f0e241c782bd11110b7e00b82dd08ee0b7c0ad818102f211dc31d887906122bf433b8b3e85bf0e241c5838d057a0b7a462c8c5017122de16b82ba9113003c54742df939e274c247815d02b621e41028181061a0c1c57f860118160cd417983c707ae222216ec16702b60b740bc88b70afa04d609a851285bb11dc0b38879060e0c340ad818102ba0814607848f07120e3c1c5838d12d60b744568b19140e1804605833505e60f1c1eb80ed16bd0b7623b816710f20c3c182844d13260b741548009001604cc1ba8aed03862afa16ec16702b605e423b82df05ba111425785991411183e307861e94132c1421d499385ae0ae249ac8e11679143e05c850f126a264c502cb6d00222a2a4c9c47702ce281431d815d040a2bac48bc91705e62e6c5a783c7002a264a502ca0902ce11dc2268a0510f20c141758be1054d28260b38477057e23145048aeb90f22b1e175835494130adc48b8b9a918b11dc46d45f5860a0d8c156450f926a02e428782bb057e0b5c4658b6a8a1f059c31d815d02b6303c0bc88b70afa144c28781e503a608fc2a28133025e087c0c98215118a17d2502c2ef060a282415345f58bea30d2315c33d0aee1914315499381da2c1a49ac0b908ee0e3c456896b1736236e26988c7850611342244891824a10ea05cc48f023e134c23b88db1122218405c89350c76264c4638a049327236c23b84d31122218405c89350c760a14224845113262cfc560891f1642001c0e7800503720094563499389a6312c46a821b03a613dc289857d0abd24d61c4838f057a2b345be830905e20f5c4c98b408173134c4308477112202e431d8934940b005c502493589a60dd449a8b4b1582149c28881d3023606ec563caf3040a302249ac2831896074c41789348173134c43084771122123c1c788ad159a046c57f8181181202e410281d3037528164308b4091b711dc5638aeb16c60e3c46d8a0495d72b1c23b8aeb16c718ec4638b1f802e2d92575c4d3071e2e1c0b3815b11220604575811b163d2b1e56382bd05760e2415f863b11962e0c5b1816711322352563c47709a62244456863b158d22460b5830f11222be61e382f0958f231c5a38ac702ce056c0c0811b15f117ee0b385fa97cb)))) (q (q (ReplayFast.packedGroup 6 0x56a392c8e5112a2882162ca1b058a246a054c8e501511c6e619818313e91a9e1e383fe8ceb11dc25346398996215a1abc8e506ad15c613e827904e609b40b389e48a17059c0b5893886af21141ab4359823625c2054c0a9144e0b14496435788aa00fc05482bf08a60d5c3f18a5b054e149c285836314ae10341a88a4086af0d5c1ac804f14350d661ab82c5009e246a1abcc0514490cee1c3838283d70c240ad82f3128e156c50940dd946e0c2450c40a9857e16c42d785ad086e10b42a28817007e07ac2a3856b01ba0cec054831d11560fa41ab82f10ffe28ca1abc5b1086e0c7421688ab07d200fc2d785ab06c60d641ab851d1152142c14a8a1681530a9c31c857106c60a2c20680a907120d3c1788a2a815300fc2d885af0b56233c28580a906a619d231cc545085a0fa42068570854f10dc61782a700120c822b8c2f114650cee2d885af086e10b446b88af07de0c84483831c81bb07ac40b85b10b5e121406e8507103903760f58817007e151c2a2842d04e609b406e80d307de08743e140e38afe293206ec453057e205c18281eb090a116c2b8856b007e16bc2d680dd081e16043db833b0612038c4128a32867700fc3538a0c81c707ac24283090266275a06ec453057e205c18281eb090a116c2b886150c720ec419d856f0b42186c06e8c1301c518e6478830911e5185630a89a68ae316c415487a718c21e6a071c545085a0afc40b803f03d6151c2b7857108b6038c1f4856b08a616bc2d68639061220c451984c709fa0d5c15c4639885a0fa401f85b10b5e16b42d58a0d142a0c3c26384fd01f20d5c28e87250a161eda071c45301c503760f5856f0762168419d860118d20372071cc610e3503760f58817007e151c2d8863901ba038c3c1824b021d18e622d81eb102e00fc2a482bf08a631843d141eb902e0afc0f58638904b06f426184fe902f248c22a84b3090215ac23f88250a8e25ac2a285af086e10b413e827302de205c3fd831d081a0fa2412c5af0b5609f4139816f104925ae4a38a4c929316c42d586c385e218dc36184ac928f16c42d5868b8d16056a491c45318c2237615f85af0b5a18e422c84550fa1225616289229123070c09847c982ca1bba3e3c895142a1eae4488a0f06de260a1abc42d06ae0fa2052c7ab014a18dc3e4479f8b6216b43cf8457103d1eae2d885af0b5a1f1c31b854710ee21ec22b87aa8f8f16b43e188dd08ae1f1c2a487a491bb16bc2d688dd0a9221c249fc27d04da063a49bc5b10b5609f413684a7031d20862688820926b261c4964921860a0a4248bc4df0265242621983570701238609f89f882bf057c2ad82f291bf18dc0af48db8c8a186a468c38918a520ce0288c608def20cc2d885af0b561bda41ec491107922564488a3d06da2642448c36b06e226223d9c3a105791c1e21987068f6328fc2bf8a408e0f0b9c15d460b949615fc5234523817a01c21cec5b10b56182a130ca430b6227f4130839d0f621ecc291870690870b94154483b85ca0e62419c55b0b6216bc2d5883b0922210a418ca2f14360b0450647e3944e28641608a4a8c17201430587e2900b156c2d885ab1002124c40243998b6216ac1cc855b10621244419488f82ca04ba43fca1f00222482130c923148605044fe41f983f21502090c1210c3e18742db85cd010a098406641018202041411a80b2877b0ef41db82b886fb113c1be82d5001230ba43ec4b3091512662be849890f32ec4432c0111551218603681a3011d191e5a7800f14f518ae15f82b88c530eec06845f3802e117a2f3c5770c8a30d224ac49502b5006e01e801b0521162e0b5815c8ac70a2449f45619292251c140452f935626a4140452d8a4e138a287c16b02b512761b58b38835306a425f445f801e29f220fcc210b250b3e0068a9e83af05ac01e416986a20afc1c482b8809f117c0eb841f009e1344167816905de0bc419583c716fa23641b1835e82d3117c20f82cf061205a224ac2ef0906127222fc1d7083e0b3c22f815b02d61254177832b06622bfc08d8acc892b120c24e832b08c722245b6445f83ae107c16781831409107e61e804f859e013c20f8b7082c70afc0b1441f859e013c32843ab82ce0e2e323815c859f0b3c0eb816702b60b7c1848183009e2e7c0eb816702b60b7c18781890306013c586811b15b90176184838a80b301740008058873707e429f430785b20aea0ebc39b002e0e6c18381d711110e6e18381d714090e2e17883c706be0d8c14a430797a2075c61e830686cf0e6c15c430d801e2a5a183c04f1702013c5c9847705760af415f82d707122e4446f852706ea2e5212cc44d05ae0aa20ebc54502ce075c18482f1091a122c1488295026604bc1f9822909be18aa0ebc04f03ae0964167c16702ba0814268889484b304dc5d580111545075e15e804f03ae096445b8137174109661cd847702ce21e4182830f04b2065c15d82d7155d09665cf8add089a0b5c00482a883af075c12c8167032e218455a4259978a268455341d7857a0aec1dc8477088a059c0ad8179095612bc26083450b3209ec21d41d5977e268455141bf86f20d720bfc477023d05a65be8011151902e61eb82f107ae0c1405c41638966118209ac89101cd047e262825881d70f5c1a940b9855a0d8c1a9404f837e02e408f81350a8a013c0bf8183059e) (ReplayFast.packedGroup 6 0x16c42d78475057e012c4658a30822f12040b787fa8097141c1f68117087a11142d885af0b5a0cec411881d08fe1fec025844f0542277c52689171011012e08b843d088a0b840258a13123e263c1a882e1022e16bc2d6836306d629340e7805486770b8421e8445022e012c2438a43089a112c19d448785c210f4222811700960fb4243844f149a0d44229827d04f213640a7879e890f0b8421e8445022e16bc02585ad14260cec243836306da01540e7898e890f10f4222811707da277c243845b025d121e21e8445022e0a4c509433b942623a4526404b915a211408b843d0b6216ac19d84a90096121c1708433085a0e8c3f98bdf101e11fc3fa84fb089a112c5098bf3149913ee2d788110b62203c521883708aa1fc2243c117009610f42d885ab07da121c19d84a8890f21142d68433085a0e8c3f9881287db045c21e85b10b560cec2548bde867710f449b42e1809610f408b84451475045e02581170bba0b8208bc43d05c20fb419d84b3090e0c1408b850b00520c041e384fc822f0cec2598117007e15fc22082e087db045c19d84b3007e15fc17083ed0883059c4f143ed896600fc2a384fc8677045c170833b08960fb42b5816713c10fb608b80410afe0cec2258433009611341c082e10b6216b44228a55142e0dac464848305290f8e02085b10b5a20f441c433b8bb20b8608b833b146a0f8c08b804b067600fc25980410ad60fb451a862d087e16ac2d782e10a3a0e242208437089a112c50a8323123e00a43ad899087db28e42258a3c8677012c27d833b14722764470812e8677012c08b84fb0a8a10f4219842d04fa09e4139826d089a112c1c08a0f147a27642b5848d060a0c4c19d85610dde04cc1f68989037a001c07e80b489f70b8427d811709fa151c24644fd887e16ac2d78bf70a3913ee08b843f0b5616bc170851d071210f418287bf067715142d6827d04e609b4180802f005208740b985b50c6e1782170c1170a8a012c21e85ad04fa09cc13682e1060a28d42bf87b106760c040178029043a26e40b983d90b690cee2a282e1146a1ec42bf85ad086610b413e827307da0cec52a856b0972113450b838106d605bc40544b9948e12cc244433b888216bc2d68433089e285c4f18313026625440de833b00a90b862d885af05c215fc020856b07c611342258a1513c204bc398829087c700fc25985af0b5a0e642278a1113ba04cc14a81bd06c601521ccc03f008212cc42942e190fa291c246844b0ad6295208bc43f087a16b42d582e10aba0e64247842d04fa09cc136802f005a00a44de8117043a25f40c8895302e606240b587370fae036c3ee4399887e16ac2d6843d05c2157418083050ae20e6422683e2873316ac2d6843f087a0b842ae804b06020c142b8839908960f8e43e8a4a873328645208bf314ad0b86170804b087e10f42d685ab085a0fb42af880d040a05740b389c485c30e641e3804b05c229041aa8389057a1f4a039c02d00e50e6621f82e38b5e16ac41f42e1887e10f42d685ab0fbd034e06985ab085a09cc136854507b2084c1f6821d10ea1aac3e140e182de0162025c2e1087a110421b80e1005a0bfc00289370646012c3f042e1887a2084136844107c609cc10e843f04f2113c1308105037203840e8802d00160dec2e280ae84c300a418d82fe81c310f44108441087e10b4139826d07c630f408b821d0372312425c80bb01c20b8c13e826d087a11140c8843708660b84630850107320982070c441087e09e4139844f03a2002c1bd800506be02bc01480e0897310fc13c827306ba030427d87e688fb181c4ea432984fa09cc0b985e30fb605ac0c4894c864b09f413981730662170434d80670fb10aa62ba860280bb114c21b84330b9611f402e832500120ca425c85ab0b62129c23b84ad02f20aa4309432988fa0c940048453086e10cc19484b9860a210a194c05d0b9616c42d584a708ee2524513432580ba142c4a342a991be0bc202ec05d0b9602a421b82a906420c9427e830f12850c9622985b1086e10cc19282e50d4d0c9613e827302e616bc2d685a1129a16e447b82ef02d618b419283290ffa14c43fd42a9886e017423e85cb0152114c2d8843300120b94154830509721a9c42d45318ad615cc293853111ce163225cc5b10b5a20d451088930972221a27ec5b10b5a20d451088b1113a12e62b5855b0972311a02ec453086e10cc172805d08fa172c27e8305061e0aa4004894e89fb13f451146a789660cac44344fd8b6216ac177832b149a2524253847714ad11f62e580a9086e0c74219845305c211f427e86758b5a16ac0f583c702ba081431b83ff01b913f62d885ad0ce911f613e827309fa05bc3f7405d8152114c2d885ad086e10cc02e847d081a0c7417084fd0ceb120c242889289fb16c42d688810902221223ec5af0b5a132427e836308fa317450e801713f111f602e84c90b5e16b427e836302ce27544f189d9071e0d42162c32b13a90a3e24187c280bb13242e580a9051e10340ad817908fa0b1402e8a1288fb16c42d584ac851f251c2d785ad09fa0d8c2e580a9058a28ec0ae820508fa284c184828e88fb16bc2d684fd06c616ac141844908fa1a9c1a942c588a610dc219815b02f220ea054c5b10b5602a433a88e506ae1c9405482c50dee05e42d885af0b5a12cc47184b9090a)) (q (ReplayFast.packedGroup 6 0x242b1405d85560172162c613144d0176025805d10fd0aae02582aa8543213c238429f82d6254214dc02b0c190a664fa800f123507be43980d50e55012e21e85b10b56129c025409f84fa09e461f8155013d057e24185b4825716c42d684cc80ab09f413c827304da0c3c184893c8097012c02a846518c1028e13e826d03220e72025c04b0146275c0b3896700a9028e025843701461134225831d025609cc13e816f0b5e16b452689df14260c240b387fd02be1fea095c0a304e609f40b784370096113418e812b06120aec31685b10b5a12ec1d38327058904ae051827304fa05bc21b804b089a0c7413c826d1392059c095827904e609f413689c902ce012c33a415f89b20a52095c62d0b62045e3fc849105dd028e6308055809616c42d7811700aa04ac020815f0966124c0518475092a28ba051c15f022e04ac020849300aa125415f815f0146120c08b812b0966015402585af0b5a275c517844d0896283451982930266137446140a3822e057c259804b0b6216bc0518a2f089a11d44948a0c814704ac02a85ad0146227c025843705320c72051c12b00aa16bc2d688c30b6216bc23a812b00aa16b4445811702be12cc47a812b008212d402a82a1055e012c2d083b103de028c1708a4b05da16141e5861e83df16b421b82cd05160c7444f415f825601542d885ad117d04ae02a82a1022e012c2d8843702560c740af829b053e00fc197889d00961edc2bf81ef01b90cbe2d885af0866010c1c088bd113a22e418484d914290a7e21b804b063a09f4139847f02de12ea14dc29b00aa057c23f82ee85370a6c0af805503dd0a6e01f844b02be10dc025812b063a015415081170b6216bc14d860b053e012c2bf85470f6e0bb214dc03f089610dc025831d0b6210b402183e90536284452583090a8e22aa14dc04b085a010c1f485af007e10dc18e85b10536151c14fca1901ba0d6214dc5b11175057e0af844b022e012c51780550e35057e02589d7025628342d885af07d904ae150804b0b6216bc226844f0256057c4eb8a2f090e28ca0afc12b007e113c02a82a1022e057c14d81ef14ad0a6e2bf854714aa010c27e8a3c82bf045c02a844d089e057c2b581ef13ce15c449a41ef8b5616b421f843d10b1057e522856b149616ac2d6843d087e157c102855d078e057a095c44f089a01540258117087e10f42d685ab096611fc5178a450ad6292c2ae83c705d90156150811703de0a7c02a845b05320aea02ac29f03de113c226805505420cbc15d8299053611f408d84df148a252c187812a89bf16c4283811b0952142c18787f888fb16c43dc84850a0e1e6a197c29f03de113c226811700aa0cc415085b10b5e25744b7897505760a6c23e8904853f07bc226811700aa0cc42ad82a10b6216b413e826d00820f8c24887cd05760a6414f88b1061e0cbc61684a9004a0642254c939028a2402197c96f0236252a0f7c1ef086e1c1c150432782ce1fe20f7c43700960c7402a82a1022e16c42d78453089611d415f84a908b60c9c197827d04f209cc13681ef119627220f7c43700960c742d8851d03de1ee43e0830909bd1476465843f087a16b42d58a150ad6286415e89090ab907be2d8827d04e607bc451848502de201a0f7c5b10b5e16841fd84df061222bc09581ef075a23e442f4501984e187226fca150256137c27dc485026512a62d885ad008212443e688b106122734489813d13d5015608b804b0b6216b44eb8055008212443e6891b027a27d202ac04b13ae0a8408b85b10b5e0154226844f145e28cc259848785760a6c48d847d828a1ef43e54055822e012c21b831d00aa116e24887ac80ab012c4eb8a0d0b6216bc02a83ed9466114423a82bf0522121409984df052501560258a0d086e0c742d885af089628bc02a848506b31ee4457845b052101560258a0d13ae0a842d785ad026606f402a836311ca0a4a150c04b022e10fc21e85ad0b560a842af820506b2156c162816702b10b1616289d686b309cc13e816f009610dc08b85b10b5a0d6440188bf0966120c44f831d089a17621acc27304fa05bc0258437022e0d6424284bb063a0a6422686a50bb10d662d585ad087a10fc150855d078e09cc13e816f009610dc08b85b1100212cc23f84bb063a113435742a184e609f40b7804b022e0a844eb8167127e0e72152c5b10b5a0a92150c1170542156c195847c854b0104248881e854309cc13e816f009610dc08b8359100a17f42b884850ad612ec18e82a505320a84352862486b3125408b433b86d60a4a170c5ab0b5a10fc21e855d078e1244176412b8b6216bc45784d91145016e01380fd00b5045e4ef816705c2045c52789df0256294c521804b146210b433880a5078e0fa40218a21180e0cec17883590b7104ae2d5843f087a16b42af82050fa9045e1708a430b6216bc13e82730676113c5268527022e04ac242847f02de2072095c33b05c2290c4ef844f149a149c2d785ad0fa214b409585071045045e1708a430676113c52685270b5e16b408b829907da294c2b588dd112d0fb60258a31087e10f42d685ab15f2157208bc2e114860cec2278a4d0a4e16c42d785ad04fa09cc45a8117115d0cee0258a3114260c2421b831d05c2290c2d885af0b5a277c22888d905220d8c46e8055037a04cc098848108b622ba170c44d1426) (q (ReplayFast.packedGroup 6 0xaf43e740a991ee16bc2d685a104fa09b405e80bb0f1e1b240c789fd021e07a4420817b0bc9027e028857f00aa027c2648a54813f01442bf85b10b5a15ac04f85070882207a04fc051013e082410280a30afe161c2c2804b0b6216bc24984b5096e02a4238813b01a606d40e981391405034e02a84d700a215ac02188fb009616b42d0827d04e606f40d884e709c60d8c1d68bef06d2180c5fe81e502e60a7c3f2409f80aa01442b585b10b5a034c0d9809f10ed034e05180510afe010c1a580d3137200bc2b580e3022e04ac04fc493013d04ae2d885af0b5a238c42684dd1191045e02585b10b5e11bc26b834b00aa110c028804308660e0414b8301078e1eba071c0510afe110425c40dd81c62952051c05509aa028a054c4b30c15028e0548055099e028a054c04100a20154054856b099228f2054c4d500a902962b58a4c81471ec451d408d83de1e1a03ec0d70e310176415882d0a8e20a202ac05100860a1c02585af0b5a0174224847900fa15ac52684ff037a0154051407d814a0174021804b050e112413e827302de015404680430b5a1fb403e802f00a20bf41e3854e814b0174102804300960a1c2248055037206f4021804b050e112423c80a38266277a046c30509190176028805d0c6e02342a3803f090209f4139816f100a0562046c48f04fa09b40c7808c813f0144020857f0882056202ec2e300b902362fe83e280bb01440258043050e112402e857f04fa09cc0b78441100a02342a48158811b16b4152880280bb010c2d5827d04e600fc0208be302de120417a881a80ab010c23c8bde80a30b1402882ab1495014602a844300a2017452b852705c6296a02ec04b0b5e16b427f89e70ae22262028c04300aa11e452984b300a10156021844514a612cc143804b089213242678a5714b6149c028c8e508b9010e02a804300ba10dc046831d00a2292c18285b10b5615c4051408d80ba0154021808d01ba0144525892d04fa09e44f381550652261c2d885ad051d023602a80430152023404f80a481530cbc04f804300aa0afc052c2911431028e24584b30d16294a04fc0550086017402885b10b5a09f413c89e702aa0ca43dc87bb090204ba046c0550086012c2d885af057e0d5c2378a4a80ab0174046809f187a015204fc4370642002418e4055811a0a6402585af0b5a10cc21680550012001c1c1809f07d6028c0528c0308660e0c3e38a3d136e0f5c45040a588660e0c2d785ad04f209cc26b87ab03a2229c0f588a4814710b404f83eb011a0154004829904fa09cc30a827f07ae05bc052409f811a015400480070256235202ac27d04e605dc0468055013e05ac0518be3053216c408b804f1802293a051c63900b9027e046805517c60a642d8850b022e30044a6405580ba0a6402585b10b5a09f413c827304da0c3c02a856100a21e9c419809f129612a405480a3051f121424187cc81471e4c14e8796811b0a3c02e8285053210b413e827904e609b4002808d004a00ac0b980a3061e143419383eb0ac20f5c05240a380ba30f402e8285000a023401584d310ae300413e8273004a05cc1478be3053216c421683eb014a2f6c08b816b01450236600808c81470a640278950811b0a9c13e826d0322017414c8273119a02340b980a3061e1e742dc8189125d0a9e13e827302de01742168c3d07d60af41d0828f0532029415383d705d90a3e600828f00ba0a641ac82bd0742013c4bc435980ba0a641ac82bd0742013c52743b186de0d4a1d3c413049630e21cec24b0b250d6619885d6865f01742d788e511050ca6525892d028a279a192c71f0eea035443340a384fa09cc0b9826d03220c94497897102d6028a192c43706420a64192832885db0a640278a3e85c31b3c39e80d90e710a9e13e826d03220a644ac89b3066206243ed839c85430194177412b809616bc2d6843304f209cc0e884c502561b1a147c4370642046c18e41eb89b6212a07dc40101f5057e07c81110b6e176a095c5ad0b560f9410d83fe814b16c42d680a50fee206423f8814814b05842d885ad17b204aa021c5af0b62012c1508042813f012c1b187a10f52253c1b789308087010c0af83c70c6e151413e8279013e05742858009014a07aa04fc15f053216c42d6843704fa09cc18e809f00aa05cc31685470ffa22c417784911292170213fc309141d027e13e827902aa027a052c05d050a09cc1368c4e813f010c0af83c7009602a42a2805d050a16c42d6827304da029410e8027000a30fc04f827f0a8e1ed444941eb829e02920afc54500ba10b40af8c3d07d1057e14c82f102be0a6416681eb040a0a3a0afc2e102be0814166415f84fa0b8418282a704e605cc2d687c302be1722153c2e1054e010c2a2800905da318405242ed84e609b42b1821c854f012c182804305320c3c1768363054e0ab461f8c610f4e12a4285879885db0a6413e827904e609b418782ed0ac20b3413e827904e609b410989070a5d0bb602e88ad069d0b360ae84850a9d010e14c805d00960af41c48043059a0bb4182830f129600241568363064e0d3c51c4327987a0172176c04305c30bc414c42cd80860a645f48a108087017416682bb053210dc21982eb07aa28e402182e70a8a16c42d5840d148a15ac020860b0d86290a166c29905de0bcc3978309061e0f54508894b1472) (ReplayFast.packedGroup 6 0x223430186410ae614da16ac123024a1b8420985a502521a1408c843904f612fc24785930caa196461385370ae60d5c31141038b4a0494094868500ba048c08c84390a12040c22985350c6a1904327888d033206540cf86f30dfe1c9c0d484a3091e163c04e41038a1201742d2812502521a1421a8123023210e413d8c3714921c9c259819f08aa11fc446871d064a196c320858f0a660b5404e84d70e460a5c1c084cf0376146c0814081844a16942b48123024a1b8412081290d0a048402e843504ee046421c827b01020ffc04e835b186e15042a18a490e4e142426b84b3033e163c329865b0c8a22342bb81e907f61c0c279872286b7017409281290d0a24ac00f801d0e3a11b4376420b803a24aa040c569086a10bc13b826b0102167c2cd853f08ee13142b240818246049c105405d885e048c13581270a8a01742cd80810417145c28a80c28103017413885450af2048c09280810416036c06c854b0dcd082e2a2842f04d6166c2848129024a0e0c105839106b6035c340839986721c321c8c25f076a07c413885450af201f42d283d3079e04a408c8125087209ec046862308a618fc61b85330ada180c1b480d70d02067c38a43698252048c344819f0ed1082e13885450af201f412f842f04d616742cd850906d2082a1c1c123024a1dac06b871680fb048c092807c86d304a4092835b01ae092434086f90682128c38a435b8252048c344832f86721d8212fc123024a049c35a80d70d71082e12d825f07a60f3c08c83b50c4618fc19740818a8a10bc135805d0b36142413885790252048c08c843904f6049c0408c370706082c3b386a910e61b14438886f0b4a08bc0f883b5033e0d6c2dd85d3111a0424108c11101e20322105c129024604641058211024203543c287870d1a0da43c143838252046409281270e261cac39486850d6e1c9c105821106d316940f883b5033e22341adc641065f15ac29940818a8a10bc135805d0b3614242ce82710af2048c09284530102082c108832f06b61ca406a878486b704842848119024a169c0f883b50a6a18f432085e9111a0d6c046836901aa0dde208872086d3123c09481230d1a08dc0ca878309461d1a1adc12902460d6406a868d06721de21acc129024a1a141abc3390e410cbe13885450af2048c09282f50ade1caa17ac0d508021e1a090c123024a049c35d80d50d6d02362d381f1076a140429a40818252048c08c8125024e1d9c35488730e261b1443885a5080207c41da85350c7e21a420883390c45017613885450af204a40918119024a10e413d8127013a168c04682f50ece1aa443987130d8a104c200805d065e067c0cd886f0f4a30dc234846b10e2218c43483b5003e0cfc032861f024216dc0788080865f049438982710a8a15e44398401045e048c3b384130496049c36281290d52168c08c843904f60cbc446865b0c821654284835710de30dc229835910e2119c431833f0766180a1acc2710a8a15e443981270d8a0ed42b5853686af04644468633024e1b1409486a9086a09dc1a082370c06114c1da854110e10cbe09187670826092c09386c502521aa42d1843504ee04640f681e303e207a43d2885510e22124194886f06820cbc2a081ff0a121464435859510da0e94473432f88a611b40e388630c620ecc3114329887209ec2348c3680bb09c42a285790246049404e808d05ea10e413d848f097e21bc249805d064f09ec135818e810b02142db85fe811b048c092854d0a92023217ac123024a151c03ec07d0ed90bb64d2830f12650b8e1c78924842f085c0dc42d5875a136429942c58b3605fc2cf41ff83fe13cc2a142ab8002310a153c36d052507ce0dc81f303750a961b6835285470ddc1c8835a853f11e4181429d82520494138843904f60c7407042998252048c036428f8246049c2d942818a7213fa13fc56b0919043e0878c690ba909f62e6832c84f308bc2bb4273899206da136c00f11fd095600b894082eb23fc007893a82e305c41378174846f067c1a081c6840707c41da80cb0b7a0212089c0630492044a0d0c1f50342053a100c1f10a6507ae00982ce83cb00b417f40ad857a12ac2568477015906ce26082ba83630d0c19141ad87fe159c262857a834b129c25781a5186d05ee15d82bd023f105408f41598ad6139a0aac8db0aed04e61ea8352826b0b0c148412b88da055208fc3b90095045e16a804281c713541ae40dd8022005c55040d3805a11ec18040bd8842108c21285490486179a05dc2010c0902b620c82550a36166a054c3c504060342047c1ad011d029625084be814715e423b809f823e15ea02ac007015901462758237089211dc2bc403f807e04d2025c03f0545010e01f843a80830a0401fc043007e11ec143804b17fd00fe02a8443088a01542648051013e0104052803f009616c42d780a309020e64238813b025e2782051c09f008215ac028409f80aa133c051805100aa110c021809f149e02a426480dd0ad62fc41e383d9136600bc180830517be1232054c09f00aa02a42648a4c815302a404f80a300a2010c14385af0b5a09cc136856b10f6087401784e1000a0dac1b78a130016263a054c051013e293c2c085830146015410286370a92082410984c901ba2fc405481b5037a138a054ca4f01460d2c02a85af0b5a06c442880a911a6))))) (q (q (q (ReplayFast.packedGroup 6 0x4a435481230ece0464081882910d2065420883390c050296209839c814709c4051407f824e0204362808510e20ed40f8809f024a1c4c09486a902461d9c08c827104f6067c1a0807f03de15e42bd80bb014a08ac0b787ea817719cc09386c502521aa40918767024a092c0848249048a0274101882910aa026c00e81a10f4902960528341033e180c13180f30ba20322052c19f014901fe0cf83b503e208bc03f80a5821a042c13182f70ba2084203fc22f08020d040cf83b503e2180c21381090b760444078807e810b027c0408673024e1b14092871302521aa4091876700ba10d413b811904e2052c04281ed03c607a43d2885510920ca4106886f013a0d0420980a50af614fc05d81ef0a12218c20083b3074d029609386c5024a1c4c09187670232135c27984f110d607bc1fe83af02a9027e040867302461d9c02e812504e210e413d85a90b46169447e886f013a07bc2aa809f186d0216040818b0296021409386c5024a1c4c09486a902461d9c02e843504ee0464138827b04c630d417b85d101aa191443181210f4a00741b0886b014a15ec2a181ef08ce21bc1a08481010e1fac0ccc03102ed0486040818b0296021402e8120831719cc0918767024a092c122809d041a21520a5c12501021c4c091876704e2089c1178849064a07ba090c1270d8a049438981290d52048c3b384350232098c61a85d10c8a035443180bb014a21ac1d78095019103562e882f707660802052c4d709de07bc2008576810b04a4354819b033e1e94194886e81030174094812302320494090808101aa088c335868d010a106c2118421075e0ea41d983b50efe1e043b88785014a04ac04e814b031622340cd819f0e6a08843c1418b886a048c0f681e90e6a1d4427980ba829710d413b81230cb619342c885090a7e135c277829e825710d4217827704d614542a082c50a7d0296091866b024a08f41218757041a0272042c12301020354094868d0cd6088c090805d04ee04640928271014a1cd400e819b03da04ac04e80850f0616a41a0814b047a1d5c106878508ae062c2f780870122024c2e18751184e14dc26b81d08317048c092827104f600c4019817705c1052e0f6819b003a098c0c582f70331021609481230d1a0464081877900e21d1c19c84e9047e23ac042412b824207b4094812301aa1a340cd801d0446046421c827b0b46090c0c5888d04c603c432d82f7010e10741a085930f06123c25f40a58246020406a81290d1a19ac090805d02320494138812b014a096c0f181f103d21d5c3c2875106521e0c1a0820d013a052c28485190f02102c2c886590c460bd4192c4f10af5052e091812501aa19ac106809d02521a341a08223086a09dc08c814b0a820e6c17a878707fe114c26b8a590aee192432585e90c46162411b420d886a10bc13b826b0a2e1504162839a814b08340524103887209ec25184be814b020406a812b0252048c346805d02320494138843904f6040c0ca819f0e8e1e0c05284bf0442123c25187710ef202740d6833f081e15e42c982f511cd0a7e2bb87868207020406a812302061d4409081290d1a04640958223065a173413182f704021dc4110878304e20a7c2bd84f905aa1dfa081c119010203540958223065a173409080930206033216ac0950032033214fc08101aa048c092827104f61e1c13ec48102de0b82110c43904f611ac61b4201803e0cfc0d4c0cd033303c4043412b824616a42d3878306521e12081c08102460354090812900321a32040c12104ee04a40918119024a09c413d81270dc21a1412080810e5615ec08184f109de1c0c0588723043e07a404b83af11da062c37683290e4e067c19685cd019a007c095871c831700740cd827d0199040e138812501021cac2bc857b098a048c37082410cc6048421c827b0e5207c41da8103186e1c9c0c585550332087c38184f70891066609281290d0a067c0f885a7023217e41318c6905ee0664092812306ee1b820ccc12502521a1409186e10226056c0b5872100ca04420c5c12502521a1413d843901021cac090872903e20ed40818c370e4e067c2d382710af6135c09186e10482017408c809d0826081c446865b0c82164c25985368207049439485a704e215e42bd84d702461b8412081290d0a198c08c843904f6114c0bf8537097e1904393819f111a08840b786f2813710bc13585550b7e0b12040c123024a1b8412081290d0a048421c8569044a020439481f1076a040c1ff809b08a6062c0cc8195033e1bcc37f8727094606a20c5c56907fe0ed40f885a5024a04a434281230dc210bc08c826b111a17e432086110bd614d4284859f091e0d64608872709461c8437f841100ca0cd400b818a813715a40f883b502060ffc2d2812502521a142178119087209ec1358c370e4e067c1a0888d04c6190417b85d1013614d46088509091e167a04dc56907fe049413d8439186e1c9c22a871d0c9a1904094868506820ed40f885a502461b8402e811908fe0c941008577084e136426d810b0222026c0644201876a10bc092843904d615cc1fd82010e46142414b859f063a0c8c014829e8207169409281290d0a048c370805d085e046421c827b04d6040c2cd809d08260b542298c370e4e067c259841e85ab048c09286e108261694094868502320b54393819f0682) (ReplayFast.packedGroup 6 0x13b436e80b10dca0fcc04b808d0966263200fc07f00fa036c092812301b2007a028c4f700a1007603f807d01b2036c0918125003a007e20286da803b01fc03e80db01b2020c0408123024a197c21c827b097e30dc05186e7044a0fdc2d28453025219ec09386b100ba10d413b81190c46109c30e864b0ba618242bb84d7003a1b5c00f82d10516014c372853f1256165c1ff405389ae048c09381250d6210d40f884d9019a014c36e401d89ae020c09181250cbe10e413d84bf186e028c37381290cf6049c358827704e2025411086e50d9a07c426d801d0da6029406640838246049c09286b107660ed436b80950dc9020603e812300fe036c06c8125025219ec19c86da80fb04a409180810d120cbc03f825f010a0e0c1da81f101aa048c09280810daa0fe4094868900ba046421c827b00fa02742038623084e19642dd85d301ea12fc247859304ba080406b875d003a0884399407d80fe097c0428383076a07c406a8123024a020436a83f902521a2408c843904f60324213807d097e03ca03ec0d500fe097c0428383076a048c09280810daa0fe408c80c9084e174c2dd86230c7e07c409486890cce10e413d876101ea30dc081845301461d1429b807d032a019c26c820101061d8c05d875c81eb048c04080d500fe097c0428383076a049436a83f90232032421381f102521a24079c3690032035e2e985bb0351032603f8123010210143b0409f8b7e15ec2b2408581aa048c040866700fe049404f80c9010a100c20387650256027206ac1230102199c02e812504e210e413d85a90b46169447e8769013a1db461b809b0af503260918081024a1b54333807f04be10d413b83af07520ecc3b187650eba04ac04e809506d202ec06485410a8607fc28c84ef0e9e1d5403e8229012607a41238626819302541b481230ed2027c094868904f609ac229846d0e66007404382f70c62071c2478493031e1d1205dc12302521a2409286d5087200c401a808b0ebd025621c827b0129027e09181290d1210e413d8341067e1da43ae809588ce30da042c07f0246049404086d507f204a4344825f023210e413d86230c36109c3258c130b76174c0428769186e0ca423387330eba066c0f68200810b01fc091812501021b541fc81290d12097c02e82710872067c04284d70af601f423f84810ebe0b8404a8763013e1d3c0f48847040200c4045875c813f048c09286d5045e09dc138809f006203ec052c09103a1027e138827b02ed025609181250daa09c413d809503321882042c12302521a2409286d504e209e43b6857b09de13c43b1874f03d20b52040c07f04be04a40918119024a09c409380d708121a04042809d0b46027c38a8341010215e42bd81ad09ae11ec052838309de13c4387870101620fcc1d780970c36261461183d706e5029613880810af202140d6847b087a15ec26b8129024a01fc06b8681013e1c541a08123013a168c204825f087207c41da80c901aa115438480bb024a01fc06b809f0e2a10240918085013a168c09486810682097c1da805d0232188c32c86ab0149035608c8a2d0a6e0f3428040c98a4a04a409286810e2a0d0408c843908a611bc29b863f0c4602ee1fa83f30e162f9c3874081817604a4092807f01ae1a0404f87150682067c0918085013a168c040840904be017408c807d07fe0fdc52884b3149203241c181f1076a180c31185750c7e14da064c129024a1a04495801f003a1c2423686ea817704a4092807f01ae1a0404f87150682067c0918085013a168c040840904be017421a8277023209c424785930cae19642f481c708a6030c2bc807d07ee188c1da83830176150a061c27108ee06b205dc4d70ca6191432c8119024a0fdc2bb862304520ebc38084f30e1d027e0918125010a02742d18081025201fc06b86810cc2102412f805d087209ec25f8c37091e028c2c9807d07fe19641fb809f07060ca410586ea813f04a4092868102320ed41cc8622810b0204094812500fe035c34086610812017421a82770246046421c827b010a1c5425f8c370206127c05186f90e1a01c404f807d032a018c19c897b0b4a165c0bf89770a7e25cc1c185290a560aa2042c12500fe035c3308123024e021406180bb0705030e094812501ae1a0437c83410b52102412f8119076a030c3008c690225030e092827107ee1c6406a8578810b020403f80d7085e049413580850b3e167428480c3070603241fb871901ab155404f40c980fe097c1da81f10252049406b86810682067c2d4808108120464138827b0c06188c31f853309ae15ec0b7822c8187049406b86610246049c05dc20d0256030a042c129024a035c34083410b521984204825f0232123c252870d00ca027c042838302561c441d480f4810b0ed4042409f824a198413883f707e61c6438782f90af5021609481250d020d040cf85a9086a046421c86230c0218c460581c7066a114c22a82af05ca1c22040c129024a01fc06b86810cc2097c091825d049604241248245013a1be43828103041a1c541c183410032080a03fc123024a02043b3807f10de02141258249013a040c4144085824a020438981230ece19cc21c827b00fe21bc25f8c37014607bc1178401091e049c362808510e20ed40f8809f02521aa402e81190176027420985930cb2188c19c88688177)) (q (ReplayFast.packedGroup 6 0x11c00e822300fa01c40288123024a03a400c842f04d6007c4d8859f0996159423d89a500be01fc23f808112ae0174042c12304e210e413d832102e61cea040c33105dd01fe094812304e209ec3c386910e820fe40b9803102be0cc43be405f844604a4091827b04d612040ab816b0f0e1a443a583f902be017c0c8401f803e01c200ec07100fe11dc00e808100e201fc23b812302521a240238019024a03a4138857b010e24cc01a80850ebd021e0148302810b10e4018837506450206038807f02460494074801904e22694040857b010e02143af408788ee0c241ba899e810b11dc21c808386ea0c72040c0190246049407489a500e201fc23b807d0b2e014409486890682011c3b383f9024e1ae4477843504ee0464138843904f609ac3b68565045e11fc26884c50ebe14bc29f832107a21dac01883b5184901fe02381230ece0fe409486890cce01f40388051024a03a400c842f087209ac4d8859f096626b403f847b0aaa26943b6822f08fe1d7c1778321066200c40af407f899609c404f407d80e2014400c8123024a03a406189b100fa1dbc24983270e8901f6091812501d200640288071018609c40d6847b008e04a413d826b044601fc1fc807d0d2602040c8805f02be00c401981730e850206091827104f61d340ab816f0e8501f64d2807d136101fe4d889a502461e2403ec49309221252038c123024a03a400c89bb00e20144240827104f601f42a5816f0e7901f6091807100a21204138827b02de1ce2038c123024a03a400c89bb04e215e4028804711de1e1c3b683f90a9a088c3c88071041e048c0948691033e0464131838501f200cc01a848c80e3049c09186bf0cde078c0f88759041a1e3a029c1790252048c03e40518032048c09280e9025209c421c827b00a215e44dd8053097e01c43c3876d0d2215343c88103010201f43a5407184f610e4091827100a215e400c812501d226ec0298c37097e10bc135856b136a01fc3b386670a8e01c43b7407f885e048c135854b0a9219ac3c480718b36127c2df40538ed21e0c2a5878a80a301c40238019024604940748271024e01fc23b805301021af4336878b00a215ea040c123087209ec61b866901461df203fc07f00e20064091812501d212644d8407f80e2048c21c827b018612fc3bd4071808e0064091812501d209c421c827b04d6020403880c3035a12fc4d8847b0f061e3424b89a50e920bac0c8807f0eed01c60948123087209ec04184bf186e040c0388957010a1a44033874a810b04a409182710af60214033865d01450216332817e810704a4091868f0f161554041874900fb01c403e408384e2048c3c5857b0cda049c35e857d024a05e424d89b100a3014417c87530162024c4bf40818032048c09280e9085e10e413d826b0ad20ffc02984bf1362167c3c184cb0aca11ec4d282eb06621ddc4ab807f86420176012829880a715a400f40478032048c09280e9025210e413d86d50dc2197c33d80470dc612fc61b80a30dce152c4dd83ff020601fa023c123024a1b8436a80e9003210bc21c826b00a626c402e86e70a9611fc24089bb0db21b3c1ff859f0996159423d89a50642011c17783310532255a035c17900d50176091812501d2006402989b1096626b432f82710af215ec04d86e9035a124c248847b092a2692029c12502460064074805300ba1b9a03fc6d100e21b6c03ec06712ad0176138857908ee15ec09281230cbe049c358805105f21b4c36e80b1012e25fa029c123024a1b8436a80e9003215a42a589bb003f11dc00ec4d30ac9006621a82770252048c08c812504e2049c02e807f00fa036c06c86b10cf6007437185a9033e0d0400f8053091e006404e80c3048615e42c986e70ca6195c32783f7044a19142f486010aee071c1da84d708a6150c372401980a6123c00f812500fe01f406d81290246036433d801d0dc60d042d4865f023209c40408019046e18c431183f707e61b9c36e85790af6155417c401980fe01f406d80d90102014c00f81250252048c33d801d0dc60d042d4805d086a09dc08c827104f6114c00c85970af21b9c1fb82250c3619142bb84d70a861b9422b814f0d9900662298081024a04a4091867b0682067c2d481270d6210d413b85410dca07c422a86d70106049409481230cf6049c00c86b08107049409481230cf6049c35881190872032c2e785cd0b6e187404383f507e600c436c808b0db9014e029812500fe01f406d812301b209c42bd86e7003a1b8c13d827c81030494091865f024e1ac41d483b50dbe04ac3724053803e049403f807d01b604a409180d90cf600743718341033e16a432f81270d62017408c84d700a61b9c1fb82250aee192c31183af07520ed436e86df0dca13cc09586d3013a07a405e4053803e049403f807d01b604a409180d90cf600743718341033e16a432f81270d6204641388579098a014c27884f909ee1b9436e844903e20ed41f985550c460274121820704c5014e1388579003e049403f807d01b604a409180d90cf60074371819f0b52049c358805d023210e413d826b0da6087c0f48053013a06b4121847b04c6223417b865b0b26124c368819100be0444018832102e61b6401b82e080a7049409186d304e215e426281290cf60d0432f81270d6210bc08c826b0b3e1554284844905f2) (q (ReplayFast.packedGroup 6 0x17e00c809a809700640894043803201fa020c01902f500fe00c80788073006402540358032010a019c019008100c60ef814e8047045435680c103ee034200cc03500460064012819f0032008c0128439085e019c21a8123007e049c06083890062266c4af801513de0a3c31d89f6806300640118025087210bc0338435024600fc09380c1071200c4147801700c500c600989570c7625b200cc01902e9008e01c8435085e048c0938023006203040028289074500c6011803500320684004829c804700d4091812500ce039c00c8127050a0a3c00280c1071200cc018893b13ee00240038022806725145148009000e282c48f8984806309b4004800701c2008e31d899f123e25fa00cc0350032008c48c890f0072249c00b8915051e013c0f14023806a00640078039053200ac0df819a80330064481800f12bd006613d8277029a09ac0c6803100ce00641028129024e1b2c4e0890b002e060403b89d10d2a19e4011806905ae1a8a018c031006a05bc21c827b04d60c7c0c6803304f609dc0a6843900620c7c0b7890312b6257c4b4896302ca04f41858794806b017c01a4069827a05044ed40678252048c0d480690069018e0d58964806b00d40ca895e806b004c0cc40338252048c092803509ea018c3ec80330df5018e03180670ee506a62178123024a06a41f583e9188a312c01581df033e06b4009804f12ed06a60d4828f038e005c0d4c28f03b627ba034c02d00d9019628f849f08dd00e6091812703a100de187816b04fd00d60948123035200d401b80390d0e01a434b40378252048c092867f00d219ea01ac123024a00dc03280350d9d06a60f48035035107a609481250d3a00e434141e3885e048c092819b07d200ac07341db8022243a0e8c1df017d071e0078914837f27cc0d6c04f140106ae00989ee8353048c09286fd00c61b6a0d0c2551275067e0cf89f281d30a14074419f802625a20cdc42f04e209ac10e83ef003106660078902832b0034009890e82df09c413d816e83231134239418b877e27ea0bbc3bb07820d720b9c28718b505a611a810682c313240dc415f82be2d345a283d51685057e60f83db07b22e2a07dc0fb17862d541ed8bb681f703ec1ec83d516a503ee07d8b5c82af13541af415582aa2e7c5d1836f165d05560aa849d166905561b8836d1781054e0ed81fd017d054607282530375053e26781ba8297131c1af4149876e1054021411f823e30ba096c1ab029904ae07e80e6823f0ab408f835e824300a40178ac081b70a1c06d410f8896043a061c02f018501f61e1807c823303f40724117850a2f72089c02900fd04461438c6e811b00b4046410f89860a02086c38f123d042e1958351118a0a341774109871e23a2061c47b0185040e23981ab097d03fe0068aac81f70f5c5de40f987b2084c2a840f585760af415f838906aa0f1c49082fc81e70d541e382fc81d3134c60b40e1801e247206dc47b17fd026e23d809a80ff11e403f40d9847203fa06bc36b0109026e18183df013503560c684aa811b017c04640d386da05a4153408d811a0792066c2b10521032e159835081930cf40a4812d0c65031e10982cc81070dc404140c387ce0c0a05ec167009902ee09f889080f70db403d82a4814b261c05282908163070c5f240a589061182051c13f027a29aa04fc0fd015d026e014809b05fd02761eb863b056a0bca04dc3190085024e00b8092812b084c5eb40838386020a049c00f14d1023e0088a66810b3164042408d82f60c0a045cb13001e29b2043c2bf05250216315829281070a5427d84e681030b0c149407f85760af417f811f060501f61dd82b880f70a541e38305060100fe013803e80f30b4c08b4071898e06fa035c15304ea0542030c01503d5016e003805a80bf00b414c405d8692023a02cc4cf03be06da029c4c90a05007e0b28132803b154c4634019824604940748019003e09c413d816f00b200c40298019024a007409486990d3e19f4120840907f2088c08780f880b3014c00c8123024a03a40948271087209ec499817302d6016419082ed0d350166091812501d20064029827b04e205cc499816b02521a6434f80590a8a19f411183f9003a102412082e907ba18642fb821480b304a413885791376152c35040538032048c09280e9003a014c02c89a500ba00b4030405d860a0bf202cc30502520494174830905da267c02c800902c2015c012805f12ad014e091812501d2006400f801902460494074801d0872014c03589a506420a8402e895680c301844ab406b82460494074801900e2255c0ad802d0252048c0354071803a017e031815a80a70064091812501d20074477811904e209ec093805f126605cc37886c10fee1fa41fc84090482088c02989a500e2151406983dd12ae186430b807900f6177c446861b018e03da038c2710af226ec2a587fc80a70bbc029815a80bf04a4092827104f60382028c44b0a7211ba023c3d505e1007600c8123024a03a4023805100e201f400e805f050e01fc2aa82710af6028c00f84350b2e09dc2a089ad0252048c138827b02de1a1c39f8455010e24cc01a83750522267a03fc2710af626c4259809b1359017e091812501d20064038807d003a007c02f82ed0109017e138827b02de09c42bd85550252049421c808300b1007e0b38996803b) (ReplayFast.packedGroup 6 0x29e094828501ee134c098804300562354625821b0dea07cc08a81dd188a08d405381070066022414d413192c20492094c01701a9049609b86508247003c548406d80da012a090c9610085012e08a804a822706f446a40a38146223c52e410f800e158a085c0171111041609e812481ef005c065847b011a035609b8888819704dc05dc00f0153004c5324097800e0662043c145111d0096012875a80cb0cac08580cb069a0bca021c06500862cf4038c16700620572032c0430f6617ca00ec2d70039014600381168087010c0288b5705ba2cf2028c04314f2010c5ad8065010e01445aa807116ba22dc0558b5080e3013c5ad40518086014403282d706cd01460088b508087035404c8071010e019404b805106960fc4021800f0176010c0058a8907aa01ac5428a830a4e04fc09887c5037a05d2021c0430151011602385f50271010e264844f00d601140078a83151229bc09f8131027206f41b1804304e6014c1be81f880e301940288097010e02a416b800f01662a22028c09900ca025c07b807100a230f40828b1f027e005c592889116cd02ee5418a85017629ba082c4d506f63034071839707dd01c6028809700e2019207bc8b70be501c6038817b0295025e04b80d480cb019432340d5801e2a1a054c0a90156117a059c8d1057102ae1c78c5280cb02ac043830900ca2d4409a8a788157021c5e885f28153005c5b44099801e29da04bc04f010d01965e8808680a3003c5404031840a00c200ec283098614e42df80510322099c0fa81fb0352147c032810f003a1672022c00b0506113c0e781d106fe02d411887a9008a0012043cb53001e29fa03ec44b015501160228104807f2b7c56d803f15c901e6127818e80d3002c1bd81290559018e005837b0319017e0048198809700ac430867680870d8c04881bd0132025c2818505015226bc359403f807e013c573403f95c6010c21f856b0a5a06f40dc803f040a2b741ea854e80872b8c01f8add07aa0d4c1ea83b1157a002c1b182ad060a011a01fc4d51592013c573803f06c6038c1c4882f03a606dc0de81ad14c100fe29388268073045405f802b01ca06d403481688003067c23c800100720aec02187b3057a0e7c02582bf005e00fc1c4834500c622dc02f80790e5a040455c800d14c501e623c804b05761ecc01f8001057a0e7c1a28063008600bc089819f007222dc02f82bf05d201e4080812080f30404561819714bd017e02f82bd07121cb458e8013174d018e0d98141034900e60008043005e00e461e82bb057e00a4059810115de02f4562403f800211e425584a70246052201ccc3d057a000415d8043009600e40178bd515d22d840b5804c807322dc01f841903350006000804b05760af401c807900fa021c07b8062810f021c1b682bf0166059c03140b382022b42031c16f077211e40ad817909560d14031407d809605340ed81a080f30aec143803902fe11e4025816f057a0ee4173834500f212aa01cc47900960af401c88b705760ee4183806280bf017c57b407982f2078a031c0350646105417d403985760af41dc847900720f2406a81a48073114415d847900f2018c17d8343007206942cc803e80c70aec15e83b908f20f7c0a740398576012c0d8400188f20a1c000803905f60f7c15d82bd077200d41a282d305b2129c2ac8955089100e615e83930071017e0098b4e80830034545400180020764132826f00be02cc05a807d046208ec03182bb00820d0c1ff80d58b3200d201cc2bb057a0e7c01c406380fa11e40cf82fb07be0aec06a803480bf09bc1328479033e0ef402f82bb03b6018c06ac34501a9076e15d829703b5076600081d908f20aec0f483c9052e018a0f4c00103b20ef402f82bb057e0d8c23c81db00c60d1425581790526078e0ad816b02ce2b2a0edc1b105750006000804283b3030c05980b500fa017c082412388f2048c15e41d1839e0582090c121159d071e1cf82bc837f05e433b41bb839a085a08cc027023106661438c62831300440cc418196f6003c54d4103820611ba08fc181023e2c1a0c0c18103122e820d6c1450261019621e8064835708f40ec4151843205420a6c4d1029906a629084190a3d04f61418bf882471064253411f83062c6a070c40501c103de0b380f681c303841fa860e818b047c09e812281431054062401980160dec26a801880d306d40508068834311ec1f082fa803b155400e419f805a010a066c30b019a0bba064c4590191066e2158479034904f609e8145166d066600b8a8a823f29d408f8a70832b2ddc5548145178d04b618b803480a314e421e8051025a11ca031c2fb00c60af20b9c00b02e5052e1bc814a80ab03f402a406d868e01b20c6cc2f025310fc1ae412582520494076418b839e09ca0bdc41507dd05d60c5853c81a31ab405f839501a1017e014805e82df11ec1ba41258462041a056c16502b50176092805d0159053e2ac8035068a129a080c313052102be08080ae829b0f841af414984ae166a0a0c2690b3501e603c80428227059c089412985561bd2093c16702d62b32092c5230579048e59381411655047e09f8a72822705ac56040f782d62aea070c33705d60cca060c263070a03da04dc11501c901fe005837b003101e60018c1680d330ac0dd406788f6023200cc35d0032047a031c0190291)))) (q (q (ReplayFast.packedGroup 6 0x15407e8027037605440db81f70065000e0038563010e0ba402d805711aa009c09e875b00e6000c1f4842b0639016e07e802700b6039c08a8013000e006c466806080b70ba403b810f00b6105c08c81af0141016e1f4805b189501de087809f05d2029c0e781cd039203f40138087070205442188033063a015a02dc1af016e046202bc0fd004e001c02b81a700b501ce0db80b700a90176288851309ba15341a7403b80ee05f40c280c1007500965bb8025179621945d88001008a01745e88ba280bb21945d88aa9116e26845e3402596ee01fc554803900e62f044328bb10116011403e8ae300ba0a1415e8025071205541a8407d90ca2ec40458045155201f45bb8165001a006c033804d179d022e4328bb100fa01cc5e083d70116023c5718c41116e2e8a047c8651762022c03e8aa900e62f04006801b050a22dc012815501d5022e5bb807f832a217203ecb5916ee01f44328bb1011e2b8c0b2807f0115023e61e8bc1050a2e8c1c38155010901fe015807f02f22b5403a8b7702ca0574102803b01de026a03fc0ad16ed01f603e801b16ee241c08e8ae280fb2ddc08d8ae310ca2ec445b8195111d01ce61e8878808b0114039807f173901ce04c8085011e0dac5dd836d16660d8c5b781d1039e062c264807d000e2b6c264807280fb112c2828233049a02d406e8ba9050a01f406f85570439023e5b78bb9014a2a82045c147003501fe03f88b70131021e223838680ff2dbc5dc89a1154101165db8c3d013100e6006801a8007000c095401d847e064c196401b803a2c1c00d8b0b06120bbc14882bf05620aec584401d8072007403f4039811e022c57880cf161a0dbc01c8b0f00362c2c0228b1509ca0ec409c81bd07ae2c5c46a8af4808b1ecc03f4039916e01fa00dc01b019e2c3401c800b15e202a40228b1700c60eac264808a807300e403f406386de018a022c045156e017c00d40458152134c039401b80362c1a00ec44f008a021c06d8b0b009e007458a4087808a02a426482d701662c2c02e80868167033c58680b3162d021e0398ab6808b2c3c022800901522adc0438a66808b0114585803994ce00e40544045819e2c3422780d301d20112069c0a9161e113c0698b1714ce113c0678b0d017206b40898af481a72c4458780cf161a04e41b18c2f0282299a01cc039156e05b445b8987161d023e03f88b7161e299c0548145011e223c55b408f8506033c586805f070e2c2c4b08af48037023c5338097156e0c4c0b5801a811f2bc40678b0d011e034c58440cf987a01fa04ac00f00220252017c02f16e9031e0058092817f1bd453c40af85820e3c1a8801506ca0d5415b80e10521028e030811b161101160228b16813303745d44095859e2c22049c01114e501fe0478b0880db2ed4034c01115590176004805c802704dc009405d86360962009c12900d204d4009806d01ae01740e8820517ae0004186406d8002034c04c40138026000403640138026061a036c02f061901a603480a902520aec15f806d00fe014446582a7165101fe15d82bf17a20404567406d815204a4034806d00fe046c5bf407f80da02a4142896100861bd4004818680db048c05489610032010a034c129187a0492031c1c302b101760078a98807300a461640198056045403682ba802704dc01c8013026e03dc0548283001604a437a8043022e04c407b813701522b3c072858b0a1e2fd41028179171a017446040138506004c0128013012a0064034844d0016018c14186f480d302541bd80e302ae105426a807f001605cc04980af00d205dc051409380fe0982034c0950032113461e809301a1018e03180bf072e10fc1f78c0c80c7018c0348343064201a205fc37b187a002c1568c2f06860b9421482a3019e0ee4190809f017d028e09681e48027025461e8012812b04dc04a409382ce17ec0cb80a28027004c0494095821602a40a680a90506002c37a804302be046c04a80c7042603b2063c0c705e1025604a8b9681db03940ae40418862010205dc2830175027e003809e817f18bc1f540bb80560412053c283070d01fe21e844300fd00f60b68313007902960a282cb014902660178b2c812b25845c7407382ca0e2a020c44b020500be0c4802f187a2db40178039987a042a017c0410176123c01780390082029c0914041808201263d980d08083123c017803916de013c5bc4039891e03440178067029d00be017813f152500be0178041017600be01780d10f66060401c8095013100e65bc80f9167900be017818100720344017804905d2060c32180ec80930f545b58bfb16ee0a6c33b80bf034607740c7403981a2046c1748285007223440114039805610a4024402f80e600bc01c414f81ee0102093cc3d08c503960b58ace815302a4006800f15f502a60548a8a80f3017c03c4089824e057203cc3c9009501ce548800f16dd01261f4810480730454039829b0346063c10c8251007100be14386f5022a00bc039829b0092022403c80e4829b002c1418c6e820714ec081414b8ad6122205fc115099206dc35680bf039618a20a4c287070d03460858a0480b301640ef811502a6073c0684141828a058a076c0ed038e0fa209fc00f16e104d661e8650823b05940a340e1866e0382064c19d0191041e0f081aa81830474060404180822bea07fc0ff162d) (ReplayFast.packedGroup 5 0x2cdc4d08a72801b00cc5a7400b8012005400880050035002603480d5153e007c1028b6d00162e6c006800902ca27c44f68bab0266223c0de821f03ce050c056801d047e17b42f8888d020e008c5d9806d11360714003833b17e6017416382c906220e3421340238062007e006808880170354005805516d9002e06a802501aa2db400680090046001c3e48b3100160a0c0b2815d04262d4400f86f500360704056820913e22a7c01d83151345008e06a88b316d900360068889026e0036034800d05d22eac0518b9b131601ac598400d80260114006805f173500360098045005200340038023012e2cc2011c06908f601ec5d5400d80d2004c0068b9b17562db454f80450052029404a8bad017a2d440018b3101060db403d82a7004a0d4423c82bf07120104011400d8026017c022400995b204dc566400580262a7c0028013008a00240298aab12222434013800d1539009e002801300a60114555838f151618ec021802700ad003603280ae801301a40298013000a2aac0228aa5153e002454e80ab02120034012810d013a010c4cc8a7280130114545844d00120a0c05c80be80a701a40098aa2800b01dc039800500262a7c03e810d071e23a4012844b06a20d8c539818b039e074c02d805280fb01a4551407380262a7454581110013002c0048a7314c20594036c6ef00ad0016036800500262aaa002c0d1005a004c54f8a9d00d22a8c1438005018e0b8c02b406d80d201b4016807700262a7c0398aa280ef2acc00b8aaa80e7171c1c7830501e501b60098aa480d701a45d58045000627fc5a8404f809e0112034c4d500d20eac093406989aa0eac0c4405180a22cda030cb2f00062b5a028cadf00062d5a015cadd00062cd2003c007001b2dec0368051178601a4556800d0056006a028cba716f601440308069019a0112028c05115cd01a6034807315ce2ed40358ba700c22dea035caad079200045e6807315ce22dc5bd8bc900d612f40b68145096605c43cd407380e62e9c028c05100d901ce08d80fe80c32ed461e8bc300c22cec1b6807280c301dc01281cf02c20814365402b8056046c573816500c22b9c0df80ac80c32ab40058b3b02362b9c1a58b5d01f60fc403080f1179201ac0a286ed01b21e62015c045005625845ae4073976a30f40394077976a30f45e1836b00ed014661e8bc3010a30f45e1836d1676014406580fe80ef2ed4039c0851785018600888b7176900ae0158c2c805f0004017405b8a4a144202bc02500ab13241d5403382ce01344598ba6804f009c1718aaa804f0a0c37a800b14e5001e61e806c8007000c0a480130089000e043800300b6)) (q (ReplayFast.packedGroup 4 0x1a40058005001a2e7c0b380010012004402280c3000e05741d58205099e13245f28ba5004a06f41c780150369000600080450023002c002800d075613242698be5004a001c0e1803700c10006005800502ce00041d5844302b6023408f400b8016015400f80450046008403880110036046c01f830f008e0072008c02700aa00940b386ef0021009e011801f008a0154005800912c2010c001899d007d008e03481d50016008645b8008803f0154012801f0036002c004800102ce00840a38aa6804301540128039003f002c0048167029a019c00380bd00f21bbc591400b87560abc267800a802b074c02e4005800a059c00a88b3000e01340368b22802b005400ec8b3000d00560b3885d0122007c00e8057009a04ec1b5856b02960cec27084b108b20afc292847500a1001600f8167003a0014001885d026604ec0de88d5000e0154012836b0ad6052c19d84e10962116415f852508ea2b7a002c16710ba008400480930012059c09981bd11aa001c00f806306da0094040801500360164002402180da031415d82db05b2071c01a401f80d200741d584c909a6009400380b1005602f45aa401d82d6007418981330522122c09781e7019200840eb401d862605ac00e804505be181a00ec167028e006c016850f02f201bc03a803c8023) (q (ReplayFast.packedGroup 2 0x2dc402280050241001e5bc8189001202a4033804e8007000c5b58007008a06245e88008800f01a40548b7100160342001c00300d21942001c187025202a4005812305d2000c021809d000d000e0c3800f0152005c00480190006262c538400b805a03d2003c96100110016034811b009610ac1f480ba8003) (ReplayFast.packedGroup 1 0x13000201240098005015206240048003029a00ba002c0690006001c0c480090152))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20741 : (runProg 6 (evenMask 217) (s20741,get4 s20741 0) p20741).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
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
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1511 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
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
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1772 := (m.upC 34 0 [35, 38, 2] (by decide))
  have Z1774 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1932 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1944 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1978 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1980 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1991 := (m.upC 38 0 [36, 46, 54] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2142 := (m.upC 41 0 [40, 45, 57] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2192 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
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
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2410 := (m.upC 46 0 [47, 38, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2939 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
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
  have Z3020 := (m.lowC 58 0 [59, 56, 62, 50, 42] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3055 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3060 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3066 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3140 := (m.upC 60 1 [61, 52, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3154 := (m.lowC 60 1 [61, 62, 56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3175 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3224 := (m.upC 62 0 [60, 58, 30] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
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
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 44] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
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
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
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
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 44] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [37, 38, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [38, 44, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [42, 59, 61] [] 0 0 (by decide))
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
  have Z5883 := (m.poolC false [6] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5914 := (m.poolC false [33] [15, 63] 0 1 (by decide))
  have Z5922 := (m.poolC false [36] [15, 63] 0 1 (by decide))
  have Z5930 := (m.poolC false [51] [15, 63] 0 1 (by decide))
  have Z5938 := (m.poolC false [54] [15, 63] 0 1 (by decide))
  have Z5942 := (m.poolC false [57] [15, 63] 0 1 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [63] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 9] [63] 0 1 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5979 := (m.poolC false [3, 18] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 36] [63] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 54] [63] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 57] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [63] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 9] [63] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 12] [63] 0 1 (by decide))
  have Z6045 := (m.poolC false [5, 17] [15] 0 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 33] [63] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 34] [63] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 54] [63] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 57] [63] 0 1 (by decide))
  have Z6096 := (m.poolC false [5, 58] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6104 := (m.poolC false [6, 9] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 12] [63] 0 1 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6116 := (m.poolC false [6, 17] [63] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6160 := (m.poolC false [6, 57] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6177 := (m.poolC false [9, 17] [15] 0 0 (by decide))
  have Z6196 := (m.poolC false [9, 33] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 54] [15] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 54] [63] 0 1 (by decide))
  have Z6224 := (m.poolC false [9, 57] [63] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6293 := (m.poolC false [12, 17] [15] 0 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6297 := (m.poolC false [12, 18] [15] 0 0 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6320 := (m.poolC false [12, 36] [63] 0 1 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6336 := (m.poolC false [12, 54] [63] 0 1 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6340 := (m.poolC false [12, 57] [63] 0 1 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6351 := (m.poolC false [17, 18] [63] 0 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6364 := (m.poolC false [17, 33] [63] 0 1 (by decide))
  have Z6365 := (m.poolC false [17, 34] [15] 0 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6367 := (m.poolC false [17, 34] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 36] [63] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 40] [63] 0 1 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 57] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 57] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6540 := (m.poolC false [33, 36] [63] 0 1 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6556 := (m.poolC false [33, 54] [63] 0 1 (by decide))
  have Z6560 := (m.poolC false [33, 57] [63] 0 1 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6604 := (m.poolC false [36, 40] [63] 0 1 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6620 := (m.poolC false [36, 57] [63] 0 1 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6640 := (m.poolC false [40, 54] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6660 := (m.poolC false [51, 54] [63] 0 1 (by decide))
  have Z6664 := (m.poolC false [51, 57] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6696 := (m.poolC false [54, 58] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h54 h57 h68 h73 h75 h82 h83 h85 h89 h103 h110 h115 h118
  have u3 := posOk (f:=f) (i:=3) ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mpr h3)
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := negOk (f:=f) (i:=68) (fun eq => h68 ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := posOk (f:=f) (i:=89) ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mpr h89)
  have u103 := negOk (f:=f) (i:=103) (fun eq => h103 ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u2 := (R u3 (R u1 Z3 1) 3)
  have u5 := (R u3 (R u1 Z8 1) 3)
  have u17 := (R u3 (R u1 Z10 1) 3)
  have u33 := (R u3 (R u1 Z11 1) 3)
  have u67 := (R u3 Z88 3)
  have u11 := (R u75 Z512 75)
  have u25 := (R u89 Z1254 89)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u54 (R u49 (R u21 Z2688 21) 49) 54)
  have u81 := (R u113 (R u89 (R u65 Z876 65) 89) 113)
  have u177 := (R (R (R (R (R u49 (R (R Z2505 u17 17) u33 33) 49) u50 50) u51 51) u53 53) u57 57)
  have u193 := (R u177 Z3765 177)
  have u195 := (R u177 Z3767 177)
  have u197 := (R u177 Z3769 177)
  have u199 := (R u177 Z3771 177)
  have u200 := (R u199 Z3823 199)
  have u186 := (R Z3847 u200 200)
  have u198 := (R u197 Z3854 197)
  have u187 := (R Z3855 u200 200)
  have u194 := (R u193 Z3866 193)
  have u196 := (R u195 Z3868 195)
  have u189 := (R Z3869 u198 198)
  have u134 := (R Z3372 u194 194)
  have u138 := (R Z3412 u194 194)
  have u146 := (R Z3488 u194 194)
  have u147 := (R Z3500 u196 196)
  have u149 := (R Z3521 u198 198)
  have u162 := (R Z3632 u194 194)
  have u163 := (R Z3644 u196 196)
  have u165 := (R Z3665 u198 198)
  have u169 := (R Z3703 u200 200)
  have u180 := (R Z3793 u194 194)
  have u182 := (R Z3810 u194 194)
  have u183 := (R Z3820 u196 196)
  have good : Claims4 f s20741 := ⟨⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5484 u103 103),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u96 Z1457 96),(R Z6442 u83 83),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u48 Z2364 48),Z3618⟩,⟨⟨Z375,Z5757,Z375,Z375⟩,⟨(R u96 Z1658 96),(R Z6786 u68 68),(R u96 Z1658 96),(R u96 Z1658 96)⟩,(R u54 Z2749 54),Z4757⟩,⟨⟨(R Z719 u110 110),(R Z5956 u68 68),(R Z719 u110 110),(R Z719 u110 110)⟩,⟨Z1922,(R Z7089 u82 82),Z1922,Z1922⟩,Z2995,Z5116⟩,⟨⟨(R u21 Z1160 21),(R Z6177 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,⟨(R Z2183 u110 110),(R Z7524 u82 82),(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3223,Z5298⟩⟩,⟨⟨⟨Z160,Z5505,Z160,Z160⟩,⟨(R u32 Z1521 32),Z6588,(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u48 Z2461 48),Z3761⟩,⟨⟨Z499,Z5797,Z499,Z499⟩,⟨Z1755,(R (R Z6810 u68 68) u83 83),Z1755,Z1755⟩,Z2817,Z4811⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z6008 u68 68),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R (R Z1974 u110 110) u118 118),(R Z7188 u82 82),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,(R Z3049 u115 115),(R Z5167 u103 103)⟩,⟨⟨(R u96 Z1232 96),Z6312,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u75 Z2235 75),(R Z7593 u83 83),(R u75 Z2235 75),(R u75 Z2235 75)⟩,Z3264,Z5362⟩⟩,⟨⟨⟨Z277,Z5584,Z277,Z277⟩,⟨(R u32 Z1575 32),Z6652,(R u32 Z1575 32),(R u32 Z1575 32)⟩,(R u113 Z2509 113),Z3864⟩,⟨⟨(R u75 (R (R Z560 u67 67) u73 73) 75),(R Z5834 u103 103),(R u75 (R (R Z560 u67 67) u73 73) 75),(R u75 (R (R Z560 u67 67) u73 73) 75)⟩,⟨Z1821,(R Z6932 u82 82),Z1821,Z1821⟩,(R Z2892 u118 118),Z4957⟩,⟨⟨Z999,Z6066,Z999,Z999⟩,⟨(R u48 Z2050 48),(R Z7402 u82 82),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3103,Z5220⟩,⟨⟨Z1322,(R (R Z6350 u82 82) u83 83),Z1322,Z1322⟩,⟨(R u112 Z2281 112),(R Z7615 u83 83),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3393,Z5399⟩⟩,⟨⟨⟨(R u3 Z305 3),Z5707,(R u3 Z305 3),(R u3 Z305 3)⟩,⟨(R u32 Z1636 32),(R (R Z6718 u68 68) u83 83),(R u32 Z1636 32),(R u32 Z1636 32)⟩,(R (R (R Z2651 u50 50) u51 51) u180 180),Z4148⟩,⟨⟨Z653,Z5868,Z653,Z653⟩,⟨Z1865,(R Z6967 u83 83),Z1865,Z1865⟩,(R (R (R Z2967 u50 50) u57 57) u186 186),Z5068⟩,⟨⟨Z1095,(R Z6120 u83 83),Z1095,Z1095⟩,⟨(R Z2135 u73 73),Z7446,(R Z2135 u73 73),(R Z2135 u73 73)⟩,Z3154,(R Z5260 u103 103)⟩,⟨⟨(R u32 Z1414 32),(R Z6392 u82 82),(R u32 Z1414 32),(R u32 Z1414 32)⟩,Z2338,Z3460,Z5429⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z5491,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u21 Z1475 21),Z6536,(R u21 Z1475 21),(R u21 Z1475 21)⟩,(R u48 Z2405 48),Z3654⟩,⟨⟨Z382,(R Z5765 u103 103),Z382,Z382⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6792 u68 68),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,(R (R u54 (R (R Z2756 u50 50) u53 53) 54) u182 182),Z4773⟩,⟨⟨Z738,(R (R Z5973 u68 68) u82 82),Z738,Z738⟩,⟨(R u54 Z1930 54),(R Z7098 u83 83),(R u54 Z1930 54),(R u54 Z1930 54)⟩,Z2999,Z5138⟩,⟨⟨(R u21 Z1164 21),Z6208,(R u21 Z1164 21),(R u21 Z1164 21)⟩,⟨Z2189,(R Z7535 u82 82),Z2189,Z2189⟩,Z3228,Z5306⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5537,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u32 Z1532 32),Z6602,(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2473 112),Z3826⟩,⟨⟨Z503,Z5803,Z503,Z503⟩,⟨Z1761,(R (R Z6815 u68 68) u83 83),Z1761,Z1761⟩,(R Z2835 u115 115),Z4854⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z6024 u68 68),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1988,(R Z7207 u82 82),Z1988,Z1988⟩,Z3055,Z5184⟩,⟨⟨(R u96 Z1242 96),Z6322,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2249 48),(R Z7597 u83 83),(R u48 Z2249 48),(R u48 Z2249 48)⟩,(R u48 (R u32 Z3284 32) 48),Z5370⟩⟩,⟨⟨⟨Z284,Z5603,Z284,Z284⟩,⟨(R u32 Z1580 32),Z6670,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R u113 (R Z2521 u81 81) 113) u115 115),Z3877⟩,⟨⟨(R Z588 u11 11),Z5848,(R Z588 u11 11),(R Z588 u11 11)⟩,⟨Z1833,(R (R Z6946 u82 82) u83 83),Z1833,Z1833⟩,(R u113 (R u89 Z2928 89) 113),Z5054⟩,⟨⟨Z1014,Z6076,Z1014,Z1014⟩,⟨(R u112 Z2076 112),(R Z7407 u82 82),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3109,Z5231⟩,⟨⟨(R u89 Z1336 89),(R Z6362 u82 82),(R u89 Z1336 89),(R u89 Z1336 89)⟩,⟨Z2300,(R Z7622 u83 83),Z2300,Z2300⟩,Z3399,Z5411⟩⟩,⟨⟨⟨Z320,(R Z5727 u103 103),Z320,Z320⟩,⟨(R u96 Z1645 96),(R Z6739 u68 68),(R u96 Z1645 96),(R u96 Z1645 96)⟩,Z2672,(R Z4224 u103 103)⟩,⟨⟨(R Z667 u73 73),Z5872,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨Z1871,Z6994,Z1871,Z1871⟩,Z2978,Z5072⟩,⟨⟨(R u54 (R u21 Z1104 21) 54),Z6138,(R u54 (R u21 Z1104 21) 54),(R u54 (R u21 Z1104 21) 54)⟩,⟨Z2142,Z7460,Z2142,Z2142⟩,Z3158,Z5264⟩,⟨⟨(R u32 Z1425 32),(R Z6409 u83 83),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R Z2342 u110 110),Z3515,Z5455⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z92 1) 3),Z5496,(R u3 (R u1 Z92 1) 3),(R u3 (R u1 Z92 1) 3)⟩,⟨Z1482,Z6548,Z1482,Z1482⟩,(R u48 Z2410 48),Z3688⟩,⟨⟨Z459,Z5780,Z459,Z459⟩,⟨(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R Z6798 u68 68) u82 82),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1735 u2 2) u33 33) u50 50) u162 162)⟩,Z2795,Z4782⟩,⟨⟨Z748,(R (R Z5979 u68 68) u83 83),Z748,Z748⟩,⟨Z1942,(R Z7103 u83 83),Z1942,Z1942⟩,(R (R (R Z3023 u51 51) u57 57) u187 187),Z5142⟩,⟨⟨(R Z1198 u85 85),Z6224,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R u75 Z2219 75),(R Z7546 u82 82),(R u75 Z2219 75),(R u75 Z2219 75)⟩,Z3234,Z5312⟩⟩,⟨⟨⟨Z247,Z5547,Z247,Z247⟩,⟨(R u96 Z1548 96),Z6616,(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u112 Z2481 112),Z3831⟩,⟨⟨(R Z508 u73 73),Z5812,(R Z508 u73 73),(R Z508 u73 73)⟩,⟨(R u3 Z1772 3),(R Z6844 u68 68),(R u3 Z1772 3),(R u3 Z1772 3)⟩,Z2840,Z4904⟩,⟨⟨(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),Z6036,(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z907 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1993,(R Z7218 u83 83),Z1993,Z1993⟩,Z3066,Z5192⟩,⟨⟨(R u89 Z1284 89),Z6334,(R u89 Z1284 89),(R u89 Z1284 89)⟩,⟨(R u48 Z2259 48),(R Z7602 u83 83),(R u48 Z2259 48),(R u48 Z2259 48)⟩,(R u112 (R u96 Z3310 96) 112),Z5377⟩⟩,⟨⟨⟨Z291,Z5650,Z291,Z291⟩,⟨(R u96 Z1603 96),Z6698,(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2574 u82 82) u118 118),Z3881⟩,⟨⟨(R Z617 u68 68),Z5859,(R Z617 u68 68),(R Z617 u68 68)⟩,⟨Z1844,(R Z6952 u82 82),Z1844,Z1844⟩,(R u113 Z2936 113),Z5059⟩,⟨⟨(R (R (R Z1038 u68 68) u82 82) u83 83),Z6096,(R (R (R Z1038 u68 68) u82 82) u83 83),(R (R (R Z1038 u68 68) u82 82) u83 83)⟩,⟨(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R Z7414 u83 83),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2107 u9 9) u33 33) u57 57) u169 169)⟩,(R (R (R Z3131 u53 53) u57 57) u189 189),Z5242⟩,⟨⟨(R Z1359 u82 82),(R Z6366 u82 82),(R Z1359 u82 82),(R Z1359 u82 82)⟩,⟨Z2306,Z7735,Z2306,Z2306⟩,Z3437,Z5415⟩⟩,⟨⟨⟨(R (R Z351 u67 67) u103 103),Z5744,(R (R Z351 u67 67) u103 103),(R (R Z351 u67 67) u103 103)⟩,⟨(R u96 Z1650 96),(R (R Z6750 u68 68) u82 82),(R u96 Z1650 96),(R u96 Z1650 96)⟩,(R Z2676 u115 115),Z4512⟩,⟨⟨Z676,Z5914,Z676,Z676⟩,⟨(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R Z7040 u83 83),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1896 u5 5) u33 33) u53 53) u165 165)⟩,Z2985,Z5093⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),Z6156,(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,⟨Z2156,(R (R Z7494 u82 82) u83 83),Z2156,Z2156⟩,(R u54 Z3167 54),Z5272⟩,⟨⟨(R u32 Z1432 32),(R Z6415 u83 83),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R Z2346 u110 110),Z3575,Z5467⟩⟩⟩,⟨⟨⟨⟨(R u3 Z146 3),Z5501,(R u3 Z146 3),(R u3 Z146 3)⟩,⟨(R u89 Z1504 89),Z6568,(R u89 Z1504 89),(R u89 Z1504 89)⟩,(R u112 Z2433 112),Z3741⟩,⟨⟨Z478,Z5787,Z478,Z478⟩,⟨Z1750,(R (R Z6803 u68 68) u82 82),Z1750,Z1750⟩,(R (R (R Z2808 u51 51) u53 53) u183 183),Z4802⟩,⟨⟨Z777,(R Z5998 u68 68),Z777,Z777⟩,⟨Z1954,Z7128,Z1954,Z1954⟩,Z3035,Z5146⟩,⟨⟨(R u32 Z1215 32),(R Z6297 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2229,(R Z7553 u82 82),Z2229,Z2229⟩,Z3251,Z5322⟩⟩,⟨⟨⟨Z267,(R Z5564 u103 103),Z267,Z267⟩,⟨(R u96 Z1559 96),Z6632,(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2485 112),Z3860⟩,⟨⟨(R u75 Z545 75),(R Z5819 u103 103),(R u75 Z545 75),(R u75 Z545 75)⟩,⟨(R (R Z1812 u103 103) u115 115),Z6900,(R (R Z1812 u103 103) u115 115),(R (R Z1812 u103 103) u115 115)⟩,(R u54 Z2853 54),Z4926⟩,⟨⟨(R (R (R Z958 u17 17) u51 51) u147 147),(R Z6048 u82 82),(R (R (R Z958 u17 17) u51 51) u147 147),(R (R (R Z958 u17 17) u51 51) u147 147)⟩,⟨(R u48 Z2039 48),(R Z7224 u83 83),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3080,Z5211⟩,⟨⟨(R u89 (R (R Z1305 u73 73) u81 81) 89),Z6344,(R u89 (R (R Z1305 u73 73) u81 81) 89),(R u89 (R (R Z1305 u73 73) u81 81) 89)⟩,⟨(R u112 Z2273 112),(R Z7606 u83 83),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3337,Z5386⟩⟩,⟨⟨⟨Z297,Z5679,Z297,Z297⟩,⟨(R u32 Z1627 32),Z6710,(R u32 Z1627 32),(R u32 Z1627 32)⟩,Z2647,Z3885⟩,⟨⟨Z628,Z5864,Z628,Z628⟩,⟨Z1850,(R Z6962 u83 83),Z1850,Z1850⟩,Z2958,Z5064⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),Z6112,(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149),(R (R (R u21 (R Z1064 u17 17) 21) u53 53) u149 149)⟩,⟨Z2115,(R Z7420 u83 83),Z2115,Z2115⟩,Z3143,Z5256⟩,⟨⟨(R (R Z1381 u11 11) u25 25),(R Z6376 u82 82),(R (R Z1381 u11 11) u25 25),(R (R Z1381 u11 11) u25 25)⟩,Z2314,Z3454,Z5422⟩⟩,⟨⟨⟨Z356,Z5749,Z356,Z356⟩,⟨(R u96 Z1654 96),(R (R Z6780 u68 68) u83 83),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R u113 Z2719 113),Z4737⟩,⟨⟨Z695,Z5942,Z695,Z695⟩,⟨Z1907,Z7076,Z1907,Z1907⟩,Z2991,Z5104⟩,⟨⟨Z1148,Z6164,Z1148,Z1148⟩,⟨Z2170,(R (R Z7499 u82 82) u83 83),Z2170,Z2170⟩,(R (R Z3208 u110 110) u118 118),(R Z5287 u103 103)⟩,⟨⟨(R u96 Z1446 96),(R Z6424 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u48 Z2352 48),Z3614,Z5477⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),(R Z5486 u103 103),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1458 96),(R Z6444 u83 83),(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2402 48),Z3619⟩,⟨⟨Z377,Z5758,Z377,Z377⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6787 u68 68),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R u54 Z2750 54),(R Z4760 u103 103)⟩,⟨⟨(R Z720 u110 110),(R Z5958 u68 68),(R Z720 u110 110),(R Z720 u110 110)⟩,⟨(R Z1923 u103 103),(R Z7091 u82 82),(R Z1923 u103 103),(R Z1923 u103 103)⟩,Z2996,Z5122⟩,⟨⟨(R u21 Z1161 21),Z6196,(R u21 Z1161 21),(R u21 Z1161 21)⟩,⟨(R Z2184 u110 110),(R Z7525 u82 82),(R Z2184 u110 110),(R Z2184 u110 110)⟩,Z3224,Z5303⟩⟩,⟨⟨⟨Z161,Z5506,Z161,Z161⟩,⟨(R u32 Z1522 32),Z6592,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u48 Z2466 48),Z3762⟩,⟨⟨Z500,Z5798,Z500,Z500⟩,⟨Z1756,(R (R Z6811 u68 68) u83 83),Z1756,Z1756⟩,Z2822,Z4816⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z6016 u68 68),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7189 u83 83),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,(R Z3050 u115 115),Z5173⟩,⟨⟨(R u96 Z1235 96),Z6316,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2236,(R Z7594 u83 83),Z2236,Z2236⟩,(R u48 (R u32 Z3274 32) 48),Z5363⟩⟩,⟨⟨⟨Z281,Z5585,Z281,Z281⟩,⟨(R u32 Z1576 32),Z6660,(R u32 Z1576 32),(R u32 Z1576 32)⟩,(R u113 Z2515 113),Z3873⟩,⟨⟨(R u75 (R Z563 u67 67) 75),(R Z5835 u103 103),(R u75 (R Z563 u67 67) 75),(R u75 (R Z563 u67 67) 75)⟩,⟨Z1822,(R Z6933 u83 83),Z1822,Z1822⟩,(R u113 Z2921 113),Z5001⟩,⟨⟨Z1001,Z6068,Z1001,Z1001⟩,⟨(R u112 Z2067 112),(R Z7403 u82 82),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3104,Z5221⟩,⟨⟨Z1327,(R (R Z6351 u82 82) u83 83),Z1327,Z1327⟩,⟨(R u112 Z2286 112),(R Z7617 u83 83),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3394,Z5408⟩⟩,⟨⟨⟨Z308,Z5712,Z308,Z308⟩,⟨(R u32 Z1642 32),(R Z6730 u68 68),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2666,Z4172⟩,⟨⟨Z654,Z5869,Z654,Z654⟩,⟨(R Z1866 u68 68),(R Z6968 u83 83),(R Z1866 u68 68),(R Z1866 u68 68)⟩,(R (R (R Z2968 u50 50) u57 57) u186 186),Z5069⟩,⟨⟨(R u54 (R u21 Z1099 21) 54),Z6130,(R u54 (R u21 Z1099 21) 54),(R u54 (R u21 Z1099 21) 54)⟩,⟨Z2136,Z7447,Z2136,Z2136⟩,Z3155,Z5261⟩,⟨⟨(R u32 Z1419 32),(R Z6396 u82 82),(R u32 Z1419 32),(R u32 Z1419 32)⟩,Z2339,Z3462,Z5430⟩⟩⟩,⟨⟨⟨⟨(R u65 Z70 65),Z5492,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1476,Z6538,Z1476,Z1476⟩,(R u48 Z2407 48),Z3656⟩,⟨⟨Z403,(R Z5766 u103 103),Z403,Z403⟩,⟨Z1712,(R (R (R Z6793 u68 68) u82 82) u83 83),Z1712,Z1712⟩,(R (R u54 (R (R Z2757 u50 50) u53 53) 54) u182 182),Z4775⟩,⟨⟨Z739,(R (R Z5974 u68 68) u82 82),Z739,Z739⟩,⟨Z1931,(R Z7099 u83 83),Z1931,Z1931⟩,Z3005,Z5139⟩,⟨⟨Z1173,Z6212,Z1173,Z1173⟩,⟨Z2192,(R Z7539 u82 82),Z2192,Z2192⟩,Z3229,Z5308⟩⟩,⟨⟨⟨(R u65 Z231 65),Z5540,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1533 32),Z6604,(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u112 Z2474 112),Z3827⟩,⟨⟨Z504,Z5807,Z504,Z504⟩,⟨Z1762,(R (R Z6816 u68 68) u83 83),Z1762,Z1762⟩,(R (R Z2836 u103 103) u115 115),(R Z4868 u103 103)⟩,⟨⟨Z894,(R Z6026 u68 68),Z894,Z894⟩,⟨Z1989,(R Z7209 u82 82),Z1989,Z1989⟩,Z3056,Z5185⟩,⟨⟨(R u96 Z1245 96),Z6324,(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2253 48),(R Z7598 u83 83),(R u48 Z2253 48),(R u48 Z2253 48)⟩,(R u112 (R u96 Z3300 96) 112),Z5371⟩⟩,⟨⟨⟨Z286,Z5618,Z286,Z286⟩,⟨(R u32 Z1582 32),Z6672,(R u32 Z1582 32),(R u32 Z1582 32)⟩,(R u113 Z2550 113),Z3878⟩,⟨⟨(R Z590 u11 11),Z5849,(R Z590 u11 11),(R Z590 u11 11)⟩,⟨Z1834,(R Z6949 u82 82),Z1834,Z1834⟩,(R u113 Z2930 113),Z5056⟩,⟨⟨Z1015,Z6080,Z1015,Z1015⟩,⟨Z2083,(R Z7408 u82 82),Z2083,Z2083⟩,Z3115,Z5233⟩,⟨⟨(R u89 Z1337 89),(R Z6363 u82 82),(R u89 Z1337 89),(R u89 Z1337 89)⟩,⟨Z2303,(R Z7627 u83 83),Z2303,Z2303⟩,Z3433,Z5412⟩⟩,⟨⟨⟨(R Z347 u67 67),Z5733,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1646 96),(R Z6742 u68 68),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2673,Z4236⟩,⟨⟨(R Z669 u73 73),Z5883,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1873,Z7003,Z1873,Z1873⟩,Z2979,Z5077⟩,⟨⟨(R u54 (R u21 Z1105 21) 54),Z6140,(R u54 (R u21 Z1105 21) 54),(R u54 (R u21 Z1105 21) 54)⟩,⟨Z2144,(R (R Z7491 u82 82) u83 83),Z2144,Z2144⟩,(R u54 Z3163 54),Z5265⟩,⟨⟨(R u32 Z1426 32),(R Z6412 u83 83),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R Z2343 u110 110),Z3536,Z5459⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z100 1) 3),Z5497,(R u3 (R u1 Z100 1) 3),(R u3 (R u1 Z100 1) 3)⟩,⟨(R u21 Z1486 21),Z6556,(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R u48 Z2411 48),Z3708⟩,⟨⟨Z471,Z5784,Z471,Z471⟩,⟨(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R Z6799 u68 68) u82 82),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1736 u2 2) u33 33) u50 50) u162 162)⟩,Z2796,Z4783⟩,⟨⟨(R Z749 u11 11),(R Z5992 u68 68),(R Z749 u11 11),(R Z749 u11 11)⟩,⟨(R u54 Z1943 54),(R Z7104 u83 83),(R u54 Z1943 54),(R u54 Z1943 54)⟩,(R (R (R Z3025 u51 51) u57 57) u187 187),Z5143⟩,⟨⟨(R u32 Z1206 32),Z6232,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u75 Z2224 75),(R Z7548 u82 82),(R u75 Z2224 75),(R u75 Z2224 75)⟩,Z3235,Z5317⟩⟩,⟨⟨⟨Z261,Z5550,Z261,Z261⟩,⟨(R u96 Z1549 96),Z6620,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2482 112),Z3832⟩,⟨⟨(R Z509 u73 73),Z5813,(R Z509 u73 73),(R Z509 u73 73)⟩,⟨(R u3 Z1774 3),(R Z6854 u68 68),(R u3 Z1774 3),(R u3 Z1774 3)⟩,(R u54 Z2841 54),Z4905⟩,⟨⟨(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),Z6042,(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z908 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z2001,(R Z7219 u83 83),Z2001,Z2001⟩,Z3075,Z5197⟩,⟨⟨(R u89 Z1287 89),Z6336,(R u89 Z1287 89),(R u89 Z1287 89)⟩,⟨(R u48 Z2260 48),(R Z7603 u83 83),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3331,Z5378⟩⟩,⟨⟨⟨Z292,Z5652,Z292,Z292⟩,⟨(R u96 Z1604 96),Z6700,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2628,Z3882⟩,⟨⟨Z618,Z5860,Z618,Z618⟩,⟨Z1845,(R Z6955 u82 82),Z1845,Z1845⟩,(R u113 (R u89 Z2937 89) 113),Z5060⟩,⟨⟨(R (R (R Z1039 u68 68) u82 82) u83 83),Z6100,(R (R (R Z1039 u68 68) u82 82) u83 83),(R (R (R Z1039 u68 68) u82 82) u83 83)⟩,⟨(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R Z7415 u83 83),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2108 u9 9) u33 33) u57 57) u169 169)⟩,Z3132,Z5243⟩,⟨⟨Z1360,(R Z6367 u82 82),Z1360,Z1360⟩,⟨Z2311,Z7737,Z2311,Z2311⟩,Z3439,Z5416⟩⟩,⟨⟨⟨(R (R Z352 u67 67) u103 103),Z5745,(R (R Z352 u67 67) u103 103),(R (R Z352 u67 67) u103 103)⟩,⟨(R u96 Z1651 96),(R (R Z6751 u68 68) u83 83),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R Z2678 u115 115),Z4536⟩,⟨⟨Z678,Z5922,Z678,Z678⟩,⟨(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R Z7068 u82 82),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1897 u5 5) u33 33) u53 53) u165 165)⟩,Z2988,Z5097⟩,⟨⟨(R (R Z1145 u85 85) u118 118),Z6158,(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,⟨Z2159,(R (R Z7495 u82 82) u83 83),Z2159,Z2159⟩,(R u54 Z3175 54),(R Z5277 u103 103)⟩,⟨⟨(R u96 Z1440 96),(R Z6418 u83 83),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u48 Z2349 48),Z3589,(R Z5473 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u3 Z148 3),Z5502,(R u3 Z148 3),(R u3 Z148 3)⟩,⟨(R u89 Z1511 89),Z6572,(R u89 Z1511 89),(R u89 Z1511 89)⟩,(R u48 Z2457 48),Z3758⟩,⟨⟨(R (R (R Z484 u2 2) u9 9) u138 138),Z5788,(R (R (R Z484 u2 2) u9 9) u138 138),(R (R (R Z484 u2 2) u9 9) u138 138)⟩,⟨Z1752,(R (R Z6805 u68 68) u82 82),Z1752,Z1752⟩,(R (R (R Z2809 u51 51) u53 53) u183 183),Z4804⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z6000 u68 68),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1957,Z7133,Z1957,Z1957⟩,Z3044,Z5147⟩,⟨⟨(R u32 Z1218 32),(R Z6298 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u75 Z2230 75),(R Z7588 u83 83),(R u75 Z2230 75),(R u75 Z2230 75)⟩,Z3260,Z5323⟩⟩,⟨⟨⟨(R (R (R Z268 u2 2) u5 5) u134 134),Z5581,(R (R (R Z268 u2 2) u5 5) u134 134),(R (R (R Z268 u2 2) u5 5) u134 134)⟩,⟨(R u96 Z1561 96),Z6640,(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 (R Z2487 u110 110) 112),Z3861⟩,⟨⟨(R u75 Z548 75),(R Z5828 u103 103),(R u75 Z548 75),(R u75 Z548 75)⟩,⟨(R (R (R Z1814 u67 67) u103 103) u115 115),(R Z6903 u82 82),(R (R (R Z1814 u67 67) u103 103) u115 115),(R (R (R Z1814 u67 67) u103 103) u115 115)⟩,Z2865,Z4932⟩,⟨⟨Z989,(R Z6050 u83 83),Z989,Z989⟩,⟨(R u48 Z2041 48),(R Z7226 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3092,Z5213⟩,⟨⟨(R u89 (R (R Z1306 u73 73) u81 81) 89),Z6346,(R u89 (R (R Z1306 u73 73) u81 81) 89),(R u89 (R (R Z1306 u73 73) u81 81) 89)⟩,⟨(R u112 Z2275 112),(R Z7609 u83 83),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3339,Z5388⟩⟩,⟨⟨⟨Z298,Z5692,Z298,Z298⟩,⟨(R u32 Z1628 32),Z6712,(R u32 Z1628 32),(R u32 Z1628 32)⟩,Z2648,Z3886⟩,⟨⟨Z634,Z5865,Z634,Z634⟩,⟨Z1852,(R Z6963 u83 83),Z1852,Z1852⟩,Z2959,(R Z5065 u103 103)⟩,⟨⟨(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R Z6114 u82 82),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2131 u73 73),(R Z7421 u83 83),(R Z2131 u73 73),(R Z2131 u73 73)⟩,Z3151,Z5257⟩,⟨⟨(R u89 (R u75 Z1389 75) 89),(R Z6378 u82 82),(R u89 (R u75 Z1389 75) 89),(R u89 (R u75 Z1389 75) 89)⟩,Z2315,Z3455,(R Z5423 u103 103)⟩⟩,⟨⟨⟨Z357,Z5750,Z357,Z357⟩,⟨(R u96 Z1655 96),(R Z6783 u68 68),(R u96 Z1655 96),(R u96 Z1655 96)⟩,(R u113 Z2724 113),Z4751⟩,⟨⟨Z697,Z5946,Z697,Z697⟩,⟨(R Z1918 u103 103),(R (R Z7082 u82 82) u83 83),(R Z1918 u103 103),(R Z1918 u103 103)⟩,Z2992,Z5106⟩,⟨⟨(R u21 Z1149 21),Z6166,(R u21 Z1149 21),(R u21 Z1149 21)⟩,⟨Z2171,(R (R Z7500 u82 82) u83 83),Z2171,Z2171⟩,(R (R Z3210 u110 110) u118 118),(R Z5288 u103 103)⟩,⟨⟨(R u96 Z1450 96),(R Z6428 u83 83),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u48 Z2360 48),Z3615,Z5478⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R Z5487 u103 103),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81),(R (R (R (R u65 Z34 65) u67 67) u73 73) u81 81)⟩,⟨Z1466,(R Z6448 u83 83),Z1466,Z1466⟩,(R u48 Z2403 48),Z3620⟩,⟨⟨Z378,Z5759,Z378,Z378⟩,⟨(R u113 (R u65 Z1701 65) 113),(R Z6790 u68 68),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,(R u54 Z2754 54),Z4763⟩,⟨⟨(R Z721 u110 110),(R Z5960 u68 68),(R Z721 u110 110),(R Z721 u110 110)⟩,⟨Z1924,(R Z7092 u82 82),Z1924,Z1924⟩,Z2997,Z5127⟩,⟨⟨(R u21 Z1162 21),Z6202,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨(R Z2185 u110 110),(R Z7527 u82 82),(R Z2185 u110 110),(R Z2185 u110 110)⟩,Z3225,Z5304⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5507,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u32 Z1523 32),Z6596,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u48 Z2467 48),Z3763⟩,⟨⟨Z501,Z5799,Z501,Z501⟩,⟨Z1757,(R (R Z6812 u68 68) u83 83),Z1757,Z1757⟩,Z2828,Z4817⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6020 u68 68),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1978,Z7193,Z1978,Z1978⟩,Z3052,Z5179⟩,⟨⟨(R u96 Z1236 96),Z6318,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2243 48),(R Z7595 u83 83),(R u48 Z2243 48),(R u48 Z2243 48)⟩,(R u48 (R u32 Z3280 32) 48),Z5368⟩⟩,⟨⟨⟨Z282,Z5586,Z282,Z282⟩,⟨(R u32 Z1578 32),Z6664,(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u113 Z2516 113),Z3874⟩,⟨⟨(R u75 (R (R Z564 u67 67) u73 73) 75),(R Z5836 u103 103),(R u75 (R (R Z564 u67 67) u73 73) 75),(R u75 (R (R Z564 u67 67) u73 73) 75)⟩,⟨Z1828,Z6939,Z1828,Z1828⟩,(R u113 Z2924 113),Z5007⟩,⟨⟨Z1005,Z6070,Z1005,Z1005⟩,⟨(R u112 Z2073 112),(R Z7404 u82 82),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3105,Z5224⟩,⟨⟨(R Z1330 u25 25),(R (R Z6352 u82 82) u83 83),(R Z1330 u25 25),(R Z1330 u25 25)⟩,⟨(R u112 Z2287 112),(R Z7619 u83 83),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3395,Z5409⟩⟩,⟨⟨⟨Z309,Z5714,Z309,Z309⟩,⟨(R u96 Z1643 96),(R (R Z6734 u68 68) u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2670,Z4200⟩,⟨⟨(R Z665 u73 73),Z5870,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R Z1869 u68 68),(R Z6969 u83 83),(R Z1869 u68 68),(R Z1869 u68 68)⟩,(R (R (R Z2970 u50 50) u57 57) u186 186),Z5070⟩,⟨⟨(R u21 Z1101 21),Z6134,(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z2138,Z7455,Z2138,Z2138⟩,Z3156,Z5262⟩,⟨⟨(R u32 Z1420 32),(R Z6398 u82 82),(R u32 Z1420 32),(R u32 Z1420 32)⟩,Z2340,Z3465,Z5452⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z89 1) 3),Z5493,(R u3 (R u1 Z89 1) 3),(R u3 (R u1 Z89 1) 3)⟩,⟨(R u21 Z1480 21),Z6540,(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R u48 Z2408 48),Z3680⟩,⟨⟨(R Z404 u68 68),(R Z5767 u103 103),(R Z404 u68 68),(R Z404 u68 68)⟩,⟨Z1723,(R (R Z6796 u68 68) u82 82),Z1723,Z1723⟩,(R (R u54 (R (R Z2759 u50 50) u53 53) 54) u182 182),Z4779⟩,⟨⟨Z740,(R (R Z5977 u68 68) u83 83),Z740,Z740⟩,⟨(R u54 Z1932 54),(R Z7100 u83 83),(R u54 Z1932 54),(R u54 Z1932 54)⟩,Z3009,(R Z5140 u103 103)⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6218,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2201,(R Z7542 u82 82),Z2201,Z2201⟩,Z3232,Z5309⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5541,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1534 32),Z6606,(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u112 Z2475 112),Z3829⟩,⟨⟨(R Z506 u73 73),Z5809,(R Z506 u73 73),(R Z506 u73 73)⟩,⟨Z1763,(R (R Z6817 u68 68) u83 83),Z1763,Z1763⟩,(R (R Z2838 u103 103) u115 115),Z4900⟩,⟨⟨(R (R (R Z905 u17 17) u50 50) u146 146),(R Z6028 u68 68),(R (R (R Z905 u17 17) u50 50) u146 146),(R (R (R Z905 u17 17) u50 50) u146 146)⟩,⟨Z1990,(R Z7211 u82 82),Z1990,Z1990⟩,Z3060,Z5186⟩,⟨⟨(R u96 Z1247 96),Z6326,(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R u48 Z2254 48),(R Z7599 u83 83),(R u48 Z2254 48),(R u48 Z2254 48)⟩,(R u112 (R u96 Z3306 96) 112),Z5372⟩⟩,⟨⟨⟨Z289,Z5648,Z289,Z289⟩,⟨(R u96 Z1599 96),Z6692,(R u96 Z1599 96),(R u96 Z1599 96)⟩,(R u113 Z2551 113),Z3879⟩,⟨⟨Z591,Z5852,Z591,Z591⟩,⟨Z1839,(R Z6950 u82 82),Z1839,Z1839⟩,(R u113 Z2933 113),Z5057⟩,⟨⟨(R (R (R Z1036 u68 68) u82 82) u83 83),Z6088,(R (R (R Z1036 u68 68) u82 82) u83 83),(R (R (R Z1036 u68 68) u82 82) u83 83)⟩,⟨Z2084,(R Z7410 u82 82),Z2084,Z2084⟩,Z3121,Z5234⟩,⟨⟨(R u89 Z1339 89),(R Z6364 u82 82),(R u89 Z1339 89),(R u89 Z1339 89)⟩,⟨Z2304,(R Z7629 u83 83),Z2304,Z2304⟩,Z3434,Z5413⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u103 103),Z5738,(R (R Z348 u67 67) u103 103),(R (R Z348 u67 67) u103 103)⟩,⟨(R u96 Z1647 96),(R Z6745 u68 68),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2674,Z4240⟩,⟨⟨(R Z670 u73 73),Z5887,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R (R Z1892 u33 33) u53 53) u165 165),Z7006,(R (R (R Z1892 u33 33) u53 53) u165 165),(R (R (R Z1892 u33 33) u53 53) u165 165)⟩,Z2983,Z5083⟩,⟨⟨(R u54 Z1114 54),Z6142,(R u54 Z1114 54),(R u54 Z1114 54)⟩,⟨Z2145,(R (R Z7492 u82 82) u83 83),Z2145,Z2145⟩,Z3165,Z5266⟩,⟨⟨(R u32 Z1430 32),(R Z6413 u83 83),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R Z2344 u110 110),Z3566,Z5462⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z101 1) 3),Z5499,(R u3 (R u1 Z101 1) 3),(R u3 (R u1 Z101 1) 3)⟩,⟨(R Z1489 u25 25),Z6560,(R Z1489 u25 25),(R Z1489 u25 25)⟩,(R u112 Z2428 112),Z3710⟩,⟨⟨Z472,Z5785,Z472,Z472⟩,⟨(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R Z6800 u68 68) u82 82),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162),(R (R (R (R Z1737 u2 2) u33 33) u50 50) u162 162)⟩,Z2797,Z4785⟩,⟨⟨(R u75 Z761 75),(R Z5994 u68 68),(R u75 Z761 75),(R u75 Z761 75)⟩,⟨(R u54 Z1944 54),(R Z7105 u83 83),(R u54 Z1944 54),(R u54 Z1944 54)⟩,Z3031,Z5144⟩,⟨⟨(R u32 Z1209 32),(R Z6293 u82 82),(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u75 Z2225 75),(R Z7549 u82 82),(R u75 Z2225 75),(R u75 Z2225 75)⟩,Z3236,Z5318⟩⟩,⟨⟨⟨Z262,(R Z5562 u103 103),Z262,Z262⟩,⟨(R u96 Z1557 96),Z6624,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2483 112),Z3858⟩,⟨⟨(R Z510 u73 73),Z5814,(R Z510 u73 73),(R Z510 u73 73)⟩,⟨(R u3 Z1783 3),(R Z6870 u68 68),(R u3 Z1783 3),(R u3 Z1783 3)⟩,(R u54 Z2843 54),Z4910⟩,⟨⟨Z941,Z6044,Z941,Z941⟩,⟨Z2002,(R Z7220 u83 83),Z2002,Z2002⟩,Z3077,Z5203⟩,⟨⟨(R u89 (R (R Z1301 u73 73) u81 81) 89),Z6338,(R u89 (R (R Z1301 u73 73) u81 81) 89),(R u89 (R (R Z1301 u73 73) u81 81) 89)⟩,⟨(R u48 Z2261 48),(R Z7604 u83 83),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3333,Z5380⟩⟩,⟨⟨⟨Z293,Z5658,Z293,Z293⟩,⟨(R u96 Z1605 96),Z6704,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2645,Z3883⟩,⟨⟨Z621,Z5862,Z621,Z621⟩,⟨Z1846,(R Z6956 u82 82),Z1846,Z1846⟩,(R u113 (R u89 Z2939 89) 113),Z5062⟩,⟨⟨(R (R Z1041 u68 68) u82 82),Z6104,(R (R Z1041 u68 68) u82 82),(R (R Z1041 u68 68) u82 82)⟩,⟨(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R Z7416 u83 83),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169),(R (R (R (R Z2109 u9 9) u33 33) u57 57) u169 169)⟩,Z3133,Z5247⟩,⟨⟨Z1369,(R Z6368 u82 82),Z1369,Z1369⟩,⟨Z2312,Z7753,Z2312,Z2312⟩,Z3451,Z5417⟩⟩,⟨⟨⟨Z353,Z5746,Z353,Z353⟩,⟨(R u96 Z1652 96),(R Z6758 u68 68),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z2679 u115 115),Z4720⟩,⟨⟨Z692,Z5930,Z692,Z692⟩,⟨Z1905,(R Z7069 u83 83),Z1905,Z1905⟩,Z2989,Z5100⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),Z6160,(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,⟨Z2162,(R (R Z7497 u82 82) u83 83),Z2162,Z2162⟩,(R u54 Z3176 54),Z5280⟩,⟨⟨(R u96 Z1444 96),(R Z6420 u83 83),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u48 Z2350 48),Z3591,Z5475⟩⟩⟩,⟨⟨⟨⟨Z158,Z5503,Z158,Z158⟩,⟨(R Z1516 u85 85),Z6576,(R Z1516 u85 85),(R Z1516 u85 85)⟩,(R u48 Z2458 48),Z3759⟩,⟨⟨Z497,(R Z5792 u103 103),Z497,Z497⟩,⟨Z1753,(R (R Z6808 u68 68) u83 83),Z1753,Z1753⟩,(R (R (R Z2810 u51 51) u53 53) u183 183),(R Z4805 u103 103)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R Z6002 u68 68),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1971 u110 110) u118 118),Z7136,(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,(R Z3046 u115 115),Z5152⟩,⟨⟨(R u32 Z1219 32),(R Z6300 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u75 Z2231 75),(R Z7589 u83 83),(R u75 Z2231 75),(R u75 Z2231 75)⟩,Z3261,Z5324⟩⟩,⟨⟨⟨(R (R (R Z270 u2 2) u5 5) u134 134),Z5582,(R (R (R Z270 u2 2) u5 5) u134 134),(R (R (R Z270 u2 2) u5 5) u134 134)⟩,⟨(R u32 Z1573 32),Z6644,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R u113 Z2507 113),Z3862⟩,⟨⟨(R u75 Z557 75),(R Z5832 u103 103),(R u75 Z557 75),(R u75 Z557 75)⟩,⟨(R (R (R Z1817 u67 67) u103 103) u115 115),(R Z6904 u83 83),(R (R (R Z1817 u67 67) u103 103) u115 115),(R (R (R Z1817 u67 67) u103 103) u115 115)⟩,(R Z2887 u118 118),Z4933⟩,⟨⟨Z992,Z6062,Z992,Z992⟩,⟨(R u48 Z2047 48),(R (R Z7398 u82 82) u83 83),(R u48 Z2047 48),(R u48 Z2047 48)⟩,Z3099,Z5217⟩,⟨⟨Z1307,Z6348,Z1307,Z1307⟩,⟨(R u112 Z2279 112),(R Z7611 u83 83),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3341,(R Z5393 u103 103)⟩⟩,⟨⟨⟨Z299,Z5704,Z299,Z299⟩,⟨(R u32 Z1629 32),(R Z6713 u68 68),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R (R Z2649 u50 50) u51 51) u180 180),Z3984⟩,⟨⟨Z647,Z5866,Z647,Z647⟩,⟨Z1856,(R Z6964 u83 83),Z1856,Z1856⟩,Z2962,Z5066⟩,⟨⟨(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R Z6116 u82 82),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2133 u73 73),(R Z7422 u83 83),(R Z2133 u73 73),(R Z2133 u73 73)⟩,Z3152,Z5258⟩,⟨⟨(R u89 (R u75 Z1398 75) 89),(R Z6380 u82 82),(R u89 (R u75 Z1398 75) 89),(R u89 (R u75 Z1398 75) 89)⟩,Z2319,Z3456,Z5426⟩⟩,⟨⟨⟨Z359,Z5751,Z359,Z359⟩,⟨(R u96 Z1656 96),(R Z6784 u68 68),(R u96 Z1656 96),(R u96 Z1656 96)⟩,(R (R Z2731 u85 85) u118 118),Z4753⟩,⟨⟨Z702,Z5951,Z702,Z702⟩,⟨(R Z1919 u103 103),(R Z7085 u82 82),(R Z1919 u103 103),(R Z1919 u103 103)⟩,Z2993,(R Z5107 u103 103)⟩,⟨⟨(R u21 Z1151 21),Z6168,(R u21 Z1151 21),(R u21 Z1151 21)⟩,⟨Z2176,(R Z7522 u82 82),Z2176,Z2176⟩,Z3211,(R Z5290 u103 103)⟩,⟨⟨(R u96 Z1451 96),(R Z6436 u83 83),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u48 Z2361 48),Z3616,Z5479⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z66 65),Z5490,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u21 Z1474 21),Z6533,(R u21 Z1474 21),(R u21 Z1474 21)⟩,(R u48 Z2404 48),Z3652⟩,⟨⟨Z379,(R Z5764 u103 103),Z379,Z379⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6791 u68 68),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,(R (R u54 (R (R Z2755 u50 50) u53 53) 54) u182 182),Z4769⟩,⟨⟨(R Z723 u110 110),(R Z5964 u68 68),(R Z723 u110 110),(R Z723 u110 110)⟩,⟨(R u54 Z1927 54),(R Z7097 u83 83),(R u54 Z1927 54),(R u54 Z1927 54)⟩,Z2998,Z5137⟩,⟨⟨(R u21 Z1163 21),Z6204,(R u21 Z1163 21),(R u21 Z1163 21)⟩,⟨(R Z2188 u110 110),(R Z7533 u82 82),(R Z2188 u110 110),(R Z2188 u110 110)⟩,Z3226,Z5305⟩⟩,⟨⟨⟨(R u65 Z225 65),Z5508,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u32 Z1531 32),Z6600,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u48 Z2471 48),Z3764⟩,⟨⟨Z502,Z5800,Z502,Z502⟩,⟨Z1759,(R (R Z6814 u68 68) u83 83),Z1759,Z1759⟩,(R (R Z2834 u103 103) u115 115),Z4848⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R Z6022 u68 68),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1980,(R (R Z7202 u82 82) u83 83),Z1980,Z1980⟩,Z3054,Z5183⟩,⟨⟨(R u96 Z1241 96),Z6320,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2248 48),(R Z7596 u83 83),(R u48 Z2248 48),(R u48 Z2248 48)⟩,(R u48 (R u32 Z3283 32) 48),Z5369⟩⟩,⟨⟨⟨Z283,Z5597,Z283,Z283⟩,⟨(R u32 Z1579 32),Z6668,(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u113 Z2518 113),Z3875⟩,⟨⟨Z581,(R Z5837 u103 103),Z581,Z581⟩,⟨Z1831,Z6940,Z1831,Z1831⟩,(R u113 Z2927 113),Z5053⟩,⟨⟨Z1009,Z6074,Z1009,Z1009⟩,⟨(R u112 Z2074 112),(R Z7405 u82 82),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3108,Z5230⟩,⟨⟨Z1333,(R Z6361 u82 82),Z1333,Z1333⟩,⟨Z2295,(R Z7620 u83 83),Z2295,Z2295⟩,Z3397,Z5410⟩⟩,⟨⟨⟨Z310,Z5720,Z310,Z310⟩,⟨(R u96 Z1644 96),(R (R Z6735 u68 68) u83 83),(R u96 Z1644 96),(R u96 Z1644 96)⟩,Z2671,Z4212⟩,⟨⟨(R Z666 u73 73),Z5871,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R Z1870 u68 68),(R Z6970 u83 83),(R Z1870 u68 68),(R Z1870 u68 68)⟩,(R (R (R Z2971 u50 50) u57 57) u186 186),Z5071⟩,⟨⟨(R u54 (R u21 Z1102 21) 54),Z6136,(R u54 (R u21 Z1102 21) 54),(R u54 (R u21 Z1102 21) 54)⟩,⟨Z2140,Z7458,Z2140,Z2140⟩,Z3157,Z5263⟩,⟨⟨(R u32 Z1424 32),(R Z6400 u82 82),(R u32 Z1424 32),(R u32 Z1424 32)⟩,Z2341,Z3510,Z5453⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z91 1) 3),Z5495,(R u3 (R u1 Z91 1) 3),(R u3 (R u1 Z91 1) 3)⟩,⟨(R u21 Z1481 21),Z6544,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R u48 Z2409 48),Z3684⟩,⟨⟨(R Z405 u68 68),Z5779,(R Z405 u68 68),(R Z405 u68 68)⟩,⟨(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R Z6797 u68 68) u82 82),(R (R (R Z1733 u33 33) u50 50) u162 162),(R (R (R Z1733 u33 33) u50 50) u162 162)⟩,Z2787,Z4780⟩,⟨⟨(R Z747 u11 11),(R (R Z5978 u68 68) u83 83),(R Z747 u11 11),(R Z747 u11 11)⟩,⟨(R u54 Z1934 54),(R Z7101 u83 83),(R u54 Z1934 54),(R u54 Z1934 54)⟩,(R (R (R Z3020 u51 51) u57 57) u187 187),Z5141⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6220,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨Z2203,(R Z7545 u82 82),Z2203,Z2203⟩,Z3233,Z5310⟩⟩,⟨⟨⟨(R u65 Z238 65),(R Z5543 u103 103),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1535 32),Z6608,(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2476 112),Z3830⟩,⟨⟨(R Z507 u73 73),Z5811,(R Z507 u73 73),(R Z507 u73 73)⟩,⟨Z1765,(R Z6841 u68 68),Z1765,Z1765⟩,(R (R Z2839 u103 103) u115 115),Z4903⟩,⟨⟨(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),Z6032,(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146),(R (R (R (R Z906 u2 2) u17 17) u50 50) u146 146)⟩,⟨Z1991,(R Z7217 u83 83),Z1991,Z1991⟩,Z3061,Z5189⟩,⟨⟨(R u89 Z1281 89),Z6328,(R u89 Z1281 89),(R u89 Z1281 89)⟩,⟨(R u48 Z2255 48),(R Z7601 u83 83),(R u48 Z2255 48),(R u48 Z2255 48)⟩,(R u112 (R u96 Z3309 96) 112),(R Z5374 u103 103)⟩⟩,⟨⟨⟨Z290,Z5649,Z290,Z290⟩,⟨(R u96 Z1600 96),Z6696,(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R u113 Z2556 113),Z3880⟩,⟨⟨(R u75 Z595 75),Z5853,(R u75 Z595 75),(R u75 Z595 75)⟩,⟨Z1840,(R Z6951 u82 82),Z1840,Z1840⟩,(R u113 (R u89 Z2934 89) 113),Z5058⟩,⟨⟨(R (R Z1037 u82 82) u83 83),Z6092,(R (R Z1037 u82 82) u83 83),(R (R Z1037 u82 82) u83 83)⟩,⟨(R (R (R Z2105 u9 9) u33 33) u169 169),(R Z7413 u83 83),(R (R (R Z2105 u9 9) u33 33) u169 169),(R (R (R Z2105 u9 9) u33 33) u169 169)⟩,(R (R (R Z3130 u53 53) u57 57) u189 189),Z5236⟩,⟨⟨(R u89 Z1343 89),(R Z6365 u82 82),(R u89 Z1343 89),(R u89 Z1343 89)⟩,⟨Z2305,(R Z7631 u83 83),Z2305,Z2305⟩,Z3436,Z5414⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u103 103),Z5743,(R (R Z349 u67 67) u103 103),(R (R Z349 u67 67) u103 103)⟩,⟨(R u96 Z1649 96),(R Z6749 u68 68),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z2675 u115 115),Z4248⟩,⟨⟨Z671,Z5895,Z671,Z671⟩,⟨(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),Z7021,(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165),(R (R (R (R Z1894 u5 5) u33 33) u53 53) u165 165)⟩,Z2984,Z5091⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),Z6148,(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,⟨Z2146,(R (R Z7493 u82 82) u83 83),Z2146,Z2146⟩,(R u54 Z3166 54),Z5267⟩,⟨⟨(R u32 Z1431 32),(R Z6414 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R Z2345 u110 110),Z3572,Z5464⟩⟩⟩,⟨⟨⟨⟨(R u3 (R u1 Z104 1) 3),Z5500,(R u3 (R u1 Z104 1) 3),(R u3 (R u1 Z104 1) 3)⟩,⟨(R u89 Z1498 89),Z6564,(R u89 Z1498 89),(R u89 Z1498 89)⟩,(R u112 Z2431 112),Z3735⟩,⟨⟨Z475,Z5786,Z475,Z475⟩,⟨Z1749,(R (R Z6802 u68 68) u82 82),Z1749,Z1749⟩,Z2807,Z4799⟩,⟨⟨Z774,(R Z5996 u68 68),Z774,Z774⟩,⟨Z1951,(R Z7106 u83 83),Z1951,Z1951⟩,Z3032,Z5145⟩,⟨⟨(R u32 Z1210 32),(R Z6294 u82 82),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u75 Z2228 75),(R Z7551 u82 82),(R u75 Z2228 75),(R u75 Z2228 75)⟩,Z3248,Z5320⟩⟩,⟨⟨⟨Z263,(R Z5563 u103 103),Z263,Z263⟩,⟨(R u96 Z1558 96),Z6628,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2484 112),Z3859⟩,⟨⟨(R u75 Z544 75),Z5816,(R u75 Z544 75),(R u75 Z544 75)⟩,⟨(R (R (R Z1786 u33 33) u51 51) u163 163),(R Z6888 u83 83),(R (R (R Z1786 u33 33) u51 51) u163 163),(R (R (R Z1786 u33 33) u51 51) u163 163)⟩,(R u54 Z2844 54),Z4916⟩,⟨⟨(R u3 Z942 3),(R Z6045 u82 82),(R u3 Z942 3),(R u3 Z942 3)⟩,⟨(R u48 Z2032 48),(R Z7221 u83 83),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3078,Z5208⟩,⟨⟨(R u89 (R (R Z1304 u73 73) u81 81) 89),Z6340,(R u89 (R (R Z1304 u73 73) u81 81) 89),(R u89 (R (R Z1304 u73 73) u81 81) 89)⟩,⟨(R u112 Z2269 112),(R Z7605 u83 83),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3335,Z5381⟩⟩,⟨⟨⟨Z295,Z5671,Z295,Z295⟩,⟨(R u96 Z1607 96),Z6708,(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2646,Z3884⟩,⟨⟨Z622,Z5863,Z622,Z622⟩,⟨Z1847,(R Z6961 u83 83),Z1847,Z1847⟩,Z2946,Z5063⟩,⟨⟨(R u21 Z1044 21),Z6110,(R u21 Z1044 21),(R u21 Z1044 21)⟩,⟨Z2110,(R Z7417 u83 83),Z2110,Z2110⟩,Z3140,Z5253⟩,⟨⟨Z1378,(R Z6372 u82 82),Z1378,Z1378⟩,Z2313,Z3452,Z5420⟩⟩,⟨⟨⟨Z354,Z5748,Z354,Z354⟩,⟨(R u96 Z1653 96),(R (R Z6779 u68 68) u82 82),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R u113 Z2718 113),Z4732⟩,⟨⟨Z694,Z5938,Z694,Z694⟩,⟨Z1906,Z7072,Z1906,Z1906⟩,Z2990,Z5101⟩,⟨⟨(R (R Z1147 u82 82) u118 118),Z6162,(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,⟨Z2166,(R (R Z7498 u82 82) u83 83),Z2166,Z2166⟩,Z3181,Z5281⟩,⟨⟨(R u96 Z1445 96),(R Z6422 u83 83),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2351 48),Z3596,Z5476⟩⟩⟩,⟨⟨⟨⟨Z159,Z5504,Z159,Z159⟩,⟨(R u32 Z1520 32),Z6580,(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u48 Z2460 48),Z3760⟩,⟨⟨Z498,(R Z5794 u103 103),Z498,Z498⟩,⟨Z1754,(R (R Z6809 u68 68) u83 83),Z1754,Z1754⟩,Z2815,Z4808⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z6004 u68 68),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R Z1972 u110 110),Z7139,(R Z1972 u110 110),(R Z1972 u110 110)⟩,(R Z3047 u115 115),Z5160⟩,⟨⟨(R u32 Z1221 32),Z6310,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u75 Z2233 75),(R Z7590 u83 83),(R u75 Z2233 75),(R u75 Z2233 75)⟩,Z3262,Z5325⟩⟩,⟨⟨⟨Z276,Z5583,Z276,Z276⟩,⟨(R u32 Z1574 32),Z6648,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R u113 Z2508 113),Z3863⟩,⟨⟨(R u75 (R (R Z559 u67 67) u73 73) 75),(R Z5833 u103 103),(R u75 (R (R Z559 u67 67) u73 73) 75),(R u75 (R (R Z559 u67 67) u73 73) 75)⟩,⟨Z1818,Z6908,Z1818,Z1818⟩,(R Z2890 u118 118),Z4935⟩,⟨⟨Z993,Z6064,Z993,Z993⟩,⟨(R u48 Z2048 48),(R Z7401 u82 82),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3101,Z5219⟩,⟨⟨Z1321,(R (R Z6349 u82 82) u83 83),Z1321,Z1321⟩,⟨(R u112 Z2280 112),(R Z7612 u83 83),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3392,(R Z5394 u103 103)⟩⟩,⟨⟨⟨Z300,Z5706,Z300,Z300⟩,⟨(R u32 Z1631 32),(R Z6716 u68 68),(R u32 Z1631 32),(R u32 Z1631 32)⟩,(R (R (R Z2650 u50 50) u51 51) u180 180),Z4124⟩,⟨⟨Z652,Z5867,Z652,Z652⟩,⟨Z1858,(R Z6965 u83 83),Z1858,Z1858⟩,Z2965,Z5067⟩,⟨⟨(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R Z6118 u83 83),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149),(R (R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53) u149 149)⟩,⟨(R Z2134 u73 73),Z7444,(R Z2134 u73 73),(R Z2134 u73 73)⟩,Z3153,Z5259⟩,⟨⟨(R u89 (R u75 Z1402 75) 89),(R Z6388 u82 82),(R u89 (R u75 Z1402 75) 89),(R u89 (R u75 Z1402 75) 89)⟩,Z2335,Z3458,Z5427⟩⟩,⟨⟨⟨Z360,Z5752,Z360,Z360⟩,⟨(R u96 Z1657 96),(R Z6785 u68 68),(R u96 Z1657 96),(R u96 Z1657 96)⟩,(R u54 Z2748 54),Z4754⟩,⟨⟨Z718,(R Z5954 u68 68),Z718,Z718⟩,⟨(R Z1920 u103 103),(R Z7086 u82 82),(R Z1920 u103 103),(R Z1920 u103 103)⟩,Z2994,Z5110⟩,⟨⟨(R u21 Z1152 21),Z6174,(R u21 Z1152 21),(R u21 Z1152 21)⟩,⟨Z2182,(R Z7523 u82 82),Z2182,Z2182⟩,Z3222,Z5293⟩,⟨⟨(R u96 Z1452 96),(R Z6440 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u48 Z2362 48),Z3617,Z5480⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20741 ok20741)
