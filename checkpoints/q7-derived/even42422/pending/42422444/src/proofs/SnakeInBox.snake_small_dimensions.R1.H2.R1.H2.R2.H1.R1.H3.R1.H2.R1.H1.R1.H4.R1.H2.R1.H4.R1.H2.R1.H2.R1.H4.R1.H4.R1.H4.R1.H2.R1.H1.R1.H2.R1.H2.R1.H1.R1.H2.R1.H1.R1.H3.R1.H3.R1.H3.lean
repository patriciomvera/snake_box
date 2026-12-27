import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1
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
private def s15739 : Store4 := (node (node (node (node (node (node (lf 2113542) (lf 639585917232857096) (lf 2113542) (lf 2113542)) (lf 516153) (lf 1639378441399271468) (lf 7379517363785671557136)) (node (node (lf 46732801187861) (lf 675618016410648590) (lf 46732801187861) (lf 46732801187861)) (lf 59928820162635) (lf 68727731871803) (lf 7379535384781250838556)) (node (node (lf 19596148776) (lf 1107967979624382486) (lf 19596148776) (lf 19596148776)) (lf 134704470319253) (lf 3522833) (lf 8043735281518988918842)) (node (node (lf 65424633258023) (lf 1126035154961088550) (lf 65424633258023) (lf 65424633258023)) (lf 8389369885) (lf 3227987) (lf 882794047717539862))) (node (node (node (lf 4765048839) (lf 74773770321928) (lf 4765048839) (lf 4765048839)) (lf 2105521) (lf 16443662547) (lf 8043492068447412797464)) (node (node (lf 117658348617879) (lf 7748515294555805351950) (lf 117658348617879) (lf 117658348617879)) (lf 13893198023) (lf 114852675792889672658288700) (lf 7379454321087469649950)) (node (node (lf 7046766601) (lf 945838392099880982) (lf 7046766601) (lf 7046766601)) (lf 118211661586583) (lf 3391773) (lf 725160912994074632)) (node (node (lf 8120639513) (lf 135247849914418) (lf 8120639513) (lf 8120639513)) (lf 14967070927) (lf 3514795) (lf 141300800765990))) (node (node (node (lf 42334217707533) (lf 1098953083654569992) (lf 42334217707533) (lf 42334217707533)) (lf 5839052807) (lf 136905641205973) (lf 9298059816646293913624)) (node (node (lf 6107389983) (lf 81367216209940) (lf 6107389983) (lf 6107389983)) (lf 16174948553) (lf 9445881521099733975230) (lf 7822257243650597011486)) (node (node (lf 103365905588364) (lf 107759119400998) (lf 103365905588364) (lf 103365905588364)) (lf 14564384981) (lf 3244331) (lf 882794047046451212)) (node (node (lf 137451705696443) (lf 1107994367904022598) (lf 137451705696443) (lf 137451705696443)) (lf 2105565) (lf 3539321) (lf 137449758998578))) (node (node (node (lf 95668115996815) (lf 909804095509250060) (lf 95668115996815) (lf 95668115996815)) (lf 119310502125705) (lf 1144050661371822294) (lf 9150296715071022415900)) (node (node (lf 6375858207) (lf 891794097059708948) (lf 6375858207) (lf 6375858207)) (lf 51132995625029) (lf 3326211) (lf 7379508369780556333096)) (node (node (lf 168229171806259) (lf 1107996566926999590) (lf 168229171806259) (lf 168229171806259)) (lf 121510733439179) (lf 3506497) (lf 88520216346638)) (node (lf 9298010295745849426076) (lf 974919) (lf 6346364587667236257808) (lf 111061479817290)))) (node (node (node (node (lf 1220749) (lf 666607518621007880) (lf 1220749) (lf 1220749)) (lf 96718788214909369626001440) (lf 17114685615) (lf 7896107262643771342864)) (node (node (lf 1237015) (lf 909805195020779534) (lf 1237015) (lf 1237015)) (lf 59928551661581) (lf 140204713140459) (lf 8043618171436002656284)) (node (node (lf 3154452519) (lf 7305793441184017317910) (lf 3154452519) (lf 3154452519)) (lf 47834326425623) (lf 3326229) (lf 9150566947541339553850)) (node (node (lf 135802102669463) (lf 1126007667169984562) (lf 135802102669463) (lf 135802102669463)) (lf 14832804045) (lf 3391829) (lf 141297311350806))) (node (node (node (lf 22541129293831) (lf 1125974681820905480) (lf 22541129293831) (lf 22541129293831)) (lf 1459212463857270853) (lf 2007157) (lf 7895963151853741735960)) (node (node (lf 1253401) (lf 891790798793261070) (lf 1253401) (lf 1253401)) (lf 122609439662223) (lf 1153060609606975708) (lf 7527046288075924013086)) (node (node (lf 101166882300040) (lf 1125982378402840598) (lf 101166882300040) (lf 101166882300040)) (lf 9076798002144061571270) (lf 3440927) (lf 882794046778015752)) (node (node (lf 12416622761) (lf 9224281871739832057924) (lf 12416622761) (lf 12416622761)) (lf 17114587351) (lf 3285391) (lf 10805379110))) (node (node (node (lf 13758505101) (lf 666609717644263436) (lf 13758505101) (lf 13758505101)) (lf 14362935495) (lf 139104664330421) (lf 6198817663272125448220)) (node (node (lf 155037179789342) (lf 945837291111497748) (lf 155037179789342) (lf 155037179789342)) (lf 185823237144659) (lf 1056881) (lf 9150422816960100646942)) (node (node (lf 11879702671) (lf 1126007667169984550) (lf 11879702671) (lf 11879702671)) (lf 16711885013) (lf 3506479) (lf 141296640262156)) (node (node (lf 16778772667) (lf 1098989367538286666) (lf 16778772667) (lf 16778772667)) (lf 1777825) (lf 3277179) (lf 141300398358596))) (node (node (node (lf 9346855575561) (lf 9224254819355742208012) (lf 9346855575561) (lf 9346855575561)) (lf 1663051) (lf 2039929) (lf 7379454319987958022172)) (node (node (lf 999903581619609750) (lf 81371109064724) (lf 999903581619609750) (lf 999903581619609750)) (lf 64327135043605) (lf 3514795) (lf 8043618178033072422952)) (node (node (lf 64324987412501) (lf 1098993765584617510) (lf 64324987412501) (lf 64324987412501)) (lf 138003407855819) (lf 3227973) (lf 1125988427059118094)) (node (lf 8523341883) (lf 7584161865) (lf 6862891436130552741904) (lf 17247862888)))) (node (node (node (node (lf 1543577607) (lf 675614714251886600) (lf 1543577607) (lf 1543577607)) (lf 1564833) (lf 131957100495022) (lf 6346382606463792283672)) (node (node (lf 47832447000599) (lf 1098956382188912654) (lf 47832447000599) (lf 47832447000599)) (lf 990906280989769924) (lf 9372081034555501134010) (lf 9371783744745506291740)) (node (node (lf 3154436103) (lf 9076680872263355498518) (lf 3154436103) (lf 3154436103)) (lf 103367511432038939215052822) (lf 3424537) (lf 9298239996915272777818)) (node (node (lf 135252279746710) (lf 1126008766681628722) (lf 135252279746710) (lf 135252279746710)) (lf 8523604059) (lf 3424599) (lf 1125988427595989014))) (node (node (node (lf 40133852274697) (lf 7453367386077380771848) (lf 40133852274697) (lf 40133852274697)) (lf 117111747322053) (lf 1675407239156768820) (lf 7379508360984463310872)) (node (node (lf 84628054252200188107194376) (lf 9224317870850037137422) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (lf 5436465169) (lf 2089087) (lf 7379508364282998194206)) (node (node (lf 1417261) (lf 115454224252966) (lf 1417261) (lf 1417261)) (lf 9076798002144061472918) (lf 3260709) (lf 141296371826696)) (node (node (lf 1531963) (lf 1107993268392362052) (lf 1531963) (lf 1531963)) (lf 761945) (lf 3539313) (lf 135250735710246))) (node (node (node (lf 1171471) (lf 76969169698828) (lf 1171471) (lf 1171471)) (lf 57729259987013) (lf 8523817079) (lf 6862900449926877265948)) (node (node (lf 6241361933) (lf 1107966880112754708) (lf 6241361933) (lf 6241361933)) (lf 133605361377491) (lf 2105585) (lf 8043699237328807100446)) (node (node (lf 3288703017) (lf 108858899480614) (lf 3288703017) (lf 3288703017)) (lf 1794139) (lf 3309875) (lf 725160913396727822)) (node (node (lf 8389107771) (lf 9224471026222716846154) (lf 8389107771) (lf 8389107771)) (lf 1925349) (lf 3416479) (lf 945864784204152902))) (node (node (node (lf 82209907429036952849072136) (lf 76973062553612) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (lf 181425459003467) (lf 113643749955257345633878072) (lf 6862972507520915324956)) (node (node (lf 270365) (lf 82466727837718) (lf 270365) (lf 270365)) (lf 119311307530437) (lf 3211529) (lf 8043618180232095678508)) (node (node (lf 134152768102548) (lf 134148204068902) (lf 134152768102548) (lf 134152768102548)) (lf 1126020867820241098) (lf 3162443) (lf 88520618557460)) (node (lf 8523341855) (lf 62129453998121) (lf 6346391609265000529936) (lf 1108019659557224564)))) (node (node (node (node (lf 2617368583) (lf 74770146443272) (lf 2617368583) (lf 2617368583)) (lf 2105533) (lf 13577380161131920359472) (lf 6198817661073102192664)) (node (node (lf 47832446984199) (lf 78072305303566) (lf 47832446984199) (lf 47832446984199)) (lf 12322848423588720590862) (lf 2072701) (lf 9150566931048665137180)) (node (node (lf 2751782921) (lf 9224263832052555104278) (lf 2751782921) (lf 2751782921)) (lf 135804250415303) (lf 3277083) (lf 88520619204628)) (node (node (lf 3825639465) (lf 1126010965704917042) (lf 3825639465) (lf 3825639465)) (lf 8523604047) (lf 3408225) (lf 108862456250406))) (node (node (node (lf 900812294652559497) (lf 9224263824355973709832) (lf 900812294652559497) (lf 900812294652559497)) (lf 1026937276964864197) (lf 139104664576181) (lf 8043618169236979400728)) (node (node (lf 7969822190145161560200) (lf 1125977980356329486) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 14027448525) (lf 14093889002893308837950) (lf 8043600158137004769310)) (node (node (lf 7315234829) (lf 137447141163046) (lf 7315234829) (lf 7315234829)) (lf 5973385289) (lf 3211559) (lf 725160913262510092)) (node (node (lf 8254873651) (lf 9076707920249398837318) (lf 8254873651) (lf 8254873651)) (lf 1827033) (lf 3252619) (lf 108862456250418))) (node (node (node (lf 25840603750407) (lf 76973062012940) (lf 25840603750407) (lf 25840603750407)) (lf 114912455614661) (lf 140204444672215) (lf 7822131141761518780444)) (node (node (lf 4228112407) (lf 81370840186900) (lf 4228112407) (lf 4228112407)) (lf 133055538430163) (lf 3252619) (lf 9150566932148176764958)) (node (node (lf 11879702697) (lf 945866977925742630) (lf 11879702697) (lf 11879702697)) (lf 67626072694859) (lf 3375425) (lf 882794047180668942)) (node (node (lf 8389107741) (lf 135247849947240) (lf 8389107741) (lf 8389107741)) (lf 16376438980) (lf 3383707) (lf 1107994370789785670))) (node (node (node (lf 1220629) (lf 666610817424326670) (lf 1220629) (lf 1220629)) (lf 128657491853515) (lf 1153058410180837560) (lf 8043591149838238384156)) (node (node (lf 1319069) (lf 945838390623125526) (lf 1319069) (lf 1319069)) (lf 134705007206611) (lf 3244303) (lf 8043618184630142189620)) (node (node (lf 65424767508531) (lf 135247849947174) (lf 65424767508531) (lf 65424767508531)) (lf 6241869853) (lf 3342667) (lf 945844442366623764)) (node (lf 12819292319) (lf 16846250187) (lf 8043492064049366286352) (lf 630578721601978376))))) (node (node (node (node (node (lf 1155209) (lf 639585920856735752) (lf 1155209) (lf 1155209)) (lf 516145) (lf 17114734799) (lf 7379535378184181071888)) (node (node (lf 1243039680132481045) (lf 78068681326606) (lf 1243039680132481045) (lf 1243039680132481045)) (lf 59928551710789) (lf 69827243499579) (lf 7600896313666168111132)) (node (node (lf 19596214312) (lf 1125982378402299926) (lf 19596214312) (lf 19596214312)) (lf 8117540287063797563540) (lf 3178773) (lf 8043744288718243676218)) (node (node (lf 65424633258007) (lf 909834881834975282) (lf 65424633258007) (lf 65424633258007)) (lf 14832853205) (lf 3277139) (lf 891801246972297238))) (node (node (node (lf 79187223900077411688054791) (lf 74774038757384) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (lf 2105505) (lf 16846348531) (lf 6641584554839210524696)) (node (node (lf 117659959230615) (lf 882783599270068238) (lf 117659959230615) (lf 117659959230615)) (lf 113813078204559) (lf 114852675792889672121417788) (lf 7895963155152276619294)) (node (node (lf 89464347826477860678582280) (lf 82470620692502) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 135804116164759) (lf 3490077) (lf 725162012505718792)) (node (node (lf 12416639145) (lf 137447141605426) (lf 12416639145) (lf 12416639145)) (lf 17114587355) (lf 3539297) (lf 115454224154657))) (node (node (node (lf 42334217805837) (lf 1107960283043528712) (lf 42334217805837) (lf 42334217805837)) (lf 118211393167559) (lf 136905641074869) (lf 9371846792941266337816)) (node (node (lf 155035032076316) (lf 882786895388786708) (lf 155035032076316) (lf 155035032076316)) (lf 1728595) (lf 1056895) (lf 7896044219945569435678)) (node (node (lf 1433647) (lf 107759387836454) (lf 1433647) (lf 1433647)) (lf 14564384969) (lf 3260715) (lf 891801246301208588)) (node (node (lf 137451705696443) (lf 1126008766681940038) (lf 137451705696443) (lf 137451705696443)) (lf 1810593) (lf 3187075) (lf 891820489163980868))) (node (node (node (lf 113260302041231) (lf 76972793675788) (lf 113260302041231) (lf 113260302041231)) (lf 7969930299079227113608) (lf 1144050661371822262) (lf 9297870667660967264284)) (node (node (lf 86441664369572614550765582) (lf 9002902902068126203924) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (lf 64327135158341) (lf 3350935) (lf 7822230227550390878248)) (node (node (lf 1482805) (lf 1126010965704917030) (lf 1482805) (lf 1482805)) (lf 138003542139091) (lf 3522881) (lf 88520216379406)) (node (lf 4228341815) (lf 974887) (lf 7379382255796850196496) (lf 1107996569813041226)))) (node (node (node (node (lf 1613965) (lf 9076464691784659927048) (lf 1613965) (lf 1613965)) (lf 1564861) (lf 17114456239) (lf 8043681215233716191248)) (node (node (lf 17044108140551) (lf 945833992576614414) (lf 17044108140551) (lf 17044108140551)) (lf 114912724082885) (lf 139105067032763) (lf 8855274910680699322396)) (node (node (lf 3691323431) (lf 7748515298953851863062) (lf 3691323431) (lf 3691323431)) (lf 65426781003799) (lf 3211543) (lf 9298140900131284402234)) (node (node (lf 104465954168982) (lf 909835981346619442) (lf 104465954168982) (lf 104465954168982)) (lf 16980353237) (lf 3473749) (lf 88520753250326))) (node (node (node (lf 40133315338247) (lf 909801896485994504) (lf 40133315338247) (lf 40133315338247)) (lf 178125984563269) (lf 68727597867061) (lf 6862963498122637312024)) (node (node (lf 13745439023113) (lf 909805197034340366) (lf 13745439023113) (lf 13745439023113)) (lf 13893165199) (lf 9445872513900345000124) (lf 8043555122140730982430)) (node (node (lf 19998818348) (lf 107756703334438) (lf 19998818348) (lf 19998818348)) (lf 8191327264458147414166) (lf 3522847) (lf 891801246032773128)) (node (node (lf 16711622837) (lf 945863680867319876) (lf 16711622837) (lf 16711622837)) (lf 14967038111) (lf 3457393) (lf 8657895462))) (node (node (node (lf 13758603405) (lf 675616912469835788) (lf 13758603405) (lf 13758603405)) (lf 14362984647) (lf 9298276040563618513108) (lf 6346391615862070296604)) (node (node (lf 1286173) (lf 81370840088596) (lf 1286173) (lf 1286173)) (lf 185823505580115) (lf 2105599) (lf 9297996769550045495326)) (node (node (lf 12819226767) (lf 909835981346619430) (lf 12819226767) (lf 12819226767)) (lf 14564368537) (lf 3162419) (lf 141296640294924)) (node (node (lf 4094124085) (lf 1107996566927245386) (lf 4094124085) (lf 4094124085)) (lf 2105553) (lf 3309947) (lf 107762944933956))) (node (node (node (lf 44533509398537) (lf 891789699013197836) (lf 44533509398537) (lf 44533509398537)) (lf 1486237360290627659) (lf 66528440393833) (lf 8043537106642709839900)) (node (node (lf 999903581619609742) (lf 1098959680724336660) (lf 999903581619609742) (lf 999903581619609742)) (lf 102762089264516544363790356) (lf 3547567) (lf 7822320299542938452008)) (node (node (lf 7852171285) (lf 1108000964973576230) (lf 7852171285) (lf 7852171285)) (lf 999920078253867210) (lf 3260741) (lf 725162013311025172)) (node (lf 4228309023) (lf 8121032745) (lf 7379400270195359711248) (lf 137449758998632)))) (node (node (node (node (lf 2617319431) (lf 7305586267904576503816) (lf 2617319431) (lf 2617319431)) (lf 2105535) (lf 139653681889454) (lf 6862891440528599253016)) (node (node (lf 30238650327047) (lf 1107963581577871374) (lf 30238650327047) (lf 30238650327047)) (lf 990906280989769868) (lf 9372081034554964132026) (lf 8043699236229295472668)) (node (node (lf 3691307015) (lf 7453376400973216923670) (lf 3691307015) (lf 3691307015)) (lf 119311441748167) (lf 3490073) (lf 9298276025712291807322)) (node (node (lf 135252682399894) (lf 945866977925742642) (lf 135252682399894) (lf 135252682399894)) (lf 6376087583) (lf 3539287) (lf 10804936742))) (node (node (node (lf 40134926016521) (lf 9076680864566774104072) (lf 40134926016521) (lf 40134926016521)) (lf 15369576645) (lf 1675405039931916340) (lf 7822230218754297856024)) (node (node (lf 84122774184073) (lf 78072574181390) (lf 84122774184073) (lf 84122774184073)) (lf 7583965257) (lf 14093889002893577470014) (lf 7822230222052832739358)) (node (node (lf 7315267629) (lf 6979731494) (lf 7315267629) (lf 7315267629)) (lf 9076798001593970114710) (lf 3309861) (lf 1098966828892192776)) (node (node (lf 8254890043) (lf 1126007667170279492) (lf 8254890043) (lf 8254890043)) (lf 1056857) (lf 3277173) (lf 137449758998566))) (node (node (node (lf 17043571204103) (lf 891789696731234316) (lf 17043571204103) (lf 17043571204103)) (lf 40136939708425) (lf 8523800663) (lf 7379409283991684235292)) (node (node (lf 85837127663781805736230924) (lf 1125981278890672148) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 1089990970954121427) (lf 3162371) (lf 8043735266125826129950)) (node (node (lf 3288670225) (lf 1098987168514752550) (lf 3288670225) (lf 3288670225)) (lf 8255152219) (lf 3326259) (lf 725162012908371982)) (node (node (lf 4094074909) (lf 9224480033421971603530) (lf 4094074909) (lf 4094074909)) (lf 1990885) (lf 3506557) (lf 108862456528966))) (node (node (node (lf 82209907429036952849055752) (lf 1107962482066784268) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (lf 181425459019851) (lf 1153058410315284696) (lf 6862999529118679597084)) (node (node (lf 270361) (lf 882787994900414486) (lf 270361) (lf 270361)) (lf 134704738771155) (lf 3326217) (lf 9372026947921477763116)) (node (node (lf 134153036538004) (lf 135247849914406) (lf 134153036538004) (lf 134153036538004)) (lf 1126021967331868874) (lf 3244363) (lf 882794047583322132)) (node (lf 12819325103) (lf 66527500509225) (lf 6862900443329807499280) (lf 1126035157578367094)))) (node (node (node (node (lf 4764852231) (lf 891787497707978760) (lf 4764852231) (lf 4764852231)) (lf 1515681) (lf 140753663295664) (lf 6641539518842936737816)) (node (node (lf 10256777031044749778950) (lf 1098956382189010958) (lf 10256777031044749778950) (lf 10256777031044749778950)) (lf 14027448523) (lf 68727732084845) (lf 9298140883638609985564)) (node (node (lf 7046766631) (lf 9002920917566147346454) (lf 7046766631) (lf 7046766631)) (lf 122609976631495) (lf 3293467) (lf 17247289377)) (node (node (lf 3825639449) (lf 115455700910130) (lf 3825639449) (lf 3825639449)) (lf 6375989279) (lf 3440993) (lf 108860308766758))) (node (node (node (lf 1155085) (lf 909801898499457032) (lf 1155085) (lf 1155085)) (lf 1630279) (lf 139104933028069) (lf 7822320290746845429784)) (node (node (lf 3959676957) (lf 1107963581578444814) (lf 3959676957) (lf 3959676957)) (lf 14027448521) (lf 17114816759) (lf 7379535385880762466334)) (node (node (lf 103365905588364) (lf 891820483057057830) (lf 103365905588364) (lf 103365905588364)) (lf 5973385241) (lf 3309863) (lf 725162012774154252)) (node (node (lf 8254873651) (lf 108858899759174) (lf 8254873651) (lf 8254873651)) (lf 2105567) (lf 3424633) (lf 10805379122))) (node (node (node (lf 43432789794823) (lf 1098955282677284876) (lf 43432789794823) (lf 43432789794823)) (lf 119310502125765) (lf 140204444672183) (lf 7895918118056491204636)) (node (node (lf 6375596055) (lf 882786897804951572) (lf 6375596055) (lf 6375596055)) (lf 133055538446547) (lf 3260675) (lf 9298140884738121613342)) (node (node (lf 16174686383) (lf 111057654333478) (lf 16174686383) (lf 16174686383)) (lf 6107586635) (lf 3408193) (lf 1157532865903755278)) (node (node (lf 16980091067) (lf 1108019656671527016) (lf 16980091067) (lf 16980091067)) (lf 974953) (lf 3408255) (lf 1126008769299300422))) (node (node (node (lf 29139004497941) (lf 675618011981463566) (lf 29139004497941) (lf 29139004497941)) (lf 128657491869899) (lf 2056315) (lf 6863008536317934354460)) (node (node (lf 1319065) (lf 82470351716374) (lf 1319065) (lf 1319065)) (lf 121510330785941) (lf 3375377) (lf 8043618185729653817398)) (node (node (lf 34638307680295) (lf 137447141638182) (lf 34638307680295) (lf 34638307680295)) (lf 8389369941) (lf 3359055) (lf 1107974028952256532)) (node (lf 12819226783) (lf 68727060930605) (lf 7379454313390888255504) (lf 9076428662987640897544))))) (node (node (node (node (node (lf 1220745) (lf 9224011622776840503304) (lf 1220745) (lf 1220745)) (lf 1056831) (lf 17114734767) (lf 8043618164838932889616)) (node (node (lf 1243039680132513813) (lf 882783596853903374) (lf 1243039680132513813) (lf 1243039680132513813)) (lf 42336231399437) (lf 1702428837122097210) (lf 7822257242551085383708)) (node (node (lf 19596214316) (lf 909809593067388950) (lf 19596214316) (lf 19596214316)) (lf 9003002018649834291348) (lf 3277077) (lf 9150548933142830039098)) (node (node (lf 65424633159703) (lf 945863679390810162) (lf 65424633159703) (lf 65424633159703)) (lf 14832853197) (lf 3293523) (lf 909815645481811990))) (node (node (node (lf 1122313) (lf 1098953083654029320) (lf 1122313) (lf 1122313)) (lf 9445588753034933305504) (lf 16577880275) (lf 6715371531134182948888)) (node (node (lf 963870386419859607) (lf 9076680867865308987406) (lf 963870386419859607) (lf 963870386419859607)) (lf 13893197967) (lf 114852675792886373586534460) (lf 8043537107742221467678)) (node (node (lf 101166882300040) (lf 1098960780235964438) (lf 101166882300040) (lf 101166882300040)) (lf 135804653068487) (lf 3359007) (lf 88519813152776)) (node (node (lf 12416639129) (lf 7748542345840383574084) (lf 12416639129) (lf 12416639129)) (lf 14967070879) (lf 3178861) (lf 115459526115366))) (node (node (node (lf 1207006484530069517) (lf 1125974681821446152) (lf 1207006484530069517) (lf 1207006484530069517)) (lf 117661570236615) (lf 139104664461525) (lf 8043744270026546003992)) (node (node (lf 155037179559964) (lf 891794094777745428) (lf 155037179559964) (lf 155037179559964)) (lf 50033618231379) (lf 1056893) (lf 8043618172535514284062)) (node (node (lf 3154436111) (lf 1098986069003108390) (lf 3154436111) (lf 3154436111)) (lf 16711885015) (lf 3309867) (lf 909815644810723340)) (node (node (lf 137451705696443) (lf 9224471024023693590598) (lf 137451705696443) (lf 137451705696443)) (lf 1777873) (lf 3219847) (lf 909834887673495620))) (node (node (node (lf 113261375783055) (lf 1125976880844259340) (lf 113261375783055) (lf 113261375783055)) (lf 972891882211819656) (lf 1117028513516011702) (lf 9371657643955939688476)) (node (node (lf 122606218043535) (lf 909808495569223700) (lf 122606218043535) (lf 122606218043535)) (lf 46734814781461) (lf 3449251) (lf 7379517376979811090472)) (node (node (lf 3557187605) (lf 115455700910118) (lf 3557187605) (lf 3557187605)) (lf 122610245066955) (lf 3547567) (lf 1098966829294845966)) (node (lf 4228341807) (lf 581671) (lf 7822104113566684741648) (lf 115459526295634)))) (node (node (node (node (lf 1613973) (lf 9224038644374604775432) (lf 1613973) (lf 1613973)) (lf 1564857) (lf 139654084772046) (lf 9371846788543219826704)) (node (node (lf 30238650343447) (lf 78072305205262) (lf 30238650343447) (lf 30238650343447)) (lf 114912724082829) (lf 140204578660539) (lf 9150422815860589019164)) (node (node (lf 2751782919) (lf 882787997316579350) (lf 2751782919) (lf 2751782919)) (lf 65426780905495) (lf 3277079) (lf 9371927876426256826426)) (node (node (lf 135252682408119) (lf 108858631045170) (lf 135252682408119) (lf 135252682408119)) (lf 6376087639) (lf 3539285) (lf 1098966829831716886))) (node (node (node (lf 22541666164743) (lf 74773770420232) (lf 22541666164743) (lf 22541666164743)) (lf 178126521434181) (lf 68727329169461) (lf 7527046284777389129752)) (node (node (lf 84628054252200188107210772) (lf 9076707889463073259534) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (lf 8191291231262545068174) (lf 1153060609606779068) (lf 8043564129339985739806)) (node (node (lf 19998916652) (lf 108856349179942) (lf 19998916652) (lf 19998916652)) (lf 9076798002144061571222) (lf 3178789) (lf 945844441561317384)) (node (node (lf 16711622825) (lf 9076743947946906239044) (lf 16711622825) (lf 16711622825)) (lf 14966972575) (lf 3482023) (lf 17247830054))) (node (node (node (lf 13758734477) (lf 675616913275142156) (lf 13758734477) (lf 13758734477)) (lf 1646665) (lf 9298262528114529304756) (lf 6420178592157042720796)) (node (node (lf 1946329101) (lf 81371108524052) (lf 1946329101) (lf 1946329101)) (lf 185823505596499) (lf 2105597) (lf 9371783745845017919518)) (node (node (lf 104465417232526) (lf 945864778902454310) (lf 104465417232526) (lf 104465417232526)) (lf 16711885001) (lf 3227955) (lf 1107974028415385612)) (node (node (lf 4094124077) (lf 1126010965705162826) (lf 4094124077) (lf 4094124077)) (lf 1712289) (lf 3342715) (lf 1126007669787672644))) (node (node (node (lf 82208726765350394861289480) (lf 9076707888363561631756) (lf 82208726765350394861289480) (lf 82208726765350394861289480)) (lf 1486237360290627659) (lf 113643749955258445950812216) (lf 6862963500321660567580)) (node (node (lf 1318945) (lf 1107966880113295380) (lf 1318945) (lf 1318945)) (lf 102762974726248130400632852) (lf 3358983) (lf 9372026945722454507560)) (node (node (lf 103366442524820) (lf 1126015363751493670) (lf 103366442524820) (lf 103366442524820)) (lf 1126021967399051474) (lf 3293509) (lf 88520618459156)) (node (lf 8523341879) (lf 66528037642313) (lf 7822122127965194256400) (lf 141304022384744)))) (node (node (node (node (lf 4764803079) (lf 675614717875765256) (lf 4764803079) (lf 4764803079)) (lf 1548473) (lf 1974385) (lf 7379400274593406222360)) (node (node (lf 47830836371463) (lf 1125977980355788814) (lf 47830836371463) (lf 47830836371463)) (lf 990906280989720716) (lf 9298289549712696230074) (lf 8043735265026314502172)) (node (node (lf 10846928735012546469894) (lf 891795196839772182) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 135804250415315) (lf 3522841) (lf 9372063002007264231514)) (node (node (lf 3825655833) (lf 111057654333490) (lf 3825655833) (lf 3825655833)) (lf 8523604055) (lf 3318163) (lf 107762944606246))) (node (node (node (lf 40134926082057) (lf 9224254817156718952456) (lf 40134926082057) (lf 40134926082057)) (lf 125908377247941) (lf 1675407238955171892) (lf 7379517368183718068248)) (node (node (lf 119309428007063) (lf 1098956382189453326) (lf 119309428007063) (lf 119309428007063)) (lf 5436416017) (lf 115457138711704186634616894) (lf 8043591150937750011934)) (node (node (lf 368653) (lf 7248166950) (lf 368653) (lf 368653)) (lf 5973401685) (lf 3326245) (lf 1125988426656464904)) (node (node (lf 8254906427) (lf 9224480030123436720196) (lf 8254906427) (lf 8254906427)) (lf 106390194915959185433296928) (lf 3309941) (lf 141304022384678))) (node (node (node (lf 25840603766799) (lf 945832893064986636) (lf 25840603766799) (lf 25840603766799)) (lf 44535120437257) (lf 8523800631) (lf 7526983236581629083676)) (node (node (lf 1302559) (lf 891794094777843732) (lf 1302559) (lf 1302559)) (lf 119861130461395) (lf 3195139) (lf 8043744273325080887326)) (node (node (lf 7583703081) (lf 1107994367903711270) (lf 7583703081) (lf 7583703081)) (lf 6376087627) (lf 3522871) (lf 88520215805966)) (node (node (lf 8389107765) (lf 115455969525842) (lf 8389107765) (lf 8389107765)) (lf 16242262244) (lf 3539325) (lf 141300532576326))) (node (node (node (lf 79724190736521) (lf 666610812726706190) (lf 79724190736521) (lf 79724190736521)) (lf 120410416455883) (lf 9445854497302812229816) (lf 7379508363183486566428)) (node (node (lf 270353) (lf 891795194289373206) (lf 270353) (lf 270353)) (lf 119311307530389) (lf 3244301) (lf 8043618181331607306286)) (node (node (lf 1098981675520925844) (lf 137447141605414) (lf 1098981675520925844) (lf 1098981675520925844)) (lf 6241869909) (lf 3260747) (lf 891801246838079508)) (node (lf 12819325087) (lf 2056427) (lf 7379409277394614468624) (lf 630578717172793352)))) (node (node (node (node (lf 2617434119) (lf 909801896485896200) (lf 2617434119) (lf 2617434119)) (lf 2105529) (lf 16577896691) (lf 6862900447727854010392)) (node (node (lf 10256777044239291965446) (lf 1107963581577969678) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 14027448519) (lf 68727732084797) (lf 9371927859933582409756)) (node (node (lf 57727112241161) (lf 9076707893861119770646) (lf 57727112241161) (lf 57727112241161)) (lf 122609976631447) (lf 3326235) (lf 725156514947497992)) (node (node (lf 8120639541) (lf 1126015363751493682) (lf 8120639541) (lf 8120639541)) (lf 8523603999) (lf 3473761) (lf 141300532297766))) (node (node (node (lf 24740957921293) (lf 9224281838754483224584) (lf 24740957921293) (lf 24740957921293)) (lf 5839069255) (lf 139104933028053) (lf 7896107267041817853976)) (node (node (lf 6107160605) (lf 7453160227091591118868) (lf 6107160605) (lf 6107160605)) (lf 14027432137) (lf 17114816703) (lf 7527109338470707314718)) (node (node (lf 12617908397) (lf 909834881834975270) (lf 12617908397) (lf 12617908397)) (lf 5973286937) (lf 3424553) (lf 88520081588236)) (node (node (lf 1007675) (lf 1107994367903989830) (lf 1007675) (lf 1007675)) (lf 1826977) (lf 3449251) (lf 134151224066098))) (node (node (node (lf 43433863667727) (lf 1107962482066243596) (lf 43433863667727) (lf 43433863667727)) (lf 110514274869385) (lf 136905775308983) (lf 8043492070646436053020)) (node (node (lf 4228112399) (lf 9002893894868871446548) (lf 4228112399) (lf 4228112399)) (lf 1744981) (lf 3293443) (lf 9371927861033094037534)) (node (node (lf 168228903354419) (lf 111057922768934) (lf 168228903354419) (lf 168228903354419)) (lf 8255135827) (lf 3440961) (lf 891801246435426318)) (node (node (lf 12685058221) (lf 1126035154961088616) (lf 12685058221) (lf 12685058221)) (lf 860231) (lf 3506559) (lf 111061479784522))) (node (node (node (lf 46731190542357) (lf 675618012786769934) (lf 46731190542357) (lf 46731190542357)) (lf 1679437) (lf 69827377979483) (lf 7379517370382741323804)) (node (node (lf 1319057) (lf 82470620151830) (lf 1319057) (lf 1319057)) (lf 134704470319301) (lf 3440913) (lf 9150422830154240180278)) (node (node (lf 65425170161715) (lf 1108019656671526950) (lf 65425170161715) (lf 65425170161715)) (lf 6241820701) (lf 3539279) (lf 88520752676886)) (node (lf 17114325167) (lf 68726792233005) (lf 6862963493724590800912) (lf 5534662808028219293704))))) (node (node (node (node (node (lf 1613961) (lf 666607514191822856) (lf 1613961) (lf 1613961)) (lf 499769) (lf 17114685647) (lf 7822320286348798918672)) (node (node (lf 954862087519273109) (lf 891790796242862094) (lf 954862087519273109) (lf 954862087519273109)) (lf 59928551710733) (lf 1702429936633724986) (lf 7896044218846057807900)) (node (node (lf 25841275035655) (lf 82470351814678) (lf 25841275035655) (lf 25841275035655)) (lf 1761367) (lf 3293461) (lf 8855419042361449857082)) (node (node (lf 93696104730989123407757334) (lf 107759119401010) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (lf 16980353243) (lf 3342675) (lf 88520753217558))) (node (node (node (lf 13745036271623) (lf 1107960283042988040) (lf 13745036271623) (lf 13745036271623)) (lf 1613893) (lf 16846315731) (lf 7379454317788934766616)) (node (node (lf 117659959279767) (lf 891790798524825614) (lf 117659959279767) (lf 117659959279767)) (lf 14966972615) (lf 139105067245789) (lf 6862963501421172195358)) (node (node (lf 101166882300040) (lf 1107967979624923158) (lf 101166882300040) (lf 101166882300040)) (lf 135804116066455) (lf 3408159) (lf 88519813251080)) (node (node (lf 16711622839) (lf 9002920942854914785348) (lf 16711622839) (lf 16711622839)) (lf 14967038159) (lf 3244397) (lf 6979633185))) (node (node (node (lf 1207006484530167821) (lf 9224479997138087886856) (lf 1207006484530167821) (lf 1207006484530167821)) (lf 13826064583) (lf 139104664461493) (lf 9372026936926361485336)) (node (node (lf 155037179789340) (lf 909808493555662868) (lf 155037179789340) (lf 155037179789340)) (lf 1522266157846528083) (lf 1056889) (lf 8855274911780210950174)) (node (node (lf 11142112670088899641358) (lf 1107993268392067110) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 14564368585) (lf 3326251) (lf 88520082128908)) (node (node (lf 16778756283) (lf 945866979402203210) (lf 16778756283) (lf 16778756283)) (lf 2105561) (lf 3244411) (lf 945863684692525124))) (node (node (node (lf 927837191354318991) (lf 7453367388276404027404) (lf 927837191354318991) (lf 927837191354318991)) (lf 972891882211803272) (lf 1144050111280234678) (lf 6641584557038233780252)) (node (node (lf 999887088878010510) (lf 945837292588253204) (lf 999887088878010510) (lf 999887088878010510)) (lf 64327135158293) (lf 3482023) (lf 7896026211044618059816)) (node (node (lf 7852171315) (lf 115455969345574) (lf 7852171315) (lf 7852171315)) (lf 138003676356819) (lf 3178821) (lf 1107974028549603342)) (node (lf 4228341791) (lf 8121098345) (lf 5829873768000938803216) (lf 1108000967859552338)))) (node (node (node (node (lf 1006706695) (lf 675614713446580232) (lf 1006706695) (lf 1006706695)) (lf 1564849) (lf 139654084772014) (lf 5829873772398985314328)) (node (node (lf 47830836387863) (lf 78072573640718) (lf 47830836387863) (lf 47830836387863)) (lf 112713566560397) (lf 9372081034555501134042) (lf 9297996768450533867548)) (node (node (lf 3691372583) (lf 882787997585014806) (lf 3691372583) (lf 3691372583)) (lf 103367511432038939215151126) (lf 3408153) (lf 9372026963314640552008)) (node (node (lf 1107989974287310998) (lf 1098987168514752562) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376087631) (lf 3359063) (lf 1107967980363235350))) (node (node (node (lf 22541666230281) (lf 1125974681821003784) (lf 22541666230281) (lf 22541666230281)) (lf 178126521466949) (lf 1675407239156768852) (lf 6862999526919656341528)) (node (node (lf 84628054252200188107210760) (lf 945833994053369870) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (lf 5436465225) (lf 1153060609204125884) (lf 6862999530218191224862)) (node (node (lf 19998916654) (lf 111055640870950) (lf 19998916654) (lf 19998916654)) (lf 9076770979996205891734) (lf 3227941) (lf 88519813693448)) (node (node (lf 16711622809) (lf 9224317900536851087428) (lf 16711622809) (lf 16711622809)) (lf 778329) (lf 3506545) (lf 10805411878))) (node (node (node (lf 918828892453732493) (lf 675616916899020812) (lf 918828892453732493) (lf 918828892453732493)) (lf 48933166964805) (lf 2023543) (lf 6641539521041959993372)) (node (node (lf 6241361941) (lf 1098959680723795988) (lf 6241361941) (lf 6241361941)) (lf 120410953392339) (lf 2105593) (lf 8043681222930297585694)) (node (node (lf 3288719401) (lf 108858631045158) (lf 3288719401) (lf 3288719401)) (lf 16711884953) (lf 3277107) (lf 1125988426924900364)) (node (node (lf 4094124061) (lf 9076897073632771997770) (lf 4094124061) (lf 4094124061)) (lf 9445732885817342951584) (lf 3391869) (lf 909835987185123398))) (node (node (node (lf 82209907429036952849072140) (lf 945832894541742092) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (lf 181424653697099) (lf 113643749955258445145505848) (lf 7527046286976412385308)) (node (node (lf 270367) (lf 1125981278891212820) (lf 270367) (lf 270367)) (lf 102762974726248130400518164) (lf 3178761) (lf 7527109346167288709164)) (node (node (lf 134153036562613) (lf 7248609318) (lf 134153036562613) (lf 134153036562613)) (lf 1126021967399051466) (lf 3342661) (lf 141297176592404)) (node (lf 4228243487) (lf 66528037642281) (lf 8043483056850111528976) (lf 137449758998636)))) (node (node (node (node (lf 1543626759) (lf 9224047651573859532808) (lf 1543626759) (lf 1543626759)) (lf 1548449) (lf 13577380161132188794928) (lf 8043483061248158040088)) (node (node (lf 47832447049751) (lf 882783596854001678) (lf 47832447049751) (lf 47832447049751)) (lf 1695823) (lf 9372076526007534436538) (lf 8855419025868775440412)) (node (node (lf 1384489) (lf 9002902903167637831702) (lf 1384489) (lf 1384489)) (lf 119311441748119) (lf 3244315) (lf 9372063014101892137072)) (node (node (lf 8120639543) (lf 1107996566926999602) (lf 8120639543) (lf 8120639543)) (lf 6376054815) (lf 3375457) (lf 108856349081633))) (node (node (node (lf 9740205152083657170950) (lf 891787499989942280) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 14295867589) (lf 139104664576213) (lf 7379535382582227583000)) (node (node (lf 7969714099905612644488) (lf 1107963581578412046) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 7583965201) (lf 14093889002893577273406) (lf 6863008537417445982238)) (node (node (lf 892973) (lf 135247849472038) (lf 892973) (lf 892973)) (lf 5973401625) (lf 3162407) (lf 725157614727577612)) (node (node (lf 483379) (lf 909835983359918150) (lf 483379) (lf 483379)) (lf 1827037) (lf 3342709) (lf 107762944606258))) (node (node (node (lf 43432789811215) (lf 76972793577484) (lf 43432789811215) (lf 43432789811215)) (lf 57729259970569) (lf 7986667575) (lf 7600770212876601507868)) (node (node (lf 2080563215) (lf 909808493555761172) (lf 2080563215) (lf 2080563215)) (lf 133055269994707) (lf 3227907) (lf 8855419026968287068190)) (node (node (lf 7583703057) (lf 1126008766681628710) (lf 7583703057) (lf 7583703057)) (lf 8255168603) (lf 3350935) (lf 88520215904270)) (node (node (lf 4094009373) (lf 1108000964973756498) (lf 4094009373) (lf 4094009373)) (lf 16443547845) (lf 3359103) (lf 108862456561734))) (node (node (node (lf 97316511015053) (lf 666610817155891214) (lf 97316511015053) (lf 97316511015053)) (lf 128656686547147) (lf 1153058410315055288) (lf 7822230220953321111580)) (node (node (lf 1319071) (lf 909809593067290646) (lf 1319071) (lf 1319071)) (lf 121510330785989) (lf 3293453) (lf 7822257255745224917044)) (node (node (lf 1499191) (lf 134148204101670) (lf 1499191) (lf 1499191)) (lf 8389369947) (lf 3293515) (lf 909815645347594260)) (node (lf 12819292335) (lf 1925323) (lf 7526983229984559317008) (lf 630578717978099720)))) (node (node (node (node (lf 4764917767) (lf 945830694041731080) (lf 4764917767) (lf 4764917767)) (lf 1450145) (lf 16846332147) (lf 7379409281792660979736)) (node (node (lf 100066162573463) (lf 1125977980355887118) (lf 100066162573463) (lf 100066162573463)) (lf 114912858267791) (lf 68727732019261) (lf 6715371534432717832222)) (node (node (lf 3288670217) (lf 9224281846451064619030) (lf 3288670217) (lf 3288670217)) (lf 135804116164807) (lf 3375389) (lf 725157614459142152)) (node (node (lf 3825541145) (lf 7248609330) (lf 3825541145) (lf 3825541145)) (lf 14967070935) (lf 3490145) (lf 111061479538726))) (node (node (node (lf 42333143965709) (lf 945830695518486536) (lf 42333143965709) (lf 42333143965709)) (lf 4899528711) (lf 139104933028021) (lf 8043681219631762702360)) (node (node (lf 6107389981) (lf 675621314945531924) (lf 6107389981) (lf 6107389981)) (lf 16174948557) (lf 17114783935) (lf 7600896314765679738910)) (node (node (lf 103365905588364) (lf 945863679390810150) (lf 103365905588364) (lf 103365905588364)) (lf 8120901657) (lf 3162411) (lf 88520081686540)) (node (node (lf 12752224443) (lf 1126008766681907270) (lf 12752224443) (lf 12752224443)) (lf 1810641) (lf 3506553) (lf 135250735710258))) (node (node (node (lf 9961593097067841052678) (lf 1125976880844161036) (lf 9961593097067841052678) (lf 9961593097067841052678)) (lf 114912455614601) (lf 140204310192311) (lf 8855148809891132719132)) (node (node (lf 6375596047) (lf 9076680871163843870740) (lf 6375596047) (lf 6375596047)) (lf 48933972369477) (lf 3318163) (lf 6715398561528040243240)) (node (node (lf 168229171789875) (lf 1098989367538040870) (lf 168229171789875) (lf 168229171789875)) (lf 8255135819) (lf 3473729) (lf 945844441963970574)) (node (lf 16980091061) (lf 860199) (lf 3539327) (lf 141300801011786))) (node (node (node (lf 46732801155093) (lf 7748308128972945932302) (lf 46732801155093) (lf 46732801155093)) (lf 44535388921925) (lf 69827377979451) (lf 8043600157037493141532)) (node (node (lf 3557138473) (lf 1098960780235423766) (lf 3557138473) (lf 3557138473)) (lf 117112149942421) (lf 3490065) (lf 8043699252721969889338)) (node (node (lf 30239992635415) (lf 1126034055449444390) (lf 30239992635415) (lf 30239992635415)) (lf 6241755165) (lf 3162451) (lf 88520752775190)) (node (lf 516157) (lf 1639371844329504812) (lf 7822230214356251344912) (lf 639585916427550728))))))
set_option maxRecDepth 524288 in
private def p15739 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x290e1ad8596948328741394a3f8b060b22159c1e50a5a159c2d28105020208ac1ff81cb0332053c159855e947b092c1248a3b852e093451cc9ed04dd288612c8246943f04640804a15852608e2509ca05059927f6141822b073615a246ac16702b91f562b3800080bb0f8c02e47ab828a04aa2cfc12d080206c42cf47a7801e13523a5c00f09b91a4626e855102b9139e27384188bb30a0c11545d1826e16f22e2c28305ca08ba2dec121020116e62cd8273060e0a5c12545a986b6091c1248297060e165e1398a1d0b3515f650f859a89eb004426e44158556091a1cdc9e10a82165c095826f07fe050c20a417d82ca05f2140c24d052e091a034c00f00d2135c27a804482fb05744fe810482f3107c348413389d2177202ec3db12660f6c1f0896f0b521eac3d381b706b6166c501858102fa05e428b89e10a820324063812d025e09cc13881d702660e6c02e82810aca15f414c45b3885a057a2d4c3db07c2253c183845704960a5c499835b036e09cc2d3c1610aa615e22d1c41306a2167614b82728b370d6c166456189ce15822cac38506d9129607884a48aaf03c450a444586761112251c4c5094512de07885d088e3131c238446f898e11ba069c0f101a512d626184b48967130c25b40f5898612ca036c0f500d911b6263846c80e703d403940b181e602c2056c0f3015902be07980ae8943131425044178992105a26ac55709a9154e2ab85528a3b155c28e45098aae1422279c55709e5146e2ca851a8a0f165428344f78b2a13da2c8c5bd0b21008e2ec80228b3316a42d945198b521462282c5a90a09165e2dc85a689eb16e427a44f18b8a13c21dac5a3076915862ce83b489db166c1da44e18b320ed2269c597076908262b08208804713b4011400189a6000226ac4e1000107d626a800080e303d403840e381de038a037c0f500dd077607b81f4835306a40ee40e981ee03a20aac4c902a902e607d80b8816f03ec05b44af899a12ba23cc4cf08f111de267847688eb133c23a4473899e11ca075c0f701d5130626584c0895b133425644ab899a12aa254c4cd0951157609182090aba14f62de853c8e6305842a7812c8b3f126424a4415882a0a5c208456384120ed42cf85628ab315641044565841215942b1471782c204bc2a7ca210a9d1c46155824a8b97001c1324577890e172c2bb44db89b60002387c3e50fa917262d485c88e1b134426680350e2211fc38346f386be09ca336c48714260b322fec66d007e17f2222c0f100fa067c0584437886e11141ea42bd857a0e141e7441989921062251c1d9094514961da852501c50dfe07a803f06fe034a376c0f103ae00f406946dd82ce05ac46a45478002151c06146cd88420c0416c45a18b5e13fe2d084fe80df055c15b806e894b0e042e884a50ba6148e2d085228d3b10741ea469187ae0f52295c52b0dba1b32118c2310529199621089de8a57199434e80c10d2113ae275852a8d9b1c3405e86cc8dbb02fc05d86dc8b8706f40964141859e0c0a01ac03509a2132c110821902821bcc09b84cb09a200d410c822102821d2c3794511804a04a2111c5bd0a2108762ae8208806b088c110821d000604942e180348aab14442de84fc830f17040c384eb0aa90f1e0a6840e84470f1c111821d0012000c05c464780760a52289c5a10a2517460ec80d28a4b165c2ec852487e70d6451b403589a2133c26587170c8e1bb438783f3006a1cc22d5c22f0a4328e4081450189d61402287c5210ba2143a273c4e70b55173e2e885ce947314cc2b6c5950ad9145627585148e9704d43a5449387ea124a51bc1b9140528d616685838002160c2d484da8b870f2c1e3800b0006099a277c5c309dd28ce190824a946305ac0824a2f86b20b2a516c1b902bd07d60fa80ea82b3082423784e50ab9049e0ac812685ab0b541b54a2789a2289a20dc4d1083528ae2118a1a8ab7156c10442ad85760ab41e742d585aa0b5c213836e81cf03dc07342ad84b60ab246fc8c307c6237a2ddc1b902c1167e27585a289cb13942dd45898ba21622274c4e90b3e0ed22ebc5d90bad142e2e2850a945303242c085178b72145a513c2c1083528960db873e9447108c1ea41dd83ba05ba3b7c23104cd1db63b6876f0449186607b80fb0c3128862d4854293e327c40964a1f84e228762a085808b9716542e544f98b7213e250dc3f507a9286625d8466942f12ec1fa840c8973130c25c4a15898a0e0410480d30ab616b62e885208abf132420c82090b5616b42af4a138b02171e2dc85c68b1f17642c7457b8bb215ea2d2c5c30b4914362d4850c942327d41394a0f89be04ba26bc4d7000127ce0a2812e8a8f27cc28b44e389c6151a26fc54509bb000426f84dc941b09cc4f8812e8ae70c8405345418b7215ca26cc54102021364297453589c614d2505c52d0a7d28262b3857e93cb00044f281048a07170c2814a07819a031a500c15f14020b2a2c2c5950b0928162d4858294070b340b08a018b0a16542a84085819a02124ffc18102c127f62a5852d8b8614b24fdc16702bd27e62d4854e93ef09c44fac0010ae627ce2dc84d693db27b411549f18a8a27be2ca857693db15c42b3c5c30acd27ae03a806493d3040c4f3c00113cb14b42e184d293c7033402349e18b7215024efc32105b514e62e2853882ab0acc0aa83f10831) (q (ReplayFast.packedGroup 6 0x1c74009811d0e7204642fd86a10c4e18043a3811502ee023404f873a8e8f03e407d853b0a6e15b4296822d02061bae16e8163010d180607e80f70fd9047607e80fb024a00e438e873d0c02189c08e874682830f241e181408dcb02f431f4601824a03f407d80390e3a1cf42aa80790faa18041e480f7078601f4055873b01421b9401786eb07ca0c0c19087428dcb0f2410d80fd0786084430383030c6b0c8c0c6460181fa03ec3728635005e18023eac0f701f61fa2092c73d01ee03ec09287390faa1fa60bb809f0e7605fc39f47d5822e03f407b80fb0faa178c30f87e90fdb050c02a80610e6d1fa62aa87410fd204541f2801d0e860f8c39d8249064e1d323f4c53b0a6e15b4296822d0102040a3eac1170aaa1d04395c07d00f6084a092c21b043e001409246e1804a086c07e80f9043e03ec370467d81f603e430a80f70ca6027c33e808d0e75155610d80fd01f2087c07d800700161c742aa86e18bd618540178669824a19a22aac00700161c7437081170aa91b86003800b001a1ce410d8217043e1cac03d816d024a1b82395c00b001a1caa2aac00b001a155409087468e571ce410d821701f605b439f81650c61155639c821b042e03ec313807b02da1b82128c25704a21caa1dcc35d05990cce0ab82b708310cbe0d0833f015e155403841a386660ee419741278346049a1a3c347068209223e4c46708c60c6423c47b58592282411647ad854609da3c9c3f914451d261fb82a504ed1c5618482c88e27094411543a38746123426044938926125c20f84ae8e1f1034386c41302b6106a37fc2470496082e1cf820a8dcf0d6450e46e394da1282279c4f30add1b4605580368b2f0d642cb420b8686082a355c35f090d1a7e174822c8d27159c115466787ca1e4a311c3ab01cd14be1a08521874e0722287c4bb08c1069e0d38478868b0d1423b44d186820b3c196442b8646109416b41ad835a11e20cec19d085611b2267c327049510e628780ac869f0d3c23c43cf8c461b8c03e866683bf10e40ef83d507ea12b215ec36904f108961c2838905b100d601a852e842b00d4529420b806a0af20e4c035079d071e01a822482e7071c10581c882e305cc10a8170899b1f5411644cb94ee1b6a207c0bd0d1d00d601a84d109960fdc20743cb8aa6057a109c521045900d610980350fda0f7c3da43c78bae12ca1e0c6930da202ec37f43bb8dde19bc05d86a8844329d433742198c961aac05f86a6842708841e340358e260d7c23d83c107760dbc01a83cb08f6086410981c5099900d61e584cf099600d41f3871487fb171c4f0812d07fa12121e5c7130fd20f2c34f828700161d2234fc6e70e2609c42bc84e30aea1724373847b07820eec1b7869e87971b9c3f4871308f60f2c1e083bb0432084c14887c9050607141b781bd0dfd1b9e1af87128d3f06f43f4847b0432084c242812d07f6070438643c7878e1c3c1e387ac8c4b1a7c373808f0c4929ee0bf815c94f30c9c0c64a778e1602ec34d47df83721c5a389c7130fbd28361af81bd141929d605e86a894e727e40ae49f193e209c2207ca73081d28de1ae8a368f3b1b0c35b80910c390f1e1ee83df0f39088626884cb07ea103426884cb0442084c15583f5078d1e860b581028e270f7c3d044cd8e1a0f9c26784cd0e2611fc3844a7389a2132c1108213029a0a942064a71822e0402509c5c90a8515ae509856a94df15440b04a6d8b9e1382535c359059929a609a852d0201299e1c1836e8eb71d643ad83ce9027004c00e88128f131e243c3822494cb27842b04a63850608bc13882dd06a20b62530c4df02590a0600b828094bf136c28c80c4857f0afc20d457f85c6233a114c2290ad2150413782970afe092a52ec01309a9296e0db8a028bb3095c2ec4a518a8209c24fec3e314a117163ea85c4845308a412682490aff0c1c2bf47a3827201123cdc2c90f2f093438dc3070491167e0db87168ac3004426b428189ae29242a082808abb05842a7c9f909b514be21382d905ae0c4c529439b853a288219cc9e70201076e24b848f03b612ba17dc18302c10ace09b82af82ce0ab60db8255825a153c0af419384ba09220c8c193041a06420ccc1b713fd05563ea822e829f0bec16c405d80ba04dc156828307c20f8c1ed859f0f361e5c1fa839b13fa14bc2b48105020208bc19c814f0a8a14fc4f785a504de09c41ff82af071e0dd42b08154829f0ce40cc8283026e04b409581cb03ca0acc0a785710aba09bc1388255071e0dd42b1459f8506296c3d18427026e04ac096828307ea27f4126824704920a5c14e831304de15c42d282b30b3e03b438d8a528f4704dc095812d05061e8c1fa82b313fa15c41404a5b8a8a29662b689ef04560a06140826e855b0f8c1568a5094a70d8c1b383ce94a30f841ed894e80ef01dc03242ad855a0174528824714a615141f183db149e295c190825d11f613d44104a53826e04b41f183db036e24ca528c29d074e29441898a5314af0f8c52ac3db1281294e21383e307b61ea43d683cf06c60bdc16c4a5180ba293e1f183db12c90ab602e82690559293617e82d69497109c16d42ad87c60f6c125824912ca1eb43d48941054e0aac21382ad06c60bdc169457f859216042bf85410ace09bc140822894931f541154a478022136a50ec273143a0b2a522c3f502f1) (ReplayFast.packedGroup 6 0xe040ec8337072e06540f5841b0e0e055c15b856280d711ec1de82110982113c1e18217095a03dc07680fb06a60d741ab8205082e103c262806b017a11fc3ce86c3066e13b42c8830e80d7131407b80fb014a03f407680f90ca217a433d8687011a06540f58337061e1e2c2c9858f093e14542ac84d300d602ba102c0f701f20ac20d9c1330786085c23d84ad01ee03e40d982050563030405f84810cc5081623d83bd0422130422780fd01f213ec102846d08fe02f42f482b705621a2c201868288db105c19f81a10786085c23d84ad081e13141ab835301fa03b407c83cd043e13a42df841b08da12742b184ef017a17a40ab868a89df03f407b85f302ae1b1a102c3c3042e11ec256840f082e0ef410884c1089e13bc10244fb81ee03e436480bd0d19103e07b80f9081d13be07e80f908fe02f40f785e90ce20adc202868a88ff03f407b85f3056e0ac436384030d7d105e07b80f901f6184c05e861c840b080c100820506ae0d4c07b80ed01f20f3410f833f09d216fc2d7841b08da126c20b86c7017a1a2a0d9c47b077a084409984c1089e0f0c10b84ad01fa03dc07683cd043e03ec20d84fb03661b14302870b0c721c2438384c503b2068419f8157056e11fc28085150aca037406c81b580de033405641b381fa03dc07681b3036a0cd405d86d90db617e427786d689f703f407680f901f61a2434d86990bde185c34b81b3036a13be26281a1067e055c15b856508ff17042d8846d0936105a23ec0bb07021b6a19ac0f701f203ec31080bb0c2d04ce1e1821708f612b407e80f701f20f3410f852b08fe11f4302813302ae132a099c0f90d120f0c10b847b095a1c2c1c081d901ee1b141ce81f1098603b41e6821f026615942ef84b9089e0cd4265c41b0e0d0cd607680fb0c7203f430283c904360adc2b1833f08ee1c22099c0f70d8a0e740f880fb0c7203f430284c30792086c07681950342066c37d87090df2120c38382b708ee1234227845d0e0212e438183350265120e1e6821f083511fe07b80f9090611fc265447d81ee03e423e840f881e1b2a266c217043e04f225bc135020112ae1a580b8891b06ac2218478891704dc09642bb84920aec1254105941604121dcc3b906ba28a222fc279057209ea112c2b9084e08942138a4b0a5e0b6221cc2e505950f1e1fb827a8747086c07b821101f6027c53c80a083ff07fc103c7d307be1e620ffc3dd07ca1ea20a0c0fd01ee018a092c2a500cd048e07e80f7023f0a8c031411d84ea018a08bc75507be1d82047c253004501b61e483bd079a0f0c3ad82e50ebd008e07e80f701f203ec2aa81170012000c01185eb0bc617d4036807d0c0e023c0a08124811f03f407b85f501f6178c07c85eb0436085c10f82110142182404787230f021cac090878880db03f407b802301f6178c07c85eb022e000c00485550e421c643b9806d078e050409186070ed60df419d809f03fe081c07e80f70bea03ec2f180f90bd603b410880bb0c060e8c306839d01c6003c08e84ef033e047c0e980ad085b088c10e42078a4e14a42d6822301a6081c05643a388be0e8a0ffc1ff040210e406943c781fa03dc2fa80f90bd6049605e860a8247086c08b8009042e084410f80030e42008c2aa8773024604643b6412381fa03dc2fa80fb0bc6022c08e406d81fa03dc2fa80fb0bc60284304808f0ed5008e08b80090006008c390806d005e009c2aa8773023b03f407c8001149214b413e8125020101b608b80090aaa008c001872101ee03e407d86150c3e02f431f811d06fa01b208ec77301ee03ec31d822d028215bc05084d500221daa036c1170012008c2aa877301f603dc30f80f90c2a02f405d8637023a18fc09183c7091601b432085d30a4612da1e3c0fb01f2185407b861f017618dc0bac21704220712091c21b042e0f0c07d842905c605d43bc863106d210b42558640823b03ec31f80f70c3e03e430a83bd07860dbc23d848d0916190c320839d03e212dc1e3851e80db11ec2458641005307642504023822e15540118009000603ec07b861f01f21854372806d01f603dc30f80f90c2a048c08e80810c76050431e84fb0c4e133404a80290e4513ee10d821f0251047610d821701f60472277c0010a5a03f407c8a49020a09f4092c131009d01b6394806d02461e04008800109de00dc08c8794824703ec07c8615043603dc10b80a1028218ec040811d82da18c2036c0fb01ee187c07c86e50c29008e08b80030aaa008c394802701561e0403681650f6d01b607d80f7013e05dc34887b68047045c0018125023a01ec300853701ee045c004821b042e008c02985fa804700bc0a9819f00da13ec27e853d021a008c1ee81228c03045c004811d00f6086c07b82170a6e022c2fdc16d0d61047608b800900060494017821b01f2085c08e87268a6f03f407c84d5000229242b7852d04fa08b4027807f02620412092c21b01f2087c3958668823b05b40b28674822f03dc08b80f9023a194a08bc0fd01f2049407b811701fa014c39b80630e7a0f941558742822f03f407c8117024b04742f541178d4204942aa87410c02045c39e811d0cfa05dc08a85fb0a6d1a8639c80050e3a047437045fb8ace14b4116807f0205045e07e80fb022e00bc01c871c824b03e407d8615023b15543a080fd01ee03ec39e81250072))) (q (q (ReplayFast.packedGroup 6 0x29423b8479091a117421e86af0d6e103c0ea807b033607b42ab40a581ee03f42f980f90ca20f341e1803b007e08c435e407381ee03f42f983cd043e015e15b8054805301bc07b80f9004e19441bc80ed079a087c27484e1076a174c2d685890a021454014805588361b1a014c06f01ee03e4013865106f203f42f9841700d60f2410d8157005210a423c402981ee03f42f980f90ca2085c1e180290d9612bc21e843f0d821abc0cd81d300e6054a013c0fd01f201bc05e85e909061a2c15b80f700aa14ac26180270726105c03583c9043603b410b83c30966177403f84ad081e0ddc274833f09f6015c23c407f842e0f0c1fa849280af10a42ed85cf0bba03b407c8377094213a40ea833b0ce6110c342405581f201bc05e83cd043e015420d868a80ab009c07c806f017a105c03583c9043603dc07d805700aa13ec09981b30cf602940468791097611da02ac0fd01f202f42f4867100aa0adc0ab84c90726105c076833f00fe13a42a485af028e0f7c20c407f81f2085c1e183770d1e01fc2564057804e015c037407f891202ba02bc0fd01f202f42f482b709920e4c20b80ed0812102c3418057015e01fc27d8133036619ec343808d066e149203fc33f00fd02be07c821707860ddc1ba868f0d0a02b621b84ae80ff03f407c85e9056e055c26483c901da0f3427484d3076a16bc2bd850108320a6403883ed047600941328680804f03f407c806f017a17a420b806b01ee080c0f880dd01b207bc0f5852b0ce219ec20281330d1613ec15b832f004e00bc26e853b022a1ecc25d818c80df01fc1e6821f099603ec03f8639015e1c2419f81a1016203e434480fd0c0a03dc36280ed042e087c0ab82b7015a01bc0eb813d0de102b607d863901fa181407b86c501ba03640f781eb065e1bd437d8025005e049c374406f81a60adc0ab85630412033c06884ff0a2601bc06b80ac81a7055c07080df01b6082427f8513036902be058807f01f618e407c80fd0c0a03dc362806b079203d4057819f032a066c37486fb0df2120c09987070a560adc1ce81ad01f618e407c868901ee1b140768429088610fc3808a7706fa0cec37140b180fe0f3410f84c9099502be03f81cf01ea02bc07d863901f21a2407e860501ee1b1403583c9043603b4104855b0a26173c06986e9005e111438080b108f1034e03f81cf01ea02bc07e860500d6120c06982b70e0d073e07b86c501f207c40f5852b02661bea07ac0f900fe1a2407b86c5042e0f0c0e981d90df2079c53b40d381f618e407c868901ee1b141e480ed0412156c28985cf035a02c4380837d067601f42b180db015902c6214843d14ee0e0425040af81fa18140ab84830e0d01fe03580fd01ee03b407c833500fe02ec0e785f9015e0ebc1d983b106760cdc19f86d30daa1b6407a81b30a5602c410080d30ac908061e480f7033e066c35286b5088606b2058c3c9043603dc2ef85d5096a113c23a8429087a02c20d9c3c90436116423b40f581ee03e40f181e90d7204cc29540af81ee01fc05d80fd0bf20cd403580ed01f2085c1e180f5015e08040ca81a103361ae436c86b509061b5c15b81330a5606cc227845d0daa0e5425a85dd09d211f40f3c43f095d06ce1e4821b08ed04ce1e4821b08b611da057c07f017603dc03580f9015e07940f181e90d5a1ae429584050dae04cc0c6c21b04220632099c0f70976116c36c83e70fd502be03f80bb01fa03dc2fc80af01a7055c06940b189421b6a057c07f017603dc05786b5066a03f42fc80ed01ea073c10e8223041213fc03984830dae148c2b2858d0baa085c1e18133095e10a422486d306fa054a057c0ed00fe02ec07a81cf043a088c19a807b015e02c20a9c07d01620dfc1778027149104ce03f80bb00d603dc07c8217043e11f436d84a3023f0fec09e821880e700c415a80b1019a01ca07ac0f70992034e24186d6815f03dc03f80bb079a087c05784c908361b5a057c07f01ee02ec19a80fd0bf2009c26a858700621b3c012807b02c6073c1e480ed01f20f342b2821d041216341118523015a0dfc1e080af0ede1b4a057c37f01fa03dc07c83cd078603ec16e837d010e1bb4069803b00d20a541498751044e047c175877506120b3203fc335043603f407b80ed01f2085c1e1821f01f619742f781e7015e1a6c25780f5087e10f433c80870d2a072c0cd807f06761c64099866b09061a5c0ab821d044614440584133805e054c21680b081eb0f0c10b80f9015e1a6c25684af083e03dc32e81e7066a0f3410f869908361a5c07a84890266072c33c844707a904ce07c80fd0bde055c19f81a1098e10a407685650b820f9c23840f581f202bc34d83c3042e12b4257841f07ea125a057c0f701f219740f3833503a202bc34c81a101f203f42f780ed079a087c20d869702ae0adc2af80f9043e0f3420d83e70d2d02be0e884c501ee03e432e81e701fa17bc19a806b0792086c07683cd043e02bc295841b08ee11e434b844f0852055c07a85db0bbe173c2b284a103360dec33c84430d2902be24c83c9077a086c10880af098211d41fa841f092902be07b80f90cba0cd403580fb08b6116433f80a5011a12ec3c8406b877a084423d8133098206cc22d845900d606f407b80fb0786085c23d84ad01fa03b407c83cd043e1b14302870b0d1218e438186fb098a) (ReplayFast.packedGroup 6 0x112c0d58344828f0fdc0a344a5850628f2251c35b05060cd2250c3270e2102f617280bd14ba15ba1c8c53509290e3e00c839085df059c1c782ee893f137c4f9449d8226137224bc4e306f1125617282ee892705fc348448d87be2362245c1b7091305fc2ae448387b62342240c93308ff0f6c49b447d84ae0044524447787be271a23ac3df115d11c609b812a88db0f7c4cd4463863e1c4222fc99f07be24d222ec2570da1116e090839685530c1c150824a853f0aa414f81c886e70de409b83730a7d116600b84dc88930e1c1b544478af216721d8c3b102c10cd619a822e888b0f7c459443989aa161c2bc85b8864b0d6c5208438858b161c2bc835b0b71058e19280cb854e092a054c16301960b1404380a90135110e1ef898c887f24bc21ec3df13290e4626e839084530a0c11443738ace08ac2d2852d06e510ee1ef892c8673007419c442d860e1c4220fc0c9012e058220cc519019107c60f885a90ae20934349441787be214a093c127045d04f6091813c85df161c2b782ee824f049c165440f802e135218cc3fd09ad08c618c8230827b1eb4151813c88170ba40aa433982360ce2204c43b040110161ee88fa88070f941fdc3dd12dd06762a9819c87e304dc1f7c1b714c10fb61ee895a87cf06dc1e0c13902590ee609a89e481d30eb40744241826a28c20f7c24103dd02b60b580ac876f0a240aa42b185620e4e0db83928483090411f87b4876b0b9c38a43b385121c4a1d8c0c90a3615421d7c1b70519088e0b48222873b0f941ee8970872f05940814375802a0dd21cac8e713aa059411e43938a8a04b21c8c5450f550e3e0db83ca871b06dc0b48a00871306dc4c4438187ca0f744a0437f826e28c21bdc1bb07710de609b8377836e04b20f7c4d503dd099600a826486eb007c408437387fe0fc408043718126280a1abc01f14690d560b281a8810705a404143538aa61732016c02d01050d3e00f830903d10cf61ad8a10867700444f385d0806f0b9409080110156095c05e84f3006d0cde1e884bb0e1a285a0fdc1fb01d10cd65288568858f0d6c2c182c6865f10ec248432986820c0a187ca590a650bbe3cd822c83bf0f8c0ef42eb8642092215ec11b0232200a13dc27b04ee0e7c2ca421384ae048410942b1803e137214cc49b090908061e982008527038407a8886851b153c0af426584a62922130c1b713e108f60db8104844b0f4c112423184c20922112c313068e0b5a111c1b702bd087613d845f0a41086625d848e8413040c102ca730a61080e1c384a883370d6c0cd42018976118a0f8c35b04e107be2c3856f059208f411641ed84be091a0f5c383071209e20f4c4d50b0e166a0f3c35b04e507960f283e307b622320f2c89303bf0f7c45b41d985360a3413b41d7862e0b5a0eac36901a6089413d41d3870607220e8c01d09a9073e1ef88aa839714b42a589fa836b0c7c16b41b386b627da0d7c16714f506b61ef8898835306e408241a1836e067e2a789fa820b04dc082848a833b06dc4fd40d182ee03420cdc1b7140103861f280e0832b058424381770962119a0c6c36d004d05660b3815383760d74500412786a2049a0a3c2a104ee04f637f827a8267007c1848a3e824f09f413c411f87ca03d61ef88a681e7038444340ed8b060b2a070c3dd111900a6079802881bb076425240db8842293206cc39f09a1034e1fc82bc81a3108c50c40cf8846143a060c1af069d02f612b822c81630dcc1db8370815f0c9c12440ad810a140c00040a58976125a03fc425063e0b6a039c2a5078d01be152827a80d70a940a0405789be04aa02ac263004500a60d0833f02b1009e1e4821b01fa03dc07680f9042e0f0c07d806b00de009c06080bf0c1e179c241865f09920adc01480550a5601fc0f484ad0966198c2ed85d706ee07442e784d309420cfc21484790cc1015601480f900de009c06080fd01ee02fc2f384830cbe0adc26480ed042e0f0c02a8057066616bc274837706ea198c32c84ad095e122421b405780de009c06080bf00aa00a407c80fd01ee179c241865f056e132403583c9043603b410b83c300ae113c25d84ad0fde198c1bb81d107f6138427682190b9e1394250842908f219841f7819d0c9206a4327405781f203dc1e4821b08ee0f9c330405581f203dc07d860f066e0cfc32d81b30cc100a607c806f004e02fc06080f7042e0f0c01481d10396198c32784af088e077a014c02700de030405f80f701f20e44295838f0cae102c32681e501f6183c1c6865b036619840d080fd0bce120c32f82b702ae03b41f3855e804f03f407b83cd043e009c2f98057090601bc20b802909f60cfc07680f701f2009c328837900aa01cc295839109d216bc07e85f30d8e0ccc07b802700de00a427d83e70d8d01ce1e6821f083603dc013805500de105c01484fb067e03e4328837901da01cc27485af0d8e13bc1f3841880e701bc01484fb01ee03e4013806b042e0f0c10f838d06aa0e3c36186bf08061b1c20380a500e612b43f7811f081d01ce25d8072814b03dc12182a10d760fb43ee407387920ef410b83c30652109c24a80ad05b100a602a80f7004e01bc07c8073014a00a41c683910d8606cc295405581ee009c1e6821f09920152052c0f7004e03e4328806f082e0f2410d833b066e0cf436086c30d7606cc295848309de)) (q (ReplayFast.packedGroup 6 0x3dc26a805309f900be05d808702d600ba174c781005e09be144878a82d7098c3c080fd01ee018c14b816b050a0a943c2416b84c608bc2b4854102d61e0c091826f0f0905ae13183e50ef9021e13180bb0f0203e407d82dd05d2021c3b5402f84c61cec004876b02d600ba120c2630e761e04001808f0e4500be1318429017600243b583c907860c143c082e900f603f407c80fb0c661334027800304fa1c8c01785aa8177098c05d800b0e7502ee131850d001a1dac05d82dd010a141429882408a2b098c07c80270ce60da43bf81bb0f211446003872281771444131800d0ed603dc07d877f02d2094c28a807d0c3602ec317451581f219cc13181b70efd1446286825301ee1acc07c867701761bda286c263001a1dac0b4877e80f703f407c80fb0bfe17b403d85e488df11bc3be44fd82d61aca275c2630eb210643c0425784c6086c10b821f04221c8c3c482570f01130e0c187b080ab00ec1e483cd00160152217c775019a1d0a1d1c11902421ea2047c3c9079a08ec0474263874610bc33387b8811f098c047442f885e086c07b821101f6130c05044df87ee1022262c4cd009d08160b28204898718d404f4237846e0b6225cc11913d112d61f087e6885f10bc07b80fb013e0284183817704a6009c1a88a5a896305943b9448f891e0632197c351065d123e0bc83f9081d06361de818c885f10bc3d242d1877a0f0c01382d508120b441b5430d86120c343f342d185a2286a237c3e50f0506160bf81850f7d11a63cf87af00ba1ec2224c3df100510be1ef87e4885b03f407b82ab00c5107e00789e70b79105e3b282e90ea1103e1de83c306d60d02204c3bd07860dbc0ba43cf82d604841e743c789ba13d40078752807303f407d8a49000209342968a7100710eae009851083ab108c0ea438594ca170a1b9c73f0e7606dc20c4371843e085c09d4253842e08440df417582ea009a128c2510e5e094c3e9434d86a206c40134341842e0844197c1bf004d0c662c289ef0b71061e0c3846e83f307e405180e6818b0d6c06242f985f208720ccc54f03310b8e171835b06ba26a2171c9af06be26920f5c1eb12da0d7c4ac41eb86ba130a0ecc1eb03b103761c2836e8103020406e42a9855215fc46442a985d20b944b441a383460cb41a1824681d301840748064843b108416c4219869a11ca0ecc341043907561fa821882670a1413841158742072204ac17f003a025207fc3f903a9037626280dc81530fdc0ec409583ea124c29c8145022a03fc1c74093812a0f7404a83e501260d3c4ad4093812a0f740db8095003e0c241f28133012628d4172897506a2232c1fc80a900de22320f4c0750e220aac03189eb075607ea09ec41710d502660a28716812b04f404a809882b711242484095812a056c0f4848b09f909ee1ef89ca82b7056c25a84b904f606dc2588a2b002e136c4fc816102ee10641a884b512c6108c20785b709760aa4100848f12be11a424c82e3085d056e18c827b111211ec25884bb05561034123841302b6289a18cc4b904f62224216809284f70f7c0f4c48b12b5026609e8099012b06dc04a40998916252a04ac35b012a07a426b841f09b502561ad80950192145c2a6858102c202642cd4095812a0dc20fbc4e306ed04f609e848b03ee09ec18c830b030602740f2431984f6224c20781b70b0e0f1c17280a911a109ee091814683ef122c09e894f07b625520f9c3df13b905661ef89bc827b056413d831907a204f41e981f28153005c26d89f90a1a0b7406b80a883e70a8425d8a170826056c0a6820d03ee07cc3e4832f04010c662458951047a0de40b28545118a13ac26e42a98976005c26d89f907a60f4420c816106a205dc204848e84f705641e882c3063209ec24582a9112a005c26b89e106f225ea18cc51506ba06ec26f848b118a253c4a884eb06320dca0acc79302b1144e1bc895089d70044177c00510350aa6154809386ba28dc0498a3482b3144c0ac82ef091625fc0db835d09be13ac4678005104902a620c85470152057a288c9e7143d0bbe17182ee8973122c4b14159811214540ac85108927007424941278b0e15bc09343c785420b2c1a883c68547112c26a427b854609ec25c452386821192290c96f0512215a28fc3dd12e9145624589568a270fdc34e435388ae114c1a981608a23245c245895283df0b940f7450f87b622aa1a9c353090d140e1a88a068a030f6c4b5409381260dea27fc3db12b513f61ed896089f705940ae8553092911de23b895889e70f7c43744ef81ae0322276c9d507be259a244c01d0911122e00e848a89d700442b084db146a107e28b89f9083d13a61ac843889cb0a1409a89f089c306e42ae43118b1e0c420acc2e302b1137e0b282e502a50f2e1e5849489a30f7c49044cb821e0582264c1b9093d063610883c3042e070c0c644c386b6258a083c101020e04aa102c205072d12e6151824a813b005c06b809d09b5127609b8379036e151424e8730896b0d740dd8419802e035c20c84da84d70a0c25a829704d615c42ba8567140a08ac3cb82cc896b091c125824d060e15ac115409d8a1a0272203c467080e092a241c483119512ce0e1802689630fd44b140e38972038c27585de895f0d7c13844ad87c6275a22ec3e3125d11362138a1a889703240498160868b004422e41ab889a) (ReplayFast.packedGroup 6 0x81a027c42705a5010e01e842f00721d72020c0310792098c1de803d06620f0c16a403d8046001c10d821f0252015410b8211037e009c005800d04c600c40c783c9077a013c020832d01b20da402f824300c205e401e842d0086053408b8469028a1b7a030c023079a0f0c1e88a1480bf015410b8211037e009c1de8263079200c410d818f0046001c10f8129009e0104196836901b2091c11982d080ab084401883bd079a087c260840909be0a8420d840c808700bc0c284c28083010c020802e809f0e8c397811b0e49010e01780f701f61892020c041012e024430c4041805e03dc07d8629011a1a8a01ec21b043e04a410b816f01f203ec39387bb0f7a0f3c3b8403184c6086c108818b004600c41e483d708f2085c10084b30062008c1e4821b07ae11e41e982630422062c23283bd078608041b6831f03fd00c6018803d084a00fe1fb83d4807b28ac0c6403194561022011c03d007e0f0c1e68023052a000c00480430246010413e8a49049a07d428584d709f20554017804f00aa1d4406b824700c20a5c018805e80ab093401f8123007a00bc055806101ae015420b4061849a00bc38d809a80ab0b7401f8123004601b410e8275048d013e011827d007e00f41e683c3052a00240018043024601040aa82dd03ea142c01787210e3e102c17280d700721ccc396807d0842026c18382d68087008c01e83cd07860a540018054808304c4017403f87860f341488022807b00fc01780430e8200f43ac8023009e000c394801102820a5c3e2827d0081013e01e8759009e01841fc806e80c305d4027c03d0eb2008c07e80f7023900f601e87c700a2013c0178017004609f44fb87c4809f13ac0d8808706d2009a021c3c3079a191c011404193ea09b201ec03d0586103a01ec041007a009c0d884ea808300f401381b1058600bc13183c9077a03dc07d81230f860cac18486450daa023450187b6807b008c13a803d02821d6201ec02304ea00bc00b8a35060e0c2412587c2804713340114039805e005c26d85190081008e01180390e821edc07e80f701f2085c1088135037e06dc2fe83ba807303f407c84c4804700bc10b821f004600ec01c80d7027600f201fc351068100e601c804f01a600fc3a4875e807f013c01c83f904ee0a84027802f007e0c243a4875c807f013c01c83f904f20d44011802f01fa03dc1ab875d059a16044f08061028604aa011c04f00460494131834106a20dca011c04f00720fe4001827707920f3413380230542094201ec03d007d010606b80c3069a01ea01ec0fd01ee03e40208655007a17da020c0fd01ee03e402180410bcd013e034804f099a019c26a857901ee03e40478285026604d4110408f81f203ec3f083b70dd60ee2033c4cd01f2019c3bb87e1019a0a2409c866e80cf13542bc821704220cbc099404f80d203f407c808f099a013c3a280fd01f2013c10b8211027e1cdc1978066827f00bc10b8211065e1062047c0fd01f206dc266804f0e7d01a607e80f9099a013c0478069144a06c407b80f9050a04d41dd408f81fa03e4266804f005e03ec3a28135007e022c047406981fa03e4266804f005e007439e8285026a01a2098c011002e1c7a092c7490e6d02ee1af8418811f023c2f0406781fa03dc26a8a0f0af2050c139829700cd00fe07e80f701f21aa4325803f0be101a601780f701f604b431686a900d21512047c0f901f6184401f862c810f06f43e6407b802e035c52f405584a20152034c08b09b9014e09a82ae8073085c10881c1081200e402981b701fa03e40348741009e04c41568009096101a60138351005e01a43a780030e6a023c3ed841902461da2034c02f004e03f407c807b0262013c034812f0286021c2a885bb02fe1cf2043c351005e03f407b851b09de049439b4069805e009c1a8806880f700bc01383510b8601a62a285430a3627e403d4053805e03f407c87c10e7e013c0018131070a1c9a01cc409042e08440e0802706a200bc01c87c1037a10643ab81230f72007c26e8545026a170a01cc1b700a601a401c407b88961372034c03b06e1014e20481b7004e0d4401d8217043e04fc0298135005e10643b1812305621f5a029c28902721bba01cc02f01ee03ec3e581390e621a9c046862a805f00bc1318785007209f407e80f9099a013c39d82870f1500be034826300a61cec01c827d0436085c108877f005e0034069876b038605b406681650a2900be131802f0f1a123c034c26300a61cec01c826f0f01014e01c827d04c603f407c803b0006013c0058723026209043c18123078e14cc2de87868073098c029878507ee098c043873b00a61e141e683c301761d4c0b5878100f601a4391803900361e0c150829504ed01ee131808700f505ae13180870e7604d413180bb0ea6098c043873b00d21442095c135025502ee13180530f0a048c237408784c6014c3c2803b00161e04001872304821e0c0918753001e095c524405384c600bc3c680fd01f209a42668053010e013c1fa83cd078605e41484087810e098c3bf8253004e0d44130408784c601ee09a873a80a709a4204402f805e10a410d821702dd00be05d802f04c60ba2017c263005e1d4c04380bb0f02014c11780050ade1e9c3914053810e098c05d8781045e15bc131876b010e10a41e483c301760c1403d802f0ea6)))) (q (q (ReplayFast.packedGroup 6 0x3d401881e4859f033c1f28101088611340cb82ce83270d242304031832600c2067c01905a501fe092831305a900f65158323085600f4067403180fe0c7c118803105ad0b6e1f1892685ab0c6c043414f884e053a168c3df10590b3e1ef82cb87c6268213dc3df1085085e164814587c609ea080c145020211d20a2c101003205140df846c82030b2410b81cf023e0b2c2228101002612744008007112d040626e85330a8a04dc1bc810102362262165c4450506128c0d982e500260b441674217803213742a282cb003205141ef821685a706dc24f42d187be001440142cf86b609ac43c42b989aa0ae20c0c165021505060c08140859b0f7c4c342c987ca018416442cb828a11c2164c44307be12744dd415987c60562163c837000a238215fc01d12110aee2138122857315e409942b7801e10e20a7c363029d0ab60c180170d210a9e2bb8272853304b4509829885430efc1b7429f802612e214ec13507550a6e5028a468413042c0d5c10d02260822085c9e902161a4206ec197089902ce17e80b301b608e41cf80dc82770bf406d814d035604ea12cc25901b50a56190828682470c8409189de852306e40cf4259863e0c6c18983d705fa06ac12c804e850f1084091866484e30bcc07e41ed86c60be2043c04f010e07b20d2c4bb019e0d240d241a7859e0ca205fc165051902860b288d080fb01f40504023884a0b64011817480d70a1c09c81010a6601ac27b89ef008e02fc13841a588c2069c23340b7817202dc0d2857284f30c9c05340fd884a03f41b282d881cb0c74072802e84ef0fdc13b82790536071a147c1b7037a26420d5c3d7084206ac1c3814c84eb04dc0354251826e094212cc25904720ae45104055884e013c02a831d05b503e6215832305ba03e40ba42078af2081a137c3df10ed09b64da83e31291099e4d983df1291098e47983df12190986442825b87be228a12bc4d111f1094e12983df0a01094e2568964838f0d940e340c381861c3a107c1bd0711030e06184c10822083c15f409983720262128c12100d5091e1ed8820848722941f18884839307244c3424187be20fa11bc93f04670f7c4d5422594d214fa110c35903720d4c0dc835907e6115433640338a8a14fc27b856d0a5a011411580330201087625383d8836b06d410e421f87be21420dac3db036903ae10680ea843b215c10dc3e310e506a60b381a8832f0c7c02041878866078c0cb8186842f06fc4cf410989ba151429984b7021204aa10ac391072d0846142830f096d082e26b84d50a82081e2b78a628397072c0e241db87a60f440ed420184b60c4c12441fd887626320eec1dd058907ee0fe801d03f507f60fe887b00261ff20fec019002e07f2073c62301ce0eb412541ff83fe26741af899283ff0d6c1ae899883fb003c40741fb802e00443ff41f984ba16a20eec01109a9064e18f819283470f6c488408f811e068a0ecc2c509c6075e1bc89428207040c3a5853283a70c1c52141c987be24aa0adc3d307a2056a0e0c17f0381056e0b184bb02b601b20e3c361009d07160b381038242040a066c4270199070e21281288383060c4a341bf836e283a014c4c7005102660bf80988317062c36e898e836b0f7c42e418f92aa0f744b9418d92020f6c47d418b82ca059c47141858622134a0b6c3a503b902460b6809082eb109416d40e987b6240203ac07501d105be03181fb00c905b608c8121119505ae412812112e1053617e821c828f0c6c17b804e81e30a0c4f6827081df126450289f907ea108c25d81d509220d440d885b3059502ce1eb82fd084208dc11c409f8166027a062c0f101de03120a0c1670d2104fe1478278810f0a9c043413b873e0dba098c1b904a904a618f812585b6048e16b824b05760e841c18347009d04761a48522822f0a3c3a4411590a60f7442b40ff851204e420040fd884a0b6416b8361062a013a07dc2f503ad03e61a8833481ef0bfc0da40d981b2247419089b881b30c7c191891280830f4c02082da819b0da416c40c383fa1302060c1810d2102b64a8892d0566254a055c165092502962e5823880df0ccc2d0806e8137108418082d6812f0e94075406f856e01ba048c8090236201a047c3a70752104a046ca55128d022e1ef89a0810f0a740274057826a015a03ec1f901d501ee09a885880e306f40db886480df055c038402f8142029c1a5802e80db108c1fa80a480d71364096402380460762034c023053d019e01180fe80c3008c0a3405f8046082a01ac023006901560118214809f008c0e440438046071a020c02304960e8415d82d7044a074a01ec4410692030423c8189014500e61ac857c8063008c1c18303063e0aec08a824a805f069405c402784ba0baa011c039007a00c4011802f042e0844005805f0fe61f643a6801f09ae145c006877b038a009c0de8502807301040358023001600e41f0800d008500e6011800b0062003401c40418082002c01140398e9a1d9c3bd80cd00710106011804f001a00bc02a801f0062010417e82dd07c21d343f880ad0ef5013e02082dd007a00c41e48263077a0cc401780f7078603ec1b5804f0fb21f443e7830b058e0d6c322808b0da9013e018802f061a007c26d8a05059212d2020c02f00620f2413183bd007a0cc4020804f00aa017c3f1834f0fcd017e1f08055807a) (q (ReplayFast.packedGroup 6 0x9f42a0856f01a625845318978808304cc2ba85790a3227e41514031850a27b4099402780b2032200bc061002e00c404c401780c2026c01880410386265c12c89cf02ce009c48e80170772002c436409b80c2010404d847b089e00c409d845d07b6001c4e481011075026e22780410062026c4cc8173036e009c12c80e7123e274410080d708e6273423586c8813700d4020c03100c201040e1899700c21172020c03100c2010404cc1c3115a0184018850e808301040308031047602640dd809b0642092414a81c3049a02744b089cf0032067a04ec09d0156257c4fd85510ada1d2c34f881d000a231a055c0190a9e27fa04ec9a7127a00640a0409b91ee006426e855113fe27ec0af80d91236059404d88bc813301040188061013a02644b181670032070c06089d2813b018415d80aa8133018448f829513a101060208099005e018401883df139901060208031038606ec00b84dd017229ba020c031038602e400b84dd0aa2018404e88d5060e0104092844d0842274205cc0610306258205bc165118d02ae01788f68143059c4674095848e209a044c1a3121901f61f181f280ab26041ed8974806f06e42dd85510a360d7c27740278642032c0134031806200bc02a403180aa00dc03e831f052a00c4044889f10fa092c0e8835f088d022600c831f01b610841ef89870416267a018c089006e01f402a831f01360a541ef888110ee05fc10280310579022603e8037063e036c04d8295084201541ef80190156082c085816511d101f603e81df00a901f602a83df006e108402a825900320f8c4ec820b136100de01b805500fa109409180f707be24a449181a9124901f601b8055020e0c841758a330196093414b8089004f0c84013820100fa003405b80eb017102261f183df13b226c41418a38806f0284212831f032e0f5401b8177080d00de02a8089012a06b41ef8036812b015404a801d07be138445c40a180aa02840f2808b08b20f7c2a881af13b502861f18054806b11341cd804101f600d2047c35f0de606ec2ba89f90b92065202ac05501ba079402a80e9011e04640508259125502861ed8947000e209c00680a10205046602a80e9011e11fc1ed897d128e059c0818007104d023e49989731282023c12c897081d3079408d805501d2109c09240e98642046400b80e88233109c10581188237015421382bb11f6005c105896e811f059c15682bb11f501560e18055023e260449b8295011e28ca02ac05501d2046c02a812907b626044a38893126e005c22c85b504b225f424d816708620fac4f441298236015414183db0502224a08fc3db00a9046e02a811987b625e2080c00f052102ce1eb80b28063109401840fb85e2051a05ec3e502b101a61c181a680ab01a4190805512ea28cc143808f852e06dc1af86f3141a28442ba851913f203244fd8059112101a602a81b711f6223405d897480ab01540b9832103860bac5198287052e26844d1821906be06f4153845108a61c1202ac899006f241c4d181bd017500be1f2802f07be0b244db8037138e109c0948144805f0f9405e83df011e00dc01781b702020434009801d0232046c213814f01f6015408f832100d2026c122825f1081047e03c82c68237001441f4119902a2484492800700061b34486884f06a2139205ec11b002604641ef808f006e06dc0808395084e047c47088eb017a277c19080db06a2139446d411f82ca08f415d89ba823704641ef808f005e06641d7816511c21284476411987be023c08c801d117e059411e89228233023c1ef81b7075e059424488be817b21240018808811f0f941ef8037133626340e182ca806f0f7c01b80f502aa023c001800910120eac09b88e8811f212400287f9075604dc438406d82ca0b94109405790c6000c4164037806e0f7c05e82c9005e04641618097003a135c2a084dd0a8a02240058863026a015c096814303620fd438882ab00da023a08cc9950232002c430403787be00dc05e801d130e03d4431800911b217144cf4037817a0b244c189950232218408f8009006e235a08cc135067102f61f2802f017a110c25080f787be241a05ec0f70179041e1ef82da81ef0f7c00580f5043502f616680f705920b94083843d0232110c08d8907109a02f40018810823702bc267824d052e08b42b4854103cd046614281350255041e10b810700060f8c1ef884300260602083c0f5036903de16680f7005e041c246811b0232110c00482110942213208dc4430012069408d8211000a1fda0d2c0051059060626a82c502b1041e07b848d03020a141ad8135026606cc0838578830300240da40f7805e0b2410b80f71209047e08f882a82ab05940d581808257055411781070add03d607a8108823f000c43041078a6a138c083410d836e13740df8551099504060d08167035503de250898a8157243405588da81eb04440868225025501b61fa84bb0b4601b204bc3e5131900be1f282cf0202109c16480f5023e00bc0e7809704b603dc0f240978026109c10583e3012e077c18f81a505ad025e04d831f117500be08f81190026009401784dd0a6609bc1cb801309ba14cc08c87a103ea13c444d82d310fa226418f834501b6225a017c42713be0c841b382d700fa00bc255820d012d03d61678449000a03d2169c3e3113903d61678101084e) (ReplayFast.packedGroup 6 0xd54441409d948a00340638875013a222c173809711120a4c04788830ffe223404e888b03ca059c0e285330a6216142cc8a2f086a03bc44a4095826e0fbc04a40c7916a0f7c4484037806e02aa04ec01701e5026e04e8061004a026a04ec01300c2009441e809d105e0316250802c818720d4006880c818300bc4df40bb9196001441040b991ea02e447a88fb011e203c09088fd036e09d205cc06111ed02de4a683dd12c902c609b8950815f005c0388958806300c411f82b8815702541ef8061132a02541ef80ab015e004c017843906b2268a057c017133502ae04a8061004a0b4203bc14900ed029e02b83f700e60a943a480a906ca030a011c3f7004501fe215807f01ca299a00cc021003222a2050c0211025027e01082be813b004c00e881680d301a40c98304804702a4011409b8032004c4024037837200dc0dc84e1021e283a04cc3e307ca270204bc061052502561ef8096811f09a4012408d87ee10941ea808d01fa0f141458276811b0bc411a8276811728ac1fa8369019a022c21b81d4811712ec21382d903aa0e2c0ed4039837a0a62011c039004500fe21083d7007d02260308024810f0a0c132408385ce020a040c189008501fe191817480eb0a6c1da405787ee02a40118271038d00e60e382f501f900b601c802d00e200bc02b801307be13a44ee405784d2009413d403987c600b603a805712e600b4038803900fe224a01cc07500ae00b40388711060e02044be8a4513020d640dc8a6b007216041fe8978810325cc0db81ca80ff0adc081835902ce2604522897c80af015c03883db044225d203ec13504a9015e1ed802d00e20fd402b819d0589015e0bc8970805b00b4017807107c601fc0aa8057002613a4017807c80af09a401288471016015c00487fa80ff00b41f1802f00e209a40128833136a004c274402d80ea00b404681b5026a0a140198376805b01d404680710012120c0b282e5042a1254284802d09a901d613480250129016e02d80ae80e301c400b81b700ea1274276407592ce09444b2407184d2009400b8241103d016e51d84ce80b304d4096405786b20a140188797007100960038024804f27841bc895c804b009c012843e804f009c0db810d006f044c0888716804f0094013893d036e001446380b70795009e00b8477004b001c0138037082a093402c81c900060d6c0128031043e015a02cc059006f00dc0138711060e016c00180930e220c1c03a859b0b0215041ad81330b0e154c0178a3500e2044c0b040758e220c1c2cd85810a820d6c099884b094206d202dc59b0b02278402881d7005e290c2cd85870aa616042e3835b04ce083c51b848706f627fc0bd817f0732038a01bc017046e000c02d80370006005c279405b802e215401bc285026a29641c94035802e24fc00b8232804f005c0138035006e07fc02c85a9058a093426a80f1126a00640d64059802e24c400b846c806f00d40138059006e016c0dd85a9058a09342a9816106b6147406480d502ee09e404980f109aa044c47e405b81260b1426a805b00320f7c45c405b9206133c0028297064a234a01bc027006a016402d81e50376024c1ad823b0b520b14126851d0aa6135406280c9006e058202dc02700fa015202cc05900b60d7c0dd8075099e02bc1938297049a129413980310ae215d42b3851913f2172411680c7145a27ec040848480eb06ec00b80751116122443f4075802e02ec12b405b802e22c4067896c80b3005c129404f8b520934018403782ee035406f805b0b2e1b9c51c830708ae0b8416f827f014e1e3c0c24035802e009c05882e3039200d401b8261058a14742a98267037628b427789fb02ca098c2678005064e0a5c46e841d011d00de1218035058a14742a9803704da06ec51680c902c2059406a8177013e237a01bc0e7032202240e080d70d7100d600b89af1142261449f801907c626b401a890b099e0a5c508403582fe00da013c059005e00d41ad8027002e013c4418a2b02b606c420c88f1064e129449a404f80b200d401780270462005c0498a2b02c6021c0ad83bf043a07540b6804f064e001413c84a502ee13ec466404f94560cdc02788fc80b300bc01a8027125600bc442835b0462005c5158163010e056c10e81b103aa05b420c88f3099e09e414b81770b4e079a027c29703a6129201ac0270462005c0178a2b02c6056c04381b1043a07541a880351116106447c8327094a259a013c04f06b600bc0f282c50a3a138c26a8481036e009c097404f802e00bc4b58017149d00d6017893e802f00d41908711002d00d600b8463006901060b280a0806b00d4240808b006a0f8c2404035806a041c2458035806a01040c88173031a005c20a821900ea06dc030818305f613fc37e854d0b8e06dc1ed84510d5625d2020c0350082122c083404184b2005c0c681b700c2013c4a38973130225844bc835f0506010423e8058809f06dc03082fb0aa227bc1ed8a5712ea256c4b78283095d00d601a802f031a005c027807592fa25cc0db80530396016642e81e9104d013e03083f50556060c1ed897112b606dc02e859f05f6050c2a8841309ea12f4410805300ea21c201ac02f002e00d421381ed00fe0aac1fa84150e220c6c189804f058210440a181b7031a01640c1871680b31084413894712e6004423e856109aa))) (q (q (ReplayFast.packedGroup 6 0x8ec00088211196002c0f780070701000600080ab000a00bc004811302221f7c04d4009800204340554001800200340028061004e013c03840018002002442840018012000c00680050476215404980dd002e00040308027004a036200bc061018a009a006c005002e003403d8034802f0034002801700c20094418829d0012219a00bc00504d20094004800d00f200dc01780c3053a21a2002c005002e0f940178137006e270a002c017005e0f941d580050129005e00b800d0702006400b803b07ba01e429082650175006600b83dd0012215a00bc0170012214a00bc1fd036e003449d8059026a00ec06b803305dd0046274800f8476003c008800109420372005c0b70007000c00b82930016006409b838e8033000c005802f002e006400d89c311521324055401b87ca002e005801b002e01f400b895103fa04dc00e835502fa0c8c06880548037002c00b892d003a231400d8301085601f200dc017015a002e1fd80030002006c1ee83f11265000e00180170016007c09e400b81ea002a00fc3e50017007c005803f0112000c02d8021004e036c039835100710086001805b001600fc04482af10a201ac4998121000e2062005c0030016000c00b8115036e014409c83c114c2151429f84f70ada169400b80c902720a2411587a307fe00ac1f4806e803f005c063400b9256214400f809e8007002c0218023007a009c0108003008a25e44138087128d01161f08043804600f40138021002e2544496895500ba04dc02a81310012034a01ec021002e02f2011c00900ce029c010801700460f940c5828f020a0262011c07306ca0a943a4804902de02a40e3831700ee01940a58067014e05c40258361095201340b981e1008602d405181770042018c06a811704fa0d44134800301b606f41d880c1013d0086010802300ae05c40108073011605cc212836100ae008c04680a901fa01a425f81c7023a080c1b282a50e92013403b8049009605bc0f080808043000c0048021007a01fa010c017003a014c05084dd0a6602ac49a88c106fe022200fc3e1004200740558045003e23c2022c047008a00740558055084e0edc10582dd019a025a023c01d08bd008602380210211011e02280db008a0154213828501f225e449b820709c60f9a022c2c3037a100c09c82890782151429f84f70ada1694022804713c60ecc115822f01fe0ffc15a837d049e126c0ab82ed09ce162a04ac81b006e20e203ec0bd0165014e02b8094803b02e407180b900a6007402d82b0803b000c03e801d00ce015402980bf000204040448057019d02fe00e80b900a6007c03380a701cd01f605c8053003e01f400e40b186aa208a03ec06700aa06e400480bf100d014e05c801700a601f400880e880fb005c00e806700aa06e40588a6080a7005c4298053002e214c09a83ee80a7005c00e82690172004406d881b000a06e4069807c803b005c06f801d01ca214c04a80530111039600e80df002e0394074c0031035039e0d0808881cb02e400e84f50a8a037c00b8512803b02e400e817f01be13742a885bb035e00bc00b80951389037e1f2809501120f74159896e81b7009c0338054817302e420283e50173005c05c802f006e246204fc01703f9025604a842101b6009c07380e501be027c49a40e5884203941fd40e7802e24b44a880e5892e081a06dc01707ca03940718914813f007c1054095807e005c04a88f3127624ac15881371285025601f8017013e0254071890e81b30d6c0f882b7050a1fd2060c3e10182251a06bc85305122542060c265104d02ce4fe818e80ab0364018c0d7006201540598031018225b2018c94912da147c01889568183009c161800b10be04d40f58975082a097441480db0b7900c649c8093120600c406040e5893a02aa071c48b0155033e1f280ce8167018406b40558002001c006882911a61d2c299897508b624e2018c05510be0d6c059803112ad02ce02a885f009f0d6c0274055844e0d6c161800911a602cc19280ed052e038c4ab84cf00a9038e00a80031051017e02f88cc81c300b40604013939a004c0dd80be81bf03dc47840dd817223c206dc3190a6501ee03d894281830184013407b8192018403d8026816725b4172894880e3005c0388930814b029400b84a1099e24c40008297001e0cf2052c0a503ba23c2052c017126101ee03d892a80bf005c464826b002e0d6c464403f814a00fc06d80c108f6108417e80b300be0b62050c0a106ea24b2052c0db05fa0f5c11c8343029a0e7c01f80c108f60f5c17e8017029a0a8405240c18182291406cc01701af147c4ab40d3918a059449640c1802e0f941ef80c0819f0f741f089728197018405740c9870224ea063c3fb12a102760af818702b901ee09b807a811325dc1ce8953002e01844b48027011202744a280c703f22092063c39d12a625dc09b89710676107c47f800107b612844be409d802e0aa411440898112002442d408992ee0e744a9808900c2009c0b5806a80f707dc162405b826e01ea013c95b00b620741ee894b004e23dc19d895c804f256c497805b07b62584250802680b7009402d4027903a0004007802709ad025e4ad801707ba252a02dc3ed1295000604e8885111e025c4448283111a038444380250ffe17642b381e50002016c0fd409d911e027444a800d10ea) (ReplayFast.packedGroup 4 0xc017808f07be0004003884511de059414f4007806e000e00180010012009c003805f0006001c0058009004a009c0068229104601b44b74007801a002c00380010012009c46181650335003600580070002000c004802703b20b9402f400b8196000a004c0610007000c0028001118a2534003893b05ca002402a80d302a50026002800101a6000c00281b7000223144a6800712760b940cd815f004e154c1fc8126800f000c0028001000e022400588c5129a05a41738009004e00341a88153044600c42a883f90a0e021409f8852801b000c002800b129a001c0448001118a0b9c1c640098006001c002800b00020224462816900122532005c00100c2009c01280af000e0104044802d089e002c4f289e909ba136c348828d039a02440a885b50a0a078c173843301060fac014400b80c2009c0168001004a02bc00380410112003c403800985ce066a003c0030002002400288c5000e201c4648061148a009c02a8011005900260018009000a002c1aa8950801703840308007015e02c40308011004d00265228030800b00241ee83e50002232c0f78381126600140448a4500aa0d544b7400587ca0f74002801500120004465893309b6141426e855109aa16dc1f0807505ce05a4041809d067e10ca004c3e50476002a002c3e507ba)) (q (ReplayFast.packedGroup 1 0x140128481014a2062003c061000b00140fe8001800a000400183df000e23840b282090005001e003806100060f7c00088e5004a00bc009883a800f) (ReplayFast.packedGroup 0 0x202ac0018007004e)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15739 : (runProg 6 (evenMask 217) (s15739,get4 s15739 0) p15739).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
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
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1373 := (m.upC 26 0 [24, 30, 58] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1476 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2333 := (m.upC 44 1 [46, 40, 60] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2343 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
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
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2436 := (m.upC 46 1 [47, 38, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2457 := (m.upC 47 0 [46, 43] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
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
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3004 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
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
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [44, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5902 := (m.poolC false [18] [15, 63] 0 1 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 57] [15] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6106 := (m.poolC false [6, 10] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 57] [15] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6190 := (m.poolC false [9, 24] [15] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6262 := (m.poolC false [10, 36] [15] 1 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6287 := (m.poolC false [10, 58] [63] 0 0 (by decide))
  have Z6290 := (m.poolC false [10, 60] [15] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6420 := (m.poolC false [18, 36] [63] 0 1 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6427 := (m.poolC false [18, 51] [63] 0 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 53] [15] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 57] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6702 := (m.poolC false [57, 58] [15] 1 0 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 53] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [9, 18, 57] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 34] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 36] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 51] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 34, 57] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [10, 51, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 51, 58] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  intro h9 h13 h18 h21 h50 h51 h57 h66 h67 h77 h82 h83 h85 h89 h116 h118 h119
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u13 := posOk (f:=f) (i:=13) ((cell (p:=z) (x:=12) (s:=0) (by decide) (by decide)).mpr h13)
  have u18 := posOk (f:=f) (i:=18) ((cell (p:=z) (x:=17) (s:=0) (by decide) (by decide)).mpr h18)
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := posOk (f:=f) (i:=66) ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mpr h66)
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u1 := Z1
  have u65 := Z2
  have u69 := (R u66 (R u65 Z20 65) 66)
  have u73 := (R u66 (R u65 Z21 65) 66)
  have u81 := (R u66 (R u65 Z22 65) 66)
  have u97 := (R u66 (R u65 Z23 65) 66)
  have u2 := (R u66 Z35 66)
  have u5 := (R u21 (R u13 (R u1 Z211 1) 13) 21)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s15739 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R Z6737 u89 89),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R (R u1 Z18 1) u2 2) u5 5) u9 9) u17 17) u33 33)⟩,(R u32 Z1628 32),(R (R Z2759 u50 50) u53 53),Z4839⟩,⟨⟨Z478,(R Z7062 u116 116),Z478,Z478⟩,Z1927,Z3115,Z5138⟩,⟨⟨(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R Z7330 u83 83),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z906 u2 2) u17 17) 18) u50 50)⟩,Z2172,Z3399,Z5733⟩,⟨⟨Z1375,(R Z7632 u83 83),Z1375,Z1375⟩,(R u48 Z2364 48),Z3701,Z6254⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6812 u83 83) u116 116),(R u1 Z104 1),(R u1 Z104 1)⟩,(R u96 Z1656 96),(R u113 Z2927 113),Z4932⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7130,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,(R u119 Z2015 119),Z3181,Z5198⟩,⟨⟨(R u18 Z1005 18),(R Z7377 u116 116),(R u18 Z1005 18),(R u18 Z1005 18)⟩,Z2230,Z3452,Z5962⟩,⟨⟨(R u32 Z1432 32),(R (R Z7721 u89 89) u116 116),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u112 Z2429 112),Z3763,(R Z6420 u83 83)⟩⟩,⟨⟨⟨Z263,(R Z6871 u116 116),Z263,Z263⟩,(R u51 Z1785 51),Z2986,Z5019⟩,⟨⟨(R u13 Z634 13),(R (R Z7216 u83 83) u89 89),(R u13 Z634 13),(R u13 Z634 13)⟩,(R u112 Z2073 112),Z3260,Z5261⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z7591 u83 83) u116 116),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,(R u112 Z2269 112),Z3521,Z6062⟩,⟨⟨(R (R Z1514 u85 85) u89 89),(R Z7789 u118 118),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u112 Z2479 112),Z3864,(R Z6530 u89 89)⟩⟩,⟨⟨⟨(R (R Z347 u67 67) u69 69),(R Z6984 u89 89),(R (R Z347 u67 67) u69 69),(R (R Z347 u67 67) u69 69)⟩,Z1853,(R Z3046 u115 115),Z5070⟩,⟨⟨(R u13 Z740 13),(R Z7259 u116 116),(R u13 Z740 13),(R u13 Z740 13)⟩,Z2141,Z3327,Z5342⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z7610 u83 83),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,Z2326,Z3618,(R Z6146 u116 116)⟩,⟨Z1570,(R u51 (R u49 Z2589 49) 51),Z4736,(R Z6610 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z66 65) 66),(R Z6758 u116 116),(R u66 (R u65 Z66 65) 66),(R u66 (R u65 Z66 65) 66)⟩,(R u32 Z1642 32),(R u119 Z2828 119),Z4862⟩,⟨⟨Z512,(R Z7099 u83 83),Z512,Z512⟩,Z1943,Z3133,Z5143⟩,⟨⟨(R u51 Z943 51),Z7353,(R u51 Z943 51),(R u51 Z943 51)⟩,Z2204,Z3420,Z5744⟩,⟨⟨Z1396,(R Z7696 u89 89),Z1396,Z1396⟩,(R u112 Z2385 112),Z3708,(R Z6272 u116 116)⟩⟩,⟨⟨⟨Z147,(R Z6817 u83 83),Z147,Z147⟩,(R (R Z1733 u33 33) u50 50),Z2946,Z4946⟩,⟨⟨Z565,(R Z7140 u118 118),Z565,Z565⟩,Z2021,(R Z3205 u118 118),Z5213⟩,⟨⟨(R (R Z1041 u82 82) u116 116),(R Z7387 u116 116),(R (R Z1041 u82 82) u116 116),(R (R Z1041 u82 82) u116 116)⟩,Z2236,Z3463,Z5990⟩,⟨⟨(R u96 Z1450 96),Z7747,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u112 Z2433 112),Z3823,(R (R Z6426 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u66 Z286 66),(R Z6911 u116 116),(R u66 Z286 66),(R u66 Z286 66)⟩,(R (R (R Z1815 u67 67) u97 97) u115 115),Z2991,Z5057⟩,⟨⟨(R u13 (R (R Z644 u5 5) u9 9) 13),(R Z7220 u83 83),(R u13 (R (R Z644 u5 5) u9 9) 13),(R u13 (R (R Z644 u5 5) u9 9) 13)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),(R u48 (R u32 Z3284 32) 48),Z5265⟩,⟨⟨(R u119 Z1184 119),(R Z7596 u83 83),(R u119 Z1184 119),(R u119 Z1184 119)⟩,(R u112 Z2280 112),Z3542,(R Z6080 u116 116)⟩,⟨⟨(R (R (R Z1518 u77 77) u85 85) u89 89),(R Z7805 u116 116),(R (R (R Z1518 u77 77) u85 85) u89 89),(R (R (R Z1518 u77 77) u85 85) u89 89)⟩,(R u112 Z2483 112),Z3870,(R Z6548 u116 116)⟩⟩,⟨⟨⟨Z354,Z7000,Z354,Z354⟩,Z1871,Z3052,Z5078⟩,⟨⟨(R Z773 u77 77),(R (R Z7278 u116 116) u118 118),(R Z773 u77 77),(R Z773 u77 77)⟩,Z2156,Z3337,Z5368⟩,⟨⟨Z1317,(R Z7615 u83 83),Z1317,Z1317⟩,Z2338,Z3635,Z6166⟩,⟨(R u32 Z1576 32),(R u51 Z2634 51),Z4757,(R (R Z6656 u116 116) u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z6768 u89 89),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u96 Z1646 96),(R u119 (R Z2836 u115 115) 119),Z4906⟩,⟨⟨Z522,(R Z7104 u83 83),Z522,Z522⟩,(R Z1971 u118 118),Z3153,Z5147⟩,⟨⟨(R u51 Z955 51),Z7360,(R u51 Z955 51),(R u51 Z955 51)⟩,Z2214,Z3434,Z5864⟩,⟨⟨(R (R Z1410 u83 83) u89 89),(R Z7704 u89 89),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u48 Z2404 48),Z3719,Z6290⟩⟩,⟨⟨⟨Z159,Z6840,Z159,Z159⟩,Z1749,(R (R Z2968 u50 50) u57 57),Z4981⟩,⟨⟨Z591,Z7157,Z591,Z591⟩,(R u48 Z2039 48),Z3211,Z5237⟩,⟨⟨Z1095,(R (R Z7581 u83 83) u89 89),Z1095,Z1095⟩,Z2240,Z3493,(R Z6008 u116 116)⟩,⟨⟨Z1466,(R Z7757 u116 116),Z1466,Z1466⟩,(R u48 Z2461 48),Z3832,(R Z6442 u83 83)⟩⟩,⟨⟨⟨Z300,(R (R Z6960 u83 83) u89 89),Z300,Z300⟩,Z1821,(R u51 Z3004 51),Z5062⟩,⟨⟨(R u13 Z680 13),(R Z7225 u83 83),(R u13 Z680 13),(R u13 Z680 13)⟩,Z2121,(R u112 (R u96 Z3310 96) 112),Z5280⟩,⟨⟨(R u32 Z1212 32),(R (R Z7600 u83 83) u118 118),(R u32 Z1212 32),(R u32 Z1212 32)⟩,Z2295,Z3560,Z6102⟩,⟨⟨(R u32 Z1523 32),Z7816,(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R u113 Z2507 113),Z3875,Z6574⟩⟩,⟨⟨⟨Z378,(R (R Z7022 u116 116) u118 118),Z378,Z378⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3078,Z5104⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7321 u83 83) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,Z2164,Z3352,Z5459⟩,⟨⟨(R (R Z1357 u82 82) u89 89),(R (R Z7620 u83 83) u116 116),(R (R Z1357 u82 82) u89 89),(R (R Z1357 u82 82) u89 89)⟩,(R Z2346 u77 77),Z3661,(R Z6190 u89 89)⟩,⟨(R u32 Z1582 32),Z2647,Z4769,Z6702⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R (R Z6807 u83 83) u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,(R u96 Z1651 96),(R Z2865 u55 55),Z4921⟩,⟨⟨Z532,(R (R Z7122 u89 89) u116 116),Z532,Z532⟩,(R Z2002 u55 55),Z3158,Z5184⟩,⟨⟨(R u18 Z992 18),Z7369,(R u18 Z992 18),(R u18 Z992 18)⟩,Z2223,Z3446,Z5887⟩,⟨⟨(R u32 Z1424 32),(R Z7711 u89 89),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u48 Z2409 48),Z3759,(R Z6414 u83 83)⟩⟩,⟨⟨⟨(R Z192 u67 67),Z6855,(R Z192 u67 67),(R Z192 u67 67)⟩,(R Z1759 u97 97),Z2979,Z5007⟩,⟨⟨Z617,(R Z7162 u116 116),Z617,Z617⟩,(R u112 Z2058 112),(R Z3236 u55 55),Z5253⟩,⟨⟨(R u21 Z1105 21),(R (R Z7587 u83 83) u89 89),(R u21 Z1105 21),(R u21 Z1105 21)⟩,(R u48 Z2253 48),Z3500,Z6034⟩,⟨⟨(R u21 Z1484 21),Z7774,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R u112 Z2473 112),Z3854,(R Z6498 u89 89)⟩⟩,⟨⟨⟨Z317,(R (R Z6966 u83 83) u118 118),Z317,Z317⟩,Z1845,Z3031,Z5066⟩,⟨⟨(R u13 Z736 13),(R (R Z7242 u89 89) u116 116),(R u13 Z736 13),(R u13 Z736 13)⟩,(R (R Z2134 u73 73) u97 97),Z3322,Z5304⟩,⟨⟨(R u96 Z1232 96),(R Z7605 u83 83),(R u96 Z1232 96),(R u96 Z1232 96)⟩,Z2312,Z3614,Z6130⟩,⟨⟨(R u32 Z1535 32),(R (R Z7835 u116 116) u118 118),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R (R (R Z2574 u82 82) u116 116) u118 118),Z3881,Z6594⟩⟩,⟨⟨⟨Z459,(R Z7048 u118 118),Z459,Z459⟩,(R (R Z1922 u69 69) u97 97),(R Z3104 u116 116),Z5122⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z7325 u83 83),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,Z2168,Z3385,Z5603⟩,⟨⟨Z1364,(R (R Z7625 u83 83) u118 118),Z1364,Z1364⟩,(R u48 Z2352 48),Z3670,Z6206⟩,⟨(R u96 Z1604 96),(R u113 Z2724 113),Z4779,(R Z6725 u116 116)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z62 65) 66),(R Z6742 u116 116),(R u66 (R u65 Z62 65) 66),(R u66 (R u65 Z62 65) 66)⟩,(R u32 Z1629 32),(R u119 Z2821 119),Z4849⟩,⟨⟨(R (R Z483 u2 2) u9 9),(R (R Z7096 u83 83) u89 89),(R (R Z483 u2 2) u9 9),(R (R Z483 u2 2) u9 9)⟩,Z1930,Z3121,Z5140⟩,⟨⟨(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R Z7331 u83 83),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z907 u2 2) u17 17) 18) u50 50)⟩,Z2184,Z3412,Z5738⟩,⟨⟨Z1376,(R Z7689 u89 89),Z1376,Z1376⟩,(R u112 Z2375 112),Z3703,Z6258⟩⟩,⟨⟨⟨Z113,(R (R Z6813 u83 83) u118 118),Z113,Z113⟩,(R u96 Z1657 96),(R u113 Z2930 113),Z4939⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7131 u116 116),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,Z2016,Z3182,Z5202⟩,⟨⟨Z1014,(R (R Z7383 u116 116) u118 118),Z1014,Z1014⟩,Z2231,Z3456,Z5966⟩,⟨⟨(R u96 Z1444 96),(R (R Z7722 u89 89) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u112 Z2430 112),Z3764,(R Z6421 u83 83)⟩⟩,⟨⟨⟨Z267,(R Z6872 u116 116),Z267,Z267⟩,Z1796,Z2988,Z5020⟩,⟨⟨(R u13 (R (R Z639 u5 5) u9 9) 13),(R Z7217 u83 83),(R u13 (R (R Z639 u5 5) u9 9) 13),(R u13 (R (R Z639 u5 5) u9 9) 13)⟩,Z2083,(R u48 (R u32 Z3274 32) 48),Z5262⟩,⟨⟨Z1148,(R (R Z7592 u83 83) u118 118),Z1148,Z1148⟩,(R u112 Z2273 112),Z3522,Z6066⟩,⟨⟨(R (R Z1515 u77 77) u89 89),(R Z7790 u118 118),(R (R Z1515 u77 77) u89 89),(R (R Z1515 u77 77) u89 89)⟩,(R u112 Z2480 112),Z3866,Z6534⟩⟩,⟨⟨⟨(R (R Z348 u67 67) u69 69),(R (R Z6986 u89 89) u116 116),(R (R Z348 u67 67) u69 69),(R (R Z348 u67 67) u69 69)⟩,Z1866,(R Z3047 u115 115),Z5071⟩,⟨⟨Z749,Z7262,Z749,Z749⟩,Z2144,Z3328,Z5345⟩,⟨⟨Z1307,(R Z7611 u83 83),Z1307,Z1307⟩,Z2327,Z3619,(R Z6150 u118 118)⟩,⟨(R u32 Z1573 32),(R u51 (R u49 Z2590 49) 51),Z4741,Z6622⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z68 65) 66),Z6762,(R u66 (R u65 Z68 65) 66),(R u66 (R u65 Z68 65) 66)⟩,(R u96 Z1643 96),(R u119 Z2833 119),Z4863⟩,⟨⟨Z517,(R Z7100 u83 83),Z517,Z517⟩,Z1951,Z3141,Z5144⟩,⟨⟨(R u51 Z945 51),Z7355,(R u51 Z945 51),(R u51 Z945 51)⟩,Z2205,Z3424,Z5745⟩,⟨⟨(R (R Z1407 u83 83) u89 89),(R Z7697 u89 89),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 Z2386 112),Z3712,(R Z6274 u118 118)⟩⟩,⟨⟨⟨Z148,(R Z6831 u89 89),Z148,Z148⟩,(R (R (R Z1735 u2 2) u33 33) u50 50),Z2959,Z4955⟩,⟨⟨Z567,(R Z7146 u116 116),Z567,Z567⟩,(R u119 Z2022 119),Z3207,Z5217⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z7578 u83 83) u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,Z2237,Z3467,Z5994⟩,⟨⟨(R u96 Z1452 96),(R Z7748 u116 116),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2434 112),Z3829,(R (R Z6427 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u66 Z291 66),(R Z6919 u83 83),(R u66 Z291 66),(R u66 Z291 66)⟩,(R (R (R Z1817 u67 67) u97 97) u115 115),Z2993,Z5058⟩,⟨⟨Z671,(R (R Z7221 u83 83) u116 116),Z671,Z671⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),(R u112 (R u96 Z3300 96) 112),Z5266⟩,⟨⟨(R u119 Z1194 119),(R Z7597 u83 83),(R u119 Z1194 119),(R u119 Z1194 119)⟩,(R u112 Z2281 112),Z3553,(R Z6084 u118 118)⟩,⟨⟨(R u32 Z1520 32),(R Z7806 u116 116),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u112 Z2484 112),Z3871,(R Z6550 u118 118)⟩⟩,⟨⟨⟨Z372,(R Z7003 u116 116),Z372,Z372⟩,(R (R Z1892 u33 33) u53 53),Z3054,Z5083⟩,⟨⟨(R Z774 u77 77),(R Z7280 u116 116),(R Z774 u77 77),(R Z774 u77 77)⟩,Z2158,Z3339,Z5375⟩,⟨⟨(R u18 Z1327 18),(R Z7616 u83 83),(R u18 Z1327 18),(R u18 Z1327 18)⟩,(R Z2343 u77 77),Z3637,Z6170⟩,⟨(R u32 Z1578 32),(R u51 Z2637 51),Z4758,(R Z6670 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z6770,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u96 Z1647 96),(R u119 (R Z2839 u115 115) 119),Z4910⟩,⟨⟨Z529,(R Z7105 u83 83),Z529,Z529⟩,(R Z1974 u118 118),Z3155,Z5160⟩,⟨⟨(R u51 Z956 51),Z7362,(R u51 Z956 51),(R u51 Z956 51)⟩,Z2217,Z3437,Z5866⟩,⟨⟨(R (R Z1412 u83 83) u89 89),(R Z7705 u89 89),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 Z2405 48),Z3724,(R (R Z6406 u83 83) u89 89)⟩⟩,⟨⟨⟨Z160,Z6846,Z160,Z160⟩,(R u66 Z1754 66),(R (R Z2970 u50 50) u57 57),Z4984⟩,⟨⟨Z593,(R (R Z7158 u116 116) u118 118),Z593,Z593⟩,(R u48 Z2047 48),(R Z3233 u55 55),Z5240⟩,⟨⟨(R u21 Z1099 21),(R (R (R Z7582 u83 83) u89 89) u116 116),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2241,Z3495,Z6018⟩,⟨⟨(R u13 Z1476 13),(R Z7758 u116 116),(R u13 Z1476 13),(R u13 Z1476 13)⟩,(R u48 Z2466 48),Z3847,(R Z6446 u83 83)⟩⟩,⟨⟨⟨Z305,(R Z6962 u83 83),Z305,Z305⟩,Z1822,(R u51 Z3016 51),Z5063⟩,⟨⟨Z697,(R Z7226 u83 83),Z697,Z697⟩,(R Z2130 u97 97),Z3317,Z5293⟩,⟨⟨(R u32 Z1218 32),(R Z7602 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u13 Z2305 13),Z3561,Z6106⟩,⟨⟨(R u32 Z1531 32),Z7817,(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u113 Z2508 113),Z3878,(R Z6578 u116 116)⟩⟩,⟨⟨⟨Z379,(R Z7025 u116 116),Z379,Z379⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),(R Z3099 u116 116),Z5116⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7322 u83 83),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,Z2165,Z3359,Z5505⟩,⟨⟨(R (R Z1358 u82 82) u89 89),(R (R Z7621 u83 83) u116 116),(R (R Z1358 u82 82) u89 89),(R (R Z1358 u82 82) u89 89)⟩,(R Z2347 u77 77),Z3665,Z6194⟩,⟨(R u96 Z1600 96),Z2648,Z4773,Z6710⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z6809 u83 83),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1653 96),(R (R Z2892 u116 116) u118 118),Z4924⟩,⟨⟨(R Z534 u9 9),(R Z7125 u89 89),(R Z534 u9 9),(R Z534 u9 9)⟩,(R u119 Z2006 119),Z3163,Z5185⟩,⟨⟨(R u18 Z993 18),Z7374,(R u18 Z993 18),(R u18 Z993 18)⟩,Z2226,Z3447,(R Z5902 u83 83)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7712 u89 89) u116 116),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2410 48),Z3760,(R Z6415 u83 83)⟩⟩,⟨⟨⟨Z247,(R Z6857 u116 116),Z247,Z247⟩,Z1765,Z2983,Z5014⟩,⟨⟨(R u13 Z621 13),(R Z7165 u118 118),(R u13 Z621 13),(R u13 Z621 13)⟩,(R u112 Z2061 112),(R u119 Z3248 119),Z5258⟩,⟨⟨(R (R Z1142 u82 82) u85 85),(R Z7588 u83 83),(R (R Z1142 u82 82) u85 85),(R (R Z1142 u82 82) u85 85)⟩,(R u48 Z2255 48),Z3505,Z6038⟩,⟨⟨(R u13 Z1485 13),(R (R Z7782 u116 116) u118 118),(R u13 Z1485 13),(R u13 Z1485 13)⟩,(R u112 Z2475 112),Z3860,(R (R Z6510 u89 89) u116 116)⟩⟩,⟨⟨⟨Z318,(R Z6968 u83 83),Z318,Z318⟩,Z1846,Z3032,Z5067⟩,⟨⟨(R u13 Z737 13),(R Z7251 u116 116),(R u13 Z737 13),(R u13 Z737 13)⟩,(R (R Z2135 u73 73) u97 97),Z3323,Z5305⟩,⟨⟨(R u96 Z1236 96),(R (R Z7606 u83 83) u116 116),(R u96 Z1236 96),(R u96 Z1236 96)⟩,(R u13 Z2313 13),Z3615,Z6132⟩,⟨⟨(R u96 Z1549 96),(R Z7840 u116 116),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u51 (R u49 Z2577 49) 51),Z3882,Z6598⟩⟩,⟨⟨⟨Z471,(R Z7055 u83 83),Z471,Z471⟩,(R (R Z1923 u69 69) u97 97),Z3105,Z5127⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7326 u83 83) u116 116),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,Z2169,Z3392,Z5658⟩,⟨⟨Z1371,(R (R Z7626 u83 83) u118 118),Z1371,Z1371⟩,(R u48 Z2360 48),Z3680,Z6226⟩,⟨(R u96 Z1606 96),Z2749,Z4789,Z6729⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z63 65) 66),Z6747,(R u66 (R u65 Z63 65) 66),(R u66 (R u65 Z63 65) 66)⟩,(R u32 Z1631 32),(R u119 Z2822 119),Z4854⟩,⟨⟨(R (R Z484 u2 2) u9 9),(R Z7097 u83 83),(R (R Z484 u2 2) u9 9),(R (R Z484 u2 2) u9 9)⟩,Z1931,(R (R Z3130 u53 53) u57 57),Z5141⟩,⟨⟨(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R Z7345 u89 89),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50),(R (R u18 (R (R Z908 u2 2) u17 17) 18) u50 50)⟩,Z2188,Z3417,Z5740⟩,⟨⟨Z1380,(R Z7690 u89 89),Z1380,Z1380⟩,(R u112 Z2376 112),Z3704,Z6262⟩⟩,⟨⟨⟨Z141,(R Z6815 u83 83),Z141,Z141⟩,(R u96 Z1658 96),(R u113 Z2933 113),Z4940⟩,⟨⟨(R Z563 u67 67),Z7135,(R Z563 u67 67),(R Z563 u67 67)⟩,(R u119 Z2019 119),Z3184,Z5203⟩,⟨⟨(R (R Z1036 u82 82) u83 83),(R Z7385 u116 116),(R (R Z1036 u82 82) u83 83),(R (R Z1036 u82 82) u83 83)⟩,Z2232,Z3460,(R Z5978 u83 83)⟩,⟨⟨(R u96 Z1445 96),Z7741,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u112 Z2431 112),Z3810,(R Z6422 u83 83)⟩⟩,⟨⟨⟨(R (R Z270 u2 2) u5 5),(R Z6873 u116 116),(R (R Z270 u2 2) u5 5),(R (R Z270 u2 2) u5 5)⟩,(R (R Z1812 u97 97) u115 115),Z2989,Z5042⟩,⟨⟨(R u13 (R (R Z640 u5 5) u9 9) 13),(R Z7218 u83 83),(R u13 (R (R Z640 u5 5) u9 9) 13),(R u13 (R (R Z640 u5 5) u9 9) 13)⟩,Z2084,(R u48 (R u32 Z3280 32) 48),Z5263⟩,⟨⟨(R u21 Z1160 21),(R Z7594 u83 83),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u112 Z2274 112),Z3524,Z6070⟩,⟨⟨(R (R Z1516 u77 77) u85 85),Z7795,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,(R u112 Z2481 112),Z3868,Z6538⟩⟩,⟨⟨⟨(R (R Z349 u67 67) u69 69),(R Z6991 u89 89),(R (R Z349 u67 67) u69 69),(R (R Z349 u67 67) u69 69)⟩,(R Z1869 u116 116),(R Z3049 u115 115),Z5072⟩,⟨⟨Z768,(R Z7266 u116 116),Z768,Z768⟩,Z2145,Z3333,Z5353⟩,⟨⟨(R u18 Z1315 18),(R (R Z7612 u83 83) u116 116),(R u18 Z1315 18),(R u18 Z1315 18)⟩,Z2332,Z3620,Z6158⟩,⟨(R u32 Z1574 32),(R u51 (R u49 Z2591 49) 51),Z4744,(R Z6630 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u66 (R u65 Z70 65) 66),Z6763,(R u66 (R u65 Z70 65) 66),(R u66 (R u65 Z70 65) 66)⟩,(R u96 Z1644 96),(R u119 (R Z2834 u115 115) 119),Z4867⟩,⟨⟨Z518,(R (R Z7101 u83 83) u116 116),Z518,Z518⟩,Z1954,Z3147,Z5145⟩,⟨⟨(R u51 Z946 51),(R Z7356 u116 116),(R u51 Z946 51),(R u51 Z946 51)⟩,Z2209,Z3427,Z5746⟩,⟨⟨(R (R Z1408 u83 83) u89 89),(R (R Z7699 u89 89) u116 116),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u48 Z2402 48),Z3715,Z6282⟩⟩,⟨⟨⟨Z149,(R (R Z6833 u89 89) u116 116),Z149,Z149⟩,(R (R (R Z1736 u2 2) u33 33) u50 50),Z2965,Z4957⟩,⟨⟨Z588,Z7150,Z588,Z588⟩,Z2025,(R Z3208 u118 118),Z5230⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R Z7579 u83 83) u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,Z2238,Z3488,Z6002⟩,⟨⟨(R u96 Z1457 96),Z7752,(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2436 112),Z3830,(R (R Z6428 u83 83) u116 116)⟩⟩,⟨⟨⟨(R u66 Z292 66),(R Z6921 u89 89),(R u66 Z292 66),(R u66 Z292 66)⟩,Z1818,Z2997,Z5059⟩,⟨⟨(R u13 Z676 13),(R (R Z7222 u83 83) u118 118),(R u13 Z676 13),(R u13 Z676 13)⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),(R u112 (R u96 Z3306 96) 112),Z5267⟩,⟨⟨(R (R Z1195 u83 83) u85 85),(R Z7598 u83 83),(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,(R u112 Z2285 112),Z3557,Z6094⟩,⟨⟨(R u32 Z1521 32),(R Z7807 u116 116),(R u32 Z1521 32),(R u32 Z1521 32)⟩,(R u112 Z2485 112),Z3872,Z6566⟩⟩,⟨⟨⟨Z374,Z7014,Z374,Z374⟩,(R (R Z1893 u5 5) u33 33),Z3075,Z5091⟩,⟨⟨Z777,(R Z7281 u116 116),Z777,Z777⟩,Z2159,Z3340,Z5414⟩,⟨⟨(R (R Z1354 u82 82) u89 89),(R Z7617 u83 83),(R (R Z1354 u82 82) u89 89),(R (R Z1354 u82 82) u89 89)⟩,(R Z2344 u77 77),Z3639,(R Z6182 u83 83)⟩,⟨(R u32 Z1579 32),Z2645,Z4761,(R Z6672 u116 116)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),(R Z6773 u116 116),(R u1 Z92 1),(R u1 Z92 1)⟩,(R u96 Z1648 96),Z2840,Z4911⟩,⟨⟨Z530,(R Z7106 u83 83),Z530,Z530⟩,(R Z1976 u118 118),Z3156,Z5173⟩,⟨⟨(R Z957 u17 17),(R Z7365 u118 118),(R Z957 u17 17),(R Z957 u17 17)⟩,Z2218,Z3439,Z5867⟩,⟨⟨(R u32 Z1419 32),(R (R Z7706 u89 89) u116 116),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2407 48),Z3756,(R Z6410 u83 83)⟩⟩,⟨⟨⟨Z161,Z6847,Z161,Z161⟩,Z1755,(R (R Z2971 u50 50) u57 57),Z4992⟩,⟨⟨Z601,(R Z7160 u116 116),Z601,Z601⟩,(R u48 Z2048 48),Z3234,Z5242⟩,⟨⟨(R u21 (R u18 Z1101 18) 21),(R (R (R Z7583 u83 83) u89 89) u118 118),(R u21 (R u18 Z1101 18) 21),(R u21 (R u18 Z1101 18) 21)⟩,(R u48 Z2243 48),Z3496,Z6026⟩,⟨⟨(R u13 Z1482 13),Z7768,(R u13 Z1482 13),(R u13 Z1482 13)⟩,(R u48 Z2471 48),Z3848,(R Z6448 u83 83)⟩⟩,⟨⟨⟨Z308,(R Z6964 u83 83),Z308,Z308⟩,Z1831,(R u51 Z3017 51),Z5064⟩,⟨⟨Z724,(R Z7239 u89 89),Z724,Z724⟩,(R (R Z2131 u73 73) u97 97),Z3319,Z5298⟩,⟨⟨(R u32 Z1219 32),(R Z7603 u83 83),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u13 Z2310 13),Z3579,(R Z6118 u83 83)⟩,⟨⟨(R u32 Z1532 32),(R (R Z7818 u116 116) u118 118),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R u113 (R (R Z2521 u81 81) u97 97) 113) u115 115),Z3879,(R Z6580 u116 116)⟩⟩,⟨⟨⟨Z380,(R Z7040 u83 83),Z380,Z380⟩,Z1899,Z3101,Z5117⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7323 u83 83),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z2166,Z3375,Z5537⟩,⟨⟨(R Z1359 u82 82),(R (R Z7622 u83 83) u116 116),(R Z1359 u82 82),(R Z1359 u82 82)⟩,(R u48 Z2349 48),Z3666,Z6198⟩,⟨(R u96 Z1601 96),(R u119 (R u113 Z2718 113) 119),Z4774,(R Z6718 u83 83)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z6810 u83 83),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1654 96),(R u113 Z2921 113),Z4926⟩,⟨⟨(R Z538 u9 9),(R Z7126 u89 89),(R Z538 u9 9),(R Z538 u9 9)⟩,(R u119 Z2009 119),Z3165,Z5186⟩,⟨⟨Z999,Z7375,Z999,Z999⟩,Z2228,Z3449,Z5954⟩,⟨⟨(R u32 Z1426 32),(R Z7717 u89 89),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u48 Z2411 48),Z3761,(R Z6416 u83 83)⟩⟩,⟨⟨⟨Z261,Z6862,Z261,Z261⟩,(R u51 Z1773 51),Z2984,Z5015⟩,⟨⟨(R u13 Z622 13),Z7180,(R u13 Z622 13),(R u13 Z622 13)⟩,(R u112 Z2067 112),(R u119 Z3252 119),Z5259⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7589 u83 83),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,(R u48 Z2260 48),Z3510,(R Z6050 u83 83)⟩,⟨⟨(R u21 (R u13 Z1486 13) 21),(R Z7785 u116 116),(R u21 (R u13 Z1486 13) 21),(R u21 (R u13 Z1486 13) 21)⟩,(R u112 Z2476 112),Z3861,(R Z6522 u89 89)⟩⟩,⟨⟨⟨Z320,(R Z6969 u83 83),Z320,Z320⟩,Z1848,Z3035,Z5068⟩,⟨⟨(R u13 Z738 13),Z7254,(R u13 Z738 13),(R u13 Z738 13)⟩,Z2136,Z3325,Z5306⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7607 u83 83) u118 118),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u13 Z2314 13),Z3616,Z6134⟩,⟨⟨(R u96 Z1556 96),(R Z7842 u116 116),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u51 (R u49 Z2578 49) 51),Z3885,(R Z6606 u116 116)⟩⟩,⟨⟨⟨Z472,(R Z7057 u89 89),Z472,Z472⟩,Z1924,Z3108,Z5128⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z7327 u83 83) u118 118),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,Z2170,Z3394,Z5660⟩,⟨⟨Z1373,(R Z7630 u83 83),Z1373,Z1373⟩,(R u48 Z2361 48),Z3688,(R Z6242 u83 83)⟩,⟨(R u96 Z1607 96),Z2754,Z4802,Z6732⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u66 (R u65 Z65 65) 66),(R Z6751 u83 83),(R u66 (R u65 Z65 65) 66),(R u66 (R u65 Z65 65) 66)⟩,(R u32 Z1632 32),(R u119 Z2827 119),Z4861⟩,⟨⟨(R Z508 u73 73),(R Z7098 u83 83),(R Z508 u73 73),(R Z508 u73 73)⟩,Z1934,(R (R Z3131 u53 53) u57 57),Z5142⟩,⟨⟨Z942,(R (R Z7347 u89 89) u116 116),Z942,Z942⟩,Z2189,Z3418,Z5743⟩,⟨⟨Z1385,(R (R Z7691 u89 89) u116 116),Z1385,Z1385⟩,(R u112 Z2377 112),Z3706,(R Z6270 u116 116)⟩⟩,⟨⟨⟨Z146,(R Z6816 u83 83),Z146,Z146⟩,Z1712,(R u113 Z2936 113),Z4942⟩,⟨⟨(R (R Z564 u67 67) u73 73),(R Z7139 u116 116),(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,(R u119 Z2020 119),Z3190,Z5211⟩,⟨⟨(R (R Z1040 u83 83) u116 116),(R Z7386 u116 116),(R (R Z1040 u83 83) u116 116),(R (R Z1040 u83 83) u116 116)⟩,Z2235,Z3462,(R Z5986 u89 89)⟩,⟨⟨(R u96 Z1446 96),Z7745,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2432 112),Z3813,(R (R Z6425 u83 83) u116 116)⟩⟩,⟨⟨⟨(R (R Z272 u2 2) u5 5),Z6883,(R (R Z272 u2 2) u5 5),(R (R Z272 u2 2) u5 5)⟩,(R (R (R Z1814 u67 67) u97 97) u115 115),Z2990,Z5053⟩,⟨⟨(R u13 (R (R Z643 u5 5) u9 9) 13),(R Z7219 u83 83),(R u13 (R (R Z643 u5 5) u9 9) 13),(R u13 (R (R Z643 u5 5) u9 9) 13)⟩,(R (R Z2105 u9 9) u33 33),(R u48 (R u32 Z3283 32) 48),Z5264⟩,⟨⟨(R Z1173 u55 55),(R Z7595 u83 83),(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u112 Z2279 112),Z3525,(R Z6078 u116 116)⟩,⟨⟨(R (R (R Z1517 u77 77) u85 85) u89 89),(R Z7797 u116 116),(R (R (R Z1517 u77 77) u85 85) u89 89),(R (R (R Z1517 u77 77) u85 85) u89 89)⟩,(R u112 Z2482 112),Z3869,Z6542⟩⟩,⟨⟨⟨(R Z351 u67 67),Z6993,(R Z351 u67 67),(R Z351 u67 67)⟩,(R Z1870 u116 116),(R Z3051 u115 115),Z5075⟩,⟨⟨(R Z772 u77 77),(R Z7272 u116 116),(R Z772 u77 77),(R Z772 u77 77)⟩,Z2146,Z3335,Z5357⟩,⟨⟨(R u18 Z1316 18),(R (R Z7613 u83 83) u118 118),(R u18 Z1316 18),(R u18 Z1316 18)⟩,Z2333,Z3632,Z6162⟩,⟨(R u32 Z1575 32),(R u51 Z2633 51),Z4751,Z6646⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),(R Z6766 u83 83),(R u1 Z89 1),(R u1 Z89 1)⟩,(R u96 Z1645 96),(R u119 (R Z2835 u115 115) 119),Z4904⟩,⟨⟨Z519,(R (R Z7102 u83 83) u118 118),Z519,Z519⟩,Z1957,Z3152,Z5146⟩,⟨⟨(R u51 Z954 51),(R Z7357 u118 118),(R u51 Z954 51),(R u51 Z954 51)⟩,Z2212,Z3433,Z5785⟩,⟨⟨(R Z1409 u89 89),(R Z7702 u89 89),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2403 48),Z3716,Z6287⟩⟩,⟨⟨⟨Z158,(R Z6838 u89 89),Z158,Z158⟩,(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R Z2967 u50 50) u57 57),Z4980⟩,⟨⟨Z590,(R Z7152 u116 116),Z590,Z590⟩,(R u48 Z2035 48),(R Z3210 u118 118),Z5236⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R Z7580 u83 83) u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,Z2239,Z3491,(R Z6006 u116 116)⟩,⟨⟨(R u96 Z1458 96),Z7753,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R u48 Z2457 48),Z3831,(R (R Z6430 u83 83) u118 118)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z6926 u116 116),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1820,Z2999,Z5060⟩,⟨⟨(R u13 Z678 13),(R Z7224 u83 83),(R u13 Z678 13),(R u13 Z678 13)⟩,Z2110,(R u112 (R u96 Z3309 96) 112),Z5272⟩,⟨⟨(R u32 Z1206 32),(R (R Z7599 u83 83) u116 116),(R u32 Z1206 32),(R u32 Z1206 32)⟩,(R u112 Z2287 112),Z3559,Z6098⟩,⟨⟨(R u32 Z1522 32),Z7815,(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R u112 Z2487 112),Z3874,Z6570⟩⟩,⟨⟨⟨Z377,(R Z7016 u116 116),Z377,Z377⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3077,Z5093⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7282 u116 116),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,Z2162,Z3351,Z5455⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7618 u83 83) u116 116) u118 118),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R Z2345 u77 77),Z3641,(R Z6184 u83 83)⟩,⟨(R u32 Z1580 32),Z2646,Z4763,(R Z6686 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z6778,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u96 Z1650 96),(R Z2864 u55 55),Z4916⟩,⟨⟨Z531,(R Z7118 u89 89),Z531,Z531⟩,Z1977,Z3157,Z5183⟩,⟨⟨Z989,Z7367,Z989,Z989⟩,Z2219,Z3445,Z5870⟩,⟨⟨(R u32 Z1420 32),(R Z7710 u89 89),(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u48 Z2408 48),Z3758,(R Z6413 u83 83)⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z6850 u116 116),(R Z165 u2 2),(R Z165 u2 2)⟩,(R u66 Z1756 66),Z2978,Z5002⟩,⟨⟨Z613,(R Z7161 u116 116),Z613,Z613⟩,(R u48 Z2050 48),(R Z3235 u55 55),Z5247⟩,⟨⟨(R u21 (R u18 Z1102 18) 21),(R (R Z7586 u83 83) u89 89),(R u21 (R u18 Z1102 18) 21),(R u21 (R u18 Z1102 18) 21)⟩,(R u48 Z2249 48),Z3498,Z6030⟩,⟨⟨(R u21 (R u13 Z1483 13) 21),(R Z7770 u116 116),(R u21 (R u13 Z1483 13) 21),(R u21 (R u13 Z1483 13) 21)⟩,(R u112 Z2472 112),Z3849,(R Z6494 u89 89)⟩⟩,⟨⟨⟨Z309,(R (R Z6965 u83 83) u116 116),Z309,Z309⟩,Z1834,(R u51 Z3019 51),Z5065⟩,⟨⟨(R u13 Z735 13),(R Z7240 u89 89),(R u13 Z735 13),(R u13 Z735 13)⟩,(R (R Z2133 u73 73) u97 97),Z3321,Z5303⟩,⟨⟨(R u32 Z1221 32),(R Z7604 u83 83),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u13 Z2311 13),Z3613,(R Z6126 u89 89)⟩,⟨⟨(R u32 Z1533 32),(R Z7821 u116 116),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R u113 Z2556 113),Z3880,(R Z6582 u118 118)⟩⟩,⟨⟨⟨Z382,(R Z7047 u116 116),Z382,Z382⟩,(R (R Z1920 u69 69) u97 97),(R Z3103 u116 116),Z5120⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7324 u83 83),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2167,Z3378,Z5601⟩,⟨⟨Z1360,(R (R Z7624 u83 83) u118 118),Z1360,Z1360⟩,(R u48 Z2351 48),Z3668,Z6202⟩,⟨(R u96 Z1603 96),(R u119 (R u113 Z2719 113) 119),Z4775,(R Z6720 u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),(R Z6811 u83 83),(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1655 96),(R u113 Z2924 113),Z4927⟩,⟨⟨(R (R Z559 u67 67) u73 73),(R Z7127 u89 89),(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,Z2010,Z3167,Z5196⟩,⟨⟨(R u18 Z1001 18),Z7376,(R u18 Z1001 18),(R u18 Z1001 18)⟩,Z2229,Z3451,Z5958⟩,⟨⟨(R u32 Z1430 32),(R (R (R Z7718 u89 89) u116 116) u118 118),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u112 Z2428 112),Z3762,(R Z6418 u83 83)⟩⟩,⟨⟨⟨Z262,(R Z6863 u116 116),Z262,Z262⟩,(R u51 Z1775 51),Z2985,Z5016⟩,⟨⟨(R u13 Z628 13),(R Z7182 u116 116),(R u13 Z628 13),(R u13 Z628 13)⟩,(R u112 Z2070 112),(R u119 Z3255 119),Z5260⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R Z7590 u83 83),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,(R u48 Z2261 48),Z3517,(R Z6058 u89 89)⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R Z7786 u116 116),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2478 112),Z3863,(R Z6526 u89 89)⟩⟩,⟨⟨⟨(R Z322 u5 5),(R Z6970 u83 83),(R Z322 u5 5),(R Z322 u5 5)⟩,Z1851,Z3044,Z5069⟩,⟨⟨(R u13 Z739 13),Z7255,(R u13 Z739 13),(R u13 Z739 13)⟩,Z2138,Z3326,Z5328⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7609 u83 83),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u13 Z2315 13),Z3617,Z6142⟩,⟨(R u96 Z1558 96),(R u51 (R u49 Z2579 49) 51),Z3886,(R Z6608 u116 116)⟩⟩,⟨⟨⟨Z475,Z7061,Z475,Z475⟩,Z1925,Z3109,Z5133⟩,⟨⟨(R u18 Z894 18),(R Z7329 u83 83),(R u18 Z894 18),(R u18 Z894 18)⟩,Z2171,Z3397,Z5720⟩,⟨⟨Z1374,(R Z7631 u83 83),Z1374,Z1374⟩,(R u48 Z2363 48),Z3697,(R Z6250 u89 89)⟩,⟨(R u32 Z1627 32),(R (R Z2757 u50 50) u53 53),Z4831,(R Z6735 u83 83)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15739 ok15739)
