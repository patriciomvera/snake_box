import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s29054 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 783718698635870248) (lf 90117) (lf 90117)) (node (lf 7583703087) (lf 945830694041731080) (lf 7583703087) (lf 7583703087)) (node (lf 118211661586583) (lf 137453047332946) (lf 118211661586583) (lf 118211661586583)) (lf 3326217)) (node (node (lf 43433863553039) (lf 963870386754863158) (lf 43433863553039) (lf 43433863553039)) (node (lf 12416622761) (lf 82472901722126) (lf 12416622761) (lf 12416622761)) (lf 1621361843598065704) (lf 3424565)) (node (node (lf 10268893321) (lf 1144052852273938499) (lf 10268893321) (lf 10268893321)) (node (lf 1548465) (lf 137449020801046) (lf 1548465) (lf 1548465)) (lf 132506990739632) (lf 3211631)) (node (node (lf 94569275629730) (lf 1056806) (lf 94569275629730) (lf 94569275629730)) (node (lf 13758931085) (lf 9224263839749136498724) (lf 13758931085) (lf 13758931085)) (lf 69827243630651) (lf 1134986279256612880))) (node (node (node (lf 9740061028098951421956) (lf 1144006675268616232) (lf 9740061028098951421956) (lf 9740061028098951421956)) (node (lf 16174686353) (lf 891787497708077064) (lf 16174686353) (lf 16174686353)) (node (lf 1794139) (lf 891820483057057842) (lf 1794139) (lf 1794139)) (lf 3326231)) (node (node (lf 927828394321764490) (lf 1135009371618508858) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 137451571470490) (lf 107761669537806) (lf 137451571470490) (lf 137451571470490)) (lf 59930564993069) (lf 3260741)) (node (node (lf 102815008792731) (lf 6346391613663047041048) (lf 102815008792731) (lf 102815008792731)) (node (lf 13691846853) (lf 9076897045045469675542) (lf 13691846853) (lf 13691846853)) (lf 1675407238955171892) (lf 3309943)) (node (node (lf 57727112241161) (lf 1107993268392067105) (lf 57727112241161) (lf 57727112241161)) (node (lf 13893165199) (lf 16509747238) (lf 13893165199) (lf 13893165199)) (lf 114852675792889672658419804) (lf 1080953530968047640))) (node (node (node (lf 1006739467) (lf 810743601377476654) (lf 1006739467) (lf 1006739467)) (node (lf 12685058213) (lf 7305550241306580729868) (lf 12685058213) (lf 12685058213)) (node (lf 8389369947) (lf 9224434995226674561094) (lf 8389369947) (lf 8389369947)) (lf 3473695)) (node (node (lf 12147990681) (lf 1080977171206242382) (lf 12147990681) (lf 12147990681)) (node (lf 12684992669) (lf 8560235084195285319694) (lf 12684992669) (lf 12684992669)) (lf 1957999) (lf 3195219)) (node (node (lf 103364630364300) (lf 9371657643955939688476) (lf 103364630364300) (lf 103364630364300)) (node (lf 57729259987013) (lf 1107970178647736346) (lf 57729259987013) (lf 57729259987013)) (lf 1684415537923154006) (lf 3539325)) (node (node (lf 1044936280432255112) (lf 7748272096877392019464) (lf 1044936280432255112) (lf 1044936280432255112)) (node (lf 120410953392339) (lf 1108016358136594470) (lf 120410953392339) (lf 120410953392339)) (lf 140204578889967) (lf 1116982328255512604))) (node (node (node (lf 81000834017453136398098436) (lf 837768497676632116) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 135252682408119) (lf 9395650572) (lf 135252682408119) (lf 135252682408119)) (lf 2089119) (lf 3457321)) (node (node (lf 1252047979033067543) (lf 1135024764781297750) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 12819325087) (lf 82466727837718) (lf 12819325087) (lf 12819325087)) (lf 139654084812974) (lf 3490145)) (node (node (lf 270353) (lf 7896107282434980642868) (lf 270353) (lf 270353)) (node (lf 14698537165) (lf 108862657576996) (lf 14698537165) (lf 14698537165)) (lf 113643749955258445145505848) (lf 774708755769425936)) (node (node (lf 1062952877763625100) (lf 693629111956094984) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 14295916741) (lf 130855037943876) (lf 14295916741) (lf 14295916741)) (lf 3227907) (lf 927828389891956766)))) (node (node (node (node (lf 872488965) (lf 900812295390167080) (lf 872488965) (lf 872488965)) (node (lf 3288670225) (lf 1107960283042988040) (lf 3288670225) (lf 3288670225)) (node (lf 16577650839) (lf 135255500439656) (lf 16577650839) (lf 16577650839)) (lf 3326221)) (node (node (lf 43433863667727) (lf 1135007172595253302) (lf 43433863667727) (lf 43433863667727)) (node (lf 16711622825) (lf 7305604285601620901902) (lf 16711622825) (lf 16711622825)) (lf 136904835670185) (lf 3473723)) (node (node (lf 32437673631771) (lf 9150269686876188377104) (lf 32437673631771) (lf 32437673631771)) (node (lf 581699) (lf 1107967979624480790) (lf 581699) (lf 581699)) (lf 16846348531) (lf 3441009)) (node (node (lf 10846928735012546469922) (lf 13154394180) (lf 10846928735012546469922) (lf 10846928735012546469922)) (node (lf 1695823) (lf 9076843009546522525732) (lf 1695823) (lf 1695823)) (lf 13946297033705294348346) (lf 756694357796782104))) (node (node (node (lf 9740205152083657228297) (lf 819749701120606252) (lf 9740205152083657228297) (lf 9740205152083657228297)) (node (lf 1378133375436873762) (lf 7305793433487435923464) (lf 1378133375436873762) (lf 1378133375436873762)) (node (lf 1794259) (lf 1107994367903711282) (lf 1794259) (lf 1794259)) (lf 3473689)) (node (node (lf 1187857) (lf 927851485340483656) (lf 1187857) (lf 1187857)) (node (lf 4094124061) (lf 129751902421006) (lf 4094124061) (lf 4094124061)) (lf 13429788193594314408012) (lf 3211591)) (node (node (lf 102815008776331) (lf 9150296712871999160344) (lf 102815008776331) (lf 102815008776331)) (node (lf 47834058006599) (lf 1107970178647638042) (lf 47834058006599) (lf 47834058006599)) (lf 136905641074869) (lf 3449251)) (node (node (lf 89464347826477860678582280) (lf 76974940848136) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (node (lf 7583965263) (lf 127550328553510) (lf 7583965263) (lf 7583965263)) (lf 139105067245805) (lf 1143997876692082712))) (node (node (node (lf 10403029131) (lf 927837191689322542) (lf 10403029131) (lf 10403029131)) (node (lf 1499191) (lf 693631310979350540) (lf 1499191) (lf 1499191)) (node (lf 8389369933) (lf 9003056058540317540434) (lf 8389369933) (lf 8389369933)) (lf 3195173)) (node (node (lf 12080873624) (lf 1135020364117164099) (lf 12080873624) (lf 12080873624)) (node (lf 4228341815) (lf 693636808537489430) (lf 4228341815) (lf 4228341815)) (lf 69826572574767) (lf 3342675)) (node (node (lf 10551816850933027127318) (lf 9298113862040845713436) (lf 10551816850933027127318) (lf 10551816850933027127318)) (node (lf 57729259970569) (lf 9002902905366661087258) (lf 57729259970569) (lf 57729259970569)) (lf 140204444672215) (lf 3441023)) (node (node (lf 11068532865974057410572) (lf 6051207670890045292552) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 133055269994707) (lf 13288128562) (lf 133055269994707) (lf 133055269994707)) (lf 17114816703) (lf 756694358199435294))) (node (node (node (lf 95118293049483) (lf 954862087988478004) (lf 95118293049483) (lf 95118293049483)) (node (lf 3825655861) (lf 127552744914956) (lf 3825655861) (lf 3825655861)) (lf 876579) (lf 3391789)) (node (node (lf 118209782161559) (lf 1135026963804553306) (lf 118209782161559) (lf 118209782161559)) (node (lf 17114325175) (lf 1071939182068547606) (lf 17114325175) (lf 17114325175)) (lf 62129856946281) (lf 3195235)) (node (node (lf 417827) (lf 74769341095944) (lf 417827) (lf 417827)) (node (lf 14631420108) (lf 130852890460196) (lf 14631420108) (lf 14631420108)) (lf 136905641238713) (lf 810737552788455440)) (node (node (lf 61026049777679) (lf 90169080578056) (lf 61026049777679) (lf 61026049777679)) (node (lf 1761367) (lf 115462009143366) (lf 1761367) (lf 1761367)) (lf 3318163) (lf 981874339568369694)))) (node (node (node (node (lf 4630618117) (lf 954855490918711336) (lf 4630618117) (lf 4630618117)) (node (lf 11879702697) (lf 115457848393736) (lf 11879702697) (lf 11879702697)) (node (lf 5973401673) (lf 135255768875116) (lf 5973401673) (lf 5973401673)) (lf 3293455)) (node (node (lf 9961593105864873598986) (lf 954865386523361338) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 67624059232307) (lf 9529769998) (lf 67624059232307) (lf 67624059232307)) (lf 136355079848104) (lf 3408193)) (node (node (lf 50029859659787) (lf 6198817656675055681552) (lf 50029859659787) (lf 50029859659787)) (node (lf 46734143692805) (lf 8707754997987748134934) (lf 46734143692805) (lf 46734143692805)) (lf 2007157) (lf 3539313)) (node (node (lf 1384489) (lf 15570108449) (lf 1384489) (lf 1384489)) (node (lf 1504262754050629646) (lf 409638) (lf 1504262754050629646) (lf 1504262754050629646)) (lf 140204578857179) (lf 810737553325326360))) (node (node (node (lf 110512261243017) (lf 927836092177694764) (lf 110512261243017) (lf 110512261243017)) (node (lf 33538661834789) (lf 8560235080896750436360) (lf 33538661834789) (lf 33538661834789)) (node (lf 1794203) (lf 1108019656671526962) (lf 1794203) (lf 1794203)) (lf 3277083)) (node (node (lf 82209907429036952849055752) (lf 1080973869248479299) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 8389107741) (lf 137448483930126) (lf 8389107741) (lf 8389107741)) (lf 139104396091597) (lf 3342663)) (node (node (lf 981886983952629915) (lf 7896026202248525037592) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 1468220762757849154) (lf 115459056353306) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 1117027414004367540) (lf 3244411)) (node (node (lf 101716168319113) (lf 7748263089678137262088) (lf 101716168319113) (lf 101716168319113)) (node (lf 5436448785) (lf 1107993268392067110) (lf 5436448785) (lf 5436448785)) (lf 139105000128700) (lf 837759151358033948))) (node (node (node (lf 1269899) (lf 1080959579020197934) (lf 1269899) (lf 1269899)) (node (lf 34638307680279) (lf 738667308058443788) (lf 34638307680279) (lf 34638307680279)) (node (lf 1794255) (lf 9003083080138081812562) (lf 1794255) (lf 1794255)) (lf 3162407)) (node (node (lf 1237015) (lf 981901277938794580) (lf 1237015) (lf 1237015)) (node (lf 4228309039) (lf 738672804811276310) (lf 4228309039) (lf 4228309039)) (lf 61030076637231) (lf 3391835)) (node (node (lf 10671579287) (lf 7896017198347805163550) (lf 10671579287) (lf 10671579287)) (node (lf 110514274869385) (lf 90163309232164) (lf 110514274869385) (lf 110514274869385)) (lf 1144050661371822262) (lf 94568939282476)) (node (node (lf 130304007577741) (lf 7231799291609604079624) (lf 130304007577741) (lf 130304007577741)) (node (lf 48933972369477) (lf 15972810802) (lf 48933972369477) (lf 48933972369477)) (lf 1056895) (lf 783713201077731358))) (node (node (node (lf 112711552868493) (lf 1116991674574110772) (lf 112711552868493) (lf 112711552868493)) (node (lf 8120639541) (lf 135249326424076) (lf 8120639541) (lf 8120639541)) (lf 1908841) (lf 3457327)) (node (node (lf 117659959230615) (lf 1117024657037197379) (lf 117659959230615) (lf 117659959230615)) (node (lf 516145) (lf 107762206408726) (lf 516145) (lf 516145)) (lf 111225898279994892218925104) (lf 3342691)) (node (node (lf 24741763391493) (lf 9529729038) (lf 24741763391493) (lf 24741763391493)) (node (lf 14631420042) (lf 891802890870865956) (lf 14631420042) (lf 14631420042)) (lf 136905708339384) (lf 900809545336029200)) (node (node (lf 104465417232526) (lf 7748371176069194350600) (lf 104465417232526) (lf 104465417232526)) (node (lf 65426780905495) (lf 134153707094086) (lf 65426780905495) (lf 65426780905495)) (lf 3449251) (lf 1116979577060089886)))) (node (node (node (node (lf 22541666230281) (lf 1080956277062393896) (lf 22541666230281) (lf 22541666230281)) (node (lf 11879686289) (lf 134149546344456) (lf 11879686289) (lf 11879686289)) (node (lf 8120901717) (lf 137454926381166) (lf 8120901717) (lf 8120901717)) (lf 3162391)) (node (node (lf 113810124972175) (lf 981886979388497978) (lf 113810124972175) (lf 113810124972175)) (node (lf 138001394393243) (lf 1071934784022036494) (lf 138001394393243) (lf 138001394393243)) (lf 1630370142700273771) (lf 3522881)) (node (node (lf 10404368998033204142090) (lf 7600761203478323494936) (lf 10404368998033204142090) (lf 10404368998033204142090)) (node (lf 11953868503918561476612) (lf 9224263832052555104278) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 68727329169461) (lf 3342709)) (node (node (lf 26940786663433) (lf 16509747233) (lf 26940786663433) (lf 26940786663433)) (node (lf 1958095) (lf 15570108454) (lf 1958095) (lf 1958095)) (lf 1135045111048782010) (lf 918823944382414872))) (node (node (node (lf 109962438312073) (lf 1080958476085649452) (lf 109962438312073) (lf 109962438312073)) (node (lf 11363716799950966136882) (lf 9003083039456151584776) (lf 11363716799950966136882) (lf 11363716799950966136882)) (node (lf 138003407855771) (lf 9076689904751377694788) (lf 138003407855771) (lf 138003407855771)) (lf 3490077)) (node (node (lf 79724123619464) (lf 1144024267454660680) (lf 79724123619464) (lf 79724123619464)) (node (lf 16980091067) (lf 8781541969884674048014) (lf 16980091067) (lf 16980091067)) (lf 138554573168844) (lf 3457357)) (node (node (lf 10478164998020239958042) (lf 6641539521041959993372) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14362935495) (lf 134150754304026) (lf 14362935495) (lf 14362935495)) (lf 69827109511255) (lf 3416479)) (node (node (lf 828759099802157192) (lf 639585916427550728) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 50033618231379) (lf 1107994367903711270) (lf 50033618231379) (lf 50033618231379)) (lf 69827243729007) (lf 927831143905607708))) (node (node (node (lf 80999653353768227677749252) (lf 1135002774548742190) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 65424633159703) (lf 882782497342275596) (lf 65424633159703) (lf 65424633159703)) (lf 2089175) (lf 3309863)) (node (node (lf 47832447049751) (lf 1144030864524427348) (lf 47832447049751) (lf 47832447049751)) (node (lf 8523341871) (lf 7748371183765775745046) (lf 8523341871) (lf 8523341871)) (lf 13503584176538449985582) (lf 3375457)) (node (node (lf 12819095695) (lf 8855337967672552390696) (lf 12819095695) (lf 12819095695)) (node (lf 110514207752328) (lf 1071946878649942052) (lf 110514207752328) (lf 110514207752328)) (lf 2039929) (lf 734172510832263184)) (node (node (lf 846773498580074636) (lf 8781325793804024987656) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 64327135158341) (lf 108864805060676) (lf 64327135158341) (lf 64327135158341)) (lf 3162371) (lf 837756396606275614))) (node (node (node (lf 918828892453707914) (lf 900819991971561526) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 12416639157) (lf 9224254819355742208012) (lf 12416639157) (lf 12416639157)) (lf 66527500509225) (lf 3277107)) (node (node (lf 10330428900450345598984) (lf 1144046255204073539) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1564861) (lf 129752439291926) (lf 1564861) (lf 1564861)) (lf 132507057856689) (lf 3342697)) (node (node (lf 10773132748219717271556) (lf 10335035418) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 59928551661581) (lf 8781532974780047196196) (lf 59928551661581) (lf 59928551661581)) (lf 69827377979451) (lf 963859940119330832)) (node (node (lf 130854635823246) (lf 9127116808) (lf 130854635823246) (lf 130854635823246)) (node (lf 14430134471) (lf 129756465823826) (lf 14430134471) (lf 14430134471)) (lf 3178761) (lf 1144001175226966046))))) (node (node (node (node (node (lf 1161964990027087876) (lf 810740302842593320) (lf 1161964990027087876) (lf 1161964990027087876)) (node (lf 3288703017) (lf 1044909887320277000) (lf 3288703017) (lf 3288703017)) (node (lf 135804116164759) (lf 129757942218856) (lf 135804116164759) (lf 135804116164759)) (lf 3178765)) (node (node (lf 25840603750411) (lf 981884785264377910) (lf 25840603750411) (lf 25840603750411)) (node (lf 12416622745) (lf 9076473702282449567758) (lf 12416622745) (lf 12416622745)) (lf 136905372803273) (lf 3359035)) (node (node (lf 12416393353) (lf 5756068777307456864272) (lf 12416393353) (lf 12416393353)) (node (lf 1515697) (lf 891795194289471510) (lf 1515697) (lf 1515697)) (lf 16577896691) (lf 3244399)) (node (node (lf 98967322140834) (lf 127550328455201) (lf 98967322140834) (lf 98967322140834)) (node (lf 15906480269) (lf 8781596025174830497828) (lf 15906480269) (lf 15906480269)) (lf 69827243499579) (lf 1144003925214478352))) (node (node (node (lf 9740205143287027277828) (lf 783720904101576748) (lf 9740205143287027277828) (lf 9740205143287027277828)) (node (lf 32439284441139) (lf 1044909887320375304) (lf 32439284441139) (lf 32439284441139)) (node (lf 67626072694811) (lf 1044942872669356082) (lf 67626072694811) (lf 67626072694811)) (lf 3375385)) (node (node (lf 927837190414786698) (lf 1135009369000796218) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 137451705688218) (lf 108861181181966) (lf 137451705688218) (lf 137451705688218)) (lf 68727060930605) (lf 3293509)) (node (node (lf 102814874558603) (lf 6641539518842936737816) (lf 102814874558603) (lf 102814874558603)) (node (lf 14228717765) (lf 9224480004834669281302) (lf 14228717765) (lf 14228717765)) (lf 139104933028083) (lf 3342711)) (node (node (lf 57727112224777) (lf 5534653800828964536328) (lf 57727112224777) (lf 57727112224777)) (node (lf 16040714383) (lf 16778215462) (lf 16040714383) (lf 16040714383)) (lf 114852675792889672658288700) (lf 1116982327987077144))) (node (node (node (lf 1812045835) (lf 819750800632234030) (lf 1812045835) (lf 1812045835)) (node (lf 16443220149) (lf 7748272099076415275020) (lf 16443220149) (lf 16443220149)) (node (lf 6241820749) (lf 9003083073541012045894) (lf 6241820749) (lf 6241820749)) (lf 3490079)) (node (node (lf 14295474329) (lf 1080977167783411779) (lf 14295474329) (lf 14295474329)) (node (lf 16980091053) (lf 8781596013080202592270) (lf 16980091053) (lf 16980091053)) (lf 62129856929871) (lf 3227987)) (node (node (lf 1302559) (lf 9371783744745506291740) (lf 1302559) (lf 1302559)) (node (lf 40136939708425) (lf 1125984577425653786) (lf 40136939708425) (lf 40136939708425)) (lf 1684412239320891446) (lf 3359103)) (node (node (lf 1417261) (lf 8781289765007005958152) (lf 1417261) (lf 1417261)) (node (lf 133605092925651) (lf 1108019656671526950) (lf 133605092925651) (lf 133605092925651)) (lf 17114816759) (lf 1134996726765027356))) (node (node (node (lf 86321394720907) (lf 900818892459933748) (lf 86321394720907) (lf 86321394720907)) (node (lf 135252279746710) (lf 107761535320076) (lf 135252279746710) (lf 135252279746710)) (lf 1144034166482518174) (lf 3506473)) (node (node (lf 1252047979033116695) (lf 1144031964036055126) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 17114325179) (lf 891795194289373206) (lf 17114325179) (lf 17114325179)) (lf 131957436039342) (lf 3514795)) (node (node (lf 1335331) (lf 7527172402059630149686) (lf 1335331) (lf 1335331)) (node (lf 13893214347) (lf 115459727441956) (lf 13893214347) (lf 13893214347)) (lf 136905775554793) (lf 774698305241579536)) (node (node (lf 1433647) (lf 84671522357256) (lf 1433647) (lf 1433647)) (node (lf 16443416787) (lf 134153572876356) (lf 16443416787) (lf 16443416787)) (lf 3252619) (lf 954852741804097566)))) (node (node (node (node (lf 2483101701) (lf 900812289283219496) (lf 2483101701) (lf 2483101701)) (node (lf 7583703081) (lf 9127215112) (lf 7583703081) (lf 7583703081)) (node (lf 135804116066455) (lf 137454523727976) (lf 135804116066455) (lf 135804116066455)) (lf 3162383)) (node (node (lf 9961448981879765196810) (lf 1144014371850010678) (lf 9961448981879765196810) (lf 9961448981879765196810)) (node (lf 16711622809) (lf 7748326143371455447054) (lf 16711622809) (lf 16711622809)) (lf 136355549880520) (lf 3506491)) (node (node (lf 50029859676187) (lf 5829873768000938803216) (lf 50029859676187) (lf 50029859676187)) (node (lf 680003) (lf 7305793441184017317910) (lf 680003) (lf 680003)) (lf 16577880275) (lf 3457393)) (node (node (lf 1324083581899038754) (lf 13288128545) (lf 1324083581899038754) (lf 1324083581899038754)) (node (lf 44535523106831) (lf 9003083054849314373668) (lf 44535523106831) (lf 44535523106831)) (lf 140204713140467) (lf 774708756306296856))) (node (node (node (lf 92919001391241) (lf 837764099630121004) (lf 92919001391241) (lf 92919001391241)) (node (lf 1482805) (lf 7748515291257270468616) (lf 1482805) (lf 1482805)) (node (lf 16846119123) (lf 1126008766681628722) (lf 16846119123) (lf 16846119123)) (lf 3490073)) (node (node (lf 9346855575561) (lf 954873083104755784) (lf 9346855575561) (lf 9346855575561)) (node (lf 4094074925) (lf 130851414065166) (lf 4094074925) (lf 4094074925)) (lf 13429788193594314407980) (lf 3227975)) (node (node (lf 120407194820747) (lf 9297870665461944008728) (lf 120407194820747) (lf 120407194820747)) (node (lf 12027664488512367419458) (lf 10335174682) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 139104664330421) (lf 3506553)) (node (node (lf 89464347826477860678565896) (lf 630578717978099720) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 5436465169) (lf 130849266090022) (lf 5436465169) (lf 5436465169)) (lf 139105067245757) (lf 734173611149213724))) (node (node (node (lf 1155211) (lf 927837185984978990) (lf 1155211) (lf 1155211)) (node (lf 31339772796967) (lf 84671790792716) (lf 31339772796967) (lf 31339772796967)) (node (lf 6241755165) (lf 9076843034835289964626) (lf 6241755165) (lf 6241755165)) (lf 3260709)) (node (node (lf 14228357272) (lf 1144027565989544014) (lf 14228357272) (lf 14228357272)) (node (lf 4228341807) (lf 84672461881366) (lf 4228341807) (lf 4228341807)) (lf 62129856700463) (lf 3391829)) (node (node (lf 10551816850933027127310) (lf 9371927859933582409756) (lf 10551816850933027127310) (lf 10551816850933027127310)) (node (lf 99135754527527676485877768) (lf 9076689881661633511450) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 140204444672183) (lf 3473791)) (node (node (lf 90673421238059478307602444) (lf 675614713446580232) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 133055538430163) (lf 14093533234) (lf 133055538430163) (lf 133055538430163)) (lf 17114783983) (lf 774708756708950046))) (node (node (node (lf 112710479093899) (lf 963869287243235380) (lf 112710479093899) (lf 112710479093899)) (node (lf 3825655833) (lf 129751768203276) (lf 3825655833) (lf 3825655833)) (lf 194620672196642) (lf 3457325)) (node (node (lf 118209782210711) (lf 1144034163059310682) (lf 118209782210711) (lf 118209782210711)) (node (lf 12819226783) (lf 1098960780235423766) (lf 12819226783) (lf 12819226783)) (lf 62129856913457) (lf 3228003)) (node (node (lf 1351843) (lf 9127075848) (lf 1351843) (lf 1351843)) (node (lf 119860593524874) (lf 134151425392676) (lf 119860593524874) (lf 119860593524874)) (lf 136905708437736) (lf 810727102260609040)) (node (node (lf 11142328850567662002190) (lf 738665109035188232) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 65426781003847) (lf 127556637229126) (lf 65426781003847) (lf 65426781003847)) (lf 3326211) (lf 1080953531370700830)))) (node (node (node (node (lf 4630814725) (lf 963862690173468712) (lf 4630814725) (lf 4630814725)) (node (lf 11879702673) (lf 127552476479496) (lf 11879702673) (lf 11879702673)) (node (lf 8120901719) (lf 137454792163436) (lf 8120901719) (lf 8120901719)) (lf 3440913)) (node (node (lf 87420906365067) (lf 954865381221621818) (lf 87420906365067) (lf 87420906365067)) (node (lf 34638576115739) (lf 78068681326606) (lf 34638576115739) (lf 34638576115739)) (lf 7449976939) (lf 3440961)) (node (node (lf 50031738740763) (lf 5829873772398985314328) (lf 50031738740763) (lf 50031738740763)) (node (lf 46734412128261) (lf 8781541974282720559126) (lf 46734412128261) (lf 46734412128261)) (lf 68727597867093) (lf 3178869)) (node (node (lf 26940786663461) (lf 15838576673) (lf 26940786663461) (lf 26940786663461)) (node (lf 1695943) (lf 13153894438) (lf 1695943) (lf 1695943)) (lf 1144052860663513306) (lf 819744752580083736))) (node (node (node (lf 92369178460297) (lf 927836086473351212) (lf 92369178460297) (lf 92369178460297)) (node (lf 64325524299827) (lf 8781695088973470040072) (lf 64325524299827) (lf 64325524299827)) (node (lf 16846119067) (lf 1126035154961088562) (lf 16846119067) (lf 16846119067)) (lf 3293467)) (node (node (lf 79724190736521) (lf 1117002669690388552) (lf 79724190736521) (lf 79724190736521)) (node (lf 12685107381) (lf 891790796242960398) (lf 12685107381) (lf 12685107381)) (lf 139104396091565) (lf 3457353)) (node (node (lf 981886983818403978) (lf 9150404799263056248856) (lf 981886983818403978) (lf 981886983818403978)) (node (lf 118211393167559) (lf 127553684439066) (lf 118211393167559) (lf 118211393167559)) (lf 1135041812513849524) (lf 3342715)) (node (node (lf 128105521160357) (lf 5534662808028219293704) (lf 128105521160357) (lf 128105521160357)) (node (lf 5436416017) (lf 945864778902454310) (lf 5436416017) (lf 5436416017)) (lf 139105000063164) (lf 837755297094647836))) (node (node (node (lf 1155085) (lf 1080959575597277230) (lf 1155085) (lf 1155085)) (node (lf 30239992635415) (lf 7231862344203410636812) (lf 30239992635415) (lf 30239992635415)) (node (lf 2089179) (lf 9076870056433054236754) (lf 2089179) (lf 2089179)) (lf 3211559)) (node (node (lf 30238650343447) (lf 1080980469741125716) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309023) (lf 90170020102166) (lf 4228309023) (lf 4228309023)) (lf 69826438094895) (lf 3440987)) (node (node (lf 10671579279) (lf 6863008537417445982238) (lf 10671579279) (lf 10671579279)) (node (lf 128106595147913) (lf 882795691481808932) (lf 128106595147913) (lf 128106595147913)) (lf 1117028513516011702) (lf 95668450910254)) (node (node (lf 103915460010125) (lf 7305586267904576503816) (lf 103915460010125) (lf 103915460010125)) (node (lf 64327403610195) (lf 16375513138) (lf 64327403610195) (lf 64327403610195)) (lf 1056893) (lf 810737553727979550))) (node (node (node (lf 112711552966797) (lf 1144013272338382900) (lf 112711552966797) (lf 112711552966797)) (node (lf 3825541145) (lf 137448349712396) (lf 3825541145) (lf 3825541145)) (lf 66528037642313) (lf 3162419)) (node (node (lf 963870386419859607) (lf 1135039058432458864) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 466993) (lf 108861718052886) (lf 466993) (lf 466993)) (lf 132507192107241) (lf 3178857)) (node (node (lf 29139809902597) (lf 9530515470) (lf 29139809902597) (lf 29139809902597)) (node (lf 1679437) (lf 1044925280483164196) (lf 1679437) (lf 1679437)) (lf 136905574121656) (lf 927831143100301328)) (node (node (lf 130854635831471) (lf 8560027915313891016712) (lf 130854635831471) (lf 130854635831471)) (node (lf 12617969311018801217558) (lf 135253218738246) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3482023) (lf 1134996726899245086)))) (node (node (node (node (lf 40133852274697) (lf 1116985077504344104) (lf 40133852274697) (lf 40133852274697)) (node (lf 16174686381) (lf 135249057988616) (lf 16174686381) (lf 16174686381)) (node (lf 5973385241) (lf 135256305746036) (lf 5973385241) (lf 5973385241)) (lf 3211543)) (node (node (lf 113811198713999) (lf 1080966176089964602) (lf 113811198713999) (lf 113811198713999)) (node (lf 138001528610971) (lf 1098956382188912654) (lf 138001528610971) (lf 138001528610971)) (lf 1941613) (lf 3547567)) (node (node (lf 10404369013426366930954) (lf 8043483061248158040088) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 117111747322053) (lf 8781596017478249103382) (lf 117111747322053) (lf 117111747322053)) (lf 1675407239156768852) (lf 3211639)) (node (node (lf 57727649128487) (lf 16509837430) (lf 57727649128487) (lf 57727649128487)) (node (lf 1695887) (lf 15838576678) (lf 1695887) (lf 1695887)) (lf 1144052310303523002) (lf 927831143637172248))) (node (node (node (lf 900812294652559497) (lf 1116987276527599660) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 11363716799950966136868) (lf 6051171644292049518604) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 16846119067) (lf 9224263857341322543172) (lf 16846119067) (lf 16846119067)) (lf 3359007)) (node (node (lf 96766755192972) (lf 1135019267223158860) (lf 96766755192972) (lf 96766755192972)) (node (lf 12685058221) (lf 9002902898769591320590) (lf 12685058221) (lf 12685058221)) (lf 138554573168812) (lf 3539277)) (node (node (lf 10478164998020239958028) (lf 6862900449926877265948) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 14362984647) (lf 135250265948186) (lf 14362984647) (lf 14362984647)) (lf 69827109511223) (lf 3441021)) (node (node (lf 1044936280432255140) (lf 78074452492296) (lf 1044936280432255140) (lf 1044936280432255140)) (node (lf 1522263958689046594) (lf 1108000964973576230) (lf 1522263958689046594) (lf 1522263958689046594)) (lf 14093889002893577470014) (lf 954852741669879836))) (node (node (node (lf 81000833945388945089052676) (lf 1144009973803499566) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 135802102669463) (lf 891789696731234316) (lf 135802102669463) (lf 135802102669463)) (lf 1761439) (lf 3326247)) (node (node (lf 1252030385236410391) (lf 981902377450422358) (lf 1252030385236410391) (lf 1252030385236410391)) (node (lf 8523341855) (lf 8781388851895389683734) (lf 8523341855) (lf 8523341855)) (lf 140203907735727) (lf 3408225)) (node (node (lf 270367) (lf 8855364989270316662824) (lf 270367) (lf 270367)) (node (lf 1044945627757707400) (lf 1107975676205776932) (lf 1044945627757707400) (lf 1044945627757707400)) (lf 66528440393833) (lf 734173610343907344)) (node (node (lf 1062952877965025444) (lf 9002686722688942260232) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 64327403610181) (lf 115461874925636) (lf 64327403610181) (lf 64327403610181)) (lf 3187075) (lf 900809546275553310))) (node (node (node (lf 1171471) (lf 918834390481076278) (lf 1171471) (lf 1171471)) (node (lf 12416639145) (lf 8560235083095773691916) (lf 12416639145) (lf 12416639145)) (lf 1621361844068098120) (lf 3309875)) (node (node (lf 10330573028833030774806) (lf 1144050655733727352) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564857) (lf 130851950936086) (lf 1564857) (lf 1564857)) (lf 132507124990184) (lf 3359083)) (node (node (lf 10773132750418740527108) (lf 11006148641) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12249124504285802504204) (lf 7748524313849688014884) (lf 12249124504285802504204) (lf 12249124504285802504204)) (lf 68727732002875) (lf 1080953530431176720)) (node (node (lf 1450033) (lf 74770146443272) (lf 1450033) (lf 1450033)) (node (lf 16577650899) (lf 130855977467986) (lf 16577650899) (lf 16577650899)) (lf 3211529) (lf 774711505823563816))))) (node (node (node (node (node (lf 1335435) (lf 819747502097350696) (lf 1335435) (lf 1335435)) (node (lf 3288702993) (lf 1071931485487153160) (lf 3288702993) (lf 3288702993)) (node (lf 16577650887) (lf 130857453863016) (lf 16577650887) (lf 16577650887)) (lf 3244301)) (node (node (lf 43432789794827) (lf 1080963977066709046) (lf 43432789794827) (lf 43432789794827)) (node (lf 16711622837) (lf 693632410490978318) (lf 16711622837) (lf 16711622837)) (lf 136905372803241) (lf 3391803)) (node (node (lf 101165338640520) (lf 5829855753602429288464) (lf 101165338640520) (lf 101165338640520)) (node (lf 104466222612656) (lf 945838390623223830) (lf 104466222612656) (lf 104466222612656)) (lf 16846332147) (lf 3285391)) (node (node (lf 98967590576290) (lf 409633) (lf 98967590576290) (lf 98967590576290)) (node (lf 130305886822541) (lf 9076743930354720194596) (lf 130305886822541) (lf 130305886822541)) (lf 67627146502203) (lf 734172511369134104))) (node (node (node (lf 9740205152083120300036) (lf 783720897659125804) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 1378131176279400482) (lf 1071931485487251464) (lf 1378131176279400482) (lf 1378131176279400482)) (node (lf 12765696388745191374874) (lf 945864778902454322) (lf 12765696388745191374874) (lf 12765696388745191374874)) (lf 3408153)) (node (node (lf 927837191354318991) (lf 1144016570873266234) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 4094124085) (lf 115458251046926) (lf 4094124085) (lf 4094124085)) (lf 62129722466349) (lf 3342661)) (node (node (lf 120407060603019) (lf 6862900447727854010392) (lf 120407060603019) (lf 120407060603019)) (node (lf 14228750533) (lf 90170288537626) (lf 14228750533) (lf 14228750533)) (lf 139104933028053) (lf 3375481)) (node (node (lf 57727649128457) (lf 6051162634893771505672) (lf 57727649128457) (lf 57727649128457)) (node (lf 5436465229) (lf 107756703334438) (lf 5436465229) (lf 5436465229)) (lf 114852675792889672121417788) (lf 1134996726496591896))) (node (node (node (lf 1812062219) (lf 837765199141748782) (lf 1812062219) (lf 1812062219)) (node (lf 16443154597) (lf 82472767504396) (lf 16443154597) (lf 16443154597)) (node (lf 8389369941) (lf 9224444002425929318470) (lf 8389369941) (lf 8389369941)) (lf 3522847)) (node (node (lf 14295670937) (lf 1117005965339246659) (lf 14295670937) (lf 14295670937)) (node (lf 16980091037) (lf 9076743918260092289038) (lf 16980091037) (lf 16980091037)) (lf 62129856929839) (lf 3277139)) (node (node (lf 17044242358287) (lf 7822338307344378200092) (lf 17044242358287) (lf 17044242358287)) (node (lf 57729796874311) (lf 7305793443383040573466) (lf 57729796874311) (lf 57729796874311)) (lf 1684415537855774774) (lf 3383707)) (node (node (lf 33538124849165) (lf 9002650693891923230728) (lf 33538124849165) (lf 33538124849165)) (node (lf 1089990970954121427) (lf 1126035154961088550) (lf 1089990970954121427) (lf 1089990970954121427)) (lf 17114816751) (lf 1144003926019784732))) (node (node (node (lf 95117487743115) (lf 918833290969448500) (lf 95117487743115) (lf 95117487743115)) (node (lf 135252682399894) (lf 108861046964236) (lf 135252682399894) (lf 135252682399894)) (lf 12987084339227268874272) (lf 3522857)) (node (node (lf 100615985504407) (lf 1144031961552699459) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292335) (lf 945838390623125526) (lf 12819292335) (lf 12819292335)) (lf 139654017433774) (lf 3539297)) (node (node (lf 303139) (lf 9371927876426256826426) (lf 303139) (lf 303139)) (node (lf 14698520715) (lf 127554355527716) (lf 14698520715) (lf 14698520715)) (lf 136905775554745) (lf 783715955024183312)) (node (node (lf 26941189316623) (lf 8559982879317617229832) (lf 26941189316623) (lf 26941189316623)) (node (lf 16443416773) (lf 135253084520516) (lf 16443416773) (lf 16443416773)) (lf 3260675) (lf 954849988058832926)))) (node (node (node (node (lf 4630585349) (lf 918826693899681832) (lf 4630585349) (lf 4630585349)) (node (lf 7583703057) (lf 107761266884616) (lf 7583703057) (lf 7583703057)) (node (lf 1108003719927611542) (lf 130857722298476) (lf 1108003719927611542) (lf 1108003719927611542)) (lf 3211535)) (node (node (lf 9961593097067841052682) (lf 900822190994817082) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 1531963) (lf 90169483231246) (lf 1531963) (lf 1531963)) (lf 136355549880488) (lf 3350935)) (node (node (lf 50031738724379) (lf 7379400270195359711248) (lf 50031738724379) (lf 50031738724379)) (node (lf 1613893) (lf 9076680872263355498518) (lf 1613893) (lf 1613893)) (lf 16846315731) (lf 3482023)) (node (node (lf 1324087979945549858) (lf 13288611910) (lf 1324087979945549858) (lf 1324087979945549858)) (node (lf 61028197523471) (lf 9076897052742051069988) (lf 61028197523471) (lf 61028197523471)) (lf 139105067229371) (lf 783715955561054232))) (node (node (node (lf 110511187435657) (lf 837764093187670060) (lf 110511187435657) (lf 110511187435657)) (node (lf 31339638579237) (lf 8560172030501967134728) (lf 31339638579237) (lf 31339638579237)) (node (lf 14698569883) (lf 1108000964973576242) (lf 14698569883) (lf 14698569883)) (lf 3522841)) (node (node (lf 82209907429036952849072140) (lf 963880282359513160) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 4094074909) (lf 134149948997646) (lf 4094074909) (lf 4094074909)) (lf 13429734148749316948012) (lf 3260743)) (node (node (lf 837756402579759242) (lf 6715425574329711493144) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 1468216364308684866) (lf 107762474844186) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 1135043461982863572) (lf 3187075)) (node (node (lf 97318121808009) (lf 7231754255613330292744) (lf 97318121808009) (lf 97318121808009)) (node (lf 5436448841) (lf 1044942872669356070) (lf 5436448841) (lf 5436448841)) (lf 139105067180221) (lf 783715955829489692))) (node (node (node (lf 10403045515) (lf 963865988708352046) (lf 10403045515) (lf 10403045515)) (node (lf 31339772796951) (lf 7748326142271943819276) (lf 31339772796951) (lf 31339772796951)) (node (lf 8389369885) (lf 9003074072938827055186) (lf 8389369885) (lf 8389369885)) (lf 3309861)) (node (node (lf 14228553880) (lf 1144027563506122819) (lf 14228553880) (lf 14228553880)) (node (lf 4228341791) (lf 7305604289999667413014) (lf 4228341791) (lf 4228341791)) (lf 69826438324303) (lf 3359063)) (node (node (lf 10551816850933027094542) (lf 6715398556030482104350) (lf 10551816850933027094542) (lf 10551816850933027094542)) (node (lf 99135754527527676485861384) (lf 8781596019677272358938) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 136905775308983) (lf 3506559)) (node (node (lf 97318390243469) (lf 82472499068936) (lf 97318390243469) (lf 97318390243469)) (node (lf 133055538446547) (lf 15570108466) (lf 133055538446547) (lf 133055538446547)) (lf 17114783935) (lf 774706001822973982))) (node (node (node (lf 95118293082253) (lf 981883685752750132) (lf 95118293082253) (lf 95118293082253)) (node (lf 3825639465) (lf 130851279847436) (lf 3825639465) (lf 3825639465)) (lf 1990819) (lf 3522861)) (node (node (lf 100066162573463) (lf 1144034160575987779) (lf 100066162573463) (lf 100066162573463)) (node (lf 17114325167) (lf 1107967979624382486) (lf 17114325167) (lf 17114325167)) (lf 111225898279995991998988336) (lf 3260771)) (node (node (lf 1351717) (lf 1044909887320236040) (lf 1351717) (lf 1351717)) (node (lf 13826097290) (lf 135250937036836) (lf 13826097290) (lf 13826097290)) (lf 1121531563521933496) (lf 819744752043212816)) (node (node (lf 131403519221903) (lf 7231862342004387381256) (lf 131403519221903) (lf 131403519221903)) (node (lf 47834326425623) (lf 129755660517446) (lf 47834326425623) (lf 47834326425623)) (lf 3350935) (lf 1080950779504255006)))) (node (node (node (node (lf 1122313) (lf 981877088682983464) (lf 1122313) (lf 1122313)) (node (lf 16174686383) (lf 129751499767816) (lf 16174686383) (lf 16174686383)) (node (lf 5973401625) (lf 134156391448686) (lf 5973401625) (lf 5973401625)) (lf 3457297)) (node (node (lf 113809185431691) (lf 963872585778118714) (lf 113809185431691) (lf 113809185431691)) (node (lf 67623924949019) (lf 882783596853903374) (lf 67623924949019) (lf 67623924949019)) (lf 8255283307) (lf 3473729)) (node (node (lf 50031738707979) (lf 6862891440528599253016) (lf 50031738707979) (lf 50031738707979)) (node (lf 11953832472922519257092) (lf 9002902903167637831702) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 68727597867061) (lf 3277173)) (node (node (lf 22542605918217) (lf 15972810785) (lf 22542605918217) (lf 22542605918217)) (node (lf 16040714439) (lf 13288128550) (lf 16040714439) (lf 16040714439)) (lf 1144052860663513274) (lf 837759151089598488))) (node (node (node (lf 109961364504713) (lf 963864889196724268) (lf 109961364504713) (lf 109961364504713)) (node (lf 64324987412517) (lf 9003056017858387312648) (lf 64324987412517) (lf 64324987412517)) (node (lf 16846119123) (lf 7748524331441874059332) (lf 16846119123) (lf 16846119123)) (lf 3375389)) (node (node (lf 97316511015049) (lf 1117002666804314179) (lf 97316511015049) (lf 97316511015049)) (node (lf 12685107373) (lf 9076680867865308987406) (lf 12685107373) (lf 12685107373)) (lf 132507057627309) (lf 3539273)) (node (node (lf 981886983952621706) (lf 9150548914451132366872) (lf 981886983952621706) (lf 981886983952621706)) (node (lf 117661570236615) (lf 129752707727386) (lf 117661570236615) (lf 117661570236615)) (lf 1135043461982617780) (lf 3375485)) (node (node (lf 128104447385737) (lf 5682236760618164142088) (lf 128104447385737) (lf 128104447385737)) (node (lf 7583965201) (lf 1062958370958917670) (lf 7583965201) (lf 7583965201)) (lf 139104597409980) (lf 900809546141335580))) (node (node (node (lf 42334217674763) (lf 1116988376039227438) (lf 42334217674763) (lf 42334217674763)) (node (lf 65424633258023) (lf 8707601870102859120652) (lf 65424633258023) (lf 65424633258023)) (node (lf 1794207) (lf 9003083092232709718120) (lf 1794207) (lf 1794207)) (lf 3227943)) (node (node (lf 47830836387863) (lf 1080980466318344259) (lf 47830836387863) (lf 47830836387863)) (node (lf 8523341879) (lf 738672805616582678) (lf 8523341879) (lf 8523341879)) (lf 13503584177088541573198) (lf 3490139)) (node (node (lf 10671546511) (lf 9371783745845017919518) (lf 10671546511) (lf 10671546511)) (node (lf 128106595131529) (lf 891802890870767652) (lf 128106595131529) (lf 128106595131529)) (lf 1144050661371592886) (lf 98966985793588)) (node (node (lf 130304812884133) (lf 7748308125674411048968) (lf 130304812884133) (lf 130304812884133)) (node (lf 51132995625029) (lf 16509747250) (lf 51132995625029) (lf 51132995625029)) (lf 1056889) (lf 819744752982736926))) (node (node (node (lf 918820095555379338) (lf 1144013269854871604) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 8120639529) (lf 7305793435686459179020) (lf 8120639529) (lf 8120639529)) (lf 66528037642281) (lf 3195187)) (node (node (lf 117659959279767) (lf 1135039055815114819) (lf 117659959279767) (lf 117659959279767)) (node (lf 401441) (lf 115458787917846) (lf 401441) (lf 401441)) (lf 132507192107185) (lf 3211625)) (node (node (lf 10773132750418941878306) (lf 10066599958) (lf 10773132750418941878306) (lf 10773132750418941878306)) (node (lf 44535388872717) (lf 1071946878650040356) (lf 44535388872717) (lf 44535388872717)) (lf 2056315) (lf 954852740864573456)) (node (node (lf 130853696299150) (lf 8781388844198808289288) (lf 130853696299150) (lf 130853696299150)) (node (lf 12618104419557713788950) (lf 137452242026566) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 3514795) (lf 1134993975838007326)))) (node (node (node (node (lf 40134926016521) (lf 1116985074618228776) (lf 40134926016521) (lf 40134926016521)) (node (lf 11879653521) (lf 137448081276936) (lf 11879653521) (lf 11879653521)) (node (lf 5973286937) (lf 137455329034356) (lf 5973286937) (lf 5973286937)) (lf 3277079)) (node (node (lf 113811198828687) (lf 1116994973108994106) (lf 113811198828687) (lf 113811198828687)) (node (lf 104466222637210) (lf 1107963581577871374) (lf 104466222637210) (lf 104466222637210)) (lf 68726792478797) (lf 3178821)) (node (node (lf 10404369013426501148682) (lf 9297861658262689251352) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 116561924391109) (lf 9076743922658138800150) (lf 116561924391109) (lf 116561924391109)) (lf 1675407239156768820) (lf 3252619)) (node (node (lf 31338833174537) (lf 16778215457) (lf 31338833174537) (lf 31338833174537)) (node (lf 16040714383) (lf 15972810790) (lf 16040714383) (lf 16040714383)) (lf 2072701) (lf 954852741401444376))) (node (node (node (lf 900812294652559497) (lf 1116987273641484332) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 12416622757) (lf 639588115450806284) (lf 12416622757) (lf 12416622757)) (node (lf 6241869909) (lf 9003056051943247773766) (lf 6241869909) (lf 6241869909)) (lf 3408159)) (node (node (lf 96766755192968) (lf 1144026466477916236) (lf 96766755192968) (lf 96766755192968)) (node (lf 12685058205) (lf 9076689875064563744782) (lf 12685058205) (lf 12685058205)) (lf 131957301805228) (lf 3457359)) (node (node (lf 10537361549) (lf 9150296715071022415900) (lf 10537361549) (lf 10537361549)) (node (lf 1646665) (lf 137449289236506) (lf 1646665) (lf 1646665)) (lf 66528440148023) (lf 3473789)) (node (node (lf 1044931881915941000) (lf 639585917232857096) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 1522266157712302146) (lf 1071984262045827110) (lf 1522266157712302146) (lf 1522266157712302146)) (lf 14093889002893577404478) (lf 963859940924637212))) (node (node (node (lf 81000834017446539126980612) (lf 1144009971319988270) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 135802505322647) (lf 945832893064986636) (lf 135802505322647) (lf 135802505322647)) (lf 2089167) (lf 3408169)) (node (node (lf 1252047977422454807) (lf 1080981569252753494) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 12819325111) (lf 9076536757075279380502) (lf 12819325111) (lf 12819325111)) (lf 140203773255855) (lf 3440993)) (node (node (lf 270365) (lf 9372026945722454507560) (lf 270365) (lf 270365)) (node (lf 127556839325832) (lf 11006263332) (lf 127556839325832) (lf 127556839325832)) (lf 113643749955258445950943288) (lf 711647910458277904)) (node (node (lf 1062946280693858444) (lf 9076473698983914684424) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 12544308438262711230532) (lf 127556503011396) (lf 12544308438262711230532) (lf 12544308438262711230532)) (lf 3195139) (lf 918823944785068062))) (node (node (node (lf 25840603766799) (lf 927841589735833654) (lf 25840603766799) (lf 25840603766799)) (node (lf 12416639129) (lf 9076897039547911536652) (lf 12416639129) (lf 12416639129)) (lf 1621361844068098088) (lf 3326259)) (node (node (lf 84628054252200188107210760) (lf 1144050653250650179) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564849) (lf 134150485868566) (lf 1564849) (lf 1564849)) (lf 132507124990128) (lf 3457387)) (node (node (lf 99517413531813) (lf 11006910500) (lf 99517413531813) (lf 99517413531813)) (node (lf 100344827939109294114897932) (lf 8560181053094384680996) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 68727731871803) (lf 1080943082922860560)) (node (node (lf 3288719405) (lf 882780298319020040) (lf 3288719405) (lf 3288719405)) (node (lf 14430134423) (lf 134154512400466) (lf 14430134423) (lf 14430134423)) (lf 3260681) (lf 774711499381112872))))) (node (node (node (node (node (lf 1327242) (lf 837761900606865448) (lf 1327242) (lf 1327242)) (node (lf 7583703085) (lf 1098953083654029320) (lf 7583703085) (lf 7583703085)) (node (lf 14430036119) (lf 134155988795496) (lf 14430036119) (lf 14430036119)) (lf 3293453)) (node (node (lf 43433863536651) (lf 1116992774085738550) (lf 43433863536651) (lf 43433863536651)) (node (lf 12416524441) (lf 84671925010446) (lf 12416524441) (lf 12416524441)) (lf 132506789159081) (lf 3440955)) (node (node (lf 1269787) (lf 7822104113566684741648) (lf 1269787) (lf 1269787)) (node (lf 565315) (lf 1071939182068645910) (lf 565315) (lf 565315)) (lf 16443662547) (lf 3375473)) (node (node (lf 30239724216359) (lf 13153894433) (lf 30239724216359) (lf 30239724216359)) (node (lf 129756131000460) (lf 8781695104366632828964) (lf 129756131000460) (lf 129756131000460)) (lf 13946306041455445884986) (lf 734173610880778264))) (node (node (node (lf 9740205152083657170948) (lf 810742501865848876) (lf 9740205152083657170948) (lf 9740205152083657170948)) (node (lf 1378133375302656034) (lf 1107960283043086344) (lf 1378133375302656034) (lf 1378133375302656034)) (node (lf 1558312547454246938) (lf 1044943972181000242) (lf 1558312547454246938) (lf 1558312547454246938)) (lf 3424537)) (node (node (lf 927837191354310794) (lf 918844286085726280) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124077) (lf 127552879132686) (lf 4094124077) (lf 4094124077)) (lf 68726792233005) (lf 3162439)) (node (node (lf 120409073885339) (lf 8043492068447412797464) (lf 120409073885339) (lf 120409073885339)) (node (lf 1630279) (lf 10335076378) (lf 1630279) (lf 1630279)) (lf 139104933028021) (lf 3424633)) (node (node (lf 89464347826477860678582308) (lf 630578717172793352) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (node (lf 5436465225) (lf 108856349179942) (lf 5436465225) (lf 5436465225)) (lf 114852675792886373586534460) (lf 1144003925751349272))) (node (node (node (lf 9597722763) (lf 900815593925050414) (lf 9597722763) (lf 9597722763)) (node (lf 1098981675520925860) (lf 6051225687487578062860) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 6241820701) (lf 8781695129655400267858) (lf 6241820701) (lf 6241820701)) (lf 3178789)) (node (node (lf 14295670941) (lf 1135020366734786638) (lf 14295670941) (lf 14295670941)) (node (lf 1564735) (lf 9224317870850037137422) (lf 1564735) (lf 1564735)) (lf 69826572574799) (lf 3293523)) (node (node (lf 34636696870935) (lf 9298077833243826683932) (lf 34636696870935) (lf 34636696870935)) (node (lf 57729259986953) (lf 8781541976481743814682) (lf 57729259986953) (lf 57729259986953)) (lf 140204444672243) (lf 3408255)) (node (node (lf 59926403915789) (lf 5682272789415183171592) (lf 59926403915789) (lf 59926403915789)) (node (lf 119861130461395) (lf 13153894450) (lf 119861130461395) (lf 119861130461395)) (lf 140204578824383) (lf 1144000075715338268))) (node (node (node (lf 112709673787531) (lf 927840490224205876) (lf 112709673787531) (lf 112709673787531)) (node (lf 1515577) (lf 115458116829196) (lf 1515577) (lf 1515577)) (lf 876611) (lf 3375405)) (node (node (lf 118208171548823) (lf 1080983764853276739) (lf 118208171548823) (lf 118208171548823)) (node (lf 12819292319) (lf 1044917583901671446) (lf 12819292319) (lf 12819292319)) (lf 1974385) (lf 3162467)) (node (node (lf 319523) (lf 9298113888429124780108) (lf 319523) (lf 319523)) (node (lf 14698537099) (lf 129753378816036) (lf 14698537099) (lf 14698537099)) (lf 136905775456441) (lf 783705504496336912)) (node (node (lf 34637770711055) (lf 738665108229881864) (lf 34637770711055) (lf 34637770711055)) (node (lf 134154714497220) (lf 137452107808836) (lf 134154714497220) (lf 134154714497220)) (lf 3293443) (lf 963859941058854942)))) (node (node (node (node (lf 2483134469) (lf 927833893154439208) (lf 2483134469) (lf 2483134469)) (node (lf 11879702701) (lf 108860778528776) (lf 11879702701) (lf 11879702701)) (node (lf 5973401685) (lf 134156257230956) (lf 5973401685) (lf 5973401685)) (lf 3244303)) (node (node (lf 9961593105863934074890) (lf 927843788759089210) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 33539064487963) (lf 7748371179367729233934) (lf 33539064487963) (lf 33539064487963)) (lf 131957033337000) (lf 3375425)) (node (node (lf 32437673615371) (lf 7600761199080276983824) (lf 32437673615371) (lf 32437673615371)) (node (lf 46734412161093) (lf 8560181045397803286550) (lf 46734412161093) (lf 46734412161093)) (lf 1126035163149394130) (lf 3506545)) (node (node (lf 1324087980348203042) (lf 14093533217) (lf 1324087980348203042) (lf 1324087980348203042)) (node (lf 1504246261309030414) (lf 9224480012531250675748) (lf 1504246261309030414) (lf 1504246261309030414)) (lf 139105067032763) (lf 783709902542848024))) (node (node (node (lf 110512261177481) (lf 900814494413422636) (lf 110512261177481) (lf 110512261177481)) (node (lf 64325255864371) (lf 9224263824355973709832) (lf 64325255864371) (lf 64325255864371)) (node (lf 2056411) (lf 1071984262045827122) (lf 2056411) (lf 2056411)) (lf 3244315)) (node (node (lf 82209907429036952849072136) (lf 1080973872671359048) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8389107765) (lf 135249460641806) (lf 8389107765) (lf 8389107765)) (lf 13429788191944845393964) (lf 3293511)) (node (node (lf 981871590655615114) (lf 7896017195049270280216) (lf 981871590655615114) (lf 981871590655615114)) (node (lf 1468220762355195970) (lf 108861986488346) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 1135043461982863540) (lf 3219847)) (node (node (lf 128104984289445) (lf 7305541231908302716936) (lf 128104984289445) (lf 128104984289445)) (node (lf 7583965261) (lf 1071964470836232230) (lf 7583965261) (lf 7583965261)) (lf 139105000128748) (lf 819744752848519196))) (node (node (node (lf 1171595) (lf 981880387217866798) (lf 1171595) (lf 1171595)) (node (lf 34638307680295) (lf 90169349013516) (lf 34638307680295) (lf 34638307680295)) (node (lf 1794263) (lf 9076861049233799479378) (lf 1794263) (lf 1794263)) (lf 3326245)) (node (node (lf 14228553884) (lf 963886879429279828) (lf 14228553884) (lf 14228553884)) (node (lf 8523341883) (lf 9076491721079005593622) (lf 8523341883) (lf 8523341883)) (lf 69826438324271) (lf 3424599)) (node (node (lf 87421577519247) (lf 6715425577628246376478) (lf 87421577519247) (lf 87421577519247)) (node (lf 128106595147973) (lf 11006165028) (lf 128106595147973) (lf 128106595147973)) (lf 1144050661371822294) (lf 3539327)) (node (node (lf 130304007577765) (lf 675614714251886600) (lf 130304007577765) (lf 130304007577765)) (node (lf 1744981) (lf 15838576690) (lf 1744981) (lf 1744981)) (lf 1148555360443678910) (lf 783715955963707422))) (node (node (node (lf 112710479126669) (lf 1080962877555081268) (lf 112710479126669) (lf 112710479126669)) (node (lf 3825639449) (lf 134149814779916) (lf 3825639449) (lf 3825639449)) (lf 1982626) (lf 3359023)) (node (node (lf 117658348617879) (lf 1117024659922944112) (lf 117658348617879) (lf 117658348617879)) (node (lf 9371806279240076607646) (lf 10066739222) (lf 9371806279240076607646) (lf 9371806279240076607646)) (lf 111225898279995991730552880) (lf 3309923)) (node (node (lf 29140078370853) (lf 9395511308) (lf 29140078370853) (lf 29140078370853)) (node (lf 14631403658) (lf 137449960325156) (lf 14631403658) (lf 14631403658)) (lf 136905708437688) (lf 837759150552727568)) (node (node (lf 131404458745999) (lf 7305649318299359805448) (lf 131404458745999) (lf 131404458745999)) (node (lf 65426781003799) (lf 130855172161606) (lf 65426781003799) (lf 65426781003799)) (lf 3416479) (lf 1116982328389730334)))) (node (node (node (node (lf 40134925950981) (lf 1080956280485314600) (lf 40134925950981) (lf 40134925950981)) (node (lf 11879686313) (lf 130851011411976) (lf 11879686313) (lf 11879686313)) (node (lf 5973385289) (lf 135255903092846) (lf 5973385289) (lf 5973385289)) (lf 3490065)) (node (node (lf 96217938927759) (lf 981886984287633466) (lf 96217938927759) (lf 96217938927759)) (node (lf 11585104751533025091610) (lf 945833992576614414) (lf 11585104751533025091610) (lf 11585104751533025091610)) (lf 8255299691) (lf 3506497)) (node (node (lf 10404224882845128286218) (lf 7379400274593406222360) (lf 10404224882845128286218) (lf 10404224882845128286218)) (node (lf 11953868501719538221060) (lf 9076689879462610255894) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 66528305913909) (lf 3309941)) (node (node (lf 57727112241189) (lf 16375513121) (lf 57727112241189) (lf 57727112241189)) (node (lf 13893165199) (lf 14093533222) (lf 13893165199) (lf 13893165199)) (lf 1144052860663316666) (lf 900809545872900120))) (node (node (node (lf 109962438246537) (lf 981879287706239020) (lf 109962438246537) (lf 109962438246537)) (node (lf 11363464596172608782372) (lf 9076842994153359736840) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 14698569883) (lf 8781541999571487998020) (lf 14698569883) (lf 14698569883)) (lf 3391773)) (node (node (lf 97316510998665) (lf 1135017068199903304) (lf 97316510998665) (lf 97316510998665)) (node (lf 12685107357) (lf 8560181040999756775438) (lf 12685107357) (lf 12685107357)) (lf 139104127393965) (lf 3391821)) (node (node (lf 1286173) (lf 9150566928849641881624) (lf 1286173) (lf 1286173)) (node (lf 13826064583) (lf 130852219371546) (lf 13826064583) (lf 13826064583)) (lf 2023543) (lf 3391869)) (node (node (lf 128105521160329) (lf 6051171642093026263048) (lf 128105521160329) (lf 128105521160329)) (node (lf 1728595) (lf 1098987168514752550) (lf 1728595) (lf 1728595)) (lf 2089087) (lf 918823944650850332))) (node (node (node (lf 42334217707533) (lf 1116988373153112110) (lf 42334217707533) (lf 42334217707533)) (node (lf 65424633258007) (lf 9395552268) (lf 65424633258007) (lf 65424633258007)) (lf 1761487) (lf 3260711)) (node (node (lf 47832447000599) (lf 1135023665269669972) (lf 47832447000599) (lf 47832447000599)) (node (lf 4228243487) (lf 7305649325995941199894) (lf 4228243487) (lf 4228243487)) (lf 13503521126143666798638) (lf 3318163)) (node (node (lf 12819095703) (lf 9371927861033094037534) (lf 12819095703) (lf 12819095703)) (node (lf 127556839325892) (lf 945846087204519972) (lf 127556839325892) (lf 127556839325892)) (lf 1144050111280234678) (lf 734170311808974864)) (node (node (lf 130303739076749) (lf 8559964864919107715080) (lf 130303739076749) (lf 130303739076749)) (node (lf 64327672045651) (lf 16778215474) (lf 64327672045651) (lf 64327672045651)) (lf 1056881) (lf 837759151492251678))) (node (node (node (lf 918828891648401546) (lf 837769597188259894) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 8120639513) (lf 7748515293456293724172) (lf 8120639513) (lf 8120639513)) (lf 62129453998121) (lf 3227955)) (node (node (lf 1253401) (lf 1144046257687216240) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 127553416003606) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 132507192074417) (lf 3309929)) (node (node (lf 10773096719422698307588) (lf 10067386390) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 51132458639373) (lf 8560172045895129923620) (lf 51132458639373) (lf 51132458639373)) (lf 69827377979483) (lf 954842291477438480)) (node (node (lf 1071961176731410574) (lf 9076536749378697986056) (lf 1071961176731410574) (lf 1071961176731410574)) (node (lf 12618104419557713690646) (lf 127557442535506) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 3547567) (lf 1144003926154002462)))) (node (node (node (node (lf 40134926082057) (lf 1134999476013858856) (lf 40134926082057) (lf 40134926082057)) (node (lf 16174686377) (lf 882780298319118344) (lf 16174686377) (lf 16174686377)) (node (lf 8120901657) (lf 137455463252086) (lf 8120901657) (lf 8120901657)) (lf 3293463)) (node (node (lf 783713206245908618) (lf 1116994970222878778) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 137451705696443) (lf 9529868302) (lf 137451705696443) (lf 137451705696443)) (lf 68726792478765) (lf 3195205)) (node (node (lf 87421711769739) (lf 6198817661073102192664) (lf 87421711769739) (lf 87421711769739)) (node (lf 116561924391109) (lf 9076870023447705403414) (lf 116561924391109) (lf 116561924391109)) (lf 1675405039931916340) (lf 3277175)) (node (node (lf 57728185999399) (lf 16778272890) (lf 57728185999399) (lf 57728185999399)) (node (lf 16040714439) (lf 16375513126) (lf 16040714439) (lf 16040714439)) (lf 68727732084845) (lf 963859940656201752))) (node (node (node (lf 1138699) (lf 1144008874291871788) (lf 1138699) (lf 1138699)) (node (lf 16443187381) (lf 78074720927756) (lf 16443187381) (lf 16443187381)) (node (lf 6241869901) (lf 8781713137456840015942) (lf 6241869901) (lf 6241869901)) (lf 3440927)) (node (node (lf 96766755176584) (lf 981897974504865859) (lf 96766755176584) (lf 96766755176584)) (node (lf 16980091061) (lf 9224263827654508593166) (lf 16980091061) (lf 16980091061)) (lf 138554371571884) (lf 3162451)) (node (node (lf 12684861581) (lf 9297870667660967264284) (lf 12684861581) (lf 12684861581)) (node (lf 48933166964805) (lf 891797393312727066) (lf 48933166964805) (lf 48933166964805)) (lf 69826975031351) (lf 3506557)) (node (node (lf 1044936279962452104) (lf 7305550239107557474312) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 1522266157846519874) (lf 1099009158747635750) (lf 1522266157846519874) (lf 1522266157846519874)) (lf 14093889002893308969022) (lf 1080953531236483100))) (node (node (node (lf 81000834017453136196747268) (lf 819754099167117364) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 104465954168982) (lf 1098955282677284876) (lf 104465954168982) (lf 104465954168982)) (lf 1695903) (lf 3424553)) (node (node (lf 10256777044239291973655) (lf 1117010366271782998) (lf 10256777044239291973655) (lf 10256777044239291973655)) (node (lf 12819325103) (lf 10066640918) (lf 12819325103) (lf 12819325103)) (lf 139654084813006) (lf 3473761)) (node (node (lf 270361) (lf 7896026217641687826484) (lf 270361) (lf 270361)) (node (lf 127556839309448) (lf 107763145932836) (lf 127556839309448) (lf 127556839309448)) (lf 113643749955258445950812216) (lf 756694357259911184)) (node (node (lf 1062952877965025420) (lf 9224047651573859532808) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 134704470319301) (lf 129755526299716) (lf 134704470319301) (lf 134704470319301)) (lf 3219847) (lf 927831144039825438))) (node (node (node (lf 43432789811215) (lf 954863187500105782) (lf 43432789811215) (lf 43432789811215)) (node (lf 16711622839) (lf 675618011981463566) (lf 16711622839) (lf 16711622839)) (lf 1621357445551554600) (lf 3391797)) (node (node (lf 10330573028833030774792) (lf 1144052854756982908) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1548473) (lf 135249997512726) (lf 1548473) (lf 1548473)) (lf 132507124957360) (lf 3178861)) (node (node (lf 810742502202319010) (lf 311329) (lf 810742502202319010) (lf 810742502202319010)) (node (lf 15906480325) (lf 8781541981979301953572) (lf 15906480325) (lf 15906480325)) (lf 69827243630683) (lf 1134996725959720976)) (node (node (lf 3288719401) (lf 891787497707978760) (lf 3288719401) (lf 3288719401)) (node (lf 135804116164807) (lf 135254024044626) (lf 135804116164807) (lf 135804116164807)) (lf 3293449) (lf 783718705078321192))))))
set_option maxRecDepth 524288 in
private def p29054 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1cb437944998df6126236dc6fd093111ae377846a88cb1b7c23246d98dba119234bc6db08c91a5636c846485ef1a5c17b45eb8d2a0bda001c5eb000517762ee800287770c2c1dd43bf86160efa0a4c15b0291052e0ad814a815f05840574c7182d231c2113c169044d06360b3818c8313059c0c4418b82ce062a198c309066105360ad814c9a1b125c6ab495782c2255a667c5d71a191b961408cce830305ac0c0417f82d605fa0c2c16b03091b8616086e0835306a4349c2f70d26197e394865e8d330bdc23286e50d31358609e81328d1f1a3c17b4d5f85ee1a6c34c4d5d808e02cc03b4d5b89ce13826acc14f1a09320e0b38c829aaf124c60941f983d22e520fac1f505fa07e2307c0450c1d136624b84d89aab0c246aa466f8e8a19ba6aac1670cb5322e0b48c8a82eb05a40ba4d5398be19d20bac23502e9184636b86109aa30fc41984d4f8ab6150a6a6c43706e1352e18483311a93150c356871f8e0a1c7a114c16904510cb6184832c98c3059463046458b7219126a3c49318ed32a61848ca918b132b61848cad18b11c0e38e87028e63316c34f45e38bc61cc2636c16918d9063e0c785e78006179c32c4d1982d234626a2c46b0006179c3774d43829e03d2658c30906621aa600186a90e5e1772376c6ed077d31ae01780a08e03323c0c644d98b721362378c72f0e011ad6378846a8c5b059c658460f828a02440018c6b0c1d0d2e07f834b0d6a18b26a0c219017534fe08180cc9a7b088405e4d3b858a16ca277c5d709dd34e629585b09a6f0a14293856e9a6b08640ef4d338906121401b437d861e0eb41be4b43822615f41118b429a6312dc1924d2f882a035407d4d1f80e60b046754cab800632ac08b49658a0e0f8c1e5461588ca185407d465b8cb6063213ac27503551ad634d86b48c2f1c3c371861692af08341da80ac92ab0f94191473f889a347c39f85a6929711b4003494386a20c8239fc73f0c731b8c31c49418a0611ba322c6451296250c08989408c8b255c4aa810b12c917de2fb86449a5b0d4401b4957821a04244ab4d2b86a200d201ec0c5007904ee0ae813a9a5309c40ae841f01f5198638686609a4f082405846278e52189a692c69305ed33e667c82f68163057c0584d2384ee157c07f872b0c571b8c3154d2181d2041268fc2b10275347602780068c2b189c39486dc8be717cc30a47078e0e18ee3a2863a9a37151433a871b8e5e1c6a68cc29518d917962f280028d031a0411c422582ce089268bc10101e13456028836e830705ac0c14d1387ca0c92688c3550641318618c8d0b02f11c2e630846a8dcf1b9c23546b78be61c2a359c70d0d6519962fb86648c27012c00345ef8bde1adc1bd45f180a2001a058c0b10c2617c431380fe9a1f319c3534d0d841a0ed427847378e721cda685c64d0d471b5c35146818d021ca439d4d098bee18b2683c17d03751a76235869d0e5a1b9a682c04d0269340e1df86c580061b1438285e49a030094653c6510bf31cb42fc465b8cb6329c1974cff84a631fa67ec04d000d33ee092814099f319a434941238246001a67bc4650b7e1d0c36c4cf585ba0c12679c3e5019933c61818cef85f607c2676c50508dd33ae10781de99d30c6c1ac4ce78092001a348c69105ed339627484d699c3338417b4ce3823e001a642c16b03711c9e284854e8dcb17dc372461b990a186a334c5f10e4d0b2639c8668846f0b2411b46e180e60502365c7390d9517d62fa86e108c9338634787438e8a1d0a66ec72f0c3508de152826904460bdc66e82368cff1ce433f4cdf84760bdc66ec67f0e721a4266dc11d0d8618be38e862e99b30a545e34cd7891215ca66ac92b0a2a24a2669c217057605f40ec4cd18a1211ba667c17d0576091a666c2bb042e0c12665c31b06bd33260b58006998f0b7414e4cc5820a032264ecc9d0c35194e64e865299870244355ccbf0d55330632a8cbf8e3a183a65ec3e117d10ffe1ff83cc8d071d143414cbb8b82155a2dfc5d10b7d18de39c863699730bdc385870d0d2932de38e8730996b0d3c19a46cd8e8a1b3237fc72d0dfd32ce12281849963323c0c546e98dd211aa657c6570c3b1c1430e4cad994a0cb2357c6d70d5d17862f08002995731ac31745e98006179e2f485e68bdb17b432d4ca98cb60cc4653c5ed0d61177e2ef83090d520cc2650c30b19411836397860c98ff059c63f818e98fb059c12a8c7d18f1329635786d70cb1328e18583eb19430cc41df8c9f8d52327639786c09937010c64cc3190bb71a742ed85d98bb2000a63cc16718f1193e2f6864e992f0e0419243bd86160ef264acc670d7d31960018c6502f5321e0b38c868d8f1b5c36346ed8dda11aa649c46b077a1bb63768c918e0a1b12647c46b0ca61cbc3744c8d86fe12e2645c30b077e08a4644c6c70dae19ea643c1e9031d321639786749907065c0c64c8182ce0954636c46b18da08a263fc6530bbe19d41144c7d831e31ee62d8674844b089433a85df0ca6063263cc255045131de376846a98eb19cc323c72d0c8d31ce6388c6d08d531c611a82268c071cb43014c6f87c2033a636c6ed0cf31c1433c4c6b8e3a1782634c3e10649319e396869c98cb191c39685d898c7011c0034c618dd2317e39786a88bc7178c375c6eb08d5317620083cc98b71cbc3294c5982ce063a62bc1690449) (q (ReplayFast.packedGroup 6 0x3b8e14280cc88d3156c23484809dc3114422b83cc9dbf0d0418b4edd886a36da76dc27b1da93b6622f8ed788c2139276ac217056a0c12769cecf063132ce65983e69da31b241dd4ecf992a0ef2766c3ed19413b2e184865a9d930afc2588d3906493b1e25d82bf0b613b161a0847f065a11a635786f688cf11a423380090bb93b0e07183311d8318843584ebf8b82153a75ec24901e13aee21a836e9d73316c62f832f0a7a063271ac16704a638d275bc4df013613826e6c04f06dd15362a68dcc9d6b100c28583c899af0a2466b4eb386fe0db225bc2c3096e16ca758c1a10902395c0c6413f827e0322757c40b0675372621a8dc89d5b13cc75582ed09bd3aae27984e29d5301e403a821901790a8e27984bc85430a8417c82a291231eec468810d11213a9e1b98ea587120db2751c05112953a8602085e89d3f1a8c38b4e9d8a420ef436387169a17004c18b8d0b02f13a6e1c4832c9d3306440c14e9785b616f274ac3d90e253a4e16d86989d1b3a3418c4e918e8616f2747c12705393a360b2869c9d17059c3804e898342062a32dc16707e2096432d4e8784a6315a742c33d0659024602280909d0718340474e8187ce033273fc013062939f61ec83169cf731dc73cc67918ad39de09e80ce9ceb13a441c4e7382ce323c6434e7187de1bb2737c051086e0dba736c3871cd704f40974e6980960e041b64e6787c60f22732c0c501dd36ee01f8006895f36ec2574e6384aa32a2730c0130631397e0cb818a9cbb32541dd4e5b871232a271cce39044d39660c58e578bda1be26fdc1911bf539561b983149ca735d41984091828a0242728c6af0659393e0c881c31c7939360278cc89c97255c0ec4e498c9a05da723c1e90315391602285e89c87216c263885092af05ac2374617999e185c4ab4e4182d211aa71fc25318d938f600981768e7f010439f4e3b86c6001a71ccc89077938de3248c5b031938d62f3818c9c6718043584dad87d236b2718c04b07060db2717c0111c5b0d0418a8e2b9a1e0cb2714c0bb0172087401c4e2782820af40664e25856e0502711c2c103bd12b62748dbb095910e62868439079538862ad847c9c3f0cf42474e1d85ca386e13e82609c3315642a14e1787d60cc26a9cd5318ad385607b80389c270cf419c4e1184aa0632707c259031938361f4868d879e0f22345c68d0d150f161f483cf0789382e21c8db69c13095c1144e078576083c1824e058ab61202701c16b196538061ec85209bff095462b4dfd8322062a6fdc22b030537e612a8df3831a06446f94df7836a060a6fac71f0cad37ce6d881829be3139c23f4def832209240c64ded820200d26d1c3ef1b4537ae1f5832e9bd333842de4de787d20cd26f2c3e90675378e280821f043606026f0c1b506a6123a6efc3bb067a37761f483389bb70fa41984dd9867a0c8a6ebc00d13cd375633c85e49ba7166422985949ba3166c2c982b90b69373e15f85b49b9b09fc2b742659102098e13282fb04c5372e08980909b9314341e54dc7834206326e2c34f0641370e12a89ce9b830f841914dbf891e122c144856e9b7b06dc2b74dbb8dfe1b9a6dcc3df079136de28683cc9b6b176c18a4db38d5e0cc26d8c22b18ad36be00685e09b5b1abc1974dab89d211fa6d4c2571b15369e1aa83229b4b0f3c1de4da384b2038a304c6090d4936861a883229b3f0d3c19b4d2f832a34ba6cec00b0bd1366e12c8c589b3333740714d978c861a2a6cac34f06711c2e385832e9b2708d40bd4d91879e0c926c7c421077d3636009800b13f9362e11a8c569b1309f40774d87867a36161e783229b07150c23c818c9acf0cbc19e8d67064536061a0832e9aff040401c4d7d868e0cba6bdc55b0a3d1c5638a846a9af30c84192833d079e35de1978d75993e0eea6b9c0e11ae318742f24d6f801a17a26b6c5e91ad719ec62b4d67879e0eea14cc2991acd35a6282859b0b32171c2d583049acf0a6c1824d65848206126b1c5c509bd358611582269ab70cf41974d5786860cba56bc3eb07de2b5a6a6c5b71ab534be00581769a470b0c2da4ccd877631d66448c568e8b078c27384e28e7f02ac00485e10c0a017239ccc5718ea05ea397c00f02ed1cb615a81de8e530f641dd471d8202032a38ac6c707751c4e1dd8c9506311c360b58cec809301246b0470598ae186c07045418b6e150237ec545077e16dc210859a869710741a546fb82ba1cfa37ac5d51a451b8e0288d4c8daf057c697437d88860df236ac28119991a6e13d825e86330c1c18c45618baa15822aec5d50ab904e60ae81388b7717442dd45bd8ba216f218bc307062d0c5618383148abf17542af417782ca05da195c30906550cbe184832e82f705940bd417982ca05e2056c161015913c62eb84f081ff057c07f40fb82be03ea07cc15f01f103f60af80fc8b47174c2d145a78ba6169a2d0c5d30b4116962e985a489db175c276466d8d3619b2346c6e30da9190e371864280071a34001467d8d1a19f2310c68d0c41182634686088c031a3430046338dae18ca30fc6d70c3d181e36b86068bff1b5c2ff46db8e1a1b6a35ec70d0d791ae638686b88ce31c34338466b8e1a19aa367c7290d9d1b4639c86d08d0b1ce434244998e8a1262379c7050e2918c638286308c0b1c7430246ef8e5e1bd22fdc72f0bf51b7e39687128dbb) (ReplayFast.packedGroup 6 0x2ec019503b8082000a81cc3791dfd3b7e1ec8edea06f010c2f450359d0e40ce63d9012a0631834046502f8cf6089a661ccc30659183e184838d03d2183a816c3891d8540ae1f880e2a05303dc06d50278cb2316272cc4e90342396423f502589263512811c43b06e11a7634e8efea04338dc0bc4e2b868638aa80fc0451a89407659e84951669406e0c880a9006d38560c88e149d4b0dcc752832ca0330d0435886a5065a3a9c7c24d19892a34624acc34712b13a163578e849c8b0c247225003a0062f7a742c3cf1d09404e0cb90129b33366433a501786123d4a781c6d10c4906c60d88f029cab0dbc1a08e54a02b0644708501384a6063272ece5d1cc140461158178a01f1ac43648d8ea01b09546aa4ffd87da3ff47f0500b832e36aa804cbcf09262f4224ec3d9046a1272715ce2b1dc9401e1a089f2a00b0a040dd4b5196e606845a8500389262f82742ce85063d322e3608c8b19ba400608780e29fff095c68d4ffd993e0efa7fdc3d916bd3ec62498fb098e70a5424a8c728e6719f43994ff986860f646874ff786860cb27fac3411c563e127f9c49317f13fc61a18fba9fdf135c7bf8e5e9fdb065c0d18a009fd7084c1824fe98846125c6494fe797da3f962498bee8bbf0fb42ef8f069f170e247dd45db8bb63e2a769c37106da10841b98ed29f7b39a41c083891f7a3db2362c6c51e0d343e18b8d0f1fc13f8e1a0864718ce1b7471e8f85094a11fa7f0c3ed065d3a7e74f851e9fbf086c110807695372a6c1ec8a969fbb0a0c082411b826e046a7ebc2b3048d3a4e0098fd69d1b056c749449f8b3e162224ec0131d1a127424f4fdb99120eea685c3431a151bb618386ec9f531ac41974f1787263c5a4afcfa9153d254622b8370929f1a9418b492d92be253c06a892c925f3f6c4a880d3125d3f6e06c80d712453f6610980bc9cf305e473c864a9faf191c63386df02f20c5c7eac4790a3d3f2e1b98fca9fa72aac24b8ab09fa30d0c18b4fcf872a0cea7e6c2351bfd3f2e2108f6c9f930e547e3cef706e13f1607b80cc9f87180437c4fc18bf23efe353832e9f7b10846504d8f86620e246c783709f7738ac18b4f3b886a3cec1b846538ca60eea7dcc35306713ede66e80e09d0f08d47434fb58a2e12027d9c731062d3ec61298e7a8e0b03dc382449f86321a94350864f0de6127c0bd4e8d802605941838c770d6a3a34379864f0a42129c0bd44a19e9e1ad224ec013094212740bd8e010de6192a7d7c3e919753eb60cb83411a153eae1f482490ab2154a7d4c23515593e9e1b98e609f4b0a542118c8a9f4708d471cc295084638e27d0c44f06e13e7e558849515513e763648f189f3710847ccc37306dd3e5e19e8db49f2b0f641dd86c10d7e317c63383191d4e0cc2749c5d11d2539ee0b48e7a9e6f124c79b471586161c526dac3071b69340e0b48d0298e70594639434b82be0d2a7c9c1691ea53a360098e8c996705ac6594f919df20db27bcc1651a8d36be1838dae9b3b05946ce46fb85621bea630c30718c11bd60af86f49b73141c6dc4f7784023de27a7c3091e9d3c8613d8f209e730dfc79c44678082119a6a8c3091aa1168e20f8f76837f11342d141bd837e0c0c0de4f1b883e3c6a65dc50919753afe2848ebe8d370b9434d4eb99d7212027c7c37306d93e366f583eb1ae93e2e0068349062d3e261bf89429f0f13cc2464f85868239fa654c38d03d232a27c1c2fd0606097a7c0c3f1065d3dfe38186549efb083c0f84f7b83ae06027bcc4cb09dd3dde13b85609eeb102c19c4f73889a169a7b8c50d08dd3dbe22085a08bdf17bc34b4f6d80960dba7b5c4f308de3da42c584b89ed313cc27043ff8a160ffa7b3c39d06e13d962dc85449ec7012c1c1836e9ec306d40c04f2b892a3caa731c3eb1cc53d7e31580fa9ebb1b647adc6cf07e9260e7a786b1065925b60af815b07da0372385c30906821c2a4b4c98312da065c4b44983832a068c4c14f59807202f27abc2850a5215ca7aac219017d3d4e02280029ea30dfc1b74f4f82ce000a24fc49f0a413d361618f4b841e07627a4c5090b353d1e792842319b53d1628285a90b313d0e37786489e83075c79383851d9312f476484be9e7f0d4419c4ee5801a3b9279ec3cf019d3b6e16e81851db6060a79dc4571b6d3a361838e8c9e733be47594f378dd61c0c6724c938616324a0a5c2cd052e365c0a54f35869e123a2efc5df0d813cce0e3872e895b124c2564f3187d203ba797c3ed04a6322a796c5630a5d3cae2cf84ae8c6b04e40a4863b0c693ca616d814a8b470ac42d14dd59baa08a2793c1d70309196e18383430cb53c9621183be9e470d4c19b41e19a8200ca0eec1dd06020782790c27903053c7e1c6834106593c7603e82d702993c6e13b855e9e33108c1de4f1787f20cea0e9c1d5039e0c120e6c1cd03a60c1264ac3bb192a0c5a69cc2bf1a713c567758a9e9e27013c1cb836c9e2334c429a4f0f873a0db2786c06d01913c2e02583811df239a2784c5f900493c1e1f683ba9e0b0f3c0664f03847a05fa780c16902ce2e4277fc34106293bf62cb859b0a0a16d277dc4df09ca08542804ef988a20dba77bc44f06753bd62cf85209de717ec34f83169de308f4777c1b103053bb61a483149dd702ac0124c23984e0d0c6114ee983020aec0c14ee7857e0612772c3430629))) (q (q (ReplayFast.packedGroup 6 0x445478c46ed96aa432c5db45898dda306437682950846041c66d83cf07b216241508c151282225c22790928b13310c87d858899b70a5478c86c90cfa08a41298b9c95370a54211804519b51bb67f483cf07b21bb41838bf5183a140c84d822b225a2ac40228733002609145b7473381a205a42f2867921811bb63768fe88b13140c84d8bb50456167411387330b111bb61838295092e38fc21183cf01a21bb41f48a9b0a0636be2b1909b0aa6153c13c909495370f641db8bb71f7241f45038a9b001a01146d746ed892e108c0b486ec9fd33fa4897508f82d2324c86c8c6c9fd30fa40b483071fd244cc5b78bf51f72423c68690d7143a094c00690f314e6010c81b8c990cb20dcc82d912aa11f05a418386b50bda423c5d151339fd20fa4183913317462fd43808fb9143944ce0098fe921fa435c7dc8253143a0654898c18d0bda417a7f4c1691fd144be0b483bb0d8e0c1c23584970d9244bc6868ba304a6410c8798a72a25f0eec3608c5b17462dbc82d8e5d06e644aa896c04f1f8d44ae5588f1317e93cb62818f2c89af135c70f51298b5212fa893c4f309153a963578ea4a24b03dc0795123868237ac890c6ad0d6219e46fcc5ed1bf13a661f58e989c3f317c62d832d1c3e062a88fc3710b22137a88ec3d91aed32560098c949f6f03fc7db4cc3828a07a46614e558682411c7fe86a70842319c72a511b8682302288cc3ed060e095c6cc831122163ff47f0867b0d5a382488bc61d0226038a6ccc3ed04ae43a46458115022236647044c8b87da322c1df474f8bbe3c1c360871b19ba0fb48538257052615142a180e1099a1d3c2de511587b22fc27edc19716c13a667ed83bb0d821b2462d867d1d3237fa341c683052d444e183846b0d5e0fac19783110e2937ce1298df2a223148c25d4e998456088c74c4fdb87d63f6c63c50ad82b6057c06d4d1b8c4217b4856457f87de0efc2c2857f1a3608a2887c3eb077544361ce8eaa945f09146fb8a2ea2171abc3638fe106223c1a884cb6d18223c9c53851078c760532821c3070022410a882c1b513f1440e0aa80a0976b140c2b1852c893f125424f4b11976a2c4256bcad704ae3e92880c49517d943fe5278e3116cd43f65fa90fb892e2fba87cc3ef2151415682a85e8a1ef087405e50938a06158c8494c9d993a0eea87ac4f3091d3bbe2978eef0ae1387e0c88e1ea06f0c1c81b50f39e4e3dec878c22b0322089282ac3ef20a943be13d8260a0ab187c3639054a1db051c2678544a1d700e401a821d037543a61f7825702d21794681861d0cf2038c0898e089ce3095c0b48d4518da045473850a9892e42a226bc4e709ad179e2f38c86a1cf16a4299494d828a07a44a650e588b6438e1c9833aa1c32ac43868aaca1bf095464350dd808229123a7c2770e9d436e1f783bb215f094c8574c89852a3c646448c78a1b304546a250d79746125c5ce50d5892e2872869cc01092e2fea6b7c3071add434633e905e9bab05a46ea5067852a304a6d7c169060e36bc2f28d030c5e19e483350cf850e0412866c3d920bd1c060b48253032a1c026efc3d91bbd0fde36683f6a1970f647d1494f9f26253a700c57d1c0143261ec8c92a18f125c5804e379c6e05da862ccf90abd430e56f8257174143061138c57052a2c041298ba2a17f17b40c6508b84ae422a85ec67d1d0d42ee12982571775415682a8da2a15701140a290ab0bc942e660c850518291a2e213868b052d42de115909aa16b108c14a9065808a051483285e4a16711742a750b18922342610f84fc8ca7366c1f786528ce30fbc12b816918ee31b430e8c911b46044c1df414787de368c6cd82591e4a15140a38145031a16f40ff874b0ce207aa3a7c0ff1a121d3a857c6c10d92316c33e818d1bf637fa81bc011206d42b66d18d9b0106000a855c61d01c542a663b871f1ec9421e2059086a14f0fbc7ed8e08a14b140c84d50a3891215c2850c5bf213f05342fbc5f70e9d4276210837306d5426e2b185309937004464d50998ac6153a74cce990319425e1298d18a12b0ba412f50938a9e117419d509182d2323e647908f84a639ec6fd818ca11b0a142b8501f82ce407a845cacf04a62ca270cce190a61422614a8b6e831f094c0c7508182ca065c840508788c2155a64dc307193535b61298d6ca10b02dc1824dd584a63752672c49319c941be009906e9fdf124c7f7508386e639fa840c5e71c8d41fe202907d87420cea83dc43b1ec541be0b2906ea0f310147e7507788760dba5dac253176941d632c818ca0e70c1c1bc8041193141c61ec8bd2a0df0c1c6a2506d885e418a835c0451b6941a61838c98a0cf047406c8228a0cb18c408e506387260dc2830c2e503e1336e0a28cdb07793e6e7cd8318a0bf1b243528ddf9bbe0c5a82ece611f373e6c1de505b84a6321a82cc4931739415e14a8bf4a0ab04441df505384ae3d927e3c3971f8d3a561f68e949fdf13a47f7505196022bec65d8afea09f175c2ea847ca09b3664114504b87c22e5a824c0e3022608a2823c3411fc11aa618486a91fc11a76184869ca05705148154a4d808a29326a4cd491f01376e1c48ddaa08b0f647834c9b86f2326a821c04300051b160b483090d89327e7f08c9f1e0d4106527801116bd35d61f683d91aea3f8281fc21d0175178e0b48423052a12542f1849ea07b) (ReplayFast.packedGroup 6 0xc1c6f28cd10d262a441888ba28d27013c6648b4e8ce32a3482d8b6884eb04543318de519a20c1c08a8671007e01140218cc9060e2dbc84b82748ce337542c48e351bf64222331cb95022a2d840b5866319a22fd2331c253060e0a5468c86c317da0a3c532454389262aa2195c045152104562a18ebf172a06a4183825306562fac80981970cb2194471a861f0d8e191c087811501b60ef40bc80f70cbb0f3c11580cc8a8706a418385430cba2e8c18381a90cba0c448968a908cbb197460581971c6a01148968ab08cbb094c14a83111f4a08a41f4867520fa316c8098aa68a8706a45fa8295172a0cae129822920662faa147c25321e509d687f8b61072e2a32128c421023109361c48368835311c413a811103520934128800d08e20444882818304560344861832b18ad09460068013064e03440b48b5b15ae4464889874f067e327a126c1a908e209d408883071b322e82088c307049a04420d4c27503520a3c128849f82d62502128c471049a0942195d10b0cf50a3e23882750352093400689f908e209d40d4824d04a205ac0da8cd1030608ac14783d9173d0a3e71c8ba284a3004c5a7424d801a004c1f682532216196433d8c59031a08a462b81ff051e09b40d586630cba18ac33f823b208a35d4360833f1f6d06a618382750222127c28183ed064e0c34349803f035227e41a18d0f079e426c1158245169e093435886c90d4a0cac1df831507124272126c5630c9e05e40c88359092106a61838275093e1a4c088804314ae0114548897f130200fc28183ed08e20054631816b169e19c41e7909b0456403c310864f0cfa05e40bd8543044e080c1268251051e06a2349c5630a060fb40b485e90d8a340c33d83cf0842426c115873318ae3344124800512a2154a338c0b307da3c1c3898c950d7e0dcc19e86471aba393c01b411187da094c3388c8b022a0444826467184a60fb40b485e51a06445c6ea449f84ea0fb4338849f07b241147fc86c50d821b2434989f892c708ac7e246718ce209d2349ccdd0cfa094c2a146718ce2127c1f683d9208a3a5436286c10d7e1b241b9804519ba191c33e854304a6295c5488d5d18c6070c0b58d93169d150e8008228893f0c1c5cf83ed04a6150c027849f19161084088902d06e1127e7a786b10d92127a338c169060e010c82186c50d621b241ec849f87da127c5cf854382d2094c8558aac893f013c6c7431182d242d213ac49f04ea0c44009800d12c6150c1f782571f4a19c45d1870d169d19c6183867100261a4c6f28cec8d27095c1f78fa50026004434990891b6229ca2a1c00d002600442a1496381a2098c1db840d17e60fbc12b88811f4a33b4517469384ae0fbc7048c7f0cea19ec66e8c5b0e361b1c876431184ea127c18383110d260c4c0b483ef04ae42ac4b18ced16aa2a424b1c31307de095c7d28ba286270fbc0b4905521d219ec7048313022a337436083be8d2703441318ba1060e094c3498c1f19da2d548728aaf028a1f52349c25302d2108c14a8fa520ca0fa483e8aae862309d424f80d104c60edc2068bf307de095c7d2888119da2fd213ac49f08e20c441ec896314be0044009800d0a860fbc12b90a707760a4c14786c10d92337462d871b0cfa03848568c5704de08ac13a8b4f1bee27e22a1cb6d02d6286c538806586a606d4003818100ca00da13ac5450a86366c0c685d103fe1a4c13a4a5f92c60c4424f83d902d20c1c52f83ef04ae429c1dd871321561b041b98cdd1e260c4c5484a5f94be0f645b68b8d1b6229c25c6c1692086417a52fca5f174129f611a83d9060e3a1c2c4867d007e1bb252fc3d921a23a1a4b1c31107b2127c4b1801317e62e5486d8b6092c70c441ec849f060e2fcc1f790a707761b045ca8cdd0627368c08790e88623127c5f88fe9171a0044068826314fa2dac0b583110c26297a188c16b04ae003486d83130622286479183531c76258a5c6c30717193fa61838013171b306c0b483ef04ae42ac8968aac94fb2e3453e8db182d6184a6b6cdb1213528be5178b808b1305a46b6449f8b12127a7e5c03f19913eae1ec82350a3e0eec7d58c569f8f1b243528f9a9f63004452745898b123afe75f8cd09bcb37940028fc89bcb2d5487281f502d62da45a78de515193afe002906c9bcb05140f487ce96ab00147e345898b12158c676800516aa3afc2278cdb87320dc25aac5890e1a2d842c48509060e2d541e7909b176a08ac2d48bb797de2e547d88bec96ab004c2c483070e722fbc5ca8bed04a6124c84747398ac614242d48f2d04561ce412485c30aa11ce60098c570e7219ec0e186a31f4e12fa588c4570aad1bb636486a520b91626668816b17e20f645ca816916c23a1c33d86a30d8e40dc73083bd1f96299224fc49f0b121bb44a080051f922fd2376cbf5072a3c8c37683d918391bb68968169060e296c3648ab10dda287252dc3951bca0eea376c00d1ea5127e2c482950846041c24f89410542225c2b18503089e114c2a7449f893e44b437683d914b6094c5cf4a5b872a37947d246ed852a3c6454d86c90cfa08a41298a90893f0a5421186ed14b6127c5aa46c3860e00440218dd4893f034436186c9196e19f411482531622127c5db4a5ba22a0a540b48f191c721b24115867d1e4e08a4129904314b51bb614a86ed04a608a433d86c716ab)) (q (ReplayFast.packedGroup 6 0xf541ec857f0cc6321c0f48659031e1a8c363803f1f35198e1ec811521b604540b5830702ce2abc6688ab1092e323a2bfc115022233fc66443d5822a05b40b5825302220c1c0b3857f0d16321c0f486590cae316c63f818f0c3e1b1c33c86e90082315c24b849304560a940f583ef0cc644220f5c1eb07aa0eea331c9410cc51a2e0b58aad1282438487c8aae8aff094c0b38aab182a25042378c172172346c364857f0d6919be0208a4e83d7038c1df82cd0d1505a6536912d00822aaa08ac111022a0fb4129830702ce05a468286710982403c31085ed0cfa000c07080e3215a31640c68c57045209cc16b808303fe0a940f5866f12fa1a3a0b4c11107da094c183816712c605a426086c512e61ac4807832f007e014419e8e351ae638544f1497384a6059c31085ed0cfa000c07080e3215a31640c68c5704e60b5c04181ff046207ac33789730d1d1b160b483ed009e0e741b8836d08420dcc3624d0587da094c0888671201e18842f6867d09a2038407190ad18b2063462b822904e6050c16b81ff051a0a944be8b250bd6341433084210356340e1a18ffc8ce3014459244d18bda19c20b4c3ed04a6044418384d1009e403c31085ed01c631640a181e3014e0e240b485de92c70d0c0ca8d5489a313444b18cff80a22cda4b1c3ed04a6059c80786210bda000c0718c5901062aaa268c3ed04a632a42688051150d13461f68167201e13444b183cf0e2913461f682530bda258c62c83cf09a2177a2f1c30b0bc5337e02590628c1f059c3074c8b802240e2630c3090bd12d561858d0293070c244c146fb8ba61bea53ec01318c11ce61d48f768e27014483b470180a2408a0d4c051164d045608a8b61022206a20fcc6b5033b124c24b8b6720f62dba0ccc19d0332337a0d4cb2500a210c48314115822a06a40ca83070e72065412981f9079e44c20fcc253032a35b41f4833b06720cf485f86a5062a0dcc77c41a98222045412981951cf206a40fc8235045600540688b2f17d62a8c5f887130082299473b813d1d5233a40648105050e15a424841f980a22cba0d4c1f904a604540ca8e79046a0054027839d000e0db4236804f01a22fac5f881a907d20fbc5f98cff0ac633a42a98b55092107e608a8195002a1c040fa8aa304a6034453e8bef03f2210c3ff8b559f0609ec6424a7d860e001c39cc03f1c691c0608a804f000e29f402780d1060e2fac5f881a90e020fa41f78fe521fa33fc5f98bed079e1ce2389c3071c691b161df87130d9205a61e78962822b044408a803f00a2013c5938169060e177462d81110d8a2cba52fc169060e000c36482530222340c6b983bb07aa0f442138f0301fd1b165438b3313c6416c7918395166d045608a8b4f022a297c0888b6104a62c944f48b65151a3ee47e483e90ce22da432c81e90d8e31fc1df828d08b6108409a411594be001c08a86c517322edc4fc46c5800e03441298a7d16aa0fa47e781f502d20c1c6878d5d03d2321c421865718b617b413186790dd2417c62b8493092e0f3c11586c519163ee450c4b5584a62d541e78d6d92c61b241df842120c535766028fb9142d343e4dd8fb9154d2ede1c98f2292c7094c310867d0e0b03844b18c56822b2e5408a80d104a629f438283e907de2edc37683cf19ff2fac5f88c8b17e52ede08880d10cfa315c1158b2f17d629945f88bb717e51c16129811116aa0f3c1298b2f14ca04f473b80cb04561c1208ac46d172a05a41838beb1546010400185e90dda19ec1e7811507de094c0b48aa3008216244b18d72991711b46d74bb788da158c2a7855305d2097c13e8b8d827a0322024c43b0091297e52f800696ab1bb464a8e5d0c4219f41d680e118ae09bc1a54ad781ee3c120d4d12d16c22e5453e81a917e1297e896846d02222cbc5f58b61172a29f45f881a907d20fbc5f985630a9e1174132c43106e106a68968b9504a611b406883b70352103413241a9972a094c0888b2f060e06a452f83cf176a426c1158bb71cf616a487e4a5f82d2397438a837320ee43f20d4c39d06e20db42108373077e397436483cf0cfa35b208ac30716c22e545f98e870dda16245f883cf216d044608a83ed02d206a40888341208e3ff435686b10c3a19e4821904904a625360b580070096295a399c30700063bfc01f8f98835304541f6816902220d048238ffd0d5a1ac4210861d0cf2410c0d4837106de0e241b98ff5169e094c82441a982d200fc02586a90026293a088c115035204445cc4115822a36c452f4115822a004452b8733022a297c0b58007009e0044129894d1f9e0fa47d28a3f028a038c5398cdd0e1a1b0453783d914b5253612981f5147e29b40f48cff052a29cc0b580d121ca2534668826294bf045400987330022293c0258de5000d28be0258fc88e9f061487881808e670454008873300962992399c115002633245b046c59816301c601850921cd1b0e2d48592831f05a40c74693867a420a331ccd118390c46115822306210c4e0228aa2822b045418986630d860cac34946c3809e3f241cb83070d26010c5d08b9d14ae39c42498e3117351a4e18390e91741198e5ca8313822a06a40b4830704a60c4c5f98c090cc62db47268aaf008a42ac2ee83e918b6321c7e78c168cc70c1c0cb8e35008a44b45574311a052033213ac1971c6d045613a8663022a) (ReplayFast.packedGroup 6 0x2e7c11a80050d8a1a2443684eb048e0af415f82b30266166444b8b270ddb0a545d144eb972211b413c8285050603c427588828d130ee434446c5972205ac5a78b9f046a11b443486c5048e09e4142828301e213ac43f46c5800a0af4159813311222c9a344cb9102d62d3c5cf8235000a21ac3438247057a0acc3de8133112a04345934687972211b413c82850506220407884eb8aa6430a03cc1f9079e05ac5a78b9f172208d4236816300f20d541a88b99172a0c24343824909d619cc33c86df18ee147c6bd85591742153c2e585c321ad1a1e0fc807906a22e541e7833d1a2e2b7c64f904a80f307e418d8b9102d62d3c5cf823508da00144fc800b00f219cc27582490d0e430c2ab8c7108c2170c229828d026a43045934687800a03d4335c45f0bcf11541b84079879e05ac5a78b9f172208d400286470dbe05ec29081c30b3a12fc5cd84a7038e219452b80c700f113ae5c8816b1b162d3a0fcc16b169e2e7c5c8823508da07e443185e713f2192c19c886b172a0b2c1a18b9306460f3c275464b800a187a2f3c0050bce187e22b8fa08bcf179c5c98323079e07e40b58b4f173e2e4411a846d067221ac5ca82cb09d7192c5cb83ed07d62b7c5d084eb0492315c33986df0a3e156485945e783f205ac5a78b9f172208d423685e706722e54165861f172e192e22883cc8c3f179c19c8b9503f22e440b58b4f173e08d4435801307da2b7c68b8101049200e40c88e788bcf2e440b58b4f173e08d40fc85e710d20c341f38b9102d62d3c5cf823503f2179c43480050782187c01c81911f3229f230fcb9102d62d3c5cf823502020fec13190c310bd179e5cf846d079e0f645cb84d18792113c1e541f983f22e54188c33904eb115c19b41f982d607e45cc84d1048e0c045a78b9f172208d413a8c85092215641888b9306460f3c06283e10a3e2e5c38b87190d8e19f478383bb18ae2b7c1f48ebc862307e45cc84d104ea05ac1238301190a12442ac8b4f13f2002c15e8b9f172208d41a1831101960f3c74f831689a30a041428490862305ac0fc8b99173e0a0c062824711560c041ec8c85172e12442b78eb51fb909d60b581f917322d3c5cf8b91046a11b41888b930026179c1418101018a134432386df02f2064424885590ade147c1ec8275172d179e0b581f917322e445a78b9f046a001401c81910dca06dc12382bd057e032c1e78a7d06e601e425f8a5706f22e6a188c16b169e2e4411a8323079e03141f08039172e06442f381790c9a192c363867907760fa418845e782d62d3c00781eb14ad13465c88adf02d62d3c5cf846d0ce61afc8228da9172e2e8413ac3fb079107e65cf846d04ea0cdc5ca84d106462e4c1a088ab07b22e5c1e483e91f7e05ac5a78275066e2e5426883231726319c0fc8f8489a309d419b8b9507a211c45c8816b169e2e7c11a84d1059600147d043d188e205ac5a781bd13f20d1c0d188088597218c433832910d509d60b58b4f173e2e4411a846d08ae0b2c5c98323079e09d436f851f1af615648598ba084eb0b2c5c9832308ae09d45ca838908e22e440b58b4f173e08d433983d1068e27e4268831110d513ae22f80f486232e440b58b4f046a0f845cb83ed18ae0c4456f44d182d6031401a8039043a4012165c45704ea2e541c48b9f06820b2c1e8c6a706590c461248d16859705ac5a78013172208d42368c671d263b7c1e783c9172d09d622b833883f300147c741eb87020c820cfcbe103d22e4a0cec8511046128c42c414b82ce01042f3411583d22f42070c0e11b620454008811102960144525414b9992038608a80130022094c088814b033a0fb480786210cfa038462b80f70456293c5c68b24833b04540098011022206745b0814b1f91067608a801316c2044408a801100260c1c8968167149e2c945b484d103f1052e0258051148d045608a816702960d048238ffd0d4e1ac42108c670e65063e1ec8fc682970c1c0c78e350322162411581830295063e01f8cc9029505a6122818282970c1c08a82530222059c0a58589000617946ea8e35031e0a9430e81970336067c16590ad0ce225f43488fc70cfe0f6411d414b822a094c088803f029605a45b08b2f032e404c73c85ed04561bb41e78e7714ca0104551839d04c905a601f8fc8829700fc08a814b206a0f647698fc709a20e5c5b0414b860e0454129811102ce052c5b08b2f17e2404c32b8c5b0cf21ba411490fd1fca0a3421d8f4517d9052e18381150222059c0b4912d0d8a1ad40a58b25151a0674337414b860e059c08a86b50926125c37c86c9007e094c0888197202609d43768e790cb2195c15583cf07a208b430f867904520c440f582cd07de052c14b80410d0e1a24334866b0abe0724275847c8d8b17b480984d082d300fc08a825302222da459b8197202639e42f6822b0dda0f3c73b816887ab0e5c3804115822a0f5436283ed060e059c63086a90b12375471a8b5508d60d0c136858514bd1b161f6803f0cc7403c2f6867d1be515fe01f8ed287ab04441ea857f165e014466481148aff0c1c0b383950cc604541ca81670afe0fbc85783bf08420dc41b4803f06e63e5c19b457f872a04540b581110afd1a2e1ce8ed28cc70f6452d86bf0d92319c0018319007e3e3a2bfc46f0afe0144132457f9676140c59c43d5822a05ac68e8253060e)))) (q (q (q (ReplayFast.packedGroup 6 0x6c22bec42112f2108c4ce850908c2166a2a6c121056e331a081c2190065037e08b898f0492040c01f80df130e153400884388a9b0c2c2a6816712fd15366b890ac81bf037c4c5896d07da18743568d5b12da337436085159b0a3c1a21cc04b12dd037e0af815b06a2377406f8cdd0d820eec1e783af863e0d8c19b4103849225fc0818997130a42b466e86751d0e06c6664897a820709248568cdd0cea040c1158c571309040e1248117131e42b466e86c10cea03444c281b10452033c064828d079e0f9408183bd130e097c210811105ce04c44bc41b18492045c4c790ad19ba1b040af815b03620ebc1e780c307763c1c1f4898b000e0cec22f8786875f045c4c7824912fe42b466e867504520a340688f8304c6186436e8d3f04be0b9c09a897902220a544c3899d12aa3d146b490a5075e0cf44c989951322402c4bd41b188420efc1f483ed1316048e228833a822f261408b812312f608d449789968247092409181b112ea0ebe0c1819112fe42b430e8657031906c608b8123130a040406680c907c6265c11a897b1992014409482e7025605040318069006606c40d6830482570b040c24129819203340af816102b6241407780630a9a24b41628514822f09244c2812302be056c62b867b0c6604a44ce867702be05740ad81010f2203244918007007e047c4bc8295022d04a612489850246057c0ad861b12ea040449180eb1db9048e115898502be05740ad8249075e1aec09180c70f0a244c30d8975000e03ac094812b1c16245448d899d1a7215f448e4123849226141d786bb04f208ac21c80cb133a0af4091861b12e9048e065843902be056c75a81230e321e1a091c13d02be056c0038123023e33ec492892712ca15f42d8892a8c37057c0ad861a8d7708ac0af815b020219de30d8974875f08ac4c2815d02c2056c12489790d7603140608939084219dc08c8043008a0ebc4b7897101661d6233bc62f0cee315a49cc979130a05740ad83cb078e143422d82a1133a0a5449d46bb930a25e4115815f02ba056c12486bb0f0a244c1d7845b18ae19ec319811702320a542108db713391aee06382bd02821aec22d83c908da184a35dc15f02c2056c3c389050cdb018c003451582ba056c33680c3127224fc28a893c8cdb057c0ad8cd5124512960758912875f010c022837b92de318c4b8420784fa348202ac19700260d047fa8ec5094a0cb47dd86a70886191c0bc82ab130601541d7820706f61aec33681c8894b3fd42528ec494fb01340648a5f858224b252dc1a1068e3b2a523c27919e925ce18585e88e371c6c62d8c5f07d609546c18dea92c717fc351802715ae0c5a0f0c10103c124be1f184eb0a0e113c1e4461b98ae186c06d492d82820322448c3eb201921a6497892c90cb0e247594733854a09b434746c5820203ba2a9c221017513ae28383ca898b315c33a8c5f1f01130e1728215060911ee1cf8d6287a313cc0b1c4bd09720b0c2d8407987a201e4275847b0852058a23dc16b169e004c0b1845107a20f3c0028ed3172d0f460b1844f07a110b6192835687a32e4423683c9172e10b40b1842108a2115419d8b9507a22e842a983eb0d8a03d21e8c16308a20cec5ca845508a61ccc5c8846d07922e5c185842d084201e4002854f0aae15642b182491732315c33a867b1cf61bbc36383bf07da2b7c1e8833d06ba11ec01684e70142137c5ce81f50986131442443d18e6604041e84733972211b41e48b97085a058c210845108a6115419d80ef172a2b7c2a983ed0aae1b161df824918e910b62168ba302c62e4422784510d8a10c419d8b2705422e5414a8895111a0ca444746c582c6113c228833b02d62d3c3628b930026108403c833d06b20d5c39983cf07c60c5c7678b968e6708ac03c846d019a0f2485281010aa62e5a362c42d045601e423683e50a66033c192837f1a7510b62178163800a0dbc0028371085a11b41e68b970d8a154c5d0830b02c61a1c22f8393073203d40778b95173a092413e83eb04c242a416e859b17451c6617382608d8b11b421683cd172e0c2c1b9807902d62d3c0b180050d12153c2b18b9906e20e241c98399172a2e747fa8b9306fe0e045cd8a57038e12b2344c0050d0f11741b8455395be2e445d0826321860fbc44044eb87ca2e4a266c2a1053e0b84097442d800a25420fcc0051cd501e6002861f03f20cf40b58b4f173e2e4411a80791726004c2168b9707b2325418b86a50d4219f464886f309d6147a216c16b099a2d3c03c8b93002607e419e8b9f172208d423683c9079a0f3c062842b062e115421686a501de2c9c33e90c0899b05ac5a780791726004c0fc833d173e2e4411a846d10d613341e783170d4a1a8433e8c910de6147c2ac84eb172e0f3422988730a9e14e45d044eb82d62d3c5c8823508da3eac62b853d174113365c8816b169e08d423683c910d20f645cb407980f213ac5c8846d07922e5c18581f902d62d3c5cf82350aa621ac066845108a6115419d886710e62e541f683eb15be2e8407a81010a9e09241ae8e7b0906133426f8b9c8aa701e4275846d07922e5c0b58689048e09e414282830d0e03c42a98adf07de2e82344c325172205ac5a7846d000a0aec15e82bf0566114c22a8595025a2e8c5938f3907020a545cd8a57038e20aa275c46d07922e5c5c8816b169e) (ReplayFast.packedGroup 6 0x2d4c1a488b3916611d44574db5902e206c23988089b5f229426988449b4b2f3c11a8c0e9b3305ac10b8d989b3705ac6ccc2b503b1364e161816b0966086c0ed44cd800a13326c2c005056613323dbc7bb061e1eda6c1c0311909280e0b581dd0972086c0ec420d940628dc12a8a22815f08340574a5f87c21342034c101019201a452f4d7b825e0adc14f4d7384a632be62c8caf01c528d624b8e7293e728d44f98235144501960b5806486a70d4c01b428185fe0a044964d718192032c11583cf199935be6528330914f229c2374d6d801a3fc26b5c00d1ff135a66c286ea9ac7013c7b34d258ba20b546924d5d80e23d526adc181064212d42474d59839e087c0c04d55809e3ce26a3c3071a8b0c6469fcc670dcd0c7e6d2831e9a731db40c3876492370dcc48d4d21868215f23ebc30706e61f5a68dc49308d5343e24a846a9a170fb44b94d05809e3c3a67fc343130533ee0c881e3192533d632786b499c7003c4894cd598b61a82658c5e9204d32ae0ca8d010319326e1558e8c993301142118972992b3164652832e99270c240c58c8f98b6177263fc6ad0e3e353a4b9c30b12e531de62f86a098eb004c0bc497392e60efa4a7c309129d31962f48d6a98c30dfc190408f811e33040c54b8d801606545aac93702f12b5e1ec8d0a92db31c4005896c8e573d7c3954a7d801217a24b9c0030d9125b62f4867a929f000c7d4493f8a12255a49ec55b1d6124ee0f18e5a92730cb400186b0926f17a432641179e02045a49acf011d4124ae780897292533c0482149279e0240da250cf01094124967808c9a92473c0486449219e0242aa48fcf0120492476780907292373c0483549159e023d4a34ecf010d39244e7808c6492133c0472249079e02405a354cf010d511f5e7808c988f473c0463045db9e02176a385cf010e151e567808f2a895f3c0425747859e02351239fcf0119251c667808f368e2b3c046a346eb9e021c52256cf010959177678085dc8bb33c042ec45e19e0217822f2cf010bc91ad678086b48dd33c0463b46e79e021b9a35dcf010dd511ae780846a8d433c0437445e99e0217a2001cf01000519de7808cb08ce73c04655466d9e0235ba319c3430af9186e780873e8afb3c046da457b9e0241a22b6cf010d4a1a84351867d0de611ac113857b0a411536144813f842e070201dc1ad027e00ea121c1831daa061211fc2fb090615c44a08572843309a4111823882ff1e54003416785ca3faa0b2c21903b1047e3ed800682071f2c00340df8fae001a05bc06f028102d60d681808127037c4ba8101012602d41e7815f02ba05840ad8249019a08ac122897b130a315c33d8607016e1e1c48280070ada00fc4b7800f00b601641b981c3038e264c0278553097902de1248093016a0f3c06f8975019a26141158c570cf61a8c122897b048609e406582e702060c1408f8987002639e40c8803900660cf405b8221062a25bc1b98379097a264a08fc0cb064a057c0b081511c4e01bc2a641179d4241d205ac249022e263c05a8985047e25ec04980df12ea04042be80cd07ca261c30d867b18ae19640b3896f001e0594185897f023e05fc319826105fe09ec4968039067a02ec64a814f1e6118ce4bd815f02b6092417c82e703b224840b7818c8c3725ec08b898f016a26640b3896f001e1a8c363831707760cf41f483eb0c330ce44c5457d8492261408b898f016a266411f897b02ce25bc007822b18ae19ec35186c707760fa41f5898b06723cfc19e8317130d08fe049824502d606140038167016a037c4ba810114fa350408f4167930a037c4ba810101be25d405a811f0126045c4c7830b02ce25c42b682e704c208fc13d80cd0192060c01c83e5027a25ec19e898712f2004c4a7456d82be05740ad87870cda244a08fc15f02c2056c482803305ce43ba05ac09301be25d408b898f0616092412d825d1e02261408080b50ada02de05b811f04860c122b6c15f02c215363ab861282cf04040af81610166011e0238757000d02d6080816712f6057c0ae816112de003c2a6822b0486315c182867b1d4225c405a8907018e240a2a6c10102ce25ec4b7800f12fe057c0ad80cd01920f944c3817f060a0b1479689910376065c019891f02aa02ea0bfc101019225bc0af816102b60c04496817f043a1d5c671890482ff00e4019833d016a0c5c4b8903b0d49040e1608305042e040a0b3c2451c06060c06481d3039a04ae10b8e228127265c06f8975022e263c04983cf07b2261c08080cd019609e415e8da7132204ac4cc825d048e0c140d68033027f08640c0412b8202057c0b0815b0a6e15b42ad892912121e8c0758007126a018c67d83b9126d04a608089748127265c06f897502be05840ad89850202024c1158235019225ec0958905199204fc094804d00c602ea095c0df12ea265c4c28101012608ac064823512f63c841738167006606b40954167819204fc095c12b060904fe10c821d02fd047e09f90848127037c4ba8249132e261408b898f020225fc62b867b0ce61b1c36f83bb077a0fa4049899907d635ec4c58fb91321024e0778249130a315c33a8c5b0c1a057c0ae816102b6047c4818785000e024c01f8971190e022c046899503c60e2476b411f884209244c28c570cf2059c185854d0afa356409e811f12e225bc02085e5001e)) (q (ReplayFast.packedGroup 6 0x27ea3ccc19713d103e631380f88c4b281c11a89e68acb27d43cc8a2480370a242b2881500ee15ac00d828b0f120a14401827f100a00140b582670606189424189c701e2204c73b820d0a7e169c41049c7902e203c3c4880502d6116422d882109be03b43e484c701a62c1c5748255041918963c4880500722024312841d08b2116c07f88210f921d0431182d501a63d6431d807b029915961428289100601dc13f828b0ac92056142828910060a2c03b827f0aca0a14144880304fe201403b800505fe0bec4e385c308a611842d8829f102a1f2440f8807026a2d0a4e3c27f08da00147d085568f3308d451c47418ebe00cc4078789100a001407687c90142034c320c07f136518963c4816b01e239dc2a4c9c9139e08d44ed401b850a0a24401828b0f1209fc402807708da05ac2b2854900360cec07888131cee083429f882108a60f34571825507232c0c1f58b04803701dc2a4856b05120a2c13f8285100615944078789100a0c0c17d845b08b203b43e4882101a60b4c00d88090906205c26f84c7163e2c1c12a8ae880371f244078015000a0cf400d83a7091e1d7c69e807b014e05340f9864109821af41c84549851609fc1448077050a200c2b280150f122014002830305f614dc2b38625080a152422d835d10421f2440482d501a6006c3af80bd00f6029c0a681f30c8613043a685be8c4b11b400285570b4f114c1b8456588da11745888789100a05ac22e845f08ae20840768b0b10260e7e29f820d96122b7411a8b2080ef0a2413f828b0aca01dc1cf820d100a1e2422f845701da2c2c409853f15fd16663af856980362022106c07715ca15942b4828904fe0a2c181820c894f095c1298a08841b117c22b80ed094e1e4c3c3879f01b20832253c45708be2c2c1068219003239e43b6835d074202f210cc16b094e275a106c16b04320834253c9c9032e272a10cc16b015a086456881a315cd08660ca8218873f01dc57285650ad20a2413f828b094e11b422e845108be115c3d3888b01da0f3458588e3073e0d7457188b9003e08dc12a89dc873f117c3fb830305f60e7c1d081f3017a216c3c1818700fa00644dc44a788ba208210cc1a104aa2e22056cb51032a068c5d4407782d60a1414582ff0606288c10c87570f360eac03b8799015a1e2c0ec80730191110600e8796815b0a2c10c8a230f361d5c1d580770f320a243c482850f2209fc3c98ae50aca15a4236816b02de02b42998ccb066e1e5c00e89f716e102b61458285015901de14582890f120a143c8827f0f26144403b80ad8a4a033203bc757041205840b5826705fe0c0c3d285d3055e112403b878b03b6076424d80530b4e1cf43a085f31abe02b4168807b19e21e3203bc373000a05ac0e1816f00ae129c03b84bf14a9086610c8ae50ad20a1414580cd07ca0d7a11bc16b046d08664aa82188867065c4fe834113fd08ee4f7900713d908de74a89ea84330cdc0af8a2315ca15942b4851102d60a24142827f0516099c17f830305f6033406483e30a4a08641a5843310f2218c45488b70ee2174c1d58209046e223414e813d02420764076840d047508de74f823688670d2c06480cd066e11b420e8a21088210cc0a080530c4a16644e3876f111e0eac69349c780f21b64749819713c91b6614a8a1c8c4b0f3c236844f08a611540788b0b0b2a277c4ee89d5138e32244e5443388da05ac09e81d9143e10cc2cc4441853a1c0414f421982be2014401880f1012207c3af841d074e174c157801b01fe1894313867f0db2086422088071d1e20524e9c80f10120ca4409434b8032007c3b8423b866e274c11d886305960d2a11dc33702d608ec43c882f115a1dc40b780d70032272211dc41d003e03fc312867f069639cc0b782ab04750d2e00f816b13de27fc0cb834a93a70cdc4e94a2395ca15942b48289050a09fc14582ff06060bec06680c907ca14941af8337146e288a4e9c803101239dc73589d2946f0d7c23680bf027a01b414e8dd3143d288e06487930f221e2400283370f2e288411180bf02fe04f414e4a2196e22dcc74a4a1f853e287c42f880310c6007c7498e9500f2065c12a8a36943f3a844028809100e088c5b98a1f14420d045114b7398460d1c1a48c2096e305ac4f58b71068e2dca750c16b1d4220ac43b888d02de007c4f589f793ee09544f34ea182d63a8473c801f044620bc0b78b509d433a4c0b788291d3f088c74ac9fb032e288a749c16b13d13a363ff816f104539e6402801f10f139de40280d7102539ce4188329106939ae0b58e730652203c73588309ce705ac40988351cd7007c0b789c8961739ac44080d30fcd1e76076833706421e4c3cb87990f3a1e7c3cd8787061e0ca406c8b0a9cd7035406b87d493a72c2c587834913a518d615481090c692b962b48289051600e47358ae507ca0d5a738c09b19e12b96002861f21c52b8e5718aed07d62b92735c28b1dc5396e3c481870f19393e414806d0f5d391622d80ed081917de0a485f70b7538ee28b82710abd386e16e8e1a9af7001415082df1af538de63b832c85d303bc70e80f509ca09f417482609c47220419488789c3b03bc70e80f49c2b11b42684e0b832a002c6494de582d6005400d801910c6200c24481bc9bbb05ac24381bc916705ac1ad8db51bba27b44f78341116537760b58db50342) (ReplayFast.packedGroup 6 0x382200ec38d03d2023a00dc289050a09fc145846d00ee006c00e845108be117422b8209079a155c2b58033015a1e4c73c8483012d02b62368557015a2c2c3c380d90f3d02b60b580ad017e00643c887a7073e1e7a05fc16b0f061de41cf8768815b00540b583031ce202f41d080ad032a061c56e885b0a7e2132056c16b15c62b445708aeb046a21aa04bc01508da155c0b583030f26222c4408885161600643b68e71017a3adc42183a109922b8c0ca8ada806701dc13f801d08ba11b422b85570ad611441e6828b0412117c1448285006600e41aa8e80806705ac01980b10c4a21a44e5403382d61e4c42f8b0b0a91007e1a584410ead007600e801f003600cc11b80ad00ee05ac142827f051608240d38219066e094c31289ff0f220b2c069845b0fa500ce056801f003a006c03b816b05120a1413f828b05fe0c0c019856b0a6e067427384ff0982172c2728cf1012e01ec05981d90356099c07c82ad02be034c05f42ad8f4e1e2c3c385d105aa16fc155820302b6338207cc07b041205ac13380f90f161e940b78ad481f3057c07c80bf8fee1f2c2e882d5017d03e6169814d01f218fa0d5c79110e61f4c16a85bf01a6427a0cec20906060bec0d581f3033a1e44433886f1082132c0c38ae901a6035c3e9845b10d506760d581f302d6067403c8005030e13bc42884c70b4e216a0cec19d16b22dd41298ada833b06740cb8c55046a30ba0cec2ad177d02b600f801d003601dc0b58289050a09fc145830305f61e4c42f887d02be02b431280330ad6067444281ab03e6210c2658bbf16b20ab611a8baa815b0a2c13f879302be21f4142885f003e007400d807702d60a2413382ff06060bec05680330ad6067444281ab03e6210c156819709962da20d5c5cb09bd067629b816b04ce0bfc18184ff0982172c272888b19e2025c2e880b30faa076416d8829017f16fc155820319c102b613f828510be007c00e801b00ee05ac3cc401f803a006c144828504fe0a2c133830308e2159c00f820900f202b42418039017e02c43c9885f10f2107406480ff026e18a4727866102de080c0d540ad80f20a2c13f8209003e159c00e801b00ee0a24142819d015a02c60588dc313b902b6181801f051609fc142828900ee006c00e856700f2067405e847104ce0bfc43e8885055a025c056419d9b7e11c4236826705fe0c0c17d8355033a137c22c84a6833b05ac0f984ef055a061c428820b075215940d5865f0e1213c424d85b503b606722b2c187108205ac7468f0d03b10ab60b5885f110a210c10587390e1e1c4431c8665035605bc41481d900e2014c727887b055a112c09d44db9092230426488ca894f114c1e68e80841303b422d80f0803f159c00e801b00ee00140b58289050a09fc1458033003e27ec312885f1372129c67891031395007e002801f0bce0282058c4a704b2289a00fc01b04fe33c469c827f003633c4277828b0512007c0198471003a01dc0b5828504ce0bfc18183ab09b6120c058885f108602044e289b7046a26f2058c20902d626e40c38847083a03fc058862900a619840ec8e8d0355136e27784e309b621440c3888489df21f40c3884889b705ac26d885f1086132c2b244db82d626e40c38565098e216c22c846101e22c2c32087ce803f396c3c9401d803601dc144827f0516005400f84db0f261e6c3ab801d0f2e069c24187a10e0e33c472d84ee8e0f001418182fb014602840f9846109bd13be67884e30f1a132c0408a9889b7007c2778015003601dc13f828b00320d2c3b68773034e159c241877b09b6116422d89c909be1e0c076875b19e2131c069878d030e2ba226dc0190eda11b4002816b067603c43bc80d7041a14fc3c1845308c20f340508ae319e2061c3c641a78ad60d74202833a803f0c0c00a80bd003e00142f380ad89ce001418182fb014e07cc2d384de803f0c0c00a80bd00f613bc00d8077000a05ac144827f05160bfc17d81a70ad602b44e385370f4a007c73c88af044613fc26d888d09ca130445c829d012e0b542df81070e0e047a3d2c07b000a0bfc18182fb0f261e8411184ff09b605fc26087a710c60a7416a85bf0f0e041c383c74d0c863ca20d3c303002a02f403d84ef003601dc002816b04fe0a2c13382ff05f611c438387930f42136c3d385d105aa218c053878703e6056c26084f30b6a076c3d2878b055e05bc1018d250d1e197c3a1863b034e16fc12c814c90c700142f347078ace0c0c00a80bd09de006c03b828904fe0a2c0af801f0e0e120c73c886301ae034c456845b0fb5218e26d88b905aa174419b846d000a218c053884708b6055422a8187115a0f34571486380f600140b5826705fe0c0c17d81f3012e13cc08f85b503b6053445b882f0c760abc101868e89b7001418182fb08c2029c26d81f28e0f11b40b5888513920cec07888dd01ae083429f88f708a60f34571819504aa2b52277c015003601dc142827f05160c0c3c88de5003e1da443180bd138e11c4277848310dd13be433879110be0c0c17d84e704160ea44e480f110d6035c277884109c6061c2658ae889df01ec0f9809709821f4c27782d30e0e05324e4c00506060bec22c845b09be07cc05349c78ad641fc1ae49b98ed2219c00288410146061c04089b88f1b1e3400c8764902b2ef40d18b588f331e644f946258c4a))) (q (q (ReplayFast.packedGroup 6 0x191c36f81790a3e06440cb85590922264202cc007009e27fc4b58059079e00a40d8898712e2026401f8041008a25bc4bc8f390702264c389899d092a1baa04cc063131625fc01481b1130e01841c48e6912de00247a78ed080b325ac6dd81b1130e0164004808d992e25ba030c16102b60234355833080b306c44c3830b02be05842ee85fb1bb2008a014c1b1130e057c0b0897f005201644bd806112d6002c0ca80210bf619244aa899702f208d44c2406180c6262c1f6897507d227d202cc06313160fb44ba83e913ea00a40d8898706460c841b98063131625fc1f6897507d225ac02c80610302061406280f3018e057c0ae81611206245c10e8329017a026448c406192d606c44c3832100c6262c1f6897507d20c2c0ae816102b63574030890b121a0ca422f890e80c3070c1b986e100e6350c4b7861b12e101660b5806313160fac4cc83ed12ea0c2c0ae81610492097412d89850e9e070c0e6896f0012186c03089710c0a33f42f0804312f100a64bf833d00520924049805912d500a6031898b07da25d41f48d17067a018c4c5897f07d62664185815f02c225ac075860b0c2217e4014802303220654004897b12de05ac0c081d719a21292075c96b067a25fc1af805980c6262c0af8161087225ec0b580eb0322060c115898518ae19d433d8c5f0bf60cb40118389001201641bd40eb82be0584075818c8873002c655435f867a25fc21c896b02be05840ad8195030e25ec0b5835f00460004004808b06f50d7e4b5819506be25ea252c9dd133910e64b5833d00c6262c185815f02c200a42fd85f90d4e0cb41c4843912f6002c252803f0bb9129632481b1130e3acc4c98f331cd225ba21cc33d02be25ac0b0802906bf018c4c583eb133206c44c3816b0bfe17ec4b5830b06be14244ce8d0f13263d044b7800909490d7e1f4806313160fac4cc855700c6262c1f6897507d2118407a40638362261c0af815b00c625d4188835112d6039c2fe861d13dd09d61f78c9d1b45081e13a8f3e81cf057c0b0833d069e0d7c01440638362261c07380631b2a03c44c88249012625ac19c833d12fe057c0b081a11b8e03ae653802880c706c44c3854908162664073815f02c2056c21c80eb040e1e1c4828d1d000e25c401f80630c3225ba21cc0e702be10e403c89f70f25039e0d8898702b6040421c816b12f618944b481bd0f92039c22f833a8873001c01f8d1d12e210e430cc96b0362261c185815f02c2056c00489b70bba0e242fd8d9f00420d7e4c881a112fd06c64bf8a0712d60034185815f02c2288c4cb89f312f6065401085fb0bf21a7c2ee86a7007e06c44c583431fee3a9c73f41b1940e25ac18589e512ea288c4cb89f312f6057c0068161032a00842fd864918ea08ac0d88619079e0c3451089991eea42941af4a219446265c5038a2093e700340af816102d2064401085fb13e5288e503896b036200340af816107b218644bd8a231316289e1a18a259de6008a511ca0712d600341858cc9007e000c8664a1f8d4a377a30cc00d02be05840ca80210bf61a7c18b833d068618620d8ca0712d600344f289750616057c0b083e9143e262c205899912fe28844cb83d907761b0436485fb0006008401f8195036128864b5800d02be0584511816912f606545104a2392d6057c0b08191144300842ff865913ee0632252cdbb0bb9081e0af815d02b6081c2524a1f940e25ac006815f02c20d0c504cfc10045281e4f2897513ff024c4fdcd170202116c07649f784aa26124fac0931a2d27ce7e585dc93df036c4bf82531309279e2fe861d215927964bf80e11309277e009801112f636c44b746079dd2077a02cc15f02c217fc3038059130e00341a1802280b305740b081811cd2070c4b78041001201624eecd0f1325276e049896b049206340ca895712f5275e1f58d4b0662394c28b8d5293ab057c0b0800d004638cc7fb49cf828a18866a780e30c421c8a4dec3411c6d26d61208304936727044d989bd022226d2262c257098927262ad83f104ae35224e3c3411bd527160d781809373083c0ed8e3103b126de02080ab134b40c42ee493d82860fa407a48af84060aac17b426b84d6035c07d487b809641b2437c2b3148d1c1630e86790e0921a60258f3a90a30be418081f08f4f0de477247a5842233bc0dc479b84f2098417c82468e131c240c54799830600e406283228f2309546e34067850e070201dc31b020234ac01d80670176101c0aa86c48dcb1b94034478d86921e2e12a893c8ed30c0418182468eaf0e241b98e2c8e23065c63a470f8d5e1a8c1968ea70629032e71380ca8e13020401246659aa20fc4356871f20a5198601681048cbf174415285831bd1190604484d321410b4e169814c83ef33ac10782f903ed18e610980ba8c4b367c22b8d948acf12e47a684bc8acb0fe47e74549880e3cfa277c5071ccd0ac61588f72894f087c24384fe8883120c2b843a18a4a15ca1cfc5390b750d2e292856e833b0bfc0ce42cb883238ea164c3b91eb90ab6145810484ff0a2c2b742378a7e16ea057c3b5015d072e5b08bed038e29920d5c48919ae15c42818532834f05bc34882c90395067618082bf058606140dc40f98ae606f40e082171c0502fe0f48ab0815b0acc16f8304812f13cc26f408f861231dc6f54077801a00444d240339ffe) (ReplayFast.packedGroup 6 0x50c1f48b0b01b21e4a222c4450b411a5e2e984450d2d229e10d84fe8d2f1a5c39b85a08b332a145498a7f02222a5227ccb0b0b32007c4e642b380862912110c5a909761414296854d050a10bc1ef8f4505c60acc18284f904411cae2d1841f0e55219e0088d20807b0d546d38df7036a00f240ac43506d11ffe0278fc8841f3bec2728df71ec2083c12081de8ee3142c1e64741860e0d0434e8ea508d51b3612280ce8c8306d41aa8d5a8c470fc412c8ca88c330c243c245278a1611ba226c60318ce017c18c81371e791126366862287430e842248445088e251a224c3a1128a11344b343a18886112422589488443170c2e28571060613fa072c61902d603940d3c2bf0a4d039630c801b08da15c41d080cd019e1d040d3845b0aae0394173825e834f006c2b883a1019e15cc11081a6885b0e6477d4221803615c43a08399000a1e2c258836c834f033c3a082c50a6e05ac40a8d9308da001427f84fb05fa07ec10a8221093612c42d483251fbe0a7c0a0813508a2113c19d8557085a097c0688771034e208440787c90c821ffa3b8c87310ce1f4c3208840834f00dc19d846d02d609b443286b9105e22e44558771114e211c2e882d9034d2196746816f0f9620fc418864185ae19023a0c2c5000a170c2e5845308c2173469d829f09fe12c409a8fdf0281166607b85990e81205610f81ba8f173bec27d437d874e17441be46b98d7208ec1a4834316f91ae64f68b7703422d4a2f7cf810d5e096a1d8c5d11bd10a2e1458570834f058422183b100ae0df42f7840f12c20aac0d345ef80ae0ec40b085ee86fb110c20b84650d720df238cc195032e284a361c1e915011aae355881514091aae0ca8197146519ce5b18ffb16d5186e5c18b7907b22e2a30cc61b19a2186230dc61908de140c2d882ff0ae5186623785230ad518462e882cf1d221cca305c5d105aa14fc4d08cf68a4f0a1429382468c130b6c2dd45fd88b20f7a2f3ca0f061a27a403c8a13037a0d6c0cb83411011153628290e68a93065c810451588a2115405344eb86161b9a252c1e90e310f7e28286c287973bdc1b443c1871a177a1bdc3e1078d0dae7518a5e86bf0f7c275425b861211aa128c2451c0605a42a685308363435450b415f8682253a0a7c04f1e7504a62838a5e8233014479d40e78022247206dcd1b071a36ca059c2591d1501360268047131600a44c780b302460f1a059c0b3067a02344c3809312d600340af8161079e2892049c04d0126345c4ba897f01ce25c44c2804d008e262c0af815b04a6036c30e865720b63f3c4ca40e7808e262c026833b008e0e5c4c540b3808e262c0268338811b0134023898b1e7e25fc0268047131602344ba8d95132200a44c78db9132e25ac1f08029131e0134023898b1d6a26144cc8e130f1502364b5804d008e262c014898f07c20f2428589850646266412b89e701cd018e2868a5e809b011c4c5802907f2263a023c04d12f2011c4b58063130e0d0c014898f13aa0e24371404d82be0134023896b0002058403189870686008c2fc86a7008625bc046805987123fda023c04707120134014898f00b21b8c4bc4059807e05840ad8043008a25bc4b880b318c6179c3ad4047809a00a44c7815f02c225fc02c843712f2010c022896f12e202cc08c804680b301344c2897f012600fc02c897512a2345a02cc029131e056c1298ec307d20fc402c83cc823302cc049816118c61db44c28253025103761e783c6811b057c031898713be05841a180230bf61a7c025836d06e63b92026c029131e01344b78869133a012c031898713be0c24003898508da02344bc843700c325441e6404d80c6261c008830902ba05840ad806112e209441f4804d12f217942ec86770c62180c1c4811900b610841b9804f06d5013612883e900c225c4031898700220c240af8161009a0f3c06e8a2712d50376049815f02b6179430e80dd12ea053c08080ec809b01844b8804d0052263c0d8894b07950946014898f04a20f3c12d4251930a018c4c38011061200a44c7815d02b60d7c4bc808d0bca267431882511b6d06c60148437131d01861bd8063130e0044252838900c20f3c014898f02ba05841e081b106d10dee1848063130e00441bd89790052263c76e899d011a2612252c30902c2056c4d2437b80c20f3c1afc063130e0044014898f02ba058473781b186e6016c304831880c3018c4c38011061200a44c781b1086e0f1c1f486e3071201820d8c9790362261212dc98504b625e421b83c684b7018c4c38011061206c6014898f011a37244ce40eb86e60da2046c15d02b60a5433940638052263c0af8063012602346d3899106460cf452f850b0a0e26642b58985132e25fc2ad89c904aa25d40808932811b00a41f0898e80c725ac014898f07c20234014898f00c60fa41e4850d133a0c240af816100120c8c19e80230bf617fc2fc85dd1a1e1a9c01f899310ca0cb2031cc9712de00246ec815f02c2282202cc50b133100a60af805912ea00a40ad80631316037466e86c10c3a1ab40d8898701333f8419e851480b300a4031898b0362261c02c816b12f602640078fbd12dd0266031898b005225fc02c846d02be058404c833d065e1a9c35885f90bda008c4ed89fb12d502660d88987005225fc4c2805902d625ec4aa8323132e0f3c11a83bb0d7e)) (q (ReplayFast.packedGroup 6 0xa1403c8b6d17e60c2476e8bff077a1b043648c5b0cfa063462b822902e6043c0014285850a052447188a511f618f431f84130d0a1b3c1fa83bd0d9219f462b82a5052d0aa60b382a90433086407a42a9827204ec0b3800504c6220457f85a105522cec21d80c3025d0aa609c816704c604ec4408145053b2abc76e912d17fe0fb45f94271845a08c41d841398276059c12480f50272238c135c0d915fd04e62ba86090e8e18dc57f83cf02d6034c06c82530f3e2d6c062886b046a08c45e183e307ca030c85d8bb10f7a044472e844b0271057616f8851053904ee0b387f7027605743f382630faa14fc11bcaff0417094c03c415d8fce098c3ea853f17a904ee09d87e30fee1f9c0b3846d0aea034470e80f501de1f3c124827d05b224142ca859b069610843f7853908260e7c3a486690d9e0fd45ea816b077a1b2433e8c5704e2157c11a8b6c82771fdc3f3816708da0f3c1e4815d0276166c3f483b90416098c10ccd891209082e3f380f50faa14fc6168bbb04a62c720aec7f70fce059c23685750b2a1fcc0ae801b120a03d43ea82d50a7e08dc3a387490e6e189c10585110a3208643e9420b920a1f543f9840f079e11b41058533037e1eac060826b0f0d05763f983cf0fce11b429687ef0a2614e40ae820b1c3603d2105cc311786098c59082530fa90576077878704c62c2c590413b8fce103c3fb85d102ce00142ba858f01be0b3c10587ef0a720e7c3a387490e9a18dc36586690c4e0b2c3e9813b01de1e1c1318b0b04ee03ea09dc2bf02d60a0c06082470f5614442d4815d0552111c2fa813b07ba014c1ba830d070e1f72105c7f7000a163c06f82cf0ba21f9c0b3816b0036069c3e982a5041614fc3ea826304c203bc17c82fd04fe14442d481db0f9601340808079003605ac0dc87c902de06660cc89e8841705ac0d387d3000a163c06f846d079e0f243f38167041603d43ea8223161230b458583ed0f0e30a4145c28b1f720ab2105c5750fee00142c780df059e16ec3a586b702d6069c3e9801b02ce098c13080d11c3a03bc17c82fd0f9e09fc2d4845103b60ba43ef837d09a6082c3e4416788da14dc2ab872700360bd41d081670fce0b243f18451081e11b42ba859b0fd20ae416e829d087a0ee412f8107084a03447ad86d285930e8417a8727003611b42ab800508a2166c15c82dd053a097c09780c301dd059e1d084510a6e11b42ab872700360bd41d082d705ca097c07781670592034400285750b360ae414e8107025e0a14187416785ca097c068846d0aea11442cd82b9053a059c2618107050a23dc1da8782859311b42ab872700360b5c172825f01a2056c17a85370aea0e9c2cd82b9053a130c083828511c623ac47b840f087a175c16443a788a20e8216bc3a105ea11b416b82b9074d0b5e17a8727003611b42ab8537000a15d41fb858f05ba0a7412f8107025e0344077828511d6216c16b81490c7a1b44213843d061d0fde1d0846d074f11442cd430f81862362076c321117a22e446c830f01d90e86002842f06e10df600d816b037611c424287390fd50c760448aaa85eb11b4171c42f0b250ac62088329074e0a661fb8694850b0b6c2fb423b89b6088672184d3099623da10cc16b1fad082e4328b6882cb0f9c067411f882e104446740ed82d61ae407681a3032a2eb2076c16b041628b2051c0051df101d628285a90a9a14b414282210576028c10d8305023e0b8c1ef845101461534110821b0a0a16a4296828505760c1408f886f05c2059403a895505c60f7c07684b50936144423784e51c9613fc029806d176a0e8422782190f6a1eec3d687b90f8a1ebc3de87b7074e105c269860a8433057437d88d7116e231c45d837d11fd05962a68221057614142d4852d050a028c10d8305023e0b8c076848309ca13fa03ac5050b52153411082bb0a5a0a14051821b060a01d410c811f05c612d424d8d07121a11bc0b28e4a8433153411082bb0a0a16a429682850146086c182811f05c612d424d848519da392c4868165901a203c40888091042014c1be411f8b5214146e940ed85da0b7c2ca4075832216a42a682210576028c25a8ced000a280c19b803700ea030400f80ed02ca047c70a840c823f03b4002816b0442028c25a831d0b522ed410c8a130416047c43c80d30f2d082e219823a82cb03b40c8803709f21e72093c599152d028e282846f0b5212e4282852d11562ed440f854d0442185c17a847105760a1424d8511000a17f46e989031d560594051890b024e231c479877f11122164040818709962a620b2c16b00e20592093c575024e1cf435b820b0ee6333c460420b8aea049c39e86b70e76189c14c844504160ac2222c7bf11ba1dec469815d07561a5a14cc6e101820a6409081fb05621e8446e87eb04e61b5a158c3a909e1049e7b784450562234409387ba8c2f11c42d484b9050a126c28285110daa11bc669805300e201cc2e485951206243c37d87ad0eb21ee430b87be921f231c479877f10b2185e0408616903f114422e83de85eb0bd42fec44f0bf90bd645584710a0a16a424d85110aea11bc4078813103e204440b83a90d2e111417a873d0d6e13c2486c15b02c22442485cdd3120b0b74130490385be381a455c5a90a9a14142968285115615c2093c1270dc122ae21785c307bd1a5e20786968b43) (ReplayFast.packedGroup 6 0x4224592452d87de273a295c3811a0914a6005800f135513e602184f88a4b0c2c5f444f9838e338a278c1a11c8d122e858848a833f067c55043f788a60fda277c379008215f2276c40b1d5e117c36244db868e06843778eb8899f13dc24644b99496298414a8a728943120c07241b9842206e20d1c1a30897002c0bc4433861224e2069c43301a5036e18480da84db09b44574447801a18ca222c009136d03e614480f88867034484543b5860e0ed2213cec9030910961848a7c840f0d4410344178612346a206c2db02990fde281909880ef004c03b43f580260c5a014c029131d024e049896a87bb011c4c5408d811a261a1e4c30909410ed600685da876320cc3e6807f01121d8c31c8824874f34040c543a39a3a001c01a804b1c510e860e38d2e873f1f2c418807f0ec10e4622b845909c90df60e38aa886b7115c22c84de861f20a40b7885e80e701cc22b83a085eb026c0fa42e9838e3032171c7d510fa022442142df800a115c05342d9874602820edc1db0fbe1dcc03e884885af32e4276429788da1544272833702d6122c11d81bd052e2084402881b1b6a14ec60442c7846a2b5a156c16b190a06f410f848a85530d1c40442a790fa210c269888a8473094c11c42a583d201e2039c073000a19aa00fc01f0ebe15a43c44237873a1c02101c2370406237a14bc16b0d5605ac4598b86846f08dc471853b110109fe13b872a84e339cc417402b82d6087401581b883e708540f9423998520fb461641ff908603643e741db83b61f3c040875a83b7022403f8764839305ac5748adb032a27620dfc80501b21f220cccae303322ee41f68bba83330fbc1f88bb282e3095412c839082cf00140b3407380e60014229868682cf07cc0fa8213014105260b590ea827716845858786827301e4096c115153d043e03c825515fd03b6105888081a72b2412a8ace80e704ec03988e305b604e4069815b02ce11b40b5857500f20954440826301a23874077884d04fa241413085950b36225417e84210246043c43582a501da05245b081090f7a1b1406181b90792204c5b181ff0c22134c651410f84fa241444a826301a205ac3cd80c10a561ef446784470c6903b60b3807301a604e403c82551102098c077827d04c20bf417c846d120a165470e884d0276238c16d816b0aea066411a8d9303b6237427085a909923052039c13901a604ec0b3846d02d615d403c82550472098c70e80ef04fa241413085950b360b1c17c82fd02460ab4039827f034e14442d481db01da04b4087884103923a32087c0d102d606643aa8861104e0a9c0a4810f18ae19e436281b9100605c42f2419981a201e40ad8199046220ac3a88149021e06fc3fd81c98d8a32120dfc1ff0c2205cc2678784833308b42e8815b055607f4138868f03d2441a096c16b16c20fac5b140ed80f2056c0b5883f10e60aac36281b9104205bc4be819880e703bc09180d100f211b40b582c9025a03040df82a50292041c0a086c50186014c0dc85310b6a126c1658073055207f40e486670e8618ec0a68f1d00f607a405e8e970f0501ce1658d931a6201cc036848d09c20d6c14b86430e9a0b5c076882085af14e42de84c911dd0b2e42d853910a90a5e0a6815b02d63c740f481e50f061dd4138861a829305246cb8296825b0b24002812d057e04243e285390f810b26452853911390afe59783eb16610ab627781670472098c70e8139057e14e442d80ef04fa241445285d508da0f242ca834b04c20bf4163813b02b605ac2ba879b0d8a06fc0dc80c3054a208415687c4857f059c23683c90472098c077827d120a16541a5826105fa0b1c70e81390276056c0b58575113a23ec42a85d109de1e6c36281bf0372030c152881b0f820ab60ff873302121a0a11cc0d3027201e412a813b02ce11b407a82370406006c156856f0696164c09182bf09de08e215fc3eb07de2bca156c46d079221fc11c83eb07de0ee45798123110508e657a83f10b4207ee1458be8837f21cc29c887081a7059c09c80d3037e07ec07a80ef04fa098448282fd047205ac03c8b5d0d8a06e45058195104214e440d42a9907e14e441d423988da16541f5834b07922f2a0fdc3eb07e2098c58282370406006c277856e837f034c09c813b02ce07ec13181bf046e080c14585a115dd08de29c853d1115080e47d853f110d06fe1318b03037e0fbc2d0888b184a14e4443892f04fd07ee0b3846d01ea03bc13e89050b36048c5e441bf960609645d340d3827604e40b3846d01a603d4077827d120a0a12069c8e305b617440ad846d0aea098c440853b11be006c2b780d30f3e04140df81fb10d634dc17141fb80ea1444236816b045609a429980cf0b5608dc11c867f0d2207ec0ed8835040a080c3bc802b102508de002816b054a0aac44a88350b1e0774039836e837f144429285290186238443587bd04d20abc34081be81a7034c577413982ce04e45ea421981861eba09cc16702720fdc11b821908da0f241318aff10fe22045ff83ed0772220c0918bf2846f059c11b429d861624ac7204237849203d411b4285885e166a09cc13b02ce15d409c82a9050a03d4445888110ee0b6c30487470d0a2bfc2d080c510be0a9414e8145052d0a1623682a90b3610842ca8139079e04ec0b3816b0aea098c06880ef04fa09841a58123058e))))) (q (q (q (ReplayFast.packedGroup 6 0x38541af856b0b5e10b43718d1d09f604c40ee81cb02c20ec455b413185420c24774818119d634d4098838f0d6e1ae4188d057165d04c61848b1516920c4455d40b387f210141858bf701661a0418585650756116c22c844f070201fc098833306162fec6008bff0d2e2ff2098c30b1a7616cc15c813107850cce22d84590666174c1858565089e0c6c6d0807f0a6a3f7430f80511c4e0a841e1cbfb18022ffc3228b3081670eac185856507020c6c6d081f70d0242340c181dd17ee2fe4059863d1fda1ff21d5c32307c214941e184050d020c2c2b284fb07f20c2c0fb8bf7075625542b543c388ae367c191821f86160c2465e41f788ae145c239844f06be145c227821f09ce0d6c340807f0b5e0ff422d845907f20c243718371009e07dc48088c90fea131c5898ab9028a2d1a0fbc68100fe11cc28b83f90bee113c22c821f09ce0d6c22d838106120f0c23b88cd099217f44258c41157e07dc25183b087870f0c622447783ea11da2fec577098e22fa1e1cc3f0b3e310a10fc68100fe11cc2d7851708b2113c1fc85fd06e200141ad821f0a0211bc24383c3064517f61848d0911ce23d447c857717e911de26384768a2f0c2c03f8c010a4a0c2c28b8af50aca2fec0c883e9080a2ffc2dc860b172d156e10b872c8a2f101c29245138702012c22b836c88e711cc3354479889e115c66f85fc88ef132c42e447387f21a0a20cc0ad0d050e3e1c787e4837b05ac0de43ab875623c445a847710390eae1d5880b08e620621d5c47908ea22c21c7c7f10a261fd2188c1450fc21d7404087d082c320e441e84750ff901fe36583f90d960c2c2b286910d021b3c36886d309f6101489686fb10f6113c22b845b0cfe0c442ea830b06120d4405c831b0a2e156c46a877d11ce230c3f6841902c210f41d5807f08ca1af41c74517861631245608a7b146202ac28b455b8daa1c9c274855b18991c9e628855b188d1bee34886cb0d9e1b44340830b0aca1b4c27d88f108ae116422d84070e02231447e87f1098e2b0c58d814516991b566278c5309d2312a369c34f09151b4622b84051b3e15aa367c4570d961a0443d85fc8a2f1ddc28b85130ed6373c3c046cb8a4a143422c86910d021b2c6e8411b8236033a365c4350a491ae65818ab3028a2cfa35bc8931146144c44f469180e633b2340c6810d220c1c18583f917b50936210824c8d5701cc7b846978b7211c42ad856b11f91a563908f648d231a04342c37f089e0da41998c608d031a04292c3090a4919fe227867e8d031a04341c309060e2f62340c37f085219fe22b83688cd70c2c1838bda8ccf1bac6c3808e8857143421583fd0799105e20b838d1ca118462858a5e883b002c20e439586a22552056c3950ba602b22cdc011001a268a056ca2f0cce0e542b2859b1f9e3e8419b833d015a00fc335836906e618442be466b87d210844b986118022292c0888a60815b0e5405685650b363f3c19b833d07d22b2c5228b011e4a004435f8c67062a0dcc2fb459b8cd618442cd466b8cce2bc459687ff154201142b280ad17ce05147e783e90c3a3d1a333c0511f91166e1ca8fcf06d20dfc2cd45658c2e0e54308837100961594533801100a22cc43ff8aa5066e0cf448d83688cab060477485a08c7b071c533463b9802167c5fe463997f2125460046379d121d142d2405b826e016a31ac00d0e623bb230dc42906e1185e30d85650c2e0dfc5ed461b8aca186a319c42906d118765f38cd91659186e7e78bdb0b37166c22c842c8c2f0e541b48611889e3f3a305c2591c1e37d42a24609860e34fc18a45fd870e17de22783688beb139c26f40ad872a02b42de44ef802213ba2edc5db001e00244f645db94a6002c4d640ad80e6184c05645d795fa2f4c0708b9e8b4b068423f42c59396280408889e0815b175c05682c5072a1c047e785a51fba032a2ebc3950ba516ee4e283048b47065463a447b80ee0c521c8ca3f06fa2a32056c2c5072a1c0451783371f9e3bdc1a885a508f60e4422c80cb070e13d42588597050602b2162c3950b4616ec06782b7058a3bdc2e285968ba7101c19d45bd885e0da22ddc39510f63f3c1e585a5866e0c6c2d245a38b460e5419b85bb06360f2a2ddc5a3072a21ec7e785a5079516d65e68a0b1d122e422d5c3bb17f1169677b83f908b20e1c1ef83e68b470e5438080cf10f605022d0cceb03be086c271459b872a367a13bc3410e1d007602080ab003903f613b80fc8b3314142d5852e834b107c33486270b46069407f4595808a28f22c7c25907e231fc6c045699f020964760902a8abf0d0c88e455187d6403a048c1e920b63304048451f80e6334228dc85119d50f6e1ed833f062d0abe28f851b055e1692299c5d30baa146a20ec9371a5d03ee20e80fa80e301c46a041b984f606e2071c533097e0f3c7d3408787063412042c3491dd5020e1848083195e038c761861d010e1792041c30901061ac41988089010a32c2041c5ed1e9e020c62c40b393e22d5c0d08471037a2e0c24d849309d213ec2b485510abe02cc5c2456993e22d5c0d08471037a2dec1ae89588167068440c80b315b233542788dc7151e09240aa80f48abf068483f8a8f03d213c432886550dba1c0c6d58ce5067a0e2419a40b3903202ca2a8c81908ae11644ad895d09a618b22a6c14504e914f6211873e8a77) (q (ReplayFast.packedGroup 6 0xdc422a80ef0676114c1b6846d02d6098c7c1854f20c2006c16584e504be08ec17c8aab03b602ec1c0835707ee06f205cc0051f420cec1b8845306da11b405c81f510a233c426f821509860b2c2ab820315fd02e603982a109ca2bec3618849108a042c1c68a808163001409c8fa106e21154077845306da018423680b1017200d410e80bb0702049c26f81f504762aac03c81490aae0b8c0d38255163d052622a80ef02d6098c13d814904be0fdc17c81bd87ce091c0664127800a0db405c803506e204e4058821d01760e041c181911f421154077833b08a60184236878b090a34242a784e504c6078c1018127037a2ec45dd8aed02222ca20dec0ef04c601840b581a715ba2b3c58b8b0d008a004c64941a79616094c09d8930824f01840938ac5156a038454140b9816200141b8845508a605ac0de87a509ca43dc0ed8aab0476121468482ad1c620a02058c0051f420dc422a80ef08a60db42368039016202e469e8fd91eb20e0424783031f06155c2b88296816300e400281391f420dc422a80ef0676114c210816b003e069c248848f00360b24162822103d60774058839104e226fa058c16b03ba0cec23681db073e214426181cb00f2155c05880b6858b0cec0308073054211b44d982c503b621442618557016221dc05b810a859300147d0833b06e211542108f3909e608840fa81db1365069e00f8039000a04e47d0837108aa03bc19d842102d6069c79c85e704430184039861d145227f44e88f2f1455069e002837108aa114c21684fb03ea08ec0ed89c28273001430d40b79c4621f2030c061016e078c0d3813907f2084e22984e4834f018405b81e301cb001428a40b780c2113c030845100e60a8405b83c7114a01840728123000a0db444781a704260d5c241889b09be0c2a109c16b07020dfc0ee882b16ba2f3c0e38a60834f02dc03982a1111e22540308123111a0ca45e440e580c2114c03982a1016e2254236854f05922f5205bc06108da0f1c1f983f908aa088405b854f1c3a098c1018bd4816f00141b6833b060e01cc05b82150596084c07284b10b5e34ec2b181a684270cec03982a104260cca165c48306ae0dfc280421380e6042c0848579071e2382084c8e3065222e205bc061000a0db422a842906760c1c039846d02d6137c0fa816701420be417280b71372155c0d384bb042604242bc88f7094620fa084c0f511c222243e187f3033205c40848b40834f006c0b581a70696033a110c07f00e60fcc1fc833b021600141b683c706120c1c0b584e51092216c1e182cb0b0215e442c84b70942069c4118221108205bc3168baa87f3114403042cb87e621341e3846d0a9e0b2c5ea43f3889e01821e3c45300c10f0e424884d0652211a030c30700e60a84002836f00c20f0c1fc83c707e6225c46d830917962e441f58bd50d1201fc039846d02d623ac2a785570b0215e412488e9096e069c41b886d02de3a2a1f9c061060e0fcc59543f9800a418a1e1c005060e01cc15083f9078e44b47e483c287f300141b883e900c20e241838b2b07e632845e543f388462f2a1e3c061060e01cc1508b3f02163094211889680c311b400280608787116409c81f50757216c427858310890e3e03982a1114222dc194810a8667223c4658579118d0c2e2638bd0861305ac5ae430780e62f5a17ac22b08990aee4a8877084272f3c8338b3483ef2d8c5698c5d16c102ce0e1818080ff0aec184830b17d202cc03f8f12816702cc17a81f7017202f410987530c2507de1c9830703ee0cea183c39305ea0e3c18583070c2e0aec05983ab03ea1d9c40083c31b3e0cca1e1ce69071d0bd61c78f3f03ee0bd4696433386660f0c0558a5d034229ea1e1ca011462065c4f843ab871e34b418583070c2e0aec059807f064a06040c18dc503ea229c7ab80c510021d9c42988570f1e11d400c8a3085eb0e3c18583070c2e02cc1d585130c260cec17a875287570e3c18583070c2e0aec2a983c31a823cd4340818107550f0e79f80b88763102c07a43ab83ba0c2c5fd8bf916c62fdc31e8e74871f0c2c1838bdb057710a403f82bb06cb0e4c1b443618a16134218dc39906d10aee183830906362f62063c295044d02ce15d852500fe031c059830b1e260c42199ca971382068456042bb85760c6e03f8c6886232e5c0f48aa485770c1c1848bd90166130403f83071e26067a10fcc7918f63842059c0b308320c1c5f040b380fe02cc10f832484df012c79c40b3816601fc063c3930c6502ce18583070c2e2fea03fc0c700fe0cec341807f018e0cec0594161896e3b9c2d9413195862b1c2dc8ac482170c445e440d58576077a059c07f0a4a0dfc1c0837b06ca02ca063c39300fe0d84063837b0a49031e22f845d07320e4c1b1836100fe0c1c1848c37060e0c241858c350ee230e40638edd0b7230ea063c30706120c2c61a83c711da23943fc80c70f8e04bc0858b44818f0c2c18480c7018621d43d4826f01aa105436b844907e502ce184800702d6072c0ee875080ff1a0403f84790d0601fe0fb868106120e041d580b3069e01fc0e18181039501fe1d5844f08b604c41b580b3069e01fc1508309165e2f2482b882d11321f64370810b0f6504c61d580b3069e1492059c30b061202cc5f483ab089e115c22d8459070202cc18d81f700fe1a0418483fb07fa) (ReplayFast.packedGroup 6 0x18417280a9015e01e420480e921de098401c801b00da12441a380a680f3001405880a902aa0284030801900e600bc19b810b013a01e4077827d0056274c0ca8d7f00d902be0588061015205540d384c101a2092400c8073005e0cdc085809b03c601e403d87db11523254166814d07d2190c70e874d0a6e172c2df81088153026c03082e5003201cc01783370216027403c825f0d36006c13e8039092201b405381950551018603c801900e600bc19b810b00c20014054813904a63e8405b40a9816200140aa8fa101e900be04e8079003202c40308073000a0cf40178197032a029c03683551e46187408580a90492094c09c8155041200b405040a980f20274009809b03c6001462c870f0cb100be04d80b1000a05ac05c802f0d3606e40aa8c6a805f02e404d821101a60cf40f18079003202c403d8061041204e412981890f26194436e80df04ce006c443841f015201b407f81b7005e18a4053876d0be602bc23f40a981be01e403080190172026c10880d3041204e412981e3031219642ff833d013a02c400a800b1bba0094054870681bf027400c80b9013608440698209027201e4030825303c6062432b86791d0e1e4c19e807302d632140dd80151e46122408588871d96325420986f481a70a1c6c140b980f20064058807b00c2037c05c84c101a61f2416680e50492094c12a82d30272190c07a874d08b216fc41040e5800a02c406980a10152037c05c833d013a026c0f18079003201cc40280e50272174c0858c9508720fa4036802d01dd039604d81e300f20064039846d01a2098c12f818920f2172c00d8659021636b42a740d380f20064058806102aa116c09c81bd04a6201205cc09b003202e40b381f308c2034a06fc09b00f20064058807b00c205ac17c82fb05fa07bc172815905da02e440287c901a6088c129825504960b4c27f88030c7e11c424182470cd2206c288855c80db0064030807300d9034e40b8821098e203a053c01900c201cc59982951815027600c806100e605ac29d409b8162001404d839b014d026e058801900c23b6422d815508c2117c05c8139037a082c153406d8db2278a00cc0d30032172c036801908da155c22d807305422294036801910ee0b5429b80d3098202c403d8061000a037c2df874d0c8601e412982d280db006429b80d3098202c403d80730542001404e82f105e6026c44e80e508b2116c45280df00da21142df81ef0e921d34321840d01a2097c34d827d100e06940bf409b803201cc150854b01362292072c01901a611b42ac85cb0a9d027603982a10032027445285cb01a5027600c853701a61304058807b00c201cc150846d000a16dc2e8806d108a07bc04d889d0a9e116c06f815b05b616fc3a4874d0e8619a4321840d01a2097c133827d04f21a3c0bf886104663c6a04dc0d3016201cc150806d108a07bc00c8537098201ec002801b04be03440aa80df05b64282036c5b701a602c40f1809a8033034c058801908c201b404dc39d09c901b600c80b1013a218c00cc0d300e60a840028019114a01b426e85a680db0014069806d0161006600280d301620064036c39d014d006600280730542037c058807b01ca026c43b826301a2103431f86270c860b6c2e8815b01a605ac1728e1d03da098487780e905fe006c13c880702fe2274430841f01fa09b4694801910561ec43b7806d03b1026e00280730542034c058853f112a0b7c16c809b1f41039600280730542037c16d80d3098202c403d80610b7e1d34321840d01a2098c105887681a708c40a480e500e60a84325889501620184236822110ee08ec452853f021e11540aa83cd112e034c59184231639043e03982a10c96052411088770462039403080f5021d08ee039800508c2173c17680a68463052432580b108da0014110855708c217340b380a6844302c40d381550379085622e855683bb05ac5b641db8baa08d411890c4837b098c236846105ce153c00d825e834f00140d380a681cb01cc150806100f2094c43b80b1000a05241b8845501ca069e172816682930e6c0584127961604ec3cf41139ade0632058c1130162049c5438073167a01e4150800508a21a1c1cc8b3703d20eaa093c0b1073207d2089c06101621144093829500e62ac4058845f073207d405c82a502261f3a093c0b1024e114403c80730542225c1cc81f5108a052421180bf183105261888bfa824f02c4076c46d1dc102c6058800506e2069c03080730852114c22a844f0676042c076814909ca212405c82a5024e2ac2058c00506e2069c058807308da113c19d842908a6115408580ed04fa052427280b9047606f40ed81dd0906153c13082fd09fa3ce4362835883bb00141ab8f3909f5076e08484d3078506f60a484e504fa00141b8844f08da3e0c082826309fe13f42a78e31017634ca076c06108da155c07a813901da0fb41f88bfe8207001441a882901b2040a0d3c0730542223c0028371034e2114229845509ca36bc18e80de834f00141b88453089e01cc1508895000a0dc422a80df00c211b40a488770aae03d406c810e822701e40398b3d017e044c427414983ea214467884c309bd04e6030807315960a545804127852a2a1a05cc06100e62cdc14a8c18816301e409380b1000a3e841b8845501de01840d380b8824f02c400281391f42))) (q (q (ReplayFast.packedGroup 6 0x2bec00782f384b20822178c6ab17d10bb612a811685c71a9473042df87d632a216ec1e909b10ae615c8ff682eb071c0ba42db867a370216cc3eb12e50b5611a806e8073143401c42d3846a09f2166c3db1eb90b2e0a6867a85930e2419e802e8403316c62f85c1031a062c12481e31976376c27241db8dde05420d1c19700160d1c0d180270b4a120420f820103b50b16327816a8573317c0a842b783d2026a156c14d205d0aa60ca844a854f32440b742a598ce056a14fc14d0cb10a5e00186a480ff01fc4de428b80fe107213ec07f16a909ee03f84a484f301fc27c427180fe3352002c005074509b6002852684d701fc639426780fe1112132c07f1469098603f8c6484bf01fc687424780fe25b211fc07f0ad9045e03f81168477001411f423980fe24d2118c0050be1088603f8588843b01fc71f4219800a34720a5c07f0295085603f8dd4842301fc848420b80fe4202104c07f1241081603f901e840701fc48f41ff80fe24520fdc07f1a3107e603f891283e700147b541dd80fe3e4a0e4c07f0f2906fe03f84ae837b01fc71a41b980fe3de20dbc07f0e29069e03f84ac834b01fc6ce4199800a33f20c4c07f0bb905fe03f85d882e301fc2f0416f80fe17920b5c07f0d69059e03f86e882b701fc373415980fe1aea0aac07f08d5054603f86a0829b01fc2f4400380fe000a0a4c00519cd04f60028c62827701fc636413980fe320209bc3cf07b201d459c41358812345a099c07f0f0904c637884d68147028c4fd41278202032a091c07f1719048687a8dbd224d047e0e190f50d260a8a087c3e91a2d042612c809e820700fc01b40ff832a095404f40fd832a027a076c3e500e903a61228e0307ca3c42072c3eb0ccd037e1f58d5681b309144aa803119e5034e03f87950b3e0dcc6c885208187172c7b440c18a0609141f290a504a1001e0028101000e0f94192871d019a0af400d40bd87da094c66640bb86aa255201dc0051286368401d800681430d4405040b7a24202da05cc3eb068e11a46be40b79d3202c66c38dea815f01fc67a83a0812b01fc12a8c650bd208ac32c9015030501960da8f2300ca37841a980950aa502a605381011e09029e1f5910f1aee1b0419e8c5b202a35fa051cded014635fa050cded1afe0284051c21d04f606ea050c4071a2d027e03f8e8a813b0fac2af407d80fe0de46a24079800a11ba039c34307e901be03f8e7a80db38147a18c7480d70f846d3406180fe323c64340398802048c62e4037800a001a01ac005128100be89380970ab21502016c0050c2500ae1c48636803f06341a08fb2803701ac0a0401984aa2aba002c01b00320014132401b88ae01b400f82b700360064002815108a204ba00fc01b003201cc0a8806d01ea0b7414f401b80c2115c2368215005a00ac22b845d0406117c076801b07e20fbc0fd813a8037007c22e8457005a080c00d844100da117c03984511af613842b880ed005e00ac01a88851116210c26481c916363ee41f58b12806b01b422f807308a235ec076853f10b6061c1c98198805b00bc0158457005a03b4228845f00da2bfc0398005003204bc15b829f05fa04ec060828b03ba07e404e8d9b061d00b622b845f007201b4039800508be0064228812f056e0a7c17e8d7b005a00ac236816b018207e406185311b3600d40ff820d108100d6017802b08ae05ac57f818701b2040c5ad816f0fa500b6015801f003201cc002803708a2117c076806d006a220c0978d7b0faa00b409b8843013e1db4037807d07722b1201bc037006b115c22f8038805f007c22b8035100a01e422e820315fe117c0368127005e00c4082403588be00d204ec2390331026e03f862c806b00ac00f8457003201cc002845108ba01b409782b7053e0bf401a8aff040614fc03c8820806b049c06981be8057115c015845d11c500ae00f8457110201cc23685b70aae11440158813006a080c00d844108be01b446e8d7b109a13840c384c915d2095c5d54035803e115c015881308a211b42db8557110201cc002809b006a01b422f802f1af61f9c330884d0ef2027c0c3807d1539026e46d801900e600140b581331b0a133443582b5057220d4470816f0aee2e3a015c45108da007c22b85b70aae00ac03c8203006a00c486740798036428a01ac8db08da16dc2ab888100e600d444a858318662f141298b22806b11b42db85570032048401c402b8032001422f812e803f028c01a806d00f2366422e846d08ae01842ab801f050e00ac19c801900e600140b5845108be03b40978d7b056e0304061809f053e0c8c17e838703763da404d809d01421db444187d5108621fc03e83b9026102860cc853f04722bfa04ec19911161fdc0b8826a813722b43bc888111c6233c43588db106a1f9c1d9811f04d210f41028c9a80f30064228845f03f101be10c887e806b007c01a80378136041201ac01900e6001401b845108be01b409782b7053e04f417e839b0175007e1cd845f08a2001400c812f006a007c81f806f06dd00d604d801f00e600d403c8c84813700bc0364039824e2bfa00fc39b00c200e404d8457003e117c093401f803e00e44e6406180c201b204dc073017a01e617e8301053e01b600c800508a2117c09a4061805e0b7412f402f80e60bec17f829e803302c41cd809b003201cc01783370216) (ReplayFast.packedGroup 6 0x45c3978c9302663ccc168824b03fa071413c40398032017c02e803902ee2984534819702f2147c53841799c2217b405d4177801e08e432c824d190619340cb817904d205dc0e28e5f03ce0794799833706263d3c02385750a3e02ec4cd813304f31b6c2f5424d8626003c7a7851f0176302201cc313178e0bec5ee80390312065c38d820117c907ce1c6827a828f065c79940e3849a0ef205dc6c90d6202c6058910e80bb017c02e831315422a7c51f800f0a3e053455786590cf609547088d8b032a2ab405d89ba80bb006402f814700ba147c18980e314c226a45388195034a0ce2071c01900be051c02e851f0626003c11c864d0cb219ec03c850501c607cc13c8bcf0742282a13cc279032a0e847088c1084f3286c7e68a1883e70dfc0f940e386960ba202ec51f062634446d3835506e60dfc1e7805d04f2299c28680e284f30dfc03c850d0a0a2f2c5fc827917f9038e1bf80e280bb01745308a710a9a029c522405d801e08e47a781710c9a1b24302910f1822071c799901b00b9051e5e382fb14c608e433d80790a1214145f28fcd17c5038e21a835f01473b7422c8dd080bf006402f80a30626004c1c740a380be0c4c0518013003224ac7a781890cb21ac435285fb01c60a2c1d5807306120e42071c9bb0626004c7a786b101c6004c4d487191426045c0868d8104923ebc50b40e3802626a450d8a0b0e320bb202fc3130146004c00c805f028e038c19989c081c7006402f814706260d0c00984470866038c55241478a3e051a02fc3130146004c00c892b1e9e19ec38b86c906a6006428f80131e9e1ac44958659031217ec1d5869100be0cec0f983730af60f6450c433b9256196419d43ab802606541d1cff706861c221cfc373071215ec1e28676871f0e3c1998358871f0c4c009833306db299c5e58bff154a2fdc12a8197022d0d665528bf7032e0c4c0c4833704022fea051c51f01450cce76e8dc907d20f3c1ac40a381460c4c0098333154a2abc21a8a9f04aa098411a896515590d6633b80e30af50cce0518019028f0c4c00987a30cf61a440938bcb17fe3f345fe41279dba37241f483cf0cee0ccc071c38906e62052051c019024e028c0a385090626004c495864d154e065c0718710828f0c4c0098f4f0d622abc4e38aa68147028c284812700320c4c0098f4f0d4a1b2449587170cf6062434881471f563b7c5e64147980e051c0cb8200828f301c19b8c148147049c00c831300263d3c358892b0e4219640bf818901463c7c1c68e171811028e66e86a50d9200641ac83cf07b20db403a80a3181230440cb8fe281471b2435889c71bd6051c19e80a315ed0db66038bd30e36306a1acd10f22360fd2093c0190626004c7a786c912561c5c33d812706a71a441a98509153e3eac556435386261a44009892b0cf62abc54f8fcd1559049e00c83130d22049c28f805f80263d3c364805f07b2443c1998c1106f229c202fc01302e21814495867b181e306c5378bd3038e0de416c825500be08a2093c69100f214240098019020e0d4c0f983730af60f3c1ec81270bad0d4e00981890c1a3d3c35286c9125619ec32c835307b21ca473e910f077a0ca45ea8c1718e207a46e54353982a306c86f8bd285eb0bd40fc4309879e0f6403a8aac821b01141844019805a006201ccbe115420cdc5ee4019821a0064007800b05f6081c4d44019821a44b418980ad0072006449586590d220ba403c8509069626ec1878a9e86970cec1858123046a2f4219dca171436437c50542e994322ab41858c14803300e4086833b032e44b418980ad125619340bb80191f120ba41c84019862624ac32c8e5f032e000c352816f192209f400c819f0a12377c07183370d223052071c0e312bd0cee8968313015a2edc602833b17ba3e241018c028677000c352816f1922377c3488c06803324ac32c818d0676006454f42e9832e0cdc4958a6d05d23922071c013062624ac001827d0c9a1a94115817703860e442d480e28677065c19b892b182e2f4419cc6591c210c4e0218045147d0436086801306262f641c0842f1ed90c4e19c810c861f08d409142e3885e358a086c21905c600e428f810c85c7147c171869100720c3c5f8831317922fcc5f6823504aa12740378bd90a563f92189c31306763c2c5ec433b8096000c0c7430f885e3d8a171c51f061e0b8c0e583590d222fc45e4823503f10b8e03c82e317de013c279839d223d0b8e348803917de07cc1b9837f17b22f245f883d906760b8a0f9c4f30ace07ca19dc67d03ba3f3455e430f86b20cec187804f06b200e41a5836c861f147c18783528673003c532410d86722f2202fc10d00bd0db60278f3917b10a9e15383bc86b3010c532434b80060cec0c78fc7079e0d2a1a9c35306762f64551837f06163444507430f861a0c3a1a9c043008a29021a5c07517e10cee1018bec86730c4c495865917d6065c7088bf2866f01141054061808a0182199c0450af50c3e5e48aa314ca0bec18e8bf2853f0a7c0c6403980721aac1878be8863b09540a5430fa25a147c0168bcb154a0114187865921be2ffa13cc23504f10c3e0a681a50026003c4d8820714ed0c2e005819506130a7c7234307a10e0ec217dc013001e298a178cbe9015a2fea01cc2f1015a2fec89680ad086a00e476e886907fe0fa45558c1714da)) (q (ReplayFast.packedGroup 6 0x2dfa26bc38906e638ba269c03916c1134660684951831133624b8b3c897b074c25e41ff83fe3e72264d0df18f637fa20cc419149d0b6e16d8416857710dc15d420987e20822256c0410959131e02084248263010c001403387e200ca01ccb69098e04c401c814f10d23b7479d8a8d06be0fa401f84be875700341a1815118be0cbc70683aa8263120401c8b5f04322a341c6807f16ca2d3c0f4813102a10b7686f8f7f05b911a61a18468880710a420144c796c600e45ae802d149e0d7c1188b2500860a7424084c380322d3a25fc38d0ced12c63808713095f0e241b98e2a8807100c3b844ad801202ac7418188894b0dfc63444a3809e0e6c1b844a1879e3c62248c37f1a2507ee21483fd06f500e65a78b6900321204248803906fe34444f4837f1e720c84027804b0ce20cf45468a4f001211ca01ccb5d169e2da400c8b6f03f600d45b6825502522d8c1f580390d2907ee5b38b5d169e00645b78b6b03f62d8c24ec5e302f107ee00c8b6f06d618445928b6d04aa07ea248c01916de12441bf8f39064a19c41e783e10a7a2d8a248cb6516ce07cc10c8a8c85bb0e3416e40b9834202e2242c03f1e9d120e24a8b6689032dbc24b8b6880570d1c015447986860034387447788460b6223ac34703420024384832c85eb051417a402b80560cb2239c38d008a10ca237c38118d111b6004813288d70e3466144698e1e055222cc14914f10b161628f3285e7095408b426185e6061208bc1171bf60982087c249021d0ce61ec833888af2d9c1a98c1288a319f46fc42f380d200da0ddc2f303760a0481e444d8c6a371a225c14914d911262d884ba806716e40194445801208e2220cc7d17c9107e0208a4a883b010452b42cb852a0b2a20cc04102651056008823888271c8c6a7440d80120852203c1a102190186006806085970b2c63c440183d2125c04d4215808a0a5410a43ff805a0d7a1fdc43712c9099612c826487f3003450543c7801a0f1a1dcc3b9078d0fde12a83f5813e37ec03743c5878a27f40048a5887e728340058b5e876736341d943cd801a2732128c50707c609421e3c9a9002228321e2c00d0022269a1e1c00d0773002453143b39bae2d4a1d8c1bd1bf6088209fc183027e0612183c30715f50eae15283168743033c095c183025606121c8c23d03050e3e4da818486db19b40aa420984ae0822032c065006d0b3e167865e84f7010413d40858022021203ec01100f90a1e1bf816285030a1c140435f85f64102060c0c101b303640b4435986fe12fa03bc0770bb50d4e0b68018851300344b141ab851206aa1a5c07522520f3c3eb411f80061a940fc811f04f90cee73e833386661ca219cc00320bd0cce1f4833d066502460e3837901210cde0a68338866735fc6f78d16863f094c1f6808286130d0c0058003129e1a941f4868d00e50c1e86f8afe85eb0fc412c8620837706ec81e42f386021da449642bd97fa40d457a411f8322047a0fbc2491279049e1c681e90261024617a817e80330af443482bd029e024415e80190ce23cea017c71f005d024615e80190122018c8204091857a018c0488019060e0af4546812716bd024615e80630032410400c8b61057a143421a801901220f341ff8a8d03ee0fa41798b6c82bf00440af42e9802204ca15ec01901222d8a13dc00901560d1c0d082719e1205fa105c23116610066118801901221aac59841e7a00609c2048c02d012102a659780ad166d0246118809101522c920bcc231164905de12a89d681530864054400586aa040400240a9846202440548a4a826f0e8450d40a98462003c0f38091150e010400186b10d9202a459680b102ed02a60078a870082000c364813701520f640bc4137826e443c0bb41e78462079c0488b2f01222a1c525800f00822a1c0568625166e082c59941e7846202445968091165e292c0488a870026010400186c9143e05e63488b3882ef147c59d40a9966a2a1c0738a4a814f01040014091876e086404840a19da60d0c7c54091805a079c28f8177014202440bc8019020e00dc5278b6d001227a40538ad30ad2361c2a640a784aa0fac08080a7015235c41e782bd00360c920bbc0a1012205e400c827b070239a47b6838908422a3402281dd02ed09ee04880a100320c1c28f801916da3d3c05d40a1805a006482080a083473a9c21940a1812200641838f4f0d9201e434885090ce6443c5b6409182f2068c785801904f60c2400c80a1149e2a345b0800903d2051404889e91ae60e241a88de6814300645278ad316c2002431280a113d109ee00c8309003209ec12980611519068e01681a300323ec400c82e9061102160d0808486132d840568b68860f010c0228a3a85d305e4088827b80322a345b08a4f15a6052c124825516da1424183427984b61b1c35783eb1b1d0936527800913d1079e00c8a8c834700645af417980322d72089c25907e2044a08dc3cf0772046a00cc02d003105de21986c9067a0c7a079c14301e503b62498a6c80bf0954130405d8496068a023c1c703f1006610c801880731abc36380b08033017c02e801915420c4c54f8a3f154e003c0cb814d04fa193411a8f33155a03b4554401980ba017c00c8039008e05dc0318a6682ef003c0bb861106b105de355836c808f0c4c2ba8047178e0bec531898917ba053419b81970c9a) (ReplayFast.packedGroup 6 0x38441dd8c5284ff126c03d813900e202b426880c100ce05440b58c5b056e07cc2288c1b080a305a033ce0302d20e4410b8066844330242288bcc83e7307c5eb8c0b0f222872060c07100f604e4110827f01820a441a7841f03e62fec60a8bd10bc608c459b441f97e210145f7434f980e101460242b7822a16d2148c49b01e500ae5058bc900562f3213fc49b17ea302c0f980f31831093e32c867b1be5088603d813900e2081c060849b044212540a88c5b049e301c50c80ad09e23052127c405049a125410880ad07263abc57d424d815a2f42110c327069e302c05681a109a20adc60c407180f604e4038849b02c2034e287807880e301ec09c849b02c201c4312824d092a14dc03d803d08e2034c5fe8a110c76097c0ad816b0bfe1b7c7858a670a62002405581dd04422cc40e1805103920dcc7c840d3892a01ec01e80d3049e2fc450c8c15071a049c0f486c1095a29bc0a48c9709422ce2127c07b007a097c20285e3142e2fbc59b84c7089508860c2818104560644110851d04fe0082069c49500f600f40698a191e1629bc111c04100120a72069c30d011a1254238807b0936167c275815907ea1bfc36f8cb71e16093c0e1851b01a612ac1118586849f0fd4127824b02d619f427586df030a060411581910a421474113809b07a617542b0829103ca33e220cca0f088a2992202c1b708021bcc0c883b18306060411581c301a5093624a807b007a282c5e98bcb1792167c275815102d61bfc0938bd11e1629840048907165601447c883730952172c1cc85f480e3126c1268bf500f600f40388bd7075f18e450e8f0b14e601042338009022e317c0b783b1192217640458d6680e309345fa807b007a28740aa8f0b098e29ca01ecd111ec201c401e416187ca25540b48d13048a12240b08534849b0e4c12642cb808a0b2a133c52904cd0c4e1d7831287ff00242a742438366090a15dc05105750ebe022841e8723091467941b383660e4208fc013023d0d3e5fa8207143905e622786c482732a342618b4f02722d8400c8179015a0d3c1ff80ad090200b420c434f9a2625541ca833d069e2da44f48b6506fe07a472c8b6682f300640bc42678ba227aa126c405196905e61338179005a02b4240824d16dd0a1e0568685050e3654180c4ff09fa0c042d8424d8cde05ac0018167192209341a88037075e0f3c78c867082f32d8409cc17916c62d3c00c8138830f095438d89c70cea1b0435684fb18f104e60bc849d030e04e45ae4279a2223e1a09cc13904f2173401c866f06be000c1648b6c84f304e413c85cd9ec638c421083890b9d09e6337835f16da000c35885cc8273120c5b6827900a204e20c3c035030d12760c38035093a12440c3449d890603945b64187969e00640bc8b63030e099e0bc802d04cd0ca600681a284cf2dbc3378b5f16d619cc1af81ff000619c40c7418782f22d8c133818716d5099e1c0826f1cd23db4241838908420554742873e830f2d740c3803904ce0dfc6bc83e907da2b4c36284550635099e5b7849d16cd061e337824d0b02120c14e417187b2039a045c3e9049205fc2fc8171197e02ac0a1832901160092079c5cb0859022e011818701ee03cc045414384920104004817f0bf202ac2568267030e050c89280208a771e8c32c853b0712025c755854703c637f47c3453b831213cc219833d1c3e449c0f185471ed1130e5b1817982f2018c1368b5d098605e45a78b6d06d6120c09cc53b0271130e252817887a30dfc1e8414b8022052a0bcc4c304da05e45b645eb8dc61d5c7374179969e05e45ae408384aa0fc4041417982f22dbc02283ff0595161e6a685868bd3004c1f945e79e2e2f622f2c3411caa00fc35445e1846202a22eecbe1092e2f9a2edc04516590b26358872305911766580849515f1175e0208a708ba730442498c16858b2fd45328bed22020b122e8c00914a1173e6518b6c8b9b2d7c5b189c716c9120e2418b6e8b830dcc68a459987da3c922b8c5710b3116fe5338a7314de3e8c52545b997be12545f345b794d6125453945b3809610bc66d44fb8e3e0a3427d45af808a2caa2d2c045166116262d285888b4f04cc0208a6081c7000c21986c901c5150e2a18aaa8b4b0dfc214831a8b13018c09484fd0b620a1c18084fe86270c4c543458180061b243588c6106fe0cf42c083248177000c05d45839fe62fea2c0c3cf077a108474d83688af318f45fc457780a23ce21c2c38507a115b68388bca8ad72f5c24a8bce897f010425f42c987d6385c1648dea8ad3307c24a8c108acf29cc24b8a6c8acb071c0e444af895e39ba023c041008d158e7e18e04852f0a5c73e455f871a3fda2aec235143115665458043148507de318867903ed046e02281710c5e108c0ff811b12e5155e4978bf083ef324408ec29508463c9411481f70239153e020854e87970dfc1e5454f815609c22a5c013001e29d22a0c37f0e2514fe02283388a7b010419c45318082299a1e5c393079514ae0208a4c8a4f00b45334525805a2992048c00f0121145e78b8b608a2b431c57d44dd89ba2f42289cc1f092e305a288cc1d092e3052268cd0d09a11406007800b135d128e21784a289fb0d644538c8c81db03b453544fb87d61bf20d1c3430346111a27cca150926285a273c3851a2513362668b3689bb125c5eb44d98072)))) (q (q (q (ReplayFast.packedGroup 6 0x6c1f0836b0196016c0fd81048037001478b801b0c2200f41f08323067a12941b580c91bc6032c1ad83e907fa00c42688183045605440b38c5f0cf20cbc0f580af018e2f2200dc2190035016e17f80cb02820a0c067401b800a1294002801b00b63c5c1ae8dc080b700141b58129003604e41f08f1706c203241f4802d00b6098c22d808f02a2059c62f867901a602340cb82c481a70fa41f08dd9065d023e150856b1f3e40742ec814504a61c144a98657052a023a064c42906f5006e00281fb006e0f846d383251e160dac06581051fba0bfc00d8c6e818714ac2ac40bd801e010c1e440af95122d1c5668265169502966528e46811b30f46138e87161d0226755845d1ed1011e13a80890ca50016002849b008e03a41a780f306fe3554630842702c6073c1808399063619fc22980a501a5017626f893b09c1011e0028161008e0dfc6aa826f0aee31841928d1302c60cf41e78287060213d41ae83990636016c33f842108a604bc052805d17ee0af45e5405d82a63ff47c6820c808f0584002837f1aaa3ce4137857718c218941928d131a22023401f833d079e011c02e80af0b7e003c07140af97ae2a7c13381ff16550296272906103e208ec2aa408d80f213cc04683e509ce369c052845d1ed221443d28f870a463d2c25d40a589e63ab47558f7d0f4a09e2046c4f300f20e1428780c300e321447a5844880bb2fec5338aa51422065400e404795462cbc5fa8be90a0207fa002c00502da01c4052400582c205e40238bf917da00146018197179e00b4535800f00ba285402d8af907da404c0de85ed007e403a02ec27b00b9016e00380fe800b05e40238bed17f205845e7805b142a0d546d3800512aa0f3c57c8da50179016e609808d14d6003c05784d1032a016c60880351b4a09f4020805c815f055411c805c811b2f3c1c08149192e344c59a83cf1b4a38e202dc05b00bb0864554405b832a0fac00780410156326459a805100ba191c808805a80bb1a9c3288e1703160e240f1821306e1016e2fc8603004a008419e80f7064203241b9805a808f011c0b0817904be00b402e84950b6e302c00781c7032e1cbc326823904fd0176186808d02b605ac32385ed0cfa01740578137000e051c08a901317ed051e57b81471489001e1188006826f02bc07f813720263a1c603413795ee2bf4522819702e903fe10c8231020206ea057cbcd028e298202ec16b0bda056c36e86470bf21c640ab809b013e3ccc1688a611352384402e408f97ae302c8098b00808f058407f8f0b008e18e45e58a670af2056c00780af0c8e28440bd8355046a25545fe4047808e0d546888da7000a25541b983cf011e045478384950ad61b2485e8c1c811f072c5804047808e255401a833d011e12542b58a1d0392307a047c15b011e191c09b8a70808f06ac24a856b0b6e30740078235008e09fa0d5c15b0c8e06ac00781c7015e05ec2ae8a0a835729845378223135103fe0b0817917ea06ac24a83e5006a369c07f425f97ea2fa45f5849509d6065c3238f330a49072e57e8565148906ae0b0817917ea2fa45f8849509d6097c2cf86470d8e0aa40d581cb1a220dcc0df42a98292325c2508b2e84ff08647cf40ff941e2f2407f8bf2844708d415441c9832a22420d5c1cb1a5e283a0bcc1610c4a086405681ab07ca0e5464b8178835702b4268816719220864016817906a2250c6d08373079e0e4c19a83e90b561bac31e8c0103922ff20bcc71909a2056c04d864702f23ccc397837d18261004606417994da07a451f41579426300c0578a6881e703cc7a081b30c8204146aa837f0aee31841928427067a0f3c0ea892d045604bc0a98c0115ea299c5088aa5166210345e54153993e2bbc5808e39159504be5fa8af317d22a8c5e48a9b165d03ce07980e906fe31842138163039e13fc18d835d08aa05e2079c1b301d20dfc63083d1064a109c0b1867f03a6129c0ab8e65030503a61f28e0312aa05a4689824501d212dc0d540a5869e02940978bed179e2fe457c80b7022a304407984d0825f02941a7821917da304c5e78bf9155202dc608802d14d601041188b3503ee03cc2688166814b0d3c1118bed18262f3c5fc8af904a60fb43a78d791f4a2cd4028843119b630346548aa9073609fc0a98d5d025e347c0524223869e001410c8bed179e2fe45548a15016e304411184d11e160e642e58a6b0caa1394020800919f5088e0028a1504322aa41118f0b14d50d3e1a7837f0723344c143434f815a13441a78af904222f3a1a7c0ad09a200dc01d803f009628542368a6a8523002408b4161827201c46aa8b6680e301c40608219154a126c0b08aad15622a7c2f18231150d058606c816100cd09fe0da83550f3104560a8811502cd07ae58c8211185504566488c5f0131030610c813880e3030408a807b0272126c038827f092a07ac2b5427f81b205440b5816718be324405881eb08a22ffc60d85e304622cea0f5cc1f17ea02dc60040b197962f540588bc880e301ec09c807101820454033829104fe0d740f54291893612542b583af17e909fe0a8816b02aa317c2fd8c5b044202e420c827f016e136c508427f943611d453840b997962f545058bd301722f2208ac0c100f604e424d80ad09a209fc1a88da10f320e4c1e78191066a05440b3809b07d2316c64881e9022a) (ReplayFast.packedGroup 6 0x5a412285a90a5e3bbc07c4049802e04dc7018169048a085c024808f1fce00d403f408f809204dc24f808e80ff16cc0ef82ff0ae1012600281370a0a091400b807f019205a40c880350092054c2c18bff17f2384432c86a3191616cc5334153868214140c385d3182216cc10c815680932fdc0248c08819300d45ed804917c901fe0b48191048a03242ba809f02a205ac0aa82110492095403f820104422bfc1a0870b05120fa468b8a1a80ff026c04f824900fe30140f4814b84322a9a03fc1510dde055403f83410e160a2423f83e90996414468b8a16819305a40c8800502a2052c10c80c8826f00140a98be9043200b409b415d800a2f620a9c0170a3e054c0ae8bf917ee0d0410c802d154a13bc533415d82ba448c6038c0307b20864553802d01ce29a20aecc0918220d0410c802d02af2abc2778a7082a7147c00b800507ba2f945ed8be313122f740a5825507d605dc33a86c118ae08a46a783bb077e0e2411782330e421c8c21e83d30e021abc2f68b2d1bd63844149834503361a620a5cbe517b61c6c5ee414797d22f640708af2828b291457b8c8b15f104de5f88aa317da2f640b88a64825f2994551841517b104b65ee8aa114c609ec506410580220c4c0a640ff86260ba2064c151013608040cf404984aa3a641f58451079e1c8c70c40178d2206cc0028017009203240278d05073a358c03c8591223e139427b81ef070e0c140e68d648093012428f8db1000a03ce5518bd917e62994077c25500820362074c1d3138a07c2064c1b301d2171c0e98181030a06bc4da40b98b8e162c0e984ba8093086400b83dd01720324552851f17fe09540d9874f01de14c42d281cd05360122077c25501b2149a076c0d914cd032610c80c881d303147b440c9898215d428f80c9155a306c12a803b007e012c53780d98022045a064c47107b23a64557802d14e2175c00880e7053a1e8c7a7857b022e126438b86a506ee092c392873507b6158415740b9800a2f6c72680b8818b06cc0f781ed03a60e3a05cc00513122f8c2388aa10a3e2f9412a8e99007611440bb83d707a600fc02586b1071611945318deb0d66045c004834c81630ee47b081b503c1005e10c8016807711442a84017800a147c00b803b15462fbc5ec8bf304aa1d3c0eb814b14c900ee28f800500762ab45528aa100362aba01dc005007602c405c8bfb17fe0e340f482550c4632b457a834300ce284205cc0e107b23a6460b8aff071a35b450d8067836a019a058cc1b17fa305412a82de802f001405880c5002e150c1fb8aae816310ec38980510e02117c7364017800a00ec0588017182a006c60b40b197fe160c1fb401783d20e340708e6315fe174c04d80170322019e016805a80772f841c68bdb17ca067c731401b87b23a62002c00500c6001400c803b000a019c00d8219015a0e4c10380d32012054462d82b7153d019e312801b8076006c5e4403b816244b400280b1040e0e4c069870100ce02b478583130076095405c80c881a70dfc2de40b981da150c14884f88077001478580b107261c0418980b900ce02b460b80d31f1200ec2e9821115fd034e5388aaf1812032450d846718b613c2064c3f7143611b453840b98c4a02c605884a3000902c605880c900ce02e4002869100362fcc5f480cf84aa3bc45f88beb08a21d3c39181d31a9e0fa41f78af31a2e0b9c36240c980ce001400d8f0b016203a4062cfe7011d02c6785801b00ce02c205cc067000a006c251803d1e1602c61188bf31546283c532831304aa0a42047c3f717e5019e49f80048037086400d405b83c2060200dc2311e16006a00bcc171676286c60881e9008a105c10180170135006e02d800500360d4c09c832700ce036477880e903ea15cc05c807901de023c0a8816718be324405840b9885e14242e180cf0191019e02d800500360d4c09c832700ce147c05c405b800a0d4c09c80c50036016c074807903ea03bc04780d281df10bc778837f09fa0da433f85ad0b1a162c22f86c504c60bbc25e8d59060903a621783990b8a0c6c1bf820e81a70fdc193821107ea2bfc12481011c8a03c205bc37f0635016e00283530272031402d800506a604e400d80c5016d033e7a4859306fe16b433f8cc70aa90326284842f0b863742062c00506a624fc09c40b981722f3205bc0af016e2fdc508827b14cd02be50d8a7104f63022046c19107fd016e55280b7155d006e0028353027200f40d9851f085e016c19e808d06fe3ce41b483250cfe0c6c01f838908ba117c0fa832d0d5a1ac433c85ed015e165c2d6801b018a03bc13182ef03a616ea00dc1850306074c0c8801a815f06cc1468e25015e331c07a8cc50456089c5958a9f17a211ac57740af85f20904121408d800a0d4c09c805b085e1a4401e8327011a06140c183a11a46156c674859708ba0da2046c00506a604e402d833d0d2206cc28f856f085e08ac120808d05fa17240ef8efd03020a340ae82e10322121c27080af0d5a1ac433c85ed0316089c09640af865e0cb41f4838908c5023e2c185d3016e402202dc6910366147c2b7842f007a318402d842f011a172477e815d09160e64272408d860a06bc0c0821b0919016e17c82411dd2067412185970b8a122a00dc18d031609240f182ee800b00146348381003500c663481850dc231ba00dc219000a)) (q (ReplayFast.packedGroup 6 0x316c3778025005606440d98ead1d56060c7038180814b282c006816719223c645958219153e05242d3401b9b62006a032ca1d092a2852014cc1d092a303a00dc017000a006c0148be700ca02942dc85dd015a2f6402e8af104a60fb47d28b2d00a2198a052c017000a2f9c0b380a515e2094c09d80a784621872052c037007e01440fb8b2c80cb001400b80650bba02b45ec82190259019600283b90266086407740298036005c00280e100ca00a405280110b6e017452240a581c2001400b80af014a017610c80c300b6334c76385531bda129c0568356805300a402e40a5960204dc24b8147015a2bea02ec005078e038400b821900ba3f2c0b7818902fe19e464886f318b6319c05283d90e5239f418c83bd0a660eb4208843f053214dc63c858503e5029628880ad17e10176058805d014a1a9453480a7154d02c65378a19155a301c0d0834307fd02be0b184d1092a02b46078c03014a2fb2032c0e1000a005c0aa86a302da05941ec892302e210841158183030a085c03282190186055c20a8a8080cb0f1c05785c1063101867e5813280bb39f476f83431425006e00b800502c2006c03085dd015a13cc4ab8bd90a1e031403283b9016206d45788f8704a60fb42a3805c818b0314886406581de14ea030c0050366018410c80651ec22a840338bd903a62bc41f6825319522f841cc8eac80c30ee40308af104a6086453180ef022e2a82030ca0d0772298c10c80ef154201840c4829112ae05d45ec8eaf08160e240a14175824e14ec5f0401b8052005c070801b133e29cc60e8b0100220f6410c8ab100ce010406c8a1d000615ec12a86c90d4a0ddc3948e7d07d20ac40a1401b82c205d400b8005092e006c1e3817907b200140ba849700360f1c00b8fcb00061b243528f1902ee39f200dc0e1043201940338af3148a2bec086801b002214ec4ab41778432178474c83431352286c0d8807902ee26ea0bcc51114de02b44ab821917e2143c5568177808214ea0bac017000a059c0aa8c910d4605b41ec8923084205940b88f19045637dc1e3831906e60dbc01f805106da278a0b2ca73002208e410c8ab082c3005c0b080e102ca08ac0b181710b6e134424a85d9002202b4607821900ce2fb41ec823f1fa228520b8c16702aa19e4379822702da3804491416d94de004411c82191559058e60e83d90432058a0b2c005025605920b1ca731562039c6094161800a005c2dc821115e2086407780b10265055e1088a4481ff03fc53440f3800a2f1c1fa825304aa2bc42018be481db03cc5e440178d56005a024c0051541011e1f186cc802f011c00b8bca808f011c0768017127e1a445ea8bd30ada054c10c8107153e16bc2a68aef02ae2f341da8a0b1b62016c1268a61032201220abc06507f214fa0a9c231165504de57b80a515f9011e10c80ed002e011c54f8bcd179236c41a08a6100220104348829717a502762b78f86808f03b400b8a9f1792147c5ea86910ada2f4c04e8a0b00ce2bbc02385de81db005c066c005178d005e6d88219002e2a9400b893f019a2ffc12a853101d903360028bda80ff004400689b080c3033c5314017802e018403f802d019903e654080451595033605680e10432043449f8a45002203e203fc01700c203348968005046202b40cf893f15e2094c09b807f17ba2a845f18be50a5a2cb209bc253026d03360028065019a02b4896804b0a3e1a440a980e102ae00040708aff15fa11440c74157879a03e20a9c19f15e2094c147813783ce3162066c005225a147c03280ad019a03842cd80f9021b437454040f9829a19641838a80819b019406680ef94c6010455040cd833e2f9412a8c590cb20ee40a64061806e012c00b8037000a03e410c80ad046203bc03084ed019a08ac5388a6d099228fa030c231015a086449f8a7114da28fc52589a904aa0182077c01701de03e411880ad043200dc01f8005026e13b4066822b048a004402f801118122abc59d8c17183608e408683d9052e1c5c7ea4137815a086449f8011006e00fc0a68659026e017c6fd8e10826f302450d8aaf09e2305a07cc0ef002e00dc0028219015a08c407c84ed019a08ac5508be109922f92066c10100d232cc06640f9800a0864056823117ba28341dc8b2d1542101c5f040ef802e019400280ef01f208641188691147e292c53789a9001a14fa07cc037007e15d428f8219015a1a4403c801102fe05bc6338c911bbe306c85c831d155903be28f8a63006e00fc0328219019f0ee45f282f3154102be14081c0809300440864017815e2fa400b8049127e01fc057800517d62f645f98bf10f1a033c50740af8092005c49f80ae814b0f641a080a48187040474040af80fe00140578bff17b62fdc5fe834101863dec0c88e111cae3812061cbdb17fe0954533821904622a9406180d8815f01fc00280f9026e0d040a9822b015e006c2628d751835006e57f801b15f902be016800501f204dc05781910342055c10c805b137603bc50d415794e2006c53740af800a03e409b83411122089460d8249223a0fa468b80af04322aba0a9c341093605b40c18f270322224460d910907b2004476f8fbb0d4a0e2410c8f4f0e020c4a09bcc070036302207ccbe517ba2f8c12a83eb08a2104a064c2191549029676f8fbb0d4a0e242bf8f4e811f029478f407f8a0a) (ReplayFast.packedGroup 6 0x2f9a089c237164d04460208580821f02ec5d0410d802e2d7a084c01716c20d4c5fa4105805a295a07fcb9701e72c9c56f8111172503b62e1828481d703ac5428041149103ae021859481d300145af40dd87b2013c34540d987d20372017c3f11c1e3b2c0898657067a0e2401740d5806a1a442b440cf94ca010c59740cb97ca2f745788a5b141902d618281d30169030e0da86071ec1029e0aa83c9025d02767558ead01d20c0c0f84097873a358c042c453012d01a623c8154808f1084075401b854a1e9a00bc047002e00142f3801a802f00140238bc71b62021402380a70432001455080170036030c00285b90bba09b4778809d046208645f18be517ba2cb412a82f50e9e2bc40f0817d00d1029e00d804701e5029678b8bc8808f36c4052801b1e2e2f2410c80a50462029c00d8047010a3bc400b84dd0ad609b404e8bcd01962bbc5e9858f17a9032e00b80851de215ac26e801b04da02745e6834100b606440658bd31c0a2f52065c6f70df21abc2f68d81021e0632053c155020a2982052c02d00363c5c05282191546299402080cb014e2bca065c01b04323c5c002840301d902966d8801b014a030e4b28437008d029606180a5010a3bc400d8219002e032c067809d01aa093c06c8a6f14e2163c53440d98022041411c805104ee2a9a06aca811602291457b8aff00220b2c2f58aca813b06d404e40cf802e033c108824f1fa610542b340cf95022c0457d82dd15fd032e136801a8187021400d8219002e034401b806700b608c401f81910806030c00884b9043e29c2061c01b008e005c06780cb0185033e19b8aae8197006c78b83dd076e0bcc604899b18362cec1a089070afa10cc4a786a5074a0ddc16640a5803602940428ef10432005c06580cf01aa09b406c8f9f0b6e17642b48011010503660aa82110d46051206ac1b51ec237dc06280d50ade133a067c01709a205440aa82110d462a0457d81270289032e00d8017010a0864033805b0462064420180cb1f3e16dc2b4801105d9032e07f809f021e1c2a064c4371ac502c625786e2808f380c02380a503aa0502042c2190109022e0068cfe810b02140028bc7002e006c042800515422f9c0628be51b6208c41dc82cb1659021600d80b104a2022c78b800514162a7c5e68bd316e606846d8826d14c22f542b18084816306cc045823100363c5c00b8bc914162a7c0068343016215ac26e80c51b62298449780ab013a06441d3802503c617e475586a700b102c654f801b0162006c78b8bc9068600340d9816b07560ae430085ed0a160e241c6870917a2064423481811dd2027402585a08117006c045825104623c5c00b80c917d62cbc0858aa317e2283c022800d03ba0d240d083b5055a1be47da40c98036022c12880c913762ab4553878d04da2aba064c01b0462022c12880c91b62011400b8005012a0f1c09f8909031208ac33d85fb044e031c25c86d9010a302a064c9e316662ce43c6826d1675022e118801b011602c67018047058200b40a0408b9b6208c400d8f17000a022c06280ec811700141e383130036005c05880c501162a1c51f8ab1155e023649382950cf631e2045c01b018a00141e38017011a022c061ca4b14e60b2c538408d93c628741658a1a8117006c06281b30686030c045808d0139022e00b84cd0522253c239825301162bea062c50b12ad030e00d829109de01e412a850b182102c61898132814b0914095804681370a5411c811b0cf6358204ac23d0502060a03fcb011e322b2a030cc03092a302a02ec3d903fd006e002801b17b6006c5e580610432005c00d80ad21a62fec552831102d6026c0c8820b02d2077402e802d00fd018600d8bcb00c2006c5f48219003601747018169048a06440da806917ee2bd41a08ecb0129017600d8aa5002e0014052863900ba36c457a8a670a62029e12980d8814b006c0168155082a299a030c01b1796006c50880c900362fa46d8801b00c1025601a8bfe80c314c45338343001a131c4a786590cf637cc06c808b15e900ee1268bc88037006c0b48191048a380c00b800500762f1c030806915e2094c0c686570cf2029c1144061800a00ec5e3801b000a08640168a6301de00d4067403b803605a40c882451c06005c030803b0ad613740eb80ad006a29845e48bd50022025450581b500d22f342f28aee812b004406f83430d4e17e410c8f1480770914701801701c200ec10c80690bb2075c522810d006a004404a8afe807705a40c8801704320294016803a814b3f4c4dd80ad006a2a8c5578343112100ee00283c702d2064401d8fcb012a053432c8e47006a305c0568bf280c3006c0b4819100c202945778109006a2f52057c219153d029600b8bd702d206447018245043201a454f8a0b02aa1004144824d06862f22030c06101c205ac228803515fd00ee01d8095000605340c486b10cb217ec1d180a4807700fc020803b006a29c2030ce03048a01a40168060814b00d450d4069806e01440344061800a0f1c030405d9b62019c02e402b87ce032a00dc017000a006c5e38bd70ada2f4c01580a50d7e324463381670ad613746d880ad14c22f240088edf1cfa2f3419e81b521e9029678c8152805700145e38bd3002e2f5c505800d014a15ac26e80ad1b622f2453083431ada086473e8389153e1a7c0558c5f0bf6))) (q (q (ReplayFast.packedGroup 6 0xb1c0144071800e0d0c006802b0d2212c45cf8b27172e0cac14b406d800e0d0c49780b100da00ac4348b9b09de295a036c00700c200a480e8017008a0c3c241406589a200ac82c8b9a80c32e8c24a8b9a80bf175c557403d8686022c13880811925007e01c8b80800f001c00b8019003d00ae00b8018803f01fc01e8007003e00ac11884cc805709b428980170056004c26e802d0ace010c00b802b00be08d44978510803f001c00b807f003e24bc038821900fe00f40038089002e00ac009802d00c2176420185690b6e3e7c02280130122304c165856a80c33e7c49780291e2e044400b802b121219ec743856a805712040738138803f007c136807e803f01fc78b803d000e005c00f848121fa02d42898341032e24bc288806d046a137200fc07f1e2e00f400380170106120c08880610ad20d040cb8ecb0bb2019401685b70056007a041c4c100fe3c5c01e830d0126001c00b849b010627a42f48a0f0e32026c509408380fe3c5c01e8093000e005c04680c1002602a45e68af717d63024041814a8153126c2608f1701522bcc01d90350aad02a60cb80130982026e02a803f015101561a0819700264064387864f0bda1bdc3888e3d1cbe0634827847f04d2015415581fd05a20ea416b408d802e0304118801f9e2e13041868017005a0d7c04d808d003e2cca046c02d01d62f346048c0b011a29a2075cf1709820c3400b802d06be007c04d40a98682324c4c18f4f03c60e2437c8df109c5007e080801f04920ff4078409b82122fcc01d821904622a8c16580a880ff00f4003801700fe30045b18013006e01440278b31154a026c5ff82cb1795026e01b803f1802125c178801716c6004c8698639013614ec03c409b806a2ff400b8b6317ee065c1698bca80ff001c00b80c1007a024c003807f01d6026c01b4111a202042204dc013007e0144027804b203a3e7c2db80911826026c2b540eb802600dc028804f009603ac087c511099a13747e98567006a08e428986590596437c60c40eb806e012c0278051007e004c26080ad01d600d4087811701c2044208bc0ad098202a45258b3b1e9e0b2415f815f16650446025804f02220424551809b14c9044601f816f02222bfc0fb8c1e8223053433d86591e9e1c8c12a8dff07d6384463c82d90a8a08b40c982ce821f13045958bd5007611dc5eb40eb983a2ce45568a6f01362f4a044c231203901fe01e800700fe022411a8a0a8113287424a8a15036202b45078007007a0f640098fad1426047c01f810e80ff022408180eb00fe004c7a7814d0d921a9432c833a80ff004c1ec8111007e01447a786c9208a01fa088c3d90026043e1cc8ed281d7004c0758515208a0fb436484851f2903ae07584cd002600b42b380431252249c14b86c90cb20cca075c01300a2063c7ca867d1e9e0fa41f68515005a13742b38d8b008209246a18fd28113004c04490fd005a44b42b3853d1fa5022600980ad021213041ec80dd154607fc0548051031e000c0208524803f004c0cb85490cba007a01ec03d000e005c0028be70bba2d7c5ed80ad17b208c45968423006e00fc02582fb1a1605bc57881f7178d00f604484d1036200f42ee4089800e022400b80050b722d7c07582bb086e0fec5e38be51ac63d8c5f1823505f603bc02f40eb965a005c5af8219154200b417d80eb15e2100c5f282cb178d03ae10a8bc68113045c003407181ce13cc21480891ec601c2073c4291ac502de00285b8816b301424b8c0a80571b8c26b8e6e800f00ac04989f9016e02d45cb82191522001c5c98105173612545d180e707b21a445cf40b7816a2e5c0568b9504322a440038b931302130424d80b7006e00fc02581a914ae241c495816f0d921a9433d863101d62b7c08781ff0af60c5c36d837706ea0cfc232410f80ea2e8c08e8b9081d716647838075174502d60038b93016a2e6c24a8ba3023237244348b27079e249452b40b5815a2e5410c8a91000e2e4c05a83731cde2c9c05b89090cf603ac56f80790a0e14345cf8ba317220a540638c710456098409c40eb80f2142c5d08209172102de0098011129a04e205ac0b515be00b40568b9504322a440038b9314ae107400888670f4615f45cc867b067a43d4497826d036a2e7c5d08b911b5204e205ac0ad172a08645488007172600b452b841d0022219c2bd857d17320f3c19e8eb5125e0482003c007172e00f45cd84950d562e8a01ec37f1a221622003c0ad172a00f45d1849517360dfc6aa8c611e7209bc1928a910aee0cf452b83cf193e04440078adf0272001c21386e500b500f61718a91005a107401e80790a12043a01ec03d0b66295a01ec00f027200f42e2842f016e10b2015c9f9173a435c2498b9b00562e4c2a08f8900c60dfc1908d55172a2e5c13783251a220cf4075858114ae0f3c27e8c9f1f1a003c2d68adf1742134c09a8ef104ba02d2015cb9d09262e6c86b802b172e3c5c08c8435172a2c9c7b18a570022010c08d812f1521046e5cb8f17172a143421a811a825f0044095c4bf07d23b72015cb9d09262e6c86b8219152201d40158b95005a00dc52b81a900221a4429f8b9e80eb0f3c1ec8075173d00ae10c8a91076e0c342498b9b07822b7c016823114ae2c9c00889070d9204041dd83bd07d21084362846107be00aa08dc04f1b9a0e7c1b84117800a) (ReplayFast.packedGroup 6 0x645ca800b005201440038019004e0ca4041402980322c9a005c019172200640108adf0032002c3768b4f000e069433d82471c1200645cf80351741002e08380070032009c5a7800b004a018c2c08b96804b006401080f30d562e5a00fc019000e2e7400f80711726013c2af8a90803f00640318099172d007601f80190042009c00f8b91003a41ec1c18ebb04de03fa00ec01f0032007200fc01921ae02b401f8021004e2b7c5ca8025164e00a420e8a91073a358c75986e308422e4c00f8b96805300640138e3107063d8c1c48e6f08423b345cb40258032009c021832b010e295a00fc0190042001c56f8d031729007620e8a571522010c0308b268033009400e801f00320d4c003800b000a00a487e8bd91546358c1ce8d0506e600bc5f98259089a011c5f5402f898200d41368bf101ba0bc2014c005004a00740038019032a00a4550865b155e00d45568d6b154a02c4285802d06260c22014c005004a00641a98007004e00bc2ee80291ac610841368bdb1ffa0d1c04b8bdc805f013c0128007003206541a984790cb2063412984dd004a001c00c8195003e013c23c8659031a094c1ee80270936130404b80551799009600f83dd003a00641a98021004e126c28a8af315021304027800515e2015404b8af6803b007c010801d15e60f740168007004200640028af1068625dc0ca800b002e005452280ab08720e9c01282d103ca17ec2fc86490d3e1a9c69785a300e611ec6ab81c504d2103c22183750d3100760168005003a001c00c8195001600f40258041037a00ec0038019001606540258041037a2f1c020802e809701ec00f8007003206540058a6514c6299c1a1865b00f21aa46b5831f00be140c5e9403d800a01ec00f8007007a03bc18980410162299201ec01d000e00640ca800b037a00ec0038019001606540de8005178e00be0038019032a002c01e401d800e007c00c819506a6002c26084971c8e43f432c860f071a007400286af099a3fdc22c401f80320d4c05680210a2a3c5c86980050bba038426e4019802e006400f80ad0901007e00380170272009c00c801f009e0e747598d0506e600bc025825316be113404b8b648097005c5ae402f802e00845694029800e06541a98021004e00540658af10bba00bc5f2402382122e52010c027000e0054014802106fe0c84011835d00960f4400290d68097008424880268047009c010837f00520e42010c0370096013c01f80290462001c0108f17015a434c2668fd300da1774011813921ae0c2c60c805d021d008e0148021015a005c86b4021806e012c027803f0052009c003801500fe04e403b8023004217745ec828b00ca382c0e184f30546078c1b184e2804300dc0278139000e065401b804f009600fc068804d03120a2c091829f0bf6316c155826903160b440fe80210686111c01e802500ae28fa010caa314ca263405583ff05ee008431580fa8047001c00a8037009601fc03b804f007e03440118b9280ff00dc0258007002a005c1e28b93002e00dc027804b007e0344011c04d172a260452b8a91000e02ac1a181890006111c1ff85fb0d4a0dd41bb8023062e106c139861480cb001c00a812d17b1011e0428026805300a4015802700ca00fc0258a57008e0e241b19129173e01fc0448b971e2e37241e7808081132e4c003800907b20ce4040407f804e001c004802b00c60c841928b97067a0f3c1e5807e808f001c01580650096295c004803f0052009c2158b97008e034c5c94047805602245cf83d9054e011c2bd40898696009a041cf39172501c65c98007001a068c5ca40659e7600a4118802700e20d64016806480e3009c0388f631ea20192038c02708423ce401580270b522e7c2ce8b9717260f6474e807100ca36c45a74029885600a2040c007172635b45ca406d8786001a014c06d009600fc0158027000e00a41bf8c61064a0cf41e78b9714ae002403f82a708420d9203fc0e317290166013837f085e0c6a014c02b172e001c00a802b00da012c1e2804f007e01fc0148a911726062462f870d127e2e7c02c8339172901660038059071a2ebc06f8bc080b3001c7fb8e17176100a60158231004e01fc003801500da012c1e2803f015a06240b78c5f0cf202540e985c7010204fc1158029010609241728c5709ca2e9402c8ba68107009c07a835b096a19fa014c02703a6171c4ab82eb05c200a427284b306ce165a040c04f004e0e6404e407f800e0054015806d00960f14027803f038604e40fc869100e32e4411a8b9e80db08c40138f3b00e20744036806480e300b4664807080cb00ac0138007002a0f145cb8b91164e2e4c03a8fc700ca3b4c0ee8b95072e2a42038c1d9056a0b0c217837108ba165a00fc01f092e1362030c027005615041ea806080db3ce401340658142001a030c007172612c45ca4029804e02e4270402780ca02b401381111729009e0138029016e0182014c027000e01940158b931e16295c355851f00122e5c5d080bb083a010c0898a90804f001c032800d068600a4682804f06e611e418a86590d3e317c2fd832f004e00ac348814f173e03745cb402787d2001c0308017090606540c68027049203dc06b80f10bb100a6014856b00562e42014c07100da00a2038cf9f00562a42014c007068601c431c8061002e120c0ca889101aa)) (q (ReplayFast.packedGroup 6 0xb400e400780320032000c0010272005c003800d802205245938f1701122e52003c0170031000678b813d002a005c0038001149e2d8400d80e8800304f400a801d00020194006401d800a0bea000c13d0332000400a8021001b3c5c00a815d1e2e04f45328007125e01745f84007802a001409e800714d63c5c5f68bdf00e62cd4064800c802b04f40088199164e2e440948b9f008e19f401980310145004600f807e801b0034008802b002a0334008801d00190056186802d0029008603282190625007e0038b9b1726006c52b401d80562e4200ac00d002200ac0038bcf178e006c53040119e2e008c5ca8575002a00440524015814a3c5c5ca801716c2008c5f7800717da007475a803503720f3c5f886f300ed003610c800c8023005c78b8bf3003e2d82006c00d1e2e2fbc0068f17008e17b45f58aa3172a005c7ed8e46801b0054308800d0072005c5d0800d0072001c00b8b9b0042003401c80150076005c0088b9d09d2009c36f8017010a2a4401f81910762029a01dc017000e2e6c5ce8ba100aa1c0c01386dd071a105c06d84e900a20cf429c832108fa0dcc0c880b3034d00560068039002e00445c9400d8022008401d8219001a2e4c548800705b62e6a006c197001a1004024400d802a2ac404e800d071a3fba01dcbe1000a2e72010c21900222f746028aa7000e0b6c6014011805a00840088a68804300b41a08021002229b420b8219147d008600880208067001c5cd4021805a001c5354011803601cc008800700e22cd200dc03300420de4039801100a62cac02f8b330056006c01e805d13c60cf404c8b2480670044038402180220de4010809f062900861a08343067a014c4978c0714322f4c015809900662daa006c01708ae001e78b800d000e005c5ca4007801a02943558f17172a2d84003801f80ae19e400e8f1704aa31e4025807502162fc402c8a0e801b003425282190272005c10c8a91172636c4009c41d0116002a006c00d0082007c5e88013179a00ec03d80ae80270034020801f17a212945e38013032e023c54f804f0041007e02084a5178e004c00f80711655007e020800d094a2f1c009801f00c229840438a9e80830034252803300f2141c2858be301262f92019c103008100362528b91172600943578033043200345ce8a911e3e2e62019c025002600b40738a91083a1e8a015c00d002e00e4015801302060192006c02b173a003401c8081005a1074020400d806627e400683431c9a2a4423981a900d100ce00e80290022295c09e8066805300a401b402b843200ac0248033008600ac031800500ca176c0a480ee80c700141f9404380d62e4c10c801d006600e41a98005033e08c430e8403088100ce00b802b803a07ec5c9401d812a007412980330086018c78b802b00d9018e78b806300962fc2031cf1702522f6402083fb019d010e00b85168067025400e810300c600ac021803280c7005c21b80430272358c01c4033802e00cc5b7404380860192019c017012e2c9200ec095003a2d3c03c892f0a162e7c0468ba0803b00cc5ce801d14ae018c5c9801101ce0242031c07f00fa0252019c033025212945cf806306d62e6c0db8ba3164e19e4018403380fe007452b80951726004401980a7174604ac54840338aea03145d0866500660e2437686e3164d007603f813d003a36c409c401d829202a40098b2706560072054c46f172501b60368149021501f600b83e10c220c8c5d0833d00f9025678b8af301522b4c04a8af10026010403880f9159604f415940a9802e2b7a053c14f1745028e0318ba280b300dc1f18965024a1c72021c25300b205cc02140718076317c3718e6f086e0e241b9833101b201c203bc2351de901ce493807280bb004c0138647038e0de403b817b0a320172050c86f1db5027e3518072813b005405f409b8a1203b204cc1b521ea123c27b80c2810b02145c94097852a01b2007c00f026102560028ade81270954025409195221074005408d84ae012a044cb930112022e00881048113011c4838080810b04a45cf401982522e7c2528b9b00322e8c5c880470cfa00c4041c231164d00c608380c704d608ac0188b4e81030864548407f9e2e2e52001c003014d006e001801a80d3000c034407d800617ba03dc003024d01de001807c80eb000c07e40738006096a038c0031a8d01be0018d6880db000c10e406580060f22030c0030409017e001869c80bb000c0df4059800601ba02bc00302cd0156001815880a3000c26a404d80060452025c00305a9011e001816a8087000c04f4041800641ba01fc00303b6388201ec0030c1100ee0018150805f000c0724029807e002a013c00302b5009600181548043000c3a0401f800602f200ec0030c31006628684350145005600b83530271002e0018132800f09b45f94003803a005400180270032014479c80708007007400a800b1b620064010800717222b7c5ca8b2714ae00242128189000619ec62f86c90052007c02c8024805300640108adf17461bb42cc8e09172e09b45d04015804e002c6d8801500323c5c5cb80210051005605680191e2e2e5c86b800714ae002401380510a8200ea005c019004e001c00a800b1e2e02b45cb90d7005e01442a083b300772e4c00180751f8d00be00c800b1e2e2e5c010802700532e441e580f28017) (ReplayFast.packedGroup 3 0x3002e08645488001005a004a001c007018100060008003000e2d8c00b8b968007000c0038010800708640028003001e005c5c880171522013402b8025005e2b7c5d08f0b14ae107426389f9006e06a402d810103ee06b42048ba301e2028404d4005800e00140068231002e2c9c022802d14ae002c00489f906a20e4c19a83e900dd00460868b92801f001c002c005169d003600b8e4d1521001e081800d005a001c005400d808e020c007810480072e5400b8b61000a086401682310a96000a003c017000a0d7a001c3130005000600380010052))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29054 : (runProg 6 (evenMask 217) (s29054,get4 s29054 0) p29054).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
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
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z535 := (m.lowC 10 0 [11, 8, 14, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z768 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z769 := (m.upC 14 1 [10, 30, 46] (by decide))
  have Z770 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z897 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1095 := (m.sepC 21 (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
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
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1639 := (m.upC 31 0 [23, 15] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2017 := (m.upC 38 1 [36, 46, 54] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2020 := (m.upC 38 1 [34, 46, 54] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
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
  have Z2349 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2363 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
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
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2501 := (m.upC 48 0 [52, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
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
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2686 := (m.upC 52 0 [53, 48, 60] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2744 := (m.upC 53 0 [52, 37, 21] (by decide))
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
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2791 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2802 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2808 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3114 := (m.upC 60 0 [61, 52, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3120 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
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
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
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
  have Z3915 := (m.poolC true [21] [16, 32] 1 0 (by decide))
  have Z3919 := (m.poolC true [22] [16, 32] 1 0 (by decide))
  have Z3923 := (m.poolC true [25] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z3999 := (m.poolC true [7, 25] [32] 0 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4023 := (m.poolC true [7, 41] [32] 0 0 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4086 := (m.poolC true [11, 37] [16] 1 0 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4119 := (m.poolC true [11, 62] [32] 0 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4187 := (m.poolC true [13, 62] [32] 0 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4195 := (m.poolC true [14, 21] [32] 0 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4227 := (m.poolC true [14, 41] [32] 0 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4247 := (m.poolC true [14, 61] [32] 0 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 35] [32] 0 0 (by decide))
  have Z4278 := (m.poolC true [19, 37] [16] 1 0 (by decide))
  have Z4282 := (m.poolC true [19, 38] [16] 1 0 (by decide))
  have Z4286 := (m.poolC true [19, 41] [16] 1 0 (by decide))
  have Z4290 := (m.poolC true [19, 42] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4374 := (m.poolC true [22, 26] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4382 := (m.poolC true [22, 35] [16] 1 0 (by decide))
  have Z4390 := (m.poolC true [22, 38] [16] 1 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4411 := (m.poolC true [22, 59] [32] 0 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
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
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4467 := (m.poolC true [25, 62] [32] 0 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4474 := (m.poolC true [26, 35] [16] 1 0 (by decide))
  have Z4478 := (m.poolC true [26, 37] [16] 1 0 (by decide))
  have Z4482 := (m.poolC true [26, 38] [16] 1 0 (by decide))
  have Z4486 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4514 := (m.poolC true [28, 35] [16] 1 0 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4579 := (m.poolC true [35, 59] [32] 0 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 44] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6053 := (m.poolC false [5, 20] [15] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 20] [15] 0 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6301 := (m.poolC false [12, 20] [15] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6355 := (m.poolC false [17, 20] [63] 0 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6469 := (m.poolC false [20, 51] [15] 0 0 (by decide))
  have Z6473 := (m.poolC false [20, 53] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6487 := (m.poolC false [20, 58] [63] 0 0 (by decide))
  have Z6489 := (m.poolC false [20, 60] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 6, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 58] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [10, 18, 57] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 40] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [20, 40, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 51, 58] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [20, 51, 60] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 53, 58] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [20, 53, 60] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 54, 58] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 54, 60] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 57, 58] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [20, 57, 60] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [40, 51, 57] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [40, 53, 57] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h50 h51 h57 h66 h67 h73 h74 h83 h85 h89 h101 h111 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u47 := (R u111 Z2401 111)
  have u48 := Z2454
  have u112 := Z2455
  have u110 := (R u112 (R u111 Z2472 111) 112)
  have u108 := (R u112 (R u111 Z2473 111) 112)
  have u104 := (R u112 (R u111 Z2474 111) 112)
  have u128 := (R u112 (R u111 Z2475 111) 112)
  have u80 := (R u112 (R u111 Z2476 111) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u97 := (R u113 (R u101 (R u65 Z1704 65) 101) 113)
  have good : Claims4 f s29054 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z4259,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u32 Z1210 32),(R Z6811 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2230,(R (R Z7672 u21 21) u85 85),Z2230,Z2230⟩,Z3359⟩,⟨⟨Z310,Z4490,Z310,Z310⟩,⟨(R u96 Z1450 96),(R (R Z7056 u21 21) u85 85),(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R (R Z2652 u50 50) u51 51),Z3566⟩,⟨⟨(R u74 Z593 74),Z4731,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1649 96),(R (R Z7342 u21 21) u85 85),(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R (R Z2892 u104 104) u128 128),Z3820⟩,⟨⟨(R (R Z932 u66 66) u114 114),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R Z932 u66 66) u114 114),(R (R Z932 u66 66) u114 114)⟩,⟨(R u101 Z1957 101),Z7538,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3120,Z4043⟩⟩,⟨⟨⟨(R Z162 u3 3),Z4310,(R Z162 u3 3),(R Z162 u3 3)⟩,⟨(R u96 Z1247 96),(R Z6830 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨Z2295,(R Z7688 u89 89),Z2295,Z2295⟩,Z3430⟩,⟨⟨(R Z348 u67 67),Z4546,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z7108 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,Z2744,Z3637⟩,⟨⟨Z647,Z4922,Z647,Z647⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),Z7395,(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,(R (R Z2971 u50 50) u57 57),Z3856⟩,⟨⟨Z999,Z6561,Z999,Z999⟩,⟨(R u111 Z2021 111),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u111 Z2021 111),(R u111 Z2021 111)⟩,Z3179,Z4106⟩⟩,⟨⟨⟨(R u1 Z195 1),Z4370,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u74 Z1350 74),Z6892,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R u48 Z2351 48),Z7790,(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3464⟩,⟨⟨(R u74 Z497 74),Z4634,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1559 96),Z7152,(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2787,Z3699⟩,⟨⟨(R (R Z721 u80 80) u110 110),Z5072,(R (R Z721 u80 80) u110 110),(R (R Z721 u80 80) u110 110)⟩,⟨Z1821,(R Z7442 u89 89),Z1821,Z1821⟩,(R (R Z3020 u51 51) u57 57),Z3879⟩,⟨⟨(R Z1040 u83 83),Z6741,(R Z1040 u83 83),(R Z1040 u83 83)⟩,⟨Z2110,(R Z7628 u83 83),Z2110,Z2110⟩,Z3248,Z4178⟩⟩,⟨⟨⟨Z273,Z4426,Z273,Z273⟩,⟨(R (R Z1408 u83 83) u89 89),(R (R (R Z6971 u21 21) u85 85) u89 89),(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,(R u112 (R u111 Z2437 111) 112),Z3512⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z4686,(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨(R u96 Z1601 96),(R (R Z7321 u83 83) u89 89),(R u96 Z1601 96),(R u96 Z1601 96)⟩,(R (R Z2835 u115 115) u117 117),Z3762⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5611,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u101 Z1899 101),(R (R Z7503 u21 21) u85 85),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3077,Z3990⟩,⟨⟨(R Z1146 u85 85),(R Z6780 u83 83),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨(R u74 Z2171 74),(R (R Z7648 u21 21) u85 85),(R u74 Z2171 74),(R u74 Z2171 74)⟩,Z3321,Z4223⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4274,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u32 Z1218 32),(R Z6816 u83 83),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u111 Z2234 111),(R (R Z7676 u21 21) u85 85),(R u111 Z2234 111),(R u111 Z2234 111)⟩,Z3380⟩,⟨⟨Z320,Z4506,Z320,Z320⟩,⟨(R u96 Z1457 96),Z7073,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2674,Z3594⟩,⟨⟨Z621,Z4748,Z621,Z621⟩,⟨(R u49 (R u1 Z1675 1) 49),(R Z7351 u89 89),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R u113 Z2930 113),Z3828⟩,⟨⟨(R Z958 u51 51),(R (R Z6455 u21 21) u85 85),(R Z958 u51 51),(R Z958 u51 51)⟩,⟨Z1977,Z7555,Z1977,Z1977⟩,(R Z3130 u57 57),Z4058⟩⟩,⟨⟨⟨(R Z166 u3 3),Z4322,(R Z166 u3 3),(R Z166 u3 3)⟩,⟨(R (R Z1280 u9 9) u57 57),Z6839,(R (R Z1280 u9 9) u57 57),(R (R Z1280 u9 9) u57 57)⟩,⟨(R u111 (R u101 Z2332 101) 111),(R Z7703 u89 89),(R u111 (R u101 Z2332 101) 111),(R u111 (R u101 Z2332 101) 111)⟩,Z3436⟩,⟨⟨Z353,Z4558,Z353,Z353⟩,⟨(R u32 Z1522 32),(R (R Z7113 u21 21) u85 85),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R Z2755 u50 50),Z3644⟩,⟨⟨Z658,Z4934,Z658,Z658⟩,⟨Z1770,(R Z7421 u83 83),Z1770,Z1770⟩,Z2988,Z3861⟩,⟨⟨Z1014,(R (R Z6719 u21 21) u85 85),Z1014,Z1014⟩,⟨(R u48 Z2038 48),(R (R Z7582 u83 83) u89 89),(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3189,Z4119⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4390,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1360,(R Z6933 u83 83),Z1360,Z1360⟩,⟨(R u48 Z2362 48),Z7820,(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3489⟩,⟨⟨(R u74 (R (R Z506 u66 66) u73 73) 74),Z4643,(R u74 (R (R Z506 u66 66) u73 73) 74),(R u74 (R (R Z506 u66 66) u73 73) 74)⟩,⟨(R u32 Z1573 32),(R Z7294 u83 83),(R u32 Z1573 32),(R u32 Z1573 32)⟩,Z2796,Z3706⟩,⟨⟨(R Z747 u47 47),Z5176,(R Z747 u47 47),(R Z747 u47 47)⟩,⟨Z1834,Z7458,Z1834,Z1834⟩,Z3031,Z3883⟩,⟨⟨(R Z1119 u21 21),Z6765,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R (R Z2133 u73 73) u97 97),(R (R (R Z7634 u21 21) u85 85) u89 89),(R (R Z2133 u73 73) u97 97),(R (R Z2133 u73 73) u97 97)⟩,(R u111 Z3253 111),Z4190⟩⟩,⟨⟨⟨Z281,Z4442,Z281,Z281⟩,⟨(R u32 Z1414 32),(R (R Z6976 u21 21) u85 85),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u49 Z2501 49),Z3528⟩,⟨⟨Z548,Z4702,Z548,Z548⟩,⟨(R u96 Z1605 96),(R Z7328 u83 83),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2841,Z3767⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5977 u83 83),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R Z7508 u21 21) u85 85),(R (R u101 (R Z1918 u97 97) 101) u117 117),(R (R u101 (R Z1918 u97 97) 101) u117 117)⟩,Z3093,Z3998⟩,⟨⟨Z1167,(R (R Z6794 u21 21) u85 85),Z1167,Z1167⟩,⟨Z2189,(R (R Z7653 u21 21) u85 85),Z2189,Z2189⟩,Z3326,Z4234⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4286,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u96 Z1232 96),(R (R Z6822 u21 21) u85 85),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u48 Z2247 48),(R (R Z7680 u21 21) u85 85),(R u48 Z2247 48),(R u48 Z2247 48)⟩,Z3388⟩,⟨⟨(R Z326 u3 3),Z4526,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨Z1473,(R (R (R Z7095 u21 21) u83 83) u85 85),Z1473,Z1473⟩,(R (R Z2678 u114 114) u115 115),Z3615⟩,⟨⟨Z633,Z4768,Z633,Z633⟩,⟨Z1727,Z7365,Z1727,Z1727⟩,Z2946,Z3832⟩,⟨⟨Z989,(R (R Z6469 u21 21) u85 85),Z989,Z989⟩,⟨(R (R Z2001 u37 37) u47 47),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R (R Z2001 u37 37) u47 47),(R (R Z2001 u37 37) u47 47)⟩,Z3143,Z4070⟩⟩,⟨⟨⟨Z187,Z4338,Z187,Z187⟩,⟨Z1312,Z6863,Z1312,Z1312⟩,⟨(R u111 (R u101 Z2336 101) 111),(R Z7730 u89 89),(R u111 (R u101 Z2336 101) 111),(R u111 (R u101 Z2336 101) 111)⟩,Z3446⟩,⟨⟨Z379,Z4575,Z379,Z379⟩,⟨(R u32 Z1535 32),(R (R Z7117 u21 21) u85 85),(R u32 Z1535 32),(R u32 Z1535 32)⟩,Z2774,Z3651⟩,⟨⟨(R Z667 u73 73),Z4996,(R Z667 u73 73),(R Z667 u73 73)⟩,⟨(R (R Z1791 u3 3) u51 51),(R (R Z7427 u21 21) u85 85),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R Z2996 u114 114),Z3869⟩,⟨⟨Z1029,Z6724,Z1029,Z1029⟩,⟨(R u48 Z2045 48),(R Z7595 u83 83),(R u48 Z2045 48),(R u48 Z2045 48)⟩,(R (R Z3207 u110 110) u128 128),Z4146⟩⟩,⟨⟨⟨(R u101 (R u65 Z238 65) 101),Z4406,(R u101 (R u65 Z238 65) 101),(R u101 (R u65 Z238 65) 101)⟩,⟨Z1372,(R Z6948 u89 89),Z1372,Z1372⟩,⟨(R u112 (R u111 Z2429 111) 112),Z7827,(R u112 (R u111 Z2429 111) 112),(R u112 (R u111 Z2429 111) 112)⟩,Z3498⟩,⟨⟨Z512,Z4654,Z512,Z512⟩,⟨(R u32 Z1577 32),(R Z7307 u83 83),(R u32 Z1577 32),(R u32 Z1577 32)⟩,Z2803,Z3735⟩,⟨⟨(R u111 Z763 111),Z5241,(R u111 Z763 111),(R u111 Z763 111)⟩,⟨Z1848,(R (R Z7490 u83 83) u89 89),Z1848,Z1848⟩,(R Z3047 u115 115),Z3915⟩,⟨⟨Z1137,Z6769,Z1137,Z1137⟩,⟨Z2138,(R (R (R Z7639 u21 21) u85 85) u89 89),Z2138,Z2138⟩,(R u48 (R u32 Z3274 32) 48),Z4199⟩⟩,⟨⟨⟨Z289,Z4458,Z289,Z289⟩,⟨(R u32 Z1426 32),(R (R Z6980 u21 21) u85 85),(R u32 Z1426 32),(R u32 Z1426 32)⟩,Z2628,Z3540⟩,⟨⟨(R (R Z562 u67 67) u73 73),Z4711,(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨(R u32 Z1629 32),(R (R Z7333 u21 21) u85 85),(R u32 Z1629 32),(R u32 Z1629 32)⟩,Z2866,Z3774⟩,⟨⟨Z895,(R (R Z6121 u21 21) u85 85),Z895,Z895⟩,⟨(R (R u101 (R Z1923 u97 97) 101) u117 117),(R Z7513 u89 89),(R (R u101 (R Z1923 u97 97) 101) u117 117),(R (R u101 (R Z1923 u97 97) 101) u117 117)⟩,(R (R Z3103 u108 108) u128 128),Z4010⟩,⟨⟨(R (R Z1195 u83 83) u85 85),Z6799,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨Z2209,(R (R Z7657 u21 21) u85 85),Z2209,Z2209⟩,Z3333,Z4243⟩⟩⟩,⟨⟨⟨⟨Z158,Z4299,Z158,Z158⟩,⟨(R u96 Z1241 96),(R (R Z6826 u21 21) u85 85),(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R u48 Z2254 48),(R (R Z7684 u21 21) u85 85),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3422⟩,⟨⟨Z335,Z4535,Z335,Z335⟩,⟨Z1502,(R Z7103 u83 83),Z1502,Z1502⟩,(R (R Z2705 u21 21) u37 37),Z3619⟩,⟨⟨(R Z640 u9 9),Z4913,(R Z640 u9 9),(R Z640 u9 9)⟩,⟨(R Z1737 u50 50),Z7369,(R Z1737 u50 50),(R Z1737 u50 50)⟩,Z2965,Z3849⟩,⟨⟨Z995,(R (R Z6485 u21 21) u85 85),Z995,Z995⟩,⟨(R u111 (R u101 Z2017 101) 111),(R (R (R Z7572 u21 21) u83 83) u85 85),(R u111 (R u101 Z2017 101) 111),(R u111 (R u101 Z2017 101) 111)⟩,(R Z3156 u117 117),Z4086⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z4355,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R Z1330 u10 10),Z6878,(R Z1330 u10 10),(R Z1330 u10 10)⟩,⟨Z2340,Z7739,Z2340,Z2340⟩,Z3456⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z4586,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨(R u96 Z1549 96),Z7141,(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R (R Z2781 u114 114) u117 117),Z3675⟩,⟨⟨(R Z694 u10 10),Z5060,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7431 u21 21) u85 85),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z3005,Z3875⟩,⟨⟨(R Z1036 u83 83),(R Z6735 u83 83),(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z2084,(R Z7603 u83 83),Z2084,Z2084⟩,Z3222,Z4158⟩⟩,⟨⟨⟨Z268,Z4414,Z268,Z268⟩,⟨Z1380,(R Z6961 u83 83),Z1380,Z1380⟩,(R u112 (R u111 Z2433 111) 112),Z3505⟩,⟨⟨Z531,Z4670,Z531,Z531⟩,⟨(R u32 Z1581 32),Z7313,(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R Z2813 u51 51),Z3758⟩,⟨⟨(R u111 Z770 111),Z5378,(R u111 Z770 111),(R u111 Z770 111)⟩,⟨(R (R Z1866 u104 104) u108 108),(R Z7497 u83 83),(R (R Z1866 u104 104) u108 108),(R (R Z1866 u104 104) u108 108)⟩,Z3052,Z3978⟩,⟨⟨(R Z1142 u85 85),Z6775,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z2144,(R (R Z7643 u21 21) u85 85),Z2144,Z2144⟩,Z3317,Z4211⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4474,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u96 Z1440 96),Z7000,(R u96 Z1440 96),(R u96 Z1440 96)⟩,Z2648,Z3559⟩,⟨⟨(R Z586 u10 10),Z4719,(R Z586 u10 10),(R Z586 u10 10)⟩,⟨(R u96 Z1643 96),(R (R Z7338 u21 21) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,Z2879,Z3800⟩,⟨⟨(R Z907 u50 50),(R (R Z6301 u21 21) u85 85),(R Z907 u50 50),(R Z907 u50 50)⟩,⟨Z1943,Z7527,Z1943,Z1943⟩,Z3109,Z4026⟩,⟨⟨(R (R Z1200 u83 83) u85 85),(R (R (R Z6806 u21 21) u83 83) u85 85),(R (R Z1200 u83 83) u85 85),(R (R Z1200 u83 83) u85 85)⟩,⟨(R u111 Z2226 111),(R (R Z7668 u21 21) u85 85),(R u111 Z2226 111),(R u111 Z2226 111)⟩,Z3351,Z4251⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u9 9),Z4262,(R (R (R u1 Z18 1) u3 3) u9 9),(R (R (R u1 Z18 1) u3 3) u9 9)⟩,⟨(R u32 Z1212 32),(R Z6812 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨Z2231,(R (R Z7673 u21 21) u85 85),Z2231,Z2231⟩,Z3372⟩,⟨⟨Z314,Z4494,Z314,Z314⟩,⟨(R u96 Z1451 96),Z7066,(R u96 Z1451 96),(R u96 Z1451 96)⟩,Z2671,Z3589⟩,⟨⟨(R u74 Z605 74),Z4733,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1652 96),(R Z7344 u89 89),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R u113 Z2921 113),Z3821⟩,⟨⟨(R (R Z933 u66 66) u114 114),(R Z6425 u83 83),(R (R Z933 u66 66) u114 114),(R (R Z933 u66 66) u114 114)⟩,⟨(R u101 Z1960 101),Z7548,(R u101 Z1960 101),(R u101 Z1960 101)⟩,Z3121,Z4046⟩⟩,⟨⟨⟨(R Z163 u3 3),Z4314,(R Z163 u3 3),(R Z163 u3 3)⟩,⟨Z1255,(R Z6833 u89 89),Z1255,Z1255⟩,⟨Z2314,(R Z7691 u89 89),Z2314,Z2314⟩,Z3432⟩,⟨⟨(R Z349 u67 67),Z4547,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z7109 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,Z2749,Z3639⟩,⟨⟨Z652,Z4924,Z652,Z652⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),Z7397,(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2973,Z3857⟩,⟨⟨Z1005,Z6715,Z1005,Z1005⟩,⟨(R u111 Z2023 111),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u111 Z2023 111),(R u111 Z2023 111)⟩,Z3181,Z4110⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4374,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u74 Z1352 74),Z6894,(R u74 Z1352 74),(R u74 Z1352 74)⟩,⟨(R u48 Z2359 48),Z7791,(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3465⟩,⟨⟨(R u74 Z498 74),Z4635,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1560 96),Z7154,(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2790,Z3701⟩,⟨⟨Z724,Z5147,Z724,Z724⟩,⟨Z1822,(R Z7443 u89 89),Z1822,Z1822⟩,(R (R Z3023 u51 51) u57 57),Z3880⟩,⟨⟨Z1095,Z6744,Z1095,Z1095⟩,⟨Z2112,(R Z7630 u83 83),Z2112,Z2112⟩,(R u111 Z3249 111),Z4182⟩⟩,⟨⟨⟨Z275,Z4430,Z275,Z275⟩,⟨(R (R Z1410 u83 83) u89 89),(R (R Z6972 u21 21) u85 85),(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,(R u111 Z2453 111),Z3514⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z4690,(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨(R u96 Z1602 96),(R Z7323 u83 83),(R u96 Z1602 96),(R u96 Z1602 96)⟩,(R (R Z2836 u115 115) u117 117),Z3763⟩,⟨⟨Z830,Z5663,Z830,Z830⟩,⟨(R u101 Z1901 101),(R (R Z7505 u21 21) u85 85),(R u101 Z1901 101),(R u101 Z1901 101)⟩,Z3080,Z3991⟩,⟨⟨Z1148,(R (R Z6781 u21 21) u85 85),Z1148,Z1148⟩,⟨(R u74 Z2172 74),(R (R Z7649 u21 21) u85 85),(R u74 Z2172 74),(R u74 Z2172 74)⟩,Z3322,Z4226⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4275,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1219 32),(R (R (R Z6818 u21 21) u85 85) u89 89),(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨Z2235,(R (R Z7677 u21 21) u85 85),Z2235,Z2235⟩,Z3382⟩,⟨⟨(R Z321 u3 3),Z4510,(R Z321 u3 3),(R Z321 u3 3)⟩,⟨(R u96 Z1458 96),Z7075,(R u96 Z1458 96),(R u96 Z1458 96)⟩,(R (R Z2675 u114 114) u115 115),Z3595⟩,⟨⟨Z622,Z4751,Z622,Z622⟩,⟨(R u49 (R u1 Z1679 1) 49),Z7353,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R u113 Z2933 113),Z3829⟩,⟨⟨(R (R Z959 u3 3) u51 51),(R (R Z6457 u21 21) u85 85),(R (R Z959 u3 3) u51 51),(R (R Z959 u3 3) u51 51)⟩,⟨Z1984,Z7561,Z1984,Z1984⟩,Z3132,Z4062⟩⟩,⟨⟨⟨Z184,Z4326,Z184,Z184⟩,⟨Z1307,Z6841,Z1307,Z1307⟩,⟨(R u111 Z2333 111),(R Z7704 u89 89),(R u111 Z2333 111),(R u111 Z2333 111)⟩,Z3437⟩,⟨⟨Z354,Z4562,Z354,Z354⟩,⟨(R u32 Z1530 32),(R (R Z7114 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,(R Z2756 u50 50),Z3645⟩,⟨⟨Z659,Z4935,Z659,Z659⟩,⟨(R Z1787 u3 3),(R (R (R Z7423 u21 21) u85 85) u89 89),(R Z1787 u3 3),(R Z1787 u3 3)⟩,Z2991,Z3863⟩,⟨⟨Z1015,(R Z6720 u89 89),Z1015,Z1015⟩,⟨(R u48 Z2039 48),(R (R Z7584 u83 83) u89 89),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3191,Z4122⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),Z4391,(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨Z1362,(R (R Z6934 u21 21) u85 85),Z1362,Z1362⟩,⟨(R u48 Z2363 48),Z7821,(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3493⟩,⟨⟨(R u74 (R (R Z507 u66 66) u73 73) 74),Z4646,(R u74 (R (R Z507 u66 66) u73 73) 74),(R u74 (R (R Z507 u66 66) u73 73) 74)⟩,⟨(R u32 Z1574 32),(R (R Z7295 u21 21) u85 85),(R u32 Z1574 32),(R u32 Z1574 32)⟩,Z2797,Z3708⟩,⟨⟨(R Z748 u47 47),Z5186,(R Z748 u47 47),(R Z748 u47 47)⟩,⟨Z1843,Z7459,Z1843,Z1843⟩,Z3032,Z3884⟩,⟨⟨Z1121,(R Z6766 u83 83),Z1121,Z1121⟩,⟨(R (R Z2134 u73 73) u97 97),(R (R (R Z7636 u21 21) u85 85) u89 89),(R (R Z2134 u73 73) u97 97),(R (R Z2134 u73 73) u97 97)⟩,(R u111 Z3254 111),Z4194⟩⟩,⟨⟨⟨Z282,Z4446,Z282,Z282⟩,⟨(R u32 Z1419 32),(R (R Z6977 u21 21) u85 85),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R (R (R (R u49 Z2505 49) u50 50) u51 51) u57 57),Z3531⟩,⟨⟨Z557,Z4706,Z557,Z557⟩,⟨(R u96 Z1606 96),(R Z7329 u83 83),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2847,Z3769⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5981 u21 21) u85 85),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z7509 u21 21) u85 85),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,(R (R Z3099 u108 108) u128 128),Z3999⟩,⟨⟨(R Z1172 u21 21),(R Z6795 u89 89),(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨Z2203,(R (R Z7654 u21 21) u85 85),Z2203,Z2203⟩,Z3327,Z4238⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4290,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1235 96),(R (R Z6823 u21 21) u85 85),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u48 Z2248 48),(R (R Z7681 u21 21) u85 85),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3394⟩,⟨⟨Z328,Z4527,Z328,Z328⟩,⟨Z1478,(R (R Z7096 u83 83) u89 89),Z1478,Z1478⟩,(R u49 Z2682 49),Z3616⟩,⟨⟨Z634,Z4904,Z634,Z634⟩,⟨Z1730,Z7366,Z1730,Z1730⟩,Z2958,Z3842⟩,⟨⟨Z990,(R (R Z6473 u21 21) u85 85),Z990,Z990⟩,⟨(R u111 (R u101 Z2014 101) 111),(R (R (R Z7568 u21 21) u83 83) u85 85),(R u111 (R u101 Z2014 101) 111),(R u111 (R u101 Z2014 101) 111)⟩,(R Z3152 u117 117),Z4074⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4339,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1314,Z6870,Z1314,Z1314⟩,⟨(R u111 Z2337 111),(R Z7732 u89 89),(R u111 Z2337 111),(R u111 Z2337 111)⟩,Z3447⟩,⟨⟨Z380,Z4578,Z380,Z380⟩,⟨(R u96 Z1546 96),(R Z7119 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,Z2775,Z3656⟩,⟨⟨(R Z669 u73 73),Z4999,(R Z669 u73 73),(R Z669 u73 73)⟩,⟨Z1796,(R (R Z7428 u21 21) u85 85),Z1796,Z1796⟩,(R Z2997 u114 114),Z3872⟩,⟨⟨Z1030,Z6732,Z1030,Z1030⟩,⟨(R u48 Z2048 48),(R Z7598 u83 83),(R u48 Z2048 48),(R u48 Z2048 48)⟩,(R (R Z3208 u110 110) u128 128),Z4147⟩⟩,⟨⟨⟨Z247,Z4407,Z247,Z247⟩,⟨Z1374,Z6949,Z1374,Z1374⟩,⟨(R u112 (R u111 Z2430 111) 112),Z7828,(R u112 (R u111 Z2430 111) 112),(R u112 (R u111 Z2430 111) 112)⟩,Z3500⟩,⟨⟨Z518,Z4658,Z518,Z518⟩,⟨(R u32 Z1578 32),(R (R Z7308 u21 21) u85 85),(R u32 Z1578 32),(R u32 Z1578 32)⟩,Z2807,Z3737⟩,⟨⟨(R u111 Z765 111),Z5247,(R u111 Z765 111),(R u111 Z765 111)⟩,⟨Z1854,(R Z7491 u83 83),Z1854,Z1854⟩,(R Z3049 u115 115),Z3919⟩,⟨⟨Z1138,Z6770,Z1138,Z1138⟩,⟨Z2139,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2139,Z2139⟩,(R u48 (R u32 Z3280 32) 48),Z4202⟩⟩,⟨⟨⟨Z293,Z4466,Z293,Z293⟩,⟨(R u32 Z1430 32),(R (R Z6981 u21 21) u85 85),(R u32 Z1430 32),(R u32 Z1430 32)⟩,Z2645,Z3553⟩,⟨⟨(R Z563 u67 67),Z4714,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1636 32),(R (R Z7334 u21 21) u85 85),(R u32 Z1636 32),(R u32 Z1636 32)⟩,Z2867,Z3793⟩,⟨⟨Z897,(R (R Z6123 u21 21) u85 85),Z897,Z897⟩,⟨Z1924,(R Z7516 u89 89),Z1924,Z1924⟩,(R (R Z3104 u108 108) u128 128),Z4018⟩,⟨⟨(R (R Z1196 u83 83) u85 85),Z6800,(R (R Z1196 u83 83) u85 85),(R (R Z1196 u83 83) u85 85)⟩,⟨(R Z2211 u47 47),(R (R Z7658 u21 21) u85 85),(R Z2211 u47 47),(R Z2211 u47 47)⟩,Z3335,Z4246⟩⟩⟩,⟨⟨⟨⟨Z159,Z4302,Z159,Z159⟩,⟨(R u96 Z1242 96),(R (R Z6827 u21 21) u85 85),(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R u48 Z2255 48),(R (R Z7685 u21 21) u85 85),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3424⟩,⟨⟨Z336,Z4538,Z336,Z336⟩,⟨Z1508,(R Z7104 u83 83),Z1508,Z1508⟩,Z2734,Z3620⟩,⟨⟨(R Z643 u9 9),Z4916,(R Z643 u9 9),(R Z643 u9 9)⟩,⟨Z1749,Z7379,Z1749,Z1749⟩,(R (R Z2967 u50 50) u57 57),Z3852⟩,⟨⟨Z996,(R (R Z6487 u21 21) u85 85),Z996,Z996⟩,⟨(R u111 (R u101 Z2018 101) 111),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u111 (R u101 Z2018 101) 111),(R u111 (R u101 Z2018 101) 111)⟩,(R Z3157 u117 117),Z4090⟩⟩,⟨⟨⟨(R Z192 u67 67),Z4358,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R Z1333 u10 10),Z6887,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨(R u101 Z2341 101),Z7740,(R u101 Z2341 101),(R u101 Z2341 101)⟩,Z3460⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z4614,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨(R u96 Z1556 96),Z7142,(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R (R Z2782 u114 114) u117 117),Z3679⟩,⟨⟨(R Z697 u10 10),Z5062,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7432 u21 21) u85 85),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3006,Z3876⟩,⟨⟨(R Z1037 u83 83),(R (R Z6736 u21 21) u85 85),(R Z1037 u83 83),(R Z1037 u83 83)⟩,⟨(R (R Z2107 u9 9) u57 57),(R Z7616 u83 83),(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,(R Z3234 u47 47),Z4162⟩⟩,⟨⟨⟨Z269,Z4418,Z269,Z269⟩,⟨Z1396,(R Z6962 u83 83),Z1396,Z1396⟩,(R u112 (R u111 Z2434 111) 112),Z3506⟩,⟨⟨(R (R Z533 u3 3) u9 9),Z4674,(R (R Z533 u3 3) u9 9),(R (R Z533 u3 3) u9 9)⟩,⟨(R u32 Z1582 32),Z7316,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2822,Z3759⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5393,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R Z1867 u104 104),(R Z7499 u83 83),(R Z1867 u104 104),(R Z1867 u104 104)⟩,Z3054,Z3982⟩,⟨⟨(R Z1143 u85 85),Z6776,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z2150,(R (R Z7645 u21 21) u85 85),Z2150,Z2150⟩,Z3318,Z4214⟩⟩,⟨⟨⟨Z300,Z4478,Z300,Z300⟩,⟨(R u96 Z1444 96),Z7016,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R (R Z2649 u50 50) u51 51),Z3560⟩,⟨⟨(R Z588 u10 10),Z4726,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1644 96),(R (R Z7339 u21 21) u85 85),(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R (R Z2887 u104 104) u128 128),Z3801⟩,⟨⟨(R Z908 u50 50),(R (R Z6353 u21 21) u85 85),(R Z908 u50 50),(R Z908 u50 50)⟩,⟨(R Z1948 u37 37),Z7532,(R Z1948 u37 37),(R Z1948 u37 37)⟩,Z3114,Z4034⟩,⟨⟨Z1201,(R (R Z6807 u83 83) u89 89),Z1201,Z1201⟩,⟨(R u111 Z2227 111),(R (R Z7669 u21 21) u85 85),(R u111 Z2227 111),(R u111 Z2227 111)⟩,Z3352,Z4254⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z29 65),Z4266,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1215 32),(R Z6814 u83 83),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u111 Z2232 111),(R (R Z7674 u21 21) u85 85),(R u111 Z2232 111),(R u111 Z2232 111)⟩,Z3375⟩,⟨⟨Z315,Z4498,Z315,Z315⟩,⟨(R u96 Z1452 96),(R Z7069 u83 83),(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2672,Z3591⟩,⟨⟨(R (R Z616 u80 80) u108 108),Z4734,(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7346 u89 89),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u113 Z2924 113),Z3823⟩,⟨⟨(R (R Z934 u66 66) u114 114),(R (R (R Z6449 u21 21) u85 85) u89 89),(R (R Z934 u66 66) u114 114),(R (R Z934 u66 66) u114 114)⟩,⟨Z1969,Z7550,Z1969,Z1969⟩,Z3125,Z4050⟩⟩,⟨⟨⟨(R Z164 u3 3),Z4315,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R (R Z1278 u9 9) u57 57),(R Z6835 u89 89),(R (R Z1278 u9 9) u57 57),(R (R Z1278 u9 9) u57 57)⟩,⟨(R Z2318 u47 47),(R Z7698 u89 89),(R Z2318 u47 47),(R Z2318 u47 47)⟩,Z3433⟩,⟨⟨(R Z351 u67 67),Z4550,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R u32 Z1520 32),(R (R Z7111 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,Z2750,Z3641⟩,⟨⟨Z653,Z4926,Z653,Z653⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7399 u21 21) u85 85),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2984,Z3858⟩,⟨⟨Z1008,Z6717,Z1008,Z1008⟩,⟨(R u48 Z2032 48),(R (R Z7578 u83 83) u89 89),(R u48 Z2032 48),(R u48 Z2032 48)⟩,Z3182,Z4114⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4378,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u74 Z1353 74),(R (R Z6920 u21 21) u85 85),(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u48 Z2360 48),Z7793,(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3467⟩,⟨⟨(R u74 Z501 74),Z4639,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1561 96),Z7156,(R u96 Z1561 96),(R u96 Z1561 96)⟩,Z2791,Z3703⟩,⟨⟨Z735,Z5158,Z735,Z735⟩,⟨Z1824,Z7444,Z1824,Z1824⟩,(R (R Z3025 u51 51) u57 57),Z3881⟩,⟨⟨Z1112,Z6745,Z1112,Z1112⟩,⟨(R Z2130 u97 97),(R Z7632 u83 83),(R Z2130 u97 97),(R Z2130 u97 97)⟩,(R u111 Z3251 111),Z4186⟩⟩,⟨⟨⟨Z276,Z4434,Z276,Z276⟩,⟨(R (R Z1412 u83 83) u89 89),(R (R Z6973 u21 21) u85 85),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,(R u48 (R Z2471 u47 47) 48),Z3515⟩,⟨⟨Z544,Z4691,Z544,Z544⟩,⟨(R u96 Z1603 96),(R Z7325 u83 83),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2839 u115 115) u117 117),Z3764⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5746,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨(R u101 Z1906 101),(R (R Z7506 u21 21) u85 85),(R u101 Z1906 101),(R u101 Z1906 101)⟩,Z3082,Z3994⟩,⟨⟨Z1154,Z6787,Z1154,Z1154⟩,⟨(R u74 Z2182 74),(R (R Z7650 u21 21) u85 85),(R u74 Z2182 74),(R u74 Z2182 74)⟩,Z3323,Z4227⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4278,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1221 32),(R (R Z6819 u21 21) u85 85),(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R Z2239 u108 108),(R (R Z7678 u21 21) u85 85),(R Z2239 u108 108),(R Z2239 u108 108)⟩,Z3384⟩,⟨⟨(R Z322 u3 3),Z4514,(R Z322 u3 3),(R Z322 u3 3)⟩,⟨Z1466,(R (R Z7083 u21 21) u85 85),Z1466,Z1466⟩,(R (R Z2676 u114 114) u115 115),Z3613⟩,⟨⟨Z628,Z4758,Z628,Z628⟩,⟨Z1712,Z7360,Z1712,Z1712⟩,(R u113 Z2936 113),Z3830⟩,⟨⟨(R (R Z960 u3 3) u51 51),(R (R Z6459 u21 21) u85 85),(R (R Z960 u3 3) u51 51),(R (R Z960 u3 3) u51 51)⟩,⟨Z1996,Z7564,Z1996,Z1996⟩,Z3138,Z4066⟩⟩,⟨⟨⟨Z185,Z4327,Z185,Z185⟩,⟨Z1309,Z6842,Z1309,Z1309⟩,⟨(R u111 Z2334 111),(R Z7716 u89 89),(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3439⟩,⟨⟨Z377,Z4566,Z377,Z377⟩,⟨(R u32 Z1531 32),(R (R Z7115 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2757 u50 50),Z3647⟩,⟨⟨(R Z665 u73 73),Z4979,(R Z665 u73 73),(R Z665 u73 73)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7424 u21 21) u85 85),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,(R Z2993 u114 114),Z3866⟩,⟨⟨Z1027,Z6721,Z1027,Z1027⟩,⟨(R u48 Z2041 48),(R Z7591 u83 83),(R u48 Z2041 48),(R u48 Z2041 48)⟩,Z3193,Z4134⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4398,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1363,Z6939,Z1363,Z1363⟩,⟨(R u48 Z2364 48),Z7824,(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3495⟩,⟨⟨(R u74 (R (R Z509 u66 66) u73 73) 74),Z4647,(R u74 (R (R Z509 u66 66) u73 73) 74),(R u74 (R (R Z509 u66 66) u73 73) 74)⟩,⟨(R u32 Z1575 32),Z7298,(R u32 Z1575 32),(R u32 Z1575 32)⟩,Z2801,Z3716⟩,⟨⟨(R Z749 u47 47),Z5223,(R Z749 u47 47),(R Z749 u47 47)⟩,⟨Z1844,Z7470,Z1844,Z1844⟩,Z3035,Z3885⟩,⟨⟨Z1133,(R (R Z6767 u21 21) u85 85),Z1133,Z1133⟩,⟨(R (R Z2135 u73 73) u97 97),(R (R (R Z7637 u21 21) u85 85) u89 89),(R (R Z2135 u73 73) u97 97),(R (R Z2135 u73 73) u97 97)⟩,(R u111 Z3256 111),Z4195⟩⟩,⟨⟨⟨Z287,Z4450,Z287,Z287⟩,⟨(R u32 Z1424 32),(R (R Z6978 u21 21) u85 85),(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u113 Z2519 113),Z3534⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z4707,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R u96 Z1607 96),(R Z7330 u83 83),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2864,Z3771⟩,⟨⟨Z883,Z6005,Z883,Z883⟩,⟨(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R Z7510 u21 21) u85 85),(R (R u101 (R Z1920 u97 97) 101) u117 117),(R (R u101 (R Z1920 u97 97) 101) u117 117)⟩,(R Z3100 u128 128),Z4002⟩,⟨⟨Z1184,Z6796,Z1184,Z1184⟩,⟨Z2204,(R (R Z7655 u21 21) u85 85),Z2204,Z2204⟩,Z3328,Z4239⟩⟩⟩,⟨⟨⟨⟨Z141,Z4294,Z141,Z141⟩,⟨(R u96 Z1236 96),(R (R Z6824 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u48 Z2249 48),(R (R Z7682 u21 21) u85 85),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3395⟩,⟨⟨Z330,Z4530,Z330,Z330⟩,⟨Z1485,(R Z7097 u83 83),Z1485,Z1485⟩,(R u49 Z2686 49),Z3617⟩,⟨⟨Z638,Z4910,Z638,Z638⟩,⟨(R Z1735 u50 50),Z7367,(R Z1735 u50 50),(R Z1735 u50 50)⟩,Z2959,Z3847⟩,⟨⟨Z992,(R (R Z6477 u21 21) u85 85),Z992,Z992⟩,⟨(R u101 Z2015 101),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u101 Z2015 101),(R u101 Z2015 101)⟩,(R Z3153 u117 117),Z4078⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z4346,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨Z1316,Z6871,Z1316,Z1316⟩,⟨(R u101 Z2338 101),Z7734,(R u101 Z2338 101),(R u101 Z2338 101)⟩,Z3451⟩,⟨⟨Z385,Z4579,Z385,Z385⟩,⟨(R u96 Z1547 96),Z7135,(R u96 Z1547 96),(R u96 Z1547 96)⟩,Z2776,Z3660⟩,⟨⟨(R Z670 u73 73),Z5044,(R Z670 u73 73),(R Z670 u73 73)⟩,⟨(R (R Z1812 u97 97) u115 115),(R (R Z7429 u21 21) u85 85),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R Z2998 u114 114),Z3873⟩,⟨⟨Z1031,Z6733,Z1031,Z1031⟩,⟨(R u48 Z2050 48),(R Z7600 u83 83),(R u48 Z2050 48),(R u48 Z2050 48)⟩,(R (R Z3210 u110 110) u128 128),Z4150⟩⟩,⟨⟨⟨Z257,Z4410,Z257,Z257⟩,⟨Z1375,Z6954,Z1375,Z1375⟩,⟨(R u112 (R u111 Z2431 111) 112),Z7837,(R u112 (R u111 Z2431 111) 112),(R u112 (R u111 Z2431 111) 112)⟩,Z3501⟩,⟨⟨Z519,Z4659,Z519,Z519⟩,⟨(R u32 Z1579 32),(R Z7309 u89 89),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R Z2808 u51 51),Z3739⟩,⟨⟨(R u111 Z768 111),Z5267,(R u111 Z768 111),(R u111 Z768 111)⟩,⟨Z1860,(R Z7492 u83 83),Z1860,Z1860⟩,(R Z3050 u115 115),Z3923⟩,⟨⟨Z1139,Z6772,Z1139,Z1139⟩,⟨Z2141,(R (R (R Z7641 u21 21) u85 85) u89 89),Z2141,Z2141⟩,(R u48 (R u32 Z3283 32) 48),Z4206⟩⟩,⟨⟨⟨(R Z295 u66 66),Z4467,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R u32 Z1431 32),Z6992,(R u32 Z1431 32),(R u32 Z1431 32)⟩,Z2646,Z3555⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z4715,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨(R u32 Z1639 32),(R (R Z7336 u21 21) u85 85),(R u32 Z1639 32),(R u32 Z1639 32)⟩,Z2870,Z3794⟩,⟨⟨(R Z905 u50 50),(R (R Z6245 u21 21) u85 85),(R Z905 u50 50),(R Z905 u50 50)⟩,⟨Z1937,(R Z7518 u89 89),Z1937,Z1937⟩,Z3105,Z4022⟩,⟨⟨(R (R Z1197 u83 83) u85 85),Z6802,(R (R Z1197 u83 83) u85 85),(R (R Z1197 u83 83) u85 85)⟩,⟨(R Z2212 u47 47),(R (R Z7659 u21 21) u85 85),(R Z2212 u47 47),(R Z2212 u47 47)⟩,Z3337,Z4247⟩⟩⟩,⟨⟨⟨⟨Z160,Z4303,Z160,Z160⟩,⟨(R u96 Z1244 96),(R (R Z6828 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2260 48),(R (R Z7686 u21 21) u85 85),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3427⟩,⟨⟨Z346,Z4542,Z346,Z346⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7105 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,Z2742,Z3632⟩,⟨⟨(R Z644 u9 9),Z4919,(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R (R Z1759 u97 97) u114 114),Z7381,(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,(R (R Z2968 u50 50) u57 57),Z3854⟩,⟨⟨Z997,(R (R Z6489 u21 21) u85 85),Z997,Z997⟩,⟨(R u101 Z2019 101),(R (R (R Z7574 u21 21) u83 83) u85 85),(R u101 Z2019 101),(R u101 Z2019 101)⟩,Z3158,Z4094⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4359,(R Z193 u66 66),(R Z193 u66 66)⟩,⟨(R u74 Z1347 74),(R Z6888 u83 83),(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R u48 Z2349 48),Z7784,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3462⟩,⟨⟨(R (R Z404 u80 80) u104 104),Z4618,(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u96 Z1557 96),Z7143,(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2783 u114 114) u117 117),Z3684⟩,⟨⟨(R u74 Z702 74),Z5070,(R u74 Z702 74),(R u74 Z702 74)⟩,⟨Z1818,(R (R Z7433 u21 21) u85 85),Z1818,Z1818⟩,Z3009,Z3877⟩,⟨⟨(R Z1038 u83 83),(R Z6737 u89 89),(R Z1038 u83 83),(R Z1038 u83 83)⟩,⟨(R (R Z2108 u9 9) u57 57),(R Z7619 u83 83),(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,(R Z3235 u47 47),Z4166⟩⟩,⟨⟨⟨Z270,Z4419,Z270,Z270⟩,⟨Z1405,(R Z6964 u83 83),Z1405,Z1405⟩,(R u112 (R u111 Z2435 111) 112),Z3509⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z4678,(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u96 Z1599 96),Z7318,(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2833,Z3760⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5414,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1869 u104 104) u108 108),(R (R (R Z7501 u21 21) u85 85) u89 89),(R (R Z1869 u104 104) u108 108),(R (R Z1869 u104 104) u108 108)⟩,Z3074,Z3983⟩,⟨⟨(R Z1144 u85 85),Z6777,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨(R Z2162 u10 10),(R (R Z7646 u21 21) u85 85),(R Z2162 u10 10),(R Z2162 u10 10)⟩,Z3319,Z4218⟩⟩,⟨⟨⟨Z308,Z4482,Z308,Z308⟩,⟨(R u96 Z1445 96),Z7034,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R (R Z2650 u50 50) u51 51),Z3561⟩,⟨⟨Z590,Z4727,Z590,Z590⟩,⟨(R u96 Z1645 96),(R (R Z7340 u21 21) u85 85),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2890 u104 104) u128 128),Z3806⟩,⟨⟨Z920,(R (R Z6355 u21 21) u85 85),Z920,Z920⟩,⟨Z1950,Z7533,Z1950,Z1950⟩,Z3115,Z4035⟩,⟨⟨(R u32 Z1203 32),(R Z6808 u83 83),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u111 Z2228 111),(R (R Z7670 u21 21) u85 85),(R u111 Z2228 111),(R u111 Z2228 111)⟩,Z3355,Z4255⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),Z4270,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73) u97 97)⟩,⟨(R u32 Z1216 32),(R Z6815 u83 83),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u111 Z2233 111),(R (R Z7675 u21 21) u85 85),(R u111 Z2233 111),(R u111 Z2233 111)⟩,Z3378⟩,⟨⟨Z316,Z4502,Z316,Z316⟩,⟨(R u96 Z1456 96),(R (R Z7070 u21 21) u85 85),(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2673,Z3593⟩,⟨⟨Z618,Z4744,Z618,Z618⟩,⟨(R u49 (R u1 Z1669 1) 49),(R Z7349 u89 89),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,(R u113 Z2927 113),Z3826⟩,⟨⟨Z941,(R (R Z6453 u21 21) u85 85),Z941,Z941⟩,⟨(R (R Z1976 u104 104) u110 110),Z7553,(R (R Z1976 u104 104) u110 110),(R (R Z1976 u104 104) u110 110)⟩,(R Z3127 u57 57),Z4054⟩⟩,⟨⟨⟨(R Z165 u3 3),Z4318,(R Z165 u3 3),(R Z165 u3 3)⟩,⟨(R (R Z1279 u9 9) u57 57),(R Z6837 u89 89),(R (R Z1279 u9 9) u57 57),(R (R Z1279 u9 9) u57 57)⟩,⟨(R (R Z2319 u37 37) u47 47),(R Z7699 u89 89),(R (R Z2319 u37 37) u47 47),(R (R Z2319 u37 37) u47 47)⟩,Z3434⟩,⟨⟨(R Z352 u67 67),Z4554,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1521 32),(R (R Z7112 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2754,Z3642⟩,⟨⟨Z654,Z4932,Z654,Z654⟩,⟨Z1765,(R (R (R Z7411 u21 21) u83 83) u85 85),Z1765,Z1765⟩,Z2985,Z3860⟩,⟨⟨Z1011,(R Z6718 u83 83),Z1011,Z1011⟩,⟨(R u48 Z2035 48),(R (R Z7579 u83 83) u89 89),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3184,Z4118⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4382,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1355 u89 89),Z6932,(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u48 Z2361 48),Z7819,(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3488⟩,⟨⟨(R u74 Z504 74),Z4642,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨Z1572,Z7157,Z1572,Z1572⟩,Z2795,Z3704⟩,⟨⟨Z736,Z5163,Z736,Z736⟩,⟨Z1828,Z7457,Z1828,Z1828⟩,Z3026,Z3882⟩,⟨⟨Z1114,Z6764,Z1114,Z1114⟩,⟨(R (R Z2131 u73 73) u97 97),(R (R (R Z7633 u21 21) u85 85) u89 89),(R (R Z2131 u73 73) u97 97),(R (R Z2131 u73 73) u97 97)⟩,Z3252,Z4187⟩⟩,⟨⟨⟨Z277,Z4438,Z277,Z277⟩,⟨Z1413,(R (R Z6975 u21 21) u85 85),Z1413,Z1413⟩,(R u49 Z2500 49),Z3527⟩,⟨⟨Z545,Z4695,Z545,Z545⟩,⟨(R u96 Z1604 96),(R Z7326 u83 83),(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2840,Z3765⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z5800,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u101 Z1912 101),(R (R Z7507 u21 21) u85 85),(R u101 Z1912 101),(R u101 Z1912 101)⟩,Z3087,Z3995⟩,⟨⟨Z1165,(R Z6793 u83 83),Z1165,Z1165⟩,⟨(R (R Z2183 u108 108) u110 110),(R (R Z7651 u21 21) u85 85),(R (R Z2183 u108 108) u110 110),(R (R Z2183 u108 108) u110 110)⟩,Z3325,Z4230⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4282,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u96 Z1229 96),(R (R Z6820 u21 21) u85 85),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u48 Z2243 48),(R (R Z7679 u21 21) u85 85),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3385⟩,⟨⟨(R Z323 u3 3),Z4522,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨Z1472,Z7088,Z1472,Z1472⟩,(R (R Z2677 u114 114) u115 115),Z3614⟩,⟨⟨Z632,Z4760,Z632,Z632⟩,⟨Z1723,Z7364,Z1723,Z1723⟩,(R Z2942 u89 89),Z3831⟩,⟨⟨(R (R Z962 u3 3) u51 51),(R (R Z6465 u21 21) u85 85),(R (R Z962 u3 3) u51 51),(R (R Z962 u3 3) u51 51)⟩,⟨(R (R Z1999 u37 37) u47 47),Z7566,(R (R Z1999 u37 37) u47 47),(R (R Z1999 u37 37) u47 47)⟩,Z3141,Z4067⟩⟩,⟨⟨⟨Z186,Z4330,Z186,Z186⟩,⟨Z1311,Z6855,Z1311,Z1311⟩,⟨(R u111 (R u101 Z2335 101) 111),(R Z7719 u89 89),(R u111 (R u101 Z2335 101) 111),(R u111 (R u101 Z2335 101) 111)⟩,Z3445⟩,⟨⟨Z378,Z4574,Z378,Z378⟩,⟨(R u32 Z1532 32),(R (R Z7116 u21 21) u85 85),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R Z2759 u50 50),Z3649⟩,⟨⟨(R Z666 u73 73),Z4985,(R Z666 u73 73),(R Z666 u73 73)⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7425 u21 21) u85 85),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R Z2994 u114 114),Z3868⟩,⟨⟨Z1028,Z6722,Z1028,Z1028⟩,⟨(R u48 Z2044 48),(R Z7593 u83 83),(R u48 Z2044 48),(R u48 Z2044 48)⟩,(R (R Z3205 u110 110) u128 128),Z4142⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),Z4402,(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨Z1371,(R (R Z6947 u21 21) u85 85),Z1371,Z1371⟩,⟨(R u112 (R u111 Z2428 111) 112),Z7825,(R u112 (R u111 Z2428 111) 112),(R u112 (R u111 Z2428 111) 112)⟩,Z3496⟩,⟨⟨(R u74 (R (R Z510 u66 66) u73 73) 74),Z4650,(R u74 (R (R Z510 u66 66) u73 73) 74),(R u74 (R (R Z510 u66 66) u73 73) 74)⟩,⟨(R u32 Z1576 32),Z7305,(R u32 Z1576 32),(R u32 Z1576 32)⟩,Z2802,Z3719⟩,⟨⟨Z761,Z5235,Z761,Z761⟩,⟨Z1847,(R (R (R Z7489 u21 21) u83 83) u85 85),Z1847,Z1847⟩,(R Z3046 u115 115),Z3886⟩,⟨⟨Z1134,(R Z6768 u89 89),Z1134,Z1134⟩,⟨Z2136,(R (R (R Z7638 u21 21) u85 85) u89 89),Z2136,Z2136⟩,(R Z3259 u128 128),Z4198⟩⟩,⟨⟨⟨Z288,Z4454,Z288,Z288⟩,⟨(R u32 Z1425 32),(R (R Z6979 u21 21) u85 85),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R (R (R (R u113 (R Z2521 u97 97) 113) u114 114) u115 115) u117 117),Z3536⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z4710,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1624,(R (R (R Z7332 u21 21) u85 85) u89 89),Z1624,Z1624⟩,Z2865,Z3773⟩,⟨⟨Z894,(R (R Z6053 u21 21) u85 85),Z894,Z894⟩,⟨(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R Z7511 u21 21) u85 85),(R (R u101 (R Z1922 u97 97) 101) u117 117),(R (R u101 (R Z1922 u97 97) 101) u117 117)⟩,(R (R Z3101 u108 108) u128 128),Z4006⟩,⟨⟨Z1194,Z6797,Z1194,Z1194⟩,⟨Z2205,(R (R Z7656 u21 21) u85 85),Z2205,Z2205⟩,Z3331,Z4242⟩⟩⟩,⟨⟨⟨⟨Z157,Z4298,Z157,Z157⟩,⟨(R u96 Z1238 96),(R (R Z6825 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R u48 Z2253 48),(R (R Z7683 u21 21) u85 85),(R u48 Z2253 48),(R u48 Z2253 48)⟩,Z3397⟩,⟨⟨Z334,Z4534,Z334,Z334⟩,⟨(R Z1490 u21 21),(R Z7100 u83 83),(R Z1490 u21 21),(R Z1490 u21 21)⟩,(R u49 Z2692 49),Z3618⟩,⟨⟨(R Z639 u9 9),Z4911,(R Z639 u9 9),(R Z639 u9 9)⟩,⟨(R Z1736 u50 50),Z7368,(R Z1736 u50 50),(R Z1736 u50 50)⟩,Z2962,Z3848⟩,⟨⟨Z993,(R (R Z6481 u21 21) u85 85),Z993,Z993⟩,⟨(R u101 Z2016 101),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R Z3155 u117 117),Z4082⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z4350,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R Z1328 u10 10),Z6872,(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨(R u101 Z2339 101),Z7737,(R u101 Z2339 101),(R u101 Z2339 101)⟩,Z3452⟩,⟨⟨Z391,Z4582,Z391,Z391⟩,⟨(R u96 Z1548 96),Z7139,(R u96 Z1548 96),(R u96 Z1548 96)⟩,Z2780,Z3672⟩,⟨⟨Z671,Z5048,Z671,Z671⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R Z7430 u21 21) u85 85),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,Z2999,Z3874⟩,⟨⟨Z1035,Z6734,Z1035,Z1035⟩,⟨Z2083,(R Z7602 u83 83),Z2083,Z2083⟩,Z3211,Z4154⟩⟩,⟨⟨⟨Z263,Z4411,Z263,Z263⟩,⟨Z1376,(R (R (R Z6959 u21 21) u83 83) u85 85),Z1376,Z1376⟩,(R u112 (R u111 Z2432 111) 112),Z3503⟩,⟨⟨Z522,Z4666,Z522,Z522⟩,⟨(R u32 Z1580 32),Z7311,(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R Z2810 u51 51),Z3756⟩,⟨⟨(R u111 Z769 111),Z5306,(R u111 Z769 111),(R u111 Z769 111)⟩,⟨(R (R Z1865 u104 104) u108 108),(R Z7494 u83 83),(R (R Z1865 u104 104) u108 108),(R (R Z1865 u104 104) u108 108)⟩,(R Z3051 u115 115),Z3974⟩,⟨⟨Z1140,Z6773,Z1140,Z1140⟩,⟨Z2142,(R (R (R Z7642 u21 21) u85 85) u89 89),Z2142,Z2142⟩,(R u48 (R u32 Z3284 32) 48),Z4210⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4470,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u32 Z1432 32),Z6994,(R u32 Z1432 32),(R u32 Z1432 32)⟩,Z2647,Z3557⟩,⟨⟨Z565,Z4718,Z565,Z565⟩,⟨(R u32 Z1642 32),(R (R Z7337 u21 21) u85 85),(R u32 Z1642 32),(R u32 Z1642 32)⟩,Z2873,Z3799⟩,⟨⟨(R Z906 u50 50),(R (R Z6247 u21 21) u85 85),(R Z906 u50 50),(R Z906 u50 50)⟩,⟨Z1942,Z7525,Z1942,Z1942⟩,Z3108,Z4023⟩,⟨⟨(R Z1198 u85 85),Z6804,(R Z1198 u85 85),(R Z1198 u85 85)⟩,⟨(R Z2214 u47 47),(R (R Z7667 u21 21) u85 85),(R Z2214 u47 47),(R Z2214 u47 47)⟩,Z3339,Z4250⟩⟩⟩,⟨⟨⟨⟨Z161,Z4306,Z161,Z161⟩,⟨(R u96 Z1245 96),(R Z6829 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2261 48),(R (R Z7687 u21 21) u85 85),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3428⟩,⟨⟨(R Z347 u67 67),Z4543,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z7107 u21 21) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,Z2743,Z3633⟩,⟨⟨Z646,Z4921,Z646,Z646⟩,⟨(R (R Z1760 u66 66) u97 97),Z7393,(R (R Z1760 u66 66) u97 97),(R (R Z1760 u66 66) u97 97)⟩,(R (R Z2970 u50 50) u57 57),Z3855⟩,⟨⟨Z998,(R (R Z6491 u21 21) u85 85),Z998,Z998⟩,⟨(R u111 Z2020 111),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u111 Z2020 111),(R u111 Z2020 111)⟩,Z3163,Z4098⟩⟩,⟨⟨⟨Z194,Z4366,Z194,Z194⟩,⟨(R u74 Z1349 74),(R (R Z6889 u21 21) u85 85),(R u74 Z1349 74),(R u74 Z1349 74)⟩,⟨(R u48 Z2350 48),Z7787,(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3463⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4631,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨(R u96 Z1558 96),Z7144,(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R (R Z2785 u114 114) u117 117),Z3697⟩,⟨⟨(R u74 Z714 74),Z5071,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1820,(R Z7435 u89 89),Z1820,Z1820⟩,Z3018,Z3878⟩,⟨⟨(R Z1039 u83 83),Z6739,(R Z1039 u83 83),(R Z1039 u83 83)⟩,⟨(R (R Z2109 u9 9) u57 57),(R Z7627 u83 83),(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,(R Z3236 u47 47),Z4174⟩⟩,⟨⟨⟨Z272,Z4422,Z272,Z272⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6968 u83 83),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,(R u112 (R u111 Z2436 111) 112),Z3510⟩,⟨⟨(R Z535 u9 9),Z4682,(R Z535 u9 9),(R Z535 u9 9)⟩,⟨(R u96 Z1600 96),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u96 Z1600 96),(R u96 Z1600 96)⟩,(R (R Z2834 u115 115) u117 117),Z3761⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5592,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨(R (R Z1870 u104 104) u108 108),(R (R Z7502 u21 21) u85 85),(R (R Z1870 u104 104) u108 108),(R (R Z1870 u104 104) u108 108)⟩,Z3075,Z3986⟩,⟨⟨(R Z1145 u85 85),Z6778,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2170,(R (R Z7647 u21 21) u85 85),Z2170,Z2170⟩,Z3320,Z4222⟩⟩,⟨⟨⟨Z309,Z4486,Z309,Z309⟩,⟨(R u96 Z1446 96),(R Z7055 u83 83),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R (R Z2651 u50 50) u51 51),Z3564⟩,⟨⟨(R Z591 u10 10),Z4730,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1648 96),(R (R Z7341 u21 21) u85 85),(R u96 Z1648 96),(R u96 Z1648 96)⟩,(R (R Z2891 u104 104) u128 128),Z3810⟩,⟨⟨(R Z931 u114 114),(R (R (R Z6401 u21 21) u83 83) u85 85),(R Z931 u114 114),(R Z931 u114 114)⟩,⟨(R u101 Z1956 101),Z7535,(R u101 Z1956 101),(R u101 Z1956 101)⟩,Z3119,Z4042⟩,⟨⟨(R u32 Z1206 32),(R Z6809 u83 83),(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨Z2229,(R (R Z7671 u21 21) u85 85),Z2229,Z2229⟩,Z3357,Z4258⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29054 ok29054)
