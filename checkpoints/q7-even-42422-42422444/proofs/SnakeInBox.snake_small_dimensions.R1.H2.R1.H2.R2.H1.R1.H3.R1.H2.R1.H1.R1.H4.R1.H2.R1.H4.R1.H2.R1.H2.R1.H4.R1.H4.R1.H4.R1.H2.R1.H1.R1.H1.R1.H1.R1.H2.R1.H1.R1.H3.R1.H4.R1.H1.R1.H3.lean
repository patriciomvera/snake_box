import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s36778 : Store4 := (node (node (node (node (node (node (lf 17314627594) (lf 3211543) (lf 127552476479496) (lf 17314627594)) (node (lf 161631833538599) (lf 6641539514444890226704) (lf 882787995840184342) (lf 161631833538599)) (node (lf 1630403) (lf 8043735266125826129950) (lf 1630403) (lf 1630403)) (node (lf 6376087583) (lf 9372081006510169096264) (lf 6376087583) (lf 6376087583))) (node (node (lf 42333143932939) (lf 3473729) (lf 9395912716) (lf 42333143932939)) (node (lf 1417357) (lf 9371657641756916432920) (lf 8560181053094384680996) (lf 1417357)) (node (lf 58829174317131) (lf 9150548923247225389096) (lf 58829174317131) (lf 58829174317131)) (node (lf 1621361844068098088) (lf 909804095509110796) (lf 1621361844068098088) (lf 1621361844068098088))) (node (node (lf 7674638256168252833928) (lf 3211625) (lf 137448483930126) (lf 7674638256168252833928)) (node (lf 65425170161703) (lf 9298086838244058185752) (lf 9224480033421971603530) (lf 65425170161703)) (node (lf 5436465225) (lf 8043708253324154880046) (lf 5436465225) (lf 5436465225)) (node (lf 138555109834932) (lf 1044923634303172630) (lf 138555109834932) (lf 138555109834932))) (node (node (lf 981871590655615122) (lf 927848736091652124) (lf 90170288537626) (lf 981871590655615122)) (node (lf 12685107357) (lf 7896107269240841109532) (lf 12685107357) (lf 12685107357)) (node (lf 5973401625) (lf 7822347328837284118582) (lf 5973401625) (lf 5973401625)) (node (lf 1135045111048782010) (lf 1107993268392067105) (lf 1135045111048782010) (lf 1135045111048782010)))) (node (node (node (lf 10134560903) (lf 3473693) (lf 738665111182671880) (lf 10134560903)) (node (lf 57727649128487) (lf 7822230214356251344912) (lf 9224480004834669281302) (lf 57727649128487)) (node (lf 1630279) (lf 7379481348182792060968) (lf 1630279) (lf 1630279)) (node (lf 17114587295) (lf 9371927891819419615318) (lf 17114587295) (lf 17114587295))) (node (node (lf 774704907479523460) (lf 3424585) (lf 693631313932140556) (lf 774704907479523460)) (node (lf 12819226791) (lf 9297933715856727310360) (lf 8560172046994641551398) (lf 12819226791)) (node (lf 119860459299010) (lf 9371729710346070769708) (lf 119860459299010) (lf 119860459299010)) (node (lf 199019792785482) (lf 891801246435426318) (lf 199019792785482) (lf 199019792785482))) (node (node (lf 118207768879239) (lf 3309943) (lf 8559982882616152113166) (lf 118207768879239)) (node (lf 3825655833) (lf 6641539521041959993372) (lf 3825655833) (lf 3825655833)) (node (lf 14027399313) (lf 7896026217641687826484) (lf 14027399313) (lf 14027399313)) (node (lf 140204310192311) (lf 1044923634571608090) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 990895282853224602) (lf 954870334661230632) (lf 137449960325156) (lf 990895282853224602)) (node (lf 8523341871) (lf 9371927859933582409756) (lf 8523341871) (lf 8523341871)) (node (lf 16711884953) (lf 7822320309438543102010) (lf 16711884953) (lf 16711884953)) (node (lf 140204578889951) (lf 1157562556476244038) (lf 140204578889951) (lf 140204578889951)))) (node (node (node (lf 1188989886728896521) (lf 3260711) (lf 7453376393276635529224) (lf 1188989886728896521)) (node (lf 128104447402121) (lf 9371900831738748370960) (lf 7453367395972985421850) (lf 128104447402121)) (node (lf 48933166964805) (lf 7822239234749645635624) (lf 48933166964805) (lf 48933166964805)) (node (lf 1826977) (lf 141303753916449) (lf 1826977) (lf 1826977))) (node (node (lf 9961448981879765196810) (lf 3162451) (lf 9076545758776975998988) (lf 9961448981879765196810)) (node (lf 3288670225) (lf 7600869289869380583448) (lf 9224416963235979001894) (lf 3288670225)) (node (lf 121509793849485) (lf 7822320301741961707564) (lf 121509793849485) (lf 121509793849485)) (node (lf 17114652879) (lf 17248321572) (lf 17114652879) (lf 17114652879))) (node (node (lf 101715094462601) (lf 3416479) (lf 9076545759876487626766) (lf 101715094462601)) (node (lf 16711622825) (lf 7527046286976412385308) (lf 16711622825) (lf 16711622825)) (node (lf 120960776315076) (lf 7600977391653600460852) (lf 120960776315076) (lf 120960776315076)) (node (lf 136905775325369) (lf 1157560355171254308) (lf 136905775325369) (lf 136905775325369))) (node (node (lf 105014031999119) (lf 954873077803057219) (lf 127556637229126) (lf 105014031999119)) (node (lf 516129) (lf 7527055295275178770462) (lf 516129) (lf 516129)) (node (lf 138003407790235) (lf 9298113878533520130106) (lf 138003407790235) (lf 138003407790235)) (node (lf 2105593) (lf 1157562558757945448) (lf 2105593) (lf 2105593)))) (node (node (node (lf 110512261243017) (lf 3195187) (lf 6051171644292049518604) (lf 110512261243017)) (node (lf 1425580) (lf 9297861658262689251352) (lf 9224416956638909235226) (lf 1425580)) (node (lf 128107668906183) (lf 8043681228427855724584) (lf 128107668906183) (lf 128107668906183)) (node (lf 1908967) (lf 909815644542287880) (lf 1908967) (lf 1908967))) (node (node (lf 44533509398543) (lf 3539291) (lf 9224281840953506480140) (lf 44533509398543)) (node (lf 20535787572) (lf 7822257240352062128152) (lf 9224480030123436720196) (lf 20535787572)) (node (lf 14027448523) (lf 7527082325669036064814) (lf 14027448523) (lf 14027448523)) (node (lf 16175145137) (lf 17248878696) (lf 16175145137) (lf 16175145137))) (node (node (lf 50029859659787) (lf 900827137522073616) (lf 9224281842053018107918) (lf 50029859659787)) (node (lf 138001528610971) (lf 7379517370382741323804) (lf 138001528610971) (lf 138001528610971)) (node (lf 119311441649815) (lf 9371909858729212428340) (lf 119311441649815) (lf 119311441649815)) (node (lf 13946306041455445885018) (lf 1125991174495322145) (lf 13946306041455445885018) (lf 13946306041455445885018))) (node (node (lf 1351717) (lf 5829855753602429288464) (lf 693636811490279446) (lf 1351717)) (node (lf 1548473) (lf 7379535385880762466334) (lf 1548473) (lf 1548473)) (node (lf 6241755165) (lf 9371864833728054919240) (lf 6241755165) (lf 6241755165)) (node (lf 3482023) (lf 6124958618387998687240) (lf 3482023) (lf 3482023))))) (node (node (node (node (lf 1204359) (lf 3375385) (lf 7305586267904576503816) (lf 1204359)) (node (lf 127005875314855) (lf 7822131135164449013776) (lf 7453376400973216923670) (lf 127005875314855)) (node (lf 1459208065542299714) (lf 8855419026968287068190) (lf 1459208065542299714) (lf 1459208065542299714)) (node (lf 8523604047) (lf 9372081008709192351820) (lf 8523604047) (lf 8523604047))) (node (node (lf 42334217805837) (lf 3178821) (lf 6051207673089068548108) (lf 42334217805837)) (node (lf 103915460010125) (lf 7600815246673852039192) (lf 8560199067492894195748) (lf 103915460010125)) (node (lf 58829040082955) (lf 9298140890235679752232) (lf 58829040082955) (lf 58829040082955)) (node (lf 136905372803303) (lf 141296640081932) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 30238650343447) (lf 3457387) (lf 7231799294908138962958) (lf 30238650343447)) (node (lf 135802102669479) (lf 9298113859841822457880) (lf 135802102669479) (lf 135802102669479)) (node (lf 5436448785) (lf 9371900848231422787630) (lf 5436448785) (lf 5436448785)) (node (lf 66528440148023) (lf 1157560354231730198) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 1286173) (lf 981891931620196380) (lf 111061009776666) (lf 1286173)) (node (lf 16980091061) (lf 7896125283639350624284) (lf 16980091061) (lf 16980091061)) (node (lf 8120901705) (lf 9298113876334496874550) (lf 8120901705) (lf 8120901705)) (node (lf 14020102025499227422780) (lf 909835987185123398) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 11208351879) (lf 3408159) (lf 7231871349203642138632) (lf 11208351879)) (node (lf 57727112224777) (lf 8043600150440423374864) (lf 7453223280784909303834) (lf 57727112224777)) (node (lf 1468220762355195970) (lf 7895990182247599030312) (lf 1468220762355195970) (lf 1468220762355195970)) (node (lf 761945) (lf 9150666044325327929434) (lf 761945) (lf 761945))) (node (node (lf 918828892453707908) (lf 3162443) (lf 7231862344203410636812) (lf 918828892453707908)) (node (lf 1564847) (lf 6862972505321892069400) (lf 891803991187963942) (lf 1564847)) (node (lf 44535388872717) (lf 7600869300864496861228) (lf 44535388872717) (lf 44535388872717)) (node (lf 16980222125) (lf 88520216166414) (lf 16980222125) (lf 16980222125))) (node (node (lf 118209782210711) (lf 3424633) (lf 7231862345302922264590) (lf 118209782210711)) (node (lf 8120639541) (lf 7600770212876601507868) (lf 8120639541) (lf 8120639541)) (node (lf 1522263958689046594) (lf 7527109350565335220276) (lf 1522263958689046594) (lf 1522263958689046594)) (node (lf 9372063017957968232630) (lf 1157562553523453978) (lf 9372063017957968232630) (lf 9372063017957968232630))) (node (node (lf 17044242358287) (lf 954870334929666092) (lf 11140743206) (lf 17044242358287)) (node (lf 12819325087) (lf 6715371534432717832222) (lf 12819325087) (lf 12819325087)) (node (lf 67626206978075) (lf 9298059835337991585850) (lf 67626206978075) (lf 67626206978075)) (node (lf 140204578693311) (lf 1107996569813041226) (lf 140204578693311) (lf 140204578693311)))) (node (node (node (lf 110510650499207) (lf 3457321) (lf 909801897023062024) (lf 110510650499207)) (node (lf 128104447385737) (lf 6198808653873847435288) (lf 9224254827052323602458) (lf 128104447385737)) (node (lf 57729259986953) (lf 9371765736944066543656) (lf 57729259986953) (lf 57729259986953)) (node (lf 1810593) (lf 725164211529007112) (lf 1810593) (lf 1810593))) (node (node (lf 96217938927759) (lf 3293523) (lf 882782498282045452) (lf 96217938927759)) (node (lf 11879702697) (lf 9297969744653746339864) (lf 8560181070686570725444) (lf 11879702697)) (node (lf 14832738501) (lf 7822338316140471222316) (lf 14832738501) (lf 14832738501)) (node (lf 139654084739278) (lf 13154394180) (lf 139654084739278) (lf 139654084739278))) (node (node (lf 828750302635278472) (lf 3539325) (lf 882783597793673230) (lf 828750302635278472)) (node (lf 4094124059) (lf 7379481341585722294300) (lf 4094124059) (lf 4094124059)) (node (lf 65427317907539) (lf 9298077846437966217268) (lf 65427317907539) (lf 65427317907539)) (node (lf 9445854497302006923448) (lf 882796797234806822) (lf 9445854497302006923448) (lf 9445854497302006923448))) (node (node (lf 8191210140627843104918) (lf 1135017070347386952) (lf 127556905664586) (lf 8191210140627843104918)) (node (lf 499745) (lf 6715425577628246376478) (lf 499745) (lf 499745)) (node (lf 9224371956933029609626) (lf 9371909862027747311674) (lf 9224371956933029609626) (lf 9224371956933029609626)) (node (lf 3195139) (lf 76974940848136) (lf 3195139) (lf 3195139)))) (node (node (node (lf 7379454317793297612932) (lf 3391797) (lf 7453124193896525578252) (lf 7379454317793297612932)) (node (lf 26941055082509) (lf 6420178589958019465240) (lf 7453232293481722200100) (lf 26941055082509)) (node (lf 128107668906181) (lf 7822338313941447966760) (lf 128107668906181) (lf 128107668906181)) (node (lf 2023655) (lf 1044923633363648520) (lf 2023655) (lf 2023655))) (node (node (lf 82209907429036952849072140) (lf 3440993) (lf 9076842996352382992396) (lf 82209907429036952849072140)) (node (lf 4094074917) (lf 7822320290746845429784) (lf 9224281872839343685702) (lf 4094074917)) (node (lf 122609439695047) (lf 8043591159733843034158) (lf 122609439695047) (lf 122609439695047)) (node (lf 16980582643) (lf 16778535034) (lf 16980582643) (lf 16980582643))) (node (node (lf 10404369013426366930954) (lf 878288798956634136) (lf 9076842997451894620174) (lf 10404369013426366930954)) (node (lf 4094124085) (lf 9297978754052024352796) (lf 4094124085) (lf 4094124085)) (node (lf 135804653068439) (lf 7822257256844736544822) (lf 135804653068439) (lf 135804653068439)) (node (lf 13946306040904549089338) (lf 891820489163980868) (lf 13946306040904549089338) (lf 13946306040904549089338))) (node (node (lf 160532187676709) (lf 7379382255796850196496) (lf 7305649325995941199894) (lf 160532187676709)) (node (lf 1515697) (lf 8043618172535514284062) (lf 1515697) (lf 1515697)) (node (lf 16980353243) (lf 8043735289215570313288) (lf 16980353243) (lf 16980353243)) (node (lf 3211529) (lf 639585919380340744) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 9463472261) (lf 3522841) (lf 693629114908885000) (lf 9463472261)) (node (lf 1035923583082487942) (lf 6862945479326081286160) (lf 9224263832052555104278) (lf 1035923583082487942)) (node (lf 112713432342661) (lf 9372026940224896368670) (lf 112713432342661) (lf 112713432342661)) (node (lf 14967070927) (lf 9372081009808703979598) (lf 14967070927) (lf 14967070927))) (node (node (lf 95117487743109) (lf 3293509) (lf 675616915422625804) (lf 95117487743109)) (node (lf 1433647) (lf 6420241640352802766872) (lf 1107975676206137380) (lf 1433647)) (node (lf 58829979607051) (lf 9298275998224501112872) (lf 58829979607051) (lf 58829979607051)) (node (lf 132506789159081) (lf 1125988426924900364) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1252047977422454807) (lf 3441009) (lf 8559964868217642598414) (lf 1252047977422454807)) (node (lf 855785096552431766) (lf 9371909843336049639448) (lf 855785096552431766) (lf 855785096552431766)) (node (lf 14027448525) (lf 9371909855430677545006) (lf 14027448525) (lf 14027448525)) (node (lf 1684415537855774774) (lf 1157516374034399258) (lf 1684415537855774774) (lf 1684415537855774774))) (node (node (lf 10478164982626875817996) (lf 900827138461597726) (lf 137449289236506) (lf 10478164982626875817996)) (node (lf 4228341815) (lf 7896161312436369653788) (lf 4228341815) (lf 4228341815)) (node (lf 14564384969) (lf 9150548930943806783542) (lf 14564384969) (lf 14564384969)) (node (lf 16980599005) (lf 141300532396102) (lf 16980599005) (lf 16980599005)))) (node (node (node (lf 13356032135) (lf 3178789) (lf 8560036922513145774088) (lf 13356032135)) (node (lf 97318121824421) (lf 7896107262643771342864) (lf 9224110711864247484442) (lf 97318121824421)) (node (lf 127007486173319) (lf 9371729708147047514152) (lf 127007486173319) (lf 127007486173319)) (node (lf 1056857) (lf 9372063002007264231514) (lf 1056857) (lf 1056857))) (node (node (lf 43431850270731) (lf 3342667) (lf 8560027917512914272268) (lf 43431850270731)) (node (lf 11745419407) (lf 7822203197156533583896) (lf 909818389697478694) (lf 11745419407)) (node (lf 12249052440094493409292) (lf 9297969755648862617644) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 138554572898476) (lf 1157552657113350158) (lf 138554572898476) (lf 138554572898476))) (node (node (lf 7896026202252887867526) (lf 3539321) (lf 8560027918612425900046) (lf 7896026202252887867526)) (node (lf 12416639157) (lf 8855148809891132719132) (lf 12416639157) (lf 12416639157)) (node (lf 48933972369477) (lf 9297996781644673400884) (lf 48933972369477) (lf 48933972369477)) (node (lf 2039929) (lf 882795691481792545) (lf 2039929) (lf 2039929))) (node (node (lf 34636696838159) (lf 900827139937992756) (lf 108864805060676) (lf 34636696838159)) (node (lf 17114325175) (lf 7895963155152276619294) (lf 17114325175) (lf 17114325175)) (node (lf 67626072694811) (lf 9298077849736501100602) (lf 67626072694811) (lf 67626072694811)) (node (lf 9445881521099733975230) (lf 141302814277714) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 84122371432581) (lf 3457325) (lf 1044909887320637448) (lf 84122371432581)) (node (lf 8560118009301034123428) (lf 6862891440528599253016) (lf 9076689881661633511450) (lf 8560118009301034123428)) (node (lf 99135164195684672269221896) (lf 8855274917277769089064) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 2105553) (lf 747686057956655112) (lf 2105553) (lf 2105553))) (node (node (lf 783713206245908614) (lf 3490133) (lf 7453376395475658784780) (lf 783713206245908614)) (node (lf 11879686289) (lf 7600878297068635340824) (lf 8560199085085080240196) (lf 11879686289)) (node (lf 1695823) (lf 7896161321232462676012) (lf 1695823) (lf 1695823)) (node (lf 139653413453998) (lf 17248600134) (lf 139653413453998) (lf 139653413453998))) (node (node (lf 972878685320454280) (lf 3441023) (lf 7453376396575170412558) (lf 972878685320454280)) (node (lf 67624193450011) (lf 7527082315773431414812) (lf 67624193450011) (lf 67624193450011)) (node (lf 65426781003799) (lf 9298086853637220974644) (lf 65426781003799) (lf 65426781003799)) (node (lf 69827377979451) (lf 909818394999078950) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 270367) (lf 1135023667417153620) (lf 16509747282) (lf 270367)) (node (lf 401441) (lf 7896017198347805163550) (lf 401441) (lf 401441)) (node (lf 6241869909) (lf 9371927876426256826426) (lf 6241869909) (lf 6241869909)) (node (lf 3260675) (lf 7305541231908302716936) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1812045835) (lf 3359035) (lf 9224011624975863758860) (lf 1812045835)) (node (lf 11879686309) (lf 7526983234382605828120) (lf 7305793448880598712356) (lf 11879686309)) (node (lf 8560262142083443769540) (lf 7822347321140702724136) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 725157614727577612) (lf 16577781927) (lf 16577781927))) (node (node (lf 97316511015053) (lf 3539297) (lf 90169483231246) (lf 97316511015053)) (node (lf 103366442524836) (lf 9371846792941266337816) (lf 9076843028238220197958) (lf 103366442524836)) (node (lf 122609439694991) (lf 7822257252446690033710) (lf 122609439694991) (lf 122609439694991)) (node (lf 16980582613) (lf 747686058896179222) (lf 16980582613) (lf 16980582613))) (node (node (lf 120407194837147) (lf 963877532842246168) (lf 91269531746326) (lf 120407194837147)) (node (lf 4094074925) (lf 7822257242551085383708) (lf 4094074925) (lf 4094074925)) (node (lf 1108007568621101206) (lf 9297996782744185028662) (lf 1108007568621101206) (lf 1108007568621101206)) (node (lf 139105067032763) (lf 107757643005985) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 94569275629700) (lf 8855121781696298680336) (lf 7231871356900223533078) (lf 94569275629700)) (node (lf 2105521) (lf 9371783745845017919518) (lf 2105521) (lf 2105521)) (node (lf 14832803997) (lf 9150548940839411433544) (lf 14832803997) (lf 14832803997)) (node (lf 3244301) (lf 82472499068936) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 13221601413) (lf 3293467) (lf 6125057697579801018376) (lf 13221601413)) (node (lf 26940786663461) (lf 9297933711458680799248) (lf 9224281846451064619030) (lf 26940786663461)) (node (lf 7822338331541218279556) (lf 7600833269868454576168) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 17114587351) (lf 9298140914424935563348) (lf 17114587351) (lf 17114587351))) (node (node (lf 112711552868493) (lf 3227975) (lf 6125012663782550487052) (lf 112711552868493)) (node (lf 11879702695) (lf 7527046284777389129752) (lf 9224480012531250675748) (lf 11879702695)) (node (lf 99740291233317385788735498) (lf 7379481350381815316524) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 1080992019110232232) (lf 738678859104550926) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 100615582834835) (lf 3539313) (lf 6125012664882062114830) (lf 100615582834835)) (node (lf 9076653869361651826838) (lf 9372080980121890029592) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027432137) (lf 7379517383576880857140) (lf 14027432137) (lf 14027432137)) (node (lf 140204444672215) (lf 1157533966220705818) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 103914386186381) (lf 819747495654899752) (lf 111061680865316) (lf 103914386186381)) (node (lf 4228309039) (lf 9298122869240100470812) (lf 4228309039) (lf 4228309039)) (node (lf 16711885013) (lf 9372026953419035902006) (lf 16711885013) (lf 16711885013)) (node (lf 115457138711704186634616894) (lf 1107994370789785670) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 40133852274697) (lf 3326245) (lf 882780299258789896) (lf 40133852274697)) (node (lf 97318121824393) (lf 8043708236831480463376) (lf 8560036932408750424090) (lf 97318121824393)) (node (lf 8486466154191170060422) (lf 7822230227550390878248) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 1827037) (lf 9372081028500401651824) (lf 1827037) (lf 1827037))) (node (node (lf 25840603750411) (lf 3490125) (lf 7305658327697637818380) (lf 25840603750411)) (node (lf 3288719377) (lf 9371729699350954491928) (lf 1044926379995054118) (lf 3288719377)) (node (lf 121509793849541) (lf 8043618180232095678508) (lf 121509793849541) (lf 121509793849541)) (node (lf 16175128751) (lf 1157562552718147598) (lf 16175128751) (lf 16175128751))) (node (node (lf 31337759301641) (lf 3277179) (lf 7305658328797149446158) (lf 31337759301641)) (node (lf 12416622761) (lf 7379454319987958022172) (lf 12416622761) (lf 12416622761)) (node (lf 1531274456747122770) (lf 7896107282434980642868) (lf 1531274456747122770) (lf 1531274456747122770)) (node (lf 16712130793) (lf 90170758676516) (lf 16712130793) (lf 16712130793))) (node (node (lf 87421577519247) (lf 918841538581725238) (lf 135253084520516) (lf 87421577519247)) (node (lf 9371806279240076607646) (lf 7822194193255813709854) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 121510733373595) (lf 9298086856935755857978) (lf 121510733373595) (lf 121510733373595)) (node (lf 1056889) (lf 137449758998610) (lf 1056889) (lf 1056889)))) (node (node (node (lf 110512261111941) (lf 3457327) (lf 9224416946743304585224) (lf 110512261111941)) (node (lf 8560118009301034107016) (lf 7822122132363240767512) (lf 1044919782925287450) (lf 8560118009301034107016)) (node (lf 119310502125765) (lf 7527172394363048755240) (lf 119310502125765) (lf 119310502125765)) (node (lf 1990887) (lf 882780302412906504) (lf 1990887) (lf 1990887))) (node (node (lf 927837191354310790) (lf 3539287) (lf 9224263826554996965388) (lf 927837191354310790)) (node (lf 16174686353) (lf 9297978751853001097240) (lf 1107993268392181828) (lf 16174686353)) (node (lf 12322848423588720623686) (lf 9298122878036193493036) (lf 12322848423588720623686) (lf 12322848423588720623686)) (node (lf 13577380161131920359472) (lf 2105426) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 50029859676187) (lf 878285499884830736) (lf 9224263827654508593166) (lf 50029859676187)) (node (lf 16845873339) (lf 8043591149838238384156) (lf 16845873339) (lf 16845873339)) (node (lf 103366625961301253300994070) (lf 9298113875234985246772) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 69827243630683) (lf 1044926383820439590) (lf 69827243630683) (lf 69827243630683))) (node (node (lf 1319071) (lf 1144034165206794330) (lf 137455463252086) (lf 1319071)) (node (lf 1564857) (lf 7896026205547059920926) (lf 1564857) (lf 1564857)) (node (lf 6241820749) (lf 9372062984415078187066) (lf 6241820749) (lf 6241820749)) (node (lf 3326211) (lf 9224002615577585745928) (lf 3326211) (lf 3326211)))) (node (node (node (lf 5033385995) (lf 3350935) (lf 91268860657676) (lf 5033385995)) (node (lf 11611185293) (lf 8043492068447412797464) (lf 9076680879959936892964) (lf 11611185293)) (node (lf 8560262142083443769480) (lf 7896161319033439420456) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642281) (lf 1157515273583230988) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 6493974569610265067656) (lf 3260771) (lf 111060204470286) (lf 6493974569610265067656)) (node (lf 4228309031) (lf 9298077831044803428376) (lf 1107996566927065162) (lf 4228309031)) (node (lf 13893165199) (lf 7822320302841473335342) (lf 13893165199) (lf 13893165199)) (node (lf 138555110080724) (lf 88520753037334) (lf 138555110080724) (lf 138555110080724))) (node (node (lf 102815008776339) (lf 878294296783290396) (lf 10067001366) (lf 102815008776339)) (node (lf 8389107757) (lf 9297996768450533867548) (lf 8389107757) (lf 8389107757)) (node (lf 1777753) (lf 9150485880549023481910) (lf 1777753) (lf 1777753)) (node (lf 138005018534075) (lf 1044942872669356065) (lf 138005018534075) (lf 138005018534075))) (node (node (lf 30239724216359) (lf 6862891436130552741904) (lf 9076545764274534137878) (lf 30239724216359)) (node (lf 581699) (lf 7600977379558972555294) (lf 581699) (lf 581699)) (node (lf 1826911) (lf 9371927884122838220872) (lf 1826911) (lf 1826911)) (node (lf 3440913) (lf 107761266884616) (lf 3440913) (lf 3440913)))))) (node (node (node (node (node (lf 1106053) (lf 3277079) (lf 135249057988616) (lf 1106053)) (node (lf 100617059377319) (lf 6862900443329807499280) (lf 8560172038198548529174) (lf 100617059377319)) (node (lf 1663171) (lf 9298113863140357341214) (lf 1663171) (lf 1663171)) (node (lf 6376054863) (lf 9298113888429124780108) (lf 6376054863) (lf 6376054863))) (node (node (lf 24740957921293) (lf 3506497) (lf 127552744914956) (lf 24740957921293)) (node (lf 97318390243469) (lf 6715371531134182948888) (lf 9076689887159191650340) (lf 97318390243469)) (node (lf 43435877294091) (lf 9371909852132142661672) (lf 43435877294091) (lf 43435877294091)) (node (lf 1621357445551554600) (lf 909815644810723340) (lf 1621357445551554600) (lf 1621357445551554600))) (node (node (lf 10403111059) (lf 3309929) (lf 5682272792713718054926) (lf 10403111059)) (node (lf 65424633159703) (lf 9371873814539030609944) (lf 1108013059601662034) (lf 65424633159703)) (node (lf 5436465169) (lf 7896161322331974303790) (lf 5436465169) (lf 5436465169)) (node (lf 2023543) (lf 1157552657650221078) (lf 2023543) (lf 2023543))) (node (node (lf 981886983952629915) (lf 954870333855924252) (lf 91269800181786) (lf 981886983952629915)) (node (lf 16980091067) (lf 9298059818845317169180) (lf 16980091067) (lf 16980091067)) (node (lf 5973385289) (lf 7896134305132256542774) (lf 5973385289) (lf 5973385289)) (node (lf 1144052310303523002) (lf 1157560357318737988) (lf 1144052310303523002) (lf 1144052310303523002)))) (node (node (node (lf 11208302727) (lf 3490077) (lf 8560027915313891016712) (lf 11208302727)) (node (lf 57728185999399) (lf 8043591143241168617488) (lf 6125057707475405668378) (lf 57728185999399)) (node (lf 47834058006599) (lf 7527055300772736909352) (lf 47834058006599) (lf 47834058006599)) (node (lf 778333) (lf 9150666042126304673878) (lf 778333) (lf 778333))) (node (node (lf 918820095555379332) (lf 3457353) (lf 8559982881516640485388) (lf 918820095555379332)) (node (lf 11745419407) (lf 9371720692151699734552) (lf 9076680881059448520742) (lf 11745419407)) (node (lf 119860593516738) (lf 6862999537914772619308) (lf 119860593516738) (lf 119860593516738)) (node (lf 16980517069) (lf 1157533965415399438) (lf 16980517069) (lf 16980517069))) (node (node (lf 118209782161559) (lf 3342711) (lf 9076491716680959082510) (lf 118209782161559)) (node (lf 8120639543) (lf 6862900449926877265948) (lf 8120639543) (lf 8120639543)) (node (lf 16174948497) (lf 9297978767246163886132) (lf 16174948497) (lf 16174948497)) (node (lf 135805189939383) (lf 1157552657918656538) (lf 135805189939383) (lf 135805189939383))) (node (node (lf 8117414157133615939724) (lf 981891932425502760) (lf 107763280150566) (lf 8117414157133615939724)) (node (lf 8523341855) (lf 9372026939125384740892) (lf 8523341855) (lf 8523341855)) (node (lf 9150562459341049888920) (lf 8043681238323460374586) (lf 9150562459341049888920) (lf 9150562459341049888920)) (node (lf 140204578889919) (lf 111061479604298) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 1188989886728962057) (lf 3309863) (lf 891787498513547272) (lf 1188989886728962057)) (node (lf 97318121808009) (lf 9372026932528314974224) (lf 882790194863439898) (lf 97318121808009)) (node (lf 57729259987013) (lf 7896026211044618059816) (lf 57729259987013) (lf 57729259987013)) (node (lf 1810649) (lf 725157614459142152) (lf 1810649) (lf 1810649))) (node (node (lf 9961593105863934074890) (lf 3195219) (lf 9224119711366920847372) (lf 9961593105863934074890)) (node (lf 7583703081) (lf 7822230218754297856024) (lf 9224480013630762303526) (lf 7583703081)) (node (lf 13758980237) (lf 9298059827641410191404) (lf 13758980237) (lf 13758980237)) (node (lf 17114652847) (lf 11141390374) (lf 17114652847) (lf 17114652847))) (node (node (lf 119307280507017) (lf 3441021) (lf 9224119712466432475150) (lf 119307280507017)) (node (lf 16711622809) (lf 7822194192156302082076) (lf 16711622809) (lf 16711622809)) (node (lf 1761367) (lf 7822338320538517733428) (lf 1761367) (lf 1761367)) (node (lf 16712016089) (lf 1125990074983677985) (lf 16712016089) (lf 16712016089))) (node (node (lf 122606218043535) (lf 954873085252239432) (lf 135253218738246) (lf 122606218043535)) (node (lf 1056831) (lf 7822203200455068467230) (lf 1056831) (lf 1056831)) (node (lf 1126021967399051466) (lf 9371900854828492554298) (lf 1126021967399051466) (lf 1126021967399051466)) (node (lf 2105585) (lf 1126035157578367094) (lf 2105585) (lf 2105585)))) (node (node (node (lf 6198790635083801870468) (lf 3277107) (lf 6124958620587021942796) (lf 6198790635083801870468)) (node (lf 1523884) (lf 9371648634557661675544) (lf 9224480007033692536858) (lf 1523884)) (node (lf 119310502125705) (lf 9298059825442386935848) (lf 119310502125705) (lf 119310502125705)) (node (lf 16577798375) (lf 88519813513224) (lf 16577798375) (lf 16577798375))) (node (node (lf 26939175837705) (lf 3318163) (lf 1044912086343893004) (lf 26939175837705)) (node (lf 20535787574) (lf 8043618169236979400728) (lf 909835981883523142) (lf 20535787574)) (node (lf 114912858300559) (lf 7600869301964008489006) (lf 114912858300559) (lf 114912858300559)) (node (lf 2023667) (lf 16510099574) (lf 2023667) (lf 2023667))) (node (node (lf 50031738740763) (lf 918841536031588368) (lf 1044913185855520782) (lf 50031738740763)) (node (lf 16845856923) (lf 7527091322972686172188) (lf 16845856923) (lf 16845856923)) (node (lf 135804250415255) (lf 9298140896832749518900) (lf 135804250415255) (lf 135804250415255)) (node (lf 13946306041455445884986) (lf 1125991177113255974) (lf 13946306041455445884986) (lf 13946306041455445884986))) (node (node (lf 29140078370853) (lf 6198790635077291409424) (lf 8559982887014198624278) (lf 29140078370853)) (node (lf 1548465) (lf 7527109338470707314718) (lf 1548465) (lf 1548465)) (node (lf 8389369885) (lf 9298086864632337252424) (lf 8389369885) (lf 8389369885)) (node (lf 3514795) (lf 7231763262812585050120) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597575) (lf 3408153) (lf 675614716399370248) (lf 1597575)) (node (lf 127005875364007) (lf 7895918111459421437968) (lf 891795195094941718) (lf 127005875364007)) (node (lf 1459212463588810818) (lf 9150566932148176764958) (lf 1459212463588810818) (lf 1459212463588810818)) (node (lf 6375989279) (lf 7896161339924160348238) (lf 6375989279) (lf 6375989279))) (node (node (lf 9887652997286160605194) (lf 3195205) (lf 6124994649384040972300) (lf 9887652997286160605194)) (node (lf 12684992677) (lf 7822176175558769311768) (lf 9076707901557701165092) (lf 12684992677)) (node (lf 58829979639883) (lf 9371927866530652176424) (lf 58829979639883) (lf 58829979639883)) (node (lf 128108608430249) (lf 1044923633632083980) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 47830836387863) (lf 3506539) (lf 7305586271203111387150) (lf 47830836387863)) (node (lf 135802102669463) (lf 9371900836136794882072) (lf 135802102669463) (lf 135802102669463)) (node (lf 7583965257) (lf 8855401021365870575662) (lf 7583965257) (lf 7583965257)) (node (lf 69826975031351) (lf 1157562553255018518) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 33537051025421) (lf 1135014318951071772) (lf 10335436826) (lf 33537051025421)) (node (lf 12684992669) (lf 8043699236229295472668) (lf 12684992669) (lf 12684992669)) (node (lf 5973286937) (lf 9371900852629469298742) (lf 5973286937) (lf 5973286937)) (node (lf 14020102025499227422780) (lf 1157536168196784198) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 13355835527) (lf 3440927) (lf 7305658325498614562824) (lf 13355835527)) (node (lf 89462576903014139050622984) (lf 8043618164838932889616) (lf 738675006787321882) (lf 89462576903014139050622984)) (node (lf 1468220762757849154) (lf 8043564134837543878696) (lf 1468220762757849154) (lf 1468220762757849154)) (node (lf 761937) (lf 9298239996915272777818) (lf 761937) (lf 761937))) (node (node (lf 1171471) (lf 3195211) (lf 7305649320498383061004) (lf 1171471)) (node (lf 1433743) (lf 7379481339386699038744) (lf 8560181054193896308774) (lf 1433743)) (node (lf 12249052440094493458500) (lf 7822230229749414133804) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 16913400012) (lf 78073983287310) (lf 16913400012) (lf 16913400012))) (node (node (lf 6715326495144419672198) (lf 3449251) (lf 7305649321597894688782) (lf 6715326495144419672198)) (node (lf 3825541145) (lf 7822131141761518780444) (lf 3825541145) (lf 3825541145)) (node (lf 1522266157712302146) (lf 7822257255745224917044) (lf 1522266157712302146) (lf 1522266157712302146)) (node (lf 9150697582724241866934) (lf 747687700647411745) (lf 9150697582724241866934) (lf 9150697582724241866934))) (node (node (lf 52228882915351) (lf 981891932693938220) (lf 127554489745446) (lf 52228882915351)) (node (lf 17114325179) (lf 6862945487022662680606) (lf 17114325179) (lf 17114325179)) (node (lf 52232909905947) (lf 9371846811632964010042) (lf 52232909905947) (lf 52232909905947)) (node (lf 17114783967) (lf 1157560357721391178) (lf 17114783967) (lf 17114783967)))) (node (node (node (lf 92919001325703) (lf 3375405) (lf 8560199052099731406856) (lf 92919001325703)) (node (lf 128104984289417) (lf 6346382606463792283672) (lf 7453376403172240179226) (lf 128104984289417)) (node (lf 57729796874309) (lf 7379535391378320605224) (lf 57729796874309) (lf 57729796874309)) (node (lf 1777873) (lf 738665108095639560) (lf 1777873) (lf 1777873))) (node (node (lf 113810124972175) (lf 3342675) (lf 8560172032700990390284) (lf 113810124972175)) (node (lf 11879702673) (lf 9371756720948718764056) (lf 9076689904751377694788) (lf 11879702673)) (node (lf 13758931085) (lf 8043699245025388494892) (lf 13758931085) (lf 13758931085)) (node (lf 139654084739246) (lf 13288128545) (lf 139654084739246) (lf 139654084739246))) (node (node (lf 972865490711134344) (lf 3359103) (lf 8560172033800502018062) (lf 972865490711134344)) (node (lf 8254890043) (lf 6715425576528734748700) (lf 8254890043) (lf 8254890043)) (node (lf 52232641470487) (lf 9371864822732938641460) (lf 52232641470487) (lf 52232641470487)) (node (lf 2056315) (lf 1157532867514368038) (lf 2056315) (lf 2056315))) (node (node (lf 8191210140627843104910) (lf 954875284275494988) (lf 135253487173706) (lf 8191210140627843104910)) (node (lf 466993) (lf 6862999530218191224862) (lf 466993) (lf 466993)) (node (lf 1126020867820175514) (lf 8855419042361449857082) (lf 1126020867820175514) (lf 1126020867820175514)) (node (lf 3219847) (lf 5534653800828964536328) (lf 3219847) (lf 3219847)))) (node (node (node (lf 7379454317793767399558) (lf 3424565) (lf 639588118403596300) (lf 7379454317793767399558)) (node (lf 1351112876781576228) (lf 6641539518842936737816) (lf 747687703600218148) (lf 1351112876781576228)) (node (lf 128106595131529) (lf 7896125290236420390952) (lf 128106595131529) (lf 128106595131529)) (node (lf 1892551) (lf 1157552656710696968) (lf 1892551) (lf 1892551))) (node (node (lf 82209907429036952849072136) (lf 3473761) (lf 9224479999337111142412) (lf 82209907429036952849072136)) (node (lf 1387141674337476644) (lf 7896107267041817853976) (lf 1044943972181098566) (lf 1387141674337476644)) (node (lf 13893198023) (lf 9371756733043346669614) (lf 13893198023) (lf 13893198023)) (node (lf 16712098005) (lf 17249026170) (lf 16712098005) (lf 16712098005))) (node (node (lf 10404369013426501148682) (lf 878294296514854936) (lf 9224416950041839468558) (lf 10404369013426501148682)) (node (lf 4094124077) (lf 9371765730346996776988) (lf 4094124077) (lf 4094124077)) (node (lf 135804116066455) (lf 7896044233139708969014) (lf 135804116066455) (lf 135804116066455)) (node (lf 140204713140467) (lf 891820487016497220) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 99517413531813) (lf 7526956208386795044880) (lf 7453223278585886048278) (lf 99517413531813)) (node (lf 1515681) (lf 8855274911780210950174) (lf 1515681) (lf 1515681)) (node (lf 14832853149) (lf 9298113886230101524552) (lf 14832853149) (lf 14832853149)) (node (lf 3293449) (lf 8559928836122088685576) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 11074084997) (lf 3195163) (lf 8559982879317617229832) (lf 11074084997)) (node (lf 1035927981128999046) (lf 7379454313390888255504) (lf 909809593604456470) (lf 1035927981128999046)) (node (lf 117111478853765) (lf 9372080983420424912926) (lf 117111478853765) (lf 117111478853765)) (node (lf 17114587355) (lf 8043744303011894837332) (lf 17114587355) (lf 17114587355))) (node (node (lf 112709673787525) (lf 3342661) (lf 8559964867118130970636) (lf 112709673787525)) (node (lf 1360121175547961382) (lf 6641602569237720039448) (lf 1125990074984054820) (lf 1360121175547961382)) (node (lf 99739700883462732043010058) (lf 9372062974519473537064) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 136904835670185) (lf 10805690382) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1252047979033067543) (lf 3457393) (lf 9076473702282449567758) (lf 1252047979033067543)) (node (lf 1107989974287311014) (lf 9298140881439586730008) (lf 1107989974287311014) (lf 1107989974287311014)) (node (lf 14027448521) (lf 9298140893534214635566) (lf 14027448521) (lf 14027448521)) (node (lf 140204444672243) (lf 882794047985975322) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 10478164998020239958042) (lf 963877533244899358) (lf 91270471270436) (lf 10478164998020239958042)) (node (lf 4228341807) (lf 8043735265026314502172) (lf 4228341807) (lf 4228341807)) (node (lf 16711885015) (lf 9298122883533751631926) (lf 16711885015) (lf 16711885015)) (node (lf 2072797) (lf 1044943972181000225) (lf 2072797) (lf 2072797)))) (node (node (node (lf 7305658333200028598407) (lf 3195173) (lf 9076545756577952743432) (lf 7305658333200028598407)) (node (lf 101716168335525) (lf 8043681215233716191248) (lf 7231871359099246788634) (lf 101716168335525)) (node (lf 8486466157489772093634) (lf 7379508369780556333096) (lf 8486466157489772093634) (lf 8486466157489772093634)) (node (lf 729121) (lf 9372081016405773746266) (lf 729121) (lf 729121))) (node (node (lf 25840603766799) (lf 3375437) (lf 9076536751577721241612) (lf 25840603766799)) (node (lf 12819226767) (lf 7895990173451506008088) (lf 8560199068592405823526) (lf 12819226767)) (node (lf 114912724082885) (lf 9371756731943835041836) (lf 114912724082885) (lf 114912724082885)) (node (lf 16913105068) (lf 1107974028549603342) (lf 16913105068) (lf 16913105068))) (node (node (lf 7896026205551489900678) (lf 3187075) (lf 9076536752677232869390) (lf 7896026205551489900678)) (node (lf 12416639145) (lf 9150296715071022415900) (lf 12416639145) (lf 12416639145)) (node (lf 51132995625029) (lf 7527172400960118521908) (lf 51132995625029) (lf 51132995625029)) (node (lf 13872528070710259417144) (lf 882795695575695396) (lf 13872528070710259417144) (lf 13872528070710259417144))) (node (node (lf 86441664369572614550798358) (lf 918841538447507508) (lf 111063828348996) (lf 86441664369572614550798358)) (node (lf 12819226783) (lf 8043537107742221467678) (lf 12819226783) (lf 12819226783)) (node (lf 67626072629275) (lf 7822347331036307374138) (lf 67626072629275) (lf 67626072629275)) (node (lf 2105473) (lf 135250735710290) (lf 2105473) (lf 2105473)))) (node (node (node (lf 110510650499205) (lf 3506477) (lf 1107960283043348488) (lf 110510650499205)) (node (lf 8560081976655523119240) (lf 7379400274593406222360) (lf 9224263834251578359834) (lf 8560081976655523119240)) (node (lf 99135754527527676485877768) (lf 9150422822457658785832) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1712289) (lf 1157516372826439688) (lf 1712289) (lf 1712289))) (node (node (lf 927828394321764486) (lf 3539285) (lf 891789697536802828) (lf 927828394321764486)) (node (lf 16174686381) (lf 7822239225953552613400) (lf 9076707919149887209540) (lf 16174686381)) (node (lf 43435743043599) (lf 8043735273822407524396) (lf 43435743043599) (lf 43435743043599)) (node (lf 1974385) (lf 13557309514) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 3473791) (lf 891790797048430606) (lf 1269787)) (node (lf 8254873627) (lf 7600869292068403839004) (lf 8254873627) (lf 8254873627)) (node (lf 65427317907527) (lf 9371873829932193398836) (lf 65427317907527) (lf 65427317907527)) (node (lf 68727732002907) (lf 91270270304294) (lf 68727732002907) (lf 68727732002907))) (node (node (lf 270365) (lf 981902379597906006) (lf 16778215506) (lf 270365)) (node (lf 1056817) (lf 8043591150937750011934) (lf 1056817) (lf 1056817)) (node (lf 6241869901) (lf 9150666026733141884986) (lf 6241869901) (lf 6241869901)) (node (lf 3285391) (lf 7453115184498247565320) (lf 3285391) (lf 3285391)))) (node (node (node (lf 5033271307) (lf 3391803) (lf 82472767504396) (lf 5033271307)) (node (lf 11879686285) (lf 7600770210677578252312) (lf 7453367401470543560740) (lf 11879686285)) (node (lf 7969930299079227113608) (lf 7896134297435675148328) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 10805673996) (lf 15503777959) (lf 15503777959))) (node (node (lf 97316511015049) (lf 3162467) (lf 91268994875406) (lf 97316511015049)) (node (lf 1499191) (lf 7822338305145354944536) (lf 9224416980828165046342) (lf 1499191)) (node (lf 13893197967) (lf 8043618181331607306286) (lf 13893197967) (lf 13893197967)) (node (lf 16980582581) (lf 1157516373765963798) (lf 16980582581) (lf 16980582581))) (node (node (lf 102814874558611) (lf 981891931351760920) (lf 107762206408726) (lf 102814874558611)) (node (lf 4094074909) (lf 8043618171436002656284) (lf 4094074909) (lf 4094074909)) (node (lf 1108004270018969750) (lf 7822320307239519846454) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 140204578857179) (lf 107762944720964) (lf 140204578857179) (lf 140204578857179))) (node (node (lf 98967322140804) (lf 9150269686876188377104) (lf 7305658333195195957270) (lf 98967322140804)) (node (lf 2105505) (lf 7600959365160463040542) (lf 2105505) (lf 2105505)) (node (lf 16980353229) (lf 9298122893429356281928) (lf 16980353229) (lf 16980353229)) (node (lf 3293453) (lf 84671522357256) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 13221798021) (lf 3326235) (lf 7231862342004387381256) (lf 13221798021)) (node (lf 31338833174565) (lf 7379481334988652527632) (lf 1044917583902031894) (lf 31338833174565)) (node (lf 918844288368394372) (lf 7822194198753371848744) (lf 918844288368394372) (lf 918844288368394372)) (node (lf 14967038111) (lf 9371927890719907987540) (lf 14967038111) (lf 14967038111))) (node (node (lf 95118293049477) (lf 3260743) (lf 7231817308207136849932) (lf 95118293049477)) (node (lf 11879702671) (lf 7600833261072361553944) (lf 7305793449980110340134) (lf 11879702671)) (node (lf 120410416455883) (lf 7527055302971760164908) (lf 120410416455883) (lf 120410416455883)) (node (lf 1117020816129196200) (lf 747686058359308302) (lf 1117020816129196200) (lf 1117020816129196200))) (node (node (lf 118207768879251) (lf 3211639) (lf 7231817309306648477710) (lf 118207768879251)) (node (lf 1107989974220062870) (lf 6198817663272125448220) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16174948557) (lf 7527091336166825705524) (lf 16174948557) (lf 16174948557)) (node (lf 140204444672183) (lf 909815645750247450) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 121506572230797) (lf 878301994170105896) (lf 11006525476) (lf 121506572230797)) (node (lf 4228309023) (lf 8855419025868775440412) (lf 4228309023) (lf 4228309023)) (node (lf 14564368537) (lf 9298276005921082507318) (lf 14564368537) (lf 14564368537)) (node (lf 14093889002893577273406) (lf 1157560357452955718) (lf 14093889002893577273406) (lf 14093889002893577273406)))) (node (node (node (lf 40134926016521) (lf 3162407) (lf 8560172030501967134728) (lf 40134926016521)) (node (lf 128104984289447) (lf 7896161305839299887120) (lf 9076545766473557393434) (lf 128104984289447)) (node (lf 8486466157489704943750) (lf 7896017203845363302440) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1827033) (lf 9372081032898448162936) (lf 1827033) (lf 1827033))) (node (node (lf 43432789794827) (lf 3359055) (lf 7453232280287582666764) (lf 43432789794827)) (node (lf 7583703087) (lf 6715425574329711493144) (lf 1107976775717765158) (lf 7583703087)) (node (lf 13758980293) (lf 9297996777246626889772) (lf 13758980293) (lf 13758980293)) (node (lf 17114734799) (lf 10805755926) (lf 17114734799) (lf 17114734799))) (node (node (lf 10330573028833030774806) (lf 3342715) (lf 7453232281387094294542) (lf 10330573028833030774806)) (node (lf 12416622745) (lf 7527028272577902870556) (lf 12416622745) (lf 12416622745)) (node (lf 1531274456747122756) (lf 8043681235024925491252) (lf 1531274456747122756) (lf 1531274456747122756)) (node (lf 16712130777) (lf 1044925280483049505) (lf 16712130777) (lf 16712130777))) (node (node (lf 122606218076311) (lf 963877534855512118) (lf 137452107808836) (lf 122606218076311)) (node (lf 516157) (lf 8043555122140730982430) (lf 516157) (lf 516157)) (node (lf 138003676356811) (lf 9371873833230728282170) (lf 138003676356811) (lf 138003676356811)) (node (lf 1056881) (lf 141304022384722) (lf 1056881) (lf 1056881)))) (node (node (node (lf 92919001391241) (lf 3506479) (lf 9224479997138087886856) (lf 92919001391241)) (node (lf 12550791341) (lf 7895909108658213191704) (lf 1107970178647998490) (lf 12550791341)) (node (lf 128106595147973) (lf 7600959370658021179432) (lf 128106595147973) (lf 128106595147973)) (node (lf 1892547) (lf 1157532865501102088) (lf 1892547) (lf 1892547))) (node (node (lf 1187857) (lf 3359067) (lf 909804096046317580) (lf 1187857)) (node (lf 8855234388183685070992) (lf 9371765728147973521432) (lf 1126007667170099268) (lf 8855234388183685070992)) (node (lf 12322848423588720623630) (lf 9298140892434703007788) (lf 12322848423588720623630) (lf 12322848423588720623630)) (node (lf 1974505) (lf 15570108449) (lf 1974505) (lf 1974505))) (node (node (lf 50029725442059) (lf 878288798419763216) (lf 909805195557945358) (lf 50029725442059)) (node (lf 138001394393243) (lf 9297969746852769595420) (lf 138001394393243) (lf 138001394393243)) (node (lf 103367511432038939215151126) (lf 9371900851529957670964) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 69827243630651) (lf 1157552658723962918) (lf 69827243630651) (lf 69827243630651))) (node (node (lf 1319069) (lf 1144046259834699888) (lf 6051225692985136201750) (lf 1319069)) (node (lf 1564849) (lf 8043600158137004769310) (lf 1564849) (lf 1564849)) (node (lf 8389369941) (lf 9372080998813587701818) (lf 8389369941) (lf 8389369941)) (node (lf 3350935) (lf 78074452492296) (lf 3350935) (lf 3350935)))) (node (node (node (lf 1155085) (lf 3375425) (lf 107761535320076) (lf 1155085)) (node (lf 1417381) (lf 8855148807692109463576) (lf 9224254832549881741348) (lf 1417381)) (node (lf 8560262142083443753096) (lf 8043735271623384268840) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 62129453998121) (lf 747686058225090572) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 7674566190327676371080) (lf 3309923) (lf 9530130446) (lf 7674566190327676371080)) (node (lf 3691307031) (lf 9371864807339775852568) (lf 1126010965704982602) (lf 3691307031)) (node (lf 14966972559) (lf 8855337970971087274030) (lf 14966972559) (lf 14966972559)) (node (lf 138555110080692) (lf 82472029798422) (lf 138555110080692) (lf 138555110080692))) (node (node (lf 120409073901723) (lf 837755297094647836) (lf 127553416003606) (lf 120409073901723)) (node (lf 8389107741) (lf 9371783744745506291740) (lf 8389107741) (lf 8389107741)) (node (lf 5973401685) (lf 9298059833138968330294) (lf 5973401685) (lf 5973401685)) (node (lf 1144052860663513306) (lf 1044942876494856260) (lf 1144052860663513306) (lf 1144052860663513306))) (node (node (lf 1324087980348211239) (lf 7379400270195359711248) (lf 9224119716864478986262) (lf 1324087980348211239)) (node (lf 614467) (lf 8043699237328807100446) (lf 614467) (lf 614467)) (node (lf 6376087639) (lf 9298239987019668127816) (lf 6376087639) (lf 6376087639)) (node (lf 3457297) (lf 108860778528776) (lf 3457297) (lf 3457297)))))) (node (node (node (node (node (lf 1204357) (lf 3293463) (lf 137448081276936) (lf 1204357)) (node (lf 96218610196615) (lf 7379409277394614468624) (lf 9076680872263355498518) (lf 96218610196615)) (node (lf 1613893) (lf 9371900839435329765406) (lf 1613893) (lf 1613893)) (node (lf 8523604055) (lf 9298122895628379537484) (lf 8523604055) (lf 8523604055))) (node (node (lf 42333143965709) (lf 3522881) (lf 135249326424076) (lf 42333143965709)) (node (lf 11879686309) (lf 7379454317788934766616) (lf 9224263839749136498724) (lf 11879686309)) (node (lf 58829979623499) (lf 8855419032465845207080) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621361843598065704) (lf 909804099200434188) (lf 1621361843598065704) (lf 1621361843598065704))) (node (node (lf 10335994003) (lf 3342697) (lf 6051207674188580175886) (lf 10335994003)) (node (lf 93696104730989123407757334) (lf 7896161310237346398232) (lf 1126027458379579474) (lf 93696104730989123407757334)) (node (lf 5436448841) (lf 8043735274921919152174) (lf 5436448841) (lf 5436448841)) (node (lf 69827109511255) (lf 1107967979624341526) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 981886983818403986) (lf 963877533110681628) (lf 107762474844186) (lf 981886983818403986)) (node (lf 12685058221) (lf 9371846795140289593372) (lf 12685058221) (lf 12685058221)) (node (lf 8120901717) (lf 9298086854736732602422) (lf 8120901717) (lf 8120901717)) (node (lf 2072701) (lf 1126007667169984545) (lf 2072701) (lf 2072701)))) (node (node (node (lf 13355786375) (lf 3522845) (lf 9076536749378697986056) (lf 13355786375)) (node (lf 57727112241161) (lf 7379517363785671557136) (lf 7231862351899992031258) (lf 57727112241161)) (node (lf 12027664488512367419458) (lf 7600842277067709333544) (lf 12027664488512367419458) (lf 12027664488512367419458)) (node (lf 778321) (lf 9372026971011221946454) (lf 778321) (lf 778321))) (node (node (lf 918828891648401540) (lf 3490121) (lf 9224065668171392303116) (lf 918828891648401540)) (node (lf 1433767) (lf 6641611576436974796824) (lf 9224254833649393369126) (lf 1433767)) (node (lf 1679437) (lf 7379508371979579588652) (lf 1679437) (lf 1679437)) (node (lf 16980517037) (lf 909815644944941070) (lf 16980517037) (lf 16980517037))) (node (node (lf 100615985488019) (lf 3375481) (lf 9224065669270903930894) (lf 100615985488019)) (node (lf 3825639465) (lf 7379409283991684235292) (lf 3825639465) (lf 3825639465)) (node (lf 50033618231379) (lf 9371765743541136310324) (lf 50033618231379) (lf 50033618231379)) (node (lf 9372063017957968363734) (lf 1107974029354909722) (lf 9372063017957968363734) (lf 9372063017957968363734))) (node (node (lf 990895282853224588) (lf 900827139401121836) (lf 108862791794726) (lf 990895282853224588)) (node (lf 12819325111) (lf 9372080982320913285148) (lf 12819325111) (lf 12819325111)) (node (lf 1794139) (lf 8855337977568157040698) (lf 1794139) (lf 1794139)) (node (lf 17114816735) (lf 1044946171204288545) (lf 17114816735) (lf 17114816735)))) (node (node (node (lf 84122371432583) (lf 3326247) (lf 8560181037701221892104) (lf 84122371432583)) (node (lf 101716168319113) (lf 9372080975723843518480) (lf 8560172040397571784730) (lf 101716168319113)) (node (lf 40136939708425) (lf 8855256902879259574312) (lf 40136939708425) (lf 40136939708425)) (node (lf 1810641) (lf 10805641224) (lf 1810641) (lf 1810641))) (node (node (lf 9961593105864873598986) (lf 3227987) (lf 7305793435686459179020) (lf 9961593105864873598986)) (node (lf 7583703057) (lf 7896017195049270280216) (lf 7453376426261984362564) (lf 7583703057)) (node (lf 14027432133) (lf 9371846803936382615596) (lf 14027432133) (lf 14027432133)) (node (lf 15503843503) (lf 17248337958) (lf 15503843503) (lf 15503843503))) (node (node (lf 119309428007063) (lf 3473789) (lf 7305793436785970806798) (lf 119309428007063)) (node (lf 9150418326558640242840) (lf 9297933718055750565916) (lf 9150418326558640242840) (lf 9150418326558640242840)) (node (lf 48934106587207) (lf 7896125296833490157620) (lf 48934106587207) (lf 48934106587207)) (node (lf 16712016057) (lf 1157562554194542628) (lf 16712016057) (lf 16712016057))) (node (node (lf 7010483411371519295630) (lf 963880284506996808) (lf 137452242026566) (lf 7010483411371519295630)) (node (lf 499769) (lf 7895990176750040891422) (lf 499769) (lf 499769)) (node (lf 999920078253801626) (lf 8043744288718243676218) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 1157562559697469558) (lf 3162371) (lf 3162371)))) (node (node (node (lf 7379382255801213173892) (lf 3309875) (lf 7231763265011608305676) (lf 7379382255801213173892)) (node (lf 1523886) (lf 6198817661073102192664) (lf 7231871364596804927524) (lf 1523886)) (node (lf 128106595147913) (lf 9371846801737359360040) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 141296371646472) (lf 15638257863) (lf 15638257863))) (node (node (lf 44531361882121) (lf 3375457) (lf 1107962482066604044) (lf 44531361882121)) (node (lf 1482805) (lf 7527172385566955733016) (lf 8560199086184591867974) (lf 1482805)) (node (lf 14027448519) (lf 7822230230848925761582) (lf 14027448519) (lf 14027448519)) (node (lf 2056435) (lf 16509837430) (lf 2056435) (lf 2056435))) (node (node (lf 50031738707979) (lf 954870333050617872) (lf 1107963581578231822) (lf 50031738707979)) (node (lf 1126004373065261210) (lf 7896026204447548293148) (lf 1126004373065261210) (lf 1126004373065261210)) (node (lf 135804653068487) (lf 9371927873127721943092) (lf 135804653068487) (lf 135804653068487)) (node (lf 13946306041455445753914) (lf 1157562554328760358) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 160531650773029) (lf 6346364587667236257808) (lf 9076491721079005593622) (lf 160531650773029)) (node (lf 1548449) (lf 7822257243650597011486) (lf 1548449) (lf 1548449)) (node (lf 14832853205) (lf 9371873840927309676616) (lf 14832853205) (lf 14832853205)) (node (lf 3547567) (lf 7305550239107557474312) (lf 3547567) (lf 3547567))))) (node (node (node (node (lf 1597587) (lf 3424537) (lf 6051225685288554807304) (lf 1597587)) (node (lf 819750800968704134) (lf 8043492064049366286352) (lf 8560181045397803286550) (lf 819750800968704134)) (node (lf 1459212463857246274) (lf 9298140884738121613342) (lf 1459212463857246274) (lf 1459212463857246274)) (node (lf 8523603999) (lf 9371900865823608832078) (lf 8523603999) (lf 8523603999))) (node (node (lf 9887797121270329483274) (lf 3227973) (lf 7231799293808627335180) (lf 9887797121270329483274)) (node (lf 11611185293) (lf 7895963151853741735960) (lf 9224281854147646013476) (lf 11611185293)) (node (lf 50033081278475) (lf 9298239969427482083368) (lf 50033081278475) (lf 50033081278475)) (node (lf 136905372803273) (lf 1157552656979132428) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 47832447000599) (lf 3285391) (lf 7453160223793056235534) (lf 47832447000599)) (node (lf 105015642742935) (lf 8043744270026546003992) (lf 105015642742935) (lf 105015642742935)) (node (lf 5436416017) (lf 9150548926545760272430) (lf 5436416017) (lf 5436416017)) (node (lf 1684415537923153974) (lf 1157515274522755098) (lf 1684415537923153974) (lf 1684415537923153974))) (node (node (lf 51129237069837) (lf 837756396606275614) (lf 127553684439066) (lf 51129237069837)) (node (lf 16980091037) (lf 9298077833243826683932) (lf 16980091037) (lf 16980091037)) (node (lf 8120901657) (lf 8043744286519220420662) (lf 8120901657) (lf 8120901657)) (node (lf 1711438235534327868) (lf 108857154650145) (lf 1711438235534327868) (lf 1711438235534327868)))) (node (node (node (lf 11208417415) (lf 3490079) (lf 7453232278088559411208) (lf 11208417415)) (node (lf 89464347826477860678582280) (lf 7527172381168909221904) (lf 8560027925209495666714) (lf 89464347826477860678582280)) (node (lf 118211393167559) (lf 8855220874082240544808) (lf 118211393167559) (lf 118211393167559)) (node (lf 1056861) (lf 9372026973210245202010) (lf 1056861) (lf 1056861))) (node (node (lf 17043571204107) (lf 3244363) (lf 7453223273088327909388) (lf 17043571204107)) (node (lf 105015105872015) (lf 7527055291976643887128) (lf 9076689888258703278118) (lf 105015105872015)) (node (lf 100344237589254090412032012) (lf 7896017206044386557996) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16913399980) (lf 141296774299662) (lf 16913399980) (lf 16913399980))) (node (node (lf 7895918115861830975622) (lf 3473785) (lf 7453223274187839537166) (lf 7895918115861830975622)) (node (lf 8120639529) (lf 7895918118056491204636) (lf 8120639529) (lf 8120639529)) (node (lf 1522266157846519874) (lf 7896044232040197341236) (lf 1522266157846519874) (lf 1522266157846519874)) (node (lf 9372063017957162926262) (lf 747687708901818404) (lf 9372063017957162926262) (lf 9372063017957162926262))) (node (node (lf 52228882915343) (lf 981891932828155950) (lf 135251071254566) (lf 52228882915343)) (node (lf 12819292335) (lf 7379454321087469649950) (lf 12819292335) (lf 12819292335)) (node (lf 67626072694859) (lf 7822338323837052616762) (lf 67626072694859) (lf 67626072694859)) (node (lf 17114783935) (lf 1157562556744679498) (lf 17114783935) (lf 17114783935)))) (node (node (node (lf 110511187370119) (lf 3391789) (lf 9076707886164538376200) (lf 110511187370119)) (node (lf 128105521160329) (lf 6420169582758764707864) (lf 891797394118197274) (lf 128105521160329)) (node (lf 44535120437257) (lf 7600896320263237877800) (lf 44535120437257) (lf 44535120437257)) (node (lf 2105561) (lf 738678858701897736) (lf 2105561) (lf 2105561))) (node (node (lf 113810124955783) (lf 3391829) (lf 9076680866765797359628) (lf 113810124955783)) (node (lf 16174686383) (lf 7379517368183718068248) (lf 9224263857341322543172) (lf 16174686383)) (node (lf 14832738445) (lf 9371864818334892130348) (lf 14832738445) (lf 14832738445)) (node (lf 131956832059566) (lf 13288874054) (lf 131956832059566) (lf 131956832059566))) (node (node (lf 972878685320454294) (lf 3383707) (lf 9076680867865308987406) (lf 972878685320454294)) (node (lf 4228341787) (lf 6862999529118679597084) (lf 4228341787) (lf 4228341787)) (node (lf 65426781003847) (lf 7822347327737772490804) (lf 65426781003847) (lf 65426781003847)) (node (lf 69827377979499) (lf 891803996489564198) (lf 69827377979499) (lf 69827377979499))) (node (node (lf 8191210140627843072142) (lf 981897981551394894) (lf 137452510462026) (lf 8191210140627843072142)) (node (lf 466977) (lf 7527082316872943042590) (lf 466977) (lf 466977)) (node (lf 1126021967331803290) (lf 9150566947541339553850) (lf 1126021967331803290) (lf 1126021967331803290)) (node (lf 3227907) (lf 6051162634893771505672) (lf 3227907) (lf 3227907)))) (node (node (node (lf 7379454317793767399556) (lf 3506485) (lf 8559928838321111941132) (lf 7379454317793767399556)) (node (lf 1351112876781576204) (lf 6862900447727854010392) (lf 8560036937906308562980) (lf 1351112876781576204)) (node (lf 128107132035209) (lf 8043699242826365239336) (lf 128107132035209) (lf 128107132035209)) (node (lf 1892519) (lf 1107974028146950152) (lf 1892519) (lf 1892519))) (node (node (lf 82209907429036952849055752) (lf 3490145) (lf 82472901722126) (lf 82209907429036952849055752)) (node (lf 12416622757) (lf 8043681219631762702360) (lf 1107994367903809606) (lf 12416622757)) (node (lf 113813078204559) (lf 7896026214343152943150) (lf 113813078204559) (lf 113813078204559)) (node (lf 16980533461) (lf 725164212468531222) (lf 16980533461) (lf 16980533461))) (node (node (lf 87421711769747) (lf 900827138058944536) (lf 9224480000436622770190) (lf 87421711769747)) (node (lf 4094124061) (lf 7379535384781250838556) (lf 4094124061) (lf 4094124061)) (node (lf 1108007568621101254) (lf 8043618185729653817398) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 140204713140411) (lf 1157533969039278148) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 95119098552453) (lf 7822104113566684741648) (lf 738672807764066326) (lf 95119098552453)) (node (lf 2105529) (lf 9150422816960100646942) (lf 2105529) (lf 2105529)) (node (lf 14832804045) (lf 9371900862525073948744) (lf 14832804045) (lf 14832804045)) (node (lf 3326217) (lf 9076437670186895654920) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 13221568645) (lf 3244315) (lf 9076491713382424199176) (lf 13221568645)) (node (lf 1035927981531652230) (lf 9371702673355143708688) (lf 8560199059796312801302) (lf 1035927981531652230)) (node (lf 117111747289221) (lf 7379472340983537303592) (lf 117111747289221) (lf 117111747289221)) (node (lf 14967070879) (lf 9298122900026426048596) (lf 14967070879) (lf 14967070879))) (node (node (lf 95118293082253) (lf 3162439) (lf 9076473701182937939980) (lf 95118293082253)) (node (lf 1360121175547961358) (lf 6862963498122637312024) (lf 9076843009546522525732) (lf 1360121175547961358)) (node (lf 99740291179273090748661770) (lf 9372080988917983051816) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 1117024664621465800) (lf 725164211931660302) (lf 1117024664621465800) (lf 1117024664621465800))) (node (node (lf 1252047979033116695) (lf 3482023) (lf 9224047654872394416142) (lf 1252047979033116695)) (node (lf 1107989974287310998) (lf 9371927857734559154200) (lf 1107989974287310998) (lf 1107989974287310998)) (node (lf 16174948559) (lf 9150666020136072118318) (lf 16174948559) (lf 16174948559)) (node (lf 136905775538391) (lf 1157532866709061658) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 85837127663781805736280076) (lf 981891931754414110) (lf 107763145932836) (lf 85837127663781805736280076)) (node (lf 4228341791) (lf 9298113862040845713436) (lf 4228341791) (lf 4228341791)) (node (lf 14564384921) (lf 9298140897932261146678) (lf 14564384921) (lf 14564384921)) (node (lf 2072765) (lf 1044943976006484038) (lf 2072765) (lf 2072765)))) (node (node (node (lf 1122313) (lf 3260709) (lf 9224119709167897591816) (lf 1122313)) (node (lf 92919941079177) (lf 9371846788543219826704) (lf 7453232287984164061210) (lf 92919941079177)) (node (lf 7896134315035445444742) (lf 7527082322370501181480) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 663585) (lf 9298276037806919712880) (lf 663585) (lf 663585))) (node (node (lf 43432789811215) (lf 3391821) (lf 9224110704167666089996) (lf 43432789811215)) (node (lf 3288719405) (lf 8043564126041450856472) (lf 9076707902657212792870) (lf 3288719405)) (node (lf 14027432139) (lf 7527109346167288709164) (lf 14027432139) (lf 14027432139)) (node (lf 17114734823) (lf 1157560353694859278) (lf 17114734823) (lf 17114734823))) (node (node (lf 7896026205551422750854) (lf 3219847) (lf 9224110705267177717774) (lf 7896026205551422750854)) (node (lf 12416639129) (lf 9297870667660967264284) (lf 12416639129) (lf 12416639129)) (node (lf 12544200349672429731908) (lf 7600959377255090946100) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13872528070710259286072) (lf 1157533966891794468) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 86441664369572614550798350) (lf 954870335466537012) (lf 13154009156) (lf 86441664369572614550798350)) (node (lf 17114325167) (lf 6862963501421172195358) (lf 17114325167) (lf 17114325167)) (node (lf 104576584825608357357895706) (lf 8043708259921224646714) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 1056895) (lf 141303753916498) (lf 1056895) (lf 1056895)))) (node (node (node (lf 92919001325701) (lf 3522861) (lf 1125974681821265928) (lf 92919001325701)) (node (lf 8560118005452542083208) (lf 7526974227183351070744) (lf 8560199061995336056858) (lf 8560118005452542083208)) (node (lf 99135754527527676485861384) (lf 9297996775047603634216) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 9445732885817342951584) (lf 882780298318979080) (lf 9445732885817342951584) (lf 9445732885817342951584))) (node (node (lf 927837190414786694) (lf 3359063) (lf 8560181039900245147660) (lf 927837190414786694)) (node (lf 11879653521) (lf 7896026202248525037592) (lf 9224281871739832057924) (lf 11879653521)) (node (lf 52232104534031) (lf 9298113870836938735660) (lf 52232104534031) (lf 52232104534031)) (node (lf 1657395039200477232) (lf 17248632906) (lf 1657395039200477232) (lf 1657395039200477232))) (node (node (lf 17044376608779) (lf 3506559) (lf 8560181040999756775438) (lf 17044376608779)) (node (lf 11585104751533025091610) (lf 7822230220953321111580) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 65427317907479) (lf 7896161325630509187124) (lf 65427317907479) (lf 65427317907479)) (node (lf 68727732002875) (lf 141298384912422) (lf 68727732002875) (lf 68727732002875))) (node (node (lf 270361) (lf 1135024766928781398) (lf 135255500439656) (lf 270361)) (node (lf 96718788214909369626001440) (lf 6863008537417445982238) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 8389369947) (lf 9298239979323086733370) (lf 8389369947) (lf 8389369947)) (node (lf 3293443) (lf 630578720125583368) (lf 3293443) (lf 3293443)))) (node (node (node (lf 1812062219) (lf 3473723) (lf 84671790792716) (lf 1812062219)) (node (lf 1450157) (lf 7822131139562495524888) (lf 882795692421578788) (lf 1450157)) (node (lf 8560226109437932765320) (lf 9298086847040151207976) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1908841) (lf 725164211797442572) (lf 1908841) (lf 1908841))) (node (node (lf 97316510998665) (lf 3195235) (lf 107761669537806) (lf 97316510998665)) (node (lf 3825655847) (lf 7896125281440327368728) (lf 9224480031222948347974) (lf 3825655847)) (node (lf 14966972615) (lf 7527172397661583638574) (lf 14966972615) (lf 14966972615)) (node (lf 16711852213) (lf 891801246972297238) (lf 16711852213) (lf 16711852213))) (node (node (lf 120407060603027) (lf 1135014318682636312) (lf 108861718052886) (lf 120407060603027)) (node (lf 8389107765) (lf 8855274910680699322396) (lf 8389107765) (lf 8389107765)) (node (lf 9076798002144061472918) (lf 8043681236124437119030) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 140204578857147) (lf 107760797237316) (lf 140204578857147) (lf 140204578857147))) (node (node (lf 98967590576260) (lf 9297843639466133225488) (lf 747680007018823702) (lf 98967590576260)) (node (lf 9445588753034933305504) (lf 7822320294045380313118) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 14832738461) (lf 8855419050058031251528) (lf 14832738461) (lf 14832738461)) (node (lf 3211535) (lf 90169080578056) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 882795696314450053) (lf 3375389) (lf 7305649318299359805448) (lf 882795696314450053)) (node (lf 22542605918217) (lf 8043564121643404345360) (lf 1107967979624742934) (lf 22542605918217)) (node (lf 954873085387358340) (lf 7895981175048344272936) (lf 954873085387358340) (lf 954873085387358340)) (node (lf 17114587343) (lf 9372081013107238862932) (lf 17114587343) (lf 17114587343))) (node (node (lf 112711552835717) (lf 3293511) (lf 7305604284502109274124) (lf 112711552835717)) (node (lf 1450159) (lf 7822194189957278826520) (lf 7453367402570055188518) (lf 1450159)) (node (lf 981897982156300482) (lf 7600842279266732589100) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1117024664621220008) (lf 1157516373229092878) (lf 1117024664621220008) (lf 1117024664621220008))) (node (node (lf 100615985504407) (lf 3252619) (lf 7305604285601620901902) (lf 100615985504407)) (node (lf 1515577) (lf 6346391615862070296604) (lf 1515577) (lf 1515577)) (node (lf 14027432081) (lf 7600878312461798129716) (lf 14027432081) (lf 14027432081)) (node (lf 136905775308983) (lf 88521021472794) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 846764701413228684) (lf 900827139132686376) (lf 127554355527716) (lf 846764701413228684)) (node (lf 8523341879) (lf 9150566931048665137180) (lf 8523341879) (lf 8523341879)) (node (lf 16711885001) (lf 9372062982216054931510) (lf 16711885001) (lf 16711885001)) (node (lf 14093889002893308837950) (lf 1126008769299300422) (lf 14093889002893308837950) (lf 14093889002893308837950)))) (node (node (node (lf 40134926082057) (lf 3211559) (lf 9076680864566774104072) (lf 40134926082057)) (node (lf 101716168335497) (lf 8043735258429244735504) (lf 9224119719063502241818) (lf 101716168335497)) (node (lf 1646665) (lf 7379517376979811090472) (lf 1646665) (lf 1646665)) (node (lf 1827025) (lf 88520082333708) (lf 1827025) (lf 1827025))) (node (node (lf 43433863536651) (lf 3457359) (lf 747674509460684812) (lf 43433863536651)) (node (lf 3288703017) (lf 7379508360984463310872) (lf 1125991174495682598) (lf 3288703017)) (node (lf 112713566560397) (lf 7527172396562072010796) (lf 112713566560397) (lf 112713566560397)) (node (lf 17114734767) (lf 10805788698) (lf 17114734767) (lf 17114734767))) (node (node (lf 84628054252200188107210760) (lf 3375485) (lf 747675608972312590) (lf 84628054252200188107210760)) (node (lf 16711622837) (lf 6641602571436743295004) (lf 16711622837) (lf 16711622837)) (node (lf 14564368581) (lf 9298059832039456702516) (lf 14564368581) (lf 14564368581)) (node (lf 16712130745) (lf 1044925284308811812) (lf 16712130745) (lf 16712130745))) (node (node (lf 105014032031887) (lf 981891933365026870) (lf 111063962566726) (lf 105014032031887)) (node (lf 516153) (lf 9297933719155262193694) (lf 516153) (lf 516153)) (node (lf 122610245001371) (lf 7896161328929044070458) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105599) (lf 1157560359734657128) (lf 2105599) (lf 2105599)))) (node (node (node (lf 110511187435657) (lf 3522863) (lf 78074720927756) (lf 110511187435657)) (node (lf 12483674284) (lf 8043483061248158040088) (lf 1125984577425915930) (lf 12483674284)) (node (lf 110514274869385) (lf 7822320299542938452008) (lf 110514274869385) (lf 110514274869385)) (node (lf 1990851) (lf 891801246032773128) (lf 1990851) (lf 1990851))) (node (node (lf 9346855575561) (lf 3391835) (lf 8560199054298754662412) (lf 9346855575561)) (node (lf 3959873589) (lf 7379535382582227583000) (lf 9076843027138708570180) (lf 3959873589)) (node (lf 12322848423588720590862) (lf 9372080991117006307372) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 1974481) (lf 15570575464) (lf 1974481) (lf 1974481))) (node (node (lf 50031738724379) (lf 878294295977984016) (lf 8560199055398266290190) (lf 50031738724379)) (node (lf 12819325083) (lf 9371756723147742019612) (lf 12819325083) (lf 12819325083)) (node (lf 103367511432038939215052822) (lf 8043744285419708792884) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 69827243499579) (lf 1107976778603741222) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 1319065) (lf 1144052856904466556) (lf 7231817313704694988822) (lf 1319065)) (node (lf 1564833) (lf 9150404802561591132190) (lf 1564833) (lf 1564833)) (node (lf 6241820701) (lf 7822338331533634011208) (lf 6241820701) (lf 6241820701)) (node (lf 3416479) (lf 5534662808028219293704) (lf 3416479) (lf 3416479)))) (node (node (node (lf 15944059559947) (lf 3408193) (lf 108861046964236) (lf 15944059559947)) (node (lf 12684992653) (lf 9150296712871999160344) (lf 7453376408669798318116) (lf 12684992653)) (node (lf 1663051) (lf 9371900844932887904296) (lf 1663051) (lf 1663051)) (node (lf 66527500509225) (lf 882794047046451212) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 7674638256168252850316) (lf 3342691) (lf 127552879132686) (lf 7674638256168252850316)) (node (lf 7986405415) (lf 7822347312344609701912) (lf 9076843030437243453514) (lf 7986405415)) (node (lf 8191291231262545068174) (lf 9150485876150976970798) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 136355683926196) (lf 141297311170582) (lf 136355683926196) (lf 136355683926196))) (node (node (lf 120409073868947) (lf 878304192388087836) (lf 135249997512726) (lf 120409073868947)) (node (lf 12685107381) (lf 7527172387765978988572) (lf 12685107381) (lf 12685107381)) (node (lf 5973401673) (lf 9371846809433940754486) (lf 5973401673) (lf 5973401673)) (node (lf 1144052860663513274) (lf 1044942874347372612) (lf 1144052860663513274) (lf 1144052860663513274))) (node (node (lf 161631296618535) (lf 6198817656675055681552) (lf 7305793441184017317910) (lf 161631296618535)) (node (lf 680003) (lf 8043708244528061857822) (lf 680003) (lf 680003)) (node (lf 6376087631) (lf 9372026963314640552008) (lf 6376087631) (lf 6376087631)) (node (lf 3490065) (lf 111059801817096) (lf 3490065) (lf 3490065)))))) (node (node (node (node (node (lf 1597573) (lf 3326231) (lf 6051207670890045292552) (lf 1597573)) (node (lf 100616656707719) (lf 7526983229984559317008) (lf 9224254824853300346902) (lf 100616656707719)) (node (lf 46734412161093) (lf 8043744273325080887326) (lf 46734412161093) (lf 46734412161093)) (node (lf 6376054815) (lf 9298140910026889052236) (lf 6376054815) (lf 6376054815))) (node (node (lf 42334217707533) (lf 3547567) (lf 137448349712396) (lf 42334217707533)) (node (lf 11879686285) (lf 7527028270378879615000) (lf 909817290185850916) (lf 11879686285)) (node (lf 50032947060747) (lf 9150566937645734903848) (lf 50032947060747) (lf 50032947060747)) (node (lf 13282196226605859799080) (lf 88520081948684) (lf 13282196226605859799080) (lf 13282196226605859799080))) (node (node (lf 1237015) (lf 3359083) (lf 6124994650483552600078) (lf 1237015)) (node (lf 101717107859607) (lf 8043735262827291246616) (lf 1126035154961088594) (lf 101717107859607)) (node (lf 7583965261) (lf 9298113871936450363438) (lf 7583965261) (lf 7583965261)) (node (lf 69827109511223) (lf 1107974029086474262) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 981886983952621714) (lf 981870486714081308) (lf 108861986488346) (lf 981886983952621714)) (node (lf 12685058205) (lf 7822338307344378200092) (lf 12685058205) (lf 12685058205)) (node (lf 5973385241) (lf 7896161326730020814902) (lf 5973385241) (lf 5973385241)) (node (lf 1711438235534573660) (lf 1126007669787672644) (lf 1711438235534573660) (lf 1711438235534573660)))) (node (node (node (lf 10134610055) (lf 3359007) (lf 9224110701968642834440) (lf 10134610055)) (node (lf 26940786647049) (lf 7896026197850478526480) (lf 7305649328194964455450) (lf 26940786647049)) (node (lf 1468216364308684866) (lf 7822203205952626606120) (lf 1468216364308684866) (lf 1468216364308684866)) (node (lf 778273) (lf 9372081014206750490710) (lf 778273) (lf 778273))) (node (node (lf 918828892453732493) (lf 3539273) (lf 6125057699778824273932) (lf 918828892453732493)) (node (lf 12819226767) (lf 6715398552731947221016) (lf 7453376409769309945894) (lf 12819226767)) (node (lf 42336231399437) (lf 7527082324569524437036) (lf 42336231399437) (lf 42336231399437)) (node (lf 16174915757) (lf 909805198712061966) (lf 16174915757) (lf 16174915757))) (node (node (lf 118208171532435) (lf 3408249) (lf 6125057700878335901710) (lf 118208171532435)) (node (lf 3825639449) (lf 7526983236581629083676) (lf 3825639449) (lf 3825639449)) (node (lf 12470404365078758056002) (lf 7379535397975390371892) (lf 12470404365078758056002) (lf 12470404365078758056002)) (node (lf 9372063017957968363702) (lf 1157560354500165658) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 1302559) (lf 918841537910636588) (lf 111061815083046) (lf 1302559)) (node (lf 12819325103) (lf 6420223629252828135454) (lf 12819325103) (lf 12819325103)) (node (lf 67626206978131) (lf 9150485882748046737466) (lf 67626206978131) (lf 67626206978131)) (node (lf 17114816703) (lf 1157552661139882058) (lf 17114816703) (lf 17114816703)))) (node (node (node (lf 92918464454791) (lf 3424553) (lf 9076689871766028861448) (lf 92918464454791)) (node (lf 128105521160357) (lf 5829873772398985314328) (lf 9076680874462378754074) (lf 128105521160357)) (node (lf 57729796874311) (lf 9150404808059149271080) (lf 57729796874311) (lf 57729796874311)) (node (lf 2105565) (lf 725162012505718792) (lf 2105565) (lf 2105565))) (node (node (lf 96216999387271) (lf 3277139) (lf 7453367388276404027404) (lf 96216999387271)) (node (lf 11879702701) (lf 8043591147639215128600) (lf 891820483862380612) (lf 11879702701)) (node (lf 14027432077) (lf 7600977387255553949740) (lf 14027432077) (lf 14027432077)) (node (lf 17114456239) (lf 13154656324) (lf 17114456239) (lf 17114456239))) (node (node (lf 119309428007049) (lf 3506557) (lf 7453367389375915655182) (lf 119309428007049)) (node (lf 1531963) (lf 6641611578635998052380) (lf 1531963) (lf 1531963)) (node (lf 52232641470535) (lf 8043699249423435006004) (lf 52232641470535) (lf 52232641470535)) (node (lf 16711884985) (lf 882796790993436705) (lf 16711884985) (lf 16711884985))) (node (node (lf 8191075032088930599054) (lf 981894683016511560) (lf 13556662346) (lf 8191075032088930599054)) (node (lf 499761) (lf 8043564129339985739806) (lf 499761) (lf 499761)) (node (lf 1126021967399051418) (lf 9298122885732774887482) (lf 1126021967399051418) (lf 1126021967399051418)) (node (lf 3187075) (lf 5239505895649074839560) (lf 3187075) (lf 3187075)))) (node (node (node (lf 7379454313395251101828) (lf 3326259) (lf 7305550241306580729868) (lf 7379454313395251101828)) (node (lf 1417261) (lf 6346391613663047041048) (lf 7305658340891777351716) (lf 1417261)) (node (lf 128107132035269) (lf 7600977385056530694184) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 1044909887320236040) (lf 15638257831) (lf 15638257831))) (node (node (lf 44533509398537) (lf 3408225) (lf 1125976880844521484) (lf 44533509398537)) (node (lf 3825639461) (lf 7600959361861928157208) (lf 9076707920249398837318) (lf 3825639461)) (node (lf 114912858267791) (lf 7896017207143898185774) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846348531) (lf 17248993398) (lf 16846348531) (lf 16846348531))) (node (node (lf 10404368998033204142090) (lf 878287699444989976) (lf 1125977980356149262) (lf 10404368998033204142090)) (node (lf 1548349) (lf 9150404801462079504412) (lf 1548349) (lf 1548349)) (node (lf 122609976533143) (lf 9372080995515052818484) (lf 122609976533143) (lf 122609976533143)) (node (lf 13946297033705294348346) (lf 891820483057057825) (lf 13946297033705294348346) (lf 13946297033705294348346))) (node (node (lf 160532187643941) (lf 6641512492847125954576) (lf 7231862349700968775702) (lf 160532187643941)) (node (lf 2105533) (lf 7896044219945569435678) (lf 2105533) (lf 2105533)) (node (lf 14832853197) (lf 7896161336625625464904) (lf 14832853197) (lf 14832853197)) (node (lf 3178761) (lf 7453124191697502322696) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 106662426886276) (lf 3490073) (lf 7305604282303086018568) (lf 106662426886276)) (node (lf 1035927981531660455) (lf 9150296708473952649232) (lf 9076689879462610255894) (lf 1035927981531660455)) (node (lf 117111747322053) (lf 9371927861033094037534) (lf 117111747322053) (lf 117111747322053)) (node (lf 14967070935) (lf 9298122896727891165262) (lf 14967070935) (lf 14967070935))) (node (node (lf 9887797121271134789642) (lf 3260741) (lf 7453160222693544607756) (lf 9887797121271134789642)) (node (lf 12684992653) (lf 9371702677753190219800) (lf 1044925280483426340) (lf 12684992653)) (node (lf 58829174300683) (lf 9372026945722454507560) (lf 58829174300683) (lf 58829174300683)) (node (lf 136905372803241) (lf 1107974028415385612) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 47832447049751) (lf 3408241) (lf 675618014934253582) (lf 47832447049751)) (node (lf 135802505322663) (lf 9298122867041077215256) (lf 135802505322663) (lf 135802505322663)) (node (lf 7583965201) (lf 9298122879135705120814) (lf 7583965201) (lf 7583965201)) (node (lf 1684412239320891446) (lf 747686059164614682) (lf 1684412239320891446) (lf 1684412239320891446))) (node (node (lf 10478020867438799962124) (lf 878304192522305566) (lf 135250265948186) (lf 10478020867438799962124)) (node (lf 1564735) (lf 9371864809538799108124) (lf 1564735) (lf 1564735)) (node (lf 14564384981) (lf 8855401025763917086774) (lf 14564384981) (lf 14564384981)) (node (lf 2072827) (lf 108862456348742) (lf 2072827) (lf 2072827)))) (node (node (node (lf 13355901063) (lf 3522847) (lf 747672310437429256) (lf 13355901063)) (node (lf 89464347826477860678565896) (lf 7822320286348798918672) (lf 9076536759274302636058) (lf 89464347826477860678565896)) (node (lf 113812943986823) (lf 9297942731852075089960) (lf 113812943986823) (lf 113812943986823)) (node (lf 761889) (lf 9298276025712291807322) (lf 761889) (lf 761889))) (node (node (lf 25839664226315) (lf 3293515) (lf 738667310205927436) (lf 25839664226315)) (node (lf 12819226791) (lf 7600842268271616311320) (lf 9224263840848648126502) (lf 12819226791)) (node (lf 12249052440094493458444) (lf 8043591158634331406380) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 16107798700) (lf 1044923633766301710) (lf 16107798700) (lf 16107798700))) (node (node (lf 7896026205551489900690) (lf 3506553) (lf 738668409717555214) (lf 7896026205551489900690)) (node (lf 8120639513) (lf 8043492070646436053020) (lf 8120639513) (lf 8120639513)) (node (lf 1744981) (lf 8043618184630142189620) (lf 1744981) (lf 1744981)) (node (lf 9372058511608756486326) (lf 1157516374705487908) (lf 9372058511608756486326) (lf 9372058511608756486326))) (node (node (lf 52231030431771) (lf 900818886352986164) (lf 137450094542886) (lf 52231030431771)) (node (lf 12819292319) (lf 7527028273677414498334) (lf 12819292319) (lf 12819292319)) (node (lf 50033349713947) (lf 8043699252721969889338) (lf 50033349713947) (lf 50033349713947)) (node (lf 140204310257855) (lf 127550328815649) (lf 140204310257855) (lf 140204310257855)))) (node (node (node (lf 110512261111943) (lf 3440941) (lf 9224281838754483224584) (lf 110512261111943)) (node (lf 6789194545579406164104) (lf 6641530511643681980440) (lf 8560181047596826542106) (lf 6789194545579406164104)) (node (lf 57729259970569) (lf 8043618178033072422952) (lf 57729259970569) (lf 57729259970569)) (node (lf 1777825) (lf 747672307484598280) (lf 1777825) (lf 1777825))) (node (node (lf 113811198828687) (lf 3424597) (lf 9224254819355742208012) (lf 113811198828687)) (node (lf 11879686313) (lf 7527091320773662916632) (lf 909834882371895364) (lf 11879686313)) (node (lf 8117504253868195217548) (lf 7822347323339725979692) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 139654084542638) (lf 13288611910) (lf 139654084542638) (lf 139654084542638))) (node (node (lf 7969822190145161576584) (lf 3408255) (lf 9224254820455253835790) (lf 7969822190145161576584)) (node (lf 8254906427) (lf 7379508363183486566428) (lf 8254906427) (lf 8254906427)) (node (lf 47834326425623) (lf 7896134304032744914996) (lf 47834326425623) (lf 47834326425623)) (node (lf 69827377979483) (lf 1157533967026012198) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 1318945) (lf 1135020368882270286) (lf 15570108498) (lf 1318945)) (node (lf 1056825) (lf 7822230222052832739358) (lf 1056825) (lf 1056825)) (node (lf 1810525) (lf 9298140900131284402234) (lf 1810525) (lf 1810525)) (node (lf 3252619) (lf 7231754255613330292744) (lf 3252619) (lf 3252619)))) (node (node (node (lf 1006739467) (lf 3522871) (lf 9076437672385918910476) (lf 1006739467)) (node (lf 11068316686594672459788) (lf 7379409281792660979736) (lf 9076545771971115532324) (lf 11068316686594672459788)) (node (lf 128107668906121) (lf 9371864816135868874792) (lf 128107668906121) (lf 128107668906121)) (node (lf 16577781959) (lf 1157560353292206088) (lf 16577781959) (lf 16577781959))) (node (node (lf 79724190736521) (lf 3514795) (lf 84671925010446) (lf 79724190736521)) (node (lf 12685058213) (lf 9298059816646293913624) (lf 1126008766681727046) (lf 12685058213)) (node (lf 14966972619) (lf 9150404811357684154414) (lf 14966972619) (lf 14966972619)) (node (lf 16980533429) (lf 738678859641421846) (lf 16980533429) (lf 16980533429))) (node (node (lf 102815008792731) (lf 954870333587488792) (lf 90170020102166) (lf 102815008792731)) (node (lf 8389107771) (lf 7527109337371195686940) (lf 8389107771) (lf 8389107771)) (node (lf 999917878962077846) (lf 9150422830154240180278) (lf 999917878962077846) (lf 999917878962077846)) (node (lf 139105067229371) (lf 909834887673495620) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 98967590600869) (lf 7895891089861657165840) (lf 9076536757075279380502) (lf 98967590600869)) (node (lf 1450145) (lf 9297996769550045495326) (lf 1450145) (lf 1450145)) (node (lf 16980353237) (lf 8855401035659521736776) (lf 16980353237) (lf 16980353237)) (node (lf 3178765) (lf 9224011622776840503304) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 11074117765) (lf 3277083) (lf 9224065665972369047560) (lf 11074117765)) (node (lf 1384489) (lf 7379472327789397770256) (lf 9076707893861119770646) (lf 1384489)) (node (lf 954875284611965122) (lf 7527046293573482151976) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 14967038159) (lf 9371909876321398472788) (lf 14967038159) (lf 14967038159))) (node (node (lf 112710479126669) (lf 3211591) (lf 6051225687487578062860) (lf 112710479126669)) (node (lf 11142112670088899641358) (lf 7379472332187444281368) (lf 9224416962136467374116) (lf 11142112670088899641358)) (node (lf 99740291233316286277107722) (lf 6641611587432091074604) (lf 99740291233316286277107722) (lf 99740291233316286277107722)) (node (lf 1117024664621465768) (lf 738668406630522894) (lf 1117024664621465768) (lf 1117024664621465768))) (node (node (lf 87421443301523) (lf 3506545) (lf 6051225688587089690638) (lf 87421443301523)) (node (lf 1107986675685179542) (lf 9372026936926361485336) (lf 1107986675685179542) (lf 1107986675685179542)) (node (lf 14027448465) (lf 9372062977818008420398) (lf 14027448465) (lf 14027448465)) (node (lf 140204444672231) (lf 891801247240732698) (lf 140204444672231) (lf 140204444672231))) (node (node (lf 10478164998020239958028) (lf 878300894658461736) (lf 108862657576996) (lf 10478164998020239958028)) (node (lf 8523341883) (lf 9371900838335818137628) (lf 8523341883) (lf 8523341883)) (node (lf 14564368585) (lf 9150666024534118629430) (lf 14564368585) (lf 14564368585)) (node (lf 2089087) (lf 1157552660871446598) (lf 2089087) (lf 2089087)))) (node (node (node (lf 22541666230281) (lf 3309861) (lf 7453367386077380771848) (lf 22541666230281)) (node (lf 128104447402149) (lf 7822347307946563190800) (lf 747682206042079258) (lf 128104447402149)) (node (lf 8486430125394151096454) (lf 7600869298665473605672) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 106390194915959185433296928) (lf 9372063014101892137072) (lf 106390194915959185433296928) (lf 106390194915959185433296928))) (node (node (lf 43433863553039) (lf 3457357) (lf 7231871351402665394188) (lf 43433863553039)) (node (lf 3288719401) (lf 9297942723055982067736) (lf 9224281855247157641254) (lf 3288719401)) (node (lf 114912724082829) (lf 7822257251347178405932) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175128783) (lf 1125988427059118094) (lf 16175128783) (lf 16175128783))) (node (node (lf 1253401) (lf 3244411) (lf 7231871352502177021966) (lf 1253401)) (node (lf 16711622839) (lf 9371657643955939688476) (lf 16711622839) (lf 16711622839)) (node (lf 12544200349672429731908) (lf 7822320306140008218676) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 13872528070709319761976) (lf 90165456699425) (lf 13872528070709319761976) (lf 13872528070709319761976))) (node (node (lf 86441664369572614550765582) (lf 981891933230809140) (lf 127556503011396) (lf 86441664369572614550765582)) (node (lf 17114325151) (lf 7527046288075924013086) (lf 17114325151) (lf 17114325151)) (node (lf 138003542139083) (lf 9150512904345811009594) (lf 138003542139083) (lf 138003542139083)) (node (lf 1056893) (lf 137447141425185) (lf 1056893) (lf 1056893)))) (node (node (node (lf 110511187370117) (lf 3359023) (lf 9076842994153359736840) (lf 110511187370117)) (node (lf 8560118009301034123400) (lf 7600761203478323494936) (lf 9076707896060143026202) (lf 8560118009301034123400)) (node (lf 114912455614661) (lf 9371783751342576058408) (lf 114912455614661) (lf 114912455614661)) (node (lf 23757406274) (lf 882794046778015752) (lf 23757406274) (lf 23757406274))) (node (node (lf 927837191354318991) (lf 3424599) (lf 9076689873965052117004) (lf 927837191354318991)) (node (lf 16174686377) (lf 8043600154838469885976) (lf 1044942872669470788) (lf 16174686377)) (node (lf 52232104501263) (lf 9371900847131911159852) (lf 52232104501263) (lf 52232104501263)) (node (lf 13577380161131920359472) (lf 1318994) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 32437673631771) (lf 3539327) (lf 9076689875064563744782) (lf 32437673631771)) (node (lf 12685107355) (lf 7896017197248293535772) (lf 12685107355) (lf 12685107355)) (node (lf 65426780905495) (lf 8043735278220454035508) (lf 65426780905495) (lf 65426780905495)) (node (lf 68727731871803) (lf 1044926379994693665) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 270353) (lf 1135026965952036954) (lf 137454523727976) (lf 270353)) (node (lf 1564861) (lf 7822239229252087496734) (lf 1564861) (lf 1564861)) (node (lf 6241869853) (lf 9298276008120105762874) (lf 6241869853) (lf 6241869853)) (node (lf 3318163) (lf 9076428662987640897544) (lf 3318163) (lf 3318163)))) (node (node (node (lf 5033287691) (lf 3506491) (lf 90169349013516) (lf 5033287691)) (node (lf 12684992677) (lf 7895918115857467949080) (lf 8560172045895129923620) (lf 12684992677)) (node (lf 8560262138234951729288) (lf 9371873823335123632168) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 66528037642313) (lf 738678858970333196) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 114908697043081) (lf 3228003) (lf 108861181181966) (lf 114908697043081)) (node (lf 65424767508519) (lf 8043699234030272217112) (lf 1044946171204354122) (lf 65424767508519)) (node (lf 122609439662223) (lf 7600959373956556062766) (lf 122609439662223) (lf 122609439662223)) (node (lf 16980287669) (lf 1157533965952270358) (lf 16980287669) (lf 16980287669))) (node (node (lf 120409073885339) (lf 878288799225069596) (lf 111060741341206) (lf 120409073885339)) (node (lf 4094009373) (lf 9150422815860589019164) (lf 4094009373) (lf 4094009373)) (node (lf 1108007568553853078) (lf 8855337975369133785142) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 140204578660539) (lf 141300398178372) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 1368103) (lf 5829873768000938803216) (lf 8560036930209727168534) (lf 1368103)) (node (lf 565315) (lf 8043681222930297585694) (lf 565315) (lf 565315)) (node (lf 16980353181) (lf 9298140907827865796680) (lf 16980353181) (lf 16980353181)) (node (lf 3244303) (lf 91268592222216) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 9597689991) (lf 3391773) (lf 7453223270889304653832) (lf 9597689991)) (node (lf 57727112241189) (lf 7379508356586416799760) (lf 9224416954439885979670) (lf 57727112241189)) (node (lf 954875284410613892) (lf 6715398561528040243240) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 14966972575) (lf 9298140915524447191126) (lf 14966972575) (lf 14966972575))) (node (node (lf 112711552966797) (lf 3342663) (lf 7453178237092054122508) (lf 112711552966797)) (node (lf 11879702695) (lf 8043555118842196099096) (lf 882796791933206566) (lf 11879702695)) (node (lf 113263389532354) (lf 7822203208151649861676) (lf 113263389532354) (lf 113263389532354)) (node (lf 8255266891) (lf 882794047180668942) (lf 8255266891) (lf 8255266891))) (node (node (lf 118208171548823) (lf 3277175) (lf 693632413443768334) (lf 118208171548823)) (node (lf 3825655861) (lf 6420178592157042720796) (lf 3825655861) (lf 3825655861)) (node (lf 16174948553) (lf 7822239241346715402292) (lf 16174948553) (lf 16174948553)) (node (lf 140204310421687) (lf 141297579606042) (lf 140204310421687) (lf 140204310421687))) (node (node (lf 990879889489084556) (lf 918841537642201128) (lf 135250937036836) (lf 990879889489084556)) (node (lf 4228243487) (lf 9298140883638609985564) (lf 4228243487) (lf 4228243487)) (node (lf 14564270233) (lf 9372080996614564446262) (lf 14564270233) (lf 14564270233)) (node (lf 17114816759) (lf 1126008767151816774) (lf 17114816759) (lf 17114816759)))) (node (node (node (lf 1188972293469110281) (lf 3227943) (lf 9224254817156718952456) (lf 1188972293469110281)) (node (lf 128105521160359) (lf 9298113855443775946768) (lf 7305793443383040573466) (lf 128105521160359)) (node (lf 44535120453701) (lf 7527091329569755938856) (lf 44535120453701) (lf 44535120453701)) (node (lf 2105567) (lf 1319041) (lf 2105567) (lf 2105567))) (node (node (lf 43433863667727) (lf 3539279) (lf 8560036924712169029644) (lf 43433863667727)) (node (lf 3288702993) (lf 7527082313574408159256) (lf 9076843010646034153510) (lf 3288702993)) (node (lf 14832738507) (lf 7600959372857044434988) (lf 14832738507) (lf 14832738507)) (node (lf 16174932143) (lf 11007172644) (lf 16174932143) (lf 16174932143))) (node (node (lf 10330573028833030774792) (lf 3391869) (lf 8560036925811680657422) (lf 10330573028833030774792)) (node (lf 12416524441) (lf 6862963500321660567580) (lf 12416524441) (lf 12416524441)) (node (lf 14832804037) (lf 9371846808334429126708) (lf 14832804037) (lf 14832804037)) (node (lf 136905775456441) (lf 1157552658589745188) (lf 136905775456441) (lf 136905775456441))) (node (node (lf 122606218076303) (lf 981891933633462330) (lf 13288226886) (lf 122606218076303)) (node (lf 516145) (lf 7379481342685233922078) (lf 516145) (lf 516145)) (node (lf 138003676356763) (lf 8043735281518988918842) (lf 138003676356763) (lf 138003676356763)) (node (lf 2105597) (lf 1126027458849489000) (lf 2105597) (lf 2105597)))) (node (node (node (lf 110512261177481) (lf 3162419) (lf 5682236762817187397644) (lf 110512261177481)) (node (lf 12483674284) (lf 9150287705672744402968) (lf 9076843004048964386842) (lf 12483674284)) (node (lf 128107132035271) (lf 7896107275837910876200) (lf 128107132035271) (lf 128107132035271)) (node (lf 16242229442) (lf 1157533965012746248) (lf 16242229442) (lf 16242229442))) (node (node (lf 26939175854093) (lf 3473755) (lf 9076707888363561631756) (lf 26939175854093)) (node (lf 20535754804) (lf 7527109335172172431384) (lf 9224416979728653418564) (lf 20535754804)) (node (lf 114912858300615) (lf 7379508373079091216430) (lf 114912858300615) (lf 114912858300615)) (node (lf 1974449) (lf 15570313320) (lf 1974449) (lf 1974449))) (node (node (lf 32437673615371) (lf 900799095143686160) (lf 9076707889463073259534) (lf 32437673615371)) (node (lf 16845889723) (lf 6863008536317934354460) (lf 16845889723) (lf 16845889723)) (node (lf 135804250415303) (lf 9298122882434240004148) (lf 135804250415303) (lf 135804250415303)) (node (lf 67627146502203) (lf 1157560355305472038) (lf 67627146502203) (lf 67627146502203))) (node (node (lf 1319057) (lf 5756068777307456864272) (lf 7305604289999667413014) (lf 1319057)) (node (lf 2105535) (lf 9297978755151535980574) (lf 2105535) (lf 2105535)) (node (lf 8389369933) (lf 9298077857433082495048) (lf 8389369933) (lf 8389369933)) (node (lf 3449251) (lf 6051171642093026263048) (lf 3449251) (lf 3449251)))) (node (node (node (lf 42332338626571) (lf 3440961) (lf 111060070252556) (lf 42332338626571)) (node (lf 1548461) (lf 9297870665461944008728) (lf 891802891676336164) (lf 1548461)) (node (lf 50033081294923) (lf 8855401018067335692328) (lf 50033081294923) (lf 50033081294923)) (node (lf 1621361844068098120) (lf 891801246301208588) (lf 1621361844068098120) (lf 1621361844068098120))) (node (node (lf 7674638256168252850312) (lf 3178857) (lf 135249460641806) (lf 7674638256168252850312)) (node (lf 7986405399) (lf 7896134288639582126104) (lf 9224416983027188301898) (lf 7986405399)) (node (lf 5436465229) (lf 9371846805035894243374) (lf 5436465229) (lf 5436465229)) (node (lf 138554707181748) (lf 1044917583901630486) (lf 138554707181748) (lf 138554707181748))) (node (node (lf 837756402579759250) (lf 900827138327379996) (lf 137449020801046) (lf 837756402579759250)) (node (lf 12685107373) (lf 7822320292945868685340) (lf 12685107373) (lf 12685107373)) (node (lf 8120901719) (lf 9298077847537477845046) (lf 8120901719) (lf 8120901719)) (node (lf 1144052860663316666) (lf 1157552660737228868) (lf 1144052860663316666) (lf 1144052860663316666))) (node (node (lf 161631833489447) (lf 6346391609265000529936) (lf 7453367393773962166294) (lf 161631833489447)) (node (lf 1614019) (lf 7896161313535881281566) (lf 1614019) (lf 1614019)) (node (lf 8523604059) (lf 9372062992111659581512) (lf 8523604059) (lf 8523604059)) (node (lf 3522833) (lf 9127477256) (lf 3522833) (lf 3522833)))))))
set_option maxRecDepth 524288 in
private def p36778 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2dae162850f01d916163de87c11b3a1f0c3df864d0c8e1aac5b585850b12362c6be840f0a813666162850f0db131261ba878c96d71f0c3df86ab0d5a1ef432383f307ce31245b5809f03493126a1287bd0f8236743e18d990f7e367c3d9864d07e60fb42f1837b0f1a50bc49f83cb065a0cbc3ee8c4915b6243c0a886d900c2142c6be542f86f6178c39b878d285b249ca15c941127d50a641b889191c62242a13c7e5102150963e187bf0d5a509c32686470a821ef43e08d9d0f86366433c8c490f7e0fb41f39424a84f1f0c3df86ab0d5a1ef46cc87c11b3a19dc6be867918920fb41f3840f284b1c04a11c1eb05e1508620488898cae2224a0fc93311e5507632683f307da05340108150a8370f9c1ef886306c950661fd80770929231e29687d18002231c48687d0a82f19a436454158f861efc3de86c90cb21df2a09c66b28055046328864d0032004423d540f808220ec3f3c9330fcd4e1e42293870851503617d9382a81700bca0154098f861efc3555407859e07ac1274b45a80e0dbc1b58b44a80f2cfc1bc8b78a80b1ee42bf85fb0c6d500e200843aa8034f5c0cb53ff8a26003c9ef83ff08e54ff61ef863f039505ce0b9800ea7f7076c0d053d18c6e4f4429d53f98c6e4e8c9e488e4a7ef0e1c0ed817503414fd64a5894d12794fce0ed8381074a0fd29f8c6e50cbd4f861ff85130c224fac9f086550936165c20f53ef8c7e19041fa53ed881e17b426753eb8bca179c20f4ec19d823afc1fa53e9893613f29f3c87d07a94f8628993e10ca910761ff841ca7974f2c1ea53e583d609629f1c6e30e4d4f8622c84fca7bf1004217800e8e531ca432c872ca7bb197400753db8fca23c29ecc20306211f7e3ef8928a7af18dc40f894111cd307e62483a1183d14de2e88536a7ab21f49e9c941109914de2fd857b0a4a18dc29b93d191ce23364a088cc91db1f8c4768636a79f18ec27e48b991de22e29e6c31f0e160f549d193cb90f64f264a6894aa78f126c2e24801926a20029e2d2930b5e4a32434c94110d14f0e12b803108f14f0617583d510d2250443e53bf8b3a1d229dec16b118a205648e88149cef39e473b83f4829f07740a7864d07e921ae495886aa7771b9c32f414983ba05220e2c1d903893b167618ec507e94ee630a85c4a76f07640ee8a64a76b19b432f414f83ba053a9d9c1d9075207129b6d36d10794eae45688c4913303149d58898a76319ac32f53af8cd2197a9d6c0c5107f20fc9d5c91d0fed4ea620184a2a74f1ed4302879ca74b1e7c334872e90e3253443844ad88fe12b2219c40108654e8e3da879ca743250440f539f87aa244c48a8880a73b2504487539b918a4e6648e8936a72f0ffc22d8432a72b09e405048d5929a235245dc94d11754e4e9aa81fca72323d432b538f9082200e486880298a716c49b94c518ca20fcc1f8809901f91d4e3df87bd0ea61d543ad875f1c65312e3e187c118a6312c33b8c508ea71efc3de938f1ba21d4c6ed538f8eb21d346e7538d91c622729c5d3371075388e3e187c11c451f6e3ed8844a713211421593878fb6227a431c7c30f821efc3de86470c7e218c37386690ef61df436487250e4e16941a385c509a2150c17984eb05c64d444308f910f971f2c1fc9385912e10aa773c3fd26e1204e0d4816b018a204c3fac9350fe9218e3e187bf0f7a218c36486cf0cb20a443be834727060bf47735383a68e0802431c7bf0f7a218c372877aa68b0bf49a2933ca7030fe43e187c10d2a1a5c21e8217084e4df60fe9377913a238c421486389a207dc1ef83ed06261f0c3e09377080613cc275849b10c60fe49be8f271d6a01d43e487cb112e109c21e937f1f7a198434a537f887a110c2248f831cde005420d537d8f7e1ef417e937f0f9621849be82e2a6ff0fe43e187c1107a225c0ff842b084e085c2a6843d1b2e1a747d848639f223e6c78c8ea300ea218c3df87bd26fb0d1c9bdc6e50ef9218e1fe933d0fa7218c3e993798fa200029bbc6470c7e17129bac015001d365e3e187c10cf619f46cb537387fa4dca711c67b0cfa388a9b9c54d26e310ac296936f912e4db649a88c2915b2474456536b881a4da644487c70f8b1f1400048398fb620e29a9c7c30f7e4d4a9b3c403003212f420f452b87fa14aa9b2d32911814d5e3e187bf26ad4c7e000931f03d14d8e17e93618a9a4d429afc021001d4d7647188c891f323e432b535b8cae14ac47cc8f926b32434463535784f61ab29aac657107a24d447a535389761aaa9a8c3fd0a5a0b8c9a7c8c911c621929a6c21f03fd4d2e17e93338cae4ccc17153498032003a9a3c83d0f962184171534584024c34430534385be21849a0c7cb107a07fa99fc2fb1e114cf617e82e2a67723e432b533990be4cde4998830a66b0bc437d47ef92661fba999c8f92663243443147cd923a1f32997c0ef003e035268bc70b1a2d4c469888498915f238c457532d8056003a3e7c497115a1f3c995c7cd00014c4698888ac915322a4994c93311114c9e1fd8656a64b080498bd31710791f5e32b88fb0fab1f5c3ea8000a647009c007532180024c7e41889330f894c7600f800ea63710ac98cc897262f1f2c3e4c7c900014c5647a9313926a225a988c7cf261f23dc32b530d926a20f2985c7c30f7a0a943654f8b87f20fec7c5452787fa149a984c20304a1) (ReplayFast.packedGroup 6 0x38b439a8ed90b123b42716c7bf0f7a1f0471d858d03a624bc477880f027d38962b78e268e67117401a81d30f7e1ef43e08e3b00aa1ecc02e8061148a3254162850f0cf23ec47cb85891f7a1ccc37189290df224ac20787f91c12021407645898f7e1ef4326863f0e0615342b68e268a17142c33b8589286d37f63e087bf05ca4e7438087bd1c76015477086771c02103ca044dd9862a37422bfcf971f623c0c2a78e268aab1f043df87bd0c9a18fc2b7857f1b3e1ca42aa4dd18aaa367a647c6e318af198c32f468b8d16197a608c7bf0f7a1f0471d864d0c7e0fb41ef8571062a389c2c28709021e3c22521c5e31eda290c3c64323864651c25d0c401002a117420d45558f7e1ef4a2b85551c4d2dee0ea832f0b1a04eca2e8736966f178c1bd878d0326290e4a3882391de208a20ac7c30f8251fa191c32304f610523eec6e30cbd15560868f08882b0f9c20087c10f7e193431f83ed28121554339865f0dc60bc438084152739155620087c10f7e193431f83ed07ce517c17885550e021bec9ce8659082b103c20a8439001e040c2b8432387ce0f7c19183650f8f100421dc6e527610c8e32383e707e6068c3de8a4306462c5c32c826304ca099ca0484a508761e2413d87c68f131e245d08b7b02c62cda21dc4010ca2191c31f83f307be07249fe80cf127e10ec21b84cf024e104400747c78f861f047948f0d1e3e0ff43e38f230d2e1a5410b843d08b650f478a47c78ea601543e087bf0f7a195c47987c71062079410b86790fba38ec3ab8e30974713ac9d447898f122fc40ac8dd0962f10049d84a438f7e1ef49bd43238c8e18fc2e489db09360c8a4edc40109d6127a49fc40109da128a417c7bf0f7a1dfa3f2c7e5105d1b669cf86d890fb117403347dd80aa1f043de8dd90cf2315a3c4c15d02ae303a2aac6e328c10c8e3e187bd058319ac364414f9eb60bf47de40558f861ef432383f307ce51f402a81a517450156328947d0f7a1f043e18e3707e20f7c1f383ed00aa041c160814f162e0cbc2c683f30202290c3df8e3906f6178c0e987b30c9a18fc3c6893f0fba239c49387350e0615c471285510aaa3a2473280e50c6d0b063df87bd0f8638e41bd85e30f8238dc01a82c106462c5c2c687888c0f074c30342c180aa041c3e187bd0c9a18fc1f983ed07be054c0e48c1102b20b04716478983a60cbc303c13f103e064a2bfc3ed07be0c44338831486470154083947285830b040a68b1685831ef43e183df0c7e015408383f3039230443df8e390f8238dc3d9864d0c8e1634197810b1c4a15c42e387030e960dec2f18789285a1cd2090c107020901563df87bd0f8638e41bd85e30f6601543ee893f0f19046e024800e822f171c25040558f7a1f0c0e987c11c6e202c02a8b170b1a0cbc09d40558c9a0fcc1f6814d28fa1ef43e087c31c6e19441f983f100aa290c080948900b60174a4640558f7a1f043e18e370236389408b832d00aa323a08bc7bd0f86046c71287bd0f861ecc49387c11c6e15fc32683f307da054408b94850e6d045ea0e87bd0f821f0c71b857f13b61ecc00794870e6901561f983ed0c9a0544a0e87bd0f821f0c71b857f11ce1efc71c85e303a6276c3d9806100aa37f428686370c0e304408b800e82371ef43e1887d0f7e38e41bd81d30f8238dc3d9811f0236048c0908c110b0a0c8c1cd83d50f7a1f0c3e08e370c9a0fcc1f6815129160b04521805b2912523634e8ee085831f0c3de89db0582323c02a800ea9171f0c3de805d00c2290c1608c8ea913016c02e945aa90f1ef43e087c31c6e046c08c8e250e121612a42c05700aa516a424c915109151a60ea9468a7c71f043de93e290ff0f5409e887f101b24ac406548390fe0f52a40c64707e60f9c0b681a0a8ff199434b547d850251c29ead3d507a951ee3e187bd0cd61b2aa3cc661270151de3de86c8a8eb075409f80ed11a3203449587f88fc714e43f188d090df1f94437547387e60fb4326814ca7af074c0ac860127ae0652a2ec92f28ab23bc4074f7788863e0c2a68f769edb0dec0cb4e5ba8aa396c7b684491efd516e3e187bd28b619dca2e545b8f861ef4a2d8dfca7cb0fc41f693e4a89b19e4a2654718f861efc356546f8c6e03a43f088eaa8db51ac47247fb8c6e203449588e88fc31f843fd546b929a209aa34c13f103e065aa33c71128cb218448dc9351235518e1a99332a8c31f043de866f0e4d517e3e087bd07da0f7c18883130dc619bc2b58724a8ab396c2279454a8bb19f4647545b8cf23192a2cc7bf0f7a1f0471d87c31c721944326847b1c0219dc01c8e6aa8af1f043df87bd1c761c247135455888a3e5a99fd33f1ebd4cd632c9334a8a711ac20d5429a852079aa28c7c30f82199c12086968fff1f943ff544f90e22492a26c0371cd5512e33c8ee0a62b4c5432b539d8f821efc32686470a821c02426d39d109921a6175886910154f0e328864d07e20fb402793c2a89319441f983f100be0402a23c7bf0f7a0bf47e2877d288b0d8c43154438cc21a5aa20c889081950fe4798656a87b1024a1dd42903c9207e40f89411015244e3f08912a8731f0c3e0869700c21a5272dce5f1cb6110c73554378e6e115449688a3922a228aa1ac047001d50ce1f883ed04a2095ca18c013263950be33b8ee0a84b040c0074d9d854a08526bed3291129)) (q (ReplayFast.packedGroup 6 0x33b46c78bd91b1a0e8415d81d10c0206d414a882d11de216a688c3df07da0c4c32d94331bb634446d28c451eb63ef4781933d10c224d47cb855727091d363348eb91d460fe474e87bf0c9a18fc1f683df06263ad417e85850ada3ab42a68d930ea21d349994dff85224e0a6f7cf910aa23bda6e9c54d0aae3bf263fc7c318fd369671d8ef305fe4cfa6cbcf971f7a053c9b08fb09af330447164d1598221f0c3e08c8d0ea2312c6e9867d1b4932363e187c10f7e323267ecfb50a9e3c2263fcc7f1c4637ba608c7c10f7a0154a2d8c110cf637fa67dc769273614b2617c6790cf633f2615c7bf0f7a30c4617874f185530b668a8c2d0cfa33ea688c1b9004e34444534d77820606e409a475587f24c6a02cc7550eb6016247cc8f90a5931163e187c1188a365c6bb86791af138ee17e933e988f3d6c0a79382988b1f0c3e08c45188e19dc61e4e39a6aa07fa688c65b001e0fcc32683ed025601440a84c938ea2364a608c7c10f7a516c64947078f821ef46088d110e0e1c146764d118f7a1f0460885850e12344271ac02703720362716c3ed07be0c4c0a78584990319dc6404e219c3e1d447104e2591fa195a6fec70b0ed137ee009800e991b38d4646867d1bf5376e32d86510c9a11c423c8dd9803e4dd26b8c7bf0b0a35b43a78d709ba31d743ab80589b7704a42ba4db98cb6006420d4d178f7e1ef46da8dbb0e9e36e250ec8f7264d1fde3e68a0d017e28723e6c0b5016e2f1a036c1a9018a00043e687f680d701b4001806a9023074c195813e882b04fc229841510211bb6376865e99df0e2c0d24c9585a203f2609c6190ad930466778d171a1911de29182d901fd11d623a864b08ed2dee28893e896d714642f386548daf1eec36b4a458a4203f20d2c1db0349031e063817293bb0dec3c549298dce315a2c4c01528a5048e09183350b1124962c886170a261952258c4070a0a12c2453c02701a1209e0e884ff017e18dca3681b6901f160c20384508ffb1604085813a8ff3074c1bb8083032d1cce3db85db0f1916262ca814c8aff009ca1245558dce1df2285d38703fd141e1518264895b1f0c3e0866508b61a52216c4bd0145105644388a6865b1774a3442498cc21b220d0c8ef0ff905d6162850f01d1016602c86750f7e1ef43e08e3b0f861ecc1f9864d0c8e18fc1f683e707be05d401a94510342119412481a5174a074c1968b19065e163439b8929125e24ac4778911101e04f4083841528921a5c33185750632374220ac67500aa1efc3de87b31b322912196c7bf0c8e01640ba81a108d61f04326832c849301640ba81a108d61efc3de87c10c9a191c1248b19065b50e432c85410df1092603d8175006a016433a87bf0f7a1f0471d80550f660754197858d0e6e24a449587f904922dac52242498f7e1ef43e08e3b0b1a0cbc0ba803503aa016433a87b30e6e24bc477880f027a041c0d084650f860fcc326863f07be03bc02f81cd0d2e304c331810b0aea389a0d0c3e707da01640ba87c30f821a7412487bf266a1a520bac0590cea1efc3de87c11c761ecc1f9864d07da054458c8175020e2dea0bac17500b20cb422d84150cca06849ce80590c9a18fc1f683e707be0bc411b831127c615c20d0c059065a19943de87bf07e60fb4326815116321f040d0432d8f7e1ef41f983ed0c9a054458c864d0c7e15bc3e087bd0aaa06860d086e30e4906863df87bd07da0f7c6ec41758f7e1f041f680590f861a7434a86590cce1beca03947080b31efc3de87c11c76015471687bf0f7a1f0471d83f307da1934285815116321634197832d07ce191c02c81a500f606844ee80550f66194423d847928221014007948102ea040c6098e3318221c0c371866f0e6a1be43928927081e10b44a08e091c2222d428385d30959142e19683e70c8e0fcc02c81a50342054c3df87bd0f8238ec4ee80550f66193431f83ed006a00440078173290205d40818ddb182638cc0a68c11072a07443008b190e061b8c197858d0e6a1be44928541129a1014413850b03663804085845d1c490cb61f987bf0f7a1f0471d80550c7e0fb41ef941d16320cb40118021003e0734609857f1c0219dc78181090622367a2bfc32d004200943df87bd0f8238ec02a864d0c7e013c64a856f0cf215fa196c7bd0f7e507458c87c11c7601541f986510c9a0fc46fe8e01278611e464a802b289a03fc52240598f7e1ef43e08e3b00aa0fcc32883f100b2507458c832d1bfa1624700810127862914a268c94865b1efc3de87c11c7601645d28055004a38b4328864d065a11c22c4c7bd0f7e0164a0e8b1900060fcc328864d07e21ccc6fe8e0108f2162401580ff014537f63de87bf0f8238eca1780548e671efc3de83f30ca219341f8847b28b238045228e5b005603fa02cc7bd0f7e1f0471d80550ca21934399805908f638b202cc7330f7a1efc6fe8d670f8238ec02a86510c9a3b8433b86791c023254238805900be0c8c1f683e72846028271bc011001d1cce3de87bf0f8238ec02a87331c5b50bc70047338f7a1efc6fe8d67174a1f0471d80550ca219341968479064600642c480a927ca512c64a45898f821efc3de86470c7e103c25e86f90dca3b647758ed50b8616b4719432d8f7e1ef43e08e3b0b120cb41978c9500c22c622c4c45d006a1efc3de87c11c761ecc3998b190b1a) (q (ReplayFast.packedGroup 6 0x368c238840f0e0b1b8c37c4585822e1f043de86470c7e218ca0d85c70b0a3e843a98dd30e52376a2c2c0550f7a1f0c36581170d920fce14884d10dc601543e087bd0e4e1c9417985431b91045e32887bd00aa1f0c364863f0d960aac27e84d12616045c7a78f5f07e61b947888f6518a63d521f9c40300aa197a08bc0550f7a1f0c365829110c6045c161cf9b1f4233f478c411780aa4c2c3de87c30d921344365829105561d34328863f09fa506c131886308060fe442d81171f8a2274213843d26fe11242218b7b18a239bc7c18753004200546178066822f015498587bd0f861b2c148886310b61944364863f055613f4a0d826307be0fb418983f327fa193432383f107ce252c2a18585034609e408b825105851616a0d88630f821efc17e85850e0a35bc5ee8d9b16ce1d440ab8f28822f100c323863f022d3116201865e913b01543de87c30d960a4444e88e3108607f410f93571e810b0e23882c290b7216c7e04117897a045a4a5c0550f7a1f0c36582910d92134417e8dc88e9b506c4318da5188a1d347cd8fa11e320d4c4a5474d87be0fb41898da50b0a506c43187c10f7e1d344a587050aae366c3a88f0a988b311474e8f4f1de63c441fc842b00ea06a444c4c459b923a8c78c8ef700ea06a49d6820085870b0c6084ba787f20ff47c8494b87be0fb418987c10c9a18fc6d285750b0a35ac3828d6e92732f6405a8a26923f00946fd406d80ea01b242dcda7188d0b0e1618c5e8e53150c17987288f67218499e479d921a247a383c90d12710b0e3858c448577170443140558cd601520f6c2fd1889015633686690cc20f7c1f683130cb21efc3de87b303da216c3838c6118562e9c132877d0d8a30b402a810319da363c6bc8c451a2a1c2c302839d1c823e6c3ce82f51296253443d82bb084631341a5875107aa0b0c6314c4d8f8235dc62542bb9a2a1f043df8c750ea2313433c8db680ab1ef432c87bf0efa30b415d8c2b18c20f7c1f683130c8e18fc2e393a91f1635c43a98055185f085c9c94c2d9f4232047e240559c5601543858f9b1e4e3eac1a984d31a2d2e9e3838c2b288a2e9a615cc7f1ebd2e9e330870718c2216c08381ed07be0fb418987c30f7e1ecc1f3836502a6040c6768d8f1af231143858605073a39047e2879d12aa23bc41681b31c521f046168c2b185e05ec5d3470790b607b433083df07da0c4c326863f0ada191c38386c5191650546438f5b1eca37142e3810319da363c62f4c878c9a18fc2b683df07da0c4c0f687070d8a198442d8c8b282a1efc643810319da363c6bc8c5f1a1a3f040a78c92990f0f7c1f68313057602ac32c83f30c8e18fc2e393fd1b8a511c6434c8b8cb21efc3de8d910ef60d8c2d2941b1e9e3d541fc852d1192238c4328c8a9b230d1c1f383df06ca040c6768d0d1b1f196c1f883ed04a2095c6c1c01326bd33b632d86510c9a11c423c8c85802a4d7a383c6610f861ef438386cf1f363d7c7de84d11909216e0f683df07da0c4c326863f0ada0aec05583f31b4a073442d8c87857602ac1f9865107e233b45ec86c51b0602d451380fd190e342e1408262990f33b42d3c7bf0f8638a20f6c66107be0fb418982bb01561f0c3de86510c7e0f9c14886cf04c2099426884fd190e041c6c883651b1e040c68581ed1af2318462285a70e163d7a630cf971f7a15347d845a78c0a0e840a982bb0156196c3d9863f188a07e43858e411f363ed43ce8fc5129625544a688ef11ca20b40d985a718c22dec0bd937f175931863e08c608b4f1f043df874f0b4e318c64884472809364632c87bf0f7a1dec1b185a528363d3c72d8f5e9b1f0d1c1f383df06ca040c6858d0d03db196c1f883ed04a2095c0f6935e9a1b0f7c1f683130c9a18fc2b687bf1af2317c7e0814f1b2e1d3c6c94d0b8ca219349a98470990f216c15d80ab0c7e0fcc1ef81cd1b4a0a44132834704c20fb4189864d0ada196c3e187c10ca20fc47188d8f1b22314407e84a104f216941288e231b2d32161fc87c30f82342c686842b0cf24df2630cc85190e19dc6304c7f9e9e15347aa4c5f8f8231fc62f4e5ba6e63d52718ca2701662f62711c679188532062a68fba98ff1f0463f8e2319010aee33682ba9c5b24d444b8df187f2109a62fcc7f1be219e462f483183d2195ca0f8830857719ac15d4c8b868e19643e087bf1c5901563e087bd00aa38c433c8c8a9c77191c31f85c29ae335c46e887bf0b0a35c43a88d949c5737446b882fd1e4e16cc7d54de38f861efc02a8e2b0ea2372a15dc6590f7e1ef415d877d06c6218c6f18e9c9c5b0b8417286fa9bc71ef432c87bf0efa0d8c3bd87c30f7a191c31f82ab0d9e13cc2e24c7598ea19ec6f14c2b8f8230aa714c25b0d59016602c86569c4301e43e84c2b985630bc6164dc987f24e241004dc58f7e1ef46e28dd11b921d3c6e34df5926620c40f24defa61a222a6e2c7bf0f7a38846e242bb8cd20aea6edcf9107fa3e84a318f189ba73e441fe8fa11e3216c447c4c858f861f046fa8e290cfa3212616c7c30f8230b26d3c3531e4535de33c8da69a23009c6bb474d9f8a3d7c3a68f2699fb0bf43a6c35327050aee1ef83ed06261d343e187bd0c9a18fc1f3866105561b3c13284d109e60d1c1b28f8b02a63444081817d02f215d46d285850576216e42d8def1f35216e6e98cfc8577) (ReplayFast.packedGroup 6 0x1bf26bbc445085135c626887111adf1e5c3684c49989210da6b5cf311109345e11481e49a1b085c0f24cfd893233ee2a184d1280533be9ae883699db0ac41084c958dca1e443c04c938522322e36986cc990f037499587f10119320616f8c7fa67207a2454c8a9081131d61ff93f098c74e44630c91b0e1d209e1cf882698bf23b44aa490d868e2432629c8590fb1313600d841e9893134424a4b37a6ba14a2521c01b03e927763e4894da62610a24a0c52926ca103249ac45d004a0192499c5af0a5924ae269842a923b1b5448ac91311cd2436388852d0f2e16943c1490b873a4f3220ac58b082924261fe8cfa920f074ca00490183a6290a47fc5d727ad0cb62c3832c91df074c59b48118b0e2042407c505101d21f600a887c8ffb07543fe44b18bb212c2471c7b713b922963dc8c48910f0ccc9ec440d87ee103239bc7b90e6d06560e981948327074c0c9418f83a6063a0c8c1d30321065e0e981968f331ed43cc479b8f6a1e6a205c3f7081510261fb84088e6b1ee439a442587f21092214c3f9085103b60eb80ec81d3075c074413f83aa04fa09dc1d5027504f60ea813c8f1b1edc3c647878f6e1e1a3c5c7b70f1512561fd8494892f0fec24b449387f6124a24cc3fb09311b563dd86d490bb221c42e4855910e2152412c887104921e647788a4905b23bc416400190f20002433c87910cd206e43c881a900f21e440347ed90f21fb240cc8e31031201647188048fe7238c3f947eb91c61faa474c91511d122f648a88bc916f245445b4859922a2162428c91510a1235e49588d6919f24ac46748a19256228246ec94111b922d64a088b490e7250443948eb929a23aa46dc94d11b5205e48688168fe324743f848fb926a24023f4c9350fd123c649988fe8d43242c35048eb920e1a82474c9090d41195e47d86568c6f23c431b48e791d618da472c8e90c6d220e47386369103239431b43d591060f523ecc88107a900063ec8000988f1f0c02a94768a530ff4294452d87fa14b2617c3ff269106ce0e881b2836b07440da40eb83ae03aa215c3f9085506de0e881b6985b026c6774b7b8c222dea615c7c1277d2f760ef8c94948b077c522442d803210b25d3c3750e6505d60eb817496cf1eec6cc494b87fe4faa49bc51927d923f600b93948203077c08040fb83be03ea07cc1df01f103fe0ef80fe88370ffc20d40fd83be03f20cfc1db033d06760ed819c8347076c0d1449f8806127a0e6c1d9039907260ec81c888330ffc20c441f87fe107a20bc3ff082d10e62008438886b100421a4437880210da0a8c1dd02a1052e0ee814a829b07740a6449d88061272250c40309411d263e08748838f07640e341cb83b2072a3d8c7bd0f6111de0ef84768b130ffc2c4412383ba048a47bd47b00b123d62f593f691e719b498548479256211a442c3d50c6e4f6c44248c98cae37d4479487b90f60f5244ec3d5110e221244bc1b901a5216e33584f90056500a42bc0ef0149211632b933311f623dc471891d119224dc6fe852c907b03bc068455587f215342aa475387f2142a3a6c94d10ad1cb698988328c9b0d1c13382628aab16b49b844a38806128c0bd80d8884f005423c43f3854600a410a43e786c6099215dc67b1895045e43183630f7e1ef42aa405980aa1f0c3de86510c7e1b2436582ab09fa100c02c8c8f022d053e0089424822f19443de80550f861b2431f86cb055613f408b805907ce4c2c0a78f5b05763d921f3c7bf0f7a1704373877a857719443de80550f861b2431f86cb055613f498584d1174e3d3c2d383e7126a225c213844326a63d2a0a7c11700aa4c2c02c814f020619443de87c30d9218fc36582ab09fa100c14882bb07e63e5c7d0864d0e5a07f441e893507cd1cb610f82251e6a360c72f43e7974e23d41f3464d8f7a01543e186cb00b20a441a3938305e64f8a1f9c7bd00aa1f0c36486cb07e601621f3c65700aa1ef43e186cb05561b2431f83e70ea50b0e17282e0829f01543e087bd0c9a18fc1f683df062215bc396405980aa1ef43e1930b00b21b242688f4f07f21efc3de8f55185610ac44b893510c2230c29685290b4a053c17083471ba21dfc7b2414f8a5e1f043df82e50e01016608b86510f7a01543e186c90c7e1b2c15584fd0522134415d814f28f201620a7c6510f7a01543e186c90c7e1b2c15584fd022e0aec148814f00b33e6c7d082fd0402211441e8879126a23f44308ba700b24cf20a7c6510f7a01543e186c90c7e1b2c15584fd022e053c15dc7bf0f7a0d8c15d877e829f01543de87c30d921344365863f07f20aac32884fd058651c40a78c610e9a0bf444e842726a63dda3a6c0550f7a1f0c365825b26160f7c1f683130d9218fc1558d7107cf2deca0442c39f8a30b44a5414f87f201543de87c30d960a4436484d126163724215814f1296227208bc6510f7a01543e186c90c7e1b2c15584fd0806045c64780550f7a1f0c36582ab0d92134498582c31d3a0f9c7884585a632109a1f3c0751e9e30ac3aa42c3822e01543de87c30d960a4436484d12702218c16141178ca21ef402a87c30d9218fc36582ab09fa4c2c3e087bf022e16147aa83e70dce1c9c392877b0efa0bcc2a187298b4a0d1c9a843e79eaa3c447ad84030f821efc328864d0c8e18fc1f383df06ca3d942e383530b6212846f18dcd0cee)))) (q (q (ReplayFast.packedGroup 6 0x7f202cc49909a20164a014bf1a7321d9a285c5570606142a5d4cba91886042c5414b9f887a37c250ed3211d5923de2b5831291e7373c0ab8b9e91931fd406148578022215a455c5af0a5521f603c849890e74cec99882de90c750ec205482f85220982409c3f90fad1f0e99b81e88f83008c00747bf80ea204a3dec74f17e119de25e849e8ca3134c71694188c8f00c421c463f80ee3992256c279002e07c21f8c2f307e50fb617f8c6287bf0e8c3cd43238dce15c215dc023002608d403441ed802620ba08bc4010cbd01662a1852c80ab1f0c3df88f7288e0c8c21e84ad022e3e9c02a8fad0d5a096c3de8c110cee34543a882ba80ab0164200805527e1045e02c8c4709f2015432387c30f7e1ab4a0484a511e618fc26881171d3a01dc50e869f18ea378a08bc323087a311c268863f26ae23cc25683f107da0944a0484a50c8e132c47b81170f861efc356825b04ce19dc608821f0f82312c34f836f072e378c431815306aa21c4439893d129e1e2c311879a822f0fb41ef8f2f1cf201cc50e869f1e8a045c18981ed1e8118fe02c8c4709f213442568eb100ee1944464863f1439194602c8c4709f212b475888f31eb64d5c1f883ed04a23cfc03b84d111ee0a443e187bf28121ab42528c510ca222ac98681fd1ca6009443e48c9895a37447bf47c187f6232233dc21f03f919de21e87c10f7e323433d8677192120be11a81f0895b0c8c21e80550f861f0434a43238c8e0c8c256805886470c8c3238fb1288e3e9c1fd8055281231d425284cb1f823a3434f85ad00e61f3a328d4471f4e1254249869f0b4a20bc7e04647a88e1f0c3df86510c8e51c4a0286aa9ba3511c7d387c30f7e129425386b105023a3231fd4471f4e1a7c31f8fc099134d6429547bda6ae0fc41f68c88864723dc3df87bd1ba20c8a717d41105c10c8e19194711bc7099c47b829126ae23cc7a28f651baf087c0f28dd5a71607f26e8c6e528e2096c3be4dab87f61f3a31fd4470ca2191c31f9409105e133c2e285a786c6342a208c2171f790c8e6d594470ca2191c02c83230b4e342c6ea8dd1082250226ead3df188d374626794088b4f169c47b4c55804a38da191c8f70b4e511c3a58e3b00124d5c02c867507e20fb4685832318aa3226479825098ab1f0c3e087bf191237443a78dd51bae19e462a4c898f7e378c717867919121d446274e2f8f821efc71787511b9936ae3a5944711ee1efc3de86470c7e51c412d85c3289637446d5544b8f7e1ef46d18df90ea237da6d5cdab0e9e36a2a23d44700b137f66fe93a8a89306940c0544780aa1f0c3de84eb0d91511618a8212a87b1294204482f91ee1f0c3df8e29105d50e643282e2a86f1c1c3b4543380ea1f52a17c0250871508e1408260a843007400748899112102aa0fd42b110550762d6852ca837126c2e1541585f64cca6c7c06f1b1d321e0378c86a8234d3c29554078e9a0a4a9a0c1e5268220caa02c281099d500698b81fe9c5b38b445553fd846a4faa9fbc44306354fb6261849ea7d7008c10853e988864f8a9f2cd7d1be14f8e6f893db9e2a2252735c4432841394e9ed8e6b043e394a9edc21d04523d6a9ecc3370e91053e16580fd029e03fa1e5c1d711ce23943f0880d01d60f2c09f53d78be20e040d153cd8036106a9e5c03104294f0e1d981caa77f018419f8150a75b10f434c539f81b2034c9cec2cb02014e6e398870ea72b4d7429653898aa214b29c3c01303e94e162a6842aa70708dc7d0821303e60cc41d683149e07070406c4f019e063c041fa53818b2a05429bfc5510a514df61798212a6f702dc075537185fa07fa9b4c30303fd4d86330865ea6a7187c0e5534985fe0b8a0b3d379102e059a99fc1c901b14cd61c282c707e94c9e33584369eab0fec7aa4e899d123a1c1fa531b85fa07ea985c2fd05bd3f1610b81fc9f7b0b940f94fbb83fe3c2e10b8f0b03e53e863338fa09f6b1f7c39b4ed58aa23b527d5c54d08513e8611b82109f374f2c3cd4f978672095a7c8ccfb12653e2e16c80d49f0716942954f77887a150c21c4f6d8a8610aa737c031005644f2235c46b1cdd3d7e00880fc9eab4cac78888ad18913d3e2728eb89e970044034445f89ca117c21b431ba876102218bc31b07b20c5a79ac44308113ca611281fe9e4f116c20d4c49887a3122791c51f0b2e11c278fc01908353c6699b8eac81e303c40504f15a6521022786c6671e193c469b484089e1b08fc18382129e170b9416f4a1d892a22b450e4f09887a105a77ed38d08513bde0c081db03361952779c5950ae13bae20f8ee18a5e14aa76cc0311c613b5618181149da3005422e841c9d73115c21b4eb58cca116c21b4ead843a0792751c52f26b214a2737c015083938c63328e309ccb0fec3ea4e5f805600bc8844e5b86060802720c801022920b641683d49ae3134471a4d6f9ae210aa43bc4d11add0c06416887685ef0c0417b88849c63116c21c4e2ba62a10a2711c4a50a5e107a6fec5a50a5937d61ff865e9bb710f4297841c9ba71c3c33e81fe9b93110c2144c5f98be1e6a6e2c44908512cde59b86569b6f10a49b785289b4f1f5443282de9b4b06e4453436186660c521adc35b06c1366e176823303e50d861b083f49b3317dc1c681a49b2f249ca15878a9b2319b414f82310421363e06e808c9b07134c3aa4d7985ca) (q (ReplayFast.packedGroup 6 0x1dc401b83e507d6005c1f783dd1d8255447638005000607640c88bad1043093c56e81df03b220845df8bf3a8fa3a4a5dfc1df03b2076c03a807701623af47698bf32abe05fa410c1df03b203445df80af1d25064676383e507d60fbc1ee8ec103be07640ed8add015a05547498ebd032203440bf882110a2556418d8377057e09b2aacc1df03b6129412d80a695bb0fdc0ef81db0f8a3c4499b84a52ab207923b8ce732aa23b1c0ee81db14a60764537877102aa055c56e80032ac20fdc0ef825b014e1294788556183ba076453781df01a22aacaaec0b31d25528e0ef86490986528a3b8c00503b607647398ebd02fe06040ee8a6f14a65544327864103be19242a08ae90bba064441189470ee2170caae80b3016a2aac573955f84b6126c05347718e961dc44718aeeaabb076400181df1d2613cc069555b8f8a4cdc0ef81db1e2207a4252955984ce029aaabc64f0c8219c433985748fa71f4c17155558e721a6aaa9c64f0c92150261ec1df03ba30f456680371449554600c8e728103077c0ed807f010227eaaa7c44f08863972358c4c30d621dc4250554d86720cc4109554b87ee1f52aa4c017051a07d2aa3c5e50c1e1712aa2c5b10a59550e0bf95418bd60692a9fc465004a10daa9eca0b021227baa9dc06900c61644290865491a3197437c86fd07120ce41fa457791a203aa2b9c5770c7615caa9cc4010b2215b2a9bc4010806144c27e553587fe100431e863b08e154ce19982c90406095aa98c621039954be0108134aa5b0fdc1fd92c4aa5716c42954db9897a36e2144c5970b1e10e2142c28b050a0fd2141c28305120fd2a94c52926ca102aa93c89112055496276849eaa471e3c3be55218cce1a62a8fc67127755476279849eaa371f9c020430d805a0c3410a55198a9e14a2a8bc0f91b2208c4168800303e1543e3368023002608d40f693fd1b2207cc157950f00a9545629080feaa27005c261828d0149544610983ad06620152a87c0230026543c19d81f2aa1f018c52282baaa1b0edc31081caaa17145c08053e3888a4f8aa84c26304ca09dc13882a107e9535e13c94d6aa0f1afca82c27b04c1540e13d86aeaa030cdc1fa54d7a9ae0982a7fc6e3275d53f630987770f6153ee1da83ab04c952261d69488a9f3006ca7054f78c3a53d61d887b0a9e718741d587b0a79b127c00d93cca9e3127c9d48437280652b630794aca9df129c20454ed84f61acaa6fc61b2785535e1548263002e09e425694d729be07d2a75c3630d8e1dfaa74d41f0f15539e2d6852aa9cb1b6c35654e380065386131826103e207d4a6d837d29c1537e1be94dea9c30e9ca6fc2c907e953762fa81a4a9b707d419c81f0848b004c12281f0a9b3113c20454d784f2005c256833903e94f369e684f31e8a1282a30c03128c1535606e8040a99b004c11a94cca9a700a433682b1042953463f68040a99f17b432a54cd83e20e140f954cb8ad604c2a64c0312805531e13b8262a98b0a94a5e54c38702098a3f6c7ed112553062228408a79719cc9e554ab8b5a52aa9dfc59f277d527e15180290cda527c28354bf8cce4fc2a5ec26506fe0982a5dc29905a70b4c13054b9854a0982a5bc357296b05fca59c38b04c552c6336824127d552be33686d0a95b16445b554ab89324eae9d5852ca9530a941f354a784fe52961ac8262911b22344569418a9470a0468580a702ef0e040bb93faa94312e422c8654a93719cc018949aa93f084413083a5293b0ccca47549b84220ccc13283a5292352441325499875e04a430d81cca92f0a94336949528be0ea40e68261005a08541088307291d525630f86210da1524e13e8262a9230984a47c2cf06fe0fd2a46c2a30052522e3368210841b0834a44c3a504c9521e1388260a90b00a4a3e548183be07740118013046a018aa3fc1df03b251f2a3cd479081951f615180d09f7b19bc7de547b894a1032a3cd3650a5551de2a78ee6a8e708740fe94719e3220ea285c3f90a1551b622186831be2518e9c68902a8c319cc21b545f854a0992a2ec61b038d516e08a842b100e227aa12c02128495166334879f0e49515e1d4861502f60722988c3fb26211c26986931308521c240ff540185f6500242bc0ef0022215c051838b27f5514e080945185960982a26c5930e91512e33093f0a88f160409d543ba7a609b2a08c11d0299502630c83b10e421ec29f9c4bb093d4f862d093df868605429abc2d902014cd62c8859f02614c862d0814c9f8300440d24fbd805e15aca014133903e04ea097c12f001204ca7d8c6e7275d3eb615294229e3f132c78f4fa784c20e9c1314f7f8cc21b6c3664f658db61aba7adc23f0612084a02ac05526693bde02a8ef686b701541ad4b6b80aa2daa492c05512493d1602a93e09e8301549f9465580aa19521fac05507e93cfe2a684249e5f09d41304eb180aa0984108821504ea0ccc1fa4e9d894a3a36268849e9cf3085c0fd4e65868e0992729c5a5275123ce4798c0c96f305645bc4e3b80de1f52716d4290815378e2688df09ba3085c0f94daf87ee1f5a68ac26704c132462d78daa991b18341d18884965b2cb40848a5a97774f243cd4b8b97162fec0ab8dae976b2c745dd815d1769318e077806498a3121c3eb4c4b86c6098a623c3fb0fad310e3f08820832b0dec2f181951046251c3c54c11844a) (ReplayFast.packedGroup 6 0x2d625cec1d903b62e725afcd9703b2076c6b68bd502b22d7aadbc6710cbd55e63cf9578ab6b19846fa55b389a24c42680c4010fb928e60ef81d917fa28e40598d00ab631b6c33086caab5f13cc9d455ad858a1b5248ec2c50a1e2472ad5c4c3094156a6789864f0ca627ec056c4730159569e39c8694a7ef0a949f553ab8e721a5a607d3ab092d1ef610f93f68eaf1ef43ab8751181d1ef63de8be89b2f07640ed81831d7920a6472880d027d0f7e4978736835f18341ef41ab9b2e1cda0bac1ab0a1e0b1444283d5031a0684a2a8175035204ea0d5c2c5035e06ac414439b937e07645f481db07460e6c3c4959f1ad9566ea2a858b2b3556960ec83270dea2f4aacec1d912921bc4ace558d8c9e19041f583dd0e325632ad1c1d9132a076c1c8839717b6567c3c455a183b2055c0ef8a0d06da193c1f586f30e92566460686750f1625144898b66ab3f193c32083eb07ba1c6cac6d58d0e9156763c58c0cab3700e409f48d791ca156e46b855a96ef07640ed8bed02b22dda5bcc1d903b62de2605c1d903b60774528815914d92e765ce8157181556660ab85e3181929760ec81db03ba29e40ab8a5c905b0424190882d036d565e0ec81db0eba1d444794bef83b2076c3a78b7996f22fbaacac4bd003219dc25095251e8a106aac9c6c70f0532562f38c94ab231f442954b2583a6075c0e889f700ba2c927abc60f0add399e0ea81d10a9e04420b3c1d303a2059a715c3f9088638aa727cf571cce087c7274f57843a08a47ab558f8bd6068aac6d44b0f6104a6094958b8c3607227a5c0fd1e9603faac4c09f29b9561e1688100ab0b01d400055838a7a14fc32a558189761282abfc8cb0a5955f6a0994ad264d55ee5ee85170a461b3aabcc6e70f0555de2508511275155d6372878f0f0150be22e942eaae722c424c55718c421ec2ab7c2a705360fd2ab6c6f9067a1bfa063c2812846342c1ff84cb0032029406380a883d307a4ab5c64d05c155a622c841caacf10242408df0aacb004498e544187ee5102ab0d3f30c221282aafc6631be95576372878f0efa1b0c32f535b87fa4d6a760c02b01a50c061ca8355060206d2040c6490c8202042e285c31d82554e15583e69e0300140514ec181023b4c03b8e92973f2e7c03780771d052e7e75280731ce1020676b864f0c92169476284d10936554caaf852f010214ac46193130a82104e5cf841a8103169476b8ec50936554caaf852f09a2100c1f583e507de0f7400180052aba3b042098015010255842a78c431c8e323c2248f00aabf3b14aa984d11dae1694aaf8003000a5574773854f1d7555760ec81dd2aba04b2ab1c2f326a1557e762849b083e3b06aaf955308423b1424d864f03be076c3298ec10146004423980811d8e1114722556188564dbc293555f89e63b12349c69308e155762a18ee6aab7077c0ec9484aab313ac75055539d8a55462758ecc91ef0fac0ec83dd03ba00bc09588f70259528ea51806f00ea39d2a51ce7100e23a52762cb491d89505e3cf9416a8fb08041718e6585223992762d3ed1d833a4c0378e72810302040564e498aa24d4271fc3eb07ba0c5263fc12b025e00bc2b64c438a9a153c7834bf38806323a516c1df03b2076c0ee8a2c977f39fc0378ea0975b153c17d935096fb10f410b869a945b2cb403e953c8103077c0ed8081145a01f45be4b4983be076415584f301ad2ce60ef81d915bb00ac27680d28273009432781df0ca60774238813900d528ce1b2826294634e2c0f249fb9e2e1114724495f98fe0b82410c4450159207615580d08ee30bec1004227855609920d8c7390df506460c981b328d6207209cc3eb07de04ce12c802304a102b60ef81d9015a28140ee89e903b627ec7398011002e5544002800307d60f941f783dd1c8a38fc7638ec1032206c4aa98139145e3aec2ee8587025604cc410822703663af4306817f0ee228d2113c1df12be076450281dd13d2076c4fd81cf02aa2b74aad832b044e0dcc414c13b101a520a410c82910564e844068197078a04ea3b8c72129f904ce1dd83bd0266065a0d8c1df03b228140ed89fb030228cc0ac8ebc8273000c1f58e7307ca0f741f780171d82004472280ad2aa23b1c3b8821d1d8a089c0ef81d9140a07744f481391c7e257c0ed89fb039e554c51785dd1042556c1b9819710460f540d88bf2904302b4aa88e7300060fac1f283dd07de005c76080111c8a3b1c3b8821d1d8a085c1148edd0cce084441082b11d25289630683a303692086739807729463b4a3b8c1df03b228140ee89e9021228941f283eb07de0f747608a1315ba093c10180d1143602e4749419183be076450281dd13d204b4518810b1d7502b67398011002e5544002800307d60f941f783dd1c8a3b1c7608771006e2ce40c8862b0bae1774716886306e60afc4108add015a05540748c43031d2086722803707ca0fac1f783dd1d823b1c0ec8bad10422fda0c8c003000a39cc00b80110ee22ce4722803707ca0fac1f783dd1d82554476381d903b62d240c8818117ee3af40ad8adc9693000c0028e73002e00443b88b391c8a00dcaa88ec707ca0fac1f783dd1d8207640ed819103022b740aa8ebc9673391401b83eb03b2076c1f781dd164a2ce41278b49040604ac5b081091d752d260ed81d9164a077c068955d1691064673980111c8a))) (q (ReplayFast.packedGroup 6 0x7640ed9575131e56f43c485ff03be280c0ad85d701ca302c197858d0f722f8c0ba83c70d4e2ed41bb808328d10f1e0ec81df1406073c5f5850f10510ef609f81eb8a76062e466880a82eb07645f18be1131a077c501858d0f72193c3298035006e2eac3ea8f1103d60ef423d8927081e233429d8be481cf55d46cb80ed1816077c0ec81db13f225ec5918161031600e45b680e70ba617442d48b6f1e2205d45b840e781da365c0ec81db1646077c4fc8c0b031605844bd87d5007200dcaba897d2b7a1e241d1860101ca0cbc2c687b9039e039c1de892f126223b444e85090a1e2dbc5ba86a70d462d121dec903065e16343dc81cf0e6e247434140e783b6077c4fc8d9701da302c0c581d916461804072858d0f72073c16282bf01ce2dd459f88ed0d4a251c5bc88a50a05062e0ec81db1b2e55d44be95bd0f1203b4591860103be27e40728c0b065e16343dc81cf0d221b645ba818b078e0afc59f86a70d4a2dbcadf8b788317076c0e78c0b03be27e40ec8b230c021b645ba83a3031614241de8e7316dd1b66162850f03151a460ed8d9701da17542e98b7916de18a635482628a07076c0768d9702b225ec0b087d509ab2194170418b831618dc3ff80ea877b077c0ed89f9039e18ac2848b6f0d4e1a8c5a28b79113a25243c541eb83b2077c50181cf0cea1a440f543518072143441441eb922a2faa072c0ed1b2e07ac0ac81d902ba2fb44c781db2aea56f4072878917de3ba20f5c0ed1b2e30240ec81db16ee058c599418da9fe1d220c5c1a9035a1fec09e40ed83b603b45b98d9703b22cbc0af89871312062c3a595bd0f121d6c3eb418baaea3ba20bac40f1f0d03b66cb81d902ea29740ab818d03d6062c1de83512b462e742c680ed11e656644718943101a04fc6cb817502ae07640ef8a0d14ba06340f5818b077a0d44076959911e6238c4a3959b17ee25144898393178e0e445ed8035006e2ecca9986750d222d9c5cd40ed9b2e05d452e8157031a07ac0c595a3173a16340ec81db072e1e241c98bc707222f6c0ef8a0d06da073c35e8b9b0a1e03b45da86a917f602142f08503122e068445c88ed01d212bc26a86c717f9140e0ef81d9141a0e6e28795ac81db143c041826d10a64f4c0d0890f01da1b5c01a80370cea54cc5d941eb83be07646cb817502ae28340ed87bb0f6e2e6c60686a30d4a2fec05380851c7906360ef81d91b2e05d40ab8a0d05720b145e38b9b0d7a077c0ec8d9702ea055c50682c51736076c15f8bb50d4e2fec04286a511e61dfc3ab8d0b1d21062e0ec8d9702ea055c4ca836d14ba073c0ed818b0c5216042c3858d180e30045ce958d2b4a1e2444e959d0de2565a0c5c1d91b2e05d40ab899514ba076c0c58321065e0c9c5ed8b9d17a6567c3c486f311e65664acb88e3128e24f49e4818d0c0a301c38e8dcd2b422e6a0c6c1df03b2365c0ba8157141a073c476850f0f322e6c3818dcc8317077c0ec8d9702ea055c506836d14ba193c0e781db0ca61f6444e93e707aa244c4a493a128aa566c5fb818b031a07ac44295990bc217745c5813f18021a8c01a840f173611ec33a86d883d7365c0ba815703b2077c506836d0c461b545cd81eb11e61e2c3ab86bb0d7a1f345fe41eb83be07646cb817502ae28340ed86a50ff22ed20c6c1cf02ea0db49f3818b0fb2244c3f081df03b2365c0ab8a0d03b603a40418085176a2e2c35395ad1735062e0ef81d91b2e05d40ab8a0d06da076c284850f17162e6c3538bb5010650ea0bacd9707d6077c0ec81cf03b60f740ee89bf17d22b8c515818b03d60e6c5ce87b90b1a55d4ade8789074618340ba8dcb031a36d435f86b719e61f7415c80b30fb220b442c8b5f052e07dc189418d839e365c0ec8be903be28ac0ee8ae307362e743dc858d03d6062c0ed89bf2aea56f43c483a302ea372c3068503016a063415f8cb90d4a23cc2f188ed128e1e320c6c7d9110a1f840c680e88d17178c3c6439b9b2e0e6c0f5818b03be28ac0ee8ae303b22fa44df81cf03b655d4ade87890f6a1a2c6e582c502ea22743148587129236fc3c686f11b9d1a2e4df95b883d7062c0ef8a2b03ba2b8c0ec8be9137e365c0e781db079e0c84197832716be2e74697959f0f12183437986f511e636fc2f185870f1a24044a38083010a23b465c8b8b0a1e1a9c6e5418b9b2e0f141e3837703160dcc1bd8cb91a5e373c3528dcb03d6077c515850f03ba2b8ca3a85870b1a36fc37a8b9c83d732e469781df1456077457189bf07d60fbc01a80370072313c6d181eb04b21bbc34555c1919e14eaadfc78d0a12507a36cc2c50a1e1b62adec64107ba56eea7f87b09ce71a8c5f749158a1e24545b347178a12021444188b5095d03960ec81db1b2e55d4add8c0902b2263c38b87890bfe1ed40ef8a030bae302c0e786f10de62f940728bca9813365cadd8c0b2aea077c0ec81cf03b625f44fc8b230e2e18043c487b518121bc43798b71169a1744072c587064e3ba42d985b11da614e4ad588d3119a39cca13888301ca04fa604c1d903b62c8c1d1860116f22fbc2ea8c090f0d56eeaba8d9703b2076c0ae816312ee1c5c3c4875d1dd130265dd893c973707640ed8b9b02ae3022adcd4ff1b9b193c1f586db0e911c5e32083dd0f621c5c3ee4b9d9b2e2e746e648f39b2e07640ed88f29adb09ec12f4bd582ae) (q (ReplayFast.packedGroup 6 0x77c0504b21870e0e1459083e3070e0e1407f80a0a6131fac41b4fb9893e18442e34fb5847e083a7adc23b07e925ee0e8897a9e23110c444c3f711113c363968df09d234d3c29448f591ea02a2739c4c701ee029271ec7d71bff227c44995669a5f11144974bd58942127c2d284d10a5a4dbc2124bd387b60fa411d944497970a8410a4b218152147405044c1874a0fd225bc4b7098105660ac8bcb164205745e94bcb82c62f520accb4d1a5e05645e54dfd87024fea6e7c3a7042934863cf877a9793008c10948ff8a0223fa55dcd211792042c55d41c78c2a071a5e8cdcf17a204245624dcf821e04345354bcf9586042c5e7428f842e0bcc1074287851e0a1c1fa4dcd888a390a6e5c7970e4d36d67528da3854a238a6cbc119001d360e20689f90a5533ce3cf872699db16bc24b4cb983ce085c9be82de8d8f15ac3638fbc991b13ac9d4957d093d318e1fb80790fad317e712883918bd2d7e5af942298bf0874756882f272531462a689308b6f16dc2504c4f906e079a616d3d504d930362f285ed0941302e60088cb126530266859423180f0d1c6ff4c0180f200025fec6130d912fde2d284a097df138425b849e97db4e345f5d35d17d310ac5f1c4d11bf9173610f84430816222c47d85cc97c3110c2058d7d1f552f1e9f2840a976b098414881fc976700449af4bab843a3ab40fe882f84ce20ba5cec3f7288231449ad4b9ba6da14a25c5c799165654043c44b3196620b7a5bcc02508ca10e2243c40d090e14aa5bbc56b16eb00bc21c4b73888619ec6f7840a96df245c7124b6d890a1224ac84b6785e6150c3cc4b5f852219ea5a2c5ad0d3e4d6a59fce2505f62cde3ed9333166b39941004b3185e61caa597c2f30f311ac668593ed28460a0435f86b08d8f1b1c3974b2b84fa5292594c3530b624d42260c4c10ca92c8e2e380e4963f0d4c2d88e2e95c752b49d44a5d89d64fb2515c49f275212942d2947894074d6ca2089f98b4a26fe25284a0931f12944c6c43d125d261e139829d04c125f62a78529118623049899329081a3a74215497b8f6a3232498c3fd166d24be1fb8f1092171ed448543bd8b0e0ef248ec0771b0510560ea84148a070afc2814919aa2e5204a87445788ae5282480c37b12010f1e33083c6877714441dd491787f2000248ac4bb2ac1243e008942491e70c9ca23420d85420832477d58728a5238ea4d93ca919b0a64a4348878022318a42ac7b711dd20b633195a69053198c9d54255805233b2129c25507d2094a3fdc27b29c51fe619a94108fc3527ca6947cd8cc63d6a3ddc1d9292d1e6637393a48f131b9ca2c476b854a52ba22fc66b08bd1d5e2f188e28e3b0eb44434129875e04a238bc38b2b111bd633994c88db31994a9f46d5876e55c2360c3b72a61191e33986468d2f0fe4a9646918a464d5a315c343264118a61d594fc8c4700b478645d78be230b22e6c4430b971c2434245a9894a127a2c6c44f0815143e19f814c8a13145c07e43c78db61a5a1dfc2ef03dd0eee289841a86a30f6c1f48310858b173431c85ca853f0a7c10a41758aae10a20adc3e107c64c22076c4b30836144c24f40e79f6a2442072c1d903b6365c07680e702ba058c0ba878902b6039431186250bfa2ca41628b3506de1e2c4a2891303b6077c0ec89f70d7656b459842c583b2076c6cb81750f1203b4073816302ba056c07285fd16521b044bb95bd0ed6197a0adc1d903b605740b189770e9656f2072c1d903b6365c0ba878901ca03b4073815d03ba058c523858d03be27dc3dc81cf058a0eec1c98b1f06a2056c59a878b128e23b428786bd1661056e07287b91b2e03b4073815d02c607640ee81db148e163416283bb02ea1e241c98b1f06a2056c42a83bf03be27dc0e78629164e140c1e38bb48a07021c136435183b2076c4bb85d50ba22cd459586c30dd90b160ec81db1b2e039407680e702ba07740b18a470b1a077c4fb87b9058a24641a88bb506d60afc0ad862b0baa174c59a8b270d461b54598415b929207640e781db0c6e1e2c0ad8b3486a3076c0ef81d913ee073c1a886370a12143c59386a716610d460ec81db0a050b160728d9701da039c0ae81d903ba076c0b18a47065e077c4fb87b9039e0d445da82c50a0717542e98b350d522c9a162cd9703b6076407680e702c6073c07287b902ba077c4fb81dd148e0cbc1a88bb50b1a0b1459a83c78d4a2474598435186d60afc44e42c581ca365c07680e702ba07640ee81db02c6291c197858d03be27dc3dc81cf06de1e2c44e8947058a0afc4768b31176a14243538b2682eb03946cb80ed01ce05740ec81dd03b6058c523832f0b1a077c4fb87b9039e1d742ff839702ea2cd42ea836f0f16251c4a488ed113a142428782bf164e2cc43538bb482eb039c1cb80ed0bfe1d740728d9702ba07640ee81db02c6291c19781df13ee1ee40e781750ba62c9c35186a916622ed4162836b1f3505d66cb80ed01ce05740b1815b072e17fc3ae80e503b207740ed8a470b1a1ee40e78c5e82b7076c0ef81d913ee14242878b270d462cc2073c0e50f7203b46cb81df03b2073c0ed8c0b0b1a0cbcaba80e702b2175c501898f2b7a1e242ff835101da07640ed8d972aea039c0ac898f2b7a1e242ff81df1406175c0728c0b0b1a1ee40e7815b0e2e16cc2d78fb882b703b46cb80e702b2) (ReplayFast.packedGroup 6 0x24ba71fc0091b4638fc6ce569782064642b37d66f23955a564c791caad270034b48c66f0fb95a3e2d883532d1b01d4b1cc1a92c724de25cdce5b0aa22e6ab45cf5d29ae4302b44c95310b20a52b43d42712ad58a603a9628ad0b3b5472d80b900015a0e8c7810322f95a062998531110935e63988d78acff200c08a567d9d36535c831449d8c8a18f428c85c709390b0e16186feacf7040cb3d5255a42a040c92a567b9d7a368ab3cc073213159de2a88e91269159d68d38ed31b454ff6a4093fcace701dc0399062ace31b8cb35566f80123b8c646566da74606dc3f28956acd71ce437e4ae3967213b45719524864713ac64694030cbe4d5c320864f064559a60068c8eaa231f6c59a4ec58e721c924c7c00909d63b1421b898f093d1e4637e86fb0f2215029fed4cd27fa08d40f6821303e60b1c1d6954d07e93e8627c86d89ba337440ff42379f4208dc0f9951103e1574e0048ebf191a46629aac0091b3a0a9417995d304c910469aa8410abb3535c13c9320a6fb576417148e3a8fe0a8c4714127824e4df2208c2fb10e610440ff566785fa579ab32c7852cc139e617282911cf207cab31c43d2879598617286feacbf099c12e565d85f64c92b2dd20b02064932093c009024d5966004936589d64ea421b9403093e169421e8543094a14b49b28408824f13e4155885b024e0362b2bc2fb1b4d595617d87d2ac6f113c497558b85220bcc9e5537dac6e562a263c4c726f93b160048c8d09ef13ac76244e789ee139c32a4c49912222bc624840890332064171448791224d74243565387ee2cfab28c5c1094156b610f95acac9f20bc0f2506980e241a2b26c2670522375ab25c84303fd5926732806cac8f0024a78564581de028ab21c075125d59061fb936aac7f13e4158948d01aa017c21b563d82d658ee08782e2ac73205c0b556378012089c15584f902f20362603cc0704c158d60d493bda77a14aaa78c4ed167253c241fd4f1107e238ab19c55112611bd69d486f5093d58c60b0852cab17002427c822710b60aac06c83a92b1558be8cb8ebf191952b6387840904ce19f40f2464d843e0becac4883b10824cdc99881e50c9a0b8a37ac49b28c252b437a4ced80f233b2710ce21276555ce03c84d32b3255cab16d32f01a2099430f83a90391588e2a79622891b1234296562b85f658a63ea95e6ac4f48ac08191ecac4b0d7c132562387f2195c9c6935d1e2a14b424687d6ac43099c1a3895eabc7578c8b8561f82a60412b0ec48b0a59586e1a3945eac334d1cac456179c820b8a9d9c54f126504860a98120838f071c9d986c10f05585608a816305c5584e221943aac230aaca11560f919e14e271ec3f9000238f298cc3f9263250eab06d189020645da735c3f91cd5582e6f1932eac1301cc9b5560780e6572ab02c8911e69580e17d947cac0346040389076a8fb1f6c433947cabff0d1c11355fd842e50021d9c3b301a957ee03a90a0abf3245cae455f7a2f2040c8c555d7abae56e2afac61f03913db62688f6c83d31f540f455f38b2201a2af8c071000135f61fc8d7cabdf0674a59c381296557b659791b88947089c15584f3094557aeace95e985f6579e421886528f916a62d48584abcb27e44634f83a6d6000425288cb1f061282af1c10323055786a138948aafb153cabe55df80e21f52aeec93d11b616d2aedc06f125d20660b5881910c9226644c8df0abb30bcca6955d788864e3444895c6907f0a44268806c8183030441f8200abab026406a4b37966e3892ae9c347266557462e093a8ab9f0bec79455cd80ea1f5aae5c443125d3a362528e8d1be107a641b886503d15726221889f1126571e6f88e9d1e69545e2e09516ab8b1cc4342543387f250caae1c4f3044e0aac9d487770da156fe3ea95b8ab7b087c0f355a18a9a0bf4ad081feab73087c41b88432b5b0794417867aab4f0804ad2c29107cd568ea7d8364ab432fb44215589843e5622acfc21506660842acec54f271a4d745f18f14a95f002427994af27512fae4308beb10c939067208860ab3703bc031559987f25612acbc0ef0141564e22194fcab231e7c365558da2de040c8c0558985f607faabec3f92a614f6e9ed943aaae30c2410a411182220454190813eaac30fe4a9fd5852a5954c6000952d913e232c5f4551787ce0d8cac9550f8ac61e22a80c54f26de50eaa7ed17b02064632a71c83910ce07a2a64c443204552be11382ab294b515c06c54a184220854199825881b7001410e8ead01b60102a4fc44f04520c6aa4dc8c326a2525e400815f82be04529b7d36f0a59504605280a307165042a43c8671275510607780050942510442b54758452313e3ea8c4ea8b3153c1fc8c0aa8a711146f854478b5e01e4ac8450f8a1e019aa22c14900c551062f580a29e2b153c21540db84ce036c0524bd5855609821d9c0d30766072244ac54f088650ec5ea8895094a3c526bec7d12a3116a626885a9125d2dce2058d7d2875218e221821f16e620bc431543b8a9e10a25f5d31317d550962d2889509424ca42528f34a8234fec04f85eb094105260a4814d0b3e019a9f7c58f0a814f963b68726a7ab18e4321856ea757028405285f527f54e961fa93ef0c9e15ba9bec4cd0ca94db610f821d1fd54d7e1d68264a6af4ea424f860f0bce171a9a7c009000a1194034532183b6))))) (q (q (q (ReplayFast.packedGroup 6 0x3b940709084a883054c41c87db2b3256b4a2055c78886571ab45c15311964d74acc800d29fe56e4a20d0ff2d9e475206dc31b0b620d4c9b1815307ee1f5c9ad933b0cae4e4471295cd18c601c429793310e0e1fac448930d1072599417087670dc60b943c291cb21fe1c04ad691d50e86041477190852882036c80155f1ad1649baa60c3f72be1038607087651216086413481e481c31e143c686ad0d56251c4a48267094a23b444e80e10119510600480ef288212dc27881c301a53bce1408ef281b71114a6084a501b508de3338236adaf1b8cb6b935aadb71b8c39c86f8adb30024a6282a50cda09945fe8214adaf14bc99d9665a6621c1cb3282e0a707199c9c15665acca1d9ab69d20f2d1a455aadbc6e32b6d0c6e1a496cd063616c40a98349001a0d4cb6b8ecd29fe470c71f91a5298a0a9433680092da55b5eb6c86690cda5b5ab6cc00d001253fcb6b8d9d298a0a945fe8264adaf0d24b6b864d1c924ab2b6bd20f1c7e47cab1ec2a3297a58f2b1cc3f304aa52241b0431b869247040a996cf0db60c6c1a483f706a65b64b1c8d0b28460a04b6b56d98cc200340048ecd237a323c34f91c326964694a6282a52da70c34758563986a619842d88349001a00241fb8c8f2c723bd490792090d3e4d2c8f98d9d298a0a9475883b12b615b3e1558227297a568cad85639ac72392617f8e48ac73435c8ab80712c7158f628383f317fb0e941b2431b82a60d24b6784a5097e12d4b6986610db62ff49d484f309de1b6c00693610cc2054c519963d06361a54895843d2c850c6e9d484ef0db600349b086612c7a0f1c34a8217087a0c6c133826304c25b5e35683a70f2a0d92b1ec6e90e861ab432a963d04fe5b561ee836497fb126c5fe85c6ada70d248e056d185fe1544b4d56cf82a60d24250849f0c22171c2f486ab0db64702519d4e104f628cab66cecd29c2465ab65c5b125d15ad634f96a39f121f848a856958c26092636d8248ad274944a2392e6ad031e3c355564fa61a4cdcad6454b8a961f52242c48508193e0e03883f71f0558c613f95ab86ae098a7c8c2172aa923d6ad584c3051a23d4aa442d585aa03fa43ec5af119622c47c8887cabbf148423d546584ce301e6038262a75b1b6c34c538b8d3e38929a7c78f2d013c2e10b93ac9de7130c35943498cd60d2259ac3f72bbd0d269c58f0b2d260d2459a810723a2193430091cf042e08747ff86d916f24d3c30b8ef2a7170d249b5ced729c2466a98dcd0b215d3c2e1a4898f931e46a276ac3f7000a3c2c9bc4e3f843e180259ac3492d264744afb83f71c7e46a417e9629024e43ea4c7ced71b4523a659a933c869319ac1a446018c024cf41a3826304ca099c14888df83ca4e2c98d460190c2217c98693372c9e4c6a2a5c5510c010d264c783f726d6152c2a883492cf657a4300c80526ba58c21a4d36b131e0d242a5855105fa0fdc18095e926ba14b430087590ebe1c44a32933c8c034dac1a4898f0a960fdc18095e90faa15449ae852d092214a429988051daa18042da88e911bd152e17e83f72d2a5a8cb1481270a9643e2b51c3f70012574cb148127001a4fc4880569587ee00349f8834d2d2a152cb06569585fa1a7ca88d34b2a223892b37c0752c8f0d4cb2a536b931e5a4cb2383f726d62cfc34f9694ac8f0fdc00680092d064fc48ec966f2ba71a7cb5a43498cd6263c1a496932c8e5a8c2a882fb001a579c9ae852d27e246842d695d2ad475a4c1a4919eac8f0fdcac6919f05fa5a8c8cc96472c5243c2b51d58d07ee003400496b50d3e4fc48d05697a8f61aca4c7c66b131d52b648d9337265252b267ec00d2aba09924c7c00d07ee38fc09393f1235e263c8d3869f19fa43cab40c6ff0df63034b51566187ee389450194e30a5e5982b3dc55105fe4de44638803266204540b19348acb30a0426186aea6d715c48ec517f85fe15445944e3fad2638fc0a986731b460a94a6283dd04ca15c41b24e3f8ce659ec71f4cfd80ee33f22b8c00d27e1152e3359658869b5a5c8bf43498cd615c2111c3f7280259549b5892f118e0884111834d0692112c2a59680ad8b1e3c37f4571ad8a5a4c2b88c44ad9301bca0047799dc653822b8c009191a13ac1ee83e50c82193ca0193a904f615c413181030ef20d92b62c66b2d893c2e9988f0b28015b1e3b786b2ad8b1014006800529c209ecb62523ba476040c8fc56c58cbe192432981f52642133c37786b2ad6b195c9ae96b4ad874d74a0e5383801200149c14a3387ba0f9451956b5926616bc03c96b4ad8301cc3ea569d8dc65a72b5fc27b29715af6943869f25255aee03c807522b55ae62f486aaac7b128407284bf0ca9429640a93312c79427e84f869f214933f62d68009000233f2b5bd1931d86538267ec8c7116233f2ae2c2e52b8a1bf2b5ac5432b66500aa70c00504f65382b59c3dd0c920f94591c36516455ac613d81f4ad5f12fc2dc84a0ad5b16bc95b56aba35e5aa634f91a6ad4f22442c656a5801a4eeab51c5990a815a863ed88392b5928c60ff826714615a7e17d82ff25755a7639c966b0df617bc2a04b2196420bc2acdc009000a566a191c66b064558c6b188ed4ad3701d40d4967f26f15a6637291cc8603154417e934b1c4a195c99d88730fae201c3ed935d0f3a0ba476a8e5b0a5a1c4430080b90eba0c02af2c3f72bca) (ReplayFast.packedGroup 6 0x7b406d800d1e7e4e6caf14f3f822207b41a4935501b600341a6968305fa51f444f93f11f561984ac948f5800a23d2785c69101a93b963c788e185021aca46dd5d921a11f0e13d87798f1e1ab2161c6e5269d07b63e181ed0ef21534161800911b616bc4998c6311862304989932911c23b94152866d04ca08541a395629dcb46ac2218f3509023cfa46dd1a70cda036c3a5800d2d32197a3e1c77905fa07b42a682c301b60034a3e889f11963eac499844311b51de63e180db001a3ec43bc4cfd9f62472a3e1c0db001a1b9432f8cfd0f86036a67ec00d01b63b5400680db11c20b0c1fb8fb12396475403c95be8ee70034a2546c9a6264c346f88f0b03f910469d487730d910b0e06d800d27e219b420881ed05860f0c1fb8ee519fa43ca772c2ab2a09104600680db27e207b416183c3082219b48c94ed59f62467a2d4c3f70b51394e0b2852c99fb1534a9f497da8fe0a8c283825504c20d7c11f948e921b575c8ea48e1801a512c06d47c3869a1a2633691ac8823003406d93f103da11f420882c30e0615343c786e52cc233f41a386890cda036c372874b2356110c475893d2a5214bc29986ff0df21e1c19e8c2b289a37ca344c0db0f1e00349f886e511c214bc37f86f905ca1a2417086ad10be099c3e148e181b61e3c00693f10dca360c4a094e3094a0b9435586890df510460f682c30787153417e8329a8fa54b2161c0db001a3ec406d878f0d6233f41a3908501b61b9459a8f8310ca14bc16141ed869207b4b6642358dca5b120f6c0db08220d2400693f1289619b48e091a51c7e470a090d4cd290208d40f682711ca504461fb8ed50222399c208854f01b604848e582ff11c21b94b09889b26624d643ce890c82430f0c2088ed50a9e048406d874b12fa2254ace853110ca248477282ff26921c4438782df072e0ca439b8369289d3b9600691d5297e46b21e1c3f71daa0444733854f01b6001417d83c311c2584c3a9889b113e466499887db1dc9399e2a78e67091e1244a3b4e678eaa122c46348e1801a236ea2591c8878757ac76a41b5a8fa227a088ced50a9e048406d874b07ee588c498933b0cae1f5c299853110064d649c68e670a5a3c54a1d85fd0a0211142da88e111b6509c3f2888102220f0c05d81b49dab4f6c09080db06920034002919727e219b48d28ed52bb25102a4bc27b18954f6e06d8349001a1b9432f866d0cc2470432691a4921b24349a44345849a0d129dac3f71c81058e401816302294e6e37293b49c83153c17f967b270605940b08e4126914e0e2a7949b0a593bcea4b88c2967f3e64941823725e128ce11390f68823036c1a6c00d1f61036e06d8a3308220d32438c87106a921a6434813e882328cc59f91a11de6153c20891af27b6041c519800d23ae323c9c1441194662cfc8d08ef30a9e00141fb82fb1daa1044af3938d26ba3c5429684d1091e16949d491cc967f28cc9cd91af001a56dc59f53db888638ac98c93db2a02129424485a509424732a27d44f06a94e6e779854f14660bec3a991d70cc24e6a3a9c443043e1d4a9cdca33001a197c37191d91de60bec2a795e728fa18049c68923042e50ec387843d1f771cc434d4ef3869228cc8e24ee585f63eea748c54d1d224cf20f9c1f303ea08cc14142ad861e0ab410a4b3f820e2cfa3b1c7b50f6e1d8a729c20d07e92cfe33680092db23674152826504220d741b04a339dca036c9cd8a330a9e0fdc49d8b3f1de65ada59fce53167d28ceac68a3329c2040c75d55c7900e1f6cb42539b9dca036c00680092b8e53fcb41854d2736578c33696d9054a531408182651d76594a9cdc2fd1c7e1804a3e94fd042e248c9cd83c6ab8f3b942a795d512763bceb4582ff2b8e3bcab45c66d00125b6415294c504ca3b8cb29c35d1d615756772854f001a5754a7f91ad05fe571c2a783f71c5646ac33086db07da195c398938d0d2a58a621e943aabab3b94006965329fe394aae3c75f1186232c48d88670e221d6c1714e538d3e0bec2a7947d113e232c78a875f0a5a134472991caa8cf232c3af4ee58692036c7729354a8834d54083907d00de01cc87b94af23794d568c3810322e93b961a480091dca46943368d9d054a5314a448ecd1d613bce1fb866d26a93b961a4800d07ee0bec59f95e926ba1d7ca7f91c28ebf1544296875f0eb2519c171431b8a9a14a206dc31b1dca3bcc06d91ae9de7036c77980db001a2cd4af382fd29fe4762779d1a11dd2535c8434ee59dca036c8d780db07ee3bcc8e680790faa5102ad6c4070846124a779c0db00125104a198b352202421c15584f304c2575424f42a79de6508c6858795054e0d92a20c00d2bce56e4a204d839126232c6c1544185fa3c0e8eb8c8f23b13b5617d8ed49dcb036c1a491c4908b054c433958522b258f42838671068e4d2497a40db81b60c6e0a996d881c350ac3c640db81b60c6c1a985b102a6003400483f701c21a7c8d394ff235a153429688cb2b3243cc1558227295e13cca5e8f0306c9038642296d72359036e18d85b106a64d8c0a980db01c124ee00694fe81c30034a7f8a33233d036e18d85b106a64d8c06d869f2d1614acaa285330a62151c00683f729fe472ca20889f11260384ae391d481c3510449d835302a65b3c36d90ff2cb201d4a19962902ce1f1441b886505ea0be43f782e105d2)) (q (ReplayFast.packedGroup 6 0xfc442f807522820bfc2a88b292286100c21d485f87ee59ec8d643f189da4ea42d283f1235a10962a882ff1c923bcc29643f189da4ea42d29525094a045c1fb83f1235a154417f8e490a5a0d1c46188c1295a098a1f8d67b257d0ab604e947d07ee4ab42a882ff2d3644e40f4c22709e60d1c9d485a51c910276a3e811701b60fdc42281e907ee211404e82a71cca0d1c131962b00ea01c4899827920dd0a9e335934e813b0fdc42282fb022e036c04e962b180e01d4133823f22d1027617d809d00e258aa04ec403005654940078c07013a099c874823f843e4d020f4c3f705f658ac603807500e2455c86b81e904f24a0a11dc6e3188907a617d840304760b8c1a3826304ca099c14893411bae08740f4423b85f62184417930d2b1207a686a956520890596275941282c7005caec415fa5162114934411782be0fdc08b8e211c82472c0af83f7022e39040b186670a9e054c5e4963d1b960bcc42f816500ea45b41538fec82cb0fdc46395e50b62111482d415f97e60fdc08b8e2102c62f4c371823b088a2dcc29796db2cd60e2411f815f1da643e473c968f2a3e0ab20afc163022e0fdc5f98bd3047611145b9852f2db61b8cb358389047e38840af84252259057e0b1811707ee2fcc5e9823b088a2dcc29786e32cd60b942a78421080a07a40af8164855b38842129160847f199c12a802928fe0ab411f8f5a84771ce43718e210cce153c73083f1209e4eec005897d1fce01d4b4d8d7d05e614bc39382130f4608ec46843f1ad1e2ca41f88fe697a7058c333824127ed109603a9318854f1114153954482c7058c1fb8117064639048d6432387ee05820afc7390dc6198c403883910ce079c0af821705e620a434d872b0a3e16442394165913e50ea0b1c6e30cc631141fb811702c238848d341618a9e0bec0b1938302ca0584b0b416385f6153c9bc88c702c65952153c8c311824c4c9948425041b3a74204415f82be0b8a08bc1170aa20bfc59483f72d360a9c10680310802199c0a9810711c64fc4605832322c1045e08b82a70cce0834018840107ee238c9f88bd31cb65a3c8ec4e5ba2be574c8b64bd380620fdc87f968f1f8620fa471c03111c52f2620194be90bf199c1208bc8841b0a9c0a983f7041a154417f969b1652217c60592e922a22cfe014897d8cce25f242fc66708064fc4b1e9158841b0a9c33381170cea054c08383f71f32396cb4992e70a5e01e42d787d5106e217c37293f10f1e001c00586f90dfe529c59f8bd3067a0b941fa81e7042e083242fc15325ea58f442f4e5b82a6100c9f892f52c7a16c442fc3532da50a9e08b82a70cca10041fb93f110be154417f8b292d3621148a1934f256e16bcaff8e4890bf100433293f107ee217c96185b106a65a348a0802b269e574c95a485f880219949f880db10be396c9be93db88020fdcb2a944f00f201d486f928b22be005c9964e5b87ee396c10e93db260201e4a005447852213447bf53db87ee0d4cb2a80792395396e3328e5b20b64c045bc85431815396e17d866506a62ca4b2a854300f22de4826485f85f6100433293f107ee4d3c6e5854316f2396c42f8e6526fb0d4c8ec4e6587ee5954a2780751d6644cca6b906e90bf20bc171834706a6098c8b6826700ea2872417c21d10c2217c986933703f620bc7564e5ba0b659bc7f64dcb96525a6c8b642a7822e0fdc153855105fe2ca442282ff020e0c5c2b985511376512c95742a7822e4ab41538cb9a55a054c1fb969325ce14bc03c96572caa0b941a9823525e90a9e201944b02a6041c1fb92f50b620d4cb69944f054e435a422c54b108621943b2ce5b1cca4d2208bc7650dce045c39c80790cc60fdc42247a187ee01e499247658eca1e84598c4012b6d1e8608b85af00f20fdc37194470a5e59ac3d082e52cae46ba422d4470a5e59ac172954b108a302a3b2c663022e01e42d78cb90e721b8c1fb87650a5e59ac1728c0b0faa21162a1886516611d963b2852b108a232a65cc3f70dc616bc03c94470a5e59ac1729657255e1e861a9869f27b5045e08b87a1080224a23d0c1171b963e2433187a124fa32e495393bb1cf3001c00582369973198c46dc2fb2776001c46d944f166a0d1c421886504ca39e416f47a1822e372c7c486e70cc6041c1fb93bb00164df43e6948122a201d43e29379266e4cc43d0852f2cd60b9465c548184aa0a8c1569490a6fb045c6e583f7254e0bec9be91512d3651062a187390f114df608b8dcb1f12041c39c86630dce1e7c3c482ab044e1b4439393d5124a09841af949d0d35372e20189288f431ce437386630f1e5b6c0d882e51b960bcc393872b0f42163c2b74dcb85be3204432826711225a5a08bc11717e64ba458fc40129fd045e331947d0dc6045c9be47658e721b8c1a985b10cc654ac58f88c511960b949cc886703620b8c3c282f31b961d929bec6e302a60b141a985b10cc63e24a40937d0a5e4f6c32f87e10f765ad40d48994a6fb0d4ca95944111964544433937ca9031ce437183530cc6041c95382fb16520b8c2a188650e561c949ae87ad2a560c4429783312cd551f620194fea89f0fdc0389654a8830d4c2d880752c694f6e371966b2db60b943c282e1290e1d9a9a7c02b29e106c637181b09f070bf40da4f3f8f1e1aca746c00d125107b636d869482234e3474640db8222) (q (ReplayFast.packedGroup 6 0x244c43a494b9296171a7cfc0d12bea03527adc3691eb521be43789569eb70c9443d4ef385b203f273cc3ad059a0fd2739c4490b0939962f293ee9cc317942c7860f0ca9396e03984a7092d39063a385a1026204b41d783128ec316b434f87609c430cc419b86fa9b970df41784db5883a106c2c794ce9b3b50a42044c81897a106a413c2e51c5d00ce0198895104e20ba493d5172ba120be417803305f6301c133823f232d20be17d866b09d64ea424f85a5094a20bcaf340338066209e17d841584f6301a194d0f700de41f2019c2fb0066153c1944033882a00cc00182fb06460fdc4139227180e58ac251912b00de0a048554827991a13ac9d480812c551d7e3379294882b00cc17d8c0704ce3204173880107ee2cdc191847d104e154420a96030a6614c446589230a5a1d7c388870f0bfe1cdc2da88dd124d209e413830186024702413c66b00064d92019c1f72bd600ca305c60b104d242e302890a8243008c09041f3802e07ca24ec513093935f61fc87d498030fec6004cef8bba0ef2463c3fd118d32e61fc858497f7100c9dd4bd380464ff25e4c66b2c7d2de60088e7292031edc4804b778cda3672443c01f110d24d600a8934966319945bc483f8cde2dda3f0d55b0fc1201e00880ef003e019a0f4c403265900ce40381e9006a00cc06d8117005613ac24f84a527521694335840307ee20fc878806f1662217c52e90b096631544ae3957e90bf323c8cf4033820e036c9408117006613cc1558f7e905f22449ae8409105e14b241fc3f7118e24bc417c543087a10ca074c1a101d1201e0f482fb1003087441782e3068e0994131829104ce51c40fd41e9900e07a48d280251fed07a617d8807013a036c1fb81e910be0094015900d204639347ef866509d64ea424f85a50b7a25f421985430a5a231c9a888c300de0d1c4008fcd04c6045404f883e92fb11845b5485f83d2100c06d83f7203a4c7489592810cc20bec20193f129fe4a1494195c728ce2cda0f4c80703d20094800809d0cca217c2a1855109d64ea424f8433094a10f4230892f01022dac2de8c450dc6405242fc2fb013a036c27593a9093e1694296935111860d1c4008263022a3fcc38b883f834e05fa0f4c1e9100d0c062018c8f238507a61fb809d23820bec0f4840321ee323ca2591c523860c04ae3946683d3100c00f9045191e07a4823480781b6045a283c1a7030d10566c195291282201c433850502260b7c1938414822f100c007409d864602741fb81170886584c44f93b50a0e54042d7958521f20ab48e54507813a153c08b84432a02584c44d88032662585417d85af0646469a08bc323013a045c1fb8e2123910c8e04e889506460fdc04e8e410a9e045c2839561080656dc8b44507855a4752191c09d112a027408b832323550fce200932c86c30a94a45425587e6095428382ad074a0d823d0c6d102cf541c365415f853a0fd204ec09d02ce057c4be815f0ce600c41fb87a100f2574c41f810702a6217c6ce82a504220ccc18a83b1042e1eec1628bc9068e16bc685825f1ada099c36586a7166206a4b3d8bfb094e43aa598c83f07ee057c33980310f42574c72d91350aa207946778932907f2cc40af47a182be0fdc3d0883f12fb19cc46dc40127e120fe0a9885f107e01d4b47967b2601217e339963c907f457c8bf91608f43057c200951f07ee1e84b4791cc8f43057c6da867302a658f20afc3f702be2f241a9807908022c7c3d0967b08764b0a3d0c3f717920d4c1a38079022e21143e4930d23aa4764ac4955d1ada467a326c2912cb9057e58f83f702be01d4b3d864d2569057e8d38b1f0802045c06d83f7108a4bf48af802b001e1e841a3826504c60a44133965d1bae01c40af801721bd1e8617d961927b519361fb80752c55059e1fb864d10be19340b3809d07ee4b9c2a882ff2d365a8a326c167013a0fdc32680792cf632e2326d2a7108a4b9a0b3c09d07ee19340b3883f0b5e06a405581530f4219c416287dd0f76265241fc09d07ee1934b4792e902ce1e86373879f28be0d1cb4685a504471e3c3bd41678c9a059c1fb809d00ea1e845e483470dce1e7ca91416787ee045c04e80752d1e1e845e483470b5e059c41f92af1f3e088c68584a721b11e86b1592a68c9b193404e83f70f42217eb0d8bc88f430ab48a8464d813a045c06d83f710be196c32687a112f919369728f8922a24a9c326927d29ae50c4868904100e20894a00485f813a1e8442f88db12fb0fdc5e4834700f2099413182912cba09ec93348dba4fa236c953485f8f4202741fb897d10be2f241a9915892fb3e24974927d254e0d4ca2794d721a11e8604e83f70f42193403c897d07ee57fc5e4c5af00f2302c99590a526f1193632692a68f43027408b83f725ca4aac03c82fb2caa0d1c13282910f4125f689c821f2801217eaff83f700f259548d2483fa5ca4aac97980792c8d027604e885f17920fdc4be80752cf619cc1fb8ee3107d25f6339934f12f92f2642f83f7179201d4b3d91c297930274336885f013a041cb1c90f6907f00c441f4b73889e08a4a6a497d9d26368a42fc09d084b19c411d43f1854a0994130834704ce0a3e171828f03c90ab63388029054651fcab89480813b51f404e82ad07e2109442f807500e259f4893442587e213b49d485a510be01c421295f087e3) (ReplayFast.packedGroup 6 0x1ab202ec05d24965b2c971405d80ba4bbc2d9924c80bb16bc2d6925280a3220c46e85b48097101c7b840499322003a022c049075e01140e7804b1a16099413182c704fe0fd419b8331066601440d285f10bee1c02028c2c7075e07540e981d713be03245ee8a450c7a030401081cc8097012402281d503a6075c028828100ba012c4ef405d82de57ba025c049075e014413a81cf04fe0fd4199833704b601141e883c10c4e07540e98967149a297c524804b0252039c055801f01960174007812503920d94310874b14c65a243cd405d83a6075452b8a5b0c6a18cc1e6803500a6294c33e842308a621e41ef404b83a6075402483af00a209d40e7827f07ea0ccc0228a49066e297c4b3828102f20174001805314a619f406081b91db61a6c333804a8183074c0ea8a5f1492294c33e94990292142452d869d14ae10d4091405d801e4c740108bdd0c7a0732028c049075e01141e883cd079207540e981cf006a0984028805d019203044b38a4b01ce05e4b1884c107ea293c19b833314be29240f1826b109e211c117867d14a6014c08d40e7875e07140e58021024a18f47af800e818303241d7816f07023d040e281cb066e0ccc01081250c7218f47a58fc1078e54d4007405d808a18bc1e883cd079207540e981cf03ae00d44ef89e502de0e047a084c1066e0ccc4f389f313c6078c135884f10a2211c4a2822f114a19e44fa89f10bee1a8c7e080a5034501460ea81d303ae0b2c14d89df02de072c31c8dfc809301140ea81d703a22784028805d0182075402281d303a2291c1c081d713c225a40e78f4109820cdc1998a6b14fa29940908a67009207540e88a7d14d618cc31783cd01ce29fc452942d0e6d039e0ea81d10c6a18cc1e883cd0d4a039c53d40498cfa19e45378a7b00a60124352817327ae1c02090c1d503a60744523838103ae27844b4862f07a20f341e4803503c609ac4278851108e251411788a50cfa29fc53785f700a601240b981a28183075402281d303a2291c1c081d713c218d431783d1079a0f240e782f3006a01ec07780f5012e0254a118f41098229c45338291066629acaa4826d14ca214c42781e31172211c74b84af045601dc06040518242075c02281d103aa27840e781d3148e52241328d0b04c6014419b8331066629940e881d514d629f40e98a470c6618bc1e6819d14fe22944a187df0e6e19e435e8a7a833b0e2c0a6c5f7034904860eb804503a207544f081cf03a6291ca448265059629b431a863307a20f345408d0b04c6014413d833706620ccc53e8a6b14ca04840a686a514f619e4073c0e70dad05360e881d50666299419b8a7d0662075c4f086330c5e0f341e48a7f0ea206ac7a1867d043e1bec5378f610cb229141838254824307540e981d1148e0e2c536862f07920f043a5812114fe1dfc452958f127a054c438412183aa074c0e88a47071618d41e883c9078217dc35281a314f6054c33c86d712260d5208ec4072479046618883150ce2084202ec2d128a10146132826305960e2c1fa4045866a01141d787f9023a18ec0e68311055a0c52022c33503a60744022859b029a008408c805100ba04844bb800e8293148c779412388463e4a090c5f10242067c0d28381296901469b285d70be2530c7e040458246075c0e8804500ae01445058a0503ae07445049365002a0524a598fc08293075c0e885f50bd6281c50684070a4a3dc2090c0f5012a3d04131404b8cd20c5a022c33503a6075c0e8804b07ae04844fb8977008a003c08c862b02920e243828314824352cc025c335039e04840ce804b0542069432185f7029a1bfc01093dc8097073c09081d303ae0744121833500960d447a08d0a86a309cc07a80a48543074c0eb81d1048727dc4bb937c833b073c090833503a6075c0e882f1045a0fd426083ad0762090c0ce89f712ee016c98e957b03e1090e13c825c833b0674aa08186845b09c412181f082430cd408c862b02920bc40908351062213049af41498dfa1b8c0828317062a0a84026c35d04c9012e6cb83350c660f441e681d303a200d4026804b029204640a6862b0c860e1c02d8717164a2c6c599867d0e6e24b4424822d045e07dc0f0871d05e21bf437183168e3b0f5c1884717812e5374b18819e870f365c026804b029204640e981d703a227dc03387170e3a0982025c3350c660f441e681d303ae074401a80210096011431589fd13ee281450787170cfa07c44ff8737125a212411781e314020e1c178414983a6075c0e88149001e25dc04b895a8293045c0e981d100ba147426785f50be625dc98e8bdd1de61ab202ec1d703a2256c007404d866a075c0e8805d00c201344ad81489b2f0cd41ff841d00ba018402681499b2e05229dace3b2c954e0e3398bd2a6fb0114007536583aa074c0eb81d1148e01444fb44c186621302996c3fd0fa94c66b1d88c6a6031e3caba877d0c264ade2f285c49ba7246c98693130a9a0bf46e98faaa54f0abc1865249824e003a5e8c6650cbd2aee5e88aba9bab08746ea81e682bf0aa40af523da47a490692085af0b624b52920d2db0b664b3a91ed249248616b4920517f8cda45fa914d235246248ac2d69228a46b4f142d985b1250d45fea5d86caa24f449c95e92370b664ac2893d1270b6216b491a5127ad5a48f2852c6690d99413e0178c8c9227)))) (q (q (ReplayFast.packedGroup 6 0x17d60ef81d9290a3a7c3df8f6f1f0e190432984fd1ee6190432485ad0b8617d23dfc4a10b4a127c27588791ee61344496464d90f219040ef81d907ca19241ee836501ca16942e4849f04ca1344148864d1e263e1c1a987bf1d3e5214a068f488c9b0f741f283650c82192407285c904ca020415283f70522127c2688b490c9a21e474d806d1e1d19363268878925b51dc7b449138a5637c42978f0891fb0a4442748498d7e1aba40ec011103a212247bc007264123760ef81d901a6000c990487984123aea40ec139264118ce26886328ff310043b2c66527e118ae13d81f08a970fac0ef83ef03ba095c12880250026019203ec1df03b201f400f881c80fb18ac03e431987f601ccadf415585f6301a03ec07d1f62002c452407d8a96077c0ec94850412193c320857500fa210c432815506321c8e17d82ff1eb90c66aff82e282ab077c0ec948504123c1c77888e903be0764a42876480fb077c0ec94850e464e3418c87f9085610a426880d300121d941fc83eb03be07640ed83ef03ba54f45968039007629dc546824f0faa23f4040807d02aa1f2c73a47f98eca155c17d8f5c8ecb082478382fd1de10c669c681df03b252141f583dd04120c643b281df03ba289c56a803908511d961048c430cf23be231cc2091dda155c792454b8e46077c0ec948504120fac1ee8f4d1dea0c443b280e5068e0d8c78b86391f324d244328f8f07fa152a31cc2091dea3d3417d86e70c7221e4a1c463984123bd47a682fb03be076c03c80711f1239fc201842d191e18e43fc48799e9a0fac1f7954b11ba3da23b2c2091dea077c0ec94851e9a1c8c17d83eb07ba0c441f780810eca210caa58f6910f23e6437388ddaabe095c7ca822513321f5243cc7230eca210c9ae85a504123bd49c48f8e8ecb21e404082091dea077c0ec94851e9a0bec7948f95191e3e643b288650faa0ff47c74879880600342eb88788e47082472381d903be521472883eb07ba0c4417d862b1cba0aac13280d7068e134439182091c8e150c2ab87991cd922960ef81d9103921e6320864908061712056c07b0c9e194c00c80ac90e308740f3484f87f24c5c0fe484983be076c00880a2870f21241c38f58909308741128f3c904302cc05b8bf888e7193c329842108e620823fcc64f07d6194c1f7847904ae30f23fbc94d10c11f2e0ec81db03011ca61fc89dc8e470b8c3e588608e4312ec20d4705a7761c12105c543118d082610484210c9e19040ec81dd0416040c39087290e451dfe10e81fc8e53002ca7f472384161b8c08181d903ba04ac0968723188a175a121cfb10e09082e1058243069b0ffca7f424384160ffc1048421069a19b438b420b8e0a0824210864f0c8207640ee820b04861c863bf8c7e84871c14121800b1f61090e0ec81dd0e0a082c095812d0e462fec0ec81dd0e0a082c095812d0e421b9432086490b8a088a105c2090842082c1218e8d069b193c32083eb03b20f740ee856d062604ba121c00d297d082e324864f0a821b941f5834d0e921e3c37c420984121ca4081800d0cd61c5a104c72902061c1476b80db001a002400283fd0c9e0fac0ef81d90ca60f740ee8f171ed21c5c3fb812f05e63ec418982090cce082c03180d108f23a84ac2841d00ea4de4465852f266214ac12182e28fef193c3208fb10ad91ca63948ecc8eff193c32083eb03b20f740ee856d062600b409647299dae07640ee802f11ee04ac096854305e619cc20081d903b61c5c0bf872903011cdea428e928e3b116c20e4717a7e21c1632096b28daf0fdc1fd8f6e809f193c329804f08e51a7632081d903b6192400685c3030119e62a785571f6518e631c826d1ed118e61368f7b0892395a31ac10d021e29a2319c43d197118ae0ef81d909f23b02313c1df03b63c022fac1df03b21fdc51c45f189a637c22ebc64103b2076c324818102fe0d8c2e145b587fa0fec7d1450987d60f941f783dd1d123aa47d183fb190d10c61fc83fb1f1104e609c835181b63b5a09cc431080609ec13384a503b2076c1a8850901ca060412d81df03b204e4001801101a2528c1c4c5231d7d04e6202800f071204e2284c35104ce129404085090a470fdc0ef81dd125e1f1421e93371a1a01aa284c27b1d7d0d46218827b04ce0d44040849b05021a9c72283f7094a148c284954b106e345c75681e5042e16d42eb898d2a41175e7458c871d5d16d674d8c871cf514260ef81d9290a1424761452387d6077c0ec83e507de0f7473b8c871d325214069802701ae3cb43268eee8a130fdc50e44538a9e231a218c40507bf194c324940486a30a041a843d19d363bc47878f532da23d721e4c3e52da90f063738d2087130f941ee944b06c90d469d480e504b609ec13386a709e60d421c3c229044a3cb21a8c351275213441fb84a5070e10c433083890782321c75793e91d410f0673493e91cb90e2674593e91cfd0e1e07281d903b606041c384030cbe0e243ba86ca871319041ee87b10d950e1e1f283dd0cd22fec1b24351880a007408b42a1894a24ba136d54f1cd211147ca42438b4a0d1c0724059a6ba22bc0048058845f00bca65414b8b36052a0e7c4490d0a518c21441ab8be237f20cfc215004609620cec47108f2005420f41298b1e17bc32a41238392072c090c0270261046e010812a81cf1444060c4cf0be6) (q (ReplayFast.packedGroup 6 0x8241f583ef07ba25140878673054a2ddca5083150f421c7c09c410f80fa150c02783ff10f208241f581d907de0f740ee831104ae0d441c3801b001e05f453c810f15ad01b61e482a109ee01b21e8c04f03b6077c2168ea900de3a1a150c3c9009e076c0ef842d10f208241f583e507de0f749d28e7f054228b40408bbf2ab60c446c643c980fa029c1b180e50102013c1ef82a1918e3e3a107c7d510ca4d22053c6410c92170c07283471da621e40ef81d91dae029c46382fb00ee1cdc76140a7a6a23b5a03ec64107ca19241ee8b23014e083c03e83c91e2e18e41fc804f03b6077c21682a12a623c7203ec07d07a210c420c887907f2155c17f969a8863083c77143d190f2013c0ed81df014e10b4150820f07923a8475983f90aae0004a968ea8814f013c1e880190996029a1e8c3c90862083c104864110f2194c29180e508e619643ba807d09fa528c3ea88430da20a94148877107a111ce43c820f0c9e082432083c90aea10c402783ff07d6077c0ec83dd00fa197c18a94a3083219e43aa87c908e624e4989892b05f619b47a844199d9a0f261e4841888e7083c43c8eb31d2a3aa41fe967a883319ac02783e507ba039463a83648793013c3208649079217241efc66b18e90e26391887886a30d441c443c9809e13ac9f9435186a221e21c3c3871cd2393410f8e50871321e40ec81dd17510d461a8810f021a4eda1a8c87903b207745468109176102ce43c81d903ba02cc43c81d903ba18d2150c07d294509b6770841884874c5478a42418b5a125a107c04f07fe090a09cc04f07fe4eba056c52f2a31013e02783511d8d013e76b887903b2076c056804f02fe0d1c0c085a508063b1c0198e491d8656dc771406d918e3b5a027c13904823b74763804f094a083cb1b8e4504da10f476388791d7a04e41fb81df03ba01ac2a594610c8e13442a182a100da562cb4d42a1815a04e459c8e9284db013c10782a11d8d090633280ad08061c5a09ccecd041e3b1c1fb81df03ba0e24000889304da0f241ef843d00d609040ef81dd10f2083c76383f70002224c1ef843d00d6085c3e4930d02724da47614139809e3b1c09c8bb51eb90f7e763943d009d09b6056820f04da0e242018c8f0c9e21e476383f70faa2194104864107d607640ed83dd0aea0f7c2228e6d0aae0c5417f934917b2055c5b243c9815a100c33187048713013c76383f7094a00044498f351db90c8e004806484db083c763804f094a3c5c13695cb1e4109b6763804f1e2e083c25281df03ba0c8c1c4826d04822634035426d9d8e083c1fb887903be0774787826d087a57f4035438990f2153c78e43239d8e083c4fd83de84db1ca4107c0ad0102083cad794a2841f083c04080ad009e3b1c09c807b103a4c845d195a8841f0204056804f1d8e04e40388075041e2074990826d1c864ea4239955884db3b1c056820f009e04e4191420f815a2d24a5140ad8c92194c02784cf015a083c1c440ad8a12013c76381390c92194c26788f7264219341e493f10cd602b49b0826c87931924329804f099e0f24685464d8ca6192402784cf1a160f941ee86e506c914263298649009e133c40e8ec687bf3b1c150804e8713013c327864103be07640ed86530c92133c1ef8ef7000a0282191c4f311b9083e2eb817d1a1502ce5e281091565013e0278ec6814f077c0ed80a2809f013c053965110f2128424f807d0b4a13440598ea906463a52059c87907ee3af4b24968c814f077c0ed8389041e02cc0538e748167083c1f583e507de0f7405985d6841f0e243268509094e3c6c10785d68c9b0204039869d1e351426027807d0712013c2848ebc8a47190432485c48a1301ec0ec81db18960d8c133817f01b609ec2844389809e1efc03e8ed3094e0e2474988790352148c13d864c87130e2474947cf84ce3cfa1c4c07110f20fdc0d48523190e0e24722452383be07640ed8523164e020c503452383be07640ed8089010e27da284cf390a12148c73147bf809e01f43df887907ee1f3c7418e712d1a16bc74347cf83be076c05347bf868e0394320864902a6171236bc551118d19360ef81d903b62edc58e808513fd01662228cb8809f21e40ec81db0c9a0164027834701ca05fc04080db04ca0d241488f8f1afa210c15287711ea5013e36b864d00b2013c34e80810b4a3b5c2eb849f10f2231c2a795508daf193402c804f0d3a02041fb887902fa036c1329655054a3d4a34ec1d903b612840c0820f81b63e8a027c0590c9a0fac0ec81db07ca0fbc1ee804f010201cc0c080b38c4e036c744404f809e11f402c83f70fa6193434e81df03b602cc053c281014d02ce43c82fb05fe39ecadb8e8e809f016402782f307ee1f4a027c1df03b201641fb84a70dae521423e894510f219040ed86530fa6013c0848a07164e020c5db825b27962f0427e88211d25013e0ef81d9290a21e410481db03ba295453889eb0106043c54c8af504b6555c9e58aad041e0854059804f00463a846e68ae48daf21e4b2a8f630d3e1f3c2d68f5280b3193443c87bf0dae3dbc02c8f49125a25144a6c3472ca9251632086490b860392496c1d903b6020403981810c4e39f202cc2a500b117d634f94aa80b31efc7b781df03b2521474f80771f0e1a7c32686410c9217d433993cb05e6175c2e18f7301ca16b41a380592871) (ReplayFast.packedGroup 6 0x3672533c02f086d298e22782291b3908369c68891041a37c252dc44314b5297e79a840914b7113c8214a5785320392524c4a71b55291e34f8e2a948b02dc0204a39859654524f0c3b713c1068e1c185f703463f040b9436d85ae0ccc072419186da055c0858190945b0df45fe4a2782ae064a507c1cd121e072a506c7b506d21d747cd4a0b8c1a02fcb36424f867e093a504c365074e0982503c3b50f61109e20f8427082d28161d2838694030e0c072461f8806184c2e14577810a3f221e9c00b001a187c30b812c87970f2c1e783d30aee04fa34cc65b0d321a5416489ff868203924fec35f01c927ee1b283a728451a2e1bd868a93ef18244fac50111d91d5e0e985e3283e1d5a4f9c583080e4f424f8c68d185511a6234841c93d701dc98849e5880e46ea4f1c109064204f246bc5250bf6235a040c64b0126020434886ac93c318840e449df8bda146409c49dd8a3a02024ccc7b70baa17fc3a794e893232e9c2ed95c112852636193813e92fb042c09e49778baa1e324b4c37d074e03924b3c5ad1b55256e15282650cda2ddc1d28208928b4fccac081d90e4124e6ae883e70b8253aa466c8cd01ca0d741f2442f885e144c23c4935893e24b60ec84a0924b0fe498a8faa819f07040dc80cf04ca52f41b248f7a86e4cea46ec661275923462ce8513027122960dc812a90f3464c112919c9043087c81484432055207610f8ff68ff74074a64901a831f0dcc0c747d385f60bf48be456d8c3615b23e5d1fd241a113c80447bfa36246fc8ba809d230d1e868f991f90a9a47d23b8cc790bb231aa39bd3151be11c8e1fd939126262dbc2418df089cb139409c47178996107a382c21d109d14de2928f750a6d136e27f847f09b51bd61bf81848d3b0f5441181928cf317ec292857b2c1e239232ac5811105194e1128e4a8c9f009c0dc812c80db009c036464d84024e3c08a464983da54dc7bf423d88e6045a11cc239047a0392320c5f7071a4fea31cc51108cf119c20d46358b1e15b2313c5ad2621175e03b84d30be917269bb842a8b6b144c28f94168aeb001c32f415f86fa0392027c04f02bd152e0278db48253013c0944523809e39e2284c04f1cc1130602784c089ef013c82744e7809e25f20f9c04f03e5131e02784c6846f013c11b44b7809e368a239c04f29c1115e02786f48863013c273442d809e12da20cc04f1715104e0278c8c850f013c14343f5809e560a1f7c04f2b290a0e027828287d7013c46843e5809e5422142c04f05090f7602787fa87a3013ca9d43c9809e55ba1c4c04f29210e1e027948e86b7013ca7c4351809e115a150c04f279908260278eb080ab013c02a41df809e0d6a0eec04f16d5076e027892483b3013c7a24139809e1952072c04f07e902b6259849e814f013c01584351cc24ea204cc69f0b5a303a040c0992b0d01f670c8e1b0ea236fa036c1b91a2204b419a8150809f020443c806d009e3b5c2a7807d068e03942d288c680fb1084320807d0412193c2b788790a9e02041fc87d510ca02b41b180a703ba3b4a056c08110f207640728be70b4a4c62027c0ad0976013a087c3ff2b6d01b603e81d903b601b42d28183068e020402783ff10f2043c2da87d510ca04e47c48f8f0b5a4d24b2a8f9d1f32547c7a64139810201f40ec81db0b4a16d43ea886503063b5c1b1807d03b2076c2d28183068e21e49a481391f5216b47e14139809e0ffcb48410f9dae01f40ec81db00da16940c0800901020ff43ea8865275213ac0ec81db00fa01b42d28183068e020443c82e32caa0bcc5bb8f4c8167134ca0c40ad815a02cc03685a5021d02ce0ef81d9015a5214040887907f2043c2d280b32c563d4a087c07d02721f2a059c8790a9e020446340ad810221e40568ea9016601f40ec81db0b4a060c25083631d4a16b475b40ad80fa07640ed80ad021e01b42d2818306c63b5c0eec5ad1dd1043e03e808107f6000444f847d0bae001402784d3082502b603e808110f202b41b1965101ca3e8c2d280b3918e153c03640ad80fa020402783ff10f207640ed80ad00da16940c184a1068e16d43ea88652caa4d247a895b71f5102b603e8081009e21e40ec81db07f2000446580b30b4a060425080051f4602b420f40b38166127c26880810eaa21e42a78ed6816721e47d1854f014d02be1b8889c810307640ed807d010206040578627001212844528b9e815f0a84087807d03b2076c0408181000a060c1a3804f07fe077c05780a1173e2efc1e893a904c20e1c36282a505c6197c3718388815f0824320807d03b2076c040864f021e15bc0c18347009e21e40ef81dd04b60d4425e83d1177e153c1c382e3145a54f405980af1ce10e1e43c854f17d50d4602784cb173d0a860ec81db00fa02040c0813980122292087c42100da01f42d280e51dae13dc76985ad06c63ba2036c06d021e013c1ff88791f1e1544a7f8f98821f150c43c810f0216043409c82a10cd6013c104864107d6076432483dd06222f6c63a85c28273150c09c42a1809e3b64339803103ba077c49a83ef054a5afca50417d8cca4e5a087c543021e04e60b2807d009e076c0ef81dd126a150c10483eb03b20fbc1ee8003001200c40c083110272095c1a8862b070d04e6332845b0866126c20d410f80fa043c00485d6821f013c1ef804f0a8638c40ee81df126a))) (q (ReplayFast.packedGroup 6 0x2aac54b8ae915e22b9c572837103c6176430484ff04563cac022858684570e843da8c330c5a2214423857904564f642c3c1f9159909be15e82b7193102be0ea8c330de61bc401a814d064a02bc6ee8cbd1bc233d426d8371101a18b2057c1d518661bcc3788035029a0c9413784db101a02bc67b8de5197e0dc431640af89b6509c2ec858703aa13fc05784dd19fd02be2c381d5064a02bc26e881d198913763da86090c6d09be03589c1198209bc03d808901fa2dfc23fc01f071a17dc7e08068815f0754a13847f09b637b466083a1015d136e2c3898c88ff18c44c6414d9a6e2af466f8d3f194a34d4699858703aa0cac15b83a10f6a13fc30485d91106221445a836706ee0dac5a78d270bee05340bb807b1a760f2e23f84ae81d303a469b8abd19be26bc69f8ca51a6a34cc2c381d506560adc1d087b509fe18242ec88830c6e221447388ed116a1ffc1b588bd12aa1e6c1e58a1f0d2211dc03d80ab095e136c2408bf1261d0f2e15b803726f503a636980e909ba0f2c15e867e8797330450b8cc5193232fc65e8587006e02dc27f86090bb20f2a33fc1e30ee24094811901d0cfe240c9c68fab20411dc60ea87708d2f406c93b822524c91376348847700f64fb4055869709ba0af413744dd83aa0c946608cc5193232fc65e85870f6a0e8427f86090bb223949fc888311ce203445a88bd027612bc26e84810ca705d49c684de84df0c941b881e304de214c42888b90ca637b46f28de109fe176425784831761194e0ea87b50fb20e8467c8cf519ee161c2ec84ff0c1223b2074c32515562a5c5788ae715ca0adc1d0837103c61ed407489e90d2211dc03d80ab04de212c9e9874d27ce0a5c3298f3a81d313fc15b832503ae02dc04380e911a92076192837103c621a23b8c325006e28d450d8a170f6a0e841b881e327811a060f18ff48c5f400440e8ff48c5b1ed41d0948284d31b7c13444518f6a3e6a134c66918661bc460a819d150a310437986d30d6e1a8c35286b50d7219ac336841703de18b4321863b0b2618bc1348c6918fa2a2c6138c3918e2306c63c85050f6a0e8430282b5064e108c1b8889d1862255c45f8bdb0f3613643a5847d0b8509a661986f10c5e3104379873104d230d46118a8718ce305c6378c6b064e0ad428083710f6a0e84618890b2906177461f880d16760cdc3fe838d175e0bde1d780e484d314142ec877104d2320c60e8c29187631cc3da83a10c12303a134c5d90a0a0bdc1348423183231dc6128c3706e20ad41938c3084d3101c964927125964a6c7b58681120a20e43ed826885ef180c3028c7684d317642038505187a239c0f288a303ce0dc4134845105ee3ca23b8c5d9080e14145448a8f0c121ed49e8462f83aa2a245458a87151a101c2118f668c5b30cc3788c410de61d249ec831d0f2604e462d85050c5a1dc40e881d50c5e29945418a8b151e186c2038bd9151918b63da862d18fa2a3c20383bd1ed611247be47718a0a17e462089f30bf2307c63e8c271872306c1b882b50ee22212620c5830b162a2a3b8c5d917b63104307890b0ee1316e2fc8c1f18d230d46118a8718ce305c61f8c6f0b06075428082b506e2242c3da888518d6183c5ed419d8de21674351866b0339305637982d70d4a19b46104a85950a1a8c62c4a858cd230cc54286f118ba161c0ea86f30bb21adc35286b50d723052619c5a106861d22610c34104ae4e1c1284c15982a316c6328c2118662a1430484ff0f6a0e84607c2b5064e303a618c7b5074218144424c1f983e0e741cc8c3098db14144f9c5d913e5310e1b881e31ad530f62ec858311ce22dc258426ba7ce4f4c1354c2ba4ca49b42219266981f0dc444242d3859a0b4a5fecff9089246c25fcc1d315d22c2c5798ae10a0a1ed430285e1072e4fe25f5c7b50c0a14149fc4be7ad0e2f761ce93a68dd31ba432f45378a0a101c29b4bbb8f6a0e5c5dd8f5a97b72f6c2e985d918f52f6e63685d118d12f6630287b5073a1c2c7c093f897a318f4325856e978301cc6d54bbf80e6311a289c4b30271103e33b8c8126ce144c2074bb787fa50fa111c6e50445090e1fe824289bf0fe432b40ad89be02b25dac91507ea138c9f9429f853e0854aa68968976312043eb4ba98cb21bf25d1c5130a42034a5d0c439086e18e459346278d3e189a27ac027185d139627a84e4973f1a7c26986269717198c7c8473788861cda5b7c4431f552dae23b80ff0a3a1aba146d3ed09860a34a8984f316cb11dc3574b499c6a3db46884b398c964f3a599c0771af92cb60d385430269235615e837107a92206190810d027519561d383868b03075432a44c186fa13022acc6030b0207542808423110223542ac481f86e623cc40f81928a231844288813887130b241f483db07112c9e30b854a964b0054598846b17421b642c785ed0c2e18e409c4b238e721b8cb3885ef0df52c762008bd08fa3198c76245678b5e14ac03c83fd0fa113a62b384e90869103e1fa840f0b7612822c4c4cb0b112c6e334959095ab508cb2c86bf27d9291652281fc950309ec3158a7f84c609840fa94db059225a2533c2fd1e5111663358a67281611642b3813894fb013c1304a7b88923c3468b4a79928a29c625d951c94df312cb2683e694db01a4031852108e129ae26993e894af098c130835d06ae295a534c445043a) (q (ReplayFast.packedGroup 6 0xe346a38af70723136caf08ba6871b17fc3a793a3129e2544a15880d0f162e9c1e28d45157e346c086813c86ef07440ea8a7486572e1c5c88b9717d62dfa18fc31f07220e5c6c5431f9b860e746b442f7957e2af45f58aca84df0dcc13742d9aa920a1c5e5825085a7095c12c864729a60a1415786d109422ce2137c3270c0d09ae5ab8b891732068c5c0422b971e2e145ae8ba50347101c4c8419d9ac234b469c875113c90546302814c8113352457c8e05171a35fc086881e810f021c04485db0bba2e32044c087170e178c70140878bb2177c2f08b9480932be42828aee80770d0416b800b007600dc353808707ae53b4024408785ae09fc072404992b6094201dc2d72972308201bc0870cb6002c37986a505a60e0c01b834105ae308407283a51b9d00de3798087001a001c044859d0b4216642c9864305a61a8c35281f5001601a401b82d91e960404054864102ee05bc327803b136226944ce89c312da27144e3804903c6042c29291ec807700dc16c8087001602242d0859d1e96523400380690b320ffc35186f30d4a07d4200832b0112021c00383ff0b421674005806908022ff48db4037811216842ce80870016001c03486f30b320b4c1c186a30d4a07d4052826b1b32067401b803b0016001c03481f504dd00ee005865b066e148c108803b132e25744b58979064e068a044c08707fe1a8c00386f30d4a07d4005840108e208ac37882f700ce02940a893df1b32067401b826f01124f62137c00b0cb6084c01d899712ba266c4b58979063e068e01c8cee81130b4c39e83a50dbe022201dc3ff0802068c01d8821207500ee01d803d12b10546005800700ce1bc41bb873d02a209ae00380a50016019c0fa83ff080236640ce803704d609bc20387fb0076258a1bbc0070016019c1ff86f103ea100432d8c3327b2084c01b832b84d609bc0d14037800e002c03381f5136226944ce89610d0200dc4b642f78456021c20083ff08e2002c00382d905ee30cc5368f4b2c22040217bc2d905ee0b4c043865d0cb61cf43d58089074a0e9c39786170da10bde3c9813885a71a9413142bd8b7e1e0a115c6a50de6021c005865b06820b5c610874901120abc115821484df09ac13781e3136a101c4d9426f9352101c4d3426b9342101c4cf42698016003420085730c3604aa115c3370de60b5c04486a5061e30820cec00b000e01a44c189c312de272c4d08965007a15da0a6c7b527f103a61cf8a0a815f0b5c12840898f2a0392043c6e90cd21bcc3788c15033a09a416986b70d461a9435a86b90cd619b420b81ef015e021c0ea858b007a03a4044814d194e32cc6558ca90a0a176411584dd00f6509c4088d991679053637986f1029a00f42c5832b03aa09ac3da83a104de332466785050c120af444288e706e60da445b8b43196e17dc6cc817700f60f2c66942bd87421ed42e785d30bc2334c5a181770c8232dc0a981711eb62ee4a3580bf144909be3da858b03aa136ca2a942707aa0dcc1b4826f198e2d0465a850109ba17dc0bb85d1199509be20385d9077909ae6668cd7080e46dc8d1821f2329022607486f30de2053401e858b103a02220fcc3a504bd022601e858b0656075437886f3186602246a18d5b1a9a14143da83a10c1207e426e8885284e0ddc1b5813d16aa34ac08386410ae605bc5e78d5483f3173c2e985e11aae2d540bb8d991a5601ec1b58c2c811300f42c5832b03aa1bcc135880b101a509c45a826f1a9612c404481f884df18b41bb836b03f212c46a08b511a52140426e85f702ee17446a3426b807a162c19581d50de6204409e810703f209ac6a98d410f6a141461e85730c0a353a135c58b027a041c0ea86f304d60e342b9826f04563514086897d1a362f3419b82f684df14046a58d61080e180c2118f6b187908ae280822a84d714045a88b5d04571ed43048c3c83f301ec6cc8b5316ba2d441d087b50bb2101c282860909ba2394473885d114222dc40784ab09a60a52074c6f30de200f40ea80e903f233ac6728ce119c61ed42828609187a01ec0448d99168d07e601e858b103903a62c581d501d1053601e858b03aa0af415b80e9993e326c64e8c971942136c28285d9284e1372043cc33010e0af415b8a90810f1bc43798c33010e2ac45528ab9155a2a445578583064a1ed428284070bb2182462181f9187a0e741cb8089154e2aa452683371e81021e37886f3186603a40d18e4f010e078c54c814d1539021e5618087157d068e34b87fb089e111494040878a0a101c34b81f9029a078c5658ac10f6a182461e807b010e04044f3414d95462a6c3da860918d903a637886f3186601ac0748a9315322a745518a9b064a14142c184070bb21ed41d0860903f230f4442807b06e60da407e8a4b152a007c0d140e98de21bcc61980e915862b2c55f8ac1080e1ed42828609029a30f40fccf311e8e087c7bc414d80d601ec04480fd08fe293a074cc33064a0dc40f18c2b03f208ac0748b0b029a2b4a115c1f903c60dc41928c3315f62b3c0a6c7b50742011413540e98b0630cc28284070bb23cc49388f3301d22b6c58183370846513458840e9874225ec61888850bf2182457f8ad114e6164c6dd40af982a19a437982d30d4a07bc0ce86f10d46105c336866b0d721ad435b826918661e1439880e9006a0534192826f015e) (ReplayFast.packedGroup 6 0xe744cc8e130b86130c0a480651476001415f813107aa0734a2a89e317fd020e1b394d30c8e1acc52181f52a920aec48c8005099e04c49d481cd0b8e054c04a80e10702020c70a88551721020e1bb811d01122ba452c8049153a27b4211808321ad03861bb80e116162c245748b0500922b8457e875108464bd2070c0891b7a0b746c34089813604740448cc11ae637b40708a2e823b333c7068a371b02038615f890a8137042c0868bd6812b34dc6aa8d4d1576022621187ca810f0b5c35e94f5010b022410a800303e9012e1a0818c808f00ec1a0804b008e15e40c6404b868253fc4f8404785ae1a9c01d8341006e011c04d86ff046a19643718749289a190c31d8c330096025404380851ab2350c5618d371aaa2d543db837b0f1a0754282894711da18143018d5b0d763532042c6a701c204740428b0b16122ba452c8b0515e62b843da87510c0a14143ab408585ae1a9c043841702ae0da409f8e031bd638745ca8e150a0a1ed41cb870b0c0a241c6c4819100f602140ad8c03147e1b4406580fc827f0da4193878d127a250c9e4880d02b2385c6f3875123ae46ec227813e82b305645cb83970ea218143cd415991e621542a8835323a5055e0438b711b8636b46de8dc11b420dcc3da86050f1a1414a158580823b021c16b86bb0d7a1b54a7a808903c204740ab8dad1b7a37045f28db319e2042c3db860a82af0da40ab886d10d6208c4a1878d1806289c5ca415786d20c9c17540e18d4e105c07086bb0daa53d424f812f0b860e3208ecae105ba2b4a070c6a701c229645fc8b0481c31a9c043841703aa03848dc91d923aa04740ab8e1d1b860d4c42a415783aa055c3a883531bd6113c13741579b5a36f45f58da0823b0c7c1a7815b1b860e8467840e1972e0cac1cb8b70812b026c37f8341140a195432c809481370d043758599275e1d22024cb0b160a1c2c569404785ae1a9c01d8341006e14bc37f8417046a19643718c330e925134321863b008e012c0248655140a0256a768089833e0942025c38b034a552404a809b05b20c8c12c40498a5e0b5c043804b01c201240448adf15f221540a9815d0b8e2bda044c0e10a5e021c024811d06e60c9c0c181571b6202240a9815d0b8e381a044cddf0c0e02242278445077a470208ecaf503063812024c3730092060c08e8dc71be6101c29d8193237504761b981d3023a36a40ac853923a6064e4698353104a064a0acc5250aa237dc40f81530b8d055e29d91b511a61544a1388f2823b14140ab404983a604740248aef161e055e2038ec927a215248da411d83a61edc42a868b1202054c4a185c7119e14ec20384a915d619e457640e183a614bc04380e1157e2b2455e8ac50f6e1a2c28284071286251c47688cf0a9214d2070c52f010e03840ab811d02b22154696815302ba171c6ae41579a9634a46a486d510aa055c5e64159823a1a2c42a894302a6233c2e3853b0a72056420385250daa37e208ecd671a7a1b54a7a8407025e2aec8b940e183a614bc04387b501c2352469e8d5f0c0a31b2070c7b50f2e1a2c42a8901128650ac0a988cf0b8e14ec29c80e1033a12a4302858081c3351c2928d44809714bc04382d704d6012ca7a822b0f6a181408e8b5116b62d3c5278b4d0a0a0dbc0708580823b1ed408e81d503062e346368b8283070c9c5d383750722250c01a886b04b20784175411d8f6a14bc0438a5514a629845288505080e2e9c3a88f85283d012e135804b0e1608ac35d86d50866127c09785c3030604740d182dd14a1068e0869175026715348bc404b96c62d845b481a31695011e1a0803705ae14bc37f86e30e9218ec321944d1866196411a86a7082e012c1c7828501ca0e1c12882590716008c09994d3042a011c35f8065093e00142e18131030a0bda099c52f05ae0e3c14282510c8e18ec3d886a7082e085c369815b0da21344169404b868200dc29786ff0dc61d2431d8235009653d401b852f0dfe19643718341289a012c1de82350e9218ec3218c330266171c50286a70942089c1e5415b8a460a2c0ad43cb96721b4413f8522877b191c5ba83168267281416b86a70266170c24f86bf04c90b66aa4809b04a21f0412c413382660ebc0728315071604940c2413383060e2c0d29549012a026c1288259040e0192025c341006e0b5c29786ff0dc61d2431d8643289a30cc32c82350d4e105c02587b10d761b541d583d7025e127c2e182f703060694aa4813305b104765a88b59023a2d3a1c6c18305ef46e48e8917d013a463a025c63b0c860b5c353852f082e085c369804b0b86127c26884eb05a746e48e1946d23a9011e16b8477008e0b6407e404b85a600d423f838d05ee012c1e583bd0a6d012e258804b0bfe2e9c9fa93a2896314dc1c88d61096234fa29bcb1115e212c6292840725b10bde23f838d09620bdc6b281a31bf10bde0258ba7127a250c9e4880d2746136c17b44b188fe0f2c719447f8ba2176c2ec8e0685ef1814586404b88fe2b145638abd0a4a012c17b447f83aa11fc3128505274634e468c8d3b12a21494086855a88ff1ed40a893f90bfe35721e5c3c52746254440683cb03aa136c0a685051a790f2e587804916262bbc292804b02a10f162ff86051c3d0ef67008e2703aa14da1c6c38d1a962bec1c88e08871b0e346a48e0515f235fc5f384da871b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2bc034841d087239040ad91bf0aae414c948930314c64b620add1ed23ea482c9008a692015053e3c786e502ae053c3be41598bce18449e34157846a1b943c786f90d5a0df419e86df13f9053e3c786b50d5904fe34b903b043e40a209ecefd09bd04ce0278264824b0fdc2c2411d861e0c24072411180220fca085c4bb0e42165c20f40fd87ee110c73581110cad038603c8c90816b005c25688f5286a544a04dc2ab04c2277406a409580564c9a044c01f01de3e7a043c3e104fa295a042c0310ce60842040c3f91ce501f622d8ba08097087411491aa809345d4099917c808f04bc0988103039500ee16b803b009616742d085990b2615e431d8047068200dc39d86ff046a30843598659010e012403e808101122b145758b0f174e176c49e89472792025435f80831566021458640958f6a1b4457f82af056208144fb81d103ae29dc4f793c3029e0732044c2d701021acc2bc8643011233646af8df3012a1b4470782031b26026c2e885dd1c3e2e640bb82dd1b8d026e1ce85010c120c9c0ea87b509ba4fe4a1382ff02750256193837103aa1ed42bc86bf0106343c70f83c507420ad42e8889d07aa221446994550a76113426d408983aa1ed42bc82d70bb6060c6568d3906f21ccc49e8947279227dc6a786bf0106339c6ae8085874217fc3a7879a8103389c6b08183162101f601b83410076011c16b804b0b2616642d0859d0e763084024863b046a1bfc32c80870d66129432381f70af2190c39886d300fa1afc10182af056203941b38081012a0214044809b1c0238cc70885c30c0611f40708880813707543db85db0e66060c05a89471aa6180c4fa40899a4a060c6cf408581ca0d9c3028085013603f469180891b0a365419385c3027611f4070c8091176038207ec7b503aa176c3998183128e27dc68e409b9af6060c68c40858e160e74190810d010a21bc1824095812a026c5668aef010a4fd4399409b8c0a026c49e873315b22c4c04285c312a611f445e80e11601026e30293c9117602145688ad7084614042e1847d09b1025658a8b19016a2c0c2e185db0f1a180c211850108fa24f445d84d8810b1c2c5ee408181ca0d9c2e88525010202143da809515de2b64580870b08464bb204ac089012a34f42ac8d508113041c085810d039a2f7a042cd9f1ace2c640868094810317ec29285d1042e1edc4bb8943128e50ac4678535013602d407e88ed0b023e342118b0280fb1acc25281f70af218ec10b86d1010a020c03e85d10a4a17ec04080890f6e25dc4a18947119e14d404d80b501fa23b40228a5b1f5d03f621f844b25d502d669f818315e1026e3db85fb0e9e3edc977930511da111c34395271e69022629285d1011234f46b38ac90f6a075405a40898112026c0fc83148137020429285d1020e025458c8aef0f6a026c1e685250ba202d633c91cf088e46fa04dc5d1020e025455b82b507421ed412f8f4114c2074c3f183d4812b0c9c29c818b0275022629285d11542337466181d5064e1ed433c85390a1a234c50c94270ffa04ec5de8107075e032c0e6408186ce03941d2808101120dc41b48cba81130204658836b1a6102061bc837506de328a03ec07d01020de41ba8cae8103336c1b88d6280fb01f46898b131c66336c6b183a1056a075419387b5280e21ea03ec5790f6e176c3c6893d28561d3403e8d3b158e33a46b28caf03aa0e8415a860511060a5c28680ab14462ce426180fc80fb060c55a8b15153e0e8415a829280930b5c31d82350dfe196404386470d6615e432180490406081c3688083011202540408cd3160e38646ab8e1b1a0a07543db83270c0a0e8415a889d08a2252403e868b1e822e4a04ac09519aa0dc46ac409586f20dd46554081812a075404040959616025458440818136335c70e8d5b1a121edc4bb8327056a252444e838f073e0c540408c04813717ec3da809519aa3564683832707420ad41ea8a0d28aa37041d28315020e23ca04ac5fb0e9e25dc49e93c9035e1e6c1c783a1062a2f0c040c107024a0202044ce1519a2355470b8b051a06384c1bc81d5064e0e8415a85ff0e9e1142041c63b0c86506a040c2d7075e03941b386ff0cb21b4435985790c76190c05a8259148607d4aa48081099e11f424d84f30396054c04181d703aa27b2041c0830136181404a811d01122c1c6f48039147904766f58b09007228fa05ac3af0c86011405a84f3110e4dd426740b5806a15e431d8b7b1672283c0e5847d0292054c04180950137387470d8a410f6e17ec2ea8977285637b42868882812b1ed4302809b0112334c58380951a09026e3da8cd51612341c04ac32707420ad443f40898baa1d3caee89768107356469b8d5b1aae2884286899880930b5c04386b329a6021435f82af040a03941b3808304b2022402493c3039a040c09840498c8e04bc0248d371a9a347c55d8d5b08461c2c9074049825e00d4323804901fa024c03d809709861f042e1810502a60254193809b027a202ca1593a1031e2e544bb8b92812b2c2c5748afd14ea296458387b511fd01261bb803500ca04740088015099e11f49d485c702a60254574804914ea27b421180b522ad02563018327013604f440488bb28d60254070c4230a02136204acbf51bda0e8c0d94089806a38546688d551c2e2c146f38e0b1b0e1edc0ea83270a02) (ReplayFast.packedGroup 6 0x281c1358b168a2313ac12484e908064ea424f93b109ce1c4c0ef44e989d6184c9d444dd8cd21b5214bc297009e136e39f824d078d0a5ead887ab0f5a54dc14b80e506822372118c231046603920f9c231046607cc17780e489b3116c04a44cf89762ed420f44c38b3604c2258c2cf13fd12a6a1d8ddb2a3111fea8e95af09e6179c71a83870386171a23bc54d1255114689b90b723e24a7c03786d6889b4a942d6929e8897014c477444780ea418a21bc07900ee417a079c0e50792007c0798f9e883352f407244118c7e210a14fc29f0e5a37120e7c229039d0f3e03c83cd8d3e36ba1e5cdf10d06134464543c581ca013c79743bd80ee134c65c43bb89a601dc09243b78a8637221dac7df0e690ec62a18d10874f5024a7b94028747134c2aa43a18a9a54b21cfc54f02290e762698058872f1494249439184ce2534131438f906e210c5d5438d8022045a08fc61b023e07221c5c3a7140102be28e80ae870f009c06c4385a14a18a207dc51d01f50db633b84e306d90dee2c8856e86f31bfc359852f28f5035ead7951d09e6089c155945704c2277406b423984724faa1bbc44f29a902e61fc80b90c9a0454a2d8803017a4de205cc3f90172227c21580bf01764c9205cc7db122e02e41004375a3da48acb46912e86e319bc363436faaee128425f813886db4d9c0ea867706d730342cb836789e204e21a7c43d1bc50cb617e88e8865713bc09c43238d3e1f5a190c595110d0c7e9028103248d0c560379378861f01e462343098012104a182c2fd2a210bc6600887c85d716b447c42d99412098a16ac6fb0dfe16649ec42d38892089447d85ca82ef17ac0bb42cb84ca2cac1e442bf8272150426286dd0d550aee0188673002a0ac6a17845d055e2c9c21b42af87763ae214fc22903cd0a6620195ba852f196c32441598af60562149d30100890a1634f896680db040c03640a789da029a137c02b249109ae32c841084b30ff4422416187f20582128c3fb181508f61fe968e846b261c20c41918322290a0dbd4c512b5056e1d1815a816b100c05a4083810606da01dc68f007508b637187d0845700bc274421180264e0a103c1030c9d0816006865e84070f7411e41f98cd63d3a0f6c29922fd077e33081ec83ab006464041d1802608b20e5c01317a500a60148bc8812b13e404a41b78bce14420d7c59713bd069633692a683471f843dd419f8dca1e420cec3fb16d9065639586190e4d064e14c8f2e80bf148402f82d48323006c20f86f70d65063ea0781fc83170024002807d8cca01f20abc009000a0364069818b02ae4e720c6c72f0e4e4f545e8861b0b2604e20c5c00917464e7a0c1c66d00122ddc15294b90422567c502826482e3096412983332795057e17886fc82b718340db41598ba2235a0abc51d0835053e3d0814f255a153c95d414f8aa2155c954411985fa4872064c3fd265a195a04bc615075205ec0e54055803e0362025c62f009621e2023c5d10cf1011611a80450dca1e3c37c833d008d0126321864b099d011e1c2827501ca0d7c3be8265076a0152022c6e50f1e1be411a833d0e963cfc356851b029e100c003840107fe00340058159012e012406486bb0c420edc0ab8781192a133c09c85c500f615e42d0859d02a6193c0b8804701421b7c5b580e5006a01141b38119032a27244e889cf13aa25d419685dd0c0614041e789068233260c4c5898512fe26043db85db0f0e180c280941e81931e3c372877d0446179c30a817b0b89012604b878f0dca01243be94570445012604b814f00161e3c35686e50df208d419e86bb13c21b0402481df059a3e2a024c09713c2054c372878f0df23cfc356851b029e10040ac83ff08061d2c3c08c9502e2133c03d804913aa06544c24049846a025c1db86e50f1e1be419e86c11e7e1ab428d814f08060ffc64a84cf000e27843c0817101e20394177865b0016046405080c9042a188409c873b080201240ad4119867a1e3c3728119075e060c3be40978dca1e3c37c8f3f0d5a146c0a7840102b2002c0068235067a057c04b81190efa0ec40c1c71b062904661be83a50a460db408c415f8f1e1b9409a812d0b42057c3be86df0981057e38d86db27b105662c980af04461c6460940af8bce183c09c4097846a1b943c786f9067a3cfc356814f012e057c05740978f1e1b940c180970efa062c0ac86df03bd062e00580d901a60b2c4b440978a36100c1ff85e7099e002c00686bb0c261ddc06985c5012e05fa0c1c00b044655d435d837d0756036406982cb01c9057e20085730b263d5c38c8222815f1e3c356815f0db6053c005865b0f1e1ab437286f9046a0cf40c180af053e085435e877c83071b943c786f91e7e1ab428d814f08020ffc0c6800b000e07c40c58182815f001c3c786ad14fe02ba0c6c59d08e1062e0338069029216842634183829e0ffc00384031e7e1e3c356851b0dca1be411a833d0306179c59084ce83071e3c37286f9046a0cf46e5957482bf053c32d878f0dca1be411a833d02be18ec3d2872f0e91057e0a780070f1e1ab437286f9046a0cf434786e103e2057c3098dcb0ef9057e11195750f52057a0aed16f22f645cc5318ff0809301242a785512385053e372814f0cbd056e2a186e50ae215d479f878f0d5a146c25286f9046a0cf4172861302721d0c2d0859d0e76)) (q (ReplayFast.packedGroup 6 0x12148c74679868e5992242c4852305186eb6184de890b12148c591890c3619e48c8467f8a5e2d1233cd1870c930ed434f86488c9f1534a0e461ba30212148c591890c9e46441da869f26764d649c587db176e23c499493370c363fcc012864b087a1024252918d043e079434182670da61aba325c64b087119561da918905fa299c60488432d82427a327d191076a462434f933b26b219347f9938b0fb61a7c5db933717551936598864b8a865072324c54d05d5191e22187231cd51906133863191ba598c7b2462f843e07b2316c4a5094e4284312c2811ec918861a3965e8c3708749b846138522184a30cc3b50fa918562538f348c2756c41e387970e621c32304c4a714d517362539606890b1214372878f05260e947108312890b12148c74579973a0674b20849128f1121646d8485230513ae912922d244e15342bc4485890a1732246c48d085512162428609247d121637293f1008a0a4c1a38609076a14bc00580db23120bf4b3b933305c6477c43284eb112212144de460d894a1f3a304c6e5008a0a4c29783471d21173692186090b9a48aa305c84326e11736022852f249a173492c46098c12490a182c3b5060918269f880450a5e0bf48c4860913721034445930d0db64dc43bc8217050224dc46e4609894a129c77290a08c0f087c2e446018db61dd43b78e292b6117fe2539640874f0a04b638d0a857708740f6c2fd0b9105c610e85c8810b0a94336803105760e9c04281ed02e111eead8847b1efd17ee3368c748bf32f842fbc52f0089177e09594df0261176e22489248bab0b942e395188613153418445d3876a3894a1f8889107223c429795c503cd15962a68d768a971eacad842af802a19bc22e802508720abc2b2854a8b9700bc03e45c9876a38e22e3c52f2ce1170610e86008b4309fc12f429f8cda072a0e7c1cf1af20a7a2c8c3b510e5161e989930d08522df40ff4585a8ca08fa2c0c66317f61b9c3c78739105a0a4c0d8869b0dc213041be83390e4e1e8c0724579888638ac6db869f0a5e01149184323876a0c8a29dc4d10a7515de67d88c680cb166c2cb8064886710cc131455fa68e07fa287c50f00c9156e17e82fb242d156634f85ad17811556a4c86c10e4906fe0df80d28a93164c39d8e408a730ed49c94537aa86061a226c44d2539148e2e481fe8a3b448c26992568a27108c20545118a5e159a23dc61d08f513de1da87d689d7551c2f293b90269139e8179051043e4082195c4e10655138e00c80a889730d4c170436789c60d9a1fbc9350835064613d8190876b0fdc1da449d80362a0222bc027112d114601584348867025c9d4441da8ae4ea21fcc02b01a903362cb85408197032c066806487ef0fdc1fc44138a3211c214cd4fb0531103e49f80af15b908aea7d87b0820302b4015893f09da549457180a70c1e170433b822b1da204021fec00508390fde1fe83f687b700642074101876604049ce83db267d0fee25c851287f30fe41fe91be876b0fec1fe91c6865f219c9a442c1aa4a179c49f422b805e13b411584b3058210d2184c9311bb62492160c561027109ae1ff8c84835f1b040c6415d89ee13ac9d4849f07ee0cbc2888309022e12dc1ee815d0b4a1084a3e82c10d4e098c1a3882f02cb39248d6415d880653fc33584eb04d6150c21993a9093e179c0b285bd0a3204e42ce832f080a1444184811707ba129401281af09ce0b04351870105ca0572135c32f0a220c2408b802514ba13ac9d485a5093e12941fb82a70a5a231c4609329076a01bc7ee94d904d644421dac32f0a220c2408b802509d6127c2528fcb29b209ac849432f865e1f1c275935702c90cbe275849f275216f425f857904d6148c52e84130976169422b82a708060f741978451072353fc951432f89d6115c2098025027e0fdc1fe82a7065e42a4b649128865f0fdc275849f094a4ea42d28413004a0ff433582a7093a0cbc8a590cb190e01bc1c8432fad4256e446589050fd614b42a18551086610f402086850a3a010c197839b076a244224ecfe31f9e40ec71d95b8827f127409f452394ba13ac24f84bb0826115c1fb83fd054e423488491f100de09ac1ee92032b7e479a24ec6970a4608a4950416589d64fcc0b2447b8e3e53d20b2c7c709d619ac0b28433004a12749d4849f0bce171c135847a89d317b42a043f789d64ea4275849f094a104c01284f708ae14dc202866b054e4fb413584b508f612fc1fb855f086610f427491f5221e402c848921b044a0374a6894d889d319ac275849f0a6e1014209802504d612d423d84bf07ee157c219843d27da129415391cf09d23fa4aed8fd489d314dc275849f094a104c22b866b29b2222c98688fb0a7213a4737853b9822324c28e4539ab9e42f2274d4d911161fa41bb8225235111ee31d860f08f610ca1fbc4eb093e0a9c9f685e709ee1f1c184866b0b8e0fdc36886c10f6218a41eb954287ef13ac24f841304d6129401284f708ae14dc14883f723ea402c90d8c111bde53621fbc41309d6127c13593ed094a009422b853707ee0a9c8e784e91fd23f54817806f2cb913a6a6c888b261a30448d442c18f8e13ac33586cd058213a450345378a6e276a25fc4bf096a04e229bc4bb236914d6037807520e9148e10e86968a3b089434145118006104a135c4eb1efe092436d84e90a22) (q (ReplayFast.packedGroup 6 0x52243cc41d9803212f433b84a103b2106a1b5c40306d64fc2314c2fb0e3d0dae358866106d619a411382ab2a3a13ccad7862904c21ffe35386ce86d70dac3ec91550cd21fec8e147fd802a25121b5c07100ea419a076c0ed1b72006425e892d0ced03b66dc93670cee03b41b54385870a1b3a3fdc0750fa91f8e25d801c81e703cc1e496248fbf438c98187d780e21f5630c96668fa34b242e591448f9b01c43ec47c980420e322e5c0750fb113ae8c480390f5a1a042e5869f0f9a108432d922b245a48a43e484eb0746153488b84df124a4d7421e84490a4e4034297801507fa4c722e5c7cd084248c492e86690b96498a3e6c7cd0faa1a7c3eb821f03da1f423ebc66b249d1f5633592528fa319a433592508f9f19ac91f47cd8cd6489a340c0390d0219b48c146818f9a462401c87cf0faa1f443eb86690d011f6630c95b88d03087c8c785238a9a374c17e86810a451f5e35f8dd30cd2463a3e8c0390f9a1f3c10f86590cd21f4492d47d58f9a00e43e7821f0cb21f1433492510fa34dc442093310f971f2c99e47cfa45619a4336866b245e488c9138dd3118617dc18d47cd8f5a46323e5c34705251f26334922e8f8b19ac01c46798daa19e434c47c1891e12249f447bb8cda48e23d6c661007119e6998956a816719e4a2940398f5a02cc08780388f5b1eb401c91890f761f843e0869f23211f0632b90ef1666461a3ddc03901661eb404287ad0f6a00e23dbc4d301010216018808516ed1ed61528f7f2b6253cca2f47ad98ea02ca3d5c54d1239186e2a7861a8f530bfc34747a3a72a137a3aac38b29c917e6116941c8a3b1544a0e430d8a9e175a059c03901660a8e3ee8255801606da116d3590da902ce01c80b3054608b492391890a9a095448e911a845b46241868039045a498c2d6869f0fc24624891851d13d508b62a6891d045a1a7c3f09124845b153432b935d04590c3601c9189061a17e439191e50c1300b40db45f9a31217e492f8daf00ee2cfc89145f98bee3c42186c54d061a247430482550bf24482304cb3f0e4606dc0169102861b17dc62842ad86b208e2151c755230d08262538bc0816700e48c480b32486082492c82a3249a110c1de82ad223d0a8e58f80b2841308248c4925d055a447c03b83cc84131b9c32f800b294e064c3e680e5023a2f2a0bac4431c7902ce01c91890166496c92192590546496492e869f0cae4e34921830d249a110c0ba85f123c2082488f430d8d3e238c3cb911e8547236c92687e11f5a447c30490a084ab0954104c02d05460c34a5e82088f2f01dc27b462d80ee36ba059c03923121e5c3aa924324ba1a7c92684df115e18b43f080b28f431864432479b98c21afa3cbc8db0f2e490a059c0b3223d1e5e926803923122cfc88f84d30c5a0a94a5893e320211d8659984de8eab12dc01cc0392305052e98693130f3e07fc0fe82f305221e647b686d08073052c1ff87dd007119e698986be8a1f019428744d58c321352116d41d2321052e8c280390dc6462c0a5822d231246043aa869f0b5a2edc36a933726b219e4ade941d0a86087c34f86e30b920bcc397879705ba1d5a33cc69f0b5a195c4578e5b0daa15e4851852f0cf2342a3aac6e32312498410f8b1f24a6110c2e996a11bfd08b60a5918b007246248c8869f0cae1b1c9ae9399168a507429785432db608b43c287970ec1122e24587548f2701dc5cf4791a6b23b84b32478da6521b4a3c5c6191085052e0a591848f0f1b9c32f96a5052f15d414b44858d7e593c369414b890a052a1dac3b527151cde1da87368f030ed450e4315876a0c523bac3b5189d1dc61da947486eb0ed41ba420f876a083a3b7c3b52c111d5e1da88f68ea30ed46d34749876a4ed23a1c3b51c751cd61da968c8e670ed4b15472d876a5972391c3b51ccd1c7e1da8b368e370ed4a0a4719876a5952385c3b52d351be61da95cc8def0ed498f46f3876a5612378c3b528010fb61da83ec8dd70ed43e446e9876a1f1236fc3b526551b761da93788daf0ed471246d5876a4cea369c3b5287d1b1e1da930e8caf0ed432b46bf876a4e42000c3b500011ad61da8c868d330ed4418468f876a4cca33fc3b5269519562d283c0852f529c00586e7163a1e7c36d82492b620aac154829d16721a6414b93fe8c9f093403144858bee15e48c4414b876a00e48c4814b248648ac92c8d01249a110cb5095b9113e224c3ea8df109063cd20a5c0392486052c91542bb85e6161a0a5c739008a1e3c2c0852f036210f41728e2d042e0f1a01cd183231e1a3c242918123160ed4162918900720aec0a585cb0d3e4cec9ac864f002a0c248c345cb876a494c93082fd0a9a374c10f8523118658749c8414ba312052c34f918d0bb6461a15dd18905620aec809862f202d0aee8c482bb0297498417e865502e100e601c919105d615340a542eb876a1a7c175414b82961ad4807414b843a461c2a6814b283900e659291911fe616b410e8039003219fc38e40398072000c71885430a5a052e46180fba61a4dc201cc45b164a1c7403e85cb1e4e052c01582fd062e03ec5148ad7007235d235bc2851c462d12327c64f201d1ad633f846a8c5f1a7c31746a3842e3eea15dc69f05751a6e0158c2e8d2f1534463468f98ea1212158c015004a0ac2345c4cb074d1a1e1da8c5e8d03230cb0e4485a30a) (ReplayFast.packedGroup 6 0x342c2e58347267a5a4497e419780ea4cb4421858106f20064265819686f301d499686e9265221941408d0b0fa20d1c17082e50dca0de22c0cb5f25c905a60b4852b963a06b63008d0a82d301d4996816907fe0064265852b032f144420f416980ea1b7440b932d10ca01ec2c085af1a160d1c39a816902d606b446382e1267a159c2bd82e90bba157446c8825032d160603a86e926524cb44328153258a1dbc21e8d0b068e4cf42c092e68edf17dc20545a387fe512a1b5c36b0f8e46fa1b5c03306d61f1c1d990d086d71f1c87b836b00661f1c1ff83b30b451d7e21e80408b471d0c421852b25ca087c7d8937125cd14ae432815312524b9c278d33d068e12c6372829286d70dac25887c7258d12c61b58033076646ca231c8dd0962077a22ac4010dca0a4c9f883470cde4cf48af445185fa4dc499e930b0e2208645dd43db894e17dcb20436b8f8e0daa1d9c51100890dae01991bd20fa0d9e25385f70edd0d4603c807520d1035e00f809a8067035c019919a84b30374224822503bb546c37440d781260dac8c58033812600ca05cc54f05f602e2035c409081a10f429785a2806701ac8c080d707b601ac06b81dd00660f0c42892468067100c019836704b20d421b3d5d72896478a12cc0db0f9220845f9836681af024c06b8a710765035e03580d704b248941e1922f0dce100c2fb8a2b09a22f1c2218c572459103e22a88a110550ece049806b01ae425c88b806f04b20f0c6be8001101a48ba12cc09300d6035c0ae9226825f08749a040d784b229c4097409b81ae009c04d43678786405212cc09304b109b641c95c884b30964035826d230a0d46aeb918c84db214c097425980d607760ae9186825f024c03581dd20be14d409741dd812601ac097806f21dd04be3ec880b2319047e0818c84815f00bca104093aca2312c354893880d704bc136806b06ce18ec1b5840303ba024c08f816123ce036cab280d68127054c05784ed005654941d9809307e60d2493c825923cd0776136806b004e0dac0ee885d06a2026e279809b2a390d46201956501b621ba0eec26d004e0dacb17406b80d604be538826c8197245c44f88cb109501ae035816106d6032c097908923ce077480342a7a94e03941e48f2e83bb01c4216412f84da009c065836b0806007400780db2329032e035816106d645bc136836b00d6054c2fb9601003e245c30c889f119654b4af3852b0a860bcc2d293a90942134427884bf1be2050c21e8131025e0014065406b84da0dac03581dd020242ac1a891e883bb01ac136836b054e047e938809d23d101ae136836b020e01ac08090ab00e221fa035c26d06d601ac08f80af215649c4a6085f71b05047e1b5811f269e549442a84a503ba49e4859902510d61d7a0eed525094a21541b581dd0faa01c48588fcd2cce2244a6c41dd8fae42a208fd0ab0fae4a0a057c66f269d01ae136802702a61feca9284ed127e16942dd81dd08a2150c2b080af0a5a103c06a88c30382047c148930d1f8a01aa0eec46303b91fee1b5919684db21143fd836b101e006425e8677094213442d293731dce150c1368803226509b603a86f304d9203e3fd836b10f2203c1b587d5233d21163fd888106d6100c42e88451f6244ca422c16106d601d46be86f32a5a150c441884524f1220e06d884523de1f24216902491030dac43c87fb122e4cb442e95e72a5a0bcc2a1880b0f3249e4afc929490ff4cb43ea95e705e605748f492830f32150c2b48563118e0fec5fb47fb86d6220420187fb10fd22060ae912a90ff05747d8928290f301c403a90608ebf1d7c94044df89be21ce9ae938d0a9a2fa2437c4031f6249e2436c445041921ae038963690ab19949a7418f81ba063a2dbcc8f25b110b62228d2f1d3a32e21b3c367093e4ea42dd842c86cf13c41b3842d0b6d211e7d891688fbf323c90e46b18fbe40021b5c6b106d509b665c88cb087a09b23efcc8f20050dae4239081108e1f7c1b5885510a6420cadc8869a71a4d74425485d90ba1f5242ac85520f6575c84148558806215442e8929210921761d0854d05fa599c43382e326ba394a42ac4030faa323c84248538cc2570a423c071108e1f648e78071108e1f542018c8f23a1211e423836a909712ecac093f30b4a13444894811ab024fcc2d284d126e51d4617e87508fbf0dac40887df1016212c83585cb21c5212e425906d043e5684837885188063ec2425c07508061f643fd8fb121d11f7e038880b0fb2211c1a687de908f01c448b880b2a5a150c30c95e705e60e843ec879923a9211659795e69063599c417d38d26ba208a40fd599074120464088403103e419403887d90faa452c647914c903f20441b5882f20f61d0cadc92d72b721fec96e8075103d20be408882f21922044417836b00ea186448b87fb2bce54b45b390cc905f20441b5882f0ff62fcc96c482f80ea245c3a183a12a5a150caf695e690470c6c6ed8faa90431114106838e903b0874a298445148920461b5880b2bae473caeb881d101e204240fc91710192046aeb881d10221f7a40ec07100ea41b2408c7d9122e0e848ea480f922e1864406d52d16ce579a405c4032895202610f8748886b19a40a5436b82ba0daa1a8c0710e650b063ec932d071e3faa080c93f0b760b042769525005604041a8843486f31e3c1bc4803846a)))) (q (q (ReplayFast.packedGroup 6 0xdc34080510766014487d80c301b601442d190f480a300cc01b868100a2047c03b8396823f00cc01b8681018601440068619108611bc3ec8fb123a9014601980370d02030c028831f00ee471a028c033006e1a0406180db023e01dc8d980510b01047e01b80c30b46047a18fc61910ca210c081800d2bd20cb43ef41b387ce0a44396411f8c32219442180db001a047c494832d01720c7a0cbc07700de431a08fc00d125218644218865065a1d9496540df843e0bec2e440c3806600dc34080df0186047c29b840d032e06cc1ff8a6f108d06ce3a580c502b20bf436b87db2b4d0566248848f26e5047e08f80c3006600dc3408159036629bc06180df0bba45a20d9ca6f22a9065e537915c82b3047c06180df07fe00cc01b868107ce312c148826702b210ec8aa4159843e237a08fc0df01860ffc3b290f6818b0bf430c875110862194174937104024cf410c839306aa0a5442c88748187037c01980370d02031406183a700ee172c1a681588187065c06f8405006600dc34080b9023e01dc26983bd0c7e24742be88430a8e1bac3fa83e714de0a44061411f806600dc34080df032e031405c83ff07ce312c537829104ce4854a39811f2095031601980370d02037c0cb805107fe03140d98077125205661ff83e702b20a44829872d190a48720d9c3ff006624a497c40c585fa471c31f868c80a319d420280510172135c03b84d3077a18fc48e86eb108615142a387f52b4a030e3828201018a030c17c81b30a1a103a26bc3ff12520ffc90b84d7023e413226bcc4b04ce0f9c148947280a31d2c2a6891d0b124e349ae87431f564e14411831b0a5a140426b80190b0617447428e8100a11a3642195a68b9718fc2c4c84308dd065e29b819700ee037c01980370d0218fc421846f14de05642c485dd23a916261f3829107fe411408f872d241914de2d180de832f037c01980370d0214dc037868d0b9617742c482fd07ce312c537829104ce4374100819710763c64825468d81be00cc2c0c3ff0eca46f229bc5370b9616042c485dd8cde31d22e5ca6f25c9162653792fc8b031c0c27845378c32210c1ff892908de1d94973446f85fa569a228d0f7032e3f6a206c3e718960a441338dd722c50ece53790fc81bf0ecc06f840d01be43d2206d0fb080f17dc2bc43b381be00cc87c43a794de4bda1cbca6f2391037e01980370d02169c06f437189a601dc2bc8001077a24744588407072d086e361878281bf00cc06f907f00ee00cc01b8681189629bc13390830c321e0437b8837108621947e482e503ca0cb410b90850b0259c4591846f0a81056662582670f01037e01980370d020e9c01980370d02086c03780010e8622c4421886501be134c48e83bd07ce29bc1968291236e3b7c76d91cf0e5a129c21f857902b2124a06fc743108601bc06f858907ce29bc14891d50e5a0804373917b05e60dc210dc033006e1a0403786eb0fea1fe406f84d306c60f9c14880c5034e52dc29b40df80de1ba43f787431086000444991b11d963b3c1f38c4b094e0a44133808f011a10340fe82010dee0dcc2ee80df04360be434e43a794de4724625826700de1d0c41b884310ca079419686e5163a085c8e591bd08a21602160c3ff023d0946022878f126e1aaa01bc68d006e00cc39a825105810dae265942305020e9c6fa86b90d5d094603c800d06d61f648b182510a9a211a1b5c00d0766172a160c033006e1a3439a80790f120dac03c80db0fb245548a580790ace14bc76882c0856319ac1584789806600dc34687890e69172e2e5863f10ca210c1968fb126051e262e5800d1f6201e42c491d48e6b43e400680751f6213c2346c773006d1906647915e8b571f6c433832c8b131bac9869371043e1f1c8e044f18dd64c348e4821f26e2472a0d6c04f2c4a039207dc66f01f505a62528eea829719ac07dc02505e100de0a9803302d206b4b5d80370dba1bac99884f122ca19a40a5821f052e458a01bc58902d200cc0d680fb2d761084375891d261a150c2d586690f3e1e643c482f304020a4458d86d10a2a00dc27e8611078116ae07d9441123916260d691d10dca06b401996bb0dba4cc40a987ca886b23740ef83890682529c072804f0f4e56c207dd6bb0b124bdc10f80fb25f210d437540fb8b124bdcb5d821f01f61baa2c4d6bb0dba1bac998930d065a4be433184511716052a2c0c6632aa914ae10b8640835b00cc0d683b321f10de651c80a4857709cc07241ad82d201d4acc88b1057606b403a86eb00660de4334814b08ab087c8e44379a8661d2c1bc95b925f90de603a86eb1ba63e941bc42bb806605a403a959911620aec0d6c4d30b5e06b424985f703390a5e33186e7052d114621e8cb90e5213442a194170d1a1e2215dc0750dd61b9422886630e721e7c3c487270a860aea228d43310ca210c19691ca852f0a5c4944379a8662484432884300ea153434b85ab08a106b62d7957282d300cc0b496bb035a454c3fc836b8fb2458a0d6c16906d606b43e385cb25d506b629586f311263b9402284a5099614bc20692c682d305a41b58153006606b4a118291076645448ae81971fce3044420933108a906b614081ad163a45442d78379228a0064265858916ca02921bccee5008a12942979478832f100462a416980660dac0b481970766100403a932d10ca) (q (ReplayFast.packedGroup 6 0x100436a86d70b224cc425c820b05fa530471b90e484171f1c95e414b823e03ec94f914900f210041b492d90cde4eec92092db0d3e0fe208fc21101f72c7c3e380fb0296009408f80fb0f8e12dc8d09101029616bc03c83cf04162cc21e7d1af0c7e210c8ec9371043e475a0a5c3cf23a50466b4f811923e903ee3e39241096e03ea08fc69f0cd60bc207dc521004a03ec93d912924ca1a7c08f92790cde1bcc43e411f86a61a7c99e8867023d03ee290814b01f6103e34f91ba8297052c89b914d081e453a0a5c52100f2052c34f92e1254a0bf460490cf118e1d242a1821f16624b7a0a5c14b0a4301e496d9149253e1a7c22f92d907f30fe490095b31f790fe603c82fb07f10ab61af82a5055908e615281a504720d642d0451f915e124a289c2071a220cd4a4483128a23186441b8d168a1b10f418144f9acfe1b72181c6d70fb60c0c9b486a30f350e56b5083b4864b0bfc2c88d7907d90ade7bf8a070491045617d867f0f36172432b85910d7e1ee4402930d022a08041ca82b70649135e25388a91cb512bea8681c5075e1cba22fc35308bd12463a19666891f1d6c38644898f420b8a22fc7a12679112e41b886503ca1884171443b80ea0d4c38c4437a27600dc896440f8d3e0d4c33f43f983520d4c2d9881887e716ac1da4397aa0e039e13d816301ce540a1b4c2fd08290c961b48325072d0e4e34f860686ab01cc83042afad4e195a146c88d081109be179870a84b301bc12c42218a42112a076c01901d906ce0398436816b02d4146403783c200da02bc4010afe15ac41f820700ae167c036411f8cd621f204ac4a71cd502463e3811e80a719ac200826f09f20254155802b0d9a0354130851f00a60244ac3411f806e047c93a927f006606cc113912f09a64fa4253931a83670d8c340807902e9047e01b927f006e3cdc3a580c525220bf408f912f09a601dc17e86dd0ea232e431f891d26621e744218553267a4dc4110867d17761c3208fc0c3006e00cc113829306c640843408f2900f21e2a062c3ff1f61030e01b8033233200dc062919b01b64654061958d023e01e42d78037001a1a5c76a411f823e465a093c32d2521030e0628037020e04141aa80db054e030c09381b300ee44a41578ed107ce44cc29782911735049e01b812722550d560838105006e030c897812780ee06ca08fc5111da103160068675006e07dc06290f1009618fc42193711da9031600680371fea030cac680790c32210c5338ed48187041caa98104806f031401b80c3239d031608f80370066471a01bc03700660e4c0938355018a030c01b811f0b5e00341138fb1068e4d8c8ea4127806e030c06283f3024e087c00682ab044e3ec413083472386099c99e933903c90fce09391c0876716bc9ad8e231b550d5601980c3018a4724006858505fa33f2062c3b3023e00dc06180c507660d541f982a7071e45ec30c84f500e6420a1f9c037018a030c149900086ab0d5408f83b286ab0ecc01b80c501860a4c1f9900106aa01cc165435586aa43521d9c3f9006e0ecc06280330fb229bc340816100e241fc27a917687f300cc01b80c3018a0fe43ec8a6f0d0201c48de869b20fd0fe6149843b25c90fce00c83f32381044629785670d010316088811f018a030c8db40c58222031408fc0330911031601b81110066047c01b811101864704200802b001e031484182ab09f2098404883f8818b100401b80c301561d2c039840f22f60274062969123a9103e061840f006d044601991b30e9604441d98863088656e4b50845f0a664e3444886d71be23cd427f84af11721a82088c03700660ecc247849102223ff41c7889129b212947724491806646f2247c03320fe0ecc22fc0332b7229bc22f44898fb229bc03c868081c30384711856688df00440779444823f047c1c9419d8a9a1e8a08fc5af00f2047c0ce88c688bf2cd4340443b805630bc1aac02b055613e40fc8354881f00ac155885b09f202542b080d500a6577a206c3630d010ece061803323910e9e8df834923690e5e62982948727554c34040c38ee6030caa98036854f1c8cb114297891e12249f140c3806e0a5c14980c300661a041ff8929072601e430c886510860a9a1c9d2f90b824122153c32d23a10a5e06180330d020a9c96780790c32210c432832d052e4b62153c0330186471c019868100f200dc153804505ca14bc37b860d2c810c7e00088930dee14ac3ba42cb8c320e3a061c5a301850a4e1ff8dd8833b01e448b88931162227c2d788132b5a559a061c0c300661a0401b85af0dca011414982a70a5e0d1c41340c3806646cc16580330d0200dc06186610dca0aac1138261068e099c0ce807112be0b9483f898700a21d1437d86fd0eda14bc36884d1178e11147fe419d833a3ff2061c0330d0200dc33086e50aea0aac113835f063e01c483f80c301110c7e13082670dee0b94153c6e50f1e0a4c37d835f0e8a0a9a165c0330d0200dc165831f0ff2198482090d10556089c10e898704c20d1c028826712be3ab41728833106a4c3499886e50e8a4dc417186fb25ce0bcc9f2431f80f601c418f802b08be13e4155835591de035218fd041055634543c042cb9f4246f20ced32d071d047ea3c8917033a4c4446588930a26149a061cb2b004e03bc9d5827300a205043274051965627f416540378066) (ReplayFast.packedGroup 6 0x150c268817c810b0214017802b0062026409d83cc810b00fc042807d003238c475a84d10a8604ec04c84b7045d0216042813b02e207ac34f8053228507ae04c865726ba46bca0e854310b643ca0b8c0770002021409d83b5235d021609d8085007d04ee1ef803e80db14a424a852f094a105a01fc099084201b409d802b005e05c40f58407043a00dc01f916d244201dc37841eb88fa00a417e8801006e401434f84f700ee3f6a0b8c13b005e00ac036809908fa00a40b8903d229a481410e863f03f505c6015803708fa00a41fc821d26e2210c9ae863f1cbe14748a7413b80da00dc04c842103d6097c20391d9007f15e4298821d0d3e16b45db81710cae1b5429c87e7266e0be417d82f526ba1c1c4388ead283a0ba416e82b50eae1d8c302855d11b2509c44e813b03ae00fa203c47d0052400a12fc2fd100200dc23e802907e640120f5d1b9013201b401b825f0cca101c10e9371108621043f5935d0c7e4cc498582e721ea46eca73941d0af6150c2a88439280610f423084310086173c0f5813a880f01b423e802900a60fe601b903f0d3e1e5c7f1425f80da11f401481f7027e014c01b937110861f6c31f83b5229d01b625b825f0cca0264200806d005600bc9f883cd879a0bc432b43cda6ba18fc8a191410a3a441a036c4b704be0f3403682f18d3e46ba036c665013211f4014865705e24d743d6863f0cca46b48d790f3283a192c2a1855108c201b48b843cd8ff2097a1cdc077072f15dc98843239196507212fc4b706460e5c029825f227e01dc00083b50f8e4b0212fc25f21e50e5e25b84010cd6014c89b807700020ed49f892a486c301e4996432388fa00a425b8ff684bf01dc12f43198c7e43d212fc6190ee20004374883712060ba444987e7041708a42278d1729b201043418503109a0e6a07dc3572891026604c80fb00a644ba07dc099080211f4014902101f6082c31f88431242323c04c929105fa4dc410082170c25082e23e928f02960894b5e853909ee0a440398115a84642ba07dc0fb0133014c87d8099131e01dc08a821d0c32210c9b8834d23a107ee17d81fa822b01dc0fb847d00520c8c08a4099931e0264029803708fa00a410583191fd1082e01b8665080201dc31f88371086082c10e937104be079413381fb05f61f7c01783610d3e197c371930686c319947aa84a51ec907ee42181fb0522112a12fc4010b6d082e03b81f708fa00a408a83cd2071030636d80c11ec9026604c8053041600dc12f8319a2ce1a7c343425f806e01dc20384f6841711f40148ffe8133082c03b84b70131082e12f84f70d3e082a12fc47d005219cc01882a506c22ddca5082f3059e097c1a38488856301cc6d74115a05e00dc82a409980a644f2030c61910ca55ac37b405780de1f62012c115056200a48cc802900ae01840128b1f239500960128401069238dc04c91c920fe3e8424890f881330bf410f907f0e92014c87c4061805246ca02bd67500530ac40308349004a10046fd83f9004a10040308349005238dc1cb809900ae1a7c207831923ae421c33586db26c22cc423280730d2a1c543ea91d8881f1a7c8d043198632421a02bc02508020d2471b8057004a103c03984a70cae0a14624866523ad103e84190871662150c2fc405780ae41dc03984a7050a468202bc6d70fb6195c31f935d03ee562402b8073094e19ac6244057a0ba421c839941d00ae150c28943f9872e0fe4203c69f23a50fe63cb805321f500a603080290f8a10041a4891e872f02640308407069200942008dfb0ff2052a030c061022b004c54040618f8e0454030839707f246d21cbc025080238dcb3491b680c31f1c20781150f8e01841cb83f987f201dc039805320c90fe68db8b310db2150c26885f523750e5e5df90c880c3018408a87c70132100448791b5236e1b549ac866516621194326854325c20c0c9034115963e026403087c7236a100420786bf0cae4c3408a84f700e641ea08ac90f072e479c79892790aa218fc08a4397ab1245ca030c09900521084108801308e618ac20a82f305f60bf48ee924700c220fa108c7cf0071026610884b7013108be83c80730bea46ba04cc02508020d2471b91a90f8e19ac029967320f202648d74211896e468a04cc69f0b5a129c26b8f7701310186030822e81f712dc935402985622c7c01480fb239500a6029821101f600a41cb83f9004a10041a48e3706a2466400982fd00521d4499682e5108637421fcc03709722cc42a183f905fa472a25cc02508020d2471b84b921be01c427844b9804a10041a48e3700a60bf41a8845f006e4584870880925fd0fe659491cc872f1004b48821101f600a401292d305fa0fe493987c725aa2ca42a1839728250fe617e803725aa0d4c594933d0a862184598930d269a4b42108c0fb2ce900a615880fb004a10049678349005237ec943402980524ac4200803725f6014cb5d845f29fe4be2014c025042200a494396bb16ee0d8415282f3042e186422543cfa54e039207dc2b101f5052e0488037251d03ee02980fa823f179c2f5964481f703ec08f80132d622c5c33582e50b5e01e417682ef0dde074402794ed01ca35b425283ab068e1b4417084d10a3e219208fcb1f01f6004c200814b023e5ac4172866b079e1a7c1fc820b05fa4fc498343f9882a082a1e7c349004a))) (q (ReplayFast.packedGroup 6 0x1bc2d283f1215108e611c8255289508e6a54830d042a020404380b108721bcc4658893047210949448371251d08e6336927524e64ecc11c91e6861b52a40438215087201d404080b10002224c1868075084a4a241ce9022884b110c3b7430da4ee406c3db9272842b100c9cd408189720ad40404189a04e407c1869006810302c40c485fb084a4084857808709a601dc23e80b10cda10840be808105224a3c2408f7f2b6211ec30e8214884b021c269807708fa02c433684210dd64c4c23b8627216a409c94c817d01024a5c24082911efe11ec2a58215842a13f40018638831302c42fd83fb251a4a1c856901f01ba021c03786df0fe202c40c181a3036e00b4a5c91eb04ce08f4229808b087216940c443fb836e000c4a24361a21a1a7c88a42ad80ea01bc84d428f86c2195a058c4b9016105dea7f91ca823b19b4b1882a5023905ce33682a5298a261c08ec26506ba02f2087c46907f502f608e8fb501c902c605e80b102e6021ca5481770d3e13b41539166817b043c0588087017a3f9c8ad9147051e06dc222938d001600b4adb943b0aca444a05ec0b1010e0ab421280bc855b3fa42729148817b02c404380bd09ca43d205ec0bd1fd9043e058808721f643e408790ff017b21cc14740bb88924b42058c2ad010e13c405881b7005a002c147938d1afa01bca7f80bb1f5a436a05dc06f054a068c210857301763eb486f40bb8a9a4e1405e80bb178902c620180b1191e1ed2058c08709b201bc201828f271a1fac27c886d016253fc283887321c6076496b4507a1d2076496e44f99ffe021c43984f88a0753fc82b44f9880653fc80144f1a95205ca058c229089201040588df089db1a7c304911482ef1b5499886d3266e05da272c86d051d13666be828e89af2dcc9848d16890319b46fa43799a5e27e422942f780f25aec886809d228d05ce0b990ef02e60de40db802d090105ce04384e506f206dc016800b010e135c7f9918b230a52e41478267271a05cc2b2918d191e0bda1bcc1b7010e13641bc8439005a43b487d945921f10de626c90ef09b243ec1bc807103b2417226cc08709b2139626b843889b3021c1478d7d03b214d226bd433051d120687690fb013a43d2092c4810249118688f807120d5021e043846089ab057401244b7887a118a0c4c18903011256ad1826487e3068c04f94b8871b1a7c5df4087896e021c87b4379a65a0a3a043c087055b18fc147c83710ca05da043c4b7010e46f20bbc66d07e1021e14784b703b2021c1c680a3874e036c8d84087855a12dc14781d9092a100c8c38087237e46c47fd866d17de261c0d182a529720de40db80ff04ca099c8ba80030146036c04f40a3868e16940bb8e490146470c2528c8f293e470204fc09f094112568e2807502a646fc3df91b1005a036c37986190dbe232c43288150315027e04f8180851f0a3c25b907c851f12540378667054a52e413282670c320d1c41b8865051d125625b84d521aa12e424a8fd089ab12dc25c91c100de52e413385111ff512e601181b6892b52e413383290a21062e1a985b12a8a0b8c0c5816a88b3139422c448980321c5a156c1830559119603780752139118625b919687b701bcafd42ad896e17ec1ed82ad1f5a41f2156c093055a01ec00e8117005a1efa1edd1b107b60ab483e8b2b08c2054c3df866d06f10f6e03d91bd06520f6a156c66d054a0ab41324461a9521a021bcc02d130e0a941bc94a088bb110c90f445b81324b3a22bc71112361afa225c87728ed09b62a7865712624e34225417384da345a078c17301e1112e297962907f910e633680388863179c051442f8992105a213c34709a91046077801100c5055e29e8416814f13b405383ef02ad0e36011838c865b4c3419640fb81f6061a056c5eb0b85029e22e8ed1015a029a203c5990e490fe6039803e87bf07041b243cf8a2e23ba1aac07706a90b7e2c388611186175416f427384e609821d9c079000a0eca1e6c00107410ec67c1847686f3188c33383ce86071d3c3c842f59dce0c2c1d842b58032132c78f828106f2508a12fc8ef08ad08be0a18563040d05f6037817c845b01e43ea41fb80e242b20f5cd7d10ca4d2417f8557068e141c27c418b85e62cb20bec0dd11921baa0b8c00514f104ee606842681bf112406f410b8cae4d742a78be30485037e29d8df0810b12fc24f406d80064fcc085842f0e4100fe22487288057014c89b402988fa00a401f8085006e037c0b8802b0d3e416c26c838f0c7e45b2015c17101be021401b803f013201b403b813b000600ac38e916d0a5e08b4a73413b80e6062c617908480db000446588b100da000c793871d094a14bc09d406d88b638c475a854309a201b20b8c085006e11f401482fd02e21a7c400900482e3021406f8037007e02643cb8171043a4dc427b884300e64d740be8003005600bc38e852f26fe539c88a417d831638c46178543283a421a0b8c099010a1e5c01f80df08b6199423e802909ee01cc0b8802b005e3f742a8830282e3062c61784d91f8d037e042803701be1a7c8ec869f05fa200401b847d0052416410f80531fde10449b840df810a05c40be802b005e13dc03b916901be444a0bec171010a00fc20084f700f201cc8ea860705f65a0c0078019210905c6042879705fa11f4014805326da172209dc529092a) (q (ReplayFast.packedGroup 6 0x229a003c163000e057413d826304c2119c0fb800704f6074412b835b0366301c17e91c304b247420d9c2c304f6074423981b304be06e4b57950701f6126ca81435b8fa6301a0c7c18f23610b0e13d835b04c609843e182c3059a0bb44b4446789460dde14e875486d30c1430c9085053701bc87f4259800e0f0c842900323aa096487f428586a6119a13bd0c90786433212bd47d000d043e25983f5021d06ce13082d90536095a060c3c901b1001e00380c1163e06ca060c0c1000e09dc0d9c369239503060b18007036646f2003c163000e1004142866527e212740604285800e009458f849d00a60da41bb91b8800f001c24e81e90181001e24e81e9000e41f48e291b100e6129c14291be800f127413d8a81000e004c130829129fe2f540c7836906ef42148ea900306ee43fa0c7d07b236e43d40c78ff884831a7c12044a385da091c0f74497a9fe43aa20ad4ff25c106fe077801f09f606fa13bc6e30cc615d4540425787c2095c1df41b384f610545408bd505fa001c00994ff0365039e0dc83ce818309ec36d8f650182039c31e8519105a0ada0f4c27b03d20112122c27706a907460e8801304c2098c122896903e9124619f81ee81af035c2514481a1a200947e9447b91fa0982141c017050511de36b84f7298201cc8c4446f8cae03f4436900088d303bc00f82b301a206f49d544678b621e42203c78f080e0112230c0db2cb507a60248f3e814f07a405383ff0afe070c4a5893e83bf4f840ef93bf078d117e264853f083d11763d282be880f19a41e0879f0bca39942038540854312ec1504459a442498c2bf916c80930124274425f84be127a21cc4392751097e25a825e887316f415b43dba4221a7c9044377844a0dda1dcc07700e641ba1aac04f06a9097617d855e83e309c40f882c904b909de13b95aa83670f6c8af418786a206cc8c440ad8772061c0bf87af01590f3e1c383cf114d0d561aa8260886f11749084425894e15621bbc44f06ee1fb4a7742ad80ee01cc8364081855a02048324283850607c2208c3c325a110360dc83fb804e04aa1f8c4c70151063e1128449031d0f6e82692fd04b2437a1d8c04f0da10e861ed8460873b01c440943799efe1874ad84289843a41320fcc4c508cd00be017866b03f21164144956886df1afc1b786d486eb026ca57931c86df4d6498984a886ab0994138835d01c90cbe00f846e864708ac2734315804610da186c36d03b1095600f841080530784014411f8022047a128c22b24d5092623e802484571f8401141ed83ae51ba093c2a904fe0f1205ec0bd21e104762a685ab064502f60119193024e465c3e3811d02ba02f458f928a817b0bf460480bc823b01dc20087970d3e53fc08e41698b5a00041cb88cb1162000c0b4849683ab1f549454173a8ba12ba093c02302e649ac0938033250e052c0d1c78f0db61ab414082510869049e935812724ea068c94396bd09a61cdc94781d5045619420eac4d30e6e4a3c36d843d105a2374948821703d9068ea3e929105fa579c60382810345049e1ff81d5250e2ccc421886529fe049a0ead47d25220bf4af3938d03aa10f46f884d10cee068a0eac1d503471d0c857417382e6008c8c9417384aa05cc0d184d3061a09249b9837124f10c3637284d318ea0dac10d9373216601142978c890629086e23e85a50b5e1a041b1821b07cd092623e85a50b5e1a041b19574834709540b9847d047a134c124417383460ec40b941a386e20d3423e81a284ab0954019919884ab0c3412a41898326062212ac255251a4a2c2a682fd0b56232c491852d0e221d643ae868e861b51f48cc42a386ae524a12ac3c3233d092677385430f320bcc31f95e6847b16942d7840d2af108e6269817c845712942538f65050242ba0f5cd7d108607ac26882491efe1c4c1488fc5078d07ae37586db0cd232e421e86c903be0a4438995b0834749ec3c99272832713bc36d83c711ba167446884bf2d720dba0c4d3a92d2a0ada0b9c793253104763ea9298817b124485640b19efe56c4277822a813f01d422f40878aae1434329408180e2446a011c081016206dc016910500463f7c0588081225e02c404f8081225a021ca2c84390a9e0a94a548265226a0d1c2d6941d08a63924461835522664c4c0b98dc52261027e04080b1225e020405883fb225206dc0169105010e095444a91308103021c0588183013e020411c80bd2d7a4a1c03b84d30e6e06dc988928f005a169491491ed03d64a440c9811c817b19b4151808701620a9404f8081047206dc016802304ca06241a3844507764a2c0d191ea813f08f404380b1010219b40db82a5298a00b40118265068e027c8f69021088a068c948830d06ba064c05e430d86ea48ac2d289bf2c85068e2ab87f72691027e0db8023005a52e40d1818308060954803809f191e47ba04fc445103e15342b2872923b6226c0379359211214b42d2809e84ab0a9413283470806095442f423d810e02c404081b7005a008c186823d200e10b40378fad21110c360db8023204210b40378fad215d08f60db8023047a01bc44a8fad216108f60008379113e584c8114081816208e4040808724ea49ec3c99273036e08f4016927723ce100c1528265068e0954647927884ab0cbc1d0423da4f606dc004802d0046479c80d854f047a112401f92252a02) (ReplayFast.packedGroup 6 0x53fc0144223800e086e02980bc839f0d2c17482e081db47641a691ba812b374c3d94057843600fc0e7809507861984334803f00ae086c076822323aa421400f829b0fb1088e01f800705aa086e33686610cd2015c04a803f039e001c10d91d5233e472c01b839523b1086e003821b00960054418421b85fa153432c93712686210c42082e526ba1e7418d870f0a5e1cc437e41cf807e001c33586692386465c01b91c5039e0fcc8de41cf8cd6015c01f86612382001c8cb80ed003e0ca43ec411da5e61a7c9724111844e58845ea403f822200fc02b866d008a14fc3c7853d057e117411185bb234d044602b803f08fa025408e8045022205b6022853f0f1e14f415f845d0b7e088a01fc66d0cd6469404a80570cd219b401f84bb2a3a204407690c12282032e03780ca807f047404a80570cd219843368659039e006400a803f256a4b0c1c690c0807f153410d803f24d240641fc90a6807f15340b6803f05d640d201fc54d007d086e2a692b3258242fc2d68073118d073e04a80570cd21984336865b039e08b4169821b25821a7c070861b047d086e2a6821b206a00fe2ed8159007d0b4e95f9033258611242d6869f0f265404147914124764c8c8fc422d839e025402b86690cda08b4961869f0f2603841b7914124760a4a11fd2c123ee48e41d1857f227d08b604a81cf00ae19b48d7821b8d3e0c220e7c66d234d05b62a6902d1b8a226c75181ce829713bc2de93a8823b127402b40958cda02548d4409d802a133a04ac09d000e0b5404a40c38e8643ea04ec661239e19a402b809523a20bf411f826704c21b149f94095800e19a4330809526064a4497c8037072a4c1a04ac661012a00dc04e930507e64bda04ec03705fa471c1c991d2812b001c94780912d7a0c1202bc669013a001c04a80c3023a49d496c803725b6015c31792ce80af025408e809d0186001c93a801f22922b5402b90c8823b025433491b90186025404e80070cd604740b6814b006e087c17e83c30c0e148c96a416d800e49c401b92cc8297052c1fd927a8297025404e8007077a49ca08ec095013a04741f991b2823b030c04e8007003e38fc05e40c3812a0274003866b0cd2198496b92dd259249dc01b92df023a104204ac6610436473c04a809d0cd219ac10d814b018600dc242822d2d4205b2116d2ef0d3e4b8a0b6c9051126087c221861508161a1497c852f0e1220cc23f414b8cd219ac04e821b012a030caeb95b9003e1d0c8a940c3806e030c97790d32d420ed456a92e28187087c32c84430ba6575c221821f10c65a84297889f11262414ab3868508fe4be43848832812b086c04e80070cd619a4330865b24fe02f494784430296024404a90af01865592048c007006602449434095813a001c330821b251e02f4335927f003e4a1cb5e8094829719a410d809d000e4a44330928f017a19ac93f902105a6222c52f84a52a3a4a1c0a596bd0d7d030e0039291251e02f493f80c3252608b410b822502da0c8a116c0070a16589c17e937106a64d1a0b6c009000a566c403859f082611c4b228645174605b442b421b845a086c04e80070cd2198424180bd252a007c155928b0b9a508c8594483813a08b410d86690cc212d48ea84432d4256e444f88931be23cd430c8483239512d604e822d043619a4330890c845b086c04e80070cd619a4330928325e208b4973801f2b72455c56a874321ad08b60039283006e0e5497a421b813a001c335821b096a00dc01980bd24fa0aac1f3822d0d0112d6335809d043612d418291c50d3e46f225ac6610cd6027410d8007003e02f417e8585238111feade821f05ca1a143988ba88437086c5b7889f0b56027210dc09d000e198432c847f006e00cc05e821b251111fe330809d08fe0f0c25a869f239112d61e187d502b24bfa23fc30501390fee00380bd0cb2086e113821b068e4d8a1dec09d000e0b5600f80bc80ab13cc02a409d8cd619b48d283bd0cda02748d183fb0cc219b48d582d5284a2dba1fdc6690d110b562a6936f16dd027633691a7077a19a4336809d05aa15348d642d587f619a4330866d08fe0b540b1866d148e46bc2d3868088ff19a4336847f096a17348608649218512d63369079094e17dc4a0447f8cd2198433682d58f760b541b18227123a44fa1fdc66d23450276334866d077a19848d1865b0cb2469c04e82f118c50b5623f92be813b027406d82d5088a110c81892bf23ee2ecc2a68045217e14bc253894085ab01e42d7809d01b6054c02284b10f1e14bc1a388ab277a38bc46188c1034e0b9498993290df60b542f88c33096a47dc1fd913e896b036c5f0858d23f2046c819447f8c924b021dec3bd0cda19ac954929f0cc24ae4221801f227a16a40378ad52179007e1558227096a026c27995af08fe007ca5243bd8cda4a7c958866d0cd64aa433092b908860ef489e8bd50502173485e44b5aa3a13ccad782ab17aa1ddc3ff437586ea005404d44af9f721282167c3e3059e4eaa251c52f008a4aba24dd14100de4302233d0b700de44da223d0b900de44e21adc35b223201bc84c435b80e2111a161d09d0e86447212fc30f09d509662d69296837f000444f86db105a20a421e82171be2511c427411f858a047c0df85c284af0e04acb41d18d7e1724989930d042e08044038291087a582a0d9c2b30752))))) (q (q (q (ReplayFast.packedGroup 6 0x55404f80230162074c0f5801302aa027c02a820300de43ca101c155013e41e20f5c403000203141e695c929fe4afa0e9c155013e02748d14155ad7e08aa009c0130405027e0038055017a074cadc809f02aa02740ae874321ee575c87a41d38046001c0aa80b1013e057402a947d03a6599c8ea41d38e8645548b4887322c5062624f86a70d9902c605884db02660994a5e8060816302c4099824d031104ce15483c504fe0ddc131409f95aa057483e81d30266001c02a8ad502aa51f405e80232bae081c83590e321ca07ac04f90a083d707ac058420795aa51f41e1908483d70aa4b188439078a09340c941d395aa0554a3e815d013a09dc86241c78656127a0aac155000e015405e81c72b723fa456a87431fa9071e56a8155000e01547f481c702aa01bc7ea41c788061f54358415582ba100c0aa81c7208a0f0c28141c7800e015456a815d017a56e40e38fd10e863f920e3c00700aa02f456a95b92bae21a430c8fe300de3f3a0aac15502ba100c9b086db2cb2071c7fd81d31f9e0f0c03781eb2079074e0ae8ffb0db659640aa80cb1f91071e36d965902aa057420181c71fa201bc3ea94ff208d071e36d965902aa015c0118bf301620a441e18fd700de1bac00085a90d92108ca964155800e01547ed41338046474c0ae8023238a001c02a8023017a100c1e181332bae3c0a099c00700aa008c8dd81d9210e01540ae8023080602f488091c500de0f0c8ec87d9191e475a06bc2fb14620552030d5b107560f14126806080ab035c1558227068e014c02a8133038e074c93e91eb2bd209749c68217040e4a247bf834f11b9081e02a81330046014c06b81c703a647acaf4901f24fa4e349ae820724e6005425496bc840f04cc02a80d703a647ac0118053038e57a49c6927d2c265af2030c3c70e7e01820e9c055044e0aaca5e80d70266071c103942303a5081e103873322ed081e1a3807123120d748bb83c504ba085c22a81e98db61d14a2141c780aa08ac0dac0232d5504ce02a822b0046011cb5540d797aa099c15594bd044e014c02a822b0046009c06b835d1b4a38d408181b905a2134407281c7079e0b040a08207114a150ca0482f32b62074c0da869f026506d611591a703d249f40da842a83d347248de87532365074e02a822b004641fc34f80472185071e03d80ef038d035e15594bd044e015401183650382035c0e3807b079d035e1138023055652f41b283ab036603bcad880550456008cb558047231247248cc87cd20fd0156011809b01ae089c15584f3297a01541b281c10839071e01181c70d3e508c7ec41c7a8463f4a0d0c69f206904ce8e691af234246ec8e291d7094e1ef2011c133042a008a099c023029200cc00f8093234600cc879918302ba00cc20191a52b325724a2591aa8067001c01941238806048a04ec09d0ff9008e099802304f6058ca6d801b03d104ce01181a1298e04ca0d0c02306b205d41388a7c82eb0d644fe4023804600dc023919882db008418585de8047008c0a4c3ff0247015c9f840238346008c09186e7080d048e115816d004a529c02b86e50f1e011425893f106be0f14710812328463b9415584cd0342051c2a041238f1e1b94710805727e2002c258835f0aea15c402280491e7e5a0412d8f2302461b443bd8611256d048e3d286bb0c6a048c06c81350292143a091c9e10282048a0b6c3e706c6169c372878f008a05b43be80490d7a5a02011c0230fc23fda011c023205a068c8188fe10f8e05d4814803f18e905d603b817520550686005800d0bbe15cc0a79171038e26ec0acc9710212264a062c15d234902560238037000e02f423e82ab07ce097a023c047012a001c01b80bd00a6465a04ac095018a011a088c6012b690316003847d006e02f415583e709d601e40628111086a18cc7bf4111800e4a3a062c037012102560238159012a00dc0038057017a11f4155822707ce0d1c27585af26c6031493c878724ed031601b8007018a467a04ac047006e001c05e847d044e0d1c04a8111233d05660238037000e02f423e8bd50556089c13f828107ce0d1c1af84eb00f216bc9b18111216617342539295096e24ba088c2ab07ce2f5402b879f16361b4435284fb078217142f2804481db05642a680eb8916231a023c0ed008e08b2047d6052b7101861bc87b12b61011e34f8007008e02f414d8bd50556089c2e68073094e09fc94b892f2b6210f41d58462808f1a7c0238bd50502421c023823f17aa099c055806105d20b9c34f85cd00e6129c30c86df125e20dcaf387f1087a10fc0f282f9011e023410b821903a603ac46e81a11f7e0f52023c0610222173403984a70bfe245c30c86df125e22c441b87f1087a10fc023826703c611ea023c0730d3e0794047821703a623747df916b09a62474023849282231a7c0888281210d044634f811102ea0b4c838837121cd0b4e48b889328460a4442782170c62475a088c69f00ee4402030c69f000e018414b807700f201cc3e0829b02223fbc8b5912520e21b6cb188c092846013c17e824d105245b214dc0bd2c2242d2030c00700c202f42138226845b08b434f91c481db1a7c076807700f201cc16982eb05fa0a6a175c69f07fe125c1ff801918120beca7f845885a7453cb0890ce81db1f5434f80ec85373024843423f852e0b2a116c4010446) (ReplayFast.packedGroup 6 0x3fc11580e7050220cc0ae813f10da5abc0a5811d2c6204bc132835d078a05149898103093e1284268817b14f610ac6f88543087a04b4231806d254104fe89c8743217104be07f822b01ce020c035826701f60a0406581e5106e20cc0ae96af02960474989812f024a4fcc25d84d102ae10f46f891a4825f0aa4035825b2c62020c0a58267002603ec06581e510661fa414080e7006a09d407c80ff045604bc129875f08c504be508875b05322852092c013024a21b489c80dd2171049689b80dd216d047625f81c6819701ac14080e7002603ec04180ff045608a410e8217002600d40ae814b010a44fc95590bf25720474065813e823b01bc09340858db62374a2181930b3a0212071c06b04ce004c07d81e510664c3441b808302ba039c07f822b22b2450c43681ff229e0bcc05dc10327e612ecac0894509c216e4001832b266a105c28484c2815f04bc0094083810601ac14080af008e41fa057c06b04ea58c4041801301f608741338ead10664c340fe829104ca0d74072831d050200d4092883526624d0405d80af07fe004c10e9341008e0bf40bb40bb873200dc00981d701c6037414a80470e9a458475381cf10f502be03582750502004c01a808301f608741338ead10664c340fe8291024a03e4132835d071e1fac01b963101fe08ac0818041087a118c129895d015e004c023811d01764b1208ec013089e111408e40fb81fe03ea041c0ff010603ee07380bc810703fc11580832d55039e0358281002600d415580e68107004c07f822b00d6099c041828107ce0aac85d831500de1ad428884a525661b6cb40408381fe08ac03587c70026099c0d1828107ce0aac1489673010614449554083ace6186441b8d17227e08e485f406b82ce03fc081816f00d609840c582ab07d2004c01a8ad501f2052c0ae96af080608ac041804b88ea00d412990f320f2468c02591ab01ba113c509408384c20aac1488c4b0db619847b28745191e0adc34a84d1010610f407d81a721e641e48d2806f113101ae1308c4b02ce05bc0c5814b02ba0aac56a96af080603fc05e8291002600d46ea838f05d24e34448817d0db619840ef8f650e8a323c15b8695094a12fc26881db087a01ac6f891b082fb004c10e81fd107623c499b803502fa063a0c5c4bb10924fca0bec8910fd6004c436820b238105be07f816704c2098c1a3816f0d3e0aac05e8291002605f41c787eb1122004c05e821d03fa2104998883b11e24cdc6ea82e9031646cc1ff81a08317004c10591c90db619847b287452cc61a520bec0ff04565aa40b7c261055602f4625822b02de5aac6258047239905be00982610556098c1a3829118962b540ae91af071e08740fe8841261a4cc48e986eb267a05bc86c806f22b105be9ae938d0806004c436884b0829059e1309631009d049e216801281ff091407f8233024e001c13d8c4b2d5504a695e869f2561049e07f83392a9208cc199833f02ba0a8409380070206004c1ee827b0256098413184330522025c26884a1094a04a485b817d226d04a600993e32349049e081840c824b38d4a858da481ff09ec17681ee813b0a94a628495013902de04d8bef130e12f400c80ff2821027e0098035011f026c05e4017802e366c0f9828280b311140928d2e804301d4222805903ba02dc42740138042011c00940218042004e0aa80130369015602781be8047098c09382648043001c04f80130046023c058963103160084009800700aa02f43ec91c88043004c003808f016258c402a80bd013e008c0b3818b03a60bcc17d8021284609940cb835d078900860e982fd05f60bcc0118013013e001c02a80bd011e02c4b18816703160a4402781971a160a040088b7902524bf490a92550042050408d8131037605bc2b183f08253001c058821f0cf620ec99b81e72c1a0b940bb917723961974005814102361cf437d8131037604a437e419780de4374240908f2b72008408182c102824e3409883b7032d074e0118013013e001c02a80bd011e02c4b18816700de062c604858521b9062e0df804f049a07a20b3c013000e023c058963100aa027c011816722ba062c0dfc06104c9062e009800700aa059c8ae802322c2023c0589631013e0a4402784db049a457c1e382fd0b564d143988923091d059e00380550026027c0129151011e02c4b1880bd0046087c2c295b92d42035c17982fd271a24141b0915f0042040c1608669228e110c6e483cb0a86013c0a08130811f004c0038055013e009405e802302a6059c1a880751a160a04a1189fb002245441f08381015212942658377228e023c8ae41678026001c02a809f004a02f43ea87d902ce45448af81bf22b9059e00987d50e66062c0b381d3001a05da0b3c013013e0094011921907b606fc0b341d3800e062c36d86610026015430c95e705e602f43ea809f004a09ac0e9831f05ca004c8e586e30e7259c40d8882d032a1cac236812883a74b140df92d28317004c0038055013e02f401186f30e661b743ea87d91196205c99892ff25fa48543718669004208140c592f6813f004c7fe8047013d068699e817682cf10ec90b40b180ae00e204fc1550026008c0d0902c813b08ac152866d02ce1daa009cad502aa027c01181d3217a40bc04e8013253e01540ae80b1227a4aa495c806f2bf1074e0aa809f1fee)) (q (ReplayFast.packedGroup 6 0x2160078c508103003c369406d801e195a035c00f140501660078007017a036c32b86d700b2100c3e496a106d2323c87e4059801e001c05e86d72d4219e418290f921fa0b9487f85c70af1012e00786868093003c07e4047801e0e7201dc00f0cf100b600782088047003c3144021801e1a6200ec00f10250066007830e802f001c01b80bc802713dc007c15500261f1c00780172349004e0aa8013002e0bc2007c01300b20554009869f002e003c00c801d0e4647ea00ec019002611f400b800f003a169c0b1868128b20dac8f8401d8032004c00b800f003a47c485b854f00e603aa00ec3ff0026005c0078fb1003a03b48fc401d8e46004a00cc0130d3e005c95e801702924a7a009c0190026055400b91a68027055400b800f002600d4010801d013e02d413d8263068e057404d844708ce0d6c436824510ca0b8417281ef048e45c48d488952355008600980350542023a00ec021003a005c932827b04c60d1c107947d25450086009842d002e031200ec017001e45c200cc017001e07841159171002607841158017006a469c04d815d15aa43cc8d2907900de55f48d44017801e004c00c821d002e011c06b91768037001c0584017802600640078035071e0074436801b0042026c56a8017017500860098019071e00749c693f3122a12ec26884e11be210f41fa84168037006c1a380130032087412e401d802600d404d80190176057456a83288037006413282630522099c00e4019800e027c00d8019000e103a00cc0072331005e884806f2119003e0aa8019001e01ac010802d002e008c91b929f00f2012c3e392a8805b003c00d4017804217dc00b8155003201ac2b38579246500ae015929a80430554010869f235e1a7c007806b000e02c403c80bb2341008600c800f2366005c0098007007602f410e802d00d6003c8c491bd004243e201dc06b002600d45ea822705560a0413f83df079d00b60168017802e022a016c053080201ac00791890026001c05e821d21f201d430c860b02ed008e9588007006e4a1a00bc22b005a0a2c0d2800f0032005c3ca82ef077e008c356851b009200ec380405980960a5c009404b80b2004a00cc1490031006e01b8007012a466200cc013006a006426584c500d623bc036801b000e0064265800f00d602f40c380ba8037006c00796aa803708ac00d802d051607d41be82a51ad900660258045001e01ac0258c4d083e006420b822100da08ac05e80812d5501b61138bd506fe01b2040c0130096107c00c84170442003c0358c4d0162000c21e838f271a02ec03c807101020aac02980d51bc64342025c04b032208ac042808b801e469a042c149009614bc007806b016208ac2b38128810700a405e404b80ae0ffc32f8007001e01ac01c852f009600dc3458083010a159c0fd4085800e00dc37380830ace0752041c007006e02f4048928f0222089a040c00f00d6004c01a82b5030d012e1ff8007001e01ac01c80130a7a14fc37686b30d56099c0258781003a0a44140835100d6004c01a828104ca09fc348806d83660d92025c013006a02f415582bf050252541e74023845600b414586b2803b51cc009400f812e01b4009803515aa048c201806b00960074011800e80970574009803509764fcc04584af09c21b6c3218c0d08f210ba011c02305e6004c01a809b00da02f40259465015d008e00980350136025c0118003128a2b5403680bd02ba01ac041838f0176020443682c308ca2cd48334083812e008c025c013006a026c56a806d00d6048c04e835b0dd24cdc0018945017a0574025826703ca345c10b808501064a82042c193010a5a549d4404b80da01ac0918013006a026c56a8261053a03e4131809d000625140ae8a0907c2012a04bc013006a026c56a806d017a048c035809d02e2025c05d808c809704cc02540bb8596004a04bc3a101b60202046d1a901b6468a045c4a12d7212ba011c06d002600d404d8ad502ba01ac08b808b04ca008c2ef8145067e0d0c1e3801d09764fcc270813b0655022e0458275022e004c01a809b15aa01b40ae812300d6027404684e10176128404b812b026a093c2ca8509032611e420b801c8177004c01a87e2811b096c24f93a90d4e0e12045c11700da004c01a8ad504c2062c00e406d802600d404d812300d611cc1ee827b04c2098c154808b00da4d4c219406d825604d40369380811709ec0098035145a07bc19983772a6501b619d8490805b00b46c881a501ca0c1c036408386b6004c09390b92556135c89c406d8cda0694118821280d7020c04980fb010601ac07380cb00da022c0ae826703ca20cc98688370502100c9b8808d0e8653fc8ab408d82ba100ca7f90d68117020c073806b04ce03ec03680af05e602ec00980cb03ca20dc436808b10664c340fe829104ca0d7447d93132c62004c14080570312037c2688df1087a118c3a190ca8117020c065806d00d6099c07d81e510664c3405782f301ce100c05d937129fe4532036c06b04ce004c07d80cb03ca20dc3f988330fd20a04041847d01fe08ac0ae806d01c6430c47592af00de03746c7808b116621b402085050bc212aa036c08301fe01ac1338013045603ec07382810196079441b815d0fe604fc436806d094a12ec0929137216e01bc046406d802601ac13380fb0196079441b8083006a) (q (ReplayFast.packedGroup 6 0x19e1ec800b001a1974200865b06820ccc075806382621cac02a405f8e8e29b202dc33b067e0a040654055829e274a027c051009a0f841ec83651a1501364c3809b004201340288403224e0b1432d8039002201ec01a804f04fa52f40698263071602f41c0837d13ae02844c489b70196178c02f805b138e25cc2c58327012d013e072800b0cb6013c13280d500ce0eac4ca83b10d96145441e809b001a100420190f309fa06a430b952f22e101361518987009e0134072405180a22cac4c381ac80a30144008805500a205040318333066e0cc4005801100d20ffc0448597033d022632e86fc80c705041f483d90016003420080110262046c2b682690c86164c06e40558cba196c18580e319e501465958051130e06b41a1833b00a901465958051035a002c00880f50712018a028c021013645c402890f30cba1004201865b00220f6404485a7007206a404f85430ae6038c3cf826f0e4d027e2008235029e264a044c65d038a1b040e6836305790146010809b080201441ec80b50112031404f917101ae15cc0a789bb00aa09544438971049a0424a9a89932aa6072202ac3ff028e067a028c0e704e60142010c055004203b404fc227130e05d405d81410112027ca8780a881db0aac077932f019e229a069c3e101ce52f2054c255110e0ffc32e84010cb61e7c2da86930e4d027e077809b0016003412a8887015254e40988065013e0c4a054c00b03860f4c0694021804202a40078305001e195c31f90fe8153003c20186bf0dae219c19691ca814b002c1ff84012be629b2033d4bd04ca0ea40724065801600340a083330261008601082811f4d008602a8011015201940338021014a1062010c0a904c2099c01040e9801e04f2010c2e5004202f2052c30b0282038c1a2406781520984032805500160ffc32e84010cb6004413e80e506160504071872b0ac603ac536406587d20a1c07a83e907c602a4005801100ca029412580e900cd0196005865d0022019439d815e814b004407a80a500aa002c00683ff0802104c0338217059e131c0dd85692a5e0bcc00785c881d30ffc20082db014a1b8420940a980aa002c1ff8401002202a407a82c705920b340318067014a050c4148412815303a402a809b01ca09f40089493070202a41be8383001600341ff865d01da1bfc2a484e881db0394a49838306fa1bea075c3e907fe197419c83eb0df617bc9f740e980aa196c32e801101c60c2c3958563002e00340a0816d032a03ac07485e90bca55b2075c05502820a44005801101da03ac03140ed801a197400880f70272066c0c2825b015217b42f9956c81d7085c007853880bb197432d855480ab004402a805d01c6002c06f8331066a0ccc03480eb0cba165c37e40eb8022037c19a800b0666018c07b806906620ffc200847107fe5a7206fc0df01c7002c1ff840106820d0c3a0873f14d9037e1f483d900161974200865b0e5606549ea856f0b2a03762c783eb07a1035e32e84010cb60224062872b032a15bc1bd832081130d041a1825480bb02b48be809b062e10042b9805d01ae470a02ec00f07fe100420192ed25f24b6417d8daf03a201dc8b24055801e026c200805d0ae60c5c0448055015a45f406e92ed05f6074206ec4010806035c97a92e705f616b408f89bc81af153c17d89ba815b003c1824055801e02b402e808901360c5c2008573017a035c4dd8607001e100420180dd01be01542a684f7241201dc8854055a4360a8c02a40df801e100420185570aa24b8c3cb915281bb003c1ff840301ba037c8b292f90c5a4b6206fc00f07fe1004201854f2596455c31692e681bb1004201920f2226488490e8793242d035e200840305fa156c17d8119241e444c3c99220815b0174044809b062e0ffc201865b00720b1405680e301ba26f417e855b05f602bc90240ad801603bc073962c8113005c05680d701ce022206bc0ad002e0f5c07940ad802e03bc00580ad037a0acc06840ad802e0a1c008959703320cbc23480e505ae1de202ec00b01be017405680bd01de03440de83e701360c44077800d0022035a056c05d01be026c005800d002200dc05680ef01a206f418880d781da035c4c380e4815b037c06a803700ba037c32e84010cb600440d780ad01d609cc07240ed81d2066c21840e98cba100c32d80e881d7003432e84030cb606640bf818106fe02a42f380e98b86187c307872e815b1974200865b035e00dc02e80df001a100c1ae80ac80bb037c074801700b903a6005865d0802196c077808901a2027c4f0818c80bb037c201865b0072003c071865d0cb605cc2008403058a1c0c06a8265297a0d941d587270e5e164c2b7861701d2204c02e40e9935a26544de89d9139a0bec07440df81ce005c06f82a3009d039e00883c904fa095c13140df8522037c13e804e81bf100c32d803901c6098c16c837d01bd038e1ff840300ea0bda06fc78b017a100c32d803908060b1406e8fc50195037600783ff080636bc92040d783321bd4acb40d584ca52f413083a50575032e4db89a303c626aa05dc0bb018b0cd4199825481770e940088f4101ca0dfcacb40b586760ce412a409f8016027a057c00f18c5027e1d683af01a1027600787968137196c0e5822a812f0dcca34408f84f6023c52b4091801e36ba047c2332a9a07ba045c00f0d7d) (ReplayFast.packedGroup 6 0x1f48df408781d600be02b80bb08e600848cd82fb001a16148e7808729fe4742010c021005e46d401780212bee0e9c048804700f2420456a91c6805f023c01081032316008401791bf01120c3401080472101022604480c7011e040c00384eb00424a1c03c80bd001202541138bd524520dfc1b283d90382030426880b4818f02240108183011e040c91b812d04a102ee0c191a88113023c08181e10162006401091c6805f022405d808f0042040c1f7802f0742004a05dc0070042023c08180b1014f00648e340898306024c04780210306040c91b812d013100be0028101014d008604780050042022422f802e8113023c010808902ba036c003821b006e10840818211247a036c00380bb018e01e48d940c781b6002407a91b28177086c3378029236502260c180db011211cc932409382ba469a044c1830042011606d800902ba00ac8d34021830603440228007011202f40108227068e007c06880db001a024c93985af26c653fc93c4093800e022405e8021003e034400680051062024c03c94ff2515024e00380210112001441880bd044e0d1c00f80d1001a024c9458fb1018d024e0038021011202f41138347003e034404a80c68113034408880370042034406d809323660f0c06d80a1014a46e48dd93990b620d4c04b80bb0111024e01b80e1061a47342d8835326c6024c05240e181c2011c83f40938126472a070c0370786011c8438047014a024c84240d180420384003808f01a20b5402e80e1001a5a0c0938c8f29f9034600380d081c3060caf140d1820602c2063c007000a48d49b180e10dba4a34049928a80434d5405180d3018e43dc1b6802120f9031e08491bc81271b8c08f408f8126023c09880c701a247fc1a4920881a3031c04781310012034403c80f923ce47f422d80290b5e19bc07a40eb81b60d248df40d1818e03441a4846081a3023c8b940c7811e45cc09880db2426007403c80ea8127001c0c19170811f024c0988473017a0d3404780c7013a45da063d10d0052442a047c093069a031c08b9113011e443a063c131069a485c047921281270014540809300a645d2049c0d1018e024a068c22b026200240028133211e42248458037003a01e40588127044e0aacb18909302f201840fc88ef01a104ce00694ff22fa04c4047801300e6484a098d47d22fa05748ba806d026200144179178826303e48b9410b8ce200343ee40f9ac3e03ae06d95f681771b8c07c40938912132c68582810356138a047c00501d50216297812e808b011400f80d321e5011608891a6805700a4337847d03c2108401580f7047a113201fc03f099612241ff86ed11c100c6a5481310126169ca4b8031008a42f48d3955321e659cc26987ab016a08f48604045a34e0d9c022852f0f1e00c40a4929f010a02ec32a92a2806304cc20093f1026600c40a485f70cb2169c4938665234e0094047929f205e042c95c408f80da004c0398487216d00c611580310ce6023a099d4a9234904c6aa98016825f153c054412d82c6008485e412b8d9e1374366412980f259e2007c00f177d049e0078484824b003c1584123801e0da208fc00f05090476007846e8237003c3234119801e05a208bc00f0ec1021e00780868223003c147410b801e0aba084c00f076503fe007845681fb003c13640fb801e067207cc00f060503de007839a81eb003c1cb40f3801e0c92077c00f0f51038600780e08193003c06440ed801e2222075c00f0611039e007873681c7003c12140df801e396a06ec00f0ead035e007871e81ab003c38d40d3801e1be2066c00f19d9032e0078e6a818b003c2c840bb801e4d6a05ac00f262102ce00783ec8153003c49840a5801e1b52050c00f0d8d027e00789088137003c24c4097801e1d9a044c00f0ed1019e007868e80cb002c5d94063801e292202fc00f0215017600784de80b7003c0594055801e11da028c00f0f19013e00786d6809b003cb19402180e2004a008d5650017058c02680210cba100432d80112c22013c0058141066a0d0c0a3805b1eae1caa005c021013646a4201809b004258448d383ff21e60144200800b25361e4c952400b8806026c0109611234e43cc026800b0802004402a843d00d20ccc02f80df00b501561dd91a4809f008404d961121e60134028800b07fe1004201801100aa013c0a0844d00be01a421e806500c6102c447935900ba469ca739529255e15349614065801e4aa495884d30e6e0a3495c84a50c49018e29291a5235e175c8d3405f809a0f641a080eb00c90176008804d01c6196c32e804f06161cac0a083d901d60f1c052404fac2201341ec802100161974200865b0022016c071804f00ba06542b7837b0b2a03ac034405d87fe10049ea93ef00220134010961100b6038c32e83310df9013e008804d00425844027805b01c6002c00683ff0cba196c395833300ba0cc419a80690302066c06686fc80b7026c20083170ae6053c4dd84010136053c2b9917107b2002c02f805b06720cec4b880690212264c0e683c72a69017e00583ff08020d041a1874500bd016e200814f0ae645c41ff865d01121bec2f785410c76166c0e6815880ab013402880210136100402d80ed01ae15cc02a405b8042013405e805b1a160fa404d800b001a1974200865b00220a0403380cb09820cf41e380a500c5)))) (q (q (ReplayFast.packedGroup 6 0x409c2d68bad00ca401a016c001000e02f4029800f0022010402184a700e6572c12c802c8087046c85840418002001c05e822717aa0dfc1558060800b000c002800f04460002002c001000e1084222808f000a0b5405e92870556015c5ea805b09a21b3402084a70229010601a8405000e07dc7bf86a7251e11d4129822518b1001602d808b088a0004047809300a210242ec84ff043a4c4c3f4930d0852207402180410efe07fc2a1857b0c0604dc08682b905e600140f6807f0121001675580051df5024e22280ec811f00040258001000e02f400f8445011e02bc0108035018e000400380bd00ca45ba047c001000e02f400f919880c701bc00e4033803a003e000800f069a02b48e1400f806601b400791bd0c7e43da007c00f00223fec0008003000e465a019c01f0002001c05e804f2d4216ac180400fa36246fc031800f003e46f2007c00f014222b42d680df20f9003e000803300da00dc86c874322b2007c00792e880670004003808f250a0254019927c811f000400390ab084a0342046c64122b9017e647906c804f0aac02f80268113000c7f8804d22e5021e0568000804f0aac1c380271e1604aa03ec12300d901ee000800300463fe4006917280d3049c00040638652004a02fc0cf079d0096000804b1ffa00948de808b2392198c02f917705f6153c39c858680bf00040258ffd00da012400691b320fe00ec3a1805905ca08bcb4e4031a2f601248004003809600060098031000206dc7d687e1298a08ac00181871b360d52018c001234e017c0318069006201cc03b90f30022013485b811b2aa6089c15590bf06ae0182018c0632352017c00091a70062134426990f32aa60aac8d78e350b5a114c8b8403180c646a400091a70c4e00c48d740698002469c05a80632352017c00091a700d2015caa98227055646bc1a391710b5a153c225809e80d3018c032c1b90556508c1e740638002469c00980790252058c058405fa34a014c8798001013a469a000c00102aa46a2002c005024101360028292809300141354045800a114201fc00509e900f600294b680230014008402f800a4c72000c15502ba00bc00091a4805f00bc252849f2a0e540a000c02f007a0a84000403d807e007c01e403f805e058c0028403005e50c4879907900de024201ed47d005e058c02e849b1a5e40ca000c02f03c2000494d840300ba0e42017c01f21e6004c037815d080641e4017806d234a323c43991ac805f01ec00f80bd005e468c8d28049235500be01781e104560c341a6805d218100be00f815d03c208ac0ec90b88057005c8804021800e13aa006c00500c9002605580bc8003468c02980bd04f643cc004815d234e01dc00088b1004200346259079094e09048d740218b5e00b483c400da34e01dc84c80630f8e449a004c163017900160348089005e036c0c18005234e00f402f92a30cde01149a7926502c60232002c02f0042041c082803d01b6060c02f808900d24a8c337804d001a0024002847d049200fc22680f701ea43cc039802b216e4994256954904f23e5c07881f080d3017c0c1803d011200bc034803f12764b0c02b815d00a6058c8d383b9023101a602f8183007a022449d807d24dd017e0178021000a154417f80690166017c06280a90e620d1c172852f0e02098c354841e80d3060c01e8089005e036c02292650112060c017802105fe154406d80050166017c07f8069018a029405487310dca0b949ac852f0e0207d429686a90eba107c952407d8052024a034c021005e1544054852f01e5017e0778020807f015c2b8403d811200f401780db0042001402f81e104564a6c01f81712172469c03980690aa202a435b84a280d300f40f0822b0112021a02fc089007a002400281b71502499a01ec06900be023c01e4069811e08ac14f802f0042038c2a7806d26ba14b42fe80a90ba24e34a1d85830a02036c08580691b8a395472c93d080d300bc010854f00da4d7429680a52662201402680db25ba01a417f961480d3013401780db248a08ac0028d9b119a0d5c1f2405f8182469c010805f005d01363b98069009a02ec8d7406980fa013401080690176041c00680050146469c1ba83f7021e052c08240a3805e0084006804d29fe153c05d85d70b5a43cc113834702c901f605d8009000a01a403e804d23490236233801280d302ec046804d809a01b401e802f01b6028c0ae91b30c7e014c87a403d80420bec070820103fe01b410b8291004200bc2a782fb01b60024002938d100a10a478a839f022610f426881a7017e04dc01e80d900d23f8a070d30d0115034616a927c809b0384004800500fa001c068804d232d03460178021018f153c074404d809a14bc23580210012001403e82fb10023fea026c009000a01f4068804d2386198c01780d1009a470c063823b168a46f2026c02f009a0082070c021020e0414002843d07fa106c07084b302960fd2070c3fd0a5e0344004800500fa46f4017802107fa14bc068800508361294004807d05f602548e294e7118a232c456886704820b8c03b834714650346010812f005d031e0039197006e4712060c02f054e008205dc009000a08dc11540b5813a43ca047c02101fa00ba044c0230041021e00694ff255900be49d818300425a7c017936b235216148e7402f805e00240028087236a) (q (ReplayFast.packedGroup 5 0x6e401e822705560184032401787fe53fc0064011801a0d340008007017a00340029275244a086c00f955317aa089c155800f24e649ec1a3835706ba16b45d691e71b4a38d416884d105ea0392006c023010e00a40078011001a005c03682a71666444a00bd17d000257ac05c915e801b00440168087001a01f4000400d801a00040259002802300b4014800f010e008c008801f009a000401b8227068e009c019825d002e0a22019c0050111005e17d801d0a9e005c1714027809a009a016c029001e008c04380110002001c05e922f003e0134aa9822725164a641a385ad175a47bc013c03f004d00a600080070436057404380292395008e04391d0804300040ae83c3001d005e430886526264d7424640118022004e00291b480230044010800105fa16ac02b80530556227c491800f0a9a35ba008c0110042000400380bd0026003c0ae80290035004e0008017000a0174009914f0b5a451a009c01300ee006a008c01102ba003c02e8021800a46e2008c001002e0014008800f01f64b4c8a6879325c10046008801b800a46ca008c001000e020a005c01b000100160028001004200dc005801100da008c31f802d001e014c26a8fc7084a3fba016c00100da4e3423e8057000e01a405780c9054e04942bc80ad007214bc01d82e5005a089c155834700ce0bcc5a490932ce24252016c2ad2ce20ee2011c00b0022000401180732101008e0038099006500460058023013a43ec0088ffe804701b431f8023001e014c022402388fa015c0008007015e0a9c01c8023001a01947ed40239fe20044876400b80420004016804109aa003c02780690086002c0068023238e16ac04680b922ed008e000802322f2003c000806d041a10fc220802300d200dc03583c317da035c01d85330a8e149417c82dd05ca014402a8c8f24410156050939901ba025c0a6878503623c12028c00f087e110421b8eff02a20372021c00109aa003c034806d0086008c028809100aa420c037805922210156000806d17e6048a028c0c32101010e021915b00c6436a021c00100d201b4056803b05ca010c8ae805922be4434042967080871d0c83f40419ffa0574007811d1ffe01745f99002805b00845ea826701024cdc0f2821700d2007c8e48001044e0aac01b8f7f2b6213ec1d586bb10521ec2010c001000e02f40298227003e0aac00783470042407c00890ad005a56c402095530f3e1a043eb928a805b001c05e928901aa01540738d7123d500860008007017a2f54113837f00a6003c15580950042408400890af094e032c030928e804300040038095017a089c1a38053001e007c0578021005a) (ReplayFast.packedGroup 3 0x4c00f8021016e049c064807500e2017c83740138022000c0098353000200dc069806705f645dc01390f88027000401b91cd00230064001400d80020034001800b09aa003c09385b106a64d8c0b0803500920ffc0188c8f22f9003600a83ff005e000400180d30055002e006800302a6002c0ae801f001e0e8400e400d80260c34005c0a70007005c00291b500020034001800f0052198c39c800b05f6153c16f400b802e003401486630dc63114005867500220014016802300da0c64012402d802e00148b94029802201a400b8005236d000e0088005002e01b402984d502ba000c7f1863f206d008e0008011006e))) (q (ReplayFast.packedGroup 2 0x206c0048003012a01e42d780cd013624cc455927b09fe1764301857b06a618dc03380dd02d61f9417d815a801b0014006800f002246ca007c01302ba003a009c00b0002013c001800d000a011c00a840300ba5a8403d8012802b002c0018111001a006a009d0cd191e432a006c00b0002000c0a983ff001a) (q (ReplayFast.packedGroup 1 0x1c0068005001e0d34056928a800b003c00680050002001c0049272801f0004003800d05a900260028001000e00347998f31001601b49ae88af009e) (ReplayFast.packedGroup 0 0xc00581110002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36778 : (runProg 6 (evenMask 217) (s36778,get4 s36778 0) p36778).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1_H4_R1_H1_R1.H3 := by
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
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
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
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z251 := (m.upC 5 0 [4, 7, 37] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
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
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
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
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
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
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1482 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1512 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1627 := (m.upC 31 0 [30, 29] (by decide))
  have Z1628 := (m.upC 31 0 [30, 27] (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1631 := (m.upC 31 0 [30, 63] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1636 := (m.upC 31 0 [27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [27, 15] (by decide))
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
  have Z1657 := (m.upC 31 1 [15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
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
  have Z1798 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1810 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1881 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1886 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1887 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1891 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2006 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2009 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2201 := (m.upC 42 0 [40, 46, 58] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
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
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2335 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2337 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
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
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2464 := (m.upC 47 0 [45, 15] (by decide))
  have Z2466 := (m.upC 47 0 [43, 63] (by decide))
  have Z2467 := (m.upC 47 0 [43, 15] (by decide))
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
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2612 := (m.upC 50 1 [48, 54, 58] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2615 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2698 := (m.upC 52 0 [48, 60, 36] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3023 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3030 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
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
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [60, 58, 54] (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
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
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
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
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 42] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 44] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4147 := (m.poolC true [13, 28] [32] 0 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4171 := (m.poolC true [13, 44] [32] 0 0 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 44] [32] 0 1 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4267 := (m.poolC true [19, 26] [32] 0 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
  have Z4280 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 41] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 44] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 44] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 44] [32] 0 1 (by decide))
  have Z4431 := (m.poolC true [25, 35] [32] 0 0 (by decide))
  have Z4432 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4436 := (m.poolC true [25, 37] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 44] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 44] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4563 := (m.poolC true [35, 41] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [35, 44] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [38, 44] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4704 := (m.poolC true [44, 61] [32] 0 1 (by decide))
  have Z4708 := (m.poolC true [44, 62] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 42] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 42] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 44] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 44] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 42] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 44] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 35, 42] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 35, 44] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 38, 44] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 41, 42] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 41, 44] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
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
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 35] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 42] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 44] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 38] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 38, 42] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 42, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 44, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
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
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 35] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 42, 61] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 42] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 42] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 44] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 42] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 44] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 38, 44] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 41, 42] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 44, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 37] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 42] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 44] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 38, 42] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 38, 61] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 44, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 44, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 44, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 42, 61] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 42] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 44] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 42] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 38, 44] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 41, 42] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 41, 44] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 42, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 42, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 42, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 42, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 44, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 37, 38] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 38, 42] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 44, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 35, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 38, 42] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 38, 61] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 42, 61] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 44, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 42, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [35, 38, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [35, 42, 61] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [35, 44, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [35, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [37, 42, 61] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [38, 41, 42] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [38, 42, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [41, 42, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [41, 44, 61] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [42, 44, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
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
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5887 := (m.poolC false [9] [15, 63] 1 0 (by decide))
  have Z5946 := (m.poolC false [58] [15, 63] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [15] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 10] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5973 := (m.poolC false [3, 17] [15] 0 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5977 := (m.poolC false [3, 18] [15] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5980 := (m.poolC false [3, 18] [63] 0 1 (by decide))
  have Z5989 := (m.poolC false [3, 33] [15] 0 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5991 := (m.poolC false [3, 33] [63] 0 0 (by decide))
  have Z5992 := (m.poolC false [3, 33] [63] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 34] [63] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 40] [63] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 51] [15] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 51] [63] 0 1 (by decide))
  have Z6022 := (m.poolC false [3, 58] [15] 1 0 (by decide))
  have Z6024 := (m.poolC false [3, 58] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [63] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6069 := (m.poolC false [5, 36] [15] 0 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6071 := (m.poolC false [5, 36] [63] 0 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 40] [63] 0 1 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6080 := (m.poolC false [5, 51] [63] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 58] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6113 := (m.poolC false [6, 17] [15] 0 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 18] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 34] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6139 := (m.poolC false [6, 36] [63] 0 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6144 := (m.poolC false [6, 40] [63] 0 1 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6148 := (m.poolC false [6, 51] [63] 0 1 (by decide))
  have Z6162 := (m.poolC false [6, 58] [15] 1 0 (by decide))
  have Z6164 := (m.poolC false [6, 58] [63] 0 1 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 10] [15] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 12] [15] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 17] [15] 1 0 (by decide))
  have Z6180 := (m.poolC false [9, 17] [63] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 18] [15] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 18] [63] 0 1 (by decide))
  have Z6194 := (m.poolC false [9, 33] [15] 1 0 (by decide))
  have Z6195 := (m.poolC false [9, 33] [63] 0 0 (by decide))
  have Z6197 := (m.poolC false [9, 34] [15] 0 0 (by decide))
  have Z6198 := (m.poolC false [9, 34] [15] 1 0 (by decide))
  have Z6199 := (m.poolC false [9, 34] [63] 0 0 (by decide))
  have Z6200 := (m.poolC false [9, 34] [63] 0 1 (by decide))
  have Z6202 := (m.poolC false [9, 36] [15] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 36] [63] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 40] [15] 1 0 (by decide))
  have Z6208 := (m.poolC false [9, 40] [63] 0 1 (by decide))
  have Z6209 := (m.poolC false [9, 51] [15] 0 0 (by decide))
  have Z6210 := (m.poolC false [9, 51] [15] 1 0 (by decide))
  have Z6211 := (m.poolC false [9, 51] [63] 0 0 (by decide))
  have Z6212 := (m.poolC false [9, 51] [63] 0 1 (by decide))
  have Z6226 := (m.poolC false [9, 58] [15] 1 0 (by decide))
  have Z6227 := (m.poolC false [9, 58] [63] 0 0 (by decide))
  have Z6228 := (m.poolC false [9, 58] [63] 0 1 (by decide))
  have Z6230 := (m.poolC false [9, 60] [15] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 60] [63] 0 1 (by decide))
  have Z6234 := (m.poolC false [10, 12] [15] 1 0 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6242 := (m.poolC false [10, 18] [15] 1 0 (by decide))
  have Z6244 := (m.poolC false [10, 18] [63] 0 1 (by decide))
  have Z6258 := (m.poolC false [10, 34] [15] 1 0 (by decide))
  have Z6260 := (m.poolC false [10, 34] [63] 0 1 (by decide))
  have Z6266 := (m.poolC false [10, 40] [15] 1 0 (by decide))
  have Z6267 := (m.poolC false [10, 40] [63] 0 0 (by decide))
  have Z6268 := (m.poolC false [10, 40] [63] 0 1 (by decide))
  have Z6269 := (m.poolC false [10, 51] [15] 0 0 (by decide))
  have Z6270 := (m.poolC false [10, 51] [15] 1 0 (by decide))
  have Z6272 := (m.poolC false [10, 51] [63] 0 1 (by decide))
  have Z6285 := (m.poolC false [10, 58] [15] 0 0 (by decide))
  have Z6286 := (m.poolC false [10, 58] [15] 1 0 (by decide))
  have Z6288 := (m.poolC false [10, 58] [63] 0 1 (by decide))
  have Z6292 := (m.poolC false [10, 60] [63] 0 1 (by decide))
  have Z6296 := (m.poolC false [12, 17] [63] 0 1 (by decide))
  have Z6298 := (m.poolC false [12, 18] [15] 1 0 (by decide))
  have Z6300 := (m.poolC false [12, 18] [63] 0 1 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6312 := (m.poolC false [12, 33] [63] 0 1 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6316 := (m.poolC false [12, 34] [63] 0 1 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6324 := (m.poolC false [12, 40] [63] 0 1 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6328 := (m.poolC false [12, 51] [63] 0 1 (by decide))
  have Z6342 := (m.poolC false [12, 58] [15] 1 0 (by decide))
  have Z6344 := (m.poolC false [12, 58] [63] 0 1 (by decide))
  have Z6348 := (m.poolC false [12, 60] [63] 0 1 (by decide))
  have Z6349 := (m.poolC false [17, 18] [15] 0 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [15] 1 0 (by decide))
  have Z6352 := (m.poolC false [17, 18] [63] 0 1 (by decide))
  have Z6361 := (m.poolC false [17, 33] [15] 0 0 (by decide))
  have Z6363 := (m.poolC false [17, 33] [63] 0 0 (by decide))
  have Z6368 := (m.poolC false [17, 34] [63] 0 1 (by decide))
  have Z6373 := (m.poolC false [17, 40] [15] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6377 := (m.poolC false [17, 51] [15] 0 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6380 := (m.poolC false [17, 51] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6397 := (m.poolC false [17, 60] [15] 0 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6410 := (m.poolC false [18, 33] [15] 1 0 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 34] [63] 0 1 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 40] [15] 1 0 (by decide))
  have Z6424 := (m.poolC false [18, 40] [63] 0 1 (by decide))
  have Z6425 := (m.poolC false [18, 51] [15] 0 0 (by decide))
  have Z6426 := (m.poolC false [18, 51] [15] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 51] [63] 0 1 (by decide))
  have Z6442 := (m.poolC false [18, 58] [15] 1 0 (by decide))
  have Z6444 := (m.poolC false [18, 58] [63] 0 1 (by decide))
  have Z6445 := (m.poolC false [18, 60] [15] 0 0 (by decide))
  have Z6446 := (m.poolC false [18, 60] [15] 1 0 (by decide))
  have Z6448 := (m.poolC false [18, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6534 := (m.poolC false [33, 34] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6544 := (m.poolC false [33, 40] [63] 0 1 (by decide))
  have Z6545 := (m.poolC false [33, 51] [15] 0 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6547 := (m.poolC false [33, 51] [63] 0 0 (by decide))
  have Z6548 := (m.poolC false [33, 51] [63] 0 1 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6576 := (m.poolC false [34, 40] [63] 0 1 (by decide))
  have Z6577 := (m.poolC false [34, 51] [15] 0 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6580 := (m.poolC false [34, 51] [63] 0 1 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6596 := (m.poolC false [34, 58] [63] 0 1 (by decide))
  have Z6598 := (m.poolC false [34, 60] [15] 1 0 (by decide))
  have Z6599 := (m.poolC false [34, 60] [63] 0 0 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6605 := (m.poolC false [36, 51] [15] 0 0 (by decide))
  have Z6608 := (m.poolC false [36, 51] [63] 0 1 (by decide))
  have Z6622 := (m.poolC false [36, 58] [15] 1 0 (by decide))
  have Z6624 := (m.poolC false [36, 58] [63] 0 1 (by decide))
  have Z6628 := (m.poolC false [36, 60] [63] 0 1 (by decide))
  have Z6629 := (m.poolC false [40, 51] [15] 0 0 (by decide))
  have Z6632 := (m.poolC false [40, 51] [63] 0 1 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6649 := (m.poolC false [40, 60] [15] 0 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6668 := (m.poolC false [51, 58] [63] 0 1 (by decide))
  have Z6671 := (m.poolC false [51, 60] [63] 0 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6710 := (m.poolC false [58, 60] [15] 1 0 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 6, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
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
  have Z6762 := (m.poolC false [3, 9, 58] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 60] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 40] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 58] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 60] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 10] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [6, 9, 18] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 33] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 34] [] 0 0 (by decide))
  have Z7045 := (m.poolC false [6, 9, 36] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [6, 9, 40] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 58] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 10, 51] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 12, 60] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 34, 60] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 36, 60] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 51, 58] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 10, 33] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 10, 40] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 10, 58] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 10, 60] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 12, 33] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 12, 40] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 12, 58] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 12, 60] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [9, 17, 40] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [9, 17, 58] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 17, 60] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [9, 18, 40] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 18, 58] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 18, 60] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 33, 40] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 33, 58] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 33, 60] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 34, 40] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 34, 58] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 34, 60] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [9, 36, 40] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 36, 51] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 36, 58] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 36, 60] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 40, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 40, 58] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 40, 60] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 51, 58] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 51, 60] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 40, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 51, 58] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 51, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  intro h2 h3 h9 h10 h25 h50 h51 h57 h69 h74 h85 h89 h105 h117 h118 h119 h122
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := negOk (f:=f) (i:=10) (fun eq => h10 ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mp eq))
  have u25 := posOk (f:=f) (i:=25) ((cell (p:=z) (x:=24) (s:=0) (by decide) (by decide)).mpr h25)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := posOk (f:=f) (i:=85) ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mpr h85)
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u1 := Z1
  have u65 := Z2
  have u21 := (R u85 Z1042 85)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u114 := (R u122 (R u118 (R u113 Z2553 113) 118) 122)
  have u54 := (R u118 Z2734 118)
  have u55 := (R u119 Z2787 119)
  have u58 := (R u122 Z2946 122)
  have u17 := (R u49 (R u25 (R u1 Z850 1) 25) 49)
  have u81 := (R u113 (R u85 (R u65 Z875 65) 85) 113)
  have good : Claims4 f s36778 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17),Z3424,(R (R Z6758 u10 10) u74 74),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u9 9) u17 17)⟩,⟨(R (R (R Z962 u3 3) u17 17) u51 51),Z4771,(R Z7355 u105 105),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1701 65) 113),Z5293,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u48 Z2405 48),Z5788,(R u48 Z2405 48),(R u48 Z2405 48)⟩⟩,⟨⟨Z256,Z3617,(R (R (R Z6910 u10 10) u74 74) u105 105),Z256⟩,⟨(R u118 (R u85 Z1131 85) 118),Z4936,Z7533,(R u118 (R u85 Z1131 85) 118)⟩,⟨Z1874,Z5405,Z1874,Z1874⟩,⟨(R (R Z2650 u50 50) u51 51),Z6069,(R (R Z2650 u50 50) u51 51),(R (R Z2650 u50 50) u51 51)⟩⟩,⟨⟨Z405,Z3794,(R (R Z7052 u10 10) u74 74),Z405⟩,⟨Z1378,Z5034,Z7817,Z1378⟩,⟨(R u48 Z2035 48),Z5561,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨(R u122 (R Z2998 u114 114) 122),Z6270,(R u122 (R Z2998 u114 114) 122),(R u122 (R Z2998 u114 114) 122)⟩⟩,⟨⟨(R Z666 u69 69),Z4160,(R (R Z7188 u10 10) u74 74),(R Z666 u69 69)⟩,⟨(R u96 Z1548 96),Z5151,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨(R u48 Z2249 48),Z5680,(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R Z3156 u117 117),Z6561,(R Z3156 u117 117),(R Z3156 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3455,(R Z6799 u105 105),(R u65 Z116 65)⟩,⟨Z996,Z4831,Z7397,Z996⟩,⟨Z1765,Z5330,Z1765,Z1765⟩,⟨(R u112 Z2437 112),Z5856,(R u112 Z2437 112),(R u112 Z2437 112)⟩⟩,⟨⟨(R Z294 u69 69),Z3654,(R Z6939 u105 105),(R Z294 u69 69)⟩,⟨(R u85 Z1185 85),Z4964,Z7591,(R u85 Z1185 85)⟩,⟨(R (R Z1922 u69 69) u117 117),Z5430,(R (R Z1922 u69 69) u117 117),(R (R Z1922 u69 69) u117 117)⟩,⟨(R (R (R Z2705 u21 21) u54 54) u55 55),Z6134,(R (R (R Z2705 u21 21) u54 54) u55 55),(R (R (R Z2705 u21 21) u54 54) u55 55)⟩⟩,⟨⟨Z547,Z3856,Z7076,Z547⟩,⟨(R u32 Z1419 32),Z5060,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨(R u112 Z2074 112),Z5592,(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3044,Z6326,Z3044,Z3044⟩⟩,⟨⟨(R Z720 u74 74),Z4288,(R (R Z7214 u10 10) u74 74),(R Z720 u74 74)⟩,⟨(R u32 Z1581 32),Z5186,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u112 Z2287 112),Z5710,(R u112 Z2287 112),(R u112 Z2287 112)⟩,⟨Z3249,Z6600,Z3249,Z3249⟩⟩⟩,⟨⟨⟨(R (R Z164 u2 2) u3 3),Z3503,Z6848,(R (R Z164 u2 2) u3 3)⟩,⟨Z1025,Z4888,Z7445,Z1025⟩,⟨Z1820,Z5356,Z1820,Z1820⟩,⟨(R u112 Z2476 112),Z5946,(R u112 Z2476 112),(R u112 Z2476 112)⟩⟩,⟨⟨(R Z321 u3 3),Z3697,Z6969,(R Z321 u3 3)⟩,⟨(R u32 Z1218 32),Z4983,Z7622,(R u32 Z1218 32)⟩,⟨Z1959,Z5466,Z1959,Z1959⟩,⟨(R u119 Z2830 119),(R (R Z6180 u10 10) u74 74),(R u119 Z2830 119),(R u119 Z2830 119)⟩⟩,⟨⟨Z599,Z3875,Z7105,Z599⟩,⟨(R u96 Z1457 96),Z5093,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R (R Z2184 u74 74) u105 105),Z5617,(R (R Z2184 u74 74) u105 105),(R (R Z2184 u74 74) u105 105)⟩,⟨Z3088,Z6396,Z3088,Z3088⟩⟩,⟨⟨Z767,Z4563,(R (R Z7259 u10 10) u74 74),Z767⟩,⟨(R u32 Z1630 32),Z5226,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨Z2341,Z5736,Z2341,Z2341⟩,⟨(R u112 (R u96 Z3309 96) 112),Z6672,(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩⟩,⟨⟨⟨Z187,Z3555,Z6887,Z187⟩,⟨(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117),Z4919,Z7478,(R (R u85 (R (R Z1091 u69 69) u81 81) 85) u117 117)⟩,⟨Z1852,Z5377,Z1852,Z1852⟩,⟨(R u119 (R u113 Z2602 113) 119),Z5998,(R u119 (R u113 Z2602 113) 119),(R u119 (R u113 Z2602 113) 119)⟩⟩,⟨⟨Z363,Z3741,Z7015,Z363⟩,⟨(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57),Z5005,Z7768,(R (R u25 (R (R Z1279 u9 9) u17 17) 25) u57 57)⟩,⟨(R u119 Z2006 119),Z5512,(R u119 Z2006 119),(R u119 Z2006 119)⟩,⟨(R u118 Z2879 118),(R (R Z6212 u10 10) u74 74),(R u118 Z2879 118),(R u118 Z2879 118)⟩⟩,⟨⟨Z633,Z4012,Z7151,Z633⟩,⟨Z1508,Z5128,Z1508,Z1508⟩,⟨Z2224,Z5642,Z2224,Z2224⟩,⟨(R Z3126 u57 57),Z6445,(R Z3126 u57 57),(R Z3126 u57 57)⟩⟩,⟨⟨Z883,Z4734,(R Z7300 u105 105),Z883⟩,⟨(R u96 Z1648 96),Z5258,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2363 48),Z5760,(R u48 Z2363 48),(R u48 Z2363 48)⟩,⟨Z3335,Z6735,Z3335,Z3335⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3432,Z6770,(R u65 Z25 65)⟩,⟨Z971,Z4777,Z7362,Z971⟩,⟨(R (R Z1735 u2 2) u50 50),Z5303,(R (R Z1735 u2 2) u50 50),(R (R Z1735 u2 2) u50 50)⟩,⟨(R u48 Z2409 48),Z5816,(R u48 Z2409 48),(R u48 Z2409 48)⟩⟩,⟨⟨Z267,Z3632,Z6918,Z267⟩,⟨Z1138,Z4944,Z7540,Z1138⟩,⟨Z1881,Z5410,Z1881,Z1881⟩,⟨Z2659,(R Z6076 u105 105),Z2659,Z2659⟩⟩,⟨⟨Z518,Z3806,Z7058,Z518⟩,⟨Z1395,Z5040,Z1395,Z1395⟩,⟨(R u48 Z2045 48),Z5571,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨Z3009,Z6288,Z3009,Z3009⟩⟩,⟨⟨Z671,Z4172,(R (R Z7194 u10 10) u74 74),Z671⟩,⟨(R u96 Z1558 96),Z5159,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R u48 Z2259 48),Z5691,(R u48 Z2259 48),(R u48 Z2259 48)⟩,⟨(R Z3181 u58 58),Z6570,(R Z3181 u58 58),(R Z3181 u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3462,Z6808,(R u65 Z126 65)⟩,⟨Z1005,Z4844,Z7403,Z1005⟩,⟨(R (R Z1789 u3 3) u51 51),Z5334,(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,⟨(R u48 Z2461 48),Z5863,(R u48 Z2461 48),(R u48 Z2461 48)⟩⟩,⟨⟨(R Z298 u69 69),Z3661,Z6949,(R Z298 u69 69)⟩,⟨(R u119 (R u85 Z1189 85) 119),Z4968,(R Z7598 u105 105),(R u119 (R u85 Z1189 85) 119)⟩,⟨Z1937,Z5435,Z1937,Z1937⟩,⟨(R u118 Z2780 118),(R Z6142 u105 105),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z557,Z3860,Z7085,Z557⟩,⟨(R u32 Z1426 32),Z5065,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨(R (R Z2107 u9 9) u57 57),Z5599,(R (R Z2107 u9 9) u57 57),(R (R Z2107 u9 9) u57 57)⟩,⟨Z3048,Z6348,Z3048,Z3048⟩⟩,⟨⟨Z735,Z4344,(R (R (R Z7220 u10 10) u74 74) u105 105),Z735⟩,⟨(R u96 Z1601 96),Z5196,(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨Z2305,Z5715,Z2305,Z2305⟩,⟨Z3253,Z6622,Z3253,Z3253⟩⟩⟩,⟨⟨⟨Z174,Z3512,(R Z6856 u105 105),Z174⟩,⟨Z1031,Z4905,Z7452,Z1031⟩,⟨Z1828,Z5362,Z1828,Z1828⟩,⟨(R u112 Z2480 112),Z5970,(R u112 Z2480 112),(R u112 Z2480 112)⟩⟩,⟨⟨Z334,Z3704,(R Z6994 u105 105),Z334⟩,⟨(R u96 Z1232 96),Z4989,Z7735,(R u96 Z1232 96)⟩,⟨(R u118 Z1967 118),Z5474,(R u118 Z1967 118),(R u118 Z1967 118)⟩,⟨(R u119 (R Z2834 u117 117) 119),(R (R Z6195 u10 10) u74 74),(R u119 (R Z2834 u117 117) 119),(R u119 (R Z2834 u117 117) 119)⟩⟩,⟨⟨(R Z612 u74 74),Z3879,(R Z7130 u105 105),(R Z612 u74 74)⟩,⟨(R u25 Z1472 25),Z5105,(R u25 Z1472 25),(R u25 Z1472 25)⟩,⟨Z2201,Z5623,Z2201,Z2201⟩,⟨Z3103,Z6410,Z3103,Z3103⟩⟩,⟨⟨Z773,Z4584,(R (R Z7266 u10 10) u74 74),Z773⟩,⟨(R u32 Z1634 32),Z5235,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨Z2345,Z5742,Z2345,Z2345⟩,⟨Z3319,(R (R Z6714 u10 10) u74 74),Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z191,Z3564,Z6893,Z191⟩,⟨Z1107,Z4923,Z7493,Z1107⟩,⟨Z1858,Z5383,Z1858,Z1858⟩,⟨(R u119 (R u113 Z2612 113) 119),Z6006,(R u119 (R u113 Z2612 113) 119),(R u119 (R u113 Z2612 113) 119)⟩⟩,⟨⟨Z377,Z3760,Z7025,Z377⟩,⟨(R u25 Z1312 25),Z5014,Z7775,(R u25 Z1312 25)⟩,⟨Z2014,Z5516,Z2014,Z2014⟩,⟨(R u122 Z2973 122),(R (R Z6230 u10 10) u74 74),(R u122 Z2973 122),(R u122 Z2973 122)⟩⟩,⟨⟨(R Z643 u9 9),Z4056,Z7161,(R Z643 u9 9)⟩,⟨(R u32 Z1520 32),Z5136,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2234,Z5656,Z2234,Z2234⟩,⟨(R Z3131 u57 57),Z6534,(R Z3131 u57 57),(R Z3131 u57 57)⟩⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4741,Z7311,(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1652 96),Z5263,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u112 Z2377 112),Z5769,(R u112 Z2377 112),(R u112 Z2377 112)⟩,⟨Z3352,(R Z6741 u105 105),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3439,(R Z6786 u105 105),(R u65 Z62 65)⟩,⟨(R Z985 u81 81),Z4788,Z7369,(R Z985 u81 81)⟩,⟨Z1751,Z5309,Z1751,Z1751⟩,⟨(R u112 Z2429 112),Z5837,(R u112 Z2429 112),(R u112 Z2429 112)⟩⟩,⟨⟨Z285,Z3639,(R Z6925 u105 105),Z285⟩,⟨Z1148,Z4952,(R Z7550 u105 105),Z1148⟩,⟨Z1891,Z5415,Z1891,Z1891⟩,⟨Z2673,Z6098,Z2673,Z2673⟩⟩,⟨⟨(R (R Z534 u3 3) u9 9),Z3828,Z7062,(R (R Z534 u3 3) u9 9)⟩,⟨(R Z1407 u89 89),Z5046,(R Z1407 u89 89),(R Z1407 u89 89)⟩,⟨(R u112 Z2058 112),Z5576,(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R (R Z3025 u51 51) u57 57),Z6300,(R (R Z3025 u51 51) u57 57),(R (R Z3025 u51 51) u57 57)⟩⟩,⟨⟨(R Z693 u10 10),Z4216,(R (R Z7201 u10 10) u74 74),(R Z693 u10 10)⟩,⟨(R u32 Z1573 32),Z5172,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u112 Z2273 112),Z5695,(R u112 Z2273 112),(R u112 Z2273 112)⟩,⟨(R u122 Z3190 122),(R Z6576 u105 105),(R u122 Z3190 122),(R u122 Z3190 122)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3488,Z6812,(R u65 Z130 65)⟩,⟨Z1016,Z4862,Z7410,Z1016⟩,⟨Z1810,Z5339,Z1810,Z1810⟩,⟨(R u48 Z2466 48),Z5867,(R u48 Z2466 48),(R u48 Z2466 48)⟩⟩,⟨⟨Z304,Z3670,Z6953,Z304⟩,⟨(R u119 Z1193 119),Z4972,(R Z7605 u105 105),(R u119 Z1193 119)⟩,⟨(R Z1950 u54 54),Z5441,(R Z1950 u54 54),(R Z1950 u54 54)⟩,⟨(R u118 (R Z2784 u117 117) 118),Z6148,(R u118 (R Z2784 u117 117) 118),(R u118 (R Z2784 u117 117) 118)⟩⟩,⟨⟨Z562,Z3864,Z7089,Z562⟩,⟨(R u96 Z1440 96),Z5069,(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2138,Z5606,Z2138,Z2138⟩,⟨Z3052,Z6361,Z3052,Z3052⟩⟩,⟨⟨Z741,Z4432,(R (R Z7248 u10 10) u74 74),Z741⟩,⟨(R u96 Z1605 96),Z5202,(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨Z2314,Z5723,Z2314,Z2314⟩,⟨Z3260,(R Z6632 u105 105),Z3260,Z3260⟩⟩⟩,⟨⟨⟨Z178,Z3531,(R Z6863 u105 105),Z178⟩,⟨Z1037,Z4910,Z7459,Z1037⟩,⟨Z1840,Z5369,Z1840,Z1840⟩,⟨(R u112 Z2484 112),Z5978,(R u112 Z2484 112),(R u112 Z2484 112)⟩⟩,⟨⟨(R Z347 u69 69),Z3713,Z7001,(R Z347 u69 69)⟩,⟨(R u96 Z1241 96),Z4994,Z7742,(R u96 Z1241 96)⟩,⟨Z1977,Z5488,Z1977,Z1977⟩,⟨(R u119 (R Z2839 u117 117) 119),(R (R Z6200 u10 10) u74 74),(R u119 (R Z2839 u117 117) 119),(R u119 (R Z2839 u117 117) 119)⟩⟩,⟨⟨(R Z617 u74 74),Z3883,Z7137,(R Z617 u74 74)⟩,⟨Z1482,Z5118,Z1482,Z1482⟩,⟨Z2205,Z5630,Z2205,Z2205⟩,⟨Z3109,Z6418,Z3109,Z3109⟩⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4668,(R (R (R Z7276 u10 10) u74 74) u105 105),(R u48 (R u32 Z787 32) 48)⟩,⟨(R u32 Z1639 32),Z5241,(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u48 Z2349 48),Z5746,(R u48 Z2349 48),(R u48 Z2349 48)⟩,⟨Z3323,Z6722,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u1 Z199 1),Z3589,Z6900,(R u1 Z199 1)⟩,⟨(R u85 Z1122 85),Z4928,Z7522,(R u85 Z1122 85)⟩,⟨Z1865,Z5390,Z1865,Z1865⟩,⟨(R u113 Z2616 113),Z6030,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z382,Z3764,(R (R Z7039 u10 10) u74 74),Z382⟩,⟨(R (R Z1354 u74 74) u89 89),Z5020,Z7785,(R (R Z1354 u74 74) u89 89)⟩,⟨Z2018,Z5535,Z2018,Z2018⟩,⟨(R u122 Z2984 122),Z6242,(R u122 Z2984 122),(R u122 Z2984 122)⟩⟩,⟨⟨Z648,Z4100,(R (R Z7175 u10 10) u74 74),Z648⟩,⟨(R u32 Z1530 32),Z5141,(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨(R Z2238 u105 105),Z5661,(R Z2238 u105 105),(R Z2238 u105 105)⟩,⟨Z3141,(R Z6541 u105 105),Z3141,Z3141⟩⟩,⟨⟨(R (R Z932 u81 81) u114 114),Z4747,Z7322,(R (R Z932 u81 81) u114 114)⟩,⟨(R u96 Z1656 96),Z5267,(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u112 Z2387 112),Z5776,(R u112 Z2387 112),(R u112 Z2387 112)⟩,⟨Z3375,(R (R Z6748 u10 10) u74 74),Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3447,Z6793,(R u65 Z68 65)⟩,⟨Z990,Z4811,Z7376,Z990⟩,⟨Z1760,Z5319,Z1760,Z1760⟩,⟨(R u112 Z2433 112),Z5845,(R u112 Z2433 112),(R u112 Z2433 112)⟩⟩,⟨⟨Z289,Z3645,Z6933,Z289⟩,⟨(R u85 Z1175 85),Z4957,Z7566,(R u85 Z1175 85)⟩,⟨Z1897,Z5421,Z1897,Z1897⟩,⟨(R Z2677 u114 114),Z6114,(R Z2677 u114 114),(R Z2677 u114 114)⟩⟩,⟨⟨Z541,Z3832,Z7069,Z541⟩,⟨Z1411,Z5056,Z1411,Z1411⟩,⟨(R u112 Z2067 112),Z5588,(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨Z3031,Z6316,Z3031,Z3031⟩⟩,⟨⟨Z705,Z4267,(R (R Z7207 u10 10) u74 74),Z705⟩,⟨(R u32 Z1577 32),Z5181,(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u112 Z2280 112),Z5704,(R u112 Z2280 112),(R u112 Z2280 112)⟩,⟨Z3234,Z6594,Z3234,Z3234⟩⟩⟩,⟨⟨⟨Z159,Z3496,(R Z6841 u105 105),Z159⟩,⟨Z1021,Z4878,Z7417,Z1021⟩,⟨Z1815,Z5345,Z1815,Z1815⟩,⟨(R u112 Z2472 112),Z5871,(R u112 Z2472 112),(R u112 Z2472 112)⟩⟩,⟨⟨Z314,Z3677,Z6962,Z314⟩,⟨(R u32 Z1209 32),Z4978,(R Z7612 u105 105),(R u32 Z1209 32)⟩,⟨Z1955,Z5459,Z1955,Z1955⟩,⟨(R u119 Z2820 119),Z6168,(R u119 Z2820 119),(R u119 Z2820 119)⟩⟩,⟨⟨Z573,Z3870,Z7098,Z573⟩,⟨(R u96 Z1450 96),Z5078,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R (R Z2159 u10 10) u58 58),Z5611,(R (R Z2159 u10 10) u58 58),(R (R Z2159 u10 10) u58 58)⟩,⟨(R u122 Z3080 122),(R Z6374 u105 105),(R u122 Z3080 122),(R u122 Z3080 122)⟩⟩,⟨⟨Z761,Z4480,(R (R Z7255 u10 10) u74 74),Z761⟩,⟨Z1624,Z5215,Z1624,Z1624⟩,⟨Z2330,Z5730,Z2330,Z2330⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z6650 u105 105),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩⟩,⟨⟨⟨Z183,Z3540,Z6873,Z183⟩,⟨Z1041,Z4914,(R Z7468 u105 105),Z1041⟩,⟨Z1846,Z5373,Z1846,Z1846⟩,⟨(R u113 Z2512 113),Z5991,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z352 u69 69),Z3724,Z7008,(R Z352 u69 69)⟩,⟨(R u96 Z1247 96),Z5000,(R Z7752 u105 105),(R u96 Z1247 96)⟩,⟨(R Z1998 u55 55),Z5497,(R Z1998 u55 55),(R Z1998 u55 55)⟩,⟨(R Z2866 u54 54),(R (R (R Z6208 u10 10) u74 74) u105 105),(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z622,Z3976,Z7144,Z622⟩,⟨(R u85 Z1501 85),Z5122,(R u85 Z1501 85),(R u85 Z1501 85)⟩,⟨Z2211,Z5636,Z2211,Z2211⟩,⟨Z3119,Z6426,Z3119,Z3119⟩⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4708,(R (R Z7292 u10 10) u74 74),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1644 96),Z5252,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u48 Z2359 48),Z5751,(R u48 Z2359 48),(R u48 Z2359 48)⟩,⟨Z3327,Z6730,Z3327,Z3327⟩⟩⟩,⟨⟨⟨(R u1 Z212 1),Z3613,(R (R Z6904 u10 10) u74 74),(R u1 Z212 1)⟩,⟨(R u85 Z1127 85),Z4932,Z7529,(R u85 Z1127 85)⟩,⟨Z1869,Z5397,Z1869,Z1869⟩,⟨Z2646,Z6048,Z2646,Z2646⟩⟩,⟨⟨Z400,Z3771,(R (R Z7045 u10 10) u74 74),Z400⟩,⟨(R u25 Z1371 25),Z5027,(R Z7801 u105 105),(R u25 Z1371 25)⟩,⟨(R u119 Z2022 119),Z5544,(R u119 Z2022 119),(R u119 Z2022 119)⟩,⟨(R u122 (R Z2993 u114 114) 122),(R Z6266 u105 105),(R u122 (R Z2993 u114 114) 122),(R u122 (R Z2993 u114 114) 122)⟩⟩,⟨⟨Z656,Z4128,(R (R (R Z7181 u10 10) u74 74) u105 105),Z656⟩,⟨(R u32 Z1534 32),Z5146,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2242,Z5669,Z2242,Z2242⟩,⟨Z3150,Z6545,Z3150,Z3150⟩⟩,⟨⟨Z941,Z4757,Z7330,Z941⟩,⟨(R u49 (R u1 Z1675 1) 49),Z5277,(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,⟨Z2401,Z5782,Z2401,Z2401⟩,⟨Z3394,(R (R Z6754 u10 10) u74 74),Z3394,Z3394⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3427,(R (R Z6762 u10 10) u74 74),(R u65 Z19 65)⟩,⟨Z967,Z4773,Z7356,Z967⟩,⟨(R u113 (R u65 Z1704 65) 113),Z5296,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u48 Z2406 48),Z5800,(R u48 Z2406 48),(R u48 Z2406 48)⟩⟩,⟨⟨Z261,Z3618,(R (R Z6911 u10 10) u74 74),Z261⟩,⟨Z1133,Z4940,Z7537,Z1133⟩,⟨Z1875,Z5407,Z1875,Z1875⟩,⟨(R (R Z2651 u50 50) u51 51),Z6070,(R (R Z2651 u50 50) u51 51),(R (R Z2651 u50 50) u51 51)⟩⟩,⟨⟨(R u65 Z443 65),Z3799,Z7053,(R u65 Z443 65)⟩,⟨Z1380,Z5035,(R Z7821 u105 105),Z1380⟩,⟨(R u48 Z2039 48),Z5566,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z2999,Z6272,Z2999,Z2999⟩⟩,⟨⟨(R Z668 u69 69),Z4164,(R (R Z7189 u10 10) u74 74),(R Z668 u69 69)⟩,⟨(R u96 Z1549 96),Z5155,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨(R u48 Z2253 48),Z5681,(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨(R Z3157 u117 117),Z6564,(R Z3157 u117 117),(R Z3157 u117 117)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3456,Z6800,(R u65 Z117 65)⟩,⟨Z998,Z4833,Z7398,Z998⟩,⟨Z1770,Z5331,Z1770,Z1770⟩,⟨(R u48 Z2456 48),Z5857,(R u48 Z2456 48),(R u48 Z2456 48)⟩⟩,⟨⟨(R Z295 u69 69),Z3656,Z6940,(R Z295 u69 69)⟩,⟨(R u85 Z1186 85),Z4965,Z7595,(R u85 Z1186 85)⟩,⟨(R (R Z1923 u69 69) u117 117),Z5432,(R (R Z1923 u69 69) u117 117),(R (R Z1923 u69 69) u117 117)⟩,⟨(R u118 Z2774 118),Z6136,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨Z548,Z3857,Z7080,Z548⟩,⟨(R u32 Z1420 32),Z5062,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨(R u112 Z2076 112),Z5596,(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3045,Z6328,Z3045,Z3045⟩⟩,⟨⟨Z721,Z4296,(R (R Z7217 u10 10) u74 74),Z721⟩,⟨(R u32 Z1582 32),Z5189,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨Z2292,Z5712,Z2292,Z2292⟩,⟨Z3250,(R Z6602 u105 105),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R (R Z165 u2 2) u3 3),Z3505,(R Z6849 u105 105),(R (R Z165 u2 2) u3 3)⟩,⟨Z1027,Z4900,(R Z7446 u105 105),Z1027⟩,⟨Z1821,Z5357,Z1821,Z1821⟩,⟨(R u112 Z2477 112),Z5958,(R u112 Z2477 112),(R u112 Z2477 112)⟩⟩,⟨⟨(R Z323 u3 3),Z3699,Z6970,(R Z323 u3 3)⟩,⟨(R u32 Z1219 32),Z4984,Z7632,(R u32 Z1219 32)⟩,⟨(R u118 Z1960 118),Z5471,(R u118 Z1960 118),(R u118 Z1960 118)⟩,⟨(R u119 Z2831 119),(R (R Z6182 u10 10) u74 74),(R u119 Z2831 119),(R u119 Z2831 119)⟩⟩,⟨⟨Z600,Z3876,Z7106,Z600⟩,⟨(R u96 Z1458 96),Z5095,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2189,Z5618,Z2189,Z2189⟩,⟨(R u122 Z3092 122),Z6397,(R u122 Z3092 122),(R u122 Z3092 122)⟩⟩,⟨⟨Z768,Z4564,(R (R Z7263 u10 10) u74 74),Z768⟩,⟨(R u32 Z1631 32),Z5228,(R u32 Z1631 32),(R u32 Z1631 32)⟩,⟨(R Z2342 u105 105),Z5737,(R Z2342 u105 105),(R Z2342 u105 105)⟩,⟨(R u112 (R u96 Z3310 96) 112),Z6710,(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩⟩,⟨⟨⟨Z188,Z3559,Z6888,Z188⟩,⟨(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117),Z4920,Z7488,(R (R u85 (R (R Z1093 u69 69) u81 81) 85) u117 117)⟩,⟨Z1853,Z5380,Z1853,Z1853⟩,⟨(R u113 Z2603 113),(R Z6002 u105 105),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z365,Z3756,(R Z7016 u105 105),Z365⟩,⟨(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57),Z5007,(R Z7769 u105 105),(R (R u25 (R (R Z1280 u9 9) u17 17) 25) u57 57)⟩,⟨Z2007,Z5513,Z2007,Z2007⟩,⟨(R u122 (R u113 Z2921 113) 122),(R (R Z6226 u10 10) u74 74),(R u122 (R u113 Z2921 113) 122),(R u122 (R u113 Z2921 113) 122)⟩⟩,⟨⟨Z634,Z4016,(R Z7152 u105 105),Z634⟩,⟨(R u85 Z1512 85),Z5129,(R u85 Z1512 85),(R u85 Z1512 85)⟩,⟨Z2225,Z5645,Z2225,Z2225⟩,⟨(R Z3127 u57 57),Z6446,(R Z3127 u57 57),(R Z3127 u57 57)⟩⟩,⟨⟨Z894,Z4735,Z7301,Z894⟩,⟨(R u96 Z1649 96),Z5259,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2364 48),Z5766,(R u48 Z2364 48),(R u48 Z2364 48)⟩,⟨Z3337,Z6738,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3433,(R Z6772 u105 105),(R u65 Z27 65)⟩,⟨Z980,Z4778,(R Z7363 u105 105),Z980⟩,⟨(R (R Z1736 u2 2) u50 50),Z5304,(R (R Z1736 u2 2) u50 50),(R (R Z1736 u2 2) u50 50)⟩,⟨(R u48 Z2410 48),Z5817,(R u48 Z2410 48),(R u48 Z2410 48)⟩⟩,⟨⟨(R Z268 u2 2),Z3633,Z6919,(R Z268 u2 2)⟩,⟨(R u118 Z1139 118),Z4945,Z7544,(R u118 Z1139 118)⟩,⟨Z1885,Z5411,Z1885,Z1885⟩,⟨Z2664,Z6078,Z2664,Z2664⟩⟩,⟨⟨Z519,Z3808,Z7059,Z519⟩,⟨Z1396,Z5041,Z1396,Z1396⟩,⟨(R u48 Z2047 48),Z5573,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨Z3018,Z6292,Z3018,Z3018⟩⟩,⟨⟨Z679,Z4184,(R (R (R Z7195 u10 10) u74 74) u105 105),Z679⟩,⟨(R u96 Z1559 96),Z5160,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R u48 Z2260 48),Z5692,(R u48 Z2260 48),(R u48 Z2260 48)⟩,⟨(R Z3182 u54 54),Z6572,(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3463,Z6809,(R u65 Z127 65)⟩,⟨Z1010,Z4854,(R Z7404 u105 105),Z1010⟩,⟨(R (R Z1791 u3 3) u51 51),Z5335,(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,⟨(R u48 Z2462 48),Z5864,(R u48 Z2462 48),(R u48 Z2462 48)⟩⟩,⟨⟨Z300,Z3663,Z6950,Z300⟩,⟨(R u119 (R u85 Z1190 85) 119),Z4969,Z7599,(R u119 (R u85 Z1190 85) 119)⟩,⟨(R Z1945 u54 54),Z5436,(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R u118 (R (R Z2781 u114 114) u117 117) 118),(R Z6143 u105 105),(R u118 (R (R Z2781 u114 114) u117 117) 118),(R u118 (R (R Z2781 u114 114) u117 117) 118)⟩⟩,⟨⟨Z559,Z3861,Z7086,Z559⟩,⟨(R u32 Z1430 32),Z5066,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨(R (R Z2108 u9 9) u57 57),Z5601,(R (R Z2108 u9 9) u57 57),(R (R Z2108 u9 9) u57 57)⟩,⟨Z3049,Z6349,Z3049,Z3049⟩⟩,⟨⟨Z737,Z4352,(R (R Z7221 u10 10) u74 74),Z737⟩,⟨(R u96 Z1602 96),Z5197,(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨Z2308,Z5716,Z2308,Z2308⟩,⟨(R u119 Z3254 119),Z6624,(R u119 Z3254 119),(R u119 Z3254 119)⟩⟩⟩,⟨⟨⟨Z175,Z3527,Z6857,Z175⟩,⟨Z1034,Z4906,Z7453,Z1034⟩,⟨Z1830,Z5363,Z1830,Z1830⟩,⟨(R u112 Z2481 112),Z5973,(R u112 Z2481 112),(R u112 Z2481 112)⟩⟩,⟨⟨Z335,Z3706,Z6995,Z335⟩,⟨(R u96 Z1235 96),Z4990,Z7739,(R u96 Z1235 96)⟩,⟨(R u118 Z1969 118),Z5476,(R u118 Z1969 118),(R u118 Z1969 118)⟩,⟨(R u119 (R Z2835 u117 117) 119),(R (R Z6197 u10 10) u74 74),(R u119 (R Z2835 u117 117) 119),(R u119 (R Z2835 u117 117) 119)⟩⟩,⟨⟨(R Z613 u74 74),Z3880,Z7131,(R Z613 u74 74)⟩,⟨(R u25 Z1473 25),Z5115,(R u25 Z1473 25),(R u25 Z1473 25)⟩,⟨Z2202,Z5624,Z2202,Z2202⟩,⟨Z3105,Z6412,Z3105,Z3105⟩⟩,⟨⟨Z774,Z4596,(R (R Z7270 u10 10) u74 74),Z774⟩,⟨(R u32 Z1636 32),Z5236,(R u32 Z1636 32),(R u32 Z1636 32)⟩,⟨(R Z2346 u105 105),Z5743,(R Z2346 u105 105),(R Z2346 u105 105)⟩,⟨Z3320,Z6715,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z192,Z3566,(R Z6894 u105 105),Z192⟩,⟨(R (R Z1117 u21 21) u54 54),Z4924,(R Z7494 u105 105),(R (R Z1117 u21 21) u54 54)⟩,⟨Z1860,Z5384,Z1860,Z1860⟩,⟨(R u119 (R u113 Z2613 113) 119),Z6008,(R u119 (R u113 Z2613 113) 119),(R u119 (R u113 Z2613 113) 119)⟩⟩,⟨⟨Z378,Z3761,Z7036,Z378⟩,⟨(R (R Z1333 u10 10) u58 58),Z5015,(R Z7776 u105 105),(R (R Z1333 u10 10) u58 58)⟩,⟨(R u119 Z2015 119),Z5520,(R u119 Z2015 119),(R u119 Z2015 119)⟩,⟨(R u122 Z2975 122),(R (R Z6232 u10 10) u74 74),(R u122 Z2975 122),(R u122 Z2975 122)⟩⟩,⟨⟨(R Z644 u9 9),Z4060,Z7162,(R Z644 u9 9)⟩,⟨(R u32 Z1521 32),Z5137,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2235,Z5657,Z2235,Z2235⟩,⟨Z3132,Z6535,Z3132,Z3132⟩⟩,⟨⟨Z920,Z4742,Z7312,Z920⟩,⟨(R u96 Z1653 96),Z5264,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2378 112),Z5772,(R u112 Z2378 112),(R u112 Z2378 112)⟩,⟨Z3357,Z6742,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3443,Z6787,(R u65 Z64 65)⟩,⟨(R Z986 u81 81),Z4789,(R Z7370 u105 105),(R Z986 u81 81)⟩,⟨Z1753,Z5312,Z1753,Z1753⟩,⟨(R u112 Z2430 112),Z5838,(R u112 Z2430 112),(R u112 Z2430 112)⟩⟩,⟨⟨Z286,Z3641,Z6926,Z286⟩,⟨(R (R Z1170 u21 21) u55 55),Z4953,(R Z7551 u105 105),(R (R Z1170 u21 21) u55 55)⟩,⟨Z1893,Z5416,Z1893,Z1893⟩,⟨Z2674,(R (R Z6102 u10 10) u74 74),Z2674,Z2674⟩⟩,⟨⟨(R (R Z536 u3 3) u9 9),Z3829,Z7066,(R (R Z536 u3 3) u9 9)⟩,⟨(R Z1408 u89 89),Z5049,(R Z1408 u89 89),(R Z1408 u89 89)⟩,⟨(R u112 Z2061 112),Z5579,(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨Z3026,Z6310,Z3026,Z3026⟩⟩,⟨⟨(R Z694 u10 10),Z4232,(R (R Z7202 u10 10) u74 74),(R Z694 u10 10)⟩,⟨(R u32 Z1574 32),Z5173,(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u112 Z2274 112),Z5696,(R u112 Z2274 112),(R u112 Z2274 112)⟩,⟨(R u122 (R u118 Z3201 118) 122),Z6577,(R u122 (R u118 Z3201 118) 122),(R u122 (R u118 Z3201 118) 122)⟩⟩⟩,⟨⟨⟨Z139,Z3489,Z6816,Z139⟩,⟨Z1017,Z4863,Z7413,Z1017⟩,⟨Z1812,Z5342,Z1812,Z1812⟩,⟨(R u48 Z2467 48),Z5868,(R u48 Z2467 48),(R u48 Z2467 48)⟩⟩,⟨⟨Z308,Z3671,Z6957,Z308⟩,⟨(R u119 Z1194 119),Z4973,Z7606,(R u119 Z1194 119)⟩,⟨Z1951,Z5442,Z1951,Z1951⟩,⟨(R u118 (R (R Z2785 u114 114) u117 117) 118),Z6162,(R u118 (R (R Z2785 u114 114) u117 117) 118),(R u118 (R (R Z2785 u114 114) u117 117) 118)⟩⟩,⟨⟨Z563,Z3866,Z7093,Z563⟩,⟨(R u96 Z1444 96),Z5070,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2141,Z5608,Z2141,Z2141⟩,⟨(R Z3074 u58 58),Z6363,(R Z3074 u58 58),(R Z3074 u58 58)⟩⟩,⟨⟨Z747,Z4436,(R (R Z7249 u10 10) u74 74),Z747⟩,⟨(R u96 Z1606 96),Z5203,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨Z2315,Z5725,Z2315,Z2315⟩,⟨Z3264,(R Z6646 u105 105),Z3264,Z3264⟩⟩⟩,⟨⟨⟨Z180,Z3533,(R Z6867 u105 105),Z180⟩,⟨Z1038,Z4911,Z7460,Z1038⟩,⟨Z1843,Z5370,Z1843,Z1843⟩,⟨(R u112 Z2485 112),Z5980,(R u112 Z2485 112),(R u112 Z2485 112)⟩⟩,⟨⟨(R Z348 u69 69),Z3715,(R Z7002 u105 105),(R Z348 u69 69)⟩,⟨(R u96 Z1242 96),Z4995,Z7746,(R u96 Z1242 96)⟩,⟨Z1990,Z5489,Z1990,Z1990⟩,⟨Z2840,(R (R Z6202 u10 10) u74 74),Z2840,Z2840⟩⟩,⟨⟨Z618,Z3884,(R Z7138 u105 105),Z618⟩,⟨(R u25 Z1485 25),Z5119,(R u25 Z1485 25),(R u25 Z1485 25)⟩,⟨Z2206,Z5631,Z2206,Z2206⟩,⟨Z3113,(R Z6422 u105 105),Z3113,Z3113⟩⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4676,(R (R (R Z7277 u10 10) u74 74) u105 105),(R u48 (R u32 Z793 32) 48)⟩,⟨(R u32 Z1640 32),Z5242,(R u32 Z1640 32),(R u32 Z1640 32)⟩,⟨(R u48 Z2350 48),Z5747,(R u48 Z2350 48),(R u48 Z2350 48)⟩,⟨Z3324,Z6723,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u1 Z201 1),Z3591,(R (R Z6901 u10 10) u74 74),(R u1 Z201 1)⟩,⟨(R u85 Z1124 85),Z4929,Z7523,(R u85 Z1124 85)⟩,⟨Z1866,Z5391,Z1866,Z1866⟩,⟨(R u113 Z2617 113),(R (R Z6034 u10 10) u74 74),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z385,Z3765,(R (R Z7040 u10 10) u74 74),Z385⟩,⟨Z1360,Z5022,Z7786,Z1360⟩,⟨(R u119 Z2019 119),Z5537,(R u119 Z2019 119),(R u119 Z2019 119)⟩,⟨(R u122 Z2985 122),Z6244,(R u122 Z2985 122),(R u122 Z2985 122)⟩⟩,⟨⟨Z650,Z4104,(R (R Z7178 u10 10) u74 74),Z650⟩,⟨(R u32 Z1531 32),Z5143,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨(R Z2239 u105 105),Z5665,(R Z2239 u105 105),(R Z2239 u105 105)⟩,⟨Z3143,(R Z6542 u105 105),Z3143,Z3143⟩⟩,⟨⟨(R (R Z933 u81 81) u114 114),Z4748,Z7323,(R (R Z933 u81 81) u114 114)⟩,⟨(R u96 Z1657 96),Z5269,(R u96 Z1657 96),(R u96 Z1657 96)⟩,⟨(R u112 Z2388 112),Z5777,(R u112 Z2388 112),(R u112 Z2388 112)⟩,⟨Z3378,(R (R Z6749 u10 10) u74 74),Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3449,Z6796,(R u65 Z71 65)⟩,⟨Z991,Z4816,(R Z7377 u105 105),Z991⟩,⟨(R Z1761 u114 114),Z5320,(R Z1761 u114 114),(R Z1761 u114 114)⟩,⟨(R u112 Z2434 112),Z5846,(R u112 Z2434 112),(R u112 Z2434 112)⟩⟩,⟨⟨Z290,Z3647,Z6936,Z290⟩,⟨(R u85 Z1177 85),Z4958,Z7588,(R u85 Z1177 85)⟩,⟨Z1899,Z5422,Z1899,Z1899⟩,⟨(R Z2678 u114 114),Z6118,(R Z2678 u114 114),(R Z2678 u114 114)⟩⟩,⟨⟨Z542,Z3852,Z7072,Z542⟩,⟨(R Z1412 u89 89),Z5057,(R Z1412 u89 89),(R Z1412 u89 89)⟩,⟨(R u112 Z2070 112),Z5589,(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨Z3032,Z6318,Z3032,Z3032⟩⟩,⟨⟨Z706,Z4268,(R (R (R Z7208 u10 10) u74 74) u105 105),Z706⟩,⟨(R u32 Z1578 32),Z5183,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u112 Z2281 112),Z5705,(R u112 Z2281 112),(R u112 Z2281 112)⟩,⟨(R Z3235 u55 55),Z6596,(R Z3235 u55 55),(R Z3235 u55 55)⟩⟩⟩,⟨⟨⟨Z160,Z3498,Z6842,Z160⟩,⟨Z1022,Z4883,Z7421,Z1022⟩,⟨Z1817,Z5346,Z1817,Z1817⟩,⟨(R u112 Z2473 112),Z5872,(R u112 Z2473 112),(R u112 Z2473 112)⟩⟩,⟨⟨Z315,Z3680,Z6963,Z315⟩,⟨(R u32 Z1210 32),Z4979,(R Z7616 u105 105),(R u32 Z1210 32)⟩,⟨(R u118 Z1956 118),Z5462,(R u118 Z1956 118),(R u118 Z1956 118)⟩,⟨(R u119 Z2821 119),(R (R Z6170 u10 10) u74 74),(R u119 Z2821 119),(R u119 Z2821 119)⟩⟩,⟨⟨(R Z588 u10 10),Z3872,Z7099,(R Z588 u10 10)⟩,⟨(R u96 Z1451 96),Z5079,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R (R Z2162 u10 10) u58 58),Z5612,(R (R Z2162 u10 10) u58 58),(R (R Z2162 u10 10) u58 58)⟩,⟨(R u122 Z3081 122),Z6377,(R u122 Z3081 122),(R u122 Z3081 122)⟩⟩,⟨⟨Z763,Z4492,(R (R Z7256 u10 10) u74 74),Z763⟩,⟨(R u32 Z1627 32),Z5217,(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨Z2335,Z5731,Z2335,Z2335⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z6652 u105 105),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩⟩,⟨⟨⟨Z184,Z3542,Z6883,Z184⟩,⟨(R u85 Z1070 85),Z4915,(R Z7472 u105 105),(R u85 Z1070 85)⟩,⟨Z1847,Z5374,Z1847,Z1847⟩,⟨(R u113 Z2513 113),Z5992,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z353,Z3733,(R Z7009 u105 105),Z353⟩,⟨Z1250,Z5001,(R Z7753 u105 105),Z1250⟩,⟨(R Z2001 u55 55),Z5501,(R Z2001 u55 55),(R Z2001 u55 55)⟩,⟨(R u119 (R u118 Z2867 118) 119),(R (R Z6209 u10 10) u74 74),(R u119 (R u118 Z2867 118) 119),(R u119 (R u118 Z2867 118) 119)⟩⟩,⟨⟨Z627,Z3984,(R Z7145 u105 105),Z627⟩,⟨Z1502,Z5125,Z1502,Z1502⟩,⟨Z2212,Z5637,Z2212,Z2212⟩,⟨Z3120,Z6428,Z3120,Z3120⟩⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4720,Z7293,(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1645 96),Z5253,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u48 Z2360 48),Z5752,(R u48 Z2360 48),(R u48 Z2360 48)⟩,⟨Z3328,(R (R Z6731 u10 10) u74 74),Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z247,Z3614,(R (R Z6907 u10 10) u74 74),Z247⟩,⟨(R u118 (R u85 Z1128 85) 118),Z4933,Z7530,(R u118 (R u85 Z1128 85) 118)⟩,⟨Z1870,Z5398,Z1870,Z1870⟩,⟨Z2647,Z6050,Z2647,Z2647⟩⟩,⟨⟨Z401,Z3773,(R (R (R Z7046 u10 10) u74 74) u105 105),Z401⟩,⟨(R u25 Z1374 25),Z5028,(R Z7802 u105 105),(R u25 Z1374 25)⟩,⟨(R u119 Z2023 119),Z5547,(R u119 Z2023 119),(R u119 Z2023 119)⟩,⟨(R u122 (R Z2994 u114 114) 122),(R Z6267 u105 105),(R u122 (R Z2994 u114 114) 122),(R u122 (R Z2994 u114 114) 122)⟩⟩,⟨⟨Z660,Z4147,(R (R Z7182 u10 10) u74 74),Z660⟩,⟨(R u32 Z1535 32),Z5147,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨(R u48 Z2243 48),Z5670,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R Z3152 u117 117),Z6546,(R Z3152 u117 117),(R Z3152 u117 117)⟩⟩,⟨⟨(R (R Z958 u17 17) u51 51),Z4758,Z7331,(R (R Z958 u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1678 1) 49),Z5280,(R u49 (R u1 Z1678 1) 49),(R u49 (R u1 Z1678 1) 49)⟩,⟨(R u48 Z2402 48),Z5784,(R u48 Z2402 48),(R u48 Z2402 48)⟩,⟨Z3395,(R (R Z6755 u10 10) u74 74),Z3395,Z3395⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3428,(R (R Z6763 u10 10) u74 74),(R u65 Z21 65)⟩,⟨Z968,Z4774,Z7360,Z968⟩,⟨Z1712,Z5297,Z1712,Z1712⟩,⟨(R u48 Z2407 48),Z5805,(R u48 Z2407 48),(R u48 Z2407 48)⟩⟩,⟨⟨Z262,Z3619,(R (R Z6915 u10 10) u74 74),Z262⟩,⟨(R u118 Z1134 118),Z4942,Z7538,(R u118 Z1134 118)⟩,⟨Z1879,Z5408,Z1879,Z1879⟩,⟨(R (R Z2652 u50 50) u51 51),Z6071,(R (R Z2652 u50 50) u51 51),(R (R Z2652 u50 50) u51 51)⟩⟩,⟨⟨(R (R (R Z455 u74 74) u89 89) u105 105),Z3800,Z7054,(R (R (R Z455 u74 74) u89 89) u105 105)⟩,⟨Z1385,Z5036,(R Z7822 u105 105),Z1385⟩,⟨(R u48 Z2041 48),Z5567,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3005,Z6285,Z3005,Z3005⟩⟩,⟨⟨(R Z669 u69 69),Z4168,(R (R Z7192 u10 10) u74 74),(R Z669 u69 69)⟩,⟨(R u96 Z1556 96),Z5156,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R u48 Z2254 48),Z5685,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3158,Z6565,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3458,Z6804,(R u65 Z118 65)⟩,⟨Z999,Z4839,Z7401,Z999⟩,⟨(R Z1787 u3 3),Z5332,(R Z1787 u3 3),(R Z1787 u3 3)⟩,⟨(R u48 Z2458 48),Z5859,(R u48 Z2458 48),(R u48 Z2458 48)⟩⟩,⟨⟨(R Z296 u69 69),Z3658,Z6945,(R Z296 u69 69)⟩,⟨(R u119 (R u85 Z1187 85) 119),Z4966,Z7596,(R u119 (R u85 Z1187 85) 119)⟩,⟨Z1924,Z5433,Z1924,Z1924⟩,⟨(R u118 Z2775 118),Z6138,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z550,Z3858,Z7081,Z550⟩,⟨(R u32 Z1424 32),Z5063,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2084,Z5597,Z2084,Z2084⟩,⟨Z3046,Z6342,Z3046,Z3046⟩⟩,⟨⟨(R Z723 u74 74),Z4332,(R (R Z7218 u10 10) u74 74),(R Z723 u74 74)⟩,⟨(R u96 Z1599 96),Z5192,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨Z2295,Z5713,Z2295,Z2295⟩,⟨(R u119 Z3251 119),Z6605,(R u119 Z3251 119),(R u119 Z3251 119)⟩⟩⟩,⟨⟨⟨Z172,Z3506,Z6850,Z172⟩,⟨Z1029,Z4903,Z7447,Z1029⟩,⟨Z1822,Z5359,Z1822,Z1822⟩,⟨(R u112 Z2478 112),(R (R Z5962 u10 10) u74 74),(R u112 Z2478 112),(R u112 Z2478 112)⟩⟩,⟨⟨(R Z326 u3 3),Z3701,Z6992,(R Z326 u3 3)⟩,⟨(R u32 Z1221 32),Z4985,Z7733,(R u32 Z1221 32)⟩,⟨(R u118 Z1962 118),Z5472,(R u118 Z1962 118),(R u118 Z1962 118)⟩,⟨(R u119 Z2832 119),(R (R Z6184 u10 10) u74 74),(R u119 Z2832 119),(R u119 Z2832 119)⟩⟩,⟨⟨Z601,Z3877,Z7128,Z601⟩,⟨Z1463,Z5100,Z1463,Z1463⟩,⟨Z2191,Z5619,Z2191,Z2191⟩,⟨(R u122 Z3093 122),Z6400,(R u122 Z3093 122),(R u122 Z3093 122)⟩⟩,⟨⟨Z771,Z4568,(R (R Z7264 u10 10) u74 74),Z771⟩,⟨(R u32 Z1632 32),Z5229,(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R Z2343 u105 105),Z5738,(R Z2343 u105 105),(R Z2343 u105 105)⟩,⟨Z3317,Z6712,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z189,Z3560,Z6891,Z189⟩,⟨(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117),Z4921,Z7491,(R (R u85 (R (R Z1094 u69 69) u81 81) 85) u117 117)⟩,⟨Z1854,Z5381,Z1854,Z1854⟩,⟨(R u113 Z2604 113),(R Z6004 u105 105),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z366,Z3758,(R Z7020 u105 105),Z366⟩,⟨Z1307,Z5012,Z7770,Z1307⟩,⟨(R u119 Z2009 119),Z5514,(R u119 Z2009 119),(R u119 Z2009 119)⟩,⟨(R u122 (R u113 Z2924 113) 122),(R (R Z6227 u10 10) u74 74),(R u122 (R u113 Z2924 113) 122),(R u122 (R u113 Z2924 113) 122)⟩⟩,⟨⟨Z638,Z4024,(R Z7156 u105 105),Z638⟩,⟨(R Z1515 u89 89),Z5132,(R Z1515 u89 89),(R Z1515 u89 89)⟩,⟨Z2232,Z5646,Z2232,Z2232⟩,⟨(R Z3128 u57 57),Z6448,(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4736,Z7305,(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1650 96),Z5261,(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u112 Z2375 112),Z5767,(R u112 Z2375 112),(R u112 Z2375 112)⟩,⟨Z3339,Z6739,Z3339,Z3339⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3434,Z6779,(R u65 Z32 65)⟩,⟨(R Z983 u81 81),Z4779,Z7364,(R Z983 u81 81)⟩,⟨(R (R Z1737 u2 2) u50 50),Z5305,(R (R Z1737 u2 2) u50 50),(R (R Z1737 u2 2) u50 50)⟩,⟨(R u48 Z2411 48),Z5822,(R u48 Z2411 48),(R u48 Z2411 48)⟩⟩,⟨⟨(R Z270 u2 2),Z3635,Z6922,(R Z270 u2 2)⟩,⟨(R u118 Z1140 118),Z4946,Z7545,(R u118 Z1140 118)⟩,⟨Z1886,Z5413,Z1886,Z1886⟩,⟨Z2671,Z6080,Z2671,Z2671⟩⟩,⟨⟨Z522,Z3823,Z7060,Z522⟩,⟨Z1403,Z5042,Z1403,Z1403⟩,⟨(R u48 Z2048 48),Z5574,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R (R Z3021 u51 51) u57 57),Z6296,(R (R Z3021 u51 51) u57 57),(R (R Z3021 u51 51) u57 57)⟩⟩,⟨⟨Z680,Z4211,(R (R Z7196 u10 10) u74 74),Z680⟩,⟨(R u96 Z1561 96),Z5163,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2261 48),Z5693,(R u48 Z2261 48),(R u48 Z2261 48)⟩,⟨(R (R Z3184 u54 54) u58 58),(R Z6573 u105 105),(R (R Z3184 u54 54) u58 58),(R (R Z3184 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3465,Z6810,(R u65 Z128 65)⟩,⟨Z1014,Z4859,Z7405,Z1014⟩,⟨Z1796,Z5336,Z1796,Z1796⟩,⟨(R u48 Z2463 48),Z5865,(R u48 Z2463 48),(R u48 Z2463 48)⟩⟩,⟨⟨Z302,Z3665,Z6951,Z302⟩,⟨Z1191,Z4970,Z7603,Z1191⟩,⟨Z1946,Z5437,Z1946,Z1946⟩,⟨(R u118 (R (R Z2782 u114 114) u117 117) 118),(R Z6144 u105 105),(R u118 (R (R Z2782 u114 114) u117 117) 118),(R u118 (R (R Z2782 u114 114) u117 117) 118)⟩⟩,⟨⟨Z560,Z3862,Z7087,Z560⟩,⟨(R u32 Z1431 32),Z5067,(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R (R Z2109 u9 9) u57 57),Z5602,(R (R Z2109 u9 9) u57 57),(R (R Z2109 u9 9) u57 57)⟩,⟨Z3050,Z6350,Z3050,Z3050⟩⟩,⟨⟨Z739,Z4404,(R (R Z7225 u10 10) u74 74),Z739⟩,⟨(R u96 Z1603 96),Z5198,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨Z2312,Z5718,Z2312,Z2312⟩,⟨(R u119 Z3255 119),Z6628,(R u119 Z3255 119),(R u119 Z3255 119)⟩⟩⟩,⟨⟨⟨Z176,Z3528,Z6861,Z176⟩,⟨Z1035,Z4907,(R Z7454 u105 105),Z1035⟩,⟨Z1831,Z5365,Z1831,Z1831⟩,⟨(R u112 Z2482 112),Z5974,(R u112 Z2482 112),(R u112 Z2482 112)⟩⟩,⟨⟨Z344,Z3708,Z6999,Z344⟩,⟨(R u96 Z1236 96),Z4992,Z7740,(R u96 Z1236 96)⟩,⟨(R u118 Z1970 118),Z5480,(R u118 Z1970 118),(R u118 Z1970 118)⟩,⟨(R u119 (R Z2836 u117 117) 119),(R (R Z6198 u10 10) u74 74),(R u119 (R Z2836 u117 117) 119),(R u119 (R Z2836 u117 117) 119)⟩⟩,⟨⟨(R Z614 u74 74),Z3881,Z7135,(R Z614 u74 74)⟩,⟨(R u25 Z1478 25),Z5116,(R u25 Z1478 25),(R u25 Z1478 25)⟩,⟨Z2203,Z5625,Z2203,Z2203⟩,⟨Z3107,Z6414,Z3107,Z3107⟩⟩,⟨⟨Z775,Z4632,(R (R Z7271 u10 10) u74 74),Z775⟩,⟨(R u32 Z1637 32),Z5238,(R u32 Z1637 32),(R u32 Z1637 32)⟩,⟨(R Z2347 u105 105),Z5744,(R Z2347 u105 105),(R Z2347 u105 105)⟩,⟨Z3321,Z6717,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z193,Z3569,Z6895,Z193⟩,⟨(R (R Z1119 u21 21) u54 54),Z4926,Z7495,(R (R Z1119 u21 21) u54 54)⟩,⟨Z1863,Z5385,Z1863,Z1863⟩,⟨(R u119 (R u113 Z2614 113) 119),Z6022,(R u119 (R u113 Z2614 113) 119),(R u119 (R u113 Z2614 113) 119)⟩⟩,⟨⟨Z379,Z3762,(R (R Z7037 u10 10) u74 74),Z379⟩,⟨(R u122 Z1348 122),Z5016,(R Z7780 u105 105),(R u122 Z1348 122)⟩,⟨Z2016,Z5526,Z2016,Z2016⟩,⟨(R u122 Z2978 122),Z6234,(R u122 Z2978 122),(R u122 Z2978 122)⟩⟩,⟨⟨Z645,Z4084,Z7172,Z645⟩,⟨(R u32 Z1522 32),Z5138,(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨(R Z2236 u105 105),Z5658,(R Z2236 u105 105),(R Z2236 u105 105)⟩,⟨Z3135,Z6536,Z3135,Z3135⟩⟩,⟨⟨Z921,Z4744,(R Z7313 u105 105),Z921⟩,⟨(R u96 Z1654 96),Z5265,(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u112 Z2385 112),Z5773,(R u112 Z2385 112),(R u112 Z2385 112)⟩,⟨Z3359,Z6746,Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3445,Z6791,(R u65 Z65 65)⟩,⟨(R Z988 u81 81),Z4798,Z7371,(R Z988 u81 81)⟩,⟨Z1756,Z5317,Z1756,Z1756⟩,⟨(R u112 Z2431 112),Z5841,(R u112 Z2431 112),(R u112 Z2431 112)⟩⟩,⟨⟨Z287,Z3642,Z6930,Z287⟩,⟨(R (R Z1172 u21 21) u55 55),Z4955,Z7555,(R (R Z1172 u21 21) u55 55)⟩,⟨Z1894,Z5417,Z1894,Z1894⟩,⟨(R Z2675 u114 114),Z6110,(R Z2675 u114 114),(R Z2675 u114 114)⟩⟩,⟨⟨(R (R Z538 u3 3) u9 9),Z3830,Z7067,(R (R Z538 u3 3) u9 9)⟩,⟨(R Z1409 u89 89),Z5050,(R Z1409 u89 89),(R Z1409 u89 89)⟩,⟨(R u112 Z2064 112),Z5581,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3028,Z6312,Z3028,Z3028⟩⟩,⟨⟨Z695,Z4236,(R (R Z7205 u10 10) u74 74),Z695⟩,⟨(R u32 Z1575 32),Z5176,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u112 Z2275 112),Z5700,(R u112 Z2275 112),(R u112 Z2275 112)⟩,⟨(R u122 (R u118 Z3202 118) 122),Z6578,(R u122 (R u118 Z3202 118) 122),(R u122 (R u118 Z3202 118) 122)⟩⟩⟩,⟨⟨⟨Z141,Z3493,Z6817,Z141⟩,⟨Z1018,Z4867,Z7415,Z1018⟩,⟨Z1813,Z5343,Z1813,Z1813⟩,⟨(R u48 Z2469 48),Z5869,(R u48 Z2469 48),(R u48 Z2469 48)⟩⟩,⟨⟨Z309,Z3672,Z6958,Z309⟩,⟨(R u32 Z1203 32),Z4974,Z7610,(R u32 Z1203 32)⟩,⟨(R u118 Z1953 118),Z5455,(R u118 Z1953 118),(R u118 Z1953 118)⟩,⟨(R u119 Z2818 119),Z6164,(R u119 Z2818 119),(R u119 Z2818 119)⟩⟩,⟨⟨Z564,Z3868,Z7094,Z564⟩,⟨(R u96 Z1445 96),Z5071,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2157 u58 58),Z5609,(R Z2157 u58 58),(R Z2157 u58 58)⟩,⟨(R Z3075 u58 58),Z6368,(R Z3075 u58 58),(R Z3075 u58 58)⟩⟩,⟨⟨Z748,Z4444,(R (R (R Z7250 u10 10) u74 74) u105 105),Z748⟩,⟨(R u96 Z1607 96),Z5211,(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨Z2319,Z5727,Z2319,Z2319⟩,⟨(R u48 (R u32 Z3274 32) 48),(R Z6648 u105 105),(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩⟩,⟨⟨⟨Z181,Z3534,(R Z6868 u105 105),Z181⟩,⟨Z1039,Z4912,Z7462,Z1039⟩,⟨Z1844,Z5371,Z1844,Z1844⟩,⟨(R u112 Z2487 112),Z5989,(R u112 Z2487 112),(R u112 Z2487 112)⟩⟩,⟨⟨(R Z349 u69 69),Z3716,Z7003,(R Z349 u69 69)⟩,⟨(R u96 Z1244 96),Z4996,Z7747,(R u96 Z1244 96)⟩,⟨Z1992,Z5492,Z1992,Z1992⟩,⟨(R (R Z2864 u54 54) u55 55),(R (R Z6204 u10 10) u74 74),(R (R Z2864 u54 54) u55 55),(R (R Z2864 u54 54) u55 55)⟩⟩,⟨⟨Z620,Z3885,Z7139,Z620⟩,⟨(R Z1490 u21 21),Z5120,(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨Z2208,Z5632,Z2208,Z2208⟩,⟨Z3114,(R Z6424 u105 105),Z3114,Z3114⟩⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4688,(R (R Z7281 u10 10) u74 74),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1642 32),Z5247,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u48 Z2351 48),Z5748,(R u48 Z2351 48),(R u48 Z2351 48)⟩,⟨Z3325,(R Z6724 u105 105),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u1 Z205 1),Z3594,(R (R Z6902 u10 10) u74 74),(R u1 Z205 1)⟩,⟨(R u118 (R u85 Z1125 85) 118),Z4930,(R Z7524 u105 105),(R u118 (R u85 Z1125 85) 118)⟩,⟨Z1867,Z5395,Z1867,Z1867⟩,⟨Z2628,Z6042,Z2628,Z2628⟩⟩,⟨⟨Z391,Z3767,(R (R Z7043 u10 10) u74 74),Z391⟩,⟨(R u25 Z1362 25),Z5023,Z7796,(R u25 Z1362 25)⟩,⟨(R u119 Z2020 119),Z5542,(R u119 Z2020 119),(R u119 Z2020 119)⟩,⟨(R u122 Z2988 122),Z6258,(R u122 Z2988 122),(R u122 Z2988 122)⟩⟩,⟨⟨Z651,Z4116,(R (R Z7179 u10 10) u74 74),Z651⟩,⟨(R u32 Z1532 32),Z5144,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2240,Z5667,Z2240,Z2240⟩,⟨Z3144,(R Z6543 u105 105),Z3144,Z3144⟩⟩,⟨⟨(R (R Z934 u81 81) u114 114),Z4749,(R Z7325 u105 105),(R (R Z934 u81 81) u114 114)⟩,⟨(R u96 Z1658 96),Z5270,(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u112 Z2389 112),Z5779,(R u112 Z2389 112),(R u112 Z2389 112)⟩,⟨Z3384,(R (R Z6750 u10 10) u74 74),Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R Z87 u74 74),Z3451,Z6797,(R Z87 u74 74)⟩,⟨Z992,Z4821,(R Z7381 u105 105),Z992⟩,⟨(R Z1762 u114 114),Z5321,(R Z1762 u114 114),(R Z1762 u114 114)⟩,⟨(R u112 Z2435 112),Z5852,(R u112 Z2435 112),(R u112 Z2435 112)⟩⟩,⟨⟨Z292,Z3649,Z6937,Z292⟩,⟨(R u119 (R u85 Z1178 85) 119),Z4959,Z7589,(R u119 (R u85 Z1178 85) 119)⟩,⟨(R Z1919 u69 69),Z5423,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R Z2680 u114 114),Z6120,(R Z2680 u114 114),(R Z2680 u114 114)⟩⟩,⟨⟨Z544,Z3854,Z7073,Z544⟩,⟨Z1413,Z5058,Z1413,Z1413⟩,⟨(R u112 Z2071 112),Z5590,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3035,(R Z6322 u105 105),Z3035,Z3035⟩⟩,⟨⟨(R Z718 u74 74),Z4276,(R (R Z7209 u10 10) u74 74),(R Z718 u74 74)⟩,⟨(R u32 Z1579 32),Z5184,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u112 Z2285 112),Z5706,(R u112 Z2285 112),(R u112 Z2285 112)⟩,⟨(R Z3236 u55 55),Z6598,(R Z3236 u55 55),(R Z3236 u55 55)⟩⟩⟩,⟨⟨⟨Z161,Z3500,Z6846,Z161⟩,⟨Z1023,Z4884,Z7422,Z1023⟩,⟨Z1818,Z5353,Z1818,Z1818⟩,⟨(R u112 Z2474 112),Z5879,(R u112 Z2474 112),(R u112 Z2474 112)⟩⟩,⟨⟨Z316,Z3684,(R Z6964 u105 105),Z316⟩,⟨(R u32 Z1212 32),Z4981,(R Z7617 u105 105),(R u32 Z1212 32)⟩,⟨Z1957,Z5464,Z1957,Z1957⟩,⟨(R u119 Z2822 119),(R (R Z6174 u10 10) u74 74),(R u119 Z2822 119),(R u119 Z2822 119)⟩⟩,⟨⟨Z590,Z3873,(R Z7100 u105 105),Z590⟩,⟨(R u96 Z1452 96),Z5089,(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u122 Z2176 122),Z5615,(R u122 Z2176 122),(R u122 Z2176 122)⟩,⟨(R u122 Z3082 122),Z6378,(R u122 Z3082 122),(R u122 Z3082 122)⟩⟩,⟨⟨Z764,Z4496,(R (R Z7257 u10 10) u74 74),Z764⟩,⟨(R u32 Z1628 32),Z5220,(R u32 Z1628 32),(R u32 Z1628 32)⟩,⟨Z2336,Z5732,Z2336,Z2336⟩,⟨(R u112 (R u96 Z3300 96) 112),Z6668,(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩⟩,⟨⟨⟨Z185,Z3543,(R (R Z6884 u10 10) u74 74),Z185⟩,⟨(R u85 (R (R Z1089 u69 69) u81 81) 85),Z4916,(R Z7473 u105 105),(R u85 (R (R Z1089 u69 69) u81 81) 85)⟩,⟨Z1848,Z5375,Z1848,Z1848⟩,⟨(R u113 Z2518 113),Z5994,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z354,Z3735,Z7010,Z354⟩,⟨(R u25 Z1255 25),Z5002,Z7757,(R u25 Z1255 25)⟩,⟨(R Z2002 u55 55),Z5508,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨(R u119 (R u118 Z2869 118) 119),(R (R Z6210 u10 10) u74 74),(R u119 (R u118 Z2869 118) 119),(R u119 (R u118 Z2869 118) 119)⟩⟩,⟨⟨Z628,Z3988,Z7146,Z628⟩,⟨(R u85 Z1506 85),Z5126,(R u85 Z1506 85),(R u85 Z1506 85)⟩,⟨Z2214,Z5638,Z2214,Z2214⟩,⟨Z3121,Z6442,Z3121,Z3121⟩⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4732,Z7297,(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1646 96),Z5255,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u48 Z2361 48),Z5754,(R u48 Z2361 48),(R u48 Z2361 48)⟩,⟨Z3331,Z6732,Z3331,Z3331⟩⟩⟩,⟨⟨⟨Z249,Z3615,(R (R Z6908 u10 10) u74 74),Z249⟩,⟨(R u85 Z1129 85),Z4934,Z7531,(R u85 Z1129 85)⟩,⟨Z1871,Z5402,Z1871,Z1871⟩,⟨Z2648,Z6062,Z2648,Z2648⟩⟩,⟨⟨Z403,Z3774,(R (R Z7047 u10 10) u74 74),Z403⟩,⟨(R u25 Z1375 25),Z5029,Z7806,(R u25 Z1375 25)⟩,⟨Z2025,Z5548,Z2025,Z2025⟩,⟨(R u122 (R Z2996 u114 114) 122),(R Z6268 u105 105),(R u122 (R Z2996 u114 114) 122),(R u122 (R Z2996 u114 114) 122)⟩⟩,⟨⟨Z663,Z4148,(R (R Z7186 u10 10) u74 74),Z663⟩,⟨(R u96 Z1546 96),Z5148,(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨(R u48 Z2247 48),Z5671,(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R Z3153 u117 117),Z6547,(R Z3153 u117 117),(R Z3153 u117 117)⟩⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),Z4768,Z7353,(R (R (R Z959 u3 3) u17 17) u51 51)⟩,⟨(R u49 (R u1 Z1679 1) 49),Z5287,(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,⟨(R u48 Z2403 48),Z5785,(R u48 Z2403 48),(R u48 Z2403 48)⟩,⟨Z3397,(R (R Z6756 u10 10) u74 74),Z3397,Z3397⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3430,Z6765,(R u65 Z23 65)⟩,⟨Z970,Z4775,Z7361,Z970⟩,⟨Z1723,Z5298,Z1723,Z1723⟩,⟨(R u48 Z2408 48),Z5809,(R u48 Z2408 48),(R u48 Z2408 48)⟩⟩,⟨⟨Z263,Z3620,(R (R Z6916 u10 10) u74 74),Z263⟩,⟨(R u118 Z1137 118),Z4943,(R Z7539 u105 105),(R u118 Z1137 118)⟩,⟨Z1880,Z5409,Z1880,Z1880⟩,⟨(R Z2653 u51 51),(R Z6074 u105 105),(R Z2653 u51 51),(R Z2653 u51 51)⟩⟩,⟨⟨Z512,Z3801,Z7055,Z512⟩,⟨Z1394,Z5037,(R Z7832 u105 105),Z1394⟩,⟨(R u48 Z2044 48),Z5570,(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨Z3006,Z6286,Z3006,Z3006⟩⟩,⟨⟨(R Z670 u69 69),Z4171,(R (R Z7193 u10 10) u74 74),(R Z670 u69 69)⟩,⟨(R u96 Z1557 96),Z5158,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R u48 Z2255 48),Z5687,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨(R (R Z3179 u54 54) u58 58),Z6566,(R (R Z3179 u54 54) u58 58),(R (R Z3179 u54 54) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3460,Z6805,(R u65 Z125 65)⟩,⟨Z1001,Z4843,Z7402,Z1001⟩,⟨(R (R Z1788 u3 3) u51 51),Z5333,(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,⟨(R u48 Z2460 48),Z5862,(R u48 Z2460 48),(R u48 Z2460 48)⟩⟩,⟨⟨(R Z297 u69 69),Z3660,Z6946,(R Z297 u69 69)⟩,⟨(R u85 Z1188 85),Z4967,Z7597,(R u85 Z1188 85)⟩,⟨Z1931,Z5434,Z1931,Z1931⟩,⟨(R u118 Z2776 118),Z6139,(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨Z551,Z3859,Z7082,Z551⟩,⟨(R u32 Z1425 32),Z5064,(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨(R Z2105 u9 9),Z5598,(R Z2105 u9 9),(R Z2105 u9 9)⟩,⟨Z3047,Z6344,Z3047,Z3047⟩⟩,⟨⟨Z724,Z4336,(R (R Z7219 u10 10) u74 74),Z724⟩,⟨(R u96 Z1600 96),Z5194,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨Z2301,Z5714,Z2301,Z2301⟩,⟨(R u119 Z3252 119),Z6608,(R u119 Z3252 119),(R u119 Z3252 119)⟩⟩⟩,⟨⟨⟨Z173,Z3510,Z6854,Z173⟩,⟨Z1030,Z4904,Z7451,Z1030⟩,⟨Z1824,Z5360,Z1824,Z1824⟩,⟨(R u112 Z2479 112),Z5966,(R u112 Z2479 112),(R u112 Z2479 112)⟩⟩,⟨⟨Z332,Z3703,Z6993,Z332⟩,⟨(R u96 Z1229 96),Z4986,(R Z7734 u105 105),(R u96 Z1229 96)⟩,⟨(R u118 Z1966 118),Z5473,(R u118 Z1966 118),(R u118 Z1966 118)⟩,⟨(R u119 Z2833 119),(R (R Z6194 u10 10) u74 74),(R u119 Z2833 119),(R u119 Z2833 119)⟩⟩,⟨⟨Z611,Z3878,Z7129,Z611⟩,⟨Z1466,Z5102,Z1466,Z1466⟩,⟨Z2200,Z5620,Z2200,Z2200⟩,⟨(R u122 Z3094 122),Z6409,(R u122 Z3094 122),(R u122 Z3094 122)⟩⟩,⟨⟨Z772,Z4572,(R (R (R Z7265 u10 10) u74 74) u105 105),Z772⟩,⟨(R u32 Z1633 32),Z5230,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R Z2344 u105 105),Z5741,(R Z2344 u105 105),(R Z2344 u105 105)⟩,⟨Z3318,Z6713,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z190,Z3561,Z6892,Z190⟩,⟨Z1095,Z4922,Z7492,Z1095⟩,⟨Z1856,Z5382,Z1856,Z1856⟩,⟨(R u113 Z2605 113),Z6005,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z372,Z3759,(R Z7021 u105 105),Z372⟩,⟨(R u25 Z1309 25),Z5013,Z7774,(R u25 Z1309 25)⟩,⟨Z2010,Z5515,Z2010,Z2010⟩,⟨(R u113 Z2930 113),(R (R Z6228 u10 10) u74 74),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R Z640 u9 9),Z4052,(R Z7157 u105 105),(R Z640 u9 9)⟩,⟨Z1519,Z5135,Z1519,Z1519⟩,⟨Z2233,Z5652,Z2233,Z2233⟩,⟨(R Z3130 u57 57),Z6533,(R Z3130 u57 57),(R Z3130 u57 57)⟩⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4738,Z7310,(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨(R u96 Z1651 96),Z5262,(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u112 Z2376 112),Z5768,(R u112 Z2376 112),(R u112 Z2376 112)⟩,⟨Z3351,Z6740,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u69 69) u81 81),Z3437,Z6784,(R (R (R u65 Z34 65) u69 69) u81 81)⟩,⟨(R Z984 u81 81),Z4781,Z7368,(R Z984 u81 81)⟩,⟨Z1749,Z5306,Z1749,Z1749⟩,⟨(R u112 Z2428 112),Z5826,(R u112 Z2428 112),(R u112 Z2428 112)⟩⟩,⟨⟨(R Z272 u2 2),Z3637,Z6924,(R Z272 u2 2)⟩,⟨(R u118 Z1141 118),Z4951,(R Z7546 u105 105),(R u118 Z1141 118)⟩,⟨Z1887,Z5414,Z1887,Z1887⟩,⟨Z2672,Z6094,Z2672,Z2672⟩⟩,⟨⟨Z531,Z3827,(R Z7061 u105 105),Z531⟩,⟨Z1404,Z5045,Z1404,Z1404⟩,⟨(R u48 Z2050 48),Z5575,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨(R (R Z3023 u51 51) u57 57),Z6298,(R (R Z3023 u51 51) u57 57),(R (R Z3023 u51 51) u57 57)⟩⟩,⟨⟨(R Z692 u10 10),Z4212,(R (R Z7200 u10 10) u74 74),(R Z692 u10 10)⟩,⟨Z1572,Z5164,Z1572,Z1572⟩,⟨(R u112 Z2269 112),Z5694,(R u112 Z2269 112),(R u112 Z2269 112)⟩,⟨(R u122 (R u118 Z3189 118) 122),(R Z6574 u105 105),(R u122 (R u118 Z3189 118) 122),(R u122 (R u118 Z3189 118) 122)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3467,(R Z6811 u105 105),(R u65 Z129 65)⟩,⟨Z1015,Z4861,Z7409,Z1015⟩,⟨Z1798,Z5338,Z1798,Z1798⟩,⟨(R u48 Z2464 48),Z5866,(R u48 Z2464 48),(R u48 Z2464 48)⟩⟩,⟨⟨Z303,Z3668,(R Z6952 u105 105),Z303⟩,⟨(R u119 Z1192 119),Z4971,Z7604,(R u119 Z1192 119)⟩,⟨(R Z1948 u54 54),Z5438,(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R u118 (R (R Z2783 u114 114) u117 117) 118),Z6146,(R u118 (R (R Z2783 u114 114) u117 117) 118),(R u118 (R (R Z2783 u114 114) u117 117) 118)⟩⟩,⟨⟨Z561,Z3863,(R Z7088 u105 105),Z561⟩,⟨(R u32 Z1432 32),Z5068,(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2136,Z5603,Z2136,Z2136⟩,⟨Z3051,Z6352,Z3051,Z3051⟩⟩,⟨⟨Z740,Z4431,(R (R Z7226 u10 10) u74 74),Z740⟩,⟨(R u96 Z1604 96),Z5199,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨Z2313,Z5720,Z2313,Z2313⟩,⟨Z3256,(R Z6629 u105 105),Z3256,Z3256⟩⟩⟩,⟨⟨⟨Z177,Z3530,Z6862,Z177⟩,⟨Z1036,Z4908,Z7455,Z1036⟩,⟨Z1834,Z5368,Z1834,Z1834⟩,⟨(R u112 Z2483 112),Z5977,(R u112 Z2483 112),(R u112 Z2483 112)⟩⟩,⟨⟨Z346,Z3710,Z7000,Z346⟩,⟨(R u96 Z1238 96),Z4993,(R Z7741 u105 105),(R u96 Z1238 96)⟩,⟨Z1972,Z5481,Z1972,Z1972⟩,⟨(R u119 (R Z2837 u117 117) 119),(R (R Z6199 u10 10) u74 74),(R u119 (R Z2837 u117 117) 119),(R u119 (R Z2837 u117 117) 119)⟩⟩,⟨⟨Z616,Z3882,Z7136,Z616⟩,⟨(R u25 Z1479 25),Z5117,(R u25 Z1479 25),(R u25 Z1479 25)⟩,⟨Z2204,Z5626,Z2204,Z2204⟩,⟨Z3108,Z6416,Z3108,Z3108⟩⟩,⟨⟨Z777,Z4644,(R (R (R Z7272 u10 10) u74 74) u105 105),Z777⟩,⟨(R u32 Z1638 32),Z5240,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨Z2348,Z5745,Z2348,Z2348⟩,⟨Z3322,Z6721,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u1 Z195 1),Z3579,Z6899,(R u1 Z195 1)⟩,⟨(R Z1121 u54 54),Z4927,Z7499,(R Z1121 u54 54)⟩,⟨Z1864,Z5389,Z1864,Z1864⟩,⟨(R u113 Z2615 113),Z6024,(R u113 Z2615 113),(R u113 Z2615 113)⟩⟩,⟨⟨Z380,Z3763,(R (R Z7038 u10 10) u74 74),Z380⟩,⟨(R u122 Z1351 122),Z5019,(R Z7781 u105 105),(R u122 Z1351 122)⟩,⟨(R u119 Z2017 119),Z5529,(R u119 Z2017 119),(R u119 Z2017 119)⟩,⟨(R u122 Z2979 122),Z6238,(R u122 Z2979 122),(R u122 Z2979 122)⟩⟩,⟨⟨Z647,Z4096,(R (R Z7174 u10 10) u74 74),Z647⟩,⟨(R u32 Z1523 32),Z5139,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨(R Z2237 u105 105),Z5660,(R Z2237 u105 105),(R Z2237 u105 105)⟩,⟨Z3138,Z6538,Z3138,Z3138⟩⟩,⟨⟨(R (R Z931 u81 81) u114 114),Z4745,Z7318,(R (R Z931 u81 81) u114 114)⟩,⟨(R u96 Z1655 96),Z5266,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2386 112),Z5775,(R u112 Z2386 112),(R u112 Z2386 112)⟩,⟨Z3372,Z6747,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3446,Z6792,(R u65 Z67 65)⟩,⟨Z989,Z4803,Z7375,Z989⟩,⟨(R Z1759 u114 114),Z5318,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2432 112),Z5842,(R u112 Z2432 112),(R u112 Z2432 112)⟩⟩,⟨⟨Z288,Z3644,Z6932,Z288⟩,⟨(R Z1173 u55 55),Z4956,Z7556,(R Z1173 u55 55)⟩,⟨Z1896,Z5418,Z1896,Z1896⟩,⟨(R Z2676 u114 114),Z6113,(R Z2676 u114 114),(R Z2676 u114 114)⟩⟩,⟨⟨Z539,Z3831,Z7068,Z539⟩,⟨(R Z1410 u89 89),Z5053,(R Z1410 u89 89),(R Z1410 u89 89)⟩,⟨(R u112 Z2065 112),Z5585,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨Z3030,Z6314,Z3030,Z3030⟩⟩,⟨⟨(R Z697 u10 10),Z4264,(R (R Z7206 u10 10) u74 74),(R Z697 u10 10)⟩,⟨(R u32 Z1576 32),Z5177,(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u112 Z2279 112),Z5702,(R u112 Z2279 112),(R u112 Z2279 112)⟩,⟨Z3211,Z6580,Z3211,Z3211⟩⟩⟩,⟨⟨⟨Z158,Z3495,Z6840,Z158⟩,⟨Z1019,Z4876,(R Z7416 u105 105),Z1019⟩,⟨Z1814,Z5344,Z1814,Z1814⟩,⟨(R u48 Z2471 48),Z5870,(R u48 Z2471 48),(R u48 Z2471 48)⟩⟩,⟨⟨Z310,Z3675,Z6961,Z310⟩,⟨(R u32 Z1206 32),Z4977,Z7611,(R u32 Z1206 32)⟩,⟨Z1954,Z5457,Z1954,Z1954⟩,⟨(R u119 Z2819 119),Z6166,(R u119 Z2819 119),(R u119 Z2819 119)⟩⟩,⟨⟨Z565,Z3869,Z7097,Z565⟩,⟨(R u96 Z1446 96),Z5072,(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨(R Z2158 u10 10),Z5610,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R Z3078 u58 58),(R Z6373 u105 105),(R Z3078 u58 58),(R Z3078 u58 58)⟩⟩,⟨⟨Z749,Z4452,(R (R Z7251 u10 10) u74 74),Z749⟩,⟨(R u96 Z1608 96),Z5213,(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨Z2329,Z5729,Z2329,Z2329⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z6649 u105 105),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩⟩,⟨⟨⟨Z182,Z3536,Z6872,Z182⟩,⟨Z1040,Z4913,Z7466,Z1040⟩,⟨Z1845,Z5372,Z1845,Z1845⟩,⟨(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),Z5990,(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57),(R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u57 57)⟩⟩,⟨⟨(R Z350 u69 69),Z3719,Z7007,(R Z350 u69 69)⟩,⟨(R u96 Z1245 96),Z4997,(R Z7748 u105 105),(R u96 Z1245 96)⟩,⟨Z1995,Z5493,Z1995,Z1995⟩,⟨(R Z2865 u55 55),(R (R (R Z6206 u10 10) u74 74) u105 105),(R Z2865 u55 55),(R Z2865 u55 55)⟩⟩,⟨⟨Z621,Z3886,Z7143,Z621⟩,⟨(R u85 Z1500 85),Z5121,(R u85 Z1500 85),(R u85 Z1500 85)⟩,⟨Z2209,Z5633,Z2209,Z2209⟩,⟨Z3115,Z6425,Z3115,Z3115⟩⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4704,(R (R Z7282 u10 10) u74 74),(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1643 96),Z5251,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u48 Z2352 48),Z5750,(R u48 Z2352 48),(R u48 Z2352 48)⟩,⟨Z3326,Z6729,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u1 Z207 1),Z3595,(R (R Z6903 u10 10) u74 74),(R u1 Z207 1)⟩,⟨(R u85 Z1126 85),Z4931,Z7525,(R u85 Z1126 85)⟩,⟨Z1868,Z5396,Z1868,Z1868⟩,⟨Z2645,Z6046,Z2645,Z2645⟩⟩,⟨⟨Z392,Z3769,(R (R Z7044 u10 10) u74 74),Z392⟩,⟨Z1369,Z5024,(R Z7797 u105 105),Z1369⟩,⟨Z2021,Z5543,Z2021,Z2021⟩,⟨(R u122 Z2991 122),Z6260,(R u122 Z2991 122),(R u122 Z2991 122)⟩⟩,⟨⟨Z654,Z4124,(R (R Z7180 u10 10) u74 74),Z654⟩,⟨(R u32 Z1533 32),Z5145,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨(R Z2241 u105 105),Z5668,(R Z2241 u105 105),(R Z2241 u105 105)⟩,⟨Z3147,(R Z6544 u105 105),Z3147,Z3147⟩⟩,⟨⟨Z936,Z4751,Z7326,Z936⟩,⟨(R u49 (R u1 Z1669 1) 49),Z5272,(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,⟨(R u112 Z2390 112),Z5781,(R u112 Z2390 112),(R u112 Z2390 112)⟩,⟨Z3385,(R (R Z6751 u10 10) u74 74),Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z3452,Z6798,(R u65 Z115 65)⟩,⟨Z993,Z4828,Z7387,Z993⟩,⟨(R Z1763 u114 114),Z5328,(R Z1763 u114 114),(R Z1763 u114 114)⟩,⟨(R u112 Z2436 112),Z5855,(R u112 Z2436 112),(R u112 Z2436 112)⟩⟩,⟨⟨Z293,Z3651,Z6938,Z293⟩,⟨(R u119 Z1181 119),Z4961,(R Z7590 u105 105),(R u119 Z1181 119)⟩,⟨(R (R Z1920 u69 69) u117 117),Z5424,(R (R Z1920 u69 69) u117 117),(R (R Z1920 u69 69) u117 117)⟩,⟨(R u49 Z2698 49),Z6130,(R u49 Z2698 49),(R u49 Z2698 49)⟩⟩,⟨⟨Z545,Z3855,(R Z7075 u105 105),Z545⟩,⟨(R u32 Z1414 32),Z5059,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨(R u112 Z2073 112),Z5591,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3038,(R Z6324 u105 105),Z3038,Z3038⟩⟩,⟨⟨(R Z719 u74 74),Z4280,(R (R Z7213 u10 10) u74 74),(R Z719 u74 74)⟩,⟨(R u32 Z1580 32),Z5185,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u112 Z2286 112),Z5707,(R u112 Z2286 112),(R u112 Z2286 112)⟩,⟨(R u119 Z3248 119),Z6599,(R u119 Z3248 119),(R u119 Z3248 119)⟩⟩⟩,⟨⟨⟨(R (R Z162 u2 2) u3 3),Z3501,Z6847,(R (R Z162 u2 2) u3 3)⟩,⟨Z1024,Z4887,Z7444,Z1024⟩,⟨Z1819,Z5354,Z1819,Z1819⟩,⟨(R u112 Z2475 112),(R (R Z5887 u10 10) u74 74),(R u112 Z2475 112),(R u112 Z2475 112)⟩⟩,⟨⟨Z320,Z3688,Z6965,Z320⟩,⟨(R u32 Z1215 32),Z4982,Z7621,(R u32 Z1215 32)⟩,⟨(R u118 Z1958 118),Z5465,(R u118 Z1958 118),(R u118 Z1958 118)⟩,⟨(R u119 Z2823 119),(R (R Z6178 u10 10) u74 74),(R u119 Z2823 119),(R u119 Z2823 119)⟩⟩,⟨⟨(R Z591 u10 10),Z3874,Z7101,(R Z591 u10 10)⟩,⟨(R u96 Z1456 96),Z5091,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u122 Z2179 122),Z5616,(R u122 Z2179 122),(R u122 Z2179 122)⟩,⟨Z3087,Z6380,Z3087,Z3087⟩⟩,⟨⟨Z765,Z4536,(R (R (R Z7258 u10 10) u74 74) u105 105),Z765⟩,⟨(R u32 Z1629 32),Z5225,(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨Z2337,Z5733,Z2337,Z2337⟩,⟨(R u112 (R u96 Z3306 96) 112),Z6671,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩⟩,⟨⟨⟨Z186,Z3553,Z6886,Z186⟩,⟨(R (R u85 (R Z1090 u81 81) 85) u117 117),Z4918,Z7477,(R (R u85 (R Z1090 u81 81) 85) u117 117)⟩,⟨Z1850,Z5376,Z1850,Z1850⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),Z5996,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u117 117)⟩⟩,⟨⟨Z356,Z3738,Z7014,Z356⟩,⟨(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57),Z5003,Z7758,(R (R u25 (R (R Z1278 u9 9) u17 17) 25) u57 57)⟩,⟨Z2004,Z5511,Z2004,Z2004⟩,⟨(R u119 (R u118 Z2870 118) 119),(R (R Z6211 u10 10) u74 74),(R u119 (R u118 Z2870 118) 119),(R u119 (R u118 Z2870 118) 119)⟩⟩,⟨⟨Z632,Z4011,Z7150,Z632⟩,⟨(R u85 Z1507 85),Z5127,(R u85 Z1507 85),(R u85 Z1507 85)⟩,⟨Z2223,Z5641,Z2223,Z2223⟩,⟨Z3125,Z6444,Z3125,Z3125⟩⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4733,Z7298,(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1647 96),Z5256,(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u48 Z2362 48),Z5759,(R u48 Z2362 48),(R u48 Z2362 48)⟩,⟨Z3333,Z6734,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z251,Z3616,(R (R Z6909 u10 10) u74 74),Z251⟩,⟨(R u118 (R u85 Z1130 85) 118),Z4935,(R Z7532 u105 105),(R u118 (R u85 Z1130 85) 118)⟩,⟨Z1873,Z5404,Z1873,Z1873⟩,⟨(R (R Z2649 u50 50) u51 51),Z6066,(R (R Z2649 u50 50) u51 51),(R (R Z2649 u50 50) u51 51)⟩⟩,⟨⟨Z404,Z3793,(R (R Z7051 u10 10) u74 74),Z404⟩,⟨(R u25 Z1376 25),Z5030,Z7807,(R u25 Z1376 25)⟩,⟨(R u48 Z2032 48),Z5550,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨(R u122 (R Z2997 u114 114) 122),Z6269,(R u122 (R Z2997 u114 114) 122),(R u122 (R Z2997 u114 114) 122)⟩⟩,⟨⟨(R Z665 u69 69),Z4152,(R (R Z7187 u10 10) u74 74),(R Z665 u69 69)⟩,⟨(R u96 Z1547 96),Z5150,(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨(R u48 Z2248 48),Z5678,(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R Z3155 u117 117),Z6548,(R Z3155 u117 117),(R Z3155 u117 117)⟩⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),Z4769,Z7354,(R (R (R Z960 u3 3) u17 17) u51 51)⟩,⟨(R u113 (R u65 Z1695 65) 113),Z5292,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u48 Z2404 48),Z5787,(R u48 Z2404 48),(R u48 Z2404 48)⟩,⟨Z3399,(R (R (R Z6757 u10 10) u74 74) u105 105),Z3399,Z3399⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36778 ok36778)
