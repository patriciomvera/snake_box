import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s20931 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9530425358) (lf 57349) (lf 57349)) (node (lf 104465954168982) (lf 1098969576328544294) (lf 104465954168982) (lf 104465954168982)) (lf 16443547813) (lf 1135014318145765392)) (node (node (lf 1187857) (lf 134153975529546) (lf 1187857) (lf 1187857)) (node (lf 12819292335) (lf 945863681806843972) (lf 12819292335) (lf 12819292335)) (lf 9150688575524852891828) (lf 1080962877555081268)) (node (node (lf 87421510402190) (lf 6125012669280108625942) (lf 87421510402190) (lf 87421510402190)) (lf 44535388921925) (lf 3449251) (lf 7527172402059630149686)) (node (node (lf 130304812884133) (lf 7748515301152875118618) (lf 130304812884133) (lf 130304812884133)) (lf 118211661586583) (lf 3260747) (lf 6051225685288554807304))) (node (node (node (lf 1613957) (lf 108861986488346) (lf 1613957) (lf 1613957)) (node (lf 12416622745) (lf 909818392113397798) (lf 12416622745) (lf 12416622745)) (lf 136355549610152) (lf 900809546141335580)) (node (node (lf 30238650343447) (lf 675618017350172686) (lf 30238650343447) (lf 30238650343447)) (node (lf 1630403) (lf 9003074066341757288518) (lf 1630403) (lf 1630403)) (lf 2056315) (lf 1144016570873266234)) (node (node (lf 99517413531813) (lf 747680009434742806) (lf 99517413531813) (lf 99517413531813)) (lf 113813078204559) (lf 3277083) (lf 891797397272313882)) (node (node (lf 11745419407) (lf 8707809043382299934746) (lf 11745419407) (lf 11745419407)) (lf 52232909840411) (lf 3375457) (lf 7748371176069194350600))) (node (node (node (lf 92918464454789) (lf 11140481062) (lf 92918464454789) (lf 92918464454789)) (node (lf 104466222637210) (lf 1098986069003108402) (lf 104466222637210) (lf 104466222637210)) (lf 16174932143) (lf 981874339568369694)) (node (node (lf 10330573028833030774806) (lf 7453232281387094294542) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 8412670172895966150788) (lf 1126015363751788626) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 68727732084845) (lf 1135026963804553306)) (node (node (lf 95668787273890) (lf 1098960780370280470) (lf 95668787273890) (lf 95668787273890)) (lf 1522266157846528083) (lf 3424553) (lf 137447611514998)) (node (node (lf 16174686381) (lf 9224119724561060380708) (lf 16174686381) (lf 16174686381)) (lf 138003407790235) (lf 3277173) (lf 7453367386077380771848))) (node (node (node (lf 25840603766799) (lf 16778215474) (lf 25840603766799) (lf 25840603766799)) (node (lf 12685107357) (lf 115456640434226) (lf 12685107357) (lf 12685107357)) (lf 16443662547) (lf 963864889196724268)) (node (node (lf 981886983818403978) (lf 8707745986390446866446) (lf 981886983818403978) (lf 981886983818403978)) (lf 13490512069) (lf 17114816703) (lf 9150422816960100646942)) (node (node (lf 101716168319113) (lf 7453232287984164061210) (lf 101716168319113) (lf 101716168319113)) (lf 1531287650886656068) (lf 3375425) (lf 6124958618387998687240)) (node (node (lf 12416622757) (lf 9224263839749136498724) (lf 12416622757) (lf 12416622757)) (lf 8523603999) (lf 3391869) (lf 9002956938666584981512)))) (node (node (node (node (lf 1597573) (lf 91269531746326) (lf 1597573) (lf 1597573)) (node (lf 3825655849) (lf 7453367402570055188518) (lf 3825655849) (lf 3825655849)) (lf 581671) (lf 878304192119652376)) (node (node (lf 10035389090458612408328) (lf 134154512400466) (lf 10035389090458612408328) (lf 10035389090458612408328)) (node (lf 17114325167) (lf 9224434994127162933316) (lf 17114325167) (lf 17114325167)) (lf 8121147447) (lf 837769597188259894)) (node (node (lf 270367) (lf 7748326147769501958166) (lf 270367) (lf 270367)) (lf 1495254455284244554) (lf 3178761) (lf 9372062982216054931510)) (node (node (lf 129754989985965) (lf 9224254827052323602458) (lf 129754989985965) (lf 129754989985965)) (lf 5973401685) (lf 3359055) (lf 7305604282303086018568))) (node (node (node (lf 2617319431) (lf 10335731738) (lf 2617319431) (lf 2617319431)) (node (lf 16711622809) (lf 945847189132427302) (lf 16711622809) (lf 16711622809)) (lf 68726792233005) (lf 963859940924637212)) (node (node (lf 10256777031044749778950) (lf 7231817309306648477710) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 46734412161093) (lf 1126008766682021958) (lf 46734412161093) (lf 46734412161093)) (lf 69827243499579) (lf 954875282128011340)) (node (node (lf 8412526040113556504708) (lf 7305793441184017317910) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 5436465229) (lf 3391773) (lf 882796795087323174)) (node (node (lf 3288719401) (lf 9003074042152501477402) (lf 3288719401) (lf 3288719401)) (lf 67626072629275) (lf 3490145) (lf 7231871349203642138632))) (node (node (node (lf 110512261243017) (lf 115459861659686) (lf 110512261243017) (lf 110512261243017)) (node (lf 1548349) (lf 945864778902454322) (lf 1548349) (lf 1548349)) (lf 16107815086) (lf 837761900606865448)) (node (node (lf 101165338640520) (lf 747675611388231694) (lf 101165338640520) (lf 101165338640520)) (lf 47834057990151) (lf 14020102025498824900668) (lf 1135043456478969976)) (node (node (lf 26940786663461) (lf 738675004639838234) (lf 26940786663461) (lf 26940786663461)) (lf 120410953392339) (lf 3260715) (lf 91268592222216)) (node (node (lf 32439284441139) (lf 945846087204618276) (lf 32439284441139) (lf 32439284441139)) (lf 2072795) (lf 3252619) (lf 882780301674709000))) (node (node (node (lf 43433863667727) (lf 129755526299716) (lf 43433863667727) (lf 43433863667727)) (node (lf 12684992669) (lf 1126029657402867762) (lf 12684992669) (lf 12684992669)) (lf 68727597867093) (lf 1135001675037114412)) (node (node (lf 1279055281669775386) (lf 7453376396575170412558) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 110514207752328) (lf 1056889) (lf 8855256905078282829868)) (node (node (lf 6789194545579406164104) (lf 747682208457998362) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 134704470319301) (lf 3506497) (lf 7453124191697502322696)) (node (node (lf 1098981675520925860) (lf 9224281854147646013476) (lf 1098981675520925860) (lf 1098981675520925860)) (lf 1876163) (lf 3506557) (lf 1125974681821560840)))) (node (node (node (node (lf 1089541) (lf 111060741341206) (lf 1089541) (lf 1089541)) (node (lf 8120639541) (lf 882796794349125670) (lf 8120639541) (lf 8120639541)) (lf 16712081609) (lf 1134996726496591896)) (node (node (lf 12147990681) (lf 15838658668) (lf 12147990681) (lf 12147990681)) (node (lf 1564861) (lf 8707773038774536716358) (lf 1564861) (lf 1564861)) (lf 7986667575) (lf 1144014371850010678)) (node (node (lf 1351843) (lf 6125057705276382412822) (lf 1351843) (lf 1351843)) (lf 15906480331) (lf 3490065) (lf 9371909862027747311674)) (node (node (lf 4228243495) (lf 9002902905366661087258) (lf 4228243495) (lf 4228243495)) (lf 8120901717) (lf 3277139) (lf 9002704737087451774984))) (node (node (node (lf 4764852231) (lf 107763145932836) (lf 4764852231) (lf 4764852231)) (node (lf 8254906427) (lf 9224434977634488516646) (lf 8254906427) (lf 8254906427)) (lf 1639378441399271468) (lf 1116982328255512604)) (node (node (lf 118208171548823) (lf 6125057700878335901710) (lf 118208171548823) (lf 118208171548823)) (node (lf 1459208065542299652) (lf 9003074068540780544074) (lf 1459208065542299652) (lf 1459208065542299652)) (lf 140204713140443) (lf 1144026466477916236)) (node (node (lf 3691323431) (lf 882787998256103446) (lf 3691323431) (lf 3691323431)) (lf 5436448841) (lf 3359007) (lf 1098969576328445985)) (node (node (lf 3288702993) (lf 9224470999834437779482) (lf 3288702993) (lf 3288702993)) (lf 16846119123) (lf 3244397) (lf 747672312853348360))) (node (node (node (lf 900812294652502148) (lf 137450094542886) (lf 900812294652502148) (lf 900812294652502148)) (node (lf 8389107771) (lf 1126008766681628722) (lf 8389107771) (lf 8389107771)) (lf 1657395039200706608) (lf 810742501865848876)) (node (node (lf 50031738724379) (lf 945833992576712718) (lf 50031738724379) (lf 50031738724379)) (lf 963883583378350274) (lf 16980599021) (lf 9150359758868735950864)) (node (node (lf 97318121824421) (lf 7748371185964799000602) (lf 97318121824421) (lf 97318121824421)) (lf 1089988771796639938) (lf 3162419) (lf 111059801817096)) (node (node (lf 168229171806259) (lf 7453367401470543560740) (lf 168229171806259) (lf 168229171806259)) (lf 1745053) (lf 3449251) (lf 9002902895471056437256))) (node (node (node (lf 96216999387275) (lf 111063962566726) (lf 96216999387275) (lf 96216999387275)) (node (lf 4228341815) (lf 8707755023276515573828) (lf 4228341815) (lf 4228341815)) (lf 1675407239156768852) (lf 918829992434565166)) (node (node (lf 1548445) (lf 8707809036785230168078) (lf 1548445) (lf 1548445)) (lf 181425459003467) (lf 3195139) (lf 9372062976718496792620)) (node (node (lf 19998916654) (lf 909811792090644506) (lf 19998916654) (lf 19998916654)) (lf 2007253) (lf 3227973) (lf 9224011622776840503304)) (node (node (lf 30239992635415) (lf 1062939679932645412) (lf 30239992635415) (lf 30239992635415)) (lf 1941733) (lf 734172510832263184) (lf 91268994875406)))) (node (node (node (node (lf 1122437) (lf 90170288537626) (lf 1122437) (lf 1122437)) (node (lf 12416639145) (lf 9224263840848648126502) (lf 12416639145) (lf 12416639145)) (lf 136355549839560) (lf 783715955829489692)) (node (node (lf 116560313417880) (lf 16778215542) (lf 116560313417880) (lf 116560313417880)) (node (lf 1548465) (lf 8707809067571555745862) (lf 1548465) (lf 1548465)) (lf 13872528070710259286072) (lf 981886984287633466)) (node (node (lf 1315079681447624741) (lf 747680004871340054) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 43435743043599) (lf 3408153) (lf 16375619700)) (node (node (lf 97318524477583) (lf 8707773014585280905242) (lf 97318524477583) (lf 97318524477583)) (lf 8120901657) (lf 3424597) (lf 738665109035188232))) (node (node (node (lf 1122313) (lf 129753378816036) (lf 1122313) (lf 1122313)) (node (lf 8254873627) (lf 891820483057057842) (lf 8254873627) (lf 8254873627)) (lf 1080994217999302828) (lf 819744752982736926)) (node (node (lf 117659959230615) (lf 738668412133474318) (lf 117659959230615) (lf 117659959230615)) (node (lf 8412670172896167502018) (lf 9224471026222716846154) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 1144052860663316666) (lf 1135023665269669972)) (node (node (lf 3691307015) (lf 909809596020375574) (lf 3691307015) (lf 3691307015)) (lf 5436416017) (lf 3309861) (lf 1062964968028782625)) (node (node (lf 11879702697) (lf 7305658340891777351716) (lf 11879702697) (lf 11879702697)) (lf 16846119067) (lf 3408241) (lf 909801896485994504))) (node (node (node (lf 13624369291) (lf 14093533234) (lf 13624369291) (lf 13624369291)) (node (lf 8389107757) (lf 111058593857586) (lf 8389107757) (lf 8389107757)) (lf 1974509) (lf 918828892922937388)) (node (node (lf 1270064576834289691) (lf 1125977980355887118) (lf 1270064576834289691) (lf 1270064576834289691)) (lf 1646665) (lf 16980549821) (lf 9297996768450533867548)) (node (node (lf 101716168335497) (lf 9224110711864247484442) (lf 101716168335497) (lf 101716168335497)) (lf 48933972369477) (lf 3309875) (lf 9127772168)) (node (node (lf 33538661834789) (lf 7748524313849688014884) (lf 33538661834789) (lf 33538661834789)) (lf 1135026967093543068) (lf 3277179) (lf 9002920909869565952008))) (node (node (node (lf 783713206245908618) (lf 13288521798) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12819325111) (lf 909834884787814468) (lf 12819325111) (lf 12819325111)) (lf 139104933028021) (lf 918833290969448500)) (node (node (lf 86441664369572614550798350) (lf 1098956382323769358) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (lf 927853687049044106) (lf 3293443) (lf 8043618181331607306286)) (node (node (lf 4094009381) (lf 84670314594330) (lf 4094009381) (lf 4094009381)) (lf 52232641470487) (lf 3342663) (lf 7231799291609604079624)) (node (node (lf 101717107859607) (lf 891803990382493734) (lf 101717107859607) (lf 101717107859607)) (lf 16443613413) (lf 918823943845543952) (lf 111060204470286))))) (node (node (node (node (node (lf 17314136068) (lf 137448483930126) (lf 17314136068) (lf 17314136068)) (node (lf 101167352037526) (lf 91267384360998) (lf 101167352037526) (lf 101167352037526)) (lf 15369543845) (lf 734172511369134104)) (node (node (lf 10035244966473436872712) (lf 13556957258) (lf 10035244966473436872712) (lf 10035244966473436872712)) (node (lf 12819292319) (lf 9224317900536851087428) (lf 12819292319) (lf 12819292319)) (lf 9298262528114529304756) (lf 1116991674574110772)) (node (node (lf 104464276209814) (lf 693636809342795798) (lf 104464276209814) (lf 104464276209814)) (lf 59928820162635) (lf 3482023) (lf 9150539923744552026166)) (node (node (lf 103365905588388) (lf 8707745992987516633114) (lf 103365905588388) (lf 103365905588388)) (lf 14430126278) (lf 3293515) (lf 6125012661583527231496))) (node (node (node (lf 13221798021) (lf 115459056353306) (lf 13221798021) (lf 13221798021)) (node (lf 16711622837) (lf 9224281855247157641254) (lf 16711622837) (lf 16711622837)) (lf 1941613) (lf 918823944650850332)) (node (node (lf 47832447000599) (lf 6051225688587089690638) (lf 47832447000599) (lf 47832447000599)) (node (lf 1663171) (lf 1062958371630317638) (lf 1663171) (lf 1663171)) (lf 69827377979483) (lf 981894680869027912)) (node (node (lf 8412526040113757855906) (lf 9224119716864478986262) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 13893197967) (lf 3293467) (lf 84670314455066)) (node (node (lf 855780697969049742) (lf 9002956948562189631514) (lf 855780697969049742) (lf 855780697969049742)) (lf 67626072694859) (lf 3408225) (lf 8707601867903835865096))) (node (node (node (lf 110510650499205) (lf 107763280150566) (lf 110510650499205) (lf 110510650499205)) (node (lf 137451705696443) (lf 107760058925106) (lf 137451705696443) (lf 137451705696443)) (lf 17114456239) (lf 1134996726899245086)) (node (node (lf 10330573028833030774792) (lf 7748380186566983991310) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1630279) (lf 9224471044914414518380) (lf 1630279) (lf 1630279)) (lf 14020102025499227619436) (lf 1144034163059310682)) (node (node (lf 100066833784994) (lf 9224470997635414523926) (lf 100066833784994) (lf 100066833784994)) (lf 185823237144659) (lf 3162411) (lf 78074452492296)) (node (node (lf 11879653521) (lf 882795691481907236) (lf 11879653521) (lf 11879653521)) (lf 1126020317460381850) (lf 3309941) (lf 7748515291257270468616))) (node (node (node (lf 43432789811215) (lf 108864805060676) (lf 43432789811215) (lf 43432789811215)) (node (lf 12685058221) (lf 1126015363751493682) (lf 12685058221) (lf 12685058221)) (lf 16846315731) (lf 981879287706239020)) (node (node (lf 981886983952621706) (lf 9002893891570336563214) (lf 981886983952621706) (lf 981886983952621706)) (lf 110514274869385) (lf 17114808510) (lf 9297996769550045495326)) (node (node (lf 12416524453) (lf 7748380193164053757978) (lf 12416524453) (lf 12416524453)) (lf 14295916741) (lf 3408193) (lf 639585917232857096)) (node (node (lf 16443187381) (lf 7748542328248197529636) (lf 16443187381) (lf 16443187381)) (lf 729169) (lf 3416479) (lf 945830696458010632)))) (node (node (node (node (lf 1335435) (lf 10066739222) (lf 1335435) (lf 1335435)) (node (lf 8120639543) (lf 7748515307749944885286) (lf 8120639543) (lf 8120639543)) (lf 16175112393) (lf 900809545872900120)) (node (node (lf 11812348046) (lf 14093828178) (lf 11812348046) (lf 11812348046)) (node (lf 17114325151) (lf 1098986069137719364) (lf 17114325151) (lf 17114325151)) (lf 66528440148023) (lf 963870386754863158)) (node (node (lf 270365) (lf 8707556839604143472662) (lf 270365) (lf 270365)) (lf 1495254455284244548) (lf 3244303) (lf 7896125300132025040954)) (node (node (lf 129754989961380) (lf 7453376403172240179226) (lf 129754989961380) (lf 129754989961380)) (lf 5973401673) (lf 3539279) (lf 7453178234893030866952))) (node (node (node (lf 4764803079) (lf 137449289236506) (lf 4764803079) (lf 4764803079)) (node (lf 1531963) (lf 9224317884044176670758) (lf 1531963) (lf 1531963)) (lf 1639378441600868428) (lf 981874339434151964)) (node (node (lf 10256777044238889312262) (lf 7453178238191565750286) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 46734143692805) (lf 8707809069770579001418) (lf 46734143692805) (lf 46734143692805)) (lf 1702428837122097210) (lf 981896879892283468)) (node (node (lf 1368103) (lf 7453367393773962166294) (lf 1368103) (lf 1368103)) (lf 5436465225) (lf 3440925) (lf 891803990382395425)) (node (node (lf 3288719377) (lf 1062934182374506522) (lf 3288719377) (lf 3288719377)) (lf 12765696389844703002650) (lf 3514795) (lf 7453232278088559411208))) (node (node (node (lf 756688309946753156) (lf 129753513033766) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 4094124085) (lf 1062958370958917682) (lf 4094124085) (lf 4094124085)) (lf 17047339182) (lf 981877088682983464)) (node (node (lf 1269787) (lf 9224119712466432475150) (lf 1269787) (lf 1269787)) (lf 5839052807) (lf 139105067245805) (lf 1144052854756982908)) (node (node (lf 31338833174565) (lf 7231862351899992031258) (lf 31338833174565) (lf 31338833174565)) (lf 133605361377491) (lf 3309867) (lf 9127215112)) (node (node (lf 1378133375436881971) (lf 1062939679261081636) (lf 1378133375436881971) (lf 1378133375436881971)) (lf 1794205) (lf 3277175) (lf 9224254817156718952456))) (node (node (node (lf 9961448981879765196806) (lf 134153572876356) (lf 9961448981879765196806) (lf 9961448981879765196806)) (node (lf 16980091053) (lf 1126034055449444402) (lf 16980091053) (lf 16980091053)) (lf 68727597867061) (lf 1144008874291871788)) (node (node (lf 156134677938205) (lf 7748524301755060109326) (lf 156134677938205) (lf 156134677938205)) (lf 1663051) (lf 1056881) (lf 9150404810258172526636)) (node (node (lf 3959808045) (lf 9224119719063502241818) (lf 3959808045) (lf 3959808045)) (lf 14295916741) (lf 3522881) (lf 7748272096877392019464)) (node (node (lf 1499191) (lf 9002956954059747770404) (lf 1499191) (lf 1499191)) (lf 1876131) (lf 3539325) (lf 82472901722126)))) (node (node (node (node (lf 2483101701) (lf 129752439291926) (lf 2483101701) (lf 2483101701)) (node (lf 8120639529) (lf 9224254833649393369126) (lf 8120639529) (lf 8120639529)) (lf 16712081577) (lf 734173611149213724)) (node (node (lf 14295670937) (lf 137454792163436) (lf 14295670937) (lf 14295670937)) (node (lf 1564857) (lf 9002920943954426413126) (lf 1564857) (lf 1564857)) (lf 13798732086666477617206) (lf 918836589504331834)) (node (node (lf 1368227) (lf 7453223278585886048278) (lf 1368227) (lf 1368227)) (lf 15906480325) (lf 3211543) (lf 9298140900131284402234)) (node (node (lf 3154436111) (lf 891797396534116378) (lf 3154436111) (lf 3154436111)) (lf 5973385241) (lf 3293523) (lf 693629117324804104))) (node (node (node (lf 2617434119) (lf 108862657576996) (lf 2617434119) (lf 2617434119)) (node (lf 3959840795) (lf 1098969576463302694) (lf 3959840795) (lf 3959840795)) (lf 132507057627309) (lf 1134996726765027356)) (node (node (lf 118209782161559) (lf 738668407570071566) (lf 118209782161559) (lf 118209782161559)) (node (lf 1459212463588810756) (lf 1062960570653573194) (lf 1459212463588810756) (lf 1459212463588810756)) (lf 140204578660539) (lf 1135020366734786638)) (node (node (lf 2751782919) (lf 9224254824853300346902) (lf 2751782919) (lf 2751782919)) (lf 7583965261) (lf 3178789) (lf 137447141163041)) (node (node (lf 7583703081) (lf 1125984577426210842) (lf 7583703081) (lf 7583703081)) (lf 14698569883) (lf 3309933) (lf 9224119709167897591816))) (node (node (node (lf 900812294652559497) (lf 13153894450) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 4094074909) (lf 945866977925742642) (lf 4094074909) (lf 4094074909)) (lf 13577380161132188794928) (lf 819749701120606252)) (node (node (lf 50031738740763) (lf 1062927584633176078) (lf 50031738740763) (lf 50031738740763)) (lf 113263121064130) (lf 139105067180221) (lf 6863008529720864587792)) (node (node (lf 92919941079177) (lf 8707601877799440515098) (lf 92919941079177) (lf 92919941079177)) (lf 1089990970819895490) (lf 3195187) (lf 115457848393736)) (node (node (lf 1482805) (lf 882795694837497892) (lf 1482805) (lf 1482805)) (lf 2072781) (lf 3187075) (lf 891787500929466376))) (node (node (node (lf 113809185431691) (lf 115462009143366) (lf 113809185431691) (lf 113809185431691)) (node (lf 4228341807) (lf 9002902928456405270596) (lf 4228341807) (lf 4228341807)) (lf 1675405039931916340) (lf 981880387217866798)) (node (node (lf 1302559) (lf 945833994992893966) (lf 1302559) (lf 1302559)) (lf 181425459019851) (lf 3227907) (lf 7527082325669036064814)) (node (node (lf 1417261) (lf 945840589646479386) (lf 1417261) (lf 1417261)) (lf 16443416773) (lf 3260741) (lf 6051207670890045292552)) (node (node (lf 65424633258023) (lf 1098968476951674916) (lf 65424633258023) (lf 65424633258023)) (lf 2007269) (lf 810737552788455440) (lf 9529868302)))) (node (node (node (node (lf 11074084997) (lf 91269800181786) (lf 11074084997) (lf 11074084997)) (node (lf 12416639129) (lf 7748542329347709157414) (lf 12416639129) (lf 12416639129)) (lf 136355549839528) (lf 810737553593761820)) (node (node (lf 116560313385092) (lf 6051207674188580175886) (lf 116560313385092) (lf 116560313385092)) (node (lf 1515697) (lf 9002956972751445442630) (lf 1515697) (lf 1515697)) (lf 13872528070710125068344) (lf 1080966176089964602)) (node (node (lf 1315075283132653572) (lf 7231871356900223533078) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 12322848423588720623686) (lf 3424537) (lf 966689)) (node (node (lf 11879702695) (lf 9002920919765170602010) (lf 11879702695) (lf 11879702695)) (lf 1794139) (lf 3359067) (lf 7231862342004387381256))) (node (node (node (lf 40134925950983) (lf 134151425392676) (lf 40134925950983) (lf 40134925950983)) (node (lf 94905178124558541550665754) (lf 909834881834975282) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 1135037413527748780) (lf 837759151492251678)) (node (node (lf 117659959279767) (lf 9224110705267177717774) (lf 117659959279767) (lf 117659959279767)) (node (lf 7822338331541218279556) (lf 1126010965705277514) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 1135045111048782010) (lf 1135024764781297750)) (node (node (lf 10846928735012546469894) (lf 9224281846451064619030) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 7583965201) (lf 3326245) (lf 1062964969438281810)) (node (node (lf 11879702673) (lf 7453232293481722200100) (lf 11879702673) (lf 11879702673)) (lf 138003407855819) (lf 3457393) (lf 945830694041829384))) (node (node (node (lf 111061010333835) (lf 15838576690) (lf 111061010333835) (lf 111061010333835)) (node (lf 8389107741) (lf 1126010965704917042) (lf 8389107741) (lf 8389107741)) (lf 16175177905) (lf 918841537910636588)) (node (node (lf 120409073901723) (lf 7305793436785970806798) (lf 120409073901723) (lf 120409073901723)) (lf 40136939708425) (lf 16980484285) (lf 6863008537417445982238)) (node (node (lf 12416524455) (lf 747682203894595610) (lf 12416524455) (lf 12416524455)) (lf 64327135158341) (lf 3326259) (lf 137448081276936)) (node (node (lf 64324987412517) (lf 8707755005684329529380) (lf 64324987412517) (lf 64324987412517)) (lf 6376087639) (lf 3309947) (lf 909801899438981128))) (node (node (node (lf 927828394321764490) (lf 137452242026566) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 12819325103) (lf 9224281871739832057924) (lf 12819325103) (lf 12819325103)) (lf 9298276040563618513108) (lf 927840490224205876)) (node (node (lf 87421577519247) (lf 9224470993237368012814) (lf 87421577519247) (lf 87421577519247)) (lf 981896882577490058) (lf 3318163) (lf 9150503890549486485550)) (node (node (lf 7315234853) (lf 1125984577425653786) (lf 7315234853) (lf 7315234853)) (lf 65426781003847) (lf 3539273) (lf 7453160220494521352200)) (node (node (lf 105015642742935) (lf 909818389160411174) (lf 105015642742935) (lf 105015642742935)) (lf 15906676933) (lf 981874338628845584) (lf 115458251046926))))) (node (node (node (node (node (lf 1138821) (lf 84672461881366) (lf 1138821) (lf 1138821)) (node (lf 104465886920854) (lf 1125991174495420454) (lf 104465886920854) (lf 104465886920854)) (lf 974919) (lf 774708756306296856)) (node (node (lf 10035389090458612408334) (lf 137452510462026) (lf 10035389090458612408334) (lf 10035389090458612408334)) (node (lf 17114325175) (lf 9003074065242245660740) (lf 17114325175) (lf 17114325175)) (lf 9298276040562678857908) (lf 1135006073083625524)) (node (node (lf 104464276209806) (lf 7231817313704694988822) (lf 104464276209806) (lf 104464276209806)) (lf 59928551710789) (lf 3514795) (lf 9150566945342316298294)) (node (node (lf 1062952877965025444) (lf 9002893898167406329882) (lf 1062952877965025444) (lf 1062952877965025444)) (lf 14430126230) (lf 3342667) (lf 693629112761401352))) (node (node (node (lf 1006706695) (lf 129752707727386) (lf 1006706695) (lf 1006706695)) (node (lf 12416524441) (lf 8707809049979369701414) (lf 12416524441) (lf 12416524441)) (lf 68727060930637) (lf 927831143905607708)) (node (node (lf 47832447049751) (lf 6125012664882062114830) (lf 47832447049751) (lf 47832447049751)) (node (lf 1728707) (lf 1098987168649347142) (lf 1728707) (lf 1728707)) (lf 69827377979451) (lf 1117002669690388552)) (node (node (lf 8412490009117514285188) (lf 909809593067388950) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 13893165199) (lf 3326235) (lf 84671053348890)) (node (node (lf 1450033) (lf 945840592062660634) (lf 1450033) (lf 1450033)) (lf 50033349713947) (lf 3440993) (lf 738665113598590984))) (node (node (node (lf 92919001391241) (lf 108862791794726) (lf 92919001391241) (lf 92919001391241)) (node (lf 137451571470490) (lf 1126007667169984562) (lf 137451571470490) (lf 137451571470490)) (lf 17047617742) (lf 774711505823563816)) (node (node (lf 10268893321) (lf 8707610878401625505806) (lf 10268893321) (lf 10268893321)) (node (lf 5839069255) (lf 1126029657402949740) (lf 5839069255) (lf 5839069255)) (lf 14020102025499227619388) (lf 1135039058432458864)) (node (node (lf 100067236438178) (lf 1125982378402955286) (lf 100067236438178) (lf 100067236438178)) (lf 185823505580115) (lf 3195179) (lf 82472499068936)) (node (node (lf 16174686377) (lf 891802890870865956) (lf 16174686377) (lf 16174686377)) (lf 1794261) (lf 3342709) (lf 8707745983091911983112))) (node (node (node (lf 43433863553039) (lf 111063828348996) (lf 43433863553039) (lf 43433863553039)) (node (lf 12685058205) (lf 1099008059235991602) (lf 12685058205) (lf 12685058205)) (lf 137455330025682) (lf 1080958479508570156)) (node (node (lf 1286173) (lf 882783600209592334) (lf 1286173) (lf 1286173)) (lf 13490512009) (lf 1056895) (lf 9371783745845017919518)) (node (node (lf 11342749833) (lf 8707610884998695272474) (lf 11342749833) (lf 11342749833)) (lf 16443416787) (lf 3440961) (lf 7231763262812585050120)) (node (node (lf 12685058213) (lf 9002920925262728740900) (lf 12685058213) (lf 12685058213)) (lf 12987084340326780502048) (lf 3441021) (lf 1062924286769856520)))) (node (node (node (node (lf 1597579) (lf 107762206408726) (lf 1597579) (lf 1597579)) (node (lf 3825639465) (lf 8707745999584586399782) (lf 3825639465) (lf 3825639465)) (lf 16711983305) (lf 981874339165716504)) (node (node (lf 96766755192968) (lf 137453047332946) (lf 96766755192968) (lf 96766755192968)) (node (lf 499769) (lf 1126007667170394180) (lf 499769) (lf 499769)) (lf 8523800663) (lf 963877534855512118)) (node (node (lf 270361) (lf 693636813906198550) (lf 270361) (lf 270361)) (lf 13758980293) (lf 3293455) (lf 9150503897146556252218)) (node (node (lf 1433647) (lf 7748524308352129875994) (lf 1433647) (lf 1433647)) (lf 5973401625) (lf 3162451) (lf 7748326140072920563720))) (node (node (node (lf 1543626759) (lf 91270471270436) (lf 1543626759) (lf 1543626759)) (node (lf 4094124083) (lf 9003074048749571244070) (lf 4094124083) (lf 4094124083)) (lf 1639378441600868396) (lf 1080953531236483100)) (node (node (lf 10256777044239291965446) (lf 9002704740385986658318) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 46734412128261) (lf 9002956974950468698186) (lf 46734412128261) (lf 46734412128261)) (lf 1702429936633724986) (lf 1117004868713644108)) (node (node (lf 30239724216359) (lf 8707745990788493377558) (lf 30239724216359) (lf 30239724216359)) (lf 7583965263) (lf 3473693) (lf 891803994342080550)) (node (node (lf 7583703087) (lf 9224434971037418749978) (lf 7583703087) (lf 7583703087)) (lf 12765696389844702937114) (lf 3539297) (lf 8707610875103090622472))) (node (node (node (lf 900803498022609028) (lf 134151559610406) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 4094124077) (lf 1098987168514752562) (lf 4094124077) (lf 4094124077)) (lf 1974385) (lf 1134999476013858856)) (node (node (lf 32437673631771) (lf 882783596854001678) (lf 32437673631771) (lf 32437673631771)) (lf 12027664488512367419398) (lf 16980599029) (lf 6862900443329807499280)) (node (node (lf 22542605918217) (lf 7305649328194964455450) (lf 22542605918217) (lf 22542605918217)) (lf 8929206034056162730178) (lf 3326251) (lf 107761266884616)) (node (node (lf 168228903354419) (lf 90167872733220) (lf 168228903354419) (lf 168228903354419)) (lf 1745101) (lf 3408249) (lf 7453376393276635529224))) (node (node (node (lf 9961593105864873598982) (lf 13154304068) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 9298010295745849426076) (lf 137447141720114) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 66528305913909) (lf 810743601377476654)) (node (node (lf 12684861595) (lf 9002902898769591320590) (lf 12684861595) (lf 12684861595)) (lf 50033081294923) (lf 3162371) (lf 9297978762848117375020)) (node (node (lf 19998818348) (lf 882790193923768346) (lf 19998818348) (lf 19998818348)) (lf 16443416787) (lf 3547567) (lf 9002650693891923230728)) (node (node (lf 31339772796967) (lf 945846089620799524) (lf 31339772796967) (lf 31339772796967)) (lf 1990819) (lf 3359103) (lf 84671925010446)))) (node (node (node (node (lf 4630585349) (lf 134150485868566) (lf 4630585349) (lf 4630585349)) (node (lf 8120639513) (lf 7748524314949199642662) (lf 8120639513) (lf 8120639513)) (lf 16174882985) (lf 756694358065217564)) (node (node (lf 98966516727940) (lf 16375529588) (lf 98966516727940) (lf 98966516727940)) (node (lf 1564849) (lf 909835984299442246) (lf 1564849) (lf 1564849)) (lf 13872528070710259515480) (lf 954865386523361338)) (node (node (lf 1351717) (lf 738672810179985430) (lf 1351717) (lf 1351717)) (lf 129756131049668) (lf 3277079) (lf 9372062999808240975958)) (node (node (lf 4228243471) (lf 9224263834251578359834) (lf 4228243471) (lf 4228243471)) (lf 8120901705) (lf 3342675) (lf 9224065665972369047560))) (node (node (node (lf 4764917767) (lf 111061680865316) (lf 4764917767) (lf 4764917767)) (node (lf 8254873651) (lf 9224471006431507546150) (lf 8254873651) (lf 8254873651)) (lf 1135039063399366860) (lf 1144003926019784732)) (node (node (lf 100066162573463) (lf 7231862345302922264590) (lf 100066162573463) (lf 100066162573463)) (node (lf 1459212463857246212) (lf 9224434997425697816650) (lf 1459212463857246212) (lf 1459212463857246212)) (lf 1144052860663513306) (lf 981901277938794580)) (node (node (lf 3691372583) (lf 8707773012386257649686) (lf 3691372583) (lf 3691372583)) (lf 5436448785) (lf 3227941) (lf 945864778902454305)) (node (node (lf 7583703057) (lf 747687701452734500) (lf 7583703057) (lf 7583703057)) (lf 16846119115) (lf 3342701) (lf 882780298319118344))) (node (node (node (lf 10403045515) (lf 13288128562) (lf 10403045515) (lf 10403045515)) (node (lf 8389107765) (lf 1062960569982206002) (lf 8389107765) (lf 8389107765)) (lf 1657395039200477232) (lf 837764099630121004)) (node (node (lf 1270046982769180699) (lf 1098956382189010958) (lf 1270046982769180699) (lf 1270046982769180699)) (lf 117661167575234) (lf 16980549869) (lf 9150359763266782461976)) (node (node (lf 11342766245) (lf 9002749782979330211866) (lf 11342766245) (lf 11342766245)) (lf 1089990970954113218) (lf 3227955) (lf 129751499767816)) (node (node (lf 31339638579237) (lf 9224254832549881741348) (lf 31339638579237) (lf 31339638579237)) (lf 1679517) (lf 3219847) (lf 9224263824355973709832))) (node (node (node (lf 113810124972175) (lf 129755660517446) (lf 113810124972175) (lf 113810124972175)) (node (lf 4228243487) (lf 891820486278299716) (lf 4228243487) (lf 4228243487)) (lf 1675407238955171892) (lf 1135002774548742190)) (node (node (lf 17044242358287) (lf 1062927585304739854) (lf 17044242358287) (lf 17044242358287)) (lf 113813212455051) (lf 3252619) (lf 9150404811357684154414)) (node (node (lf 3288703013) (lf 1062934181702942746) (lf 3288703013) (lf 3288703013)) (lf 1761367) (lf 3293509) (lf 6124994647185017716744)) (node (node (lf 65424633258007) (lf 1125990074984349732) (lf 65424633258007) (lf 65424633258007)) (lf 1876165) (lf 837759150552727568) (lf 107761669537806)))) (node (node (node (node (lf 13221568645) (lf 10335174682) (lf 13221568645) (lf 13221568645)) (node (lf 16711622839) (lf 8707773021182350671910) (lf 16711622839) (lf 16711622839)) (lf 131956697792680) (lf 819744752848519196)) (node (node (lf 116560313417860) (lf 6124994650483552600078) (lf 116560313417860) (lf 116560313417860)) (node (lf 104466222612656) (lf 945864781318471750) (lf 104466222612656) (lf 104466222612656)) (lf 16712114361) (lf 1116994973108994106)) (node (node (lf 1315079681179164676) (lf 7453232285785140805654) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 12322848423588720623630) (lf 3522841) (lf 84671052791834)) (node (node (lf 11879702671) (lf 909811795043631130) (lf 11879702671) (lf 11879702671)) (lf 52232909905995) (lf 3391835) (lf 7305649318299359805448))) (node (node (node (lf 79791760605864921497911300) (lf 11006820388) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 138001394393243) (lf 945863679390810162) (lf 138001394393243) (lf 138001394393243)) (lf 17114734799) (lf 878304192522305566)) (node (node (lf 1253401) (lf 747675606824828942) (lf 1253401) (lf 1253401)) (node (lf 8412634141899923931268) (lf 1062964968700084306) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 1144052310303523002) (lf 1080983768276009050)) (node (node (lf 100617059377319) (lf 1062931983351250966) (lf 100617059377319) (lf 100617059377319)) (lf 1728595) (lf 3211559) (lf 115456640434209)) (node (node (lf 11879686313) (lf 7748380198661611896868) (lf 11879686313) (lf 11879686313)) (lf 120410684874907) (lf 3482023) (lf 74774709944328))) (node (node (node (lf 1171471) (lf 16375513138) (lf 1171471) (lf 1171471)) (node (lf 12685107381) (lf 1062964968028782642) (lf 12685107381) (lf 12685107381)) (lf 1974449) (lf 927836092177694764)) (node (node (lf 837756402579759242) (lf 7453367389375915655182) (lf 837756402579759242) (lf 837756402579759242)) (lf 44535120437257) (lf 2089087) (lf 7600896314765679738910)) (node (node (lf 11342766217) (lf 7231871359099246788634) (lf 11342766217) (lf 11342766217)) (lf 64327403610181) (lf 3359035) (lf 5534662808028219293704)) (node (node (lf 64325255864357) (lf 9002902910864219226148) (lf 64325255864357) (lf 64325255864357)) (lf 6376087631) (lf 3342715) (lf 9224281838754483224584))) (node (node (node (lf 927837190414786698) (lf 115462277578826) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 12819325087) (lf 8707809066472044118084) (lf 12819325087) (lf 12819325087)) (lf 9298276040563618513076) (lf 954862087988478004)) (node (node (lf 105014032031895) (lf 1125977980356444174) (lf 105014032031895) (lf 105014032031895)) (lf 981897982089117834) (lf 3326211) (lf 8043618185729653817398)) (node (node (lf 7315365933) (lf 7305793443383040573466) (lf 7315365933) (lf 7315365933)) (lf 47834326425623) (lf 3162443) (lf 675614718815289352)) (node (node (lf 855785096552431766) (lf 945847186716246054) (lf 855785096552431766) (lf 855785096552431766)) (lf 15906676901) (lf 1116982327450206224) (lf 129751902421006))))) (node (node (node (node (node (lf 1335429) (lf 90170020102166) (lf 1335429) (lf 1335429)) (node (lf 1515577) (lf 7305793449980110340134) (lf 1515577) (lf 1515577)) (lf 974887) (lf 837759151089598488)) (node (node (lf 82209907429036952849072136) (lf 129756465823826) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12819226783) (lf 1062957272118689860) (lf 12819226783) (lf 12819226783)) (lf 8121147479) (lf 1144013272338382900)) (node (node (lf 104464276177038) (lf 7453178242589612261398) (lf 104464276177038) (lf 104464276177038)) (lf 59928820162629) (lf 3547567) (lf 9150666024534118629430)) (node (node (lf 129754184655012) (lf 882790197279359002) (lf 129754184655012) (lf 129754184655012)) (lf 118211594469526) (lf 3457357) (lf 7231817306008113594376))) (node (node (node (lf 1543577607) (lf 134150754304026) (lf 1543577607) (lf 1543577607)) (node (lf 16711622825) (lf 9002956955159259398182) (lf 16711622825) (lf 16711622825)) (lf 62129722466349) (lf 954852741669879836)) (node (node (lf 10256632915856673923078) (lf 693632411296284686) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1613893) (lf 9224471024023693590598) (lf 1613893) (lf 1613893)) (lf 68727731871803) (lf 1135017068199903304)) (node (node (lf 8412526037914533249156) (lf 82471291338774) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 113813011087502) (lf 3375389) (lf 882796790993436705)) (node (node (lf 3288719405) (lf 9224317877447106904090) (lf 3288719405) (lf 3288719405)) (lf 67626072694811) (lf 3473761) (lf 747672308289945608))) (node (node (node (lf 110512261177481) (lf 111061815083046) (lf 110512261177481) (lf 110512261177481)) (node (lf 137451705688218) (lf 909835981346619442) (lf 137451705688218) (lf 137451705688218)) (lf 17047617710) (lf 810740302842593320)) (node (node (lf 12416393353) (lf 9002758783581515202574) (lf 12416393353) (lf 12416393353)) (node (lf 5839118407) (lf 1126034055449460852) (lf 5839118407) (lf 5839118407)) (lf 14020102025499227553852) (lf 1135039060579942512)) (node (node (lf 1384489) (lf 6125057707475405668378) (lf 1384489) (lf 1384489)) (lf 185823505596499) (lf 3244331) (lf 90169080578056)) (node (node (lf 16174686353) (lf 909817289648783396) (lf 16174686353) (lf 16174686353)) (lf 1794253) (lf 3211639) (lf 9002893888271801679880))) (node (node (node (lf 25840603750407) (lf 115461874925636) (lf 25840603750407) (lf 25840603750407)) (node (lf 16980091061) (lf 129750291808306) (lf 16980091061) (lf 16980091061)) (lf 2007157) (lf 1116987276527599660)) (node (node (lf 1279055281669775386) (lf 9224254820455253835790) (lf 1279055281669775386) (lf 1279055281669775386)) (lf 13490495625) (lf 1056893) (lf 9150395803058917769260)) (node (node (lf 12416524425) (lf 9002758790178584969242) (lf 12416524425) (lf 12416524425)) (lf 1745107) (lf 3473729) (lf 7305550239107557474312)) (node (node (lf 16443154597) (lf 909817292601770020) (lf 16443154597) (lf 16443154597)) (lf 1990885) (lf 3473789) (lf 1098953083788886024)))) (node (node (node (node (lf 106663500660868) (lf 108861718052886) (lf 106663500660868) (lf 106663500660868)) (node (lf 3825639449) (lf 9002893904764476096550) (lf 3825639449) (lf 3825639449)) (lf 15369576617) (lf 1116982327987077144)) (node (node (lf 11812348040) (lf 134156257230956) (lf 11812348040) (lf 11812348040)) (node (lf 96718788214909369626001440) (lf 7748542346939895201862) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 8523800631) (lf 981884785264377910)) (node (node (lf 270353) (lf 9224065673668950442006) (lf 270353) (lf 270353)) (lf 130305886871749) (lf 3457297) (lf 9298086856935755857978)) (node (node (lf 3288719375) (lf 8707755000186771390490) (lf 3288719375) (lf 3288719375)) (lf 5973385289) (lf 3227987) (lf 8707556831907562078216))) (node (node (node (lf 2617368583) (lf 11006263332) (lf 2617368583) (lf 2617368583)) (node (lf 4228341787) (lf 1062940779444273190) (lf 4228341787) (lf 4228341787)) (lf 1639371844329504812) (lf 1080971123422527516)) (node (node (lf 100615985504407) (lf 693632415859687438) (lf 100615985504407) (lf 100615985504407)) (node (lf 1459212463857270853) (lf 945866980341727306) (lf 1459212463857270853) (lf 1459212463857270853)) (lf 140204713140467) (lf 1135019267223158860)) (node (node (lf 25841275035655) (lf 9002893895968383074326) (lf 25841275035655) (lf 25841275035655)) (lf 5436465169) (lf 3490077) (lf 945847186716147745)) (node (node (lf 3288703017) (lf 1098962979393536026) (lf 3288703017) (lf 3288703017)) (lf 14698569931) (lf 3178861) (lf 9002758780282980319240))) (node (node (node (lf 900812294115631236) (lf 11141038118) (lf 900812294115631236) (lf 900812294115631236)) (node (lf 4094124061) (lf 108859570569266) (lf 4094124061) (lf 4094124061)) (lf 1657395039200706640) (lf 783720904101576748)) (node (node (lf 50029859676187) (lf 909805195020877838) (lf 50029859676187) (lf 50029859676187)) (lf 118211393167559) (lf 139105067245757) (lf 6715389541134645952528)) (node (node (lf 10920724719606218145800) (lf 7453223280784909303834) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 981902380739748034) (lf 3457327) (lf 108860778528776)) (node (node (lf 168229171789875) (lf 1125990074983792676) (lf 168229171789875) (lf 168229171789875)) (lf 2072789) (lf 3424633) (lf 7748524298456525225992))) (node (node (node (lf 87420906365067) (lf 137452107808836) (lf 87420906365067) (lf 87420906365067)) (node (lf 1564735) (lf 7748524331441874059332) (lf 1564735) (lf 1564735)) (lf 68727329169461) (lf 837765199141748782)) (node (node (lf 1286299) (lf 891790799464349710) (lf 1286299) (lf 1286299)) (lf 181424653697099) (lf 3187075) (lf 9150666019036560490540)) (node (node (lf 19998916652) (lf 891797393312727066) (lf 19998916652) (lf 19998916652)) (lf 1745093) (lf 3178821) (lf 639585921796259848)) (node (node (lf 34638307680295) (lf 9224317882944665042980) (lf 34638307680295) (lf 34638307680295)) (lf 133056209371298) (lf 3383707) (lf 90169483231246)))) (node (node (node (node (lf 4630814725) (lf 137449020801046) (lf 4630814725) (lf 4630814725)) (node (lf 12416639157) (lf 891803993603883046) (lf 12416639157) (lf 12416639157)) (lf 16711753897) (lf 774708756574732316)) (node (node (lf 116558702772356) (lf 137455329034356) (lf 116558702772356) (lf 116558702772356)) (node (lf 1548473) (lf 9224281872839343685702) (lf 1548473) (lf 1548473)) (lf 113643749955258445950812216) (lf 963872585778118714)) (node (node (lf 29140078370853) (lf 9224110709665224228886) (lf 29140078370853) (lf 29140078370853)) (lf 1695823) (lf 3326231) (lf 15838748780)) (node (node (lf 11142112670088899641358) (lf 7748542322750639390746) (lf 11142112670088899641358) (lf 11142112670088899641358)) (lf 5973286937) (lf 3391829) (lf 6125057697579801018376))) (node (node (node (lf 4765048839) (lf 115459727441956) (lf 4765048839) (lf 4765048839)) (node (lf 67623924949019) (lf 1125991174495977510) (lf 67623924949019) (lf 67623924949019)) (lf 1135039063399366828) (lf 774708756708950046)) (node (node (lf 117658348617879) (lf 7748371179367729233934) (lf 117658348617879) (lf 117658348617879)) (node (lf 117111747289221) (lf 1098989367672602698) (lf 117111747289221) (lf 117111747289221)) (lf 1144052860663513274) (lf 1117009266760155220)) (node (node (lf 3154436103) (lf 9002920917566147346454) (lf 3154436103) (lf 3154436103)) (lf 7583965257) (lf 3260709) (lf 945864782056669254)) (node (node (lf 11879702701) (lf 7231871364596804927524) (lf 11879702701) (lf 11879702701)) (lf 14698504347) (lf 3285391) (lf 891787497708077064))) (node (node (node (lf 13624270987) (lf 13556596786) (lf 13624270987) (lf 13624270987)) (node (lf 4094009373) (lf 1098989367538040882) (lf 4094009373) (lf 4094009373)) (lf 13577380161132188794928) (lf 900814494413422636)) (node (node (lf 1270064576834273307) (lf 78073244827662) (lf 1270064576834273307) (lf 1270064576834273307)) (lf 117661570228418) (lf 139104664527037) (lf 6862900449926877265948)) (node (node (lf 11879653543) (lf 738675009203240986) (lf 11879653543) (lf 11879653543)) (lf 1744981) (lf 3277107) (lf 134149546344456)) (node (node (lf 64325255864371) (lf 7453376408669798318116) (lf 64325255864371) (lf 64325255864371)) (lf 2072733) (lf 3244411) (lf 7748542312855034740744))) (node (node (node (lf 113811198713999) (lf 134153707094086) (lf 113811198713999) (lf 113811198713999)) (node (lf 8523341855) (lf 7748542345840383574084) (lf 8523341855) (lf 8523341855)) (lf 139104933028083) (lf 837768497676632116)) (node (node (lf 86441664369572614550798358) (lf 9224434964440348983310) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 981897982156300482) (lf 3260675) (lf 7527109347266800336942)) (node (node (lf 7315267629) (lf 1098962979258777626) (lf 7315267629) (lf 7315267629)) (lf 48934106587159) (lf 3342661) (lf 675614714251886600)) (node (node (lf 65424633159703) (lf 882796790993535014) (lf 65424633159703) (lf 65424633159703)) (lf 1876133) (lf 900809545336029200) (lf 108861181181966)))) (node (node (node (node (lf 1351813) (lf 107762474844186) (lf 1351813) (lf 1351813)) (node (lf 12416622761) (lf 9002920926362240368678) (lf 12416622761) (lf 12416622761)) (lf 136354744303784) (lf 837759151358033948)) (node (node (lf 1237015) (lf 675618012786769934) (lf 1237015) (lf 1237015)) (node (lf 1614019) (lf 9224317901636362715206) (lf 1614019) (lf 1614019)) (lf 16712106168) (lf 1135009371618508858)) (node (node (lf 1315079681447600132) (lf 8707610882799672016918) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 13893198023) (lf 3244315) (lf 891797393312587802)) (node (node (lf 12819226791) (lf 9224281848650087874586) (lf 12819226791) (lf 12819226791)) (lf 67626341195859) (lf 3318163) (lf 7453223270889304653832))) (node (node (node (lf 79791760605869319544422404) (lf 137449960325156) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 138001528610971) (lf 1062957271447273522) (lf 138001528610971) (lf 138001528610971)) (lf 17114734767) (lf 918823944785068062)) (node (node (lf 48929945346057) (lf 7231871352502177021966) (lf 48929945346057) (lf 48929945346057)) (node (lf 8412670170696942895236) (lf 1098993765719113810) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 2072701) (lf 1117012565295038554)) (node (node (lf 819750800968704162) (lf 9224434968838395494422) (lf 819750800968704162) (lf 819750800968704162)) (lf 50033618231379) (lf 3309863) (lf 137447141720097)) (node (node (lf 11879686289) (lf 747687706016137252) (lf 11879686289) (lf 11879686289)) (lf 138003407855771) (lf 3506545) (lf 7305793433487435923464))) (node (node (node (lf 25839664226311) (lf 966706) (lf 25839664226311) (lf 25839664226311)) (node (lf 12685107373) (lf 1098993765584617522) (lf 12685107373) (lf 12685107373)) (lf 16846332147) (lf 954857689941966892)) (node (node (lf 981871590655615114) (lf 7748515294555805351950) (lf 981871590655615114) (lf 981871590655615114)) (lf 12101460473106039095304) (lf 14093889002893577273406) (lf 8043618172535514284062)) (node (node (lf 11879653541) (lf 7305658335394219212826) (lf 11879653541) (lf 11879653541)) (lf 1531287650886656082) (lf 3350935) (lf 6051171642093026263048)) (node (node (lf 64325524299813) (lf 891802894092255268) (lf 64325524299813) (lf 64325524299813)) (lf 6376087583) (lf 3375485) (lf 8707809033486695284744))) (node (node (node (lf 927837191354310794) (lf 129755928952906) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 17114325179) (lf 9002956971651933814852) (lf 17114325179) (lf 17114325179)) (lf 9298276040563618382004) (lf 981883685752750132)) (node (node (lf 105014032031887) (lf 6051225692985136201750) (lf 105014032031887) (lf 105014032031887)) (lf 1679437) (lf 3350935) (lf 8855274924974350483510)) (node (node (lf 130304007577765) (lf 7453367395972985421850) (lf 130304007577765) (lf 130304007577765)) (lf 65426781003799) (lf 3244363) (lf 9224047651573859532808)) (node (node (lf 104465954168998) (lf 1062940778772709414) (lf 104465954168998) (lf 104465954168998)) (lf 16443547845) (lf 1134996725959720976) (lf 134149948997646))))))
set_option maxRecDepth 524288 in
private def p20931 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x10022f7c3a504660bcc0e885e38ab61612216c42d08960e6c18b82f28ba30e941a345c995b20bca1f2c48507c90b7e1cb82de8b83042c5a445bd82162d3210ac10d042916de0858b728b63042c5c3459789ce165a2d3c10b1631167e02c8b148abf139c5c744e589d22d7a22bc4eb08ad126e274849a893313a424c449589d21252073c10b01cd137e27284de8107043c041449789d2125a044c10f011111462758450889f13ac22740c3821a030a060c10d0181131627384c48993139c26444c389ce130a263c4e7098d114e275845289fb157c27e455b8abe156a292c55f0a49145e2af85168a47167c29145878b7a161a2a7c5bd0a9d16662e885988b3b178c2ce459b8bde166a2d2c5b70b8114862db85208b4717242d843e58b4e0f922d0c5a507c915a62d183e489db16841f2428f8ad20a3a001c4ed000513f627e800289e313c400140f7821203da07cc10901f1021e0878086857f008c15f45bf822216fa2a6c2550a992c3e00f8b0e810b043c0424b3d89d62d8259bc29f16c9175614f85d4966b0a7c59e4ac9853e2cda398c21f16690af614f82bc85f30a8c17c42bb853e0aea160c29f05810d461528350869f0a941a7434d854a0d322b2c4eb15910ae614f82b885ab0a8416a42d385420b4a1a9c2a506a50d56152835485ef0a8c17b42fd85460bf20a0c11302810bee15182fa8287044c0a1413f822604fa092c1110249049e0888126824704440914129822204a22a0c29f16d1053e0a7828f0aca17442a0472783a2155c0b7456b897e12ea2b0c44d062e1122181c2ff06060c142b08507851e0f94283856a8ac31c9c5b387308abb0d5c1a1423b851e08ec2ae85608adb0a3c2b6856a965307440b885579652155a5cac3250b2510b625c84bf085a11342234b5781f62d5a28ec0550a39176e0f581d08b0712b42ed858289ef13dc0014b93898210aa286c59f0a192c561de82fc8b9716dc2e545d98b6e176256fc3a905e515ee2568b15068d147607d807e8a1701b40018adf0a150b7e06182df0af614725c8c1bf011511562758454971f096c2634b69803a0fd45b44b8d85520cc41854b418216093c06880e68b7f007c5a040eb821e03aa2ddc10b04ae03aa2a6c4e708de132206ac0030a9a0352287c461054a0db41a94215842a0e641f2850f018116ae2dd82b28af715b42bd45118b7e16ac2884085836a0cec0424b8b87e60fba5b9cb73170a13225c4c2a1003a0b8c15e4b0182222c025c3c25b0992039c5c2c5e90a5f16ac2974b8387fe0fba5c0c2a107dd2b2e150846115952dee11c816e8a0314045bd4b7f8032003a5bec021001d2dee2cc835e857f100c15f4b7984b62dde08580ea8a530434294451b8ba2146a5a5c565051d16a65a5828e81d3042c06783df0b5203a222bc1ad08ad2dd602b800e96e7096c0754b5f88d62d7a5b8c3f9086d2d161f280850a06169a287c51b0ba21692281c5030a1d14c62f785308bab00845a24529818614a407545c78baa171a5b7c0c501712db614f8b6696b30e8c5ac4b6b874e2d625b3c37316cd2da617382bc8b772d6c08d45298a52178c28c44858a0616ea23fc48507ce11fa5b3c3ff16cb00841604b63802a0ac25b0c1b50676115a5afc255099117862f185e08b2f11a41c8849b06be165c2e64b5d8aee14ec08f4b5b8a7215d62cf857496b308d45784b5780aa038a5aac3470b23000c2c885b709ed174e001803f09da14262e9850896a70e042c94b5180aa003a5a7c3a306892d361ed8b489697173c2b24b498b5203aa5a3c19310852d161fa82c096870a040dc813d03450986130827905392d061fb8126967f06dc0c44b3d878a0f1c16045638ac60a3a59dc29f057d2ce6088811302d116b611a81d08a0f141c2d645cf8a02173a2d4c3e50a52178c2d145978bc6165a282c5050b520f922f6c5ef0bd9144e2ea8512828b044c0a249ef93de0e944f4451f8b92147a59bc3f5057d04860de82630242060a59ac1211667098c0f44b3187e20fba597c52f051e14142b44b2d89c2111a595c23313ed2ca62db8548964f0bfc1774b2585de2b6e56d816e96470fd41f74b21868a2c7e1788b1d8afe163a2edc59f0bb52c6612d8b1896370fdc1f7455d8bde1572168c2a105a12c66273828f01d6158c58bc5e30a51159e2758455051e16ec2de8566962b163c2ebc5c90bad2c4e1f2859b0bde1682200c40107dd0b5e00682d68b1317bc2c4459385420b5a27dc59308ea13ec2e14b11885a150c2d7c5d30b5d2c3e1fb8b0e89df150c27785af08612c3e0f381288a2b16dc28a4ae195c20bca586cb0902e113ce27980029617064c0b8454d95be147a27fc4ff0a992c262a584f9800613ec27c4b0785e62c1656d817096070e0405d4b01803e003a2bfc5c90afd2bfe00b811e8a8f005c27ac547023613d429a453b89fe14ea57ec5330a852bee2b7858c959f000c567811e95f3073c577834495ef167c2c94af58b6e1642579c2e108312bc61a381d115df164c2cf855895db007c04e4aeb83e60742574c5510a67174c2994ae783b6073a572c5b70aad2b8e1788ae1800615fc56fc5c909e52b7600b811a95ab2b541584adb8a962b662cf858295af0c141784ad58afa15be2e9856e95a70474568c003159f14cc2e984ec959b17242a34acb87020d5229ec5d50a792b2619b81b308a9) (ReplayFast.packedGroup 6 0x5ec2c983171736103a035c30506f605ec20788628003000400880130f7e05740628141016e012c0c681a101e602040b688db00d612f6286854a881f12441bf83750542164c16a8317064a0b942158b8f05e60e6c4068113081e05040a1818d0882110c0fc816d0a96152427c8ae5170e074411584bd07ce117c5e4c49f0835103e0a3840f02360fbc29c853708be13e45728b87039a076c4354b878f6a0094466442b80261d32116c0bb045a2e1c0898b6908551bbe0fa81aa88571bbc0bd8bab0a6a1554202842b03d6050c0a3815d02362e66009874e8ddf0fd40bd82e105a61bbc18b8b98970f044c5b4817b175615541ba870706f61244215422d817605ec5f982ff045915762c88342845b10142ae811316d20fd40bd8b870a96150c2a48af70a662b94116811b028e050c0f5842a845b00441168342970f15740bd816d031a05140f58bc88abb0fd40bd82e10dde0ae45c3855c97e7044c5b483750e0e0dec2488bf5031a05b45f9854897eb0dd4383849106f62f260898b69179214dc5f9cae5085721540d5887682fb10bc215817d09890cde13980170a6615bc2d7811f02360ac4217824b041a06a419b856697e32b541774bef89fe05b25f6c01d05c62cea5e8c2e105a52f3601082ba979705345e54b2b85de0d5c2c08af506852c9600e8ac89647004c5db47298a2602b205dc40701751c1e17082d4817702ec382c405108908b61ab82c0817f0b94170810e817702ec41684a102f602fc22f87030e0a0b4c18b8843060a08b4592470582f60b64172810f0d2227dc50787a903b6047c57485390a6a07d457b84f9159a246c2e88347004a05bc4ae839b117e08ac5ab470385c20084378c36f15911bbe0088ac9057a0d5c17f83431756163a376c30510851b9e01287a886072bf40b640bf82f61bb405f82d3062e0c0c0b78b250a9615241828af715ca27dc1a18ae7039e0d5c50781d307e6133424143038942210c116c17b060a005c5d582ef0d2214d42b8857d023e046c15a85af04960d6c21784310aca067626285e10b7102fe0bd86ed05b20b9408786910f5202fc2a58af709f21744013802512ba246c45f8055064a03ec28e807b033a023a05fc17b0dda0b64172810f0d2227dc3d48729054205bc0b682731656257411686e7123607d40138ae909f213cc27b8be303aa076c29c8bab15ea02fc08d834703520e7418146e7845627dc37381c9023e14e457b84f9068e00941cd8b57117d1b9e4fb8ae903b61b9c5074691860a1a42376c3f505c21b5400386eb96761ba61e682bc81770dfc1bd8491090e123405d88448dab0a7c59146d1818a1b3e00c80508d230ac45d58570821f005c00987a881770dd42c9832505aa0b8417282d908461a440bd80bb08be043c2a585490aea2b645728bc513ee283c0d5c1db0399043e0b7816d031a043c0d5844708ba1044378818505220a5c0ff41ab89c210f40ff821d0355043e0c6810f0e121044223410f84e6117c1f3843d095e1b4414d8297040e02340c286e90dda1b3c0d68251021d1b4624f841b0dd606f40b446918f2e26dc4588015004a2d8c206c56f000502ee1ba82d505c202ec2a5857515b22f1442140bb82f60dd42c9832505aa0a84211816f02da1b4436a840d07de02ec3488291052a13840c2866a8d2304140ff821b016d02ee2c983250d222f3405d440d831a164c19282d505ca1034205844709c204140d580ba8dab246411989008da305ec0b7822b064a0c5c17082e505421b4436a83ee8dcf0ee45cf46d580160ee425d83d701c11b460bd816d031a05bc1158423081a0fcc205844709c206ac3828ad905e60e6c19f84bb079e1c0a0d5c27303fe0a6c14b8207042e086c04681850dce1b5436886ef049604340d58bd08e0b1c1c1dc85c30b662fa43828305084a0cfc2388a0e97d7064c0b64be982de10c42b5c22b0ad52f9e0f581470285133e5e984ce97cb009427e4be38156145427b4be1804a13e25efc1f517bb13e42ac81cc97b713f45ecc58505dd2f5e5728b6681ff05140a080ff17ab08641004bd3847a2f4a267c45f097a12ec27084cf05392f4e11f829c821f043c5e8c33b0acd2f3e2e685e1098905460cd815102812f36270810496c70c145b14bcb8026046a5e4c1130282051c08d8119002e218c5e481db10a92f265b48876978f07ac0a24bc5860a005c15a833f05e12f0e2e88bc185e62efe1ba83170b252ef61d282d305aa0c5c1ba8b1d85e62c742e84b19874a2c625d8c30517622e6a5c3c58f0b1a2b342998b8697772dcc08d4bb985a6163c18b857f05e52ede01384f8976b06840a04bb3860a2e6c00b8bb197560c5c2b88baf85a60b641584bad864a0b4a5d5cacd0afe168c0b682ef085e06342b04ba1828a050c0c6814717412ea6574811f03d614d40a28acd174f06340b64ba5874a1744119858f15e22b340f58171031a05125d1c2d9062e0b4a5d0c4f502d92e7e22f84cd0975172e2248445031a13740b684930b9615225cec1db15d30734574811e973705ec182801717332e3c1774b9784661c9a5c7c57d0b0a14cc27f8b8782362e0e0b68b73828e06340a04b69853e117c5c14b6784662d960e7816f03a605cc0944b61854210025afc35b06852d3617f83051086100c01182c096930c5c1774b19963e174258ac34315f60ad2200c11108be)) (q (ReplayFast.packedGroup 6 0x15f45b0842d13ee2804182835b055e15c42bf8bab17ae0bba216c00107ee2d845d986f51812059421684890a8a074c24985c3109a210c1ad84728a8b04a40b9816d0a962bdc1a1835708460bac37d8315169a097c37981c90ded10b60008b61085a05cc09481d3039a1564249c57515ee0d0c1ab8b4d17dd10b6594822b00022d840b685450a96150c2a485c715b22bdc2d78ae5068610b40e684dd092611b450787af060a00545d14c09824e0494603817304c612240b6854b15ee0d0c1ab86fb88460bac18a8189169a0a6c24f86fa8deb0fdc5d983750922121c16a8c0702c6105420b84470dea13840ff4c07824e04940e98173039a155c0b64bfb80020fdc211802317f605545d98bfd824e04941318b3e97f71ba44224bf782ca049a589c5cf09350eae58983aa97af0c5c0b9844905a61054092457d831a00045d9857d080e1c125b3c1e70b7d2d1e2a5855916cd15f60c68001168e2ecc20388490dd2000420386ed17fa1bb41fb857d0ade210c157835b16c2160457a857d0ade0a8408888c71402007c5eb800f00aa2fda5a3c18d00022ecc374840700022d1c4244bd78b0a13fc5eb8580968f06345a38bfb17fb0bbc18b82d3003e108c5fe4bfb968e15f42c0856f15ea2fea157c2af05b20b54602c37516392d1e1828b4698070e941a28c018b1e1654566855b16cd2ffe00a8b2a97fb0fdc224841508ba049c092826303112fee5b08bee97f30fdc0b282e508392fbe4268bef10852fde4ae896717df0d6c1578be986860b641ba82d48dd3000415fc02308060a8417086e9057d2ece0aa814097632fbc2c245db8bb605125cec23316512e2e00a8796964b1e0c11987a694ff0b9c592473587021cd2494c015004e13ca39bc30505690676115819c8e6b0ec405d472f804e1cb62798b2b0afe281a395c1d10d232b9427b456584660742000c001029e0d9c000442185ca057416981410286110421084ef843a127a15ec39b06a5053e23183b106a502fe0fa81d0800302fc000814f000220da0bec3f505c22e2c169414f857a05f4202812b0aca05ec39b873514de0c1400b8691175614d42b8811f02360ad40a7846f09dd1596233817b0aca2ec40bd8ba103d62e7451e4565802e004c3e189290a1905f615e840502f604ac25085650e6e1cd454d8a6f07e60c1400b8b9b17562e3c34885350ae20bc416c832b023e046c15a83dd028e053c1c78505083a150c2f4844d0b5e05f22b2c17b02260a844068bb314fd0af6202856507ce1cac439817b05c20b4c18b82bd0e5a0bba15ec17b05fe0af40088ba110b207ac5ce472d971e0044375472b82262da4444456582261b52102c16f0aae073a101c2050526080a206c23315d502fe20380be87cb0fd417082bc817f02fc00082dd13790cde20682b485bb118c1d88bf2817f00040bd80bf060a005c20284070e5e1cb43958bab0d2214d42b8811f02360ad41c7814f0a96150c56c85af05de0bc4217832b07ba0f942b2414f871e0834182817b02de05b41258273066e06a42be814f05de0bc416e83dd0a0d1cbe00b830517461cbc231817b002e0c1434882d905a60c5c177857d0b5e0ec45f4472f82f605b40b78017060a1cbc19b86910afa281a5d1c54b0aea2b641588a0797460bba05fc001017e2c8c2028407140e0d361d8834c97eb0f4c25d4bc582ce127a591c405080e28521a6c46302af0d8c1a940bf817e00040ab846307020d342a58ad9080e2f1448d8b2305a60c5c179839b17e70d9c1a94b2385ca2c8c3d44bc587ea0b8436a82d3000e2e2e18b8b2705790d360bd816f04560d322e5c36315910d3623183b109760f3c1a94157880e212205fc17b0002164c16a870705ca0c940ab854b080e22fc05f8be10f51055e0b7816d04560c940ab846307620d340cec3cf0975055e505819311bd02ee23183548103056c0a04001817600040ce8157010210142e54b1d8686163c2c6857f0ade0bbc5d182ae8b9720cc0898b1d062e0b4c16c82a105ca2e1c158857315ea172a5c3c0150e8d2cae20682b0963b044c177858115ea0a842e5c34306b6203441d408181020004418422d82b607e40a1419d86f600044198157010200041ba8593062e0bbc2be856f05aa0b9416c883116c61d1a0abc00101020c14418413f852a0a6c0cd8157040204fa040c001045a0fd4170870705a60dd418b8081033a0bbc2c08af505c20dd41a1835700422b22116c4051065067617083f505fe150415c832506ae1fbc3a38343004a1642040c011057a2cec17f8b2a800302ec1168001080a02040d9819d060a218a207c19b065b055c0a041b3802e218a040c0bb045a00042078081033b05ec5c782ef062e2e840f584a1175614d408d811f028e05040c6816d0a8616bc2178431089a06cc19682550b961154235819c8103004400b801301020cf4286874c881f0c1405d822d02f6103c5d081eb02260a84406886b173a214a494c15d05ca05040a182d3088207e424f8420901b117c5c5440f860a0cf400880130102103c286c2e5099f0e1416a440f80260c143a6408181021d340ae82e5028602cc028408185aa0b943a6406b874a2c72000c37f06f601ac040837502f62eac29a857100022e3c08d811f05e22f140a3839b074a24a40a0814312fa066c0fc84cf1472076c5394001802e0004494408186ea) (q (ReplayFast.packedGroup 6 0x266258fc3a5163e302e1ad8c0a99d3005c41a4ce787e6266a672c15d1769338e0e1808a99c3022c0254ca783b6329a66fc18d1881337606c85230ab11bee37d81d099b700c466cc4f9194d335e1e082fc8bb7176c0b84cd582f614e42a58b8397062b725f5c54b17d530761198c1c98c726241198a448e5300c427c45538e52154a2abc23315ce155c63145198b3a1462669c17b19a308cc0b74ccf846632960ae85c78286171c0a04bab97562f5a5ffc02b05b62ffa29ac35b194910be29a842e999b0d6c2d546fb82ba1bea665c55b0bb9327e01a837d193d320e1d28c8299930e945704cc7859a13f42bc44bd897a15c2662c539140f15d456c8a07180d330e2ba8af717d32fa41594cc187020b5265fc57515b20af265ec375193132ee182872c830b098c0c24cb9860a2caa65bc0e501ad32d601a84f896430e9459045a38442025a29ac5a30a692bbe577834291d710244754cb3846605ec5d081eb0e4d2f560a28bd5028132c60ae8142995f09e465740b583f202d40a14caf84f605120acc159028532b627e82ff0aee0ad25fec11d17fa14da651c53b0ab6328a655c1db194532a61d2823315f1329e29c85591947328c08e4ca583b6005c1a184fb0b1a14cc2b7811f08522f5a651c1470df60732162c5950aee0d0c16282b299430f141e682fa993f13f42ca85d080a3031c0284c9d874a0bca62bc407117130e662b8c38993714cc2a88ae699330b9416a4ae3874a2b8a64bc03309f930460ed8c10992b08d46304c93846632463488ae698c305ec6308c62991f0bfc5eb4c8d863e2e42642c39b1909322e18f82f919130f1c17e4c87806a0df42ae4c8585fe0bea641c59106890b7e08682de842b13a410a45b784b616da62cc11118b130ce12c8c328b63139c2d8437387fe00841b98b3a8b3f0a942cf428b8516138a640c28b020d2fee1508bfa98ff116420d4c7d8336051263dc1b7034531e623183ee98ef121422944fb83b613ec1a14c7587e2116420c4c7387e211645988c6f095e10d2638c4af0da931be22c844698db0c8c17e4b0f82222c3a635c165024931a62978b40983330641474c1b87c2306a5e7cbcf09352e7e1e38b9e98cf0b945de430b802e0c2a632c1bf011d318e0bd816e98c32bf408f4c5f84d606dc0c1406d80da05c262ec45f099612ea62dc5550b1e073c1a281d306ae027262cc1870cb1315e2318c2495f70b841fa841c86830d6c57d834098ab0dfc5784b2d81ce03dc298852684ef005c59640f987c209dc07c4c5384b61312628c273051d014e0ac821b00a5087e10f821702850d1e1d3834697230b94169418b9722012a0c3c1870532062a22ac1b506761152193c2a105460c9a627c3010b4105fe0c0817f053931361a18afb95f60aca5e3c05706420be20fdc1fb0289054e0a9801b07ee2ecc0938bc702860a0410b84028437086c0a14c4b82aa08740a14c49837601dc0454c4786b630f20b0c01b02c2049a622c1a10289310e0928263024d15162a28856816b089405a43bb86f601aa05dc3bb017531060ae8140987f06f412f829c987b0ad457d8344987710dc1e9843898730eec17d4c37860a0bba2d5c0170b5530d62f08b17098e08e40734c33885230c60738c2f970a131a142c28509c530b60e3808e98570fdc0914c2988b2309c1448444984f11642244c25878e0f341a94c2386ce308604e8097183f0884064424788b210e2122c2450522091a609c17b182530762ad81ce983709dc26f4b1586b62c5260cc52f01cd176e0c685da97df0bcc18b8bef0b25305e2eb8acd02de10a42554c15847205c2609c013174130460f881cc981f0e041aa4c0d875208e45834c0b874a0d12604c2130935301e00b82b0980b0d6c1594bfd95ca073256dcadb05e112f62d1842e80db12f40364bfb82260fba5e3c01b178d2fbe1ba834697af005c15a4b5d96ba10da582cb0505dd2f1e0a98124976315bc2a14bab95f60d0a56ac01715a92d7617f817317620bba5a6c56f05652cf611a8b0c965b2d741584b238ab207421a0c35b06812c7608883fd07dd151e2a3816e8087010c0474085967a14440424b1b87460d1a17ac2f5001d28561438104941f118c1df8352940306345e349f985020802384c5e10ac50af618282b505e20d5c15e46fb83d6050a37bcb0902dd1bd60aa81428dd305545d981430b8f06340f58b2882a3054423182a50002044458d457d84ba0902216c2a516a1100e13181b705390546203842d02a2000420181551091100e202800107ee21242078bb3028606840cf85c710e6006c008875310ce1fec182817d804a1cb20a8c42d0afa0004202815102aa1ba459141518046100c092817302da152c56c817d02a228522d7c19f165905460a880230806049409381410286098c0cf8217053910b6202842c89270d6c23a442d880e00042be8bfb085a007c2494545860a214a249c00107ee108c249854513f205545fe454580020fdc2a28844892700041fb8b61092616bc379c40f02aa067c0a185c7824e049410b8263053916be4fb8a01060a0d6c157c2af0ae215fc1778317180a164a249c3f7092615160aa814303d6301a249c49310860c1458e835b1099124e1fb83750922121c246859305aa301c1928443082e057c0d182810e1110b6000801f17f610b40008bb3108910b60008bb307ee) (ReplayFast.packedGroup 6 0x32346cd88f90ede0d6c67b42ad91fa33f43b742ab84060aac1bf81f51a822dac1c38d65004e0ab42b2845f09022e943e6448187e6027c0ae814119620a04100821f093a12041ab8aee8acb2e9454b42ad855a0c821c3c2ab06fe07d45b58203070e18e46b280270aca1f5231cc2a3022620322b2c15d028206345ce438785560dfc0fa8d41055a3644190c2f50fa10ab6101815d055a0bd61ad8aee855b2ed447642ab840608cc1558a95074a24a417a42ab855a08cc101811305460aac27c855903a207ac65887d312520e9c4068aa8855b080c55282ad004e0bd666787d2855b08cc27c8c930ab2277c0e781551b410aae016802711de1f4c00c8d9e8407027c101856507e60c840088017002a0e1c155837f03ea2dac20382ad197a2d845df89ba855b0a84065809f10a2117c20083ef178e040431c88b08557005400b801107e6027c10182ab17ee079c4df42ab8542005c0f882ab1b720444119880d01960cf412283c30dfa0e9c1d28aba855707c400a8017002236d441e82ad0556044417a8758870f027c101833d070e285c1bf81f50d1a1a2c5b5880d1b050c862b28701172e0c841198daf06fe07d46a08c55074a23046b28d311a5532f6065833d048a0f0c5118233074a1bf2190c2a1197a36bc1bf81f51a822dac1908b911aca009c3d94b979a3e08cc5cb8a21074a24a463387b0972f08cc1508b97074e28dc65ec80d0016322a5cbccfb1252232469687b08c7303d431c4ad1862e309a50ccad117951c062b2809f04060cf41c38db106fe07d43468b6b0d16203468f8a188acb1c041ad8b971b66004400b801515de0d6c6db8cbd0b2a156c2b281f1137e0fdc6004cbd86b6302c1a18cbd0fb536e65df89e69b6f213c6dac1f1046607442ac8af705ad36ce380835b15de347c4274b978e020d6c6d98011002e00545778a17942e277c3e981f107ee2e5a6d9c70106b62bbc6d8cd1f142d1c0644a840710990bd61508b9105ca0bd43804daf806635926d6cc01181536ae1508b7e9b530a844064da78282050c67cc18d19f12e5e0b2812502e62e5a283c3010a0d360e1f98d8313c133de0138cf69b4b064c5ce41f986b607e2004c0090de532162ca85771909323e0e9809c978f002c5e34ae9802e0734574855902e615d4647843a97af16542bb8bd69b4705942df42d7863e0d141a1839b06ea0b5c17e4da183a616fa624cb9105ca057400c8c489b3f044c5bac2a316e90c864658321143136764f081530fa9366e02b8bc69b33132c21d4d9786f6313600b8c4c9b2b00d46b24d93880a27326c8c0271ac92bbe1198aee9b1f13e466a4b65959a2b945b24d8d821204340534bf7937e2fdc3d84d8b86f627d26c4c37b0685361e0f38155024d36162028a6c9b07079c5fb87d49b03005c27e4d7f8342309a2a7c54f16ed1236248848d199607426bec407149d31560fa8c549ad735ac0e84d7b88b210d26bcc3a7152d35de4ab8d75880e251a624c1411892013a6b9c1c3011935c60c68d6f89ba31ba60ac18d182935b622c841c9997332c2564d6b891e12b26b4cbb70ab1359e10c81fe9acb0dfc0fa84f716aa145457280ad01a602fa6b1c2351a8d34a622c8d289ac3117c5984d0f802e0d6c6878cf49abf12d425d827f0481357626584829ab7101c4484d59804a33da5dfc3a5046617bc5df8af09aaf00a400a8bc09a4300cc6904d55846a34725dbc015176d354e27c85da9aa300cc01688c49a9f156c5e14d1d8066347268fc0331a3d176e2ac854b0bb533f611b83a71253009c49484f716aa147c5728cfc9a9b0d6c67a4d4b87462f0627e8b550b0a2f025f4c35b17d11cae11a872a969b04d40e84b09805e08d458445a9874a288a217c2d91699046e217811a892f16a424b412f823604bc0b64d49846e351e05f802d0d212ebe2bb8585175d349e0fa8d269a8300b407a8d4109ed35160bd8b969a4705ec66982330a96348c3934cfb805a03d467d84f69a870c945da8d29082a0b4a283c3590a0d350628a80ac9a7f00b41bf8b5495df0dfc57780be9a7b101c52c4d3b86e2120a69cc441083934de1d482f09a6b087c14e4d33880e27ea698c3251721178e2f180be9a5f08d44b54d2d86422e42379c6f3176534ae01380330f5534a619281a108912ebe61b8305175d349e48681f112d133ce1fb8cf28b5705cc2d54beb805e2faa60ec02f19752c1e11983a5174a0dd42c983170bde280458341f983b6307467a415983f20562692c375068d2c265848b0a9a4704e427c45db8466176a690c1f117b9347e1198d1d83e21caa68dc3f113b534661ab82b2975f0c5c5d74d1789c212da68aca0719a9344e0c98d1182f605b2687c53b0ab632aa2e3c1470b8d281e1828a069a1b0bfc6034d0b86ea342618f85929a0f33740e84d0582e62e9a5e1c3a51785340e1d284fd178716542c28bc29a0303d411980d881530f0417d409983a6039419f8099017a02a25c1c17b17052fae27c8bea897b12f415a4cff898a2e165c28b788a9f153c2964cfd81b202940e84cfb8a42036267cc1eb1739321664282b499ef13f467ac5950aee2fa25ebcbd7190b32141a24cf387e62772644c02d09f92f1e5e3832119112b5e1d28ad699e30fc452a4b1f860a2c7a163c5d1058e0bca5f3cbe70395154e2a981d099df08d40b84ced87ee0fcc4aa4ceb87e2)))) (q (q (ReplayFast.packedGroup 6 0x180c43f884b10d2221c41c885b19520c0400b839d07463484412821511260384318823d044607a227dc3eb0876074c12b84fb01fb074c089800b022221fc4258869110e20e442d89291952005c690852f104a204c2f480df01fa03842af825d0942090a27dc2570216044435786c10c2221fc38b8869110e20e4447885b12520c041ce84fb162e0e342b44c518c6610a4311492990fe221c42d8ca901cd06d65a080e70caa032c13e857c835b06b46284087836a021a006c00d125131b602b87fc98d7031405b435586a20f141aa4c5589ea05ba583c2a5160d3136172804e981f25845fdc40713392fde4ae8407130d2fbe4f6840713792f8e4d3823512e501b6017819300d92f5e1f38bcb981e0e045e3c3c506a12efe02b8c6c96930bfc5a44bb386ea1c1a54fc4fd0b0a2a7c1794bab86320bba5cbc31f17a12d560c6802716192c4e22c84368c7b006c31e4b0788c62cc2577c3f91b312b261d48cfa953f01a45864a9782e61bda541c4fd015528ce18b8ae09433004416b4a17940216b24f7c3f907dd27760ed8bfc937f005c08e49b985fe2caa494c00b07dd0ade15b83529183004c0a68ad28fab2b9c00986908f3b0b84564476d80522862380caf715b22fba37ec39b0a1d1ba60aa85be8d1b070c047468b847208d44a4463d87ee31aa05cc28301720402304c31507a610da2cec59d131635e4547459d8b3a2a7c1d4898c8b3b0e941d18994875b0bb42b4859d0759181e00c82d68b6f181c304800e84d309a40c145a9837e060a2cdc63b0c7a003a2b2cb130bc9154e1418d668a7b00bc27c451984d20a740de81bf0095145e2428456881b0f1462e41fb8d2210320cfc19f03f5062e00c80c5031513b62038aba893b127427683a5074e29ea276ca83075229da24ec98913020e8c4bf4481890225644a883a3129d12064f783a9074e278a23ec47d1456258c1d48a1a88fb11f41d383a312c111f62d4896a838f071c045438788c20d4a1bcc3f108b20f3c21a4377842e087423e4343848a090c13e80de866f0d6c62642f9828e2ff216bc113001d00d601a80ad881202b201ac035063e00542038b910eb102ae1ad8c84806b10240f8803500660bac16b80ab06b613f427b8d1d066e16542bb8515046a0bfc1a28343056636341cd837906ee0cc417d83ad00b2166c39084ec81570b5c05581f1006a00cc69084f91a3a074c29f8235022a33cc08882a3080e0fbc09188ef06462aa4107845f1321048e0c98beb027605cc0a3812285af00cc16b8d9b063e02ac08a80350066101c1c38d2105f2074c02c8ced115e04a40b98bea85af0d6c2c882d681571024055840700660e1c43c40c383e200cc0614387800a0e1a055c12b081202aa200c2a318f10f7e27385b680130fdc00442df87e231fa054c0590151083e02c8cd6815702ac01382df041e00d41c380591aed0e1e18f82f985fa0be41cd82ff070d083e16f820e870f2d54595837505b20b4216fc0ab029a07c40138bb71a3a14e429f8bcb02d604ea061c4f11a4214f40c9813b022e2faa056c40710f102ae01a80ab00b202b44af8c8d0f0502b601a80ad129a32343c040ad9a423474175803503aa208411a8d0b006613dc28a84fd0b2a07c401a8b5517c60d0c056835907be0eb428c80c2815702ac16f8c8b13710b7e0558c8b041f101c4ef40ab9916083a03bc0ab00ee0732107c845041e0dfc43c420f83e200cc107835703e200cc690807717c5083e5eb8c4d1756145c2ad83310156073410782de86fb064c594432188be0fe45fd42f584be0902156c4cb09690aae16c8d0c80a70394647403580a60df41568321002e005401a82f482a710144f340358642005400b8011055a014c01a837d02a60e1c1fb815505550e1e20287a485eb0bd41c38155028633e45d94387974a1e7a0a9cd9f02a632c40f587ef046603d42a9432180a6365464f888300a60ab41c3863905ea365401a837d09fa2d542bc839b074e0c843f4438780a60bd46ca803506fa13f46438b550af20d6c1cd87e706430b6c59582ff059a0c5c17b42f5999e0ab6029840905ea0c841fb801508120ab40b284050f610c8600b8405137d0bd60298409006a0df46ca8c9f14420a8c6438233196a2d541ab835b0a9615641d38a33039e28dc1f981d308be120c2658a2f19a610044df42ad80220aae093812503a605cc101c233039e15545668cd080ef074c05e809a80a7027c19e820300a6004400b801500ee14343a3809987ee1bca03bc053002a005c008820300ee0dfc0fa8b6b1b3a02641f9845f0902361c3ce40998642054c17a89dc80ef277c0a987d280a7080c04f833d0556014c04c850d00ee36441bf81f516d60a840898b07101a1f7203bc33d013e14341bf81f516d6350431c8d9b00ed026602982030556108404c8d9b1b220bd458387d881330dfc0fa8d411b220bd43b640779b221dc2029c20305560a84089809f067a014c04c850d00ee009c24e845f1662340c559823319661ba44f3409980a6080c1558639191a366c04c82ac80a70aac0298099805a03d464484f909ee33d42ac851506ae08cc67d80d50132073a029c2ab0406027c1c38565004e01dc0a980531172343c47c4565960e13f46a68ab6893b08cc5838929074e2aea03bcb070fb5014e5c882e502ba050465880770502014c10043878556) (ReplayFast.packedGroup 6 0x314c058865f08d2127c33340b188521aa4234849f0d5902be0c280b10222024c0038097044207a412e8249014601941f580af166a2cdc18986c10cc61a642dd820b0a5e0a3c2f48306815f061405881110126001c04b822103d2097412482990522028c03283ed0016093461283c70d82038433186b50d32139c0898111035e17ec0d885bb0a5e17a414381fd019a190408180c5015e05a4347864b04e208242d341fd903e0d6c41141af8216044c04780c5008a07f4081864b0d1e19040d782710412033460c424d8222024c0038097044207a412e80a3049a093c1b08335866a0a3a1b0c69f08521a4a19ac11102f608d4417430789820a1a147c11102f620fa143c4c5046a2172127c24d00ca028c00381850222024c04b822103d2092414c86590cd2197c212866516ee14ac2e7824f0552195c07e84110c8a199c1c884691811093e43584c110dd09361f58065014610ec00380930222025c11081e904ba082c447849f01a5082e449823510b5061605881110126001c04b822103d20974051806507d6185c31586270c3e0f1c59a843b18a2084c0c281e30766082a109c00707d62cd41d8820b911e21a41ad888683c704440df8952830b224c11b885a816302c4051806507d62c4a074c0d1030a0d6c5f140b18126001c04b80b10442127a058c00b0222024c0038097044207a412e839b01c2028c05880e90c6218cc234862681d3024c051825d01a60fb41cd84bb0522019406880e90cd206dc25484e30d9506de08889ad02f62562074c111094e26b44ac817b0cbe11a433340d38d3e1a7423486948163002c0888093000e025c11081e904ba0e6c07083ed014612ec12482990522019405880d3030a1a7c34e869509ce0e4407486a10946225a074c00b07360bf4191843d0116041434d85f50c760cec074418581a226c411a897681a70fb41cd84bb0c66187c25388968163002c1cd80e107da12ec1a98007012e0444240812d0162185c319861f094e05ec56140b1800e002c06780d10b36040c05880af01a504b64cd89a3074626c2069c69f0d3a1a5434b8689067e082c2cb40a38126001c088826707ae028c2d181e881470f2400583d305f60fb4049835307ae099c032800708ce11e426a84cd03c6025c051818501a6037c13e80e081a70a5400383eb0582044c0888245090211f424e824d037e084c30f81b701a6188430980fd05060a1c30a861d025a1862109c25701a21a7434a839104262dda126c24f0c2d06de31382a90c4506161f6809307920d4c00383d3099a019413383d708ce11e426a81e30222025c051800b05f6090c070811308fa120414e81a5030a185c31886270c3e06fc2748391049a034c0db8613020602bc058861d0c52082c138833f09161cf45a54185830a093e32f86670caa0e445a08213836e14aa0c2c18501a206fe0bd8824836f173c2038494830b095c349869d0d2a0e445bb852b0a5a173c6048649038607140dc85f50d3619bc19a84270a2d028e33186bf0d6a1aac31582570722042c5bb852b0a5a14bc2cc848506c20aa435181850486028c34c418589d209bc14a80fd0c9606bc109828e81fb012459c40a3853a069405182130c96070c0e281b90bf61af43398335084e115a051c4e902260a3c13881ff0d1d019608880a300ca13540c340a384c60444599829b0305019613180a104c604440c1809301fa061405181bd036e06fc08583ed07360d4c23383eb0222061c21183df0d721b142ff867509d60cec06086bb083a1b14042838300ca0b3c35940a3830a0f5407e839b08ce098c0888215084616a40c18295034a028a10ac111030d061608881c10866061207ec0fd042a0f541e3862a842b098c05040fd84c6119c07e86c1078e02861f581110142061a07ec11107be108c0c340c187b60cfc1c485010b41028e31586330be218b410a833b098631dc2f340a1886a07040c1409381420dc404940a18222108c0c383068127044404983c50b7a0f441e783cd0016328400383eb01fa10ec21a826316661cc414982070446085c05180c1014218343088b790a5e17a42af84a1094e090c2db40c18d7e1b245bc852f0bd2157c25084a704861a72050c10b07da13a41cc80a10d5e1b0432680c1094212d425d824101960eb421e86b281831b04089800b0222090c070869f090211f4127814d0a510286005825b16f214a4295852f0a3617a4060855f013e128412180e10206180c34780a10c81180e25081130222129c240847d029a1922051c3ed0c5618cc31186030c621874273810d0732085405185e5098e094430f82410486032c25a83ad087a18921d6c3dd06520eb2051c3990a36030404f80a3070a18a210ac4a1094e090c30f40fd87a204440c380fd042a185a07ec3c50b7a0dbc1e883cf001632841ab8111030e0854334825b01f916f61f68bf28a6b0fb4088886510ae33a464a8c61110a08ac25d430787a2085430b83cf0cd2096c27383c50cc60f3432c800b194204441b8836f06ce024c3028535060e20d229ac669084a199433183ed060a0bb4435865d098221bc21e84b4860f2204432887d10ae14d4183838d0b79085600583d1079a0f141e78ca106ae0dc41b7836701260854089811102f620dc4188835105a0c14494c2af09f71024419421582220fac21d800b03a6044c27d862b0c46)) (q (ReplayFast.packedGroup 6 0x19da0b5c3cd07d604446bd818682d3002c1e280e107da12ec125816903b608cc11a8371136105a600580e107da12ec0b4816b09ce061431584a7098e1ccc384418589ce042c61a856282d718cc360810b01a22d0438e8b2e82d308bc118897a8213001c1f58313058103de32683df0c2902be14a81828147018433c8685094208f461980a10ca102460308091019a0f140058ca10146044c1b88367144e287c1d2862b07be1b02051c061000e044c00580a313fe076c04e836706ae32845128ca91439028e030800707d602bc21d8173014602740898061001632841e289fb06de0d9c4fb89fd18160e942c7862b0d8219fc566825316ee2dec61740a380c208cc0ed80650ced024603083ed0226002c04880a3015e028412f80db078a12ec070896b12b608d40ed867681b70184066c007013902be03080a5800e024a051c061000e0fac089884b0876024e1e6809c812302440308007022628b41b8809c8123018400383eb0226002c04e8371079a0f144b3843b01c2019612f80a080c30fb41f5809300ca028c057847b044601841e380cd173e12d412e827f053a036c07b80a502f602440058061078e02bc0668b9f04ba028c1f684b504fe090406f80cb0126001c1f5847b012e08ac23381d30226212c42d81cf0aa214cc0848169137e21a420b8b3a82130534084875482d319342d886148213031453f8c81177e0c5207bc0f7022203e6203883c81ef044c088882c81b7116c21b40cd8016024403083c701b6038405283ed184a028c04980cd0c661ae434f86c104ae03440738be301f2149c1cf833f095214c435d86cb070a138c145809f04de03dc32140cd819a002c0488061078e036c07080d30c3d03e6005809100c20f1c06d80e11055033608481690016024403083c701b6038405280af08ce0f7c21180cd0d3218ec06780f8819b129c32080cd01f105a60848061078e05a425384a505161b0a0b4c09100c20f1c06d869909460a2c3504109814a0964057846719fd029603083c7012202bc23380a300ca19a408480a481b7002c06d410980ca028c33480910c2e096c03083c70cc60fb40578467001612845cf84b518a6097413f85e9048214bc0da80de814b002c052865501b709741a140a58cc6185c2538c5318d217a2030c0650146029433480910c2e096c0308655012619641f5843b000e0f6416080af08ce036c12d820b01a6032c1db80e70a5e17a426282350a89034e0698861046620aa069c239046a2072052c06107d60194051843b000e024404983d905820294357869f01a604241db83b501f208e41474109822205ec081c831060a20d207cc11101bb06fc40c40d38416034c1dc81e2814b01841f58065014610ec052869301ba082c06e8061014a0cd434940dd814a024431180af08ce096406dc4a119fd034e119885a814b0fac03280a30876024404983d903a610a405283b1076a0ee4058c82510b608cc05840a5815e119c21481d30126028c048806507d610ec1ec839b00c2029426e88930416216c66581ce814b09641f684b7014a03cc0698429099217a4297889301b6082c35040db88520964252861f01ce216c66e81ce81a71a4c35884a5051e082a052c00b01ba029431186930d6218fc25280cd036d029612c84290992177c2f485ed0a5e2ddc31a86130c3e129460d406187d60194051843b000e024404983d90582044c12e80d3048a090c1d983b701b609bc13f827904f6029403086330c4e188c31a861d0c26186462884e704b20f8408481a710d2216c425887f110e07b42834061814a0974069824304f609fc14a80a3012602441ec824501b6032c057846704ae039c2938531020605a436586430cea03e402e8061011617fa0b4c4290b61040e358863f0ce203e402e8061011617e2052c25d01a6090c13c827f04de028c049809107b2091406d83b30196019433486170ca619ac31b825b07c22cb404f80a5070a1982069c25d00ca028c049809107b202bc23384a109660ee4120827d01a619a430b866b0c6e314c2ef85ed1835034e12e80a3012602441ec83b9048209f413784b3076a0ec425083eb015e08ac032843b08ce074c0588c5104ae2ddc293852f0bda17a40698c530d5d034e21486cb0c860f8426f40b18226078c42d884b10fe221c20481cf1a9e21d2048c3ed0146024c057846700ca074c13283d5079603bc04880b10482091413f84b48163002c17d83eb08760fb425d80b10d3219541b081e310fe0ea444940b187da0d4c1f5843b000e0b0406980b10cd1034e1f5843b07da0d4c00382c10162094400582fb07da0d4c1f580070582044c32c86630c0a197c23e849d094e0e4c15484c50cae177c2f285890b320d7c19f866108121674167865d07ba0ca4176831a815f028c032809303a60fac08880af04ca0f541e580ef012207a421d8293040e088c12080d30cd2198c302865f0caa199c253839304a211a45e740d387da12ec1a983eb000e0b0406980b180160bec088820b051e02c435786c1090212741828534816310a405840d386c2034c44740b1894e1aaa057c1110146019404983ed000e0fac04b822103d2097405784bb096e0f1c21d80b10cd21ae4357869f0426109c362843f02d619d2058c185170a019405181110126001c04b822103d209741f680af09760f1c25081850abe) (q (ReplayFast.packedGroup 6 0xfb407084bb00da024c34c400780c2001c0688061000e028404e40938222024a050c3eb008a001c08883d5058220c405183d507d6011408880f1014210ec41c40a387da0f2c1a9800b07aa0bec1f580070582018424180450222028c4f289e306b6040c35440a387da0f2c1a983eb07aa01842418083008a044418286af0d561aa423789eb01de0e944aa40838162011403083ed0016044404180a307aa0f2c17d867f06a603bc0788d5f0901028e03080830199024e3458111139e08cc4ac4083808a01841f6800b02220f141e880930cee020c07084bb046608d44ac409380c20f4430d83cd078a1a141f58093014610ea049c061079a19e40228111042a1944214883880db0fb4005811101c212ec240404580c204440228423014a0184003809300da076c03083ed07d602c406d80e709060184003800b11020bec1e5809c81cf002c65083711101036e08880450846061c0bd8c5900da02c433484250cca07640ed8061060a036c1e283d10cc6185c1768b770cba14bc2f48c53094610f433540db87da001c1f582c1090621aa058c061000e036a036c061000e02c403680db879e03461eb809c816301142118061022202960c3817b0ca1024e1ea80928123070422440838cee186c34283ed001619fc07084bb01a2129c4bd406d808a018400383eb001601b404e80f107aa0f2c05082c105f615140bd865880db01b425083c507a20f340058ca1008a0dc41b783670106130435786c10122294c0bd83a70cd225c406d80e081230c141d18a3c8107290452b8a5f060a0e8c355406d80163284036808306e2295a041c36f078a0d5c02283ed06e22904535817b010501b60ef81dd00d9022600b873680db01140bd83c507a20f340058ca106ae0fb41b7836700da298c5298a3d010712ec00b822b02de2ec439b406d822601b469e89fa80db01b45228151148501b60bd8017060a2c7c39b84bd0c4615c4275810b01ce2b34297816f035a05b2022c3eb022201141ea83d700da10d421d81c104d101d62a5852301ad01b602283ed07a20fac03083d70906024402283d500160f2c17d83ed07a20d4c030811101de061c0588650808b0184003809d00da020c03a8061008a1a1412d800b19420f341e286790cfe0224051865102ea21fc176867b16ee14b429784850bd2157c1d184a3110e1a1c1b18869087a0c042298680811319fc34283ed001619dc25d80e101a2129c4d6406d808a020c03a83eb00da0f341e2843b0112028e1f6825f030a12d413f80a281130184022808300ea01b41e2867f0d0a096c33b80d1094e30c2036c08300ea0184022806d07da0fac24181090cfa03a40528d7b00c20fb461283c706220222074c061008a19f41f5808300ea1a14036843708261a0c23483de814b04440de825f0305022633f83ed001619dc25d80e101d21272022c07500c20fb41f58d3b008a01d4044809190b6076c447408980c2001c1f5809308690116041807500da07140448091044a03f459c86a7008a104c2ff86c906720e5410885ff04a6029424d85cd162e03aa052c4e904a6002c0ed846d0d7232841e286c110ae17041b3839d10b10246030800701290226273806d038a020c03a80610826105404886a5011203dc2f385e90b0e04b405286ac825b14bc129810b0662141418480e7171a0e8435b83c50d7d03de129854d0abe132435b84a103b60f341e286bf094e03da044c08304a601d4036814707c60e3c1cb86b70c1e0f141e682250d7e1ab459c8039008a17f4044855f0992128425381db01ef1a740b580db84be0612044c5e70bd2140c2c3852f01120c2c07381b101a23152048c25309ca02442f48395073214bc30582251672011407585f6810701b4030861b010601d43198413082a18c4310839501230844272846b0ac9020e030861b00da0fb41f5800b022201d43198083086a10dc1e68c25078e0c440de84830c4e18ac0c1846f04be12ec070861f025a129c1198a6a8107018430d80750c66095431680cd079a0f1431180830c560ccc22785b90bc2131c26484a703b6187c12f816a8107018430d80750c660954316806d000e025404e8371044a0f143158083030a187c2538a6903b62b0a041c623066618cc1f684a1097612d4263827f0bce0a740dc85170c3101b6030800700da0f3c04e4075800e0f3c030809c80db01841f5800b0122036c65083cd078a05a411580f70d0a186c32386790cfe096c0858149029605340d38245030a032c06f825f01e610ec43f80e705da14b4036867b0a06020c3fe80750be5069e030868509ce0fb425084b5098e179c2f584850ada0644336843f08a21a02051c2410196028a07bc16901b60f141e6800b194202441f580f70292052c08b8065087619a430b86590cc6042c0d386630cd20fb433584b50946091453480cb03b616c20d3c25509ce069c332843f087a193c32e819303220f7419482ed0ada162c18e41a784aa0ccc22885670b7206442f0864f0992110c0ed865d05da295207bc3ed0c9a185412a80f702d6097c0c284a1096a131c13f85e9048214bc06580e6830b002c1a1416b87d610ec42d416981b60f14048806107da002c25d80e102d2191c32686150c92192c06884a712f603de0ed80f682d30f141f684bb079a01841f58149029605ac21d8185022e05a432a41858416) (ReplayFast.packedGroup 6 0x2440afc15f053904660e9824b106204640a2825911c6233447085571151096640f827704b21ed213bc01306860534421424b836a0cec13b8c07049605ec2bb8be50ea90cee0da833b06be051c0a18b2b005e00943cb435f836a1d1c1a1c0250ba50cee12588b30406228a19cc27702f6221a19ac4e10af90cce0a689be864f20ec1ad8830860706f418181ed863e0f340f64303863e02741e583d505ed04660c684bb09720f9c21f841b028e04643e28a8511c2260c1938a3e823305ec1818118801b0c7c1f88c270126116407e800d095e0c4421a4091967e02440c4433185c22eb2194c3a3046a123411a83a316b2123c2bd4327802606b60128c92824f0044092812702e6074c0d6431d815a1c14427430b880e222a08cc17b02310c260bd8546860f12fc24942fb805a0a661ad837f0ab9095614c825485db0d6c6cb429987e20a62166c40910c50af669487fa85330c741848299057a076c66c832910260c9c3aa82fb04560a64012802b0ffa21d41768233060e221c412887f16ae0e6c185835b05990ca615e83270eaa009c18e829903b60ca40f58143028e2b4a194c29903b60c745ee432785320c242338421051a21d218ec2bd002e0c2a17dc30b05f60c266ad884a85f70c242a88533057a0bec2e389be86170fd4434430985322b9c15e430787ce08ac1198235104a224c05483c117e90bee15e81db05590bd60f98da485db204c5eb887480e30014038804a85af00bc01b87f685a3016461c42cd868a16342178bb8858f076c13742c587d60fa45a842bd87ee0fc441c428d880a224212ac3f110b5084615e8301189e15a42e785e104aa12641468211098e11d212ac47308e2095426342bd89ce13a423842b782d60aa416242ad87e20a661f9888e852b0f9c00b829389e613f42bf82918aee0af203fc05500fd0a3e6138b49048f0fc4123428987ee346a143c81b00aa1fc213fc2d9062e0b4213ec3a30e02152c2ac8a1719dd09ce009874a844b0894138c03304e10896112889d00521d72112c02f005a09ca10dc225043509ee13d8a630752294a13dc3a5074e296a13cc02519b109ce012877484e300b4013876084df05ec0d6426997763442132c4071485098e0138bdc82e307c40b8425f880e274a12ec1eb17b909663e385570f89095e17f8b2084a7001c1508d6084a3117420d424f8042172a126c40d007107be0f7809f1a4d039e1f880e68433005c15940db8432036a11dc233039508361f784770869011e0238d7283bf0a7c5be41a9802e05ec29c854b15ba047c0b7816d041a06a40ed81df04e608ea0b8c1f5142101d6119807502e1092e3f7817b0ff909261198b0c848707c41be4241910e05ec41b423188121d9a0fec407123107be48081f31219069613d814b04810486144827b096d00e601c80af88be021e0038b308073116422f84cb03fa0fe423d8223046210d401c817f078e2e7c13f81ee807300e411881fd09960fe421a826303060a5417a8b9e80730a7c15081fd0462098c22f83f9099611ec111842308ce12840658243086a0924125812116ce02bc20e829d05d216a40d2803907aa309c193805d010e130c2d885e70c5e121422840878d8e021c300424b8512100a124c3c703dd090e265845f03822f4c68b829c84630fe42658b12845f0ecc1b3834e82d713f42bc858502d60b12114c0190859089e1fd830f042508562ba8af717d1084e1b78b368417079c576420985c21bc2103c4cb16e10136062804c840b004c5f0404d800a0132088c11107ee06120fec45f07f235720f7c45f055907b61e282f683c709746578c7d1a6907761828ad505e106be26081ae83af0ffc1b4846105720adc59d41c587ce0d420dfc1db17b906f60028c8a836f0e9456c8af7058d06d600b8b868323005c0c88b86836310143ed41af81ea1b8a0d6c2350409069e20287588323004404c415f82be04920c2c463054a0fba0bbc9a5134205444cb404f82ba013a0b5c2cd067e0bca0b4c3f514fe0f345c4408b86b6005c19b81db056633d42b9855b0b4a0734245847280ef1454572807680130fdc088800907dd013e0a0829f05ce007402782d700e301c4045414b85220a640d1414987aa025a070c539137d02e606f80b901c104b622480fd088904264ec81db1535041e49c83811529040e1f38354811706ec04540fd8512138a07bc3630ba903c621a8c5f087103ae0f98bdc81d30fd45798afb044e127a073c4d51af500360068c8a81b709e461f408788aa144404340d188c20db41a840cd87020d3a05cc27d020d02c6114849e810f0cec04340a59066028e0bd887481432b9457a85d9039e0d1423784aa81271164222408387e235b2036c4ad02e213740c6844a80cb24dc48981db12490186493891503b62502022c0b90209001e1f5800b0222011400383cd079e328403080650876024c04186af107201b40814093800e0f3c1f583cd00c2019421d83d1008a044430b8c511071020e00383cf07d60f3403080650876002c6508357008a044c088882d106a20e403688310206020c41d8365125220da041c0450222002c00383cd00c201941e783eb087620e4650806d020631640bb882f022620b4115808303ae169c0c881ef165101b61b7800680c3001c1b3806080cb001c1e783cd00c90186005800719420f441e783c5008a))))) (q (q (q (ReplayFast.packedGroup 6 0x25c4cd835b05fa26644ce80170192262c6758459042a14e42e18add02e6091c21b82ff097e2c54243847081c30d6c00b81db198603820ffc94f1332267400b81ff0f16303c0ae830283ff26744cc84051316303c4a7899d03fe267c00b8d29115625c401282ed062204f609e831f850a31ba188cc0f028a063459e42fd93322674607814705fa0c4218dc4ef05bd0c4616f84ef02850bf60a3801705fa1e2c181cc0f176a22ac04182ed05ca00c44c542fd828e005c6078bb511560094176c00701060b6416f845907f210144c582a1137208320ffcc0f06420aea0e3c1db060501ce00d816517222fe46268073038d032616d82ec80df001c064404b800e006463580c516fe2dbc141804b03fe01bc14d8ce083370b6c10c4097812e0bf44c540b1988a285204dc0b10336026a186c461178e2b2a04bc971012e253c17bcbfb12c2097600f8098849f110420d4097932e097404b897f05c2093a04bc99d0702241c0fa8017080e258417b809708c2118c4cd899f03b61bbc5fe8555028e2b340a0818d19dd025e00382a5030a2cc44cf8999012e0b1c287899a85ef2674203896107e6339c21081db05ee1e2a12ec25d13390c0e009814d03e22ff212ec997060632643c581db0e0e25fc0098b951156009412e8bdf120d097600381031702023c1b380cd04ba0f246bd89988607265c068899a85fb10144ce42f7802a0e0448382e3804e2f7a137c6cf0162107a12ec46312e2267c04bc40712c212841e183c5133a0b8c12e878b032209bc5ca88ab004a025a171c4a104360f0a137c26f04ba2672137c1d306a211844cd81db0dd2253a12ec78b0702241c0fa8d690b59086e0038c9908420d2c064c3f31701025e202898b080e258425083c3012e086c12e80c907022e5204bc3cb078a025c00f826f129d0976202898b080e25841e1821b0192067c082825d16050b061ab839b01990aee202898a82c307840b0429180222f020ecc4e903b6076424b4277915e0c644ce425b846634ba125c17b10b502de6c28a50808b011405b4113822601ea111c223046a08cc4d6422394d208e44ba41c58632331a0abc02106d6071415d82e300420dac1c082c107ce055c1e58c20838b00841b581c5058107b60038184839b0f1c0e6408f878e0f341a740418386010404741d783ae08cc11c8a5083af25bc11a8994839b0dac1a741bd87aa02e20ddc36b003a0b8c5f682bb07ce30920cdc223093d046665b809c81bb0b840eb40bd800e203205ac007160d0246047868d185a0a6c5e4407b88c227ba021cb5100aa147403d81bb008501a62c28290809308e40cd400d80261db2005cd9b063e06f405e804905a6322c2c9805900d20dd400684151722102c0488b970496002c0da80d3112620fc401875b02f608145f58cd510a1002e18f81bd023200341698069082a02f42058091191601641518d9b009207b4208800b07de2e5c12580b51052101c40d40b581ba0cf40cf8143028204140f5818d016a119426c847f03a605b42a185490a662b9457f81cd1291092e40f859306ea034c4374203880e24c20d7c4070f91066e1d3857a824f101c4724125802a1d0a08cc049067a0462069c3a701a504661c28d0881a708e41a3857b0b1e13745668c150895012618f80d305ee0f3418f80d305fa0b4c17b82d905fe01640cd8049017a06f4034831107a6113420a84110816024408c883708fe074c19c40d3801a034c18f82d3037a01a420a83f701230494621809081a702f4645805903360124069800d023211340344119906e22344448887104613040bd8b1116f5034e6458059033601241e483c5063e0b4c6cd800d172204640348411082a11fc0e980d30282063442c812711e226843ef80250491034e0e980d2824f20dc093885881a7046442c8837024e034c512412782f6080c41140d391e2268455e802f03f5033e20388f280d302f418f812c80930ebc0248277063e2d4c2cf80bd1b360bdc1c3810106220f4c0678827104a091440e882903ea20ac26082350e1e1b8c59480690fd9033e6cd80bd063e167c0248277070e2d4c08082f706220f4c1ea835307ce06f41618127048a034c0678899112e200c44982f50aae2144379883e819f033c17e82eb035e31b426087fe835f03d436b86e30dba1b7c12d8b7709460f7429386e50b1203f418d8449065e071c3664127848a034c42d87f310ba06bc430404984ee0c7c5a9859f017a06f416982d9075e0bdc1a9838707aa0bfc1f3880500920ac42bb85750ab6202c40a80d3168e2b9c4034049802e005440b880710161d1404b8049024d066e125819b04ee2e5c1d7831f16a6167c48280bd1266366c17b83870202091412c8311125e24b426083d507a6033e37186d9019e1c4a13bc31f1a120d241e682f68497066c18f824b075e0bda125c31f037a0f341ea824a84b3318c11c823512d9092e04f8097013a2e4460f4243846a090a110c4071501066e5cb8866816b066c05a829c817b0c7c05e83b505ed083e203889483c710ac41841a5880e25720a4c40712c5046600b80150f4102f605e8c8d060606f41e68c1f029102f664682ff06060c7c1078007037a366c1518593078e0f34186831107aa0f4c04b880d016602f425c844b03c6069205ec09704420b4c24f8593016602f416c84e1066a12ec1f3811903ca) (ReplayFast.packedGroup 6 0x33d427e8d2905fa228c01287808287009c09e413f846a04f6395811d94022c32073cd151359018e0ed8cda8087010c19c804300c60e444c34063808605dc10d807b00c620a2058c3171afe09da046c5390ab22f9c4df4063812e0234031840512de263c0eb82c7060a05ec4c886fd15b50236152808d022604f2046c3f1054a050c658815b0226116424f82e90831018e2028994808705dc10d807b012e010c4c080631a2a2682031c9a712e62f8c0318285011a076c4d1845918de11140c68317160a0bfc0734063802e05145d0818d02e633bc1cb8ba2808701ec0bb821b0086261c4d9801700c626bc4bc81db011b005c11a808d03d6072c2a885550a662b3408e8b7319dd02360a18145028e06344df8afd19dd018e4d98461179624344bc823500c607ac594872b031a009c620879280c732c40a28b550f25010e0bb821b008626240318983011a2614163896c811b11845e5890512da07d412c817b0e4d018e03d81ef130a25b412c82fd1a521e1c45480250fa9010e03d81770436018c04b8017027e02140218d151352088c0ed808d03962d4c6608559062e0b641ca404383d6010c0a280b1160504fe04b84611796021468a808d9216088c05f833b0ab1010e0f581f500862e82042cd1512e901be230806e80c7086c03d8177012e07bc1228393103a0e3c09f82fd1a520234080834b046a04f422c8423002e05145d086ff0db61b4c0c68173010a018c582839785fe091a1a5c90f069635a43ca43958aea2b64160c21905820bca09ec13d06350e4e0f58143028a056c24f881d03ea12442478489100a0e045a984430e290d2e4d886ef121d07be150811282ef05dc19c834b0942086c04b80b503de1c8c3928987135602244d741ef84360d2c0bb81ef072310144be41ef812e02d423184a1072210140f74391880a263a1a5c177030a0ce619c89a482ef086c03d809705da0b744c08177134625cc0ed89a505fa1e341a589091ad21bba1a5c4590b5e103c1f8822d093e0a7416f84d3028e10d44df82ff19890c464c38d151355086e4a5895712a2086c1a5807b12960e4421081910f02025c4a98305062225644ab83930e5e23fa1c9c305045a0e04122868b093e023c38684870e150e46188895912ae252c03d82fd1a521e040c888a3129200941c788ff03ea1caa1c7c40f08b20fc4116819f07020a7404784db0869086e4a8895704360d2a1b2c40512ad0b8e2c182f2843711844ab807b179623fc23083f306ca143c1e48483043625240e9878103220b8a188c0970622255a1c4c02911810e1e0ed835b15f10dfe2c88b4e808705ec4854007800e010a106c0070419077e00381de86fb001c6384229800e08a21b8c00713dd0dbe0038b8086d7001c6d54361800e2dd21afc00708010d760038c72866b001c5bf432f800e10b2195c0070da90bde0038b50801f001c00742f1800e0fba15cc263051704cc09c8bfc84c7005c569813117b906a61ab835b00722552044c305035215d456c8089180e30dc178835d06560f741d541ef802e1c8438f8991197e06a20c2c00707e606120e6c17b0019071601881c480f707344b4807b03de1e0c0b482f683df07344b4894700f6025c0f7896304c625ac23e82f705c2004c5d6828b1149098e4b482f712d20a7c13180e912d2116419a4263815e0cd20f7c1cd12d20bdc0e6807b128e256c00982e101ba259c0ed8cc1120207bc13141cd880e01ec381832e82af055c1c081cc81bb0b841fa836901ba0f1c15c4353800e2da21a7c001135105260418bc518e901ee5fb8829029201ec04b840712d60ca44ad428b978200943c18c9905ca0dd45dc8b1a80f7052403d895712d226941978097002e25a44d9835313560d3c1454353802e0c140bd8979046a0b1c68e8adb135e24341cd8aca8517001c1528b3108c226bc4bc81db1a4224345a98b03064a0a2a1a8c14702e60aae04182ab048d0a2e50a8b03051631ba1a5c405129901ee04b814900f6101c4a3896b12c60d2c1a7c007054a2cc418f84610502359c18d407b812e101c4a3896b12c601ec1a5c965060a05ec4ad8235058e2b6c37e896680f701ec17b434999de05bc0c68173051d01ee1f8896b128e01ec4b3895b048a08d40ed84590692072c2a88c3b0a6605cc57f43498922123c0f7838116060a2c388407b800e0a9403d434787020c321a1c02916550cee5038824867310144c6433580022592197c40913250c4605a8302829305241888993081225a2188c149080e0bde202895e834b00044ba414985da05240d2895712d2261c4d7835b002e25e40708cf5026636020d2c1a5012e0bb40a482f71aea101c4ad896703ff022c070814703fd052604b814912ae25a44c389a5002e118c05a87351356243401982928293025c0a482f780020bda181c00112a50bde2038964829302d40a442ed800e36a215dc0011305025e17b899d05761c0c04b897e83ff0b640414097929e26740ff82ed133610144c58c0f002e025c10a8cd485db267417682bb000e303c04b833d054220344cf897106061e2c0ae82e50da21432181c3030a6e2b9418881eb0b590c466098c0e860705ec56e42ed88ce303c0a382ed0f160504202898b19ce0b9469c8b9085db051c6078bb51156081466a41ff933a253c4cc81ff05da1e2c15d8c0f05fb0574172808285db)) (q (ReplayFast.packedGroup 6 0x50c02181171a4604cc103828b150a29cc1188d3100521f1a145cc9303b60a2a103c233074a0e1c2038aa5172a2f0c1ba84fd02722bc2099c3f308be0dbc6918233080e2a8c1188459040e04cc0b98c54853f10240a581430086045c69181a3053e0a845ca8bad017a0dd416c831119260cdc01487c086231f6401481fb156d0a7e3e68a910052003422c8c9302e6081c54941a38286045c6988870823f076c08f414b8286010c19e814b002e004c42b80110346102418841a38412214a0a5c40902961c0c42a414b8286045c021814b0536068c1508b95175a02f41ba82d910a60e940ee83410e962994014823083470e9451c87b7034600a4182823114950a6e08b8d3110a9068e61e8c4706ae293401c81a2829728ec52382a1017a2e545d6814b14ad098e438870310c908c61d284f915c22b8c2a5831705fe309c682824682970dd416c83368277005c43341178812045c00980110276101c0a582090fa5052e0b48878827708c408bc4090276045c0a5840711de05a414f876f017a088c47c4117881204ec0a58193005e13e429f854b080e05b45858117071221e40b48758826304c4569413b881204ec3fa814b02761fdc1508263005200cc3a1804d0fd5098e13181db017a1ffa12bc0b5155d072654780b5152104ee0a58193005e14f45f58b0d0a7e101c08b826310d9045e08b81c9027501361b582e5009a338c368414b8296095c13981690812215212bc01710a508c600b82e88297052c19c823111a6000446b4231829608c2128c1690373344c2a58a0710a5068e5258001149d052e204825702860ce422c83f1025635f4150836f04a603a40c9814b089230a40d1414b87e20c5c128814b0372060c22c83f10c12091a128c45907e231bc1ae84af16b9007614f801c8243117c26581208347116463d81a3040e06e60dc829b093e094219cc1431a790cb65198b9086231edc51c80e514910c3e05e8a728607101c3b7405b85ba016a12bc40711ad08c601784f3159a344c2038a6683330e046354075810e292a02dc05b002601d40cc876b002e237c0b488ea833301d402d80130286095c3b48231002e004c0cc876484af102402d80750286005c12b80e502d223a212bc8dd18ce236a03ac07500b6004c12b830305ea1f8a181c40900b601d412b801706060bd40b48a9c85cf05a4173837315350c0e17a8a8084af102403a805b0026095c3dd81691491095e00b822080eb102403a419980220662072c54104ae29fa03ac30300b6004403a80e503330f9412b879c81cb004c00b80e518ce0bd43e440e5802e099203ac013002e004403a8353033221540ed8ca906ae29fc17a87d280eb0e9451c8193046601d458580e5159a316a181c05b0026050c187801706050c3e43881690ea10c0e51d82fd85ea29e2174c40710d90b5e2038a7880b7102402d42bb880a2962107c0bd1561016e107805b10e60a7c0b488590ea60e240ed80bd1111083e02d82bb0fee050c0b482e1041e00a45de8768841f13dc57a820f0ff10aee02d8143015a00bc27b8af5041e032a14ec407155d0a661708bbc84af0d5c12b420f9766174202dc14300b6219c43288630fea00bc681405b8532050c02d820f0ff621f460e8886841f050c10787f90ffa2c7c17687fe841f0a8401784f709fa2bd42c2820f18162b5c12a888f08be0bc2107c02f09f2152c689887e8197101c441405b80b61fec017885904a6324c444405b82860a74065820f0576320c014805b0e850aee1ab835b00721ffa107c02f04a613dc57a8c0b041d0a7643e87f9005e000c27b856f15ea2fa4129888080b7016c1b5429985ae050c43984f709fa161457a887118162b5c43b887500720d5c641428583e2350213cc40913b109de0fd8a8082330d5c19f811884df101452141ef85460c3c0f7422383b60e2210dc0290ecd047e64d811e839b2a840e687d08333066452641ef88b20fc4078835c83332a9417a88ec82b7101c54e4143801602b209ecc93149502c61b48bec803b00740074097846a04f2042c5390a9609a203dc2350026050a021c0431052101441040438e06010c042815b00f610144c3407b80f6025c05884051356005c1828bff0f26057466a8bb50e5222ba0b5c199065902c62028017012e02c40f7879302ba2ed404188af05b200c40b541ef80560b6c0b5415b86ca02160ad8085104106960128ae0810b010c03d8097010a261c0d28989065225b209ec025002604f2073c1db01cd069615d8321130a25b40ed81a51a5222a20d2c2fd0f0e039e0098278810b010c0d2807b03de025c04280e706220ca404b41ef9052025c0d28043002e01ec69481ef10560e8c19488a71a7e240a0f7c09707e20cf400b82a1045a11642078087033e119414e84d7086a10dc17f81731746138c5d38c6e834b010c03d82a1012e07bc18881a51a1e02f41a741ef80f60c840f789af1a1e25e20f7c07b06420fc400b809703de343c69482fd08b2103c45387850b5e009414c8903045a0a7424f84d318ea0b7c21b82d9028e05cc66641ef85420c8400b8d2905fa22b43c88205004a072e2a5872d03530bfc0bbc2471a0a0d720adc043129625344ab80971292056c181832912b1056e4a4807b02b6256411a8d2905fa228c3c08025032204f20adc3f1054202bc0ad819102ba0b94137415b8352) (q (ReplayFast.packedGroup 6 0x9459287b30f0603661d48c0d1ae20b8a06ac7ad004a231205cccbb00e613f42bb80b919822d4c16c831715c20e6c68c80cc817313cc56684fd0b0a248c05c891e81630c145f8409f862e2b7a039c051003609c403982bf142605c4395407380a2006c138809f197601ca04fc0510036027c11284f3159a13f42c280d503ea027c11280b081ab28dc05cc235069102c6395885080e728c46a8872b03ea28ba00dc2a1003601cc007405185ba0142042c17b0109029e1fc820c813b0ffc058409b836a078a01ec115007901ee06e80e8800b0b8466083f505d60d8c3758bcd078e0f5400280b917a2010c18b83a915c101be01381be80a30bac037805100f604340218da707020b5420a819f020a138c5818b43088d01ee028806f05d601ec021838119322d4c1868317013622c44e087970752069204dc09b119628d40d687b2813708cc1d48adf181a2b842c0852115ca03645738067118d01ee086805180de0bac0288043013601ec04e8917113604fc6d3802502ba1dca04ec09d117604fc6d3802702ba1d7a04ec233005a2b2427c8559017e27d203dc10100f61c0c3f5809d1266345449f83f1014e00943bf82e502ba32c4620841f043a27e2053c2a51926044c4a1409d812e369c0ae874480f7091404e870300f6239c68a88f7014e009c6248770814f0a94649811311f50276119802d09f203d427882490ab20354289818d032a063c05f810b028205140f58d410476029c1ba838d03aa0b540ec84170dc101ee08b807b1b4e05743a1409b80de0bac02880430466026c45889c11592244204dc233013608945c88317013a248c44e8921075230341718067091e341a04ec02d119623242f18ade813708cc279851f0136248c44e83a9153e036204dc23309f2152c0b7817319a609240c684fd0b0a0a3c5188117118901461178051172204ea028c3b30a1e0bac16780f70276006407783670136014404e8c7503d2099c18a83d881ef0ecc10480f7000a06f209dc3b3027600140778c22827703bc05c412f8766143a037c06f070204bc4da870705aa164c4e182d9062e2fc4182838f139504be03782eb025e010c1c08cc116a60b6418b813b16a60c5c1c78367019a0e6c179824b171d04ee5028707075208e460689f703ba0b8c0c68d6f13fd04be037810d870208ba037c82f05d601bc021812f02763124086413b8276236427e83a9047213e42ee8ae10a96053e18b806c8277218408b880a825f22f448c8a05022f08e4564406f80de043462488bd005a2462086c10d0ec600b43bb410d804a009c44f406f80de0b8427e858505a60d8c18b8b27179901be429806f1082345442d406f908201bc22c83f101de0ecc1b380b9000a027410f8b33187503962038926803b015400e4069880e24f2028c01902ce014201ec2dd022e01a402a81df007a005c0f1803d002e045c034805506d60b3201ec0e50276061c01e84090446218c01fc2a1017a21aa01ec143034600f40a78389001a076c0978240807b05340148069022e017415c800d000613f420481db02ea05ec28482ad03920a8467a82f70e5a0d64148830105520e7401f803d021a2d1438b82530e31072643b80870149068e43e8409029a21c415080e1017a22020c3c74d08120ae40ed874f02b70bb43ab413b90a6039442c813b081200a400184fd0ade165442a82a1017a052e5f4885c800f03ec003413b880e1ef2072c409022e01a4072805506d6218a072c13b01ca045c0348055066a0dac0a1840902b6029443a83050295056e2048069022e0064162805506d6056c40780331a42076c043887682b701541b580fb070631aa09dc4090535039620481a280d3039403482dd002204ec104814f881221ca034c06907ea07b420481430086045c0728069029e056c0c3802906621f3a0c3c18709f213f42a5858519a60924668818d02e60a3c1988a98830f0cc4524415b82d2292414582e6829f0cc45474069881201a20a5c315030e196a043c459010d04f627e8577159e0d4456940878072132c1ab8cad086901a616e808700d2050c021814b01ca04f43e1802904ee28f209ec117054203940a18043017a04f40148bad05b213f40068b2b175e05cc17f8247110d04f63dd828b0fc104be203814e810f01a40a18043029604bc152808714720a2c187408788c60a940f680bd010e056c0148295027a07320adc7b705161f42097c0e502b501a608b8d3100d2052c0728a6f08c60a940438a71000229d2034c117029604bc6988068829f0a840578abe80d3050c02180e502b6118c20380b5014a334427f8069154504be08b8d31029603940a78a4908c602d4052812f00d2292a097c53b09fe04ba0a7ca4908c602d41498a4a8297050c0a581a305ae050c07280430392053c1508c9303f613e412b854b19a6083a0e4c7cd029a08cc18481c88297050c51d814301ca068c523814b029f00a401987d70e6a1dea0a5c117028603945238bad05b213f42bb821906ae053c5294133972a041c55740e58286010c099814b040e10240088209002603943a742078812050c021814b0266005c0f18c6710c5052e09980170286102413141338296050c0218133040e08c4145840901ca0a7c01482990fa10a7e11984f9049215645a6423186a604ca103c1330812045c0a1833110e104ce204829f0296) (ReplayFast.packedGroup 6 0x14047810313d204040058d6313cd040e002800b08c60efc50789e70202040a047c08f048600f4002800b09d9023e0168005021e023c002800b1ac6220a087c005021e002c442800b1106283c1df8463020706746a3402d800a002c0168043020626ec17a89e68207002c16e89e9004635244f340238016008c4e8402d8016010c0818243007a00b40058005021e13e4142855906ea30440688ab88207002c0218103000a08dc016808f09f20444591408f8016023c00b801318921f02081c005021e044401684f90ab2002c6a081ab06ea040c1aa81ed08c22ae2088c02d09ee148400581f51a02324c1cd850f156d043e005801705ba29ea085c321126904161de850e820333a443240f7922600f448e40e5880e26ea047c9bb002e2822039c013035d01460728852800b0b74028807302ae006c03980b9000a0334002807780ee210a039c08f00e5012e1c082a10095023e02883811931012e0cc8b6f0aa6012a039c05102ae026c002406980d2005c00a879880d3270c00987b480c3043c0304051811e01a400d806900a2001405c8073024e005418140f5824a1fd2039c761002a22fa034c0690376014400280f500e6315c00b812681eb312403440739162005c45f406980a20014008810100d21d7c00b876480d3004c00a88b480a3014400d8073000a00440348209080e035649880150ef901ce028801b000a004410480d500e6001420380f3948600543de40e5802a1d2a06ac07301aa014206ec7a7002a27da06ac0b9108101ce028801b00d2001400880d50412037400a807281bb101c3f440d98eb6005443740d5848601a2066c407013b01ec3ac406980d2023e0028011041101de00a807680d3014400d806900a101ee00a886c80d301a4002807701721ea203bc1910e9101a600280150172210a028c00500a201dc0348013011e101c03d408f802e080a03bc077100d01ee0dd877c80ef00440808013002e246c624877880c32e2c4db4051800a0044080805100c209941218073880e2a32030c051000a005c417801700ed01460288843000a312404d4051800a005c416802398920642002c07b00c20144002840700e62282002c005004601ec030800500a2101c45088f511ca006c1c082d5060a1dbc16c834280f7001408880510066018420388d700f623f2030c00502220184047800500a200bc27e857701ca33045a982d9062e2b841cd80cd06ae0acc0794061811e0144150809d08c20dc406e834700c2080a04ec051011e02740288005080e03540ab886c81ab101c0118930813b027403984071612251204ec02f09fa161427c85b3080e027418282ef01aa0c5c1c0894512820364096409d880e2c24562408f813a0014028808f01e7101c0118a42811f00bc27c853f07ee34840e981f1011d008e0118100813b014404e80b0818707842df409d80a200bc00282a1013a2c74149840704862b1204ec05103e234840e983e700a200bc27c853f000a023e017812281130c144484005800a014401e8c57000a0d34028803d04be014400281ed08c60954017829280d3101c48a4061805e0a4c034400580c2001407a88d6800b0184028808900a2001403082a108c20dc42038a670216344c04e854b140e290a030c005068e0184028840711fa3554450407b83e21caa030c00500c201441a38077880e01dc48a4061800a014420383471612030c4a24005800a0184039c38107e211640478379086a0f24066406180e60144030840711410186002807300a200bc203845900f62454030813d126101ce03980510163101c42f407380a2001403981f1080e03dc47c88b905ca076c17c808280e70144203807300ef090c4fa407381860142002c073000a01dc0284089880e273203bc0e5070233045a9870705b20c5c2038a670162290a039c00500a201cc0f98077011222e203bc05100e607cc002807700a201cc0f5810516a62c0c18b80f3005e04d4285410580a200bc03981f3000a01840984073800a01cc0288c5700a2101c044c8a111f223d41c08cc103b6326438382d90ede23945b18b5b066501ce028800500e6101c03bc91513e20e046608b530e0e0b6418b80b113a501ce028840700a200bc0028073070201845ee4073805e1c1c5ee84fd00c2076c2c2857700e62a2a002c00500a205a403b81f103ee273446b81b914cd01de0028051006603d403b88d70e5623f203bcc9906ea00cc03b89cd04a2299a03bc4f700320d9c03b400580a200cc04481f103ee29b4533800500a200cc65d8a428113014419e808905c22f441b18317179a0bfc64b8bd88113101c07b810b020a2b1c562873f13ea2a343a0828b0111042e4e687bd14ce05ec0a684f51a250416019872a82030d8c3ce40f791ae23e43b781c7117103d6203805081df067c082407387020b545a982d9062e0b02028c051017201ca06ac5850aee0bbc13f82b081730fdc05c4073908201441fb8073017305540a080b9045a2d4c1a3849f049d02e637a815502820a041008297042e087461582df167d01ce02883f703da014405c807300360afc37388be80e7014403980b909fa161406a40d9889a2e4a06ac0d519822d4c08682e1062e257456f8a1281ab0afc48d40b980a2006c05c822519822d4c16c83170162006c1128b53062e043406a80ef1196229411a80d881df)))) (q (q (ReplayFast.packedGroup 6 0x4ac2ed8d070e4e148c13a817902ea035c2a78196817f101442f40b780f6010402180b7017b2214030887a8173101455d40919a8601ec04880410902311402181eb00be019c41e809387760dec18b80d280cf019c4e2405f80be275a048c9cf13c225644ea80211b3e023e4f48d8b174902362028a80808b01144e4408b846a329203ec40514c101ee6728073834201be03980fb00dd01ce0a28bd5050601be02a80790d1a0502033c2350b5a15642aa8ad9159a175c0a782f280c306dc2ed405f938e27a44f3837b16d5015e2028aae809b0e8c2d6813f16b2156416485c88083367c02b8323034201f402081408097038c13080de808f277c00089da808b00cc4f1403f80522f0201dc2290085003e02b800e805b10144f6400d8e0600b401984070076005c01f80291a96101c0148017007a0034396817305fe0c141238ac4807f0bac0088758807700b4203803d00660bac00880730f922a340148d4a805b00b401d8033109e0ca4428403b808a0bac008802d00c200ec4278033054202f45d682d90116213201dc047007e00cc15088c90002231405788c701c2076c045803b0279011e01f80330542009427e85950aee2fa405e884c807f00cc175801105421ec400087ad015e00fa022c02d108500fe3d887af03fe1eb2016c045006600fc6878d4300963454016809706522002016c2ad1a86103c023802d1125012e01982eb00221d64194875a808b1284019803f1a1e0a8420780bd1a86013468a82ad008e223c016c04b08b2011417f802c80b7152c0d4404d8066343c175801102b5012e00b817c807f00cc1758011007e012c6a187f5012e21ba025c7c906521f2a01fc04b007e039c6a187f480970bac008874c808f1ff43ff83211005011622c8c3a8067001441b8033008a101c002888a808b001442440338e0600cc0228005057a0014073809711120c844464045800a011468a8866808b0014443403385d6004400287528023004400dc2a100320bdc00282e5009a133a008c0110036010a008c169002200cc52c8c491a6500ce0088033008a101c00d89e6808b00cc0088c49008900ce0198047002e08cc14f8049827204dc5944047802200cc17e8d3111b900ce01980470092005c0fc4049802201246248a1e8093004401982a11892288464c80bd06ea288c5b5848f0091011e0088c491411011600d89ba806700140088c491436001414e401182d234c400d8005002200cc022827b1892319c00289c913fa234400b8046808b00cc0088c4918ce001402289bd116e0bd44f64047805e0cb2022c005008a011c06788c2808f08dc1d48017000a2e4418b82f315c216040178ae50bb235ac5144045800a28ac2038ac08067312463380050442282a008cc67000a00446248bee80230b9400282a100b6312405e8a2902920004512400580220e045ca8004804f1bb44254011800a012c0238011004e249c5018a590066011419283311a62290c079805f1976299a022c011004e011c52c89270096280c0198463016a0d345338a4300ce03cc14940278022012c0fe8407009600440228047000a27ec1928bad066234c416c89f701ba1e9c02f8027197227fa022c4070089019e6988004808b011c05a89fb02a227fa008c047000a0cf41618325175a0cc469882d9008a019c0088133126203543be802905ba017c65c893c8023019c02280051a620cc402382dd00222aec11a809d1a39004600283311a622eb416c8067008a00cc0f8832505ba017c037832f00221cac27e8a8d0fd22b142bb8b6280df00141988d3100ce011401981f1064a0b7402f806f013a1cac27e8baf158901be12c87c900f63472033c407008b00145d682d91a620cc41928047009601144908a2114221ec4013801505ba13f402f857716c628ba022c04b008a202202fcc2701fa024a022c0051a620cc4023804b03ea0b740228a09144634ac3d585ad002a1a42022c1f5000a34c4198832500be0154197812f0022011403383f7012201f40c68b29046a2142033c067046a1cac5948027031a1e5c61382c70f59019e3d9806f1381017e0fa825b017e2ca42ac8555031a2b646138067176e1ecc3c1805f0f59019e4ae8a13141a01961d48c171a6d011651a80450f5d017e1828d368097350c00240479b360012022c0270e55008e01187a4805b10d41358182804734543f24005801600144418407000a008c05c884680471c0c00280230016215a011c00500161fe40058005005a011c489810d000a002c4f380e50016001439a89e9008608dc1c08045004603bc58181eb03a2156427c8025018a1e7a023c047000a00b4086808c808f00b400580050586010c0478065046e011c02f83470096288455b802f1921012e0338a1f15ce1564102804b0f55019e017869115d5017e48e802f09f215645758ae7020e034449b40478016010c0328237094200b40478005048a02341c082d501de2c0c0f585ad165215640c684f90282019c02f80470d990236005881080cb00b4047800502020194005808d0206288c0ed802f01d62aea046c00b0e6a03da032c00b00860014032808d18921f72046c00b0e6a31243bd40658466002c073820502063354046873502160192081c00b12760d1c55c4101801624ac39a8a7a811f002c0028017002624ac3e0804b01de0662016c02d0016) (q (ReplayFast.packedGroup 6 0x296467884590e0628ec1ad82fb124a08b424f82df18ea13440a382d90b5610da011c00b00461c0c51d402380221ee40098d8e8033008c00c88328083057418d8cb08033008c3fb8041004600644398871016a019200cc0410046010c0d9804b08be21c443183f300ba21d401c84cb06ae019c3a78cb1188232940f58377024208ac5748c5d03a60e6c61e820105fe0064123406787e60094043406590ea01760008878809706cc43b886303b60d6c5d4817b014a0954073874f1962328c0f585c5060e2ba2021c353004621dc02780e70e9d010601187f7004620cc31c804100460174021815d196231041408873187202ec03880c701660802021c043009602d4439404b8146012c0328877004a076c56740658f9e0b443c4405d8082008c1fa835f10e5010631c802300ba013c03281b30081019665881eb02ba351418d8874808301940ed8ca310c6010441040659322018602c82a30c0d0176011806100ca0174073887680bb1e2402c805c80cb010c3a78025192621da030cb9903de028c0478876809708cc025811f1541017602187d100da1efa025c55719a61f44102854a8083016405540238046002c3f78033801a1fe2011c0050e06002c00880230066013402287d70122009402083211b1e2aaa020c005006600443eb804b0089008e381800b0022010402e8321004620d4012809b10621cb402fc3051071008e3cd879f0f460004011405d8016004402e809b004a20c427e832719e90176008874680831c0c00582ed00220104073800d11010106006804080ab0d6c6ac404b81ce2ab2023c2ff01e1010e00b80130f7d010600287c10fae343c3ec4019803203140ac8519012900ee00e8041176a051c0d080050086011c4e2846300760a940258a39011a01d2025c041069a0072023c01d007601040218d9308c606845da814706561014521808d016a299a021c1a11882007402081ed188a07ac025803b05d60014039804300aa011c211828880970684620804a80ab351412a404b803a01040f68bb5028e31140f5803b05d601cc021805500962ff40ed8d450559015600e81ed07ea026a025c5db080a13e401587a48083010400e8005009627140d08c45176a0c7c620814714961edc0bd801318aa01cc0eb404b80760bac02081a1188a2ed418f8c41028e018402580431b0a09cc11c824b18a9012e62281a1063e0184040816b0076010400e82a500aa017c50c804b00fe0e6c18b82f3080a2b6402e40619b2601060308c4503d60684020801d000a0c7c03d81d7019d018601d8c4503d6068402082eb063e01ec0218d4505190106020803b05d600740028c4503d601ec021823303a215642aa8ad900ca1014030406593ea01944f8406193c20ea4033403b803a00ec05a803b0083068418f8c4480770074002804100c2010462281eb034200740028883080a02f401d801d000a02f4037804280c30aec523401d9a860072026ca77006628f2016c17b08610076030801d00fa292200ec04100c201ac547802d176a051c62281eb009a2a7400e815114de2a6400b80d102122ff2035c02d176a051c62281eb00c20104035807901a2005c4ee8405157d023600b817b17360c142b0811a80f301e40bd8405157901e600b8bb5028e3154119807b008501ae43e808d003b31140f581a1003a010c11985db0e4e2b640b9828f048100b6030802d13b10186020804d00c2034c0d080dd01a201ac5238a4d019228e403c80431816163c2bf8ad11939032652381a1003a037c021406b81a2013407081a1019201e40218c2718820c5c034806b05963322064ca3b14b2295c06480da81c3007402181a10576037e1fd8c6f184e1164027837d062e10dc1398c9d02e62e3a00ec01d00e503465da8c4501a2013206ec0611b262712069c0610082013442b80d31496054452740d390ae034c0a8885e81b731043dc40d589f20212069c40514cd0186020806101a6035402181a1188a07ac4388ad10bdd035602680d300f331140d08081176a015402f807881a70184020807b008631140f588330466033e0518726817b275c6a28a90811f076c5d440618082023c05e8061008502f602a804d017a06846228bb500be020403cc0790386012c637845907e231042588c65086d023e0478041019e010c62281eb034208cc0e88559013e31040d840d1849a0fe426580db1625033e026805f0342020402a8c45176a01e40e183b9009502f6047804100f6010c030807b008631140f58d45080a2aca04fc013019d024600b80130f81023e0208091011d017e0d0805e812331140f581a1184e310418b806f008617bc0a9408f809a010441a883d02a220e2036c1db194602aa02fc0fb01fd01760428a66809b0134020807b0086311444681eb047221f442c83a903a2176c2aa8ad9159a175c04f806c809b350c03d8041078606846228245008607ac02f804d0b3a075c37c887b00ba2152026c09100be010462281eb011e005c0498405009a217a049c4051105023e020807b008602f46c2405f808201ec62281eb0902017c4f0806713ad017e020807b188a07ac021808f0086017c04981b70ab1024e2d680931399023e04789ce819f00ac27c40b7880a21b2048cd43016e01ec04880410786010402183a7188a07ac0d0824504721be402e80bf10a9017611c83a700ba) (ReplayFast.packedGroup 6 0x102453a8409080e003c0028a4f001e00bc204800500961024203800500762aa200cc50f0796014a007c00f003210240058872801f0064007800b08120104431400f8032003c005840910aa102401a880f003e0d84022400f803200dc005801f161e05cc20484070546012c5f5800f11dd00de2048019006e002c42a4037803200bc00f804108120d841fb803f001600da01fc00b06c200fc02481d3025205cc37b804b802a1d3a01fc23503ae016401f4049839e15642aa8acd161603d427c403f954e0364541403989ee13cc11a8b64803300640f380411b46101c01c885f013a00ea01cc407005e226200cc3f700722174204803900322164017804106b6215c4308855002201443a5802906fd00e600c8409007222240178881112e21dc1d180111aae1d5a01cc019081200bc01c8873111a0044025803b846a012411a872b026a2c3201cc02f01960d6c01c8407113100e611a83a3169e02842ca85490ab600e46774019805e010420480191472291451d8a3d00220e8c3da8051007d00662048019005e007c020886310ce21bc027881f180200ea00cc04110d600bc020886510ce21bc00c87f4805f0fdc0f6802e80a70db4105402f805e02c2027c2a105ed013624f82de805f00bc185404b802a1d4a023c30504a900be056804b008e00c415084a1003e010401782f7009a108c1fe8253019a013c01484070fce36b43c9404f880e013a026c047015a00c4020804d00a600a402b813702722e7202bc78f02a21e4a029c72d080e0222026c015013a05443aa402f815a011c025803105420104066804d00a6101c01740538846128420380af009f225427e85c50aee16541ad8c0516be0ad41a283db07161c6c108404d80620334203802f16c213f42bb85950e5a2fa4182888e80272f0c60183a50a4a156c009404b80820ba2023c0ad080e002c44140458c7a05940c5402f805e00a43b7404382fe057a01bc02f006d006611a83a30142152400c4037806e086a020c703015900ee6928b94807304d42d64027854e009a019c0050089003608a800c800300ec000403185d60042016c1630185007600e800080270d5c009402b81f20004416402387f60c4c1094019832633ba009c23301ae014c0e740018002004c202883c8027004c0008019002e02da009c04d002600ac0118001003200c4137815d18820fc422c808305b2011c595402b8056008c00c8013000200b4018872909fa152c2bb815d18823414155402d80621ca429c8559195600b418c840515162f6c570813f05fe0e6c0258a8c805b101453c402b8056004c0118001054600c4020815d08b2020c16f82d91372029a015c0130546008c000801900c21ca42ac802b04b21bea015c0af0081008e016802b00020064011803300621ca429c855919560ab40f6803906322b841cd850f027e2b0a01cc13f156900ce0198043006204fc544825503d900ae015802d8032004c000802d10b600ce0188d8e805b28fc0bd87290a96337c0b6402b80020064011802b00ae00c439484fd0b0a10145d5802d060a2af2016c08514f900ae01884fd0b0a00b40158319056e2eaa015cd8f10fd008e00980610002006439485390a96101401185db17062092011c5db130d006602780138026000405f804d00320004011802b063200c437e8ae080570064011802b000200c408287290ab20614019402380020064011805b007200c4202813f1581016e0008019004600e418c803108ce13f43948bdb15c215dc17f839b00960d4c04287df0e761ce453e82db0602066c06081c4807300e401884fd080a0c6457083a317b60bfc15b8b6d151900e6018831917b60bfc570839b0072012e62e8aef04562a5a01cc03106a60c645ed84fd056e00b62028729010a2a1a011c001003200ac02d802d00621ca401c8559080a008c56040398c7221f2019c023017100b601687290ab200c40118405113100b601884fd0aee1654016803906ae36240198a7903361f6a019c059194100b6394854b0a7200c427e802d006621fa016c45f0b6a119c1e080a905fe012c156817b005a15ac37b405b80021ca402d82270125016e29c854b00660a32026c001080a200200cc001009a016c00c8742809b0004031804c80b7101447c404d8002101444a404380620352019c17b04d100ae01580bf000100ae01580138002004c0d3402b8002010c0158405115d00ae02180011aa600ac019404b85460bc2021c00100861014414404380021ca42ed4033880a1dba00cc09f194d000600c8833003220bc00280190002002c022827d1069000600c8001107d008e11a811d0b59006600c885500321fdc011808b0046006404b874e80470064000887a803300643f9800b00320014000885900860094430801104e6352c42b40198032002c01940198002002c00c8097001600340088750803300344424001803220bc00c885505da006401182eb0022000446a876300261c0c4668d1511a60014468835b0542085402d82ae8003008c17580050032012c000804d1a2a297415082eb002200143dd8025002613e40e54001800a03a4000845914b9012e01180190e060bac00880690096009427e85950aee052c429404b85d6010e008874a8003000442f4023800a0064011800b14a5008e00c800b119e002c00887b9004a008c52a801314ae))) (q (ReplayFast.packedGroup 4 0x4e00a8008800f0c74018882d003e006c0098027009e1d244208047000e008c3f84013863a006c416802d003e21040238013103500b6000884880470094011402180160c7200dc0051086001418e801b0016219200dc31d05d60044203800f000a026c01b89d3007a21ba002c0010042006c381831c8003001412e8000800b001418e40238072214200dc09900390066005884680130bac0088748800f006400380410011001e0208019005e0064003804110810066007803d0286006401983f103da09e200cc03d001e050c0018407003200443d24019807a0062001c003004600f4007825e8007005401484fd0b2a000c2b7803d001e13ec203803d001e0bb45f489f2801300fc003c04500160114004802300360a84057884d000a211c006802d1092001c03b87f100aa1d22016c3f1008a0024011801b00ee0a843d489b7003e00b4027803b0fe200d40128be1008613f42a58c290b0a2d240bb4009800a002400e4045908a01060048000807f1014427403b847a08fc0214037807602c201ac4d303020794076826c801300240aa845f05be312c026402f880a280a00cc00f09f5001e0028b95070a0a845d68325000d003e1fb802f001e007c0b28c4302c2006401a800f0032013201ac63d02ca06240e08bc8805f003c0028041080e) (q (ReplayFast.packedGroup 2 0x72001c31d000e0084008800f00360014004802b00662eb404d88350e8e0b6401b8029165620fc001805e8013006c0038017007a101c01b8898800f001c18e8841001600344234007863a0064420831d003620b40168013000e007c150800916021cb4157802506b60a1c4268b19178608cc0f385250231) (ReplayFast.packedGroup 0 0x800304ba))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok20931 : (runProg 6 (evenMask 217) (s20931,get4 s20931 0) p20931).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z942 := (m.upC 18 0 [19, 22, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z955 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1426 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1502 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1508 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1901 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2015 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2022 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2150 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2329 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2331 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2338 := (m.upC 44 1 [40, 36, 60] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2340 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2341 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2465 := (m.upC 47 0 [43, 39] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2549 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2553 := (m.upC 49 1 [48, 53, 57] (by decide))
  have Z2554 := (m.upC 49 1 [48, 53, 33] (by decide))
  have Z2555 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2927 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 58 0 [59, 50, 42] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3017 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3022 := (m.lowC 58 0 [59, 56, 62, 42, 26] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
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
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3192 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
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
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4294 := (m.poolC true [19, 44] [16] 1 0 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4314 := (m.poolC true [21, 22] [16] 1 0 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4386 := (m.poolC true [22, 37] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4434 := (m.poolC true [25, 37] [16] 1 0 (by decide))
  have Z4438 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4442 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4450 := (m.poolC true [25, 44] [16] 1 0 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 42] [16] 1 0 (by decide))
  have Z4492 := (m.poolC true [26, 42] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 44] [16] 1 0 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 38, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 53] [63] 0 0 (by decide))
  have Z6091 := (m.poolC false [5, 57] [63] 0 0 (by decide))
  have Z6093 := (m.poolC false [5, 58] [15] 0 0 (by decide))
  have Z6307 := (m.poolC false [12, 24] [63] 0 0 (by decide))
  have Z6313 := (m.poolC false [12, 34] [15] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6341 := (m.poolC false [12, 58] [15] 0 0 (by decide))
  have Z6343 := (m.poolC false [12, 58] [63] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 33] [15] 0 0 (by decide))
  have Z6411 := (m.poolC false [18, 33] [63] 0 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6421 := (m.poolC false [18, 40] [15] 0 0 (by decide))
  have Z6437 := (m.poolC false [18, 57] [15] 0 0 (by decide))
  have Z6529 := (m.poolC false [24, 60] [15] 0 0 (by decide))
  have Z6573 := (m.poolC false [34, 40] [15] 0 0 (by decide))
  have Z6575 := (m.poolC false [34, 40] [63] 0 0 (by decide))
  have Z6633 := (m.poolC false [40, 53] [15] 0 0 (by decide))
  have Z6635 := (m.poolC false [40, 53] [63] 0 0 (by decide))
  have Z6645 := (m.poolC false [40, 58] [15] 0 0 (by decide))
  have Z6709 := (m.poolC false [58, 60] [15] 0 0 (by decide))
  have Z6711 := (m.poolC false [58, 60] [63] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 60] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 10] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 60] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 12, 58] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 18, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 36, 57] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 60] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [6, 53, 58] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 53, 60] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 57, 58] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [10, 18, 60] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [12, 24, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [12, 36, 40] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [12, 36, 58] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [12, 40, 60] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 57, 58] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 36, 53] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [18, 36, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 40, 60] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 57, 58] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 57, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [34, 53, 57] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [36, 53, 57] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [40, 57, 58] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [53, 57, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h6 h9 h21 h50 h51 h57 h67 h70 h73 h74 h85 h89 h110 h116 h117 h119 h123
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u6 := negOk (f:=f) (i:=6) (fun eq => h6 ((cell (p:=z) (x:=5) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u46 := (R u110 Z2348 110)
  have u48 := Z2454
  have u112 := Z2455
  have u111 := (R u112 (R u110 Z2472 110) 112)
  have u108 := (R u112 (R u110 Z2477 110) 112)
  have u104 := (R u112 (R u110 Z2478 110) 112)
  have u128 := (R u112 (R u110 Z2479 110) 112)
  have u80 := (R u112 (R u110 Z2480 110) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u53 := (R u51 (R u49 Z2495 49) 51)
  have u33 := (R u51 (R u49 Z2497 49) 51)
  have u17 := (R u51 (R u49 Z2498 49) 51)
  have u115 := (R u51 Z2575 51)
  have u52 := (R u116 Z2628 116)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s20931 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z6899 u6 6) u70 70) u123 123),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R Z1409 u89 89) u123 123),(R Z7585 u89 89),(R (R Z1409 u89 89) u123 123),(R (R Z1409 u89 89) u123 123)⟩,(R u113 Z2557 113),Z4044⟩,⟨⟨Z353,(R (R Z7013 u6 6) u70 70),Z353,Z353⟩,⟨(R u96 Z1603 96),(R Z7752 u123 123),(R u96 Z1603 96),(R u96 Z1603 96)⟩,Z2996,Z4454⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z7294,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,Z1925,Z3333,Z5663⟩,⟨⟨Z1139,Z7446,Z1139,Z1139⟩,Z2230,Z3666,Z6779⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),(R (R Z6937 u6 6) u70 70),(R u74 (R u65 Z70 65) 74),(R u74 (R u65 Z70 65) 74)⟩,⟨(R u96 Z1451 96),(R Z7610 u123 123),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u116 (R Z2679 u115 115) 116),Z4150⟩,⟨⟨Z518,(R Z7066 u123 123),Z518,Z518⟩,⟨(R u113 (R u65 Z1701 65) 113),Z7788,(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,Z3105,Z4550⟩,⟨⟨Z920,(R Z7330 u123 123),Z920,Z920⟩,Z2016,Z3446,Z6315⟩,⟨⟨(R u119 Z1193 119),Z7469,(R u119 Z1193 119),(R u119 Z1193 119)⟩,Z2310,Z3758,Z6799⟩⟩,⟨⟨⟨Z179,(R (R (R Z6960 u6 6) u70 70) u89 89),Z179,Z179⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z7694 u89 89),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,(R u119 Z2823 119),Z4234⟩,⟨⟨(R Z588 u10 10),Z7099,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1763,(R Z7832 u123 123),Z1763,Z1763⟩,Z3163,Z4702⟩,⟨⟨(R (R Z985 u67 67) u115 115),(R Z7395 u123 123),(R (R Z985 u67 67) u115 115),(R (R Z985 u67 67) u115 115)⟩,(R (R Z2105 u9 9) u33 33),Z3510,(R Z6711 u123 123)⟩,⟨⟨(R u96 Z1242 96),Z7500,(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2341,Z3847,Z6840⟩⟩,⟨⟨⟨Z308,(R (R (R Z6991 u6 6) u70 70) u89 89),Z308,Z308⟩,⟨(R u96 Z1548 96),(R (R Z7716 u89 89) u123 123),(R u96 Z1548 96),(R u96 Z1548 96)⟩,(R u113 Z2927 113),Z4346⟩,⟨⟨(R Z669 u73 73),Z7132,(R Z669 u73 73),(R Z669 u73 73)⟩,(R u116 Z1847 116),(R u119 Z3252 119),Z5265⟩,⟨⟨Z1029,Z7415,Z1029,Z1029⟩,(R (R Z2162 u10 10) u46 46),Z3614,Z6735⟩,⟨⟨(R u74 Z1347 74),Z7538,(R u74 Z1347 74),(R u74 Z1347 74)⟩,(R u48 Z2411 48),Z3874,Z6866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z6919 u6 6) u70 70),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1418 32),Z7589,(R u32 Z1418 32),(R u32 Z1418 32)⟩,(R u51 (R u49 Z2591 49) 51),Z4080⟩,⟨⟨(R Z379 u6 6),(R (R Z7019 u6 6) u70 70),(R Z379 u6 6),(R Z379 u6 6)⟩,⟨(R u96 Z1607 96),Z7762,(R u96 Z1607 96),(R u96 Z1607 96)⟩,(R u51 Z3008 51),Z4470⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z7300,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,(R (R Z1948 u6 6) u46 46),Z3351,Z5706⟩,⟨⟨(R (R Z1145 u70 70) u85 85),Z7452,(R (R Z1145 u70 70) u85 85),(R (R Z1145 u70 70) u85 85)⟩,(R u48 Z2243 48),Z3680,Z6784⟩⟩,⟨⟨⟨(R u1 Z91 1),(R (R (R Z6944 u6 6) u70 70) u123 123),(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u96 Z1458 96),(R Z7616 u123 123),(R u96 Z1458 96),(R u96 Z1458 96)⟩,Z2754,Z4166⟩,⟨⟨(R Z534 u9 9),Z7072,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨Z1723,(R Z7796 u123 123),Z1723,Z1723⟩,Z3121,Z4594⟩,⟨⟨Z934,Z7353,Z934,Z934⟩,(R u48 Z2032 48),Z3452,Z6411⟩,⟨⟨(R u32 Z1206 32),Z7480,(R u32 Z1206 32),(R u32 Z1206 32)⟩,Z2315,Z3762,Z6808⟩⟩,⟨⟨⟨Z187,(R (R Z6964 u6 6) u70 70),Z187,Z187⟩,⟨Z1519,(R Z7698 u89 89),Z1519,Z1519⟩,(R u119 (R (R Z2836 u115 115) u117 117) 119),Z4270⟩,⟨⟨(R (R Z616 u80 80) u108 108),(R Z7105 u123 123),(R (R Z616 u80 80) u108 108),(R (R Z616 u80 80) u108 108)⟩,Z1783,(R Z3184 u46 46),Z4722⟩,⟨⟨Z990,(R Z7400 u89 89),Z990,Z990⟩,Z2110,Z3522,(R (R Z6718 u6 6) u70 70)⟩,⟨⟨Z1255,(R Z7515 u89 89),Z1255,Z1255⟩,(R u112 (R u110 Z2377 110) 112),Z3854,(R Z6846 u123 123)⟩⟩,⟨⟨⟨Z320,(R (R Z6996 u6 6) u70 70),Z320,Z320⟩,⟨(R u96 Z1559 96),(R Z7726 u89 89),(R u96 Z1559 96),(R u96 Z1559 96)⟩,Z2958,Z4362⟩,⟨⟨(R (R Z695 u6 6) u46 46),Z7137,(R (R Z695 u6 6) u46 46),(R (R Z695 u6 6) u46 46)⟩,(R (R Z1866 u104 104) u108 108),(R u48 (R u32 Z3283 32) 48),Z5450⟩,⟨⟨Z1036,(R Z7421 u123 123),Z1036,Z1036⟩,Z2170,Z3618,Z6740⟩,⟨⟨(R Z1355 u89 89),Z7545,(R Z1355 u89 89),(R Z1355 u89 89)⟩,(R u113 Z2509 113),Z3878,(R Z6883 u123 123)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z6924 u6 6) u70 70),Z35,Z35⟩,⟨(R u32 Z1426 32),(R Z7595 u123 123),(R u32 Z1426 32),(R u32 Z1426 32)⟩,(R u116 Z2671 116),Z4114⟩,⟨⟨(R u74 Z497 74),(R (R (R Z7029 u6 6) u70 70) u123 123),(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1643 96),Z7771,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u51 Z3019 51),Z4510⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z7307,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,(R u110 Z1958 110),Z3397,Z5742⟩,⟨⟨(R u21 Z1159 21),Z7458,(R u21 Z1159 21),(R u21 Z1159 21)⟩,(R u48 Z2254 48),Z3703,Z6790⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z6949 u6 6) u70 70),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R u21 Z1481 21),Z7626,(R u21 Z1481 21),(R u21 Z1481 21)⟩,(R (R Z2759 u50 50) u53 53),Z4178⟩,⟨⟨Z545,Z7082,Z545,Z545⟩,⟨(R (R Z1735 u33 33) u50 50),Z7809,(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,Z3134,Z4618⟩,⟨⟨(R u51 Z945 51),(R Z7360 u123 123),(R u51 Z945 51),(R u51 Z945 51)⟩,(R u48 Z2041 48),Z3460,Z6437⟩,⟨⟨(R u32 Z1215 32),Z7487,(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u110 Z2327 110),Z3813,(R Z6816 u123 123)⟩⟩,⟨⟨⟨(R Z191 u67 67),(R (R Z6970 u6 6) u70 70),(R Z191 u67 67),(R Z191 u67 67)⟩,⟨(R u32 Z1523 32),(R Z7704 u89 89),(R u32 Z1523 32),(R u32 Z1523 32)⟩,(R (R Z2862 u52 52) u55 55),Z4318⟩,⟨⟨Z628,(R Z7121 u89 89),Z628,Z628⟩,(R Z1812 u115 115),(R u110 Z3192 110),Z4810⟩,⟨⟨Z1016,Z7404,Z1016,Z1016⟩,(R Z2133 u73 73),Z3553,(R (R Z6723 u6 6) u70 70)⟩,⟨⟨(R (R (R Z1280 u9 9) u17 17) u57 57),Z7523,(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2387 110) 112),Z3861,Z6853⟩⟩,⟨⟨⟨Z329,(R (R Z7001 u6 6) u70 70),Z329,Z329⟩,⟨(R u32 Z1573 32),Z7736,(R u32 Z1573 32),(R u32 Z1573 32)⟩,(R (R Z2967 u50 50) u57 57),Z4386⟩,⟨⟨(R u110 (R u74 Z716 74) 110),Z7153,(R u110 (R u74 Z716 74) 110),(R u110 (R u74 Z716 74) 110)⟩,(R (R (R Z1896 u5 5) u33 33) u53 53),Z3319,Z5507⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z7436 u89 89),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,(R u110 (R u74 Z2181 74) 110),Z3635,Z6747⟩,⟨⟨Z1374,(R Z7559 u123 123),Z1374,Z1374⟩,(R u116 (R u113 Z2549 113) 116),Z3978,(R (R Z6888 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z63 65) 74),(R (R Z6932 u6 6) u70 70),(R u74 (R u65 Z63 65) 74),(R u74 (R u65 Z63 65) 74)⟩,⟨(R u96 Z1444 96),Z7604,(R u96 Z1444 96),(R u96 Z1444 96)⟩,(R u116 (R Z2675 u115 115) 116),Z4134⟩,⟨⟨(R u74 (R Z508 u73 73) 74),(R (R (R Z7036 u6 6) u70 70) u123 123),(R u74 (R Z508 u73 73) 74),(R u74 (R Z508 u73 73) 74)⟩,⟨(R u96 Z1649 96),Z7777,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R Z3077 u52 52),Z4534⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7321 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z1990,Z3433,(R (R Z6091 u6 6) u70 70)⟩,⟨⟨Z1180,Z7463,Z1180,Z1180⟩,(R u48 Z2261 48),Z3710,(R Z6795 u89 89)⟩⟩,⟨⟨⟨Z141,(R (R Z6954 u6 6) u70 70),Z141,Z141⟩,⟨(R u21 Z1486 21),(R Z7688 u89 89),(R u21 Z1486 21),(R u21 Z1486 21)⟩,(R Z2783 u117 117),Z4206⟩,⟨⟨(R (R Z562 u67 67) u73 73),(R Z7093 u123 123),(R (R Z562 u67 67) u73 73),(R (R Z562 u67 67) u73 73)⟩,⟨Z1759,Z7816,Z1759,Z1759⟩,(R Z3155 u117 117),Z4666⟩,⟨⟨(R u51 Z956 51),(R Z7375 u123 123),(R u51 Z956 51),(R u51 Z956 51)⟩,(R u48 Z2048 48),Z3495,Z6633⟩,⟨⟨(R u96 Z1232 96),Z7492,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u110 Z2331 110),Z3827,(R Z6831 u89 89)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R (R Z6985 u6 6) u70 70) u89 89),(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u32 Z1534 32),(R (R Z7710 u89 89) u123 123),(R u32 Z1534 32),(R u32 Z1534 32)⟩,(R u119 (R u116 Z2867 116) 119),Z4334⟩,⟨⟨(R (R Z644 u5 5) u9 9),(R Z7127 u89 89),(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,Z1818,(R u110 Z3203 110),Z5146⟩,⟨⟨Z1023,Z7410,Z1023,Z1023⟩,Z2138,Z3560,(R (R (R Z6729 u6 6) u70 70) u123 123)⟩,⟨⟨Z1312,Z7532,Z1312,Z1312⟩,(R u110 Z2399 110),Z3870,Z6860⟩⟩,⟨⟨⟨(R Z347 u67 67),(R (R (R Z7007 u6 6) u70 70) u123 123),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1599 96),(R Z7746 u123 123),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2985,Z4434⟩,⟨⟨Z748,(R Z7170 u123 123),Z748,Z748⟩,(R Z1920 u117 117),Z3325,Z5537⟩,⟨⟨(R u21 Z1100 21),(R (R Z7442 u89 89) u123 123),(R u21 Z1100 21),(R u21 Z1100 21)⟩,Z2202,Z3651,Z6769⟩,⟨⟨Z1394,(R Z7579 u89 89),Z1394,Z1394⟩,(R u113 Z2553 113),Z4014,(R (R Z6893 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R Z6900 u6 6) u70 70),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R (R Z1410 u89 89) u123 123),(R (R Z7586 u89 89) u123 123),(R (R Z1410 u89 89) u123 123),(R (R Z1410 u89 89) u123 123)⟩,(R u113 Z2558 113),Z4050⟩,⟨⟨(R Z374 u6 6),(R (R (R Z7014 u6 6) u70 70) u123 123),(R Z374 u6 6),(R Z374 u6 6)⟩,⟨(R u96 Z1604 96),Z7753,(R u96 Z1604 96),(R u96 Z1604 96)⟩,Z2997,Z4458⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z7296 u89 89),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,Z1927,Z3335,Z5690⟩,⟨⟨(R (R Z1142 u70 70) u85 85),Z7448,(R (R Z1142 u70 70) u85 85),(R (R Z1142 u70 70) u85 85)⟩,(R (R (R Z2236 u108 108) u111 111) u123 123),Z3668,Z6780⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z6939 u6 6) u70 70),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z1452 96),Z7611,(R u96 Z1452 96),(R u96 Z1452 96)⟩,Z2734,Z4154⟩,⟨⟨Z522,Z7068,Z522,Z522⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z7789 u123 123),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,Z3108,Z4570⟩,⟨⟨Z931,Z7331,Z931,Z931⟩,(R u119 Z2019 119),Z3447,(R Z6341 u123 123)⟩,⟨⟨(R Z1195 u85 85),Z7471,(R Z1195 u85 85),(R Z1195 u85 85)⟩,Z2312,Z3759,Z6801⟩⟩,⟨⟨⟨Z180,(R (R Z6961 u6 6) u70 70),Z180,Z180⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R Z7695 u89 89) u123 123),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,(R u119 Z2833 119),Z4246⟩,⟨⟨(R Z591 u10 10),Z7100,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨Z1765,Z7847,Z1765,Z1765⟩,(R Z3179 u46 46),Z4706⟩,⟨⟨(R (R Z986 u67 67) u115 115),Z7396,(R (R Z986 u67 67) u115 115),(R (R Z986 u67 67) u115 115)⟩,(R (R (R Z2107 u9 9) u33 33) u57 57),Z3517,(R (R Z6713 u6 6) u70 70)⟩,⟨⟨(R u96 Z1244 96),(R Z7512 u89 89),(R u96 Z1244 96),(R u96 Z1244 96)⟩,(R Z2347 u111 111),Z3848,Z6841⟩⟩,⟨⟨⟨Z309,(R (R Z6992 u6 6) u70 70),Z309,Z309⟩,⟨(R u96 Z1556 96),(R Z7717 u89 89),(R u96 Z1556 96),(R u96 Z1556 96)⟩,(R u113 Z2936 113),Z4350⟩,⟨⟨(R Z670 u73 73),Z7134,(R Z670 u73 73),(R Z670 u73 73)⟩,Z1848,(R (R (R Z3260 u111 111) u123 123) u128 128),Z5266⟩,⟨⟨(R u116 Z1030 116),Z7416,(R u116 Z1030 116),(R u116 Z1030 116)⟩,(R u110 Z2167 110),Z3615,(R Z6737 u89 89)⟩,⟨⟨(R u74 Z1349 74),Z7539,(R u74 Z1349 74),(R u74 Z1349 74)⟩,(R u48 Z2465 48),Z3875,(R Z6867 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R (R Z6921 u6 6) u70 70) u89 89),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u32 Z1420 32),Z7590,(R u32 Z1420 32),(R u32 Z1420 32)⟩,(R u116 Z2666 116),Z4082⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z7020 u6 6) u70 70) u123 123),(R (R (R Z403 u70 70) u80 80) u104 104),(R (R (R Z403 u70 70) u80 80) u104 104)⟩,⟨(R u96 Z1608 96),(R Z7766 u123 123),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z3009,Z4490⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z7302,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z1950 u6 6) u46 46),Z3385,Z5719⟩,⟨⟨(R (R Z1146 u70 70) u85 85),Z7453,(R (R Z1146 u70 70) u85 85),(R (R Z1146 u70 70) u85 85)⟩,(R u48 Z2247 48),Z3688,Z6785⟩⟩,⟨⟨⟨(R u1 Z92 1),(R (R Z6945 u6 6) u70 70),(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1466,Z7617,Z1466,Z1466⟩,(R (R Z2755 u50 50) u53 53),Z4170⟩,⟨⟨(R Z536 u9 9),Z7074,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨Z1727,Z7798,Z1727,Z1727⟩,(R (R Z3130 u53 53) u57 57),Z4602⟩,⟨⟨Z936,Z7354,Z936,Z936⟩,(R u48 Z2035 48),Z3454,Z6413⟩,⟨⟨(R u32 Z1209 32),(R Z7481 u123 123),(R u32 Z1209 32),(R u32 Z1209 32)⟩,(R Z2318 u46 46),Z3763,Z6810⟩⟩,⟨⟨⟨(R Z188 u67 67),(R (R Z6966 u6 6) u70 70),(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u32 Z1520 32),(R Z7700 u89 89),(R u32 Z1520 32),(R u32 Z1520 32)⟩,(R u119 (R (R Z2839 u115 115) u117 117) 119),Z4294⟩,⟨⟨Z618,Z7106,Z618,Z618⟩,(R u51 Z1785 51),Z3189,Z4730⟩,⟨⟨Z991,Z7401,Z991,Z991⟩,Z2121,Z3524,(R (R (R Z6720 u6 6) u70 70) u89 89)⟩,⟨⟨(R (R Z1275 u9 9) u17 17),(R Z7517 u89 89),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,(R u112 (R u110 Z2378 110) 112),Z3855,Z6847⟩⟩,⟨⟨⟨(R Z321 u5 5),(R (R Z6998 u6 6) u70 70),(R Z321 u5 5),(R Z321 u5 5)⟩,⟨(R u96 Z1560 96),(R Z7731 u89 89),(R u96 Z1560 96),(R u96 Z1560 96)⟩,Z2959,Z4366⟩,⟨⟨(R (R (R Z697 u6 6) u10 10) u46 46),Z7138,(R (R (R Z697 u6 6) u10 10) u46 46),(R (R (R Z697 u6 6) u10 10) u46 46)⟩,Z1871,(R u48 (R u32 Z3284 32) 48),Z5451⟩,⟨⟨(R u21 Z1044 21),Z7422,(R u21 Z1044 21),(R u21 Z1044 21)⟩,(R u74 Z2171 74),Z3619,Z6741⟩,⟨⟨Z1360,Z7549,Z1360,Z1360⟩,(R u113 Z2510 113),Z3879,(R (R Z6885 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R (R Z6927 u6 6) u70 70),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u32 Z1431 32),Z7596,(R u32 Z1431 32),(R u32 Z1431 32)⟩,(R u116 Z2672 116),Z4122⟩,⟨⟨(R u74 Z501 74),(R (R Z7030 u6 6) u70 70),(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1644 96),Z7773,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R Z3022 u57 57),Z4518⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z7312,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R u110 Z1967 110),Z3424,Z5745⟩,⟨⟨(R u21 Z1160 21),(R Z7459 u123 123),(R u21 Z1160 21),(R u21 Z1160 21)⟩,(R u48 Z2255 48),Z3704,(R Z6791 u123 123)⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z6950 u6 6) u70 70),(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R u21 Z1483 21),(R Z7630 u123 123),(R u21 Z1483 21),(R u21 Z1483 21)⟩,Z2776,Z4182⟩,⟨⟨Z548,(R Z7084 u89 89),Z548,Z548⟩,⟨(R (R Z1736 u33 33) u50 50),(R Z7810 u123 123),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,Z3147,Z4642⟩,⟨⟨(R u51 Z946 51),Z7361,(R u51 Z946 51),(R u51 Z946 51)⟩,(R u48 Z2044 48),Z3488,(R Z6529 u89 89)⟩,⟨⟨(R u32 Z1219 32),(R Z7488 u123 123),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u110 Z2328 110),Z3816,Z6817⟩⟩,⟨⟨⟨(R Z192 u67 67),(R (R (R Z6982 u6 6) u70 70) u89 89),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u32 Z1531 32),(R Z7705 u89 89),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R Z2864 u55 55),Z4322⟩,⟨⟨Z634,(R Z7123 u89 89),Z634,Z634⟩,(R (R Z1814 u67 67) u115 115),Z3193,Z4838⟩,⟨⟨Z1018,Z7406,Z1018,Z1018⟩,(R Z2134 u73 73),Z3555,(R (R Z6724 u6 6) u70 70)⟩,⟨⟨Z1307,(R Z7529 u123 123),Z1307,Z1307⟩,(R u112 (R u110 Z2388 110) 112),Z3866,(R Z6854 u123 123)⟩⟩,⟨⟨⟨Z330,(R (R Z7002 u6 6) u70 70),Z330,Z330⟩,⟨(R u32 Z1574 32),Z7738,(R u32 Z1574 32),(R u32 Z1574 32)⟩,(R (R Z2970 u50 50) u57 57),Z4402⟩,⟨⟨Z724,(R Z7156 u123 123),Z724,Z724⟩,(R (R (R Z1897 u5 5) u33 33) u53 53),Z3321,Z5512⟩,⟨⟨Z1095,(R Z7437 u89 89),Z1095,Z1095⟩,(R u74 Z2182 74),Z3637,Z6765⟩,⟨⟨Z1375,(R Z7564 u123 123),Z1375,Z1375⟩,(R u116 (R u113 Z2550 113) 116),Z3998,(R (R (R Z6890 u6 6) u70 70) u89 89)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),(R (R Z6933 u6 6) u70 70),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z1445 96),Z7605,(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u116 (R Z2676 u115 115) 116),Z4138⟩,⟨⟨(R u74 (R Z509 u73 73) 74),Z7054,(R u74 (R Z509 u73 73) 74),(R u74 (R Z509 u73 73) 74)⟩,⟨(R u96 Z1652 96),Z7779,(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R Z3078 u52 52),Z4538⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7322,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,(R Z1998 u55 55),Z3434,(R (R (R Z6093 u6 6) u70 70) u123 123)⟩,⟨⟨(R u119 Z1181 119),Z7465,(R u119 Z1181 119),(R u119 Z1181 119)⟩,Z2295,Z3733,Z6796⟩⟩,⟨⟨⟨Z151,(R (R Z6956 u6 6) u70 70),Z151,Z151⟩,⟨Z1489,(R Z7689 u89 89),Z1489,Z1489⟩,(R Z2785 u117 117),Z4210⟩,⟨⟨(R (R Z564 u67 67) u73 73),Z7094,(R (R Z564 u67 67) u73 73),(R (R Z564 u67 67) u73 73)⟩,⟨Z1760,(R Z7817 u123 123),Z1760,Z1760⟩,(R Z3156 u117 117),Z4686⟩,⟨⟨(R Z957 u17 17),Z7376,(R Z957 u17 17),(R Z957 u17 17)⟩,(R u48 Z2050 48),Z3496,Z6635⟩,⟨⟨(R u96 Z1235 96),Z7493,(R u96 Z1235 96),(R u96 Z1235 96)⟩,Z2338,Z3829,(R Z6832 u89 89)⟩⟩,⟨⟨⟨(R (R Z244 u70 70) u85 85),(R (R (R Z6987 u6 6) u70 70) u89 89),(R (R Z244 u70 70) u85 85),(R (R Z244 u70 70) u85 85)⟩,⟨(R u32 Z1535 32),(R Z7711 u89 89),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u119 Z2870 119),Z4336⟩,⟨⟨Z660,Z7128,Z660,Z660⟩,Z1822,(R u110 Z3204 110),Z5247⟩,⟨⟨(R u116 Z1024 116),(R Z7412 u89 89),(R u116 Z1024 116),(R u116 Z1024 116)⟩,Z2144,Z3561,(R (R Z6730 u6 6) u70 70)⟩,⟨⟨Z1316,Z7534,Z1316,Z1316⟩,(R u48 Z2402 48),Z3871,(R Z6861 u123 123)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R (R Z7008 u6 6) u70 70),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1600 96),Z7747,(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2993,Z4438⟩,⟨⟨Z761,Z7171,Z761,Z761⟩,(R Z1922 u117 117),Z3326,Z5556⟩,⟨⟨(R u21 Z1102 21),(R Z7443 u89 89),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2203,Z3660,Z6771⟩,⟨⟨Z1403,(R Z7580 u89 89),Z1403,Z1403⟩,(R u113 Z2554 113),Z4030,(R (R Z6894 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R (R Z6917 u6 6) u70 70),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R (R Z1412 u89 89) u123 123),(R Z7587 u89 89),(R (R Z1412 u89 89) u123 123),(R (R Z1412 u89 89) u123 123)⟩,(R u51 (R u49 Z2589 49) 51),Z4062⟩,⟨⟨(R Z377 u6 6),(R (R Z7015 u6 6) u70 70),(R Z377 u6 6),(R Z377 u6 6)⟩,⟨(R u96 Z1605 96),Z7760,(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2998,Z4462⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z7297,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1930,Z3337,Z5699⟩,⟨⟨(R Z1143 u85 85),Z7450,(R Z1143 u85 85),(R Z1143 u85 85)⟩,(R (R (R Z2238 u108 108) u111 111) u123 123),Z3670,(R Z6782 u89 89)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z6941 u6 6) u70 70),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u96 Z1456 96),Z7613,(R u96 Z1456 96),(R u96 Z1456 96)⟩,Z2748,Z4158⟩,⟨⟨Z531,Z7069,Z531,Z531⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z7794 u123 123),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,Z3109,Z4578⟩,⟨⟨Z932,(R Z7345 u89 89),Z932,Z932⟩,(R u119 Z2022 119),Z3449,(R Z6343 u123 123)⟩,⟨⟨Z1201,(R Z7472 u123 123),Z1201,Z1201⟩,Z2313,Z3760,(R Z6804 u123 123)⟩⟩,⟨⟨⟨Z184,(R (R Z6962 u6 6) u70 70),Z184,Z184⟩,⟨(R (R Z1517 u85 85) u89 89),(R Z7696 u89 89),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,(R u119 (R (R Z2834 u115 115) u117 117) 119),Z4254⟩,⟨⟨(R u74 Z593 74),Z7102,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u51 Z1773 51),(R Z7848 u123 123),(R u51 Z1773 51),(R u51 Z1773 51)⟩,(R Z3181 u46 46),Z4714⟩,⟨⟨(R (R Z988 u67 67) u115 115),(R Z7397 u123 123),(R (R Z988 u67 67) u115 115),(R (R Z988 u67 67) u115 115)⟩,(R (R (R Z2108 u9 9) u33 33) u57 57),Z3519,(R (R Z6715 u6 6) u70 70)⟩,⟨⟨(R u96 Z1245 96),(R Z7513 u89 89),(R u96 Z1245 96),(R u96 Z1245 96)⟩,(R u112 (R u110 Z2375 110) 112),Z3849,Z6843⟩⟩,⟨⟨⟨Z310,(R (R Z6993 u6 6) u70 70),Z310,Z310⟩,⟨(R u96 Z1557 96),(R Z7724 u89 89),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R (R Z2942 u89 89) u123 123),Z4354⟩,⟨⟨Z671,(R Z7135 u123 123),Z671,Z671⟩,(R u116 Z1854 116),(R u48 (R u32 Z3274 32) 48),Z5267⟩,⟨⟨(R u116 Z1031 116),Z7418,(R u116 Z1031 116),(R u116 Z1031 116)⟩,(R u110 Z2168 110),Z3616,Z6738⟩,⟨⟨(R u74 Z1350 74),Z7543,(R u74 Z1350 74),(R u74 Z1350 74)⟩,(R u48 (R Z2471 u46 46) 48),Z3876,(R Z6876 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z6922 u6 6) u70 70),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u32 Z1424 32),Z7592,(R u32 Z1424 32),(R u32 Z1424 32)⟩,(R u116 Z2668 116),Z4102⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R (R Z7021 u6 6) u70 70),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨(R u32 Z1632 32),(R Z7768 u123 123),(R u32 Z1632 32),(R u32 Z1632 32)⟩,(R u51 Z3016 51),Z4492⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7305 u123 123),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R u110 Z1955 110),Z3388,Z5722⟩,⟨⟨Z1148,Z7454,Z1148,Z1148⟩,(R u48 Z2249 48),Z3697,Z6786⟩⟩,⟨⟨⟨(R u1 Z99 1),(R (R Z6946 u6 6) u70 70),(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R u21 Z1471 21),Z7624,(R u21 Z1471 21),(R u21 Z1471 21)⟩,(R (R Z2756 u50 50) u53 53),Z4174⟩,⟨⟨(R Z538 u9 9),Z7079,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨Z1730,Z7800,Z1730,Z1730⟩,(R (R Z3131 u53 53) u57 57),Z4610⟩,⟨⟨Z941,Z7357,Z941,Z941⟩,(R u48 Z2038 48),Z3455,Z6415⟩,⟨⟨(R u32 Z1210 32),Z7482,(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R Z2319 u46 46),Z3764,Z6813⟩⟩,⟨⟨⟨(R Z189 u67 67),(R (R Z6968 u6 6) u70 70),(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u32 Z1521 32),(R Z7702 u89 89),(R u32 Z1521 32),(R u32 Z1521 32)⟩,Z2840,Z4306⟩,⟨⟨Z621,(R Z7118 u89 89),Z621,Z621⟩,(R Z1787 u33 33),(R u110 Z3190 110),Z4773⟩,⟨⟨Z992,Z7402,Z992,Z992⟩,Z2130,Z3525,(R (R Z6721 u6 6) u70 70)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R Z7520 u89 89) u123 123),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2385 110) 112),Z3859,Z6848⟩⟩,⟨⟨⟨(R Z326 u5 5),(R (R (R Z6999 u6 6) u70 70) u123 123),(R Z326 u5 5),(R Z326 u5 5)⟩,⟨Z1570,(R (R Z7732 u89 89) u123 123),Z1570,Z1570⟩,Z2962,Z4370⟩,⟨⟨(R u74 Z703 74),Z7142,(R u74 Z703 74),(R u74 Z703 74)⟩,Z1873,Z3317,Z5452⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R Z7434 u89 89),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,(R u74 Z2172 74),Z3620,Z6745⟩,⟨⟨Z1362,(R Z7550 u123 123),Z1362,Z1362⟩,(R u113 Z2519 113),Z3880,(R (R Z6886 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),(R (R Z6929 u6 6) u70 70),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1432 32),Z7598,(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u116 Z2673 116),Z4126⟩,⟨⟨(R u74 (R Z506 u73 73) 74),(R (R (R Z7034 u6 6) u70 70) u123 123),(R u74 (R Z506 u73 73) 74),(R u74 (R Z506 u73 73) 74)⟩,⟨(R u96 Z1645 96),(R Z7774 u123 123),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R Z3073 u52 52),Z4526⟩,⟨⟨Z883,(R Z7318 u123 123),Z883,Z883⟩,(R (R Z1973 u70 70) u104 104),Z3427,Z5861⟩,⟨⟨(R u21 Z1162 21),Z7460,(R u21 Z1162 21),(R u21 Z1162 21)⟩,(R u48 Z2259 48),Z3706,Z6792⟩⟩,⟨⟨⟨(R u1 Z103 1),(R (R Z6951 u6 6) u70 70),(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R u21 Z1484 21),Z7631,(R u21 Z1484 21),(R u21 Z1484 21)⟩,(R Z2781 u117 117),Z4186⟩,⟨⟨(R (R Z559 u67 67) u73 73),Z7085,(R (R Z559 u67 67) u73 73),(R (R Z559 u67 67) u73 73)⟩,⟨(R (R Z1737 u33 33) u50 50),Z7811,(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,(R Z3152 u117 117),Z4654⟩,⟨⟨(R u51 Z954 51),Z7372,(R u51 Z954 51),(R u51 Z954 51)⟩,(R u48 Z2045 48),Z3491,Z6573⟩,⟨⟨(R u32 Z1221 32),(R Z7490 u89 89),(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u110 Z2329 110),Z3817,(R Z6829 u89 89)⟩⟩,⟨⟨⟨(R u65 Z231 65),(R (R (R Z6983 u6 6) u70 70) u89 89),(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u32 Z1532 32),(R Z7707 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R (R Z2865 u52 52) u55 55),Z4326⟩,⟨⟨(R (R Z639 u5 5) u9 9),(R Z7125 u89 89),(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,(R (R Z1815 u67 67) u115 115),(R u110 Z3201 110),Z4963⟩,⟨⟨(R u116 Z1019 116),Z7408,(R u116 Z1019 116),(R u116 Z1019 116)⟩,(R Z2135 u73 73),Z3557,(R (R Z6726 u6 6) u70 70)⟩,⟨⟨Z1309,Z7530,Z1309,Z1309⟩,(R u112 (R u110 Z2389 110) 112),Z3868,Z6855⟩⟩,⟨⟨⟨Z335,(R (R Z7004 u6 6) u70 70),Z335,Z335⟩,⟨(R u32 Z1580 32),(R Z7739 u123 123),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R (R Z2971 u50 50) u57 57),Z4414⟩,⟨⟨Z735,(R Z7165 u123 123),Z735,Z735⟩,Z1901,Z3322,Z5529⟩,⟨⟨(R u21 Z1096 21),(R Z7439 u89 89),(R u21 Z1096 21),(R u21 Z1096 21)⟩,Z2189,Z3639,Z6766⟩,⟨⟨Z1376,(R Z7566 u123 123),Z1376,Z1376⟩,(R u116 (R u113 Z2551 113) 116),Z4006,(R (R Z6891 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),(R (R (R Z6935 u6 6) u70 70) u89 89),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z1446 96),Z7607,(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u116 (R Z2677 u115 115) 116),Z4142⟩,⟨⟨(R u74 (R Z510 u73 73) 74),Z7055,(R u74 (R Z510 u73 73) 74),(R u74 (R Z510 u73 73) 74)⟩,⟨(R (R u96 (R Z1658 u80 80) 96) u128 128),(R Z7780 u123 123),(R (R u96 (R Z1658 u80 80) 96) u128 128),(R (R u96 (R Z1658 u80 80) 96) u128 128)⟩,(R u116 Z3093 116),Z4542⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7324,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,(R Z2001 u55 55),Z3439,(R Z6307 u89 89)⟩,⟨⟨(R u119 Z1184 119),(R Z7466 u123 123),(R u119 Z1184 119),(R u119 Z1184 119)⟩,Z2306,Z3735,Z6797⟩⟩,⟨⟨⟨Z164,(R (R (R Z6957 u6 6) u70 70) u123 123),Z164,Z164⟩,⟨Z1502,(R Z7690 u89 89),Z1502,Z1502⟩,(R u119 Z2821 119),Z4212⟩,⟨⟨Z565,(R Z7096 u89 89),Z565,Z565⟩,⟨Z1761,(R Z7825 u123 123),Z1761,Z1761⟩,(R Z3157 u117 117),Z4694⟩,⟨⟨Z967,(R Z7390 u123 123),Z967,Z967⟩,Z2083,Z3500,(R Z6645 u123 123)⟩,⟨⟨(R u96 Z1238 96),Z7494,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2339,Z3830,(R (R Z6837 u89 89) u123 123)⟩⟩,⟨⟨⟨Z300,(R (R (R Z6989 u6 6) u70 70) u89 89),Z300,Z300⟩,⟨(R u96 Z1546 96),(R Z7713 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,(R u119 (R u116 Z2873 116) 119),Z4338⟩,⟨⟨(R Z665 u73 73),Z7129,(R Z665 u73 73),(R Z665 u73 73)⟩,Z1831,Z3211,Z5260⟩,⟨⟨(R u116 Z1025 116),Z7413,(R u116 Z1025 116),(R u116 Z1025 116)⟩,Z2150,Z3589,Z6732⟩,⟨⟨Z1322,Z7536,Z1322,Z1322⟩,(R u48 Z2403 48),Z3872,Z6862⟩⟩,⟨⟨⟨(R Z349 u67 67),(R (R Z7009 u6 6) u70 70),(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1601 96),Z7749,(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2994,Z4442⟩,⟨⟨Z762,(R Z7172 u123 123),Z762,Z762⟩,(R Z1923 u117 117),Z3327,Z5658⟩,⟨⟨(R u21 Z1104 21),Z7444,(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2204,Z3661,(R Z6777 u123 123)⟩,⟨⟨(R Z1407 u89 89),(R Z7581 u89 89),(R Z1407 u89 89),(R Z1407 u89 89)⟩,(R u113 Z2555 113),Z4038,(R (R Z6896 u6 6) u70 70)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),(R (R Z6918 u6 6) u70 70),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1413,Z7588,Z1413,Z1413⟩,(R u51 (R u49 Z2590 49) 51),Z4078⟩,⟨⟨Z378,(R (R Z7017 u6 6) u70 70),Z378,Z378⟩,⟨(R u96 Z1606 96),(R Z7761 u123 123),(R u96 Z1606 96),(R u96 Z1606 96)⟩,(R u51 Z3007 51),Z4466⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z7299,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,Z1936,Z3339,Z5702⟩,⟨⟨(R (R Z1144 u70 70) u85 85),(R Z7451 u123 123),(R (R Z1144 u70 70) u85 85),(R (R Z1144 u70 70) u85 85)⟩,(R (R Z2241 u111 111) u123 123),Z3675,Z6783⟩⟩,⟨⟨⟨(R u1 Z90 1),(R (R Z6943 u6 6) u70 70),(R u1 Z90 1),(R u1 Z90 1)⟩,⟨(R u96 Z1457 96),Z7615,(R u96 Z1457 96),(R u96 Z1457 96)⟩,Z2750,Z4162⟩,⟨⟨(R Z533 u9 9),(R Z7071 u89 89),(R Z533 u9 9),(R Z533 u9 9)⟩,⟨Z1712,Z7795,Z1712,Z1712⟩,Z3115,Z4582⟩,⟨⟨Z933,(R (R Z7351 u89 89) u123 123),Z933,Z933⟩,(R (R Z2025 u104 104) u111 111),Z3451,Z6409⟩,⟨⟨(R u32 Z1203 32),Z7473,(R u32 Z1203 32),(R u32 Z1203 32)⟩,Z2314,Z3761,(R Z6807 u89 89)⟩⟩,⟨⟨⟨Z186,(R (R Z6963 u6 6) u70 70),Z186,Z186⟩,⟨(R (R Z1518 u85 85) u89 89),(R Z7697 u89 89),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,(R u119 (R (R Z2835 u115 115) u117 117) 119),Z4262⟩,⟨⟨(R u74 Z605 74),Z7104,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u51 Z1782 51),(R Z7852 u123 123),(R u51 Z1782 51),(R u51 Z1782 51)⟩,(R Z3182 u46 46),Z4716⟩,⟨⟨Z989,Z7398,Z989,Z989⟩,(R (R (R Z2109 u9 9) u33 33) u57 57),Z3521,(R (R Z6717 u6 6) u70 70)⟩,⟨⟨(R u96 Z1247 96),(R Z7514 u89 89),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R u112 (R u110 Z2376 110) 112),Z3852,Z6845⟩⟩,⟨⟨⟨Z317,(R (R Z6994 u6 6) u70 70),Z317,Z317⟩,⟨(R u96 Z1558 96),(R (R Z7725 u89 89) u123 123),(R u96 Z1558 96),(R u96 Z1558 96)⟩,Z2946,Z4358⟩,⟨⟨(R (R Z694 u10 10) u46 46),Z7136,(R (R Z694 u10 10) u46 46),(R (R Z694 u10 10) u46 46)⟩,(R u116 Z1860 116),(R u48 (R u32 Z3280 32) 48),Z5440⟩,⟨⟨(R u116 Z1035 116),Z7420,(R u116 Z1035 116),(R u116 Z1035 116)⟩,(R u110 (R u74 Z2169 74) 110),Z3617,Z6739⟩,⟨⟨(R u74 Z1353 74),(R Z7544 u123 123),(R u74 Z1353 74),(R u74 Z1353 74)⟩,(R u113 Z2508 113),Z3877,(R Z6881 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u73 73),(R (R Z6923 u6 6) u70 70),(R (R (R u65 Z34 65) u67 67) u73 73),(R (R (R u65 Z34 65) u67 67) u73 73)⟩,⟨(R u32 Z1425 32),Z7594,(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u116 Z2670 116),Z4110⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u104 104),(R (R Z7028 u6 6) u70 70),(R (R (R Z405 u70 70) u80 80) u104 104),(R (R (R Z405 u70 70) u80 80) u104 104)⟩,⟨(R u32 Z1642 32),Z7769,(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R u51 Z3017 51),Z4494⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z7306,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,Z1956,Z3395,Z5730⟩,⟨⟨(R u21 Z1151 21),Z7456,(R u21 Z1151 21),(R u21 Z1151 21)⟩,(R u48 Z2253 48),Z3701,Z6788⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R (R Z6948 u6 6) u70 70) u89 89),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u21 Z1480 21),(R Z7625 u123 123),(R u21 Z1480 21),(R u21 Z1480 21)⟩,(R (R Z2757 u50 50) u53 53),Z4176⟩,⟨⟨Z544,(R Z7080 u123 123),Z544,Z544⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z7801 u123 123),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,Z3132,Z4614⟩,⟨⟨Z942,Z7359,Z942,Z942⟩,(R u48 Z2039 48),Z3456,Z6421⟩,⟨⟨(R u32 Z1212 32),(R Z7486 u123 123),(R u32 Z1212 32),(R u32 Z1212 32)⟩,(R u110 Z2326 110),Z3810,Z6815⟩⟩,⟨⟨⟨(R Z190 u67 67),(R (R (R Z6969 u6 6) u70 70) u123 123),(R Z190 u67 67),(R Z190 u67 67)⟩,⟨(R u32 Z1522 32),(R (R Z7703 u89 89) u123 123),(R u32 Z1522 32),(R u32 Z1522 32)⟩,(R (R Z2861 u52 52) u55 55),Z4314⟩,⟨⟨Z622,(R Z7120 u89 89),Z622,Z622⟩,Z1796,Z3191,Z4801⟩,⟨⟨(R Z1014 u52 52),Z7403,(R Z1014 u52 52),(R Z1014 u52 52)⟩,(R Z2131 u73 73),Z3540,(R (R Z6722 u6 6) u70 70)⟩,⟨⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R Z7521 u89 89),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,(R u112 (R u110 Z2386 110) 112),Z3860,Z6849⟩⟩,⟨⟨⟨Z328,(R (R Z7000 u6 6) u70 70),Z328,Z328⟩,⟨Z1572,Z7734,Z1572,Z1572⟩,Z2965,Z4378⟩,⟨⟨(R u110 (R u74 Z704 74) 110),(R Z7143 u123 123),(R u110 (R u74 Z704 74) 110),(R u110 (R u74 Z704 74) 110)⟩,(R (R (R Z1894 u5 5) u33 33) u53 53),Z3318,Z5503⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z7435 u89 89),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,(R u110 (R u74 Z2180 74) 110),Z3632,(R Z6746 u123 123)⟩,⟨⟨Z1371,Z7551,Z1371,Z1371⟩,(R (R (R u113 Z2521 113) u115 115) u117 117),Z3881,(R (R Z6887 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R (R Z6931 u6 6) u70 70),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u96 Z1440 96),(R Z7603 u123 123),(R u96 Z1440 96),(R u96 Z1440 96)⟩,(R u116 Z2674 116),Z4130⟩,⟨⟨(R u74 (R Z507 u73 73) 74),(R (R Z7035 u6 6) u70 70),(R u74 (R Z507 u73 73) 74),(R u74 (R Z507 u73 73) 74)⟩,⟨(R u96 Z1648 96),Z7775,(R u96 Z1648 96),(R u96 Z1648 96)⟩,Z3075,Z4530⟩,⟨⟨Z894,Z7319,Z894,Z894⟩,Z1977,Z3430,(R (R Z6083 u6 6) u70 70)⟩,⟨⟨(R Z1173 u55 55),Z7461,(R Z1173 u55 55),(R Z1173 u55 55)⟩,(R u48 Z2260 48),Z3708,Z6793⟩⟩,⟨⟨⟨(R u1 Z104 1),(R (R Z6952 u6 6) u70 70),(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1485,(R Z7632 u123 123),Z1485,Z1485⟩,(R Z2782 u117 117),Z4194⟩,⟨⟨(R (R Z560 u67 67) u73 73),Z7088,(R (R Z560 u67 67) u73 73),(R (R Z560 u67 67) u73 73)⟩,⟨Z1756,(R Z7815 u123 123),Z1756,Z1756⟩,(R Z3153 u117 117),Z4662⟩,⟨⟨(R u51 Z955 51),Z7374,(R u51 Z955 51),(R u51 Z955 51)⟩,(R u48 Z2047 48),Z3493,Z6575⟩,⟨⟨(R u96 Z1229 96),Z7491,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u110 Z2330 110),Z3823,(R Z6830 u89 89)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R (R Z6984 u6 6) u70 70) u89 89),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u32 Z1533 32),(R Z7709 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,(R Z2866 u52 52),Z4330⟩,⟨⟨(R (R Z643 u5 5) u9 9),(R (R Z7126 u89 89) u123 123),(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,(R (R Z1817 u67 67) u115 115),Z3202,Z5062⟩,⟨⟨(R u116 Z1022 116),(R Z7409 u123 123),(R u116 Z1022 116),(R u116 Z1022 116)⟩,Z2136,Z3559,(R (R Z6728 u6 6) u70 70)⟩,⟨⟨Z1311,Z7531,Z1311,Z1311⟩,(R u112 (R u110 Z2390 110) 112),Z3869,Z6856⟩⟩,⟨⟨⟨Z336,(R (R Z7006 u6 6) u70 70),Z336,Z336⟩,⟨(R u32 Z1582 32),Z7741,(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2973,Z4426⟩,⟨⟨Z747,Z7166,Z747,Z747⟩,(R Z1918 u117 117),Z3323,Z5533⟩,⟨⟨(R u21 Z1099 21),(R Z7441 u89 89),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2193,Z3641,(R Z6768 u89 89)⟩,⟨⟨Z1380,(R Z7578 u89 89),Z1380,Z1380⟩,(R u116 (R u113 Z2552 113) 116),Z4010,(R (R Z6892 u6 6) u70 70)⟩⟩⟩,⟨⟨⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z6936 u6 6) u70 70),(R u74 (R u65 Z69 65) 74),(R u74 (R u65 Z69 65) 74)⟩,⟨(R u96 Z1450 96),Z7609,(R u96 Z1450 96),(R u96 Z1450 96)⟩,(R u116 (R Z2678 u115 115) 116),Z4146⟩,⟨⟨Z512,(R Z7057 u89 89),Z512,Z512⟩,⟨(R u113 (R u65 Z1695 65) 113),Z7781,(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,(R (R (R Z3101 u108 108) u123 123) u128 128),Z4546⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7327,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,(R u119 Z2015 119),Z3445,Z6313⟩,⟨⟨(R u119 Z1192 119),Z7467,(R u119 Z1192 119),(R u119 Z1192 119)⟩,Z2307,Z3756,Z6798⟩⟩,⟨⟨⟨Z165,(R (R Z6958 u6 6) u70 70),Z165,Z165⟩,⟨Z1508,(R Z7692 u89 89),Z1508,Z1508⟩,(R u119 Z2822 119),Z4218⟩,⟨⟨Z574,Z7097,Z574,Z574⟩,⟨Z1762,(R Z7830 u123 123),Z1762,Z1762⟩,Z3158,Z4698⟩,⟨⟨(R Z984 u115 115),Z7391,(R Z984 u115 115),(R Z984 u115 115)⟩,Z2084,Z3505,(R Z6709 u123 123)⟩,⟨⟨(R u96 Z1241 96),(R Z7499 u123 123),(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2340,Z3831,Z6839⟩⟩,⟨⟨⟨Z306,(R (R (R (R Z6990 u6 6) u70 70) u89 89) u123 123),Z306,Z306⟩,⟨(R u96 Z1547 96),(R Z7715 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u113 Z2924 113),Z4342⟩,⟨⟨(R Z666 u73 73),Z7130,(R Z666 u73 73),(R Z666 u73 73)⟩,(R Z1843 u52 52),(R Z3235 u55 55),Z5263⟩,⟨⟨(R u116 Z1028 116),Z7414,(R u116 Z1028 116),(R u116 Z1028 116)⟩,(R (R Z2159 u10 10) u46 46),Z3613,Z6734⟩,⟨⟨Z1325,(R Z7537 u123 123),Z1325,Z1325⟩,(R u48 Z2405 48),Z3873,Z6864⟩⟩,⟨⟨⟨(R Z352 u67 67),(R (R Z7011 u6 6) u70 70),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u96 Z1602 96),Z7751,(R u96 Z1602 96),(R u96 Z1602 96)⟩,Z2995,Z4450⟩,⟨⟨Z764,Z7293,Z764,Z764⟩,Z1924,Z3328,Z5659⟩,⟨⟨Z1134,Z7445,Z1134,Z1134⟩,Z2205,Z3665,Z6778⟩,⟨⟨(R (R Z1408 u89 89) u123 123),(R Z7583 u89 89),(R (R Z1408 u89 89) u123 123),(R (R Z1408 u89 89) u123 123)⟩,(R u113 Z2556 113),Z4042,(R (R Z6898 u6 6) u70 70)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p20931 ok20931)
