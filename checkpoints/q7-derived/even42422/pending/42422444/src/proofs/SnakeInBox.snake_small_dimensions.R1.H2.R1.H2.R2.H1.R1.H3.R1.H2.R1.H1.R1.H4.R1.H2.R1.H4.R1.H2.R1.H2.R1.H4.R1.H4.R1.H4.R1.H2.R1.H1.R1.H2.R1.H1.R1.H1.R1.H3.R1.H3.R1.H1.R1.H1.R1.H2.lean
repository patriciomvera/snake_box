import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1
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
private def s28657 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7822176175558769311768) (lf 57349) (lf 57349)) (node (lf 16174686383) (lf 1098986072023400516) (lf 16174686383) (lf 16174686383)) (node (lf 999913480378728646) (lf 111060204470286) (lf 999913480378728646) (lf 999913480378728646)) (node (lf 66528440393833) (lf 1098987168515031110) (lf 66528440393833) (lf 66528440393833))) (node (node (lf 43433863553039) (lf 9150422815860589019164) (lf 43433863553039) (lf 43433863553039)) (node (lf 3825639449) (lf 738665108095582216) (lf 3825639449) (lf 3825639449)) (node (lf 119311441748119) (lf 945838392099880982) (lf 119311441748119) (lf 119311441748119)) (lf 3293453)) (node (node (lf 10256777044239291965446) (lf 8043618178033072422952) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 12819292319) (lf 1125974681821446152) (lf 12819292319) (lf 12819292319)) (node (lf 6241820701) (lf 1126029657402867738) (lf 6241820701) (lf 6241820701)) (lf 3260741)) (node (node (lf 1315079681179164676) (lf 738678858970333196) (lf 1315079681179164676) (lf 1315079681179164676)) (node (lf 972891882211819716) (lf 9002902897670079692812) (lf 972891882211819716) (lf 972891882211819716)) (node (lf 62129722466349) (lf 909824988243640370) (lf 62129722466349) (lf 62129722466349)) (lf 3383707))) (node (node (node (lf 4764852231) (lf 9150368770466037219352) (lf 4764852231) (lf 4764852231)) (node (lf 837769598330101906) (lf 1062964971585765458) (lf 837769598330101906) (lf 837769598330101906)) (node (lf 16174948553) (lf 9224480000436622770190) (lf 16174948553) (lf 16174948553)) (node (lf 139105067163867) (lf 13556842570) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 927837191354310794) (lf 7822176178857304195102) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 4094124059) (lf 7748371176069194350600) (lf 4094124059) (lf 4094124059)) (node (lf 9076798002144061472918) (lf 9224470997635414523926) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3195163)) (node (node (lf 7969822190145161576584) (lf 8043618181331607306286) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 1548449) (lf 78074720927756) (lf 1548449) (lf 1548449)) (node (lf 6376087583) (lf 7305793448880598712356) (lf 6376087583) (lf 6376087583)) (lf 3195219)) (node (node (lf 11879653541) (lf 945844441963970574) (lf 11879653541) (lf 11879653541)) (node (lf 8634058124478226456770) (lf 1107962482066784268) (lf 8634058124478226456770) (lf 8634058124478226456770)) (node (lf 1135039063399170220) (lf 9076861031641613434930) (lf 1135039063399170220) (lf 1135039063399170220)) (lf 6862891436130552741904))) (node (node (node (lf 109961364504713) (lf 6346391615862070296604) (lf 109961364504713) (lf 109961364504713)) (node (lf 12685058227) (lf 7748263089678137262088) (lf 12685058227) (lf 12685058227)) (node (lf 1744981) (lf 90170020102166) (lf 1744981) (lf 1744981)) (node (lf 1139548160517701820) (lf 129756465823826) (lf 1139548160517701820) (lf 1139548160517701820))) (node (node (lf 7674638256168252833928) (lf 7600896314765679738910) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 4094124085) (lf 7453367386077380771848) (lf 4094124085) (lf 4094124085)) (node (lf 14564270233) (lf 11945787418) (lf 14564270233) (lf 14564270233)) (lf 3309861)) (node (node (lf 10478164998020239958028) (lf 8043681236124437119030) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 1459212463857246212) (lf 1098955282677186572) (lf 1459212463857246212) (lf 1459212463857246212)) (node (lf 106390194915959185433296928) (lf 9002920925262728740900) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3514795)) (node (node (lf 7315234829) (lf 115457378631706) (lf 7315234829) (lf 7315234829)) (node (lf 100344827939109294114897932) (lf 801718802353176590) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16309182643) (lf 909834883848290372) (lf 16309182643) (lf 16309182643)) (lf 5829873772398985314328))) (node (node (node (lf 9887797121271134789636) (lf 7527046286976412385308) (lf 9887797121271134789636) (lf 9887797121271134789636)) (node (lf 11437512784544570728470) (lf 78074452492296) (lf 11437512784544570728470) (lf 11437512784544570728470)) (node (lf 14564368581) (lf 8707745990788493377558) (lf 14564368581) (lf 14564368581)) (node (lf 3252619) (lf 135255768875116) (lf 3252619) (lf 3252619))) (node (node (lf 14295670941) (lf 8043735266125826129950) (lf 14295670941) (lf 14295670941)) (node (lf 16980091061) (lf 909801898499457032) (lf 16980091061) (lf 16980091061)) (node (lf 138003676356819) (lf 1126008766681628698) (lf 138003676356819) (lf 138003676356819)) (lf 3309875)) (node (node (lf 999887088878010510) (lf 137449759055994) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 117661167575234) (lf 97865930522636) (lf 117661167575234) (lf 117661167575234)) (node (lf 974953) (lf 7305793456577180106802) (lf 974953) (lf 974953)) (lf 3424633)) (node (node (lf 1433647) (lf 11007172644) (lf 1433647) (lf 1433647)) (node (lf 8707854109071898132676) (lf 7748434229762512535566) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1135043461982863572) (lf 137452107808836) (lf 1135043461982863572) (lf 1135043461982863572)) (lf 7526983234382605828120)))) (node (node (node (node (lf 1597587) (lf 9150341748868272947224) (lf 1597587) (lf 1597587)) (node (lf 11879653521) (lf 945864784204152902) (lf 11879653521) (lf 11879653521)) (node (lf 5436465229) (lf 115458251046926) (lf 5436465229) (lf 5436465229)) (node (lf 136905775554777) (lf 9224434995226674561094) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 9961593097067841052678) (lf 8043708243428550230044) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8120639513) (lf 909801896485797896) (lf 8120639513) (lf 8120639513)) (node (lf 122609976631447) (lf 9224317875248083648534) (lf 122609976631447) (lf 122609976631447)) (lf 3408145)) (node (node (lf 819742003801809042) (lf 7896107275837910876200) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1564831) (lf 9224434961141814099976) (lf 1564831) (lf 1564831)) (node (lf 14832853205) (lf 1108019656671526938) (lf 14832853205) (lf 14832853205)) (lf 3162443)) (node (node (lf 11544101029) (lf 909815644810723340) (lf 11544101029) (lf 11544101029)) (node (lf 972891882211803272) (lf 909804097522712588) (lf 972891882211803272) (lf 972891882211803272)) (node (lf 132507057873101) (lf 9076707909254282559538) (lf 132507057873101) (lf 132507057873101)) (lf 878288799225069596))) (node (node (node (lf 13745036271621) (lf 7379517368183718068248) (lf 13745036271621) (lf 13745036271621)) (node (lf 1089973376620322962) (lf 852001) (lf 1089973376620322962) (lf 1089973376620322962)) (node (lf 1522266157846528083) (lf 909809593067192342) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16846250171) (lf 129755928952906) (lf 16846250171) (lf 16846250171))) (node (node (lf 44531361898505) (lf 7379472335485979164702) (lf 44531361898505) (lf 44531361898505)) (node (lf 8254873651) (lf 9076536749378697986056) (lf 8254873651) (lf 8254873651)) (node (lf 8120901719) (lf 891802890870751258) (lf 8120901719) (lf 8120901719)) (lf 3326235)) (node (node (lf 50031738740763) (lf 7896107279136445759534) (lf 50031738740763) (lf 50031738740763)) (node (lf 855787295642878112) (lf 7748308127873434304524) (lf 855787295642878112) (lf 855787295642878112)) (node (lf 1827035) (lf 9076680879959936892964) (lf 1827035) (lf 1827035)) (lf 3342675)) (node (node (lf 12416524425) (lf 1125988427059118094) (lf 12416524425) (lf 12416524425)) (node (lf 8634058124478159274122) (lf 134149814779916) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16175169712) (lf 137450899849266) (lf 16175169712) (lf 16175169712)) (lf 6862900443329807499280))) (node (node (node (lf 9597722763) (lf 7379409283991684235292) (lf 9597722763) (lf 9597722763)) (node (lf 12416622757) (lf 9002641686692668473352) (lf 12416622757) (lf 12416622757)) (node (lf 12544200349672429731908) (lf 7231925400095752077334) (lf 12544200349672429731908) (lf 12544200349672429731908)) (node (lf 16577716415) (lf 137453047332946) (lf 16577716415) (lf 16577716415))) (node (node (lf 12013723795) (lf 8855274911780210950174) (lf 12013723795) (lf 12013723795)) (node (lf 4094074925) (lf 107761266884616) (lf 4094074925) (lf 4094074925)) (node (lf 51133398212635) (lf 909834881834975258) (lf 51133398212635) (lf 51133398212635)) (lf 3195179)) (node (node (lf 121508719730829) (lf 8043681238323460374586) (lf 121508719730829) (lf 121508719730829)) (node (lf 116561655931074) (lf 7748371178268217606156) (lf 116561655931074) (lf 116561655931074)) (node (lf 1826977) (lf 8707809048879858073636) (lf 1826977) (lf 1826977)) (lf 3309933)) (node (node (lf 130304007577765) (lf 1318938) (lf 130304007577765) (lf 130304007577765)) (node (lf 130305886871749) (lf 1098956382188814350) (lf 130305886871749) (lf 130305886871749)) (node (lf 66528305913909) (lf 8707809066472044118084) (lf 66528305913909) (lf 66528305913909)) (lf 6862891440528599253016))) (node (node (node (lf 112711552835723) (lf 7527055294175667142684) (lf 112711552835723) (lf 112711552835723)) (node (lf 16577405111) (lf 6051207670890045292552) (lf 16577405111) (lf 16577405111)) (node (lf 16443416773) (lf 7748524306153106620438) (lf 16443416773) (lf 16443416773)) (node (lf 3318163) (lf 137455329034356) (lf 3318163) (lf 3318163))) (node (node (lf 116560313417874) (lf 9298140884738121613342) (lf 116560313417874) (lf 116560313417874)) (node (lf 1564735) (lf 9076707886164538376200) (lf 1564735) (lf 1564735)) (node (lf 999920078253867210) (lf 1126010965704917018) (lf 999920078253867210) (lf 999920078253867210)) (lf 3359031)) (node (node (lf 1318945) (lf 738678858701897736) (lf 1318945) (lf 1318945)) (node (lf 40136939708425) (lf 7453367388276404027404) (lf 40136939708425) (lf 40136939708425)) (node (lf 7584161865) (lf 8707746006181656166450) (lf 7584161865) (lf 7584161865)) (lf 3187075)) (node (node (lf 12819226767) (lf 882803394304573490) (lf 12819226767) (lf 12819226767)) (node (lf 1695823) (lf 9076599803072016171022) (lf 1695823) (lf 1695823)) (node (lf 1135043461982617780) (lf 111063962566726) (lf 1135043461982617780) (lf 1135043461982617780)) (lf 8043492068447412797464)))) (node (node (node (node (lf 4630585349) (lf 6715398552731947221016) (lf 4630585349) (lf 4630585349)) (node (lf 1378133375436881971) (lf 13288874054) (lf 1378133375436881971) (lf 1378133375436881971)) (node (lf 7583965201) (lf 9530310670) (lf 7583965201) (lf 7583965201)) (node (lf 2056315) (lf 9076897071433748742214) (lf 2056315) (lf 2056315))) (node (node (lf 113809185431691) (lf 9150566931048665137180) (lf 113809185431691) (lf 113809185431691)) (node (lf 16711622839) (lf 9127018504) (lf 16711622839) (lf 16711622839)) (node (lf 135804653068487) (lf 1125982378402840598) (lf 135804653068487) (lf 135804653068487)) (lf 3211543)) (node (node (lf 963870386419851410) (lf 7896161319033439420456) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 499761) (lf 9076897037348888281096) (lf 499761) (lf 499761)) (node (lf 14832804045) (lf 7305712384087305895972) (lf 14832804045) (lf 14832804045)) (lf 3293515)) (node (node (lf 12215238824) (lf 9396297740) (lf 12215238824) (lf 12215238824)) (node (lf 181424653697099) (lf 9224281840953506480140) (lf 181424653697099) (lf 181424653697099)) (node (lf 139104396091597) (lf 115460666966066) (lf 139104396091597) (lf 139104396091597)) (lf 900827138461597726))) (node (node (node (lf 40133852274697) (lf 7822257240352062128152) (lf 40133852274697) (lf 40133852274697)) (node (lf 33538661834789) (lf 16510099574) (lf 33538661834789) (lf 33538661834789)) (node (lf 120410953392339) (lf 1098960780235325462) (lf 120410953392339) (lf 120410953392339)) (node (lf 68727732084845) (lf 135253487173706) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 79724190736521) (lf 8043564129339985739806) (lf 79724190736521) (lf 79724190736521)) (node (lf 138001528610995) (lf 7748434226463977652232) (lf 138001528610995) (lf 138001528610995)) (node (lf 8120901657) (lf 11006148634) (lf 8120901657) (lf 8120901657)) (lf 3490077)) (node (node (lf 1270064576834289691) (lf 8043618184630142189620) (lf 1270064576834289691) (lf 1270064576834289691)) (node (lf 1728707) (lf 738667307118837772) (lf 1728707) (lf 1728707)) (node (lf 14967038111) (lf 891802893152731172) (lf 14967038111) (lf 14967038111)) (lf 3359067)) (node (node (lf 19998818348) (lf 10805755926) (lf 19998818348) (lf 19998818348)) (node (lf 59928551710789) (lf 9224479999337111142412) (lf 59928551710789) (lf 59928551710789)) (node (lf 16846332147) (lf 7748524331441874059332) (lf 16846332147) (lf 16846332147)) (lf 6420241635954756255760))) (node (node (node (lf 1155085) (lf 8043492070646436053020) (lf 1155085) (lf 1155085)) (node (lf 16443154597) (lf 6051171642093026263048) (lf 16443154597) (lf 16443154597)) (node (lf 14564368595) (lf 801723204023762966) (lf 14564368595) (lf 14564368595)) (node (lf 1056893) (lf 1126029657402867816) (lf 1056893) (lf 1056893))) (node (node (lf 12147957907) (lf 7600959365160463040542) (lf 12147957907) (lf 12147957907)) (node (lf 8389107757) (lf 7453376393276635529224) (lf 8389107757) (lf 8389107757)) (node (lf 50033349713947) (lf 1107993268392067098) (lf 50033349713947) (lf 50033349713947)) (lf 3326251)) (node (node (lf 34636696870935) (lf 8855419042361449857082) (lf 34636696870935) (lf 34636696870935)) (node (lf 4899528711) (lf 9076536751577721241612) (lf 4899528711) (lf 4899528711)) (node (lf 1777873) (lf 11006705700) (lf 1777873) (lf 1777873)) (lf 3457393)) (node (node (lf 130303739076749) (lf 801730904430362660) (lf 130303739076749) (lf 130303739076749)) (node (lf 130305886871693) (lf 7305649321597894688782) (lf 130305886871693) (lf 130305886871693)) (node (lf 1675405039931916340) (lf 1062957271447568452) (lf 1675405039931916340) (lf 1675405039931916340)) (lf 8043483061248158040088))) (node (node (node (lf 918820095555379338) (lf 8043591149838238384156) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 135801968418967) (lf 7453160220494521352200) (lf 135801968418967) (lf 135801968418967)) (node (lf 48934106488855) (lf 9224263832052555104278) (lf 48934106488855) (lf 48934106488855)) (lf 3449251)) (node (node (lf 30238650343447) (lf 7896017203845363302440) (lf 30238650343447) (lf 30238650343447)) (node (lf 4228309039) (lf 115457848393736) (lf 4228309039) (lf 4228309039)) (node (lf 1126021967331868874) (lf 129749620686874) (lf 1126021967331868874) (lf 1126021967331868874)) (lf 3408193)) (node (node (lf 270353) (lf 909815644542287880) (lf 270353) (lf 270353)) (node (lf 57729259970569) (lf 9002893890470824935436) (lf 57729259970569) (lf 57729259970569)) (node (lf 66527500509225) (lf 7453376416366379712562) (lf 66527500509225) (lf 66527500509225)) (lf 3309947)) (node (node (lf 3288719377) (lf 1107983375673507890) (lf 3288719377) (lf 3288719377)) (node (lf 12322848423588720590862) (lf 9224254820455253835790) (lf 12322848423588720590862) (lf 12322848423588720590862)) (node (lf 136905775538359) (lf 945864780378947654) (lf 136905775538359) (lf 136905775538359)) (lf 6346436649659320827928)))) (node (node (node (node (lf 1006706695) (lf 7600842268271616311320) (lf 1006706695) (lf 1006706695)) (node (lf 102816619602099) (lf 1062960573539254346) (lf 102816619602099) (lf 102816619602099)) (node (lf 14027448465) (lf 134149948997646) (lf 14027448465) (lf 14027448465)) (node (lf 207815952777274) (lf 115462277578826) (lf 207815952777274) (lf 207815952777274))) (node (node (lf 783713206245908618) (lf 6715371534432717832222) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 12416524441) (lf 6567779555349635563528) (lf 12416524441) (lf 12416524441)) (node (lf 9076798002144061571270) (lf 134150485868566) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3424537)) (node (node (lf 10330573028833030774792) (lf 7527109346167288709164) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 1564849) (lf 7231763265011608305676) (lf 1564849) (lf 1564849)) (node (lf 14832738461) (lf 8707664933691781955620) (lf 14832738461) (lf 14832738461)) (lf 3490125)) (node (node (lf 1491118) (lf 738678859104550926) (lf 1491118) (lf 1491118)) (node (lf 129207314784459) (lf 9076743917160580661260) (lf 129207314784459) (lf 129207314784459)) (node (lf 1135039063399416012) (lf 1098976173398753330) (lf 1135039063399416012) (lf 1135039063399416012)) (lf 6346364587667236257808))) (node (node (node (lf 110511187435657) (lf 9150485864056349065240) (lf 110511187435657) (lf 110511187435657)) (node (lf 101716973740197) (lf 6567671468958578475016) (lf 101716973740197) (lf 101716973740197)) (node (lf 8043744303020015894674) (lf 7305649325995941199894) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 139105067245805) (lf 9224480033421971603530) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 6493974569610265067656) (lf 6863008537417445982238) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 137451705696443) (lf 9002812823478508863496) (lf 137451705696443) (lf 137451705696443)) (node (lf 14564368585) (lf 891810587452260378) (lf 14564368585) (lf 14564368585)) (lf 3178789)) (node (node (lf 10478020867438799962124) (lf 7379535399074901999670) (lf 10478020867438799962124) (lf 10478020867438799962124)) (node (lf 46734412128261) (lf 945832893064888332) (lf 46734412128261) (lf 46734412128261)) (node (lf 778333) (lf 7748542328248197529636) (lf 778333) (lf 778333)) (lf 3408225)) (node (node (lf 3288703013) (lf 107760797122586) (lf 3288703013) (lf 3288703013)) (node (lf 59929625468997) (lf 7748308128972945932302) (lf 59929625468997) (lf 59929625468997)) (node (lf 16577880275) (lf 9002902928456405270596) (lf 16577880275) (lf 16577880275)) (lf 7527055287578597376016))) (node (node (node (lf 24740957888517) (lf 6862945485923151052828) (lf 24740957888517) (lf 24740957888517)) (node (lf 34638307680279) (lf 7453124191697502322696) (lf 34638307680279) (lf 34638307680279)) (node (lf 134704470319301) (lf 7305793441184017317910) (lf 134704470319301) (lf 134704470319301)) (node (lf 3187075) (lf 1108019656671527016) (lf 3187075) (lf 3187075))) (node (node (lf 14295670931) (lf 9150485867354883948574) (lf 14295670931) (lf 14295670931)) (node (lf 12685107357) (lf 9002902895471056437256) (lf 12685107357) (lf 12685107357)) (node (lf 104576584825608357357961242) (lf 108858631045146) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3162419)) (node (node (lf 34636696838159) (lf 9150539933640156676168) (lf 34636696838159) (lf 34636696838159)) (node (lf 12027664488512367419398) (lf 7453286323483111211020) (lf 12027664488512367419398) (lf 12027664488512367419398)) (node (lf 1990891) (lf 134151425392676) (lf 1990891) (lf 1990891)) (lf 3309941)) (node (node (lf 1062946280693858444) (lf 909817293339967524) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130306960629957) (lf 90169483231246) (lf 130306960629957) (lf 130306960629957)) (node (lf 139104933028053) (lf 129755526299716) (lf 139104933028053) (lf 139104933028053)) (lf 6641539518842936737816))) (node (node (node (lf 1171471) (lf 7527109337371195686940) (lf 1171471) (lf 1171471)) (node (lf 9076653869361651925142) (lf 82472499068936) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 65426781003799) (lf 111060741341206) (lf 65426781003799) (lf 65426781003799)) (lf 3178761)) (node (node (lf 47832447049751) (lf 8043600163634562908200) (lf 47832447049751) (lf 47832447049751)) (node (lf 12819325103) (lf 1062924286098735112) (lf 12819325103) (lf 12819325103)) (node (lf 8389369947) (lf 137447141605402) (lf 8389369947) (lf 8389369947)) (lf 3522881)) (node (node (lf 1319057) (lf 10805641224) (lf 1319057) (lf 1319057)) (node (lf 114912455614601) (lf 7748524300655548481548) (lf 114912455614601) (lf 114912455614601)) (node (lf 137454793089226) (lf 108863597101106) (lf 137454793089226) (lf 137454793089226)) (lf 3441021)) (node (node (lf 7583703057) (lf 945863684692525124) (lf 7583703057) (lf 7583703057)) (node (lf 122609439695047) (lf 108861181181966) (lf 122609439695047) (lf 122609439695047)) (node (lf 16577880279) (lf 9076743949046417866822) (lf 16577880279) (lf 16577880279)) (lf 6862945483724127797272))))) (node (node (node (node (node (lf 17314136068) (lf 7895963151853741735960) (lf 17314136068) (lf 17314136068)) (node (lf 11879686313) (lf 1126007669787672644) (lf 11879686313) (lf 11879686313)) (node (lf 8191291231262545068174) (lf 9076707889463073259534) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 113643749955258445950812216) (lf 1107994367903989830) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 25840603750407) (lf 9297996768450533867548) (lf 25840603750407) (lf 25840603750407)) (node (lf 8120639541) (lf 801715503818293256) (lf 8120639541) (lf 8120639541)) (node (lf 135804250415303) (lf 8707809041183276679190) (lf 135804250415303) (lf 135804250415303)) (lf 3211535)) (node (node (lf 118209782161559) (lf 7527172394363048755240) (lf 118209782161559) (lf 118209782161559)) (node (lf 1564855) (lf 129751499767816) (lf 1564855) (lf 1564855)) (node (lf 8389369933) (lf 16375513114) (lf 8389369933) (lf 8389369933)) (lf 3293509)) (node (node (lf 1315079681447600132) (lf 801729253753634828) (lf 1315079681447600132) (lf 1315079681447600132)) (node (lf 7969930299079227113608) (lf 9076689873965052117004) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 68726792233005) (lf 8707773027779420438578) (lf 68726792233005) (lf 68726792233005)) (lf 878288798956634136))) (node (node (node (lf 4764917767) (lf 9297942723055982067736) (lf 4764917767) (lf 4764917767)) (node (lf 1089973376620331187) (lf 14094180434) (lf 1089973376620331187) (lf 1089973376620331187)) (node (lf 14027399313) (lf 738672804676976662) (lf 14027399313) (lf 14027399313)) (node (lf 139105067032763) (lf 1098989367538286666) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 1187857) (lf 8043537107742221467678) (lf 1187857) (lf 1187857)) (node (lf 4228341811) (lf 738665112659066888) (lf 4228341811) (lf 4228341811)) (node (lf 9076798001593970114710) (lf 9224480004834669281302) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3244315)) (node (node (lf 32437673631771) (lf 7527172397661583638574) (lf 32437673631771) (lf 32437673631771)) (node (lf 1515697) (lf 6567716507153875517452) (lf 1515697) (lf 1515697)) (node (lf 6376054815) (lf 7453367401470543560740) (lf 6376054815) (lf 6376054815)) (lf 3227987)) (node (node (lf 12416524453) (lf 88520216346638) (lf 12416524453) (lf 12416524453)) (node (lf 8043708269824413548682) (lf 1125976880844701708) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 13577380161132188794928) (lf 9224434984231558283314) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 7600761199080276983824))) (node (node (node (lf 109962438246537) (lf 6641539521041959993372) (lf 109962438246537) (lf 109962438246537)) (node (lf 134702859460787) (lf 630578721601978376) (lf 134702859460787) (lf 134702859460787)) (node (lf 48933972369477) (lf 9002749780780306956310) (lf 48933972369477) (lf 48933972369477)) (node (lf 1139544861982818492) (lf 9076861049233799479378) (lf 1139544861982818492) (lf 1139544861982818492))) (node (node (lf 1237139) (lf 7822257243650597011486) (lf 1237139) (lf 1237139)) (node (lf 4094124077) (lf 7748515291257270468616) (lf 4094124077) (lf 4094124077)) (node (lf 16711884953) (lf 1107983372787269658) (lf 16711884953) (lf 16711884953)) (lf 3326245)) (node (node (lf 12684861581) (lf 9150485880549023481910) (lf 12684861581) (lf 12684861581)) (node (lf 117111747322053) (lf 6567779557548658819084) (lf 117111747322053) (lf 117111747322053)) (node (lf 1827037) (lf 9076707901557701165092) (lf 1827037) (lf 1827037)) (lf 3539297)) (node (node (lf 59926403915789) (lf 10805379098) (lf 59926403915789) (lf 59926403915789)) (node (lf 114912724082885) (lf 891790796242763790) (lf 114912724082885) (lf 114912724082885)) (node (lf 9224480056519836713138) (lf 8707773037675025088580) (lf 9224480056519836713138) (lf 9224480056519836713138)) (lf 6198808653873847435288))) (node (node (node (lf 86321394720907) (lf 8043555121041219354652) (lf 86321394720907) (lf 86321394720907)) (node (lf 12416639155) (lf 9002650693891923230728) (lf 12416639155) (lf 12416639155)) (node (lf 16443449557) (lf 107762206408726) (lf 16443449557) (lf 16443449557)) (node (lf 3260675) (lf 137454792163436) (lf 3260675) (lf 3260675))) (node (node (lf 98966516727954) (lf 8043744273325080887326) (lf 98966516727954) (lf 98966516727954)) (node (lf 12684992669) (lf 8707773004689676255240) (lf 12684992669) (lf 12684992669)) (node (lf 138003676356811) (lf 1062960569982205978) (lf 138003676356811) (lf 138003676356811)) (lf 3326259)) (node (node (lf 999903581619609750) (lf 725156514947497992) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 117661570228418) (lf 9076599801972504543244) (lf 117661570228418) (lf 117661570228418)) (node (lf 860231) (lf 7453367409167124955186) (lf 860231) (lf 860231)) (lf 3449251)) (node (node (lf 4228243471) (lf 1098968479837356068) (lf 4228243471) (lf 4228243471)) (node (lf 8117504253868195217548) (lf 801718805977251854) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 1135043461982863540) (lf 7748542346939895201862) (lf 1135043461982863540) (lf 1135043461982863540)) (lf 7600770210677578252312)))) (node (node (node (node (lf 13020315786) (lf 6862963498122637312024) (lf 13020315786) (lf 13020315786)) (node (lf 16174686377) (lf 108862456528966) (lf 16174686377) (lf 16174686377)) (node (lf 7583965263) (lf 9076743918260092289038) (lf 7583965263) (lf 7583965263)) (node (lf 1121531563521802424) (lf 134153707094086) (lf 1121531563521802424) (lf 1121531563521802424))) (node (node (lf 9961593105863934074886) (lf 8043735265026314502172) (lf 9961593105863934074886) (lf 9961593105863934074886)) (node (lf 12416639157) (lf 945830694041632776) (lf 12416639157) (lf 12416639157)) (node (lf 135804116164807) (lf 1062931982680129558) (lf 135804116164807) (lf 135804116164807)) (lf 3440913)) (node (node (lf 963857191877664914) (lf 8043681228427855724584) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 516157) (lf 134149546344456) (lf 516157) (lf 516157)) (node (lf 14832853197) (lf 1126034055449444378) (lf 14832853197) (lf 14832853197)) (lf 3195211)) (node (node (lf 12080971941) (lf 945844441829752844) (lf 12080971941) (lf 12080971941)) (node (lf 1663051) (lf 8707773006888699510796) (lf 1663051) (lf 1663051)) (node (lf 132507057873069) (lf 9224281861844227407922) (lf 132507057873069) (lf 132507057873069)) (lf 878304192388087836))) (node (node (node (lf 22541129293829) (lf 7379535382582227583000) (lf 22541129293829) (lf 22541129293829)) (node (lf 1482805) (lf 1319016) (lf 1482805) (lf 1482805)) (node (lf 185823237144659) (lf 945838390623027222) (lf 185823237144659) (lf 185823237144659)) (node (lf 16846119099) (lf 9076861044835752968266) (lf 16846119099) (lf 16846119099))) (node (node (lf 82209907429036952849072140) (lf 7527046288075924013086) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 67623924949019) (lf 7231925392399170682888) (lf 67623924949019) (lf 67623924949019)) (node (lf 5973401625) (lf 909817289648668698) (lf 5973401625) (lf 5973401625)) (lf 3391773)) (node (node (lf 1270046982769180699) (lf 8043681231726390607918) (lf 1270046982769180699) (lf 1270046982769180699)) (node (lf 1614019) (lf 675616916899020812) (lf 1614019) (lf 1614019)) (node (lf 14967070879) (lf 9224254832549881741348) (lf 14967070879) (lf 14967070879)) (lf 3391829)) (node (node (lf 828759099802157192) (lf 801729254424723478) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 1679437) (lf 135249326424076) (lf 1679437) (lf 1679437)) (node (lf 16174940336) (lf 9224471013028577312818) (lf 16174940336) (lf 16174940336)) (lf 7379409277394614468624))) (node (node (node (lf 13624254603) (lf 7526983236581629083676) (lf 13624254603) (lf 13624254603)) (node (lf 134702591025317) (lf 9076428662987640897544) (lf 134702591025317) (lf 134702591025317)) (node (lf 12544308438262509879364) (lf 7305712376390724501526) (lf 12544308438262509879364) (lf 12544308438262509879364)) (node (lf 16779231454) (lf 9224480037820018114642) (lf 16779231454) (lf 16779231454))) (node (node (lf 14161207443) (lf 9150422816960100646942) (lf 14161207443) (lf 14161207443)) (node (lf 4094074909) (lf 9002893888271801679880) (lf 4094074909) (lf 4094074909)) (node (lf 52232909905947) (lf 945863679390810138) (lf 52232909905947) (lf 52232909905947)) (lf 3244331)) (node (node (lf 990895282853224588) (lf 9150485882748046737466) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 116561924366530) (lf 738667311682322444) (lf 116561924366530) (lf 116561924366530)) (node (lf 1810649) (lf 115459727441956) (lf 1810649) (lf 1810649)) (lf 3342701)) (node (node (lf 130304007577741) (lf 1056794) (lf 130304007577741) (lf 130304007577741)) (node (lf 112713566560397) (lf 1107963581577773070) (lf 112713566560397) (lf 112713566560397)) (node (lf 68727329169461) (lf 115461874925636) (lf 68727329169461) (lf 68727329169461)) (lf 7379400274593406222360))) (node (node (node (lf 95118293082253) (lf 7600842270470639566876) (lf 95118293082253) (lf 95118293082253)) (node (lf 12819292339) (lf 6567716504954852261896) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406084) (lf 8707754997987748134934) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 3326211) (lf 137455463252086) (lf 3326211) (lf 3326211))) (node (node (lf 116560313417880) (lf 6715425583125804515368) (lf 116560313417880) (lf 116560313417880)) (node (lf 4228341815) (lf 9224281838754483224584) (lf 4228341815) (lf 4228341815)) (node (lf 1126021967399051474) (lf 115455700910106) (lf 1126021967399051474) (lf 1126021967399051474)) (lf 3506487)) (node (node (lf 270367) (lf 801729253485199368) (lf 270367) (lf 270367)) (node (lf 57729259986953) (lf 7748515293456293724172) (lf 57729259986953) (lf 57729259986953)) (node (lf 7584161833) (lf 107764085456946) (lf 7584161833) (lf 7584161833)) (lf 3219847)) (node (node (lf 104465417232526) (lf 891810593559330866) (lf 104465417232526) (lf 104465417232526)) (node (lf 52232104534087) (lf 7305793436785970806798) (lf 52232104534087) (lf 52232104534087)) (node (lf 2023543) (lf 9002920943954426413126) (lf 2023543) (lf 2023543)) (lf 8855148807692109463576)))) (node (node (node (node (lf 2483134469) (lf 6862972505321892069400) (lf 2483134469) (lf 2483134469)) (node (lf 168228903354419) (lf 1107994370789785670) (lf 168228903354419) (lf 168228903354419)) (node (lf 14027448525) (lf 1098956382189453326) (lf 14027448525) (lf 14027448525)) (node (lf 68727731871803) (lf 9224471024023693590598) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 96217938911371) (lf 9298140883638609985564) (lf 96217938911371) (lf 96217938911371)) (node (lf 12416622761) (lf 1098953083653931016) (lf 12416622761) (lf 12416622761)) (node (lf 122609976533143) (lf 129752439291926) (lf 122609976533143) (lf 122609976533143)) (lf 3227927)) (node (node (lf 1253401) (lf 8043744278822639026216) (lf 1253401) (lf 1253401)) (node (lf 96718788214909369626001440) (lf 9224470989938833129480) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 16980353237) (lf 7453286336677250744356) (lf 16980353237) (lf 16980353237)) (lf 3342667)) (node (node (lf 12215238824) (lf 1098966829160628236) (lf 12215238824) (lf 12215238824)) (node (lf 181425459003467) (lf 945832894541742092) (lf 181425459003467) (lf 181425459003467)) (node (lf 139104396091565) (lf 9224317890641246437426) (lf 139104396091565) (lf 139104396091565)) (lf 900827139535339566))) (node (node (node (lf 79791760533807327459983364) (lf 7896044216647034552344) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 64324987412517) (lf 5239505895649074839560) (lf 64324987412517) (lf 64324987412517)) (node (lf 133605092909203) (lf 1125982378402201622) (lf 133605092909203) (lf 133605092909203)) (node (lf 114852675792889672658288700) (lf 137452510462026) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 114910844559503) (lf 6862999530218191224862) (lf 114910844559503) (lf 114910844559503)) (node (lf 104466222637234) (lf 801715507442368520) (lf 104466222637234) (lf 104466222637234)) (node (lf 14564384981) (lf 1098968476816801818) (lf 14564384981) (lf 14564384981)) (lf 3522845)) (node (node (lf 1286173) (lf 7822320306140008218676) (lf 1286173) (lf 1286173)) (node (lf 1613893) (lf 801717702841548812) (lf 1613893) (lf 1613893)) (node (lf 1827023) (lf 8707755005684329529380) (lf 1827023) (lf 1827023)) (lf 3391835)) (node (node (lf 19998916652) (lf 90170758299674) (lf 19998916652) (lf 19998916652)) (node (lf 42336231399437) (lf 6567716508253387145230) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443662547) (lf 891820485338775620) (lf 16443662547) (lf 16443662547)) (lf 7600833256674315042832))) (node (node (node (lf 24740957921293) (lf 8855148809891132719132) (lf 24740957921293) (lf 24740957921293)) (node (lf 9002857885867424759972) (lf 6567680476157833232392) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 121510330785989) (lf 8707664925995200561174) (lf 121510330785989) (lf 121510330785989)) (node (lf 1056889) (lf 16375513192) (lf 1056889) (lf 1056889))) (node (node (lf 14295441555) (lf 7822320294045380313118) (lf 14295441555) (lf 14295441555)) (node (lf 8389107741) (lf 7748524298456525225992) (lf 8389107741) (lf 8389107741)) (node (lf 67626072694811) (lf 1126007667169984538) (lf 67626072694811) (lf 67626072694811)) (lf 3457325)) (node (node (lf 52228882915351) (lf 9150566947541339553850) (lf 52228882915351) (lf 52228882915351)) (node (lf 5839118407) (lf 9224110704167666089996) (lf 5839118407) (lf 5839118407)) (node (lf 1777825) (lf 1107975676206317604) (lf 1777825) (lf 1777825)) (lf 3482023)) (node (node (lf 130304812884109) (lf 882795697723179044) (lf 130304812884109) (lf 130304812884109)) (node (lf 130306155323589) (lf 7453223274187839537166) (lf 130306155323589) (lf 130306155323589)) (node (lf 1675407238955171892) (lf 13154189380) (lf 1675407238955171892) (lf 1675407238955171892)) (lf 6198817661073102192664))) (node (node (node (lf 918828891648401546) (lf 6863008536317934354460) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12819292311) (lf 7748308125674411048968) (lf 12819292311) (lf 12819292311)) (node (lf 52232641470487) (lf 7748542320551616135190) (lf 52232641470487) (lf 52232641470487)) (lf 3482023)) (node (node (lf 47830836387863) (lf 7379517376979811090472) (lf 47830836387863) (lf 47830836387863)) (node (lf 4228309023) (lf 9002956938666584981512) (lf 4228309023) (lf 4228309023)) (node (lf 1810525) (lf 851994) (lf 1810525) (lf 1810525)) (lf 3440961)) (node (node (lf 1319071) (lf 945844441561317384) (lf 1319071) (lf 1319071)) (node (lf 114912455614661) (lf 9076680866765797359628) (lf 114912455614661) (lf 114912455614661)) (node (lf 16846266603) (lf 7748524321546269409330) (lf 16846266603) (lf 16846266603)) (lf 3342715)) (node (node (lf 7583703087) (lf 1125997774183022642) (lf 7583703087) (lf 7583703087)) (node (lf 114912858300615) (lf 7748524301755060109326) (lf 114912858300615) (lf 114912858300615)) (node (lf 16712130775) (lf 8707809067571555745862) (lf 16712130775) (lf 16712130775)) (lf 6420223625954293252120)))) (node (node (node (node (lf 1543577607) (lf 7822203197156533583896) (lf 1543577607) (lf 1543577607)) (node (lf 133602945179827) (lf 13557309514) (lf 133602945179827) (lf 133602945179827)) (node (lf 14027432137) (lf 135249460641806) (lf 14027432137) (lf 14027432137)) (node (lf 16980599027) (lf 9002956974950468698186) (lf 16980599027) (lf 16980599027))) (node (node (lf 927828394321764490) (lf 6862945487022662680606) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 16711622825) (lf 7231862342004387381256) (lf 16711622825) (lf 16711622825)) (node (lf 8191327264458147414166) (lf 135249997512726) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3473689)) (node (node (lf 10268893321) (lf 7896044227642150830124) (lf 10268893321) (lf 10268893321)) (node (lf 1564833) (lf 7305550241306580729868) (lf 1564833) (lf 1564833)) (node (lf 16980353181) (lf 97867541135396) (lf 16980353181) (lf 16980353181)) (lf 3359055)) (node (node (lf 1384489) (lf 801729253887852558) (lf 1384489) (lf 1384489)) (node (lf 120410282221707) (lf 1062926485121990668) (lf 120410282221707) (lf 120410282221707)) (node (lf 1135039063399415980) (lf 1125997771565629490) (lf 1135039063399415980) (lf 1135039063399415980)) (lf 7526956208386795044880))) (node (node (node (lf 110512261177481) (lf 9298059816646293913624) (lf 110512261177481) (lf 110512261177481)) (node (lf 12416622771) (lf 7231754255613330292744) (lf 12416622771) (lf 12416622771)) (node (lf 8929188018558074372242) (lf 7453223278585886048278) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 139105067245789) (lf 1062964968028962898) (lf 139105067245789) (lf 139105067245789))) (node (node (lf 7674566190327676371080) (lf 8043600158137004769310) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 137451571470514) (lf 9076599799773481287688) (lf 137451571470514) (lf 137451571470514)) (node (lf 16711885013) (lf 945853783786012698) (lf 16711885013) (lf 16711885013)) (lf 3195173)) (node (node (lf 10478164982626875817996) (lf 8043618185729653817398) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 1459212463857270853) (lf 76972793479180) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 761937) (lf 909817291662245924) (lf 761937) (lf 761937)) (lf 3440993)) (node (node (lf 4094009381) (lf 108862456250394) (lf 4094009381) (lf 4094009381)) (node (lf 59928551661581) (lf 82472901722126) (lf 59928551661581) (lf 59928551661581)) (node (lf 16577880243) (lf 9076689904751377694788) (lf 16577880243) (lf 16577880243)) (lf 8043618164838932889616))) (node (node (node (lf 42334217805837) (lf 7379454319987958022172) (lf 42334217805837) (lf 42334217805837)) (node (lf 65424633258007) (lf 7748272096877392019464) (lf 65424633258007) (lf 65424633258007)) (node (lf 14295916741) (lf 7453367393773962166294) (lf 14295916741) (lf 14295916741)) (node (lf 3195139) (lf 1126034055449444456) (lf 3195139) (lf 3195139))) (node (node (lf 12147990681) (lf 9298059819944828796958) (lf 12147990681) (lf 12147990681)) (node (lf 16980091067) (lf 9076689871766028861448) (lf 16980091067) (lf 16980091067)) (node (lf 121510733439179) (lf 1062958370958917658) (lf 121510733439179) (lf 121510733439179)) (lf 3195187)) (node (node (lf 52228882882575) (lf 9150548940839411433544) (lf 52228882882575) (lf 52228882882575)) (node (lf 118211393167559) (lf 7748434228663000907788) (lf 118211393167559) (lf 118211393167559)) (node (lf 1925315) (lf 135250937036836) (lf 1925315) (lf 1925315)) (lf 3342709)) (node (node (lf 1062952877965025420) (lf 945846092506480676) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 121509793800333) (lf 9002749776382260445198) (lf 121509793800333) (lf 121509793800333)) (node (lf 139104933028021) (lf 9224434994127162933316) (lf 139104933028021) (lf 139104933028021)) (lf 6715326495137909162008))) (node (node (node (lf 43431850270727) (lf 7822257242551085383708) (lf 43431850270727) (lf 43431850270727)) (node (lf 1515577) (lf 9002686722688942260232) (lf 1515577) (lf 1515577)) (node (lf 65427317907479) (lf 9002920917566147346454) (lf 65427317907479) (lf 65427317907479)) (lf 3211529)) (node (node (lf 47832446984199) (lf 9150404808059149271080) (lf 47832446984199) (lf 47832446984199)) (node (lf 12819325087) (lf 9127657480) (lf 12819325087) (lf 12819325087)) (node (lf 6241869853) (lf 15838576666) (lf 6241869853) (lf 6241869853)) (lf 3547567)) (node (node (lf 1351717) (lf 725157614727577612) (lf 1351717) (lf 1351717)) (node (lf 119310502125705) (lf 891789699013197836) (lf 119310502125705) (lf 119310502125705)) (node (lf 1941613) (lf 9002902918560800620594) (lf 1941613) (lf 1941613)) (lf 3473789)) (node (node (lf 11879702701) (lf 107762944901188) (lf 11879702701) (lf 11879702701)) (node (lf 113813078204559) (lf 9002902898769591320590) (lf 113813078204559) (lf 113813078204559)) (node (lf 16577650871) (lf 9224317901636362715206) (lf 16577650871) (lf 16577650871)) (lf 7379454317788934766616))))) (node (node (node (node (node (lf 1204363) (lf 8043537104443686584344) (lf 1204363) (lf 1204363)) (node (lf 11879686289) (lf 909835981346619425) (lf 11879686289) (lf 11879686289)) (node (lf 999913480378728590) (lf 945833994053369870) (lf 999913480378728590) (lf 999913480378728590)) (node (lf 113643749955258445145505848) (lf 1126008766681907270) (lf 113643749955258445145505848) (lf 113643749955258445145505848))) (node (node (lf 43432789794823) (lf 8043681221830785957916) (lf 43432789794823) (lf 43432789794823)) (node (lf 3825541145) (lf 882780298318921736) (lf 3825541145) (lf 3825541145)) (node (lf 122609976631495) (lf 115458787917846) (lf 122609976631495) (lf 122609976631495)) (lf 3244303)) (node (node (lf 118208171532435) (lf 7600959370658021179432) (lf 118208171532435) (lf 118208171532435)) (node (lf 12819226783) (lf 9003074032256896827400) (lf 12819226783) (lf 12819226783)) (node (lf 6241755165) (lf 16509747226) (lf 6241755165) (lf 6241755165)) (lf 3342661)) (node (node (lf 99517413531813) (lf 882794047046451212) (lf 99517413531813) (lf 99517413531813)) (node (lf 972888033719779464) (lf 9224263826554996965388) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 1639371844329504812) (lf 111062620389426) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 878294296514854936))) (node (node (node (lf 1122313) (lf 7379508360984463310872) (lf 1122313) (lf 1122313)) (node (lf 1089971177462849682) (lf 1108000967859552338) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1728595) (lf 801723200399687702) (lf 1728595) (lf 1728595)) (node (lf 16846315739) (lf 1107996566927245386) (lf 16846315739) (lf 16846315739))) (node (node (lf 9346855575561) (lf 9150341752166807830558) (lf 9346855575561) (lf 9346855575561)) (node (lf 4228341787) (lf 8707601867903835865096) (lf 4228341787) (lf 4228341787)) (node (lf 1777753) (lf 801730896981164058) (lf 1777753) (lf 1777753)) (lf 3277083)) (node (node (lf 50029859676187) (lf 7600959373956556062766) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515681) (lf 7305586270103599759372) (lf 1515681) (lf 1515681)) (node (lf 14967070935) (lf 7748515306650433257508) (lf 14967070935) (lf 14967070935)) (lf 3277139)) (node (node (lf 11342749833) (lf 1062938032275816462) (lf 11342749833) (lf 11342749833)) (node (lf 8634004080183119200394) (lf 129751768203276) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13577380161131920359472) (lf 134152364916786) (lf 13577380161131920359472) (lf 13577380161131920359472)) (lf 8043483056850111528976))) (node (node (node (lf 109962438312073) (lf 6715326497336932417564) (lf 109962438312073) (lf 109962438312073)) (node (lf 12148170917) (lf 8707493781512778776584) (lf 12148170917) (lf 12148170917)) (node (lf 64327135158341) (lf 9076536757075279380502) (lf 64327135158341) (lf 64327135158341)) (node (lf 16846348511) (lf 134154512400466) (lf 16846348511) (lf 16846348511))) (node (node (lf 1466515) (lf 7896044219945569435678) (lf 1466515) (lf 1466515)) (node (lf 4094124061) (lf 882780300735184904) (lf 4094124061) (lf 4094124061)) (node (lf 1794139) (lf 1125997771565187098) (lf 1794139) (lf 1794139)) (lf 3457321)) (node (node (lf 14832345229) (lf 7822320309438543102010) (lf 14832345229) (lf 14832345229)) (node (lf 954875284611965122) (lf 7231862344203410636812) (lf 954875284611965122) (lf 954875284611965122)) (node (lf 1827033) (lf 9224281854147646013476) (lf 1827033) (lf 1827033)) (lf 3178861)) (node (node (lf 90673421238059478307602444) (lf 129753177489434) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 114912724082829) (lf 78072305106958) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007157) (lf 111063828348996) (lf 2007157) (lf 2007157)) (lf 6346382606463792283672))) (node (node (node (lf 95118293049483) (lf 9297933718055750565916) (lf 95118293049483) (lf 95118293049483)) (node (lf 135802102669491) (lf 9076437670186895654920) (lf 135802102669491) (lf 135802102669491)) (node (lf 134705007206597) (lf 9076680872263355498518) (lf 134705007206597) (lf 134705007206597)) (node (lf 3285391) (lf 9224480052113669275756) (lf 3285391) (lf 3285391))) (node (node (lf 116558702772370) (lf 8855419026968287068190) (lf 116558702772370) (lf 116558702772370)) (node (lf 16980091053) (lf 111059801817096) (lf 16980091053) (lf 16980091053)) (node (lf 138003407855819) (lf 13556596762) (lf 138003407855819) (lf 138003407855819)) (lf 3391797)) (node (node (lf 999903581619609742) (lf 725157614459142152) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 1646665) (lf 9224173754562449391628) (lf 1646665) (lf 1646665)) (node (lf 974919) (lf 7748515314347014651954) (lf 974919) (lf 974919)) (lf 3506553)) (node (node (lf 1360121175547961358) (lf 1107975679092113444) (lf 1360121175547961358) (lf 1360121175547961358)) (node (lf 8707854109071898132620) (lf 8707664921597154050062) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 1117027414004367540) (lf 909835983359918150) (lf 1117027414004367540) (lf 1117027414004367540)) (lf 7822131139562495524888)))) (node (node (node (node (lf 872488965) (lf 7527046284777389129752) (lf 872488965) (lf 872488965)) (node (lf 1466419) (lf 1062958374515998790) (lf 1466419) (lf 1466419)) (node (lf 5436448841) (lf 9224317870850037137422) (lf 5436448841) (lf 5436448841)) (node (lf 136905708208312) (lf 135253218738246) (lf 136905708208312) (lf 136905708208312))) (node (node (lf 9961593105864873598982) (lf 8043744272225569259548) (lf 9961593105864873598982) (lf 9961593105864873598982)) (node (lf 12416639145) (lf 74773770223624) (lf 12416639145) (lf 12416639145)) (node (lf 118211661586583) (lf 10067181590) (lf 118211661586583) (lf 118211661586583)) (lf 3457297)) (node (node (lf 963870386017198226) (lf 9150485872852442087464) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 516145) (lf 135249057988616) (lf 516145) (lf 516145)) (node (lf 16980353243) (lf 1126035154961088538) (lf 16980353243) (lf 16980353243)) (lf 3244363)) (node (node (lf 12081004709) (lf 88520082128908) (lf 12081004709) (lf 12081004709)) (node (lf 50033081294923) (lf 111060070252556) (lf 50033081294923) (lf 50033081294923)) (node (lf 139104127639725) (lf 945853785262669874) (lf 139104127639725) (lf 139104127639725)) (lf 981891931620196380))) (node (node (node (lf 40133315338245) (lf 7527109335172172431384) (lf 40133315338245) (lf 40133315338245)) (node (lf 31339638579237) (lf 1056872) (lf 31339638579237) (lf 31339638579237)) (node (lf 185823505580115) (lf 82470351618070) (lf 185823505580115) (lf 185823505580115)) (node (lf 9298289549712696230074) (lf 9224434997425697816650) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 82209907429036952849072136) (lf 8043555122140730982430) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 8254873627) (lf 7305712368694143107080) (lf 8254873627) (lf 8254873627)) (node (lf 8120901717) (lf 945846087204503578) (lf 8120901717) (lf 8120901717)) (lf 3440925)) (node (node (lf 1270064574955225115) (lf 9150485876150976970798) (lf 1270064574955225115) (lf 1270064574955225115)) (node (lf 1630403) (lf 82472767504396) (lf 1630403) (lf 1630403)) (node (lf 14967038159) (lf 7453376408669798318116) (lf 14967038159) (lf 14967038159)) (lf 3424597)) (node (node (lf 163831125229612) (lf 882794047717539862) (lf 163831125229612) (lf 163831125229612)) (node (lf 44535388921925) (lf 137448349712396) (lf 44535388921925) (lf 44535388921925)) (node (lf 132506990543024) (lf 9224480020227832070194) (lf 132506990543024) (lf 132506990543024)) (lf 7526983229984559317008))) (node (node (node (lf 13624270987) (lf 7600770212876601507868) (lf 13624270987) (lf 13624270987)) (node (lf 12685058213) (lf 9224002615577585745928) (lf 12685058213) (lf 12685058213)) (node (lf 12544308438262711230532) (lf 7453286328980669349910) (lf 12544308438262711230532) (lf 12544308438262711230532)) (node (lf 16779034814) (lf 15838576744) (lf 16779034814) (lf 16779034814))) (node (node (lf 14161436819) (lf 9297996769550045495326) (lf 14161436819) (lf 14161436819)) (node (lf 8389107765) (lf 9076680864566774104072) (lf 8389107765) (lf 8389107765)) (node (lf 52232909840411) (lf 107759119400986) (lf 52232909840411) (lf 52232909840411)) (lf 3260715)) (node (node (lf 1302559) (lf 8043699252721969889338) (lf 1302559) (lf 1302559)) (node (lf 1630279) (lf 8707601870102859120652) (lf 1630279) (lf 1630279)) (node (lf 1810641) (lf 9076743930354720194596) (lf 1810641) (lf 1810641)) (lf 3285391)) (node (node (lf 103915460010125) (lf 134151224066074) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306960629963) (lf 6567779558648170446862) (lf 130306960629963) (lf 130306960629963)) (node (lf 1675407239156768852) (lf 9076743947946906239044) (lf 1675407239156768852) (lf 1675407239156768852)) (lf 7526974227183351070744))) (node (node (node (lf 112711552966797) (lf 8043564128240474112028) (lf 112711552966797) (lf 112711552966797)) (node (lf 12282388631) (lf 7231799291609604079624) (lf 12282388631) (lf 12282388631)) (node (lf 1761367) (lf 108861718052886) (lf 1761367) (lf 1761367)) (node (lf 3350935) (lf 9224480056511715786868) (lf 3350935) (lf 3350935))) (node (node (lf 1237015) (lf 7379508369780556333096) (lf 1237015) (lf 1237015)) (node (lf 4228341807) (lf 945830695518486536) (lf 4228341807) (lf 4228341807)) (node (lf 1126021967399051466) (lf 14093533210) (lf 1126021967399051466) (lf 1126021967399051466)) (lf 3350935)) (node (node (lf 270365) (lf 882794046778015752) (lf 270365) (lf 270365)) (node (lf 44535120437257) (lf 882782499758440460) (lf 44535120437257) (lf 44535120437257)) (node (lf 7047028777) (lf 9076680887656518287410) (lf 7047028777) (lf 7047028777)) (lf 3244411)) (node (node (lf 1450033) (lf 945853789087875122) (lf 1450033) (lf 1450033)) (node (lf 43435743043599) (lf 882783599270068238) (lf 43435743043599) (lf 43435743043599)) (node (lf 7986667575) (lf 9076707920249398837318) (lf 7986667575) (lf 7986667575)) (lf 9150296712871999160344)))) (node (node (node (node (lf 4630618117) (lf 7379481339386699038744) (lf 4630618117) (lf 4630618117)) (node (lf 168229171789875) (lf 945866983227408458) (lf 168229171789875) (lf 168229171789875)) (node (lf 14027448521) (lf 1125977980356329486) (lf 14027448521) (lf 14027448521)) (node (lf 207816020156474) (lf 945866979402203210) (lf 207816020156474) (lf 207816020156474))) (node (node (lf 113810124955787) (lf 6346436652957855711262) (lf 113810124955787) (lf 113810124955787)) (node (lf 12416622745) (lf 1107960283042889736) (lf 12416622745) (lf 12416622745)) (node (lf 135804653068439) (lf 9076861016248450646038) (lf 135804653068439) (lf 135804653068439)) (lf 3277079)) (node (node (lf 10330573028833030774806) (lf 9150548923247225389096) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 1564861) (lf 9224479997138087886856) (lf 1564861) (lf 1564861)) (node (lf 14832803997) (lf 7748434241857140441124) (lf 14832803997) (lf 14832803997)) (lf 3391821)) (node (node (lf 1425576) (lf 1125988426924900364) (lf 1425576) (lf 1425576)) (node (lf 181425459019851) (lf 8707809035685718540300) (lf 181425459019851) (lf 181425459019851)) (node (lf 132507057627309) (lf 1062947375842918450) (lf 132507057627309) (lf 132507057627309)) (lf 981891933633462330))) (node (node (node (lf 79791760605864921497911300) (lf 8043618169236979400728) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 11363464596172608782372) (lf 630578716367486984) (lf 11363464596172608782372) (lf 11363464596172608782372)) (node (lf 133605361344659) (lf 6567779563046216957974) (lf 133605361344659) (lf 133605361344659)) (node (lf 114852675792889672121417788) (lf 9076897073632771997770) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 97316510998665) (lf 7379508364282998194206) (lf 97316510998665) (lf 97316510998665)) (node (lf 1126004373065261234) (lf 8707664918298619166728) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384969) (lf 1125990074983677978) (lf 14564384969) (lf 14564384969)) (lf 3359007)) (node (node (lf 33537051025421) (lf 7896107282434980642868) (lf 33537051025421) (lf 33537051025421)) (node (lf 46734412161093) (lf 882782497342177292) (lf 46734412161093) (lf 46734412161093)) (node (lf 14966972575) (lf 108862657576996) (lf 14966972575) (lf 14966972575)) (lf 3318163)) (node (node (lf 19998916654) (lf 97867339808794) (lf 19998916654) (lf 19998916654)) (node (lf 59928551710733) (lf 7231799294908138962958) (lf 59928551710733) (lf 59928551710733)) (node (lf 16443662515) (lf 8707755023276515573828) (lf 16443662515) (lf 16443662515)) (lf 8855211853688846254096))) (node (node (node (lf 42333143965709) (lf 9150296715071022415900) (lf 42333143965709) (lf 42333143965709)) (node (lf 1499191) (lf 7231763262812585050120) (lf 1499191) (lf 1499191)) (node (lf 134705007206611) (lf 97866601611286) (lf 134705007206611) (lf 134705007206611)) (node (lf 1056881) (lf 16509747304) (lf 1056881) (lf 1056881))) (node (node (lf 12147990675) (lf 7896107270340352737310) (lf 12147990675) (lf 12147990675)) (node (lf 12685107381) (lf 891787499989942280) (lf 12685107381) (lf 12685107381)) (node (lf 67626072629275) (lf 909835981346619418) (lf 67626072629275) (lf 67626072629275)) (lf 3506477)) (node (node (lf 34636696870927) (lf 9298140900131284402234) (lf 34636696870927) (lf 34636696870927)) (node (lf 47834057990151) (lf 7231925394598193938444) (lf 47834057990151) (lf 47834057990151)) (node (lf 1712289) (lf 1125990074984235044) (lf 1712289) (lf 1712289)) (lf 3506545)) (node (node (lf 846773498580074636) (lf 891802896977936420) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 114912724033677) (lf 7748371179367729233934) (lf 114912724033677) (lf 114912724033677)) (node (lf 139104664576213) (lf 1107993268392362052) (lf 139104664576213) (lf 139104664576213)) (lf 6346391613663047041048))) (node (node (node (lf 918828892453707914) (lf 8043600157037493141532) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 16577454263) (lf 675614717875765256) (lf 16577454263) (lf 16577454263)) (node (lf 65426781003847) (lf 909809595080851478) (lf 65426781003847) (lf 65426781003847)) (lf 3514795)) (node (node (lf 30238650327047) (lf 7600878305864728363048) (lf 30238650327047) (lf 30238650327047)) (node (lf 4228243487) (lf 9076743914961557405704) (lf 4228243487) (lf 4228243487)) (node (lf 6241869909) (lf 134148204068890) (lf 6241869909) (lf 6241869909)) (lf 3473729)) (node (node (lf 1319069) (lf 88519813693448) (lf 1319069) (lf 1319069)) (node (lf 119310502125765) (lf 9224254819355742208012) (lf 119310502125765) (lf 119310502125765)) (node (lf 15906726091) (lf 891810589734125618) (lf 15906726091) (lf 15906726091)) (lf 3391869)) (node (node (lf 3288702993) (lf 891820487016497220) (lf 3288702993) (lf 3288702993)) (node (lf 114912858300559) (lf 891790798524825614) (lf 114912858300559) (lf 114912858300559)) (node (lf 16712130743) (lf 115462009143366) (lf 16712130743) (lf 16712130743)) (lf 6641584554839210524696)))) (node (node (node (node (lf 4764803079) (lf 7895990173451506008088) (lf 4764803079) (lf 4764803079)) (node (lf 133603213615283) (lf 1126010968322555978) (lf 133603213615283) (lf 133603213615283)) (node (lf 16174948557) (lf 137448483930126) (lf 16174948557) (lf 16174948557)) (node (lf 16980599019) (lf 9224317903835385970762) (lf 16980599019) (lf 16980599019))) (node (node (lf 927837190414786698) (lf 7379454321087469649950) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 16711622809) (lf 7305649318299359805448) (lf 16711622809) (lf 16711622809)) (node (lf 9076798002144061571222) (lf 137449020801046) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3490073)) (node (node (lf 14563877015) (lf 8043618180232095678508) (lf 14563877015) (lf 14563877015)) (node (lf 1548473) (lf 7748272099076415275020) (lf 1548473) (lf 1548473)) (node (lf 6376087639) (lf 9076599815166644076580) (lf 6376087639) (lf 6376087639)) (lf 3457359)) (node (node (lf 57727112224777) (lf 891801246435426318) (lf 57727112224777) (lf 57727112224777)) (node (lf 129207314800843) (lf 9396092940) (lf 129207314800843) (lf 129207314800843)) (node (lf 1080994218401956012) (lf 129754318340146) (lf 1080994218401956012) (lf 1080994218401956012)) (lf 5829873768000938803216))) (node (node (node (lf 110512261243017) (lf 8043708241229526974488) (lf 110512261243017) (lf 110512261243017)) (node (lf 134702591025331) (lf 7305541231908302716936) (lf 134702591025331) (lf 134702591025331)) (node (lf 8929206032956583854226) (lf 7748371183765775745046) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 1139548161054703804) (lf 14093713490) (lf 1139548161054703804) (lf 1139548161054703804))) (node (node (lf 7674638256168252850316) (lf 7379535385880762466334) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 137451705688242) (lf 9224173752363426136072) (lf 137451705688242) (lf 137451705688242)) (node (lf 14564368537) (lf 97863514603546) (lf 14564368537) (lf 14564368537)) (lf 3227941)) (node (node (lf 10478164998020239958042) (lf 7822320307239519846454) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 1459208065542299652) (lf 1062926485121351692) (lf 1459208065542299652) (lf 1459208065542299652)) (node (lf 1056861) (lf 8707773020082839044132) (lf 1056861) (lf 1056861)) (lf 3473761)) (node (node (lf 3020201997) (lf 111061479538714) (lf 3020201997) (lf 3020201997)) (node (lf 100344237589254090412032012) (lf 9076473702282449567758) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846315731) (lf 9224263857341322543172) (lf 16846315731) (lf 16846315731)) (lf 7600959357463881646096))) (node (node (node (lf 9887797112474236461060) (lf 8043537106642709839900) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 65425170161687) (lf 639585920856735752) (lf 65425170161687) (lf 65425170161687)) (node (lf 16443416787) (lf 7748515298953851863062) (lf 16443416787) (lf 16443416787)) (node (lf 3219847) (lf 1126035154961088616) (lf 3219847) (lf 3219847))) (node (node (lf 14295474329) (lf 7600977379558972555294) (lf 14295474329) (lf 14295474329)) (node (lf 12685058221) (lf 9224263824355973709832) (lf 12685058221) (lf 12685058221)) (node (lf 138003542139091) (lf 13288128538) (lf 138003542139091) (lf 138003542139091)) (lf 3227955)) (node (node (lf 86441664369572614550765582) (lf 88520082333708) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 963883583378350274) (lf 801717706465624076) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 1990851) (lf 137449960325156) (lf 1990851) (lf 1990851)) (lf 3252619)) (node (node (lf 1062952877763625100) (lf 90170758856740) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 130305886822541) (lf 7231925395697705566222) (lf 130305886822541) (lf 130305886822541)) (node (lf 136905641074869) (lf 134153572876356) (lf 136905641074869) (lf 136905641074869)) (lf 6862900447727854010392))) (node (node (node (lf 25840603766799) (lf 8043618171436002656284) (lf 25840603766799) (lf 25840603766799)) (node (lf 3825655861) (lf 9076473698983914684424) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748167) (lf 9076707893861119770646) (lf 119311441748167) (lf 119311441748167)) (lf 3178765)) (node (node (lf 10256632915856673923078) (lf 7379535391378320605224) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 1564859) (lf 1098953083654569992) (lf 1564859) (lf 1564859)) (node (lf 6241820749) (lf 1099008059235991578) (lf 6241820749) (lf 6241820749)) (lf 3178821)) (node (node (lf 1315079681447624741) (lf 88520081489932) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 114912455598217) (lf 8707754992490189996044) (lf 114912455598217) (lf 114912455598217)) (node (lf 68727060930637) (lf 9224263847445717893170) (lf 68727060930637) (lf 68727060930637)) (lf 3506557)) (node (node (lf 11879702697) (lf 1062957275004371012) (lf 11879702697) (lf 11879702697)) (node (lf 122609439694991) (lf 9076689875064563744782) (lf 122609439694991) (lf 122609439694991)) (node (lf 1117028513516011702) (lf 1062958370959196230) (lf 1117028513516011702) (lf 1117028513516011702)) (lf 7527028270378879615000))))) (node (node (node (node (node (lf 1597579) (lf 8855193843688383250456) (lf 1597579) (lf 1597579)) (node (lf 16174686381) (lf 909835987185123398) (lf 16174686381) (lf 16174686381)) (node (lf 999913480378695822) (lf 8707809036785230168078) (lf 999913480378695822) (lf 999913480378695822)) (node (lf 113643749955257345633878072) (lf 129755660517446) (lf 113643749955257345633878072) (lf 113643749955257345633878072))) (node (node (lf 43433863667727) (lf 8043699236229295472668) (lf 43433863667727) (lf 43433863667727)) (node (lf 8120639529) (lf 891787497707880456) (lf 8120639529) (lf 8120639529)) (node (lf 135804653068499) (lf 9076743922658138800150) (lf 135804653068499) (lf 135804653068499)) (lf 3293455)) (node (node (lf 118209782210711) (lf 7822320299542938452008) (lf 118209782210711) (lf 118209782210711)) (node (lf 1564847) (lf 9076861008551869251592) (lf 1564847) (lf 1564847)) (node (lf 8389369885) (lf 16778215450) (lf 8389369885) (lf 8389369885)) (lf 3342663)) (node (node (lf 98967590600869) (lf 891801246301208588) (lf 98967590600869) (lf 98967590600869)) (node (lf 972891882211819656) (lf 7748542315054057996300) (lf 972891882211819656) (lf 972891882211819656)) (node (lf 1639378441399271468) (lf 9002920932959310135346) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 878297595049787416))) (node (node (node (lf 13745036271623) (lf 7600869289869380583448) (lf 13745036271623) (lf 13745036271623)) (node (lf 1089973376486105234) (lf 1126015366369067090) (lf 1089973376486105234) (lf 1089973376486105234)) (node (lf 50033618231379) (lf 891795194289274902) (lf 50033618231379) (lf 50033618231379)) (node (lf 16846250203) (lf 1126010965705162826) (lf 16846250203) (lf 16846250203))) (node (node (lf 26939175854089) (lf 6862963501421172195358) (lf 26939175854089) (lf 26939175854089)) (node (lf 3959840795) (lf 90169080578056) (lf 3959840795) (lf 3959840795)) (node (lf 5973401685) (lf 882795691481792538) (lf 5973401685) (lf 5973401685)) (lf 3293467)) (node (node (lf 50031738724379) (lf 7822320302841473335342) (lf 50031738724379) (lf 50031738724379)) (node (lf 1450145) (lf 7453160222693544607756) (lf 1450145) (lf 1450145)) (node (lf 14967070927) (lf 107763145932836) (lf 14967070927) (lf 14967070927)) (lf 3293523)) (node (node (lf 11879653513) (lf 10805690382) (lf 11879653513) (lf 11879653513)) (node (lf 8634058123378647646346) (lf 9076861010750892507148) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 111225898279994892218925104) (lf 135251876560946) (lf 111225898279994892218925104) (lf 111225898279994892218925104)) (lf 6346391609265000529936))) (node (node (node (lf 900812294652559497) (lf 6862900449926877265948) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 16443154611) (lf 76974940848136) (lf 16443154611) (lf 16443154611)) (node (lf 64327672045637) (lf 9224110709665224228886) (lf 64327672045637) (lf 64327672045637)) (node (lf 16846348479) (lf 135254024044626) (lf 16846348479) (lf 16846348479))) (node (node (lf 1728659) (lf 8043618172535514284062) (lf 1728659) (lf 1728659)) (node (lf 8389107771) (lf 8707745983091911983112) (lf 8389107771) (lf 8389107771)) (node (lf 51133398278171) (lf 891820483057057818) (lf 51133398278171) (lf 51133398278171)) (lf 3162411)) (node (node (lf 14832607389) (lf 7896107285733515526202) (lf 14832607389) (lf 14832607389)) (node (lf 112163609419970) (lf 7305649320498383061004) (lf 112163609419970) (lf 112163609419970)) (node (lf 1827025) (lf 945846088681275428) (lf 1827025) (lf 1827025)) (lf 3244397)) (node (node (lf 97318390243469) (lf 270362) (lf 97318390243469) (lf 97318390243469)) (node (lf 121509793849541) (lf 9529671694) (lf 121509793849541) (lf 121509793849541)) (node (lf 68727597867061) (lf 9224281871739832057924) (lf 68727597867061) (lf 68727597867061)) (lf 6420169582758764707864))) (node (node (node (lf 112710479093899) (lf 6862972507520915324956) (lf 112710479093899) (lf 112710479093899)) (node (lf 12416639127) (lf 675614712641273864) (lf 12416639127) (lf 12416639127)) (node (lf 14832804037) (lf 7453376400973216923670) (lf 14832804037) (lf 14832804037)) (node (lf 3293443) (lf 135256305746036) (lf 3293443) (lf 3293443))) (node (node (lf 116560313385106) (lf 9150566932148176764958) (lf 116560313385106) (lf 116560313385106)) (node (lf 16980091037) (lf 9002920909869565952008) (lf 16980091037) (lf 16980091037)) (node (lf 9224371956933029675210) (lf 1098989367538040858) (lf 9224371956933029675210) (lf 9224371956933029675210)) (lf 3424565)) (node (node (lf 8191210140627843072142) (lf 88519813054472) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 57729259987013) (lf 7305793435686459179020) (lf 57729259987013) (lf 57729259987013)) (node (lf 8121098345) (lf 882803390479368242) (lf 8121098345) (lf 8121098345)) (lf 3539321)) (node (node (lf 11879702671) (lf 1125990077601628196) (lf 11879702671) (lf 11879702671)) (node (lf 8707854109071898083468) (lf 97866064740366) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1135041812513849524) (lf 8707773038774536716358) (lf 1135041812513849524) (lf 1135041812513849524)) (lf 7895918115857467949080)))) (node (node (node (node (lf 2483101701) (lf 6641611576436974796824) (lf 2483101701) (lf 2483101701)) (node (lf 32439284441139) (lf 1062958372368515142) (lf 32439284441139) (lf 32439284441139)) (node (lf 5436448785) (lf 1062927584633618446) (lf 5436448785) (lf 5436448785)) (node (lf 136905573990584) (lf 137452242026566) (lf 136905573990584) (lf 136905573990584))) (node (node (lf 96216999387275) (lf 8855419025868775440412) (lf 96216999387275) (lf 96216999387275)) (node (lf 12416639129) (lf 1062924286098096136) (lf 12416639129) (lf 12416639129)) (node (lf 135804116164759) (lf 1098960780235964438) (lf 135804116164759) (lf 135804116164759)) (lf 3490065)) (node (node (lf 963870386419859607) (lf 9150512894450206359592) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 499769) (lf 137448081276936) (lf 499769) (lf 499769)) (node (lf 14832853149) (lf 7231925407792333471780) (lf 14832853149) (lf 14832853149)) (lf 3260747)) (node (node (lf 12282355881) (lf 10805673996) (lf 12282355881) (lf 12282355881)) (node (lf 1486237360290627659) (lf 9076707888363561631756) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 130307900154029) (lf 8707809056576439468082) (lf 130307900154029) (lf 130307900154029)) (lf 878304192522305566))) (node (node (node (lf 22541666230281) (lf 7600896311467144855576) (lf 22541666230281) (lf 22541666230281)) (node (lf 64325255864371) (lf 15839010924) (lf 64325255864371) (lf 64325255864371)) (node (lf 185823505596499) (lf 10066542614) (lf 185823505596499) (lf 185823505596499)) (node (lf 2072701) (lf 134153975529546) (lf 2072701) (lf 2072701))) (node (node (lf 82209907429036952849055752) (lf 7379481342685233922078) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 138001394393267) (lf 7453286321284087955464) (lf 138001394393267) (lf 138001394393267)) (node (lf 5973385241) (lf 1062939679260966938) (lf 5973385241) (lf 5973385241)) (lf 3473693)) (node (node (lf 1270064576834273307) (lf 7379517383576880857140) (lf 1270064576834273307) (lf 1270064576834273307)) (node (lf 1663171) (lf 9224047653772882788364) (lf 1663171) (lf 1663171)) (node (lf 1827031) (lf 7748524313849688014884) (lf 1827031) (lf 1827031)) (lf 3539285)) (node (node (lf 163831125229612) (lf 891795198249058326) (lf 163831125229612) (lf 163831125229612)) (node (lf 51132458688581) (lf 9076897039547911536652) (lf 51132458688581) (lf 51132458688581)) (node (lf 16577896691) (lf 7453376426261984362564) (lf 16577896691) (lf 16577896691)) (lf 8043492064049366286352))) (node (node (node (lf 111060205011083) (lf 7895918118056491204636) (lf 111060205011083) (lf 111060205011083)) (node (lf 134702859460773) (lf 5534662808028219293704) (lf 134702859460773) (lf 134702859460773)) (node (lf 119311307530437) (lf 7748434234160559046678) (lf 119311307530437) (lf 119311307530437)) (node (lf 16510599358) (lf 1108015258624950376) (lf 16510599358) (lf 16510599358))) (node (node (lf 10537345171) (lf 7527172388865490616350) (lf 10537345171) (lf 10537345171)) (node (lf 4094009373) (lf 9224254817156718952456) (lf 4094009373) (lf 4094009373)) (node (lf 67626072694859) (lf 13153894426) (lf 67626072694859) (lf 67626072694859)) (lf 3309867)) (node (node (lf 17044242358287) (lf 8043735281518988918842) (lf 17044242358287) (lf 17044242358287)) (node (lf 5839069255) (lf 90169349013516) (lf 5839069255) (lf 5839069255)) (node (lf 1810593) (lf 9224317882944665042980) (lf 1810593) (lf 1810593)) (lf 3375473)) (node (node (lf 130304812884133) (lf 137449758998554) (lf 130304812884133) (lf 130304812884133)) (node (lf 121509793849485) (lf 7231862345302922264590) (lf 121509793849485) (lf 121509793849485)) (node (lf 1675407239156768820) (lf 9224317900536851087428) (lf 1675407239156768820) (lf 1675407239156768820)) (lf 7600761203478323494936))) (node (node (node (lf 774704907479523466) (lf 6862999529118679597084) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 16577388723) (lf 7305586267904576503816) (lf 16577388723) (lf 16577388723)) (node (lf 48934106587159) (lf 9002902903167637831702) (lf 48934106587159) (lf 48934106587159)) (lf 3416479)) (node (node (lf 17044108140551) (lf 7600869298665473605672) (lf 17044108140551) (lf 17044108140551)) (node (lf 4228341791) (lf 8707809033486695284744) (lf 4228341791) (lf 4228341791)) (node (lf 1126020867820241098) (lf 1108000964973576218) (lf 1126020867820241098) (lf 1126020867820241098)) (lf 3375425)) (node (node (lf 270361) (lf 891801246032773128) (lf 270361) (lf 270361)) (node (lf 48933166948361) (lf 107761535320076) (lf 48933166948361) (lf 48933166948361)) (node (lf 66528037642281) (lf 9224254840246463135794) (lf 66528037642281) (lf 66528037642281)) (lf 3277179)) (node (node (lf 3288719405) (lf 97867340251186) (lf 3288719405) (lf 3288719405)) (node (lf 100948774286038799349235726) (lf 107761669537806) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 16712130803) (lf 9224281872839343685702) (lf 16712130803) (lf 16712130803)) (lf 9297870665461944008728)))) (node (node (node (node (lf 4630814725) (lf 7527055291976643887128) (lf 4630814725) (lf 4630814725)) (node (lf 168229171806259) (lf 111061479784522) (lf 168229171806259) (lf 168229171806259)) (node (lf 16174948559) (lf 129751902421006) (lf 16174948559) (lf 16174948559)) (node (lf 1702428837122097210) (lf 8707809069770579001418) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 113811198697611) (lf 6641584558137745408030) (lf 113811198697611) (lf 113811198697611)) (node (lf 16711622837) (lf 1125974681820807176) (lf 16711622837) (lf 16711622837)) (node (lf 135804116066455) (lf 9224434968838395494422) (lf 135804116066455) (lf 135804116066455)) (lf 3408153)) (node (node (lf 84628054252200188107210760) (lf 7527055302971760164908) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 1564857) (lf 6051171644292049518604) (lf 1564857) (lf 1564857)) (node (lf 16980353229) (lf 801730900605157412) (lf 16980353229) (lf 16980353229)) (lf 3457357)) (node (node (lf 1491112) (lf 88520215707662) (lf 1491112) (lf 1491112)) (node (lf 120410416455883) (lf 115458116829196) (lf 120410416455883) (lf 120410416455883)) (node (lf 139104127393965) (lf 11946229810) (lf 139104127393965) (lf 139104127393965)) (lf 981902379597906006))) (node (node (node (lf 79791760605869319544422404) (lf 8855337958876459368472) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 11363716799950966136868) (lf 6051162634893771505672) (lf 11363716799950966136868) (lf 11363716799950966136868)) (node (lf 8929206034056162730178) (lf 7231862349700968775702) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 114852675792886373586534460) (lf 9224471026222716846154) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 114908697043081) (lf 8043591150937750011934) (lf 114908697043081) (lf 114908697043081)) (node (lf 1126004373065261234) (lf 97865662087176) (lf 1126004373065261234) (lf 1126004373065261234)) (node (lf 14564384921) (lf 882803388063301658) (lf 14564384921) (lf 14564384921)) (lf 3490079)) (node (node (lf 51129237069837) (lf 8043681235024925491252) (lf 51129237069837) (lf 51129237069837)) (node (lf 42336097181701) (lf 891789696731136012) (lf 42336097181701) (lf 42336097181701)) (node (lf 1826975) (lf 9076689887159191650340) (lf 1826975) (lf 1826975)) (lf 3375457)) (node (node (lf 1417261) (lf 107762944606234) (lf 1417261) (lf 1417261)) (node (lf 59928820162629) (lf 7305586271203111387150) (lf 59928820162629) (lf 59928820162629)) (node (lf 16846348531) (lf 108864805060676) (lf 16846348531) (lf 16846348531)) (lf 7379481334988652527632))) (node (node (node (lf 42334217707533) (lf 9297870667660967264284) (lf 42334217707533) (lf 42334217707533)) (node (lf 31339772796951) (lf 7305550239107557474312) (lf 31339772796951) (lf 31339772796951)) (node (lf 14832804051) (lf 9076599807470062682134) (lf 14832804051) (lf 14832804051)) (node (lf 3162371) (lf 16778215528) (lf 3162371) (lf 3162371))) (node (node (lf 14295474323) (lf 8043681222930297585694) (lf 14295474323) (lf 14295474323)) (node (lf 12685107373) (lf 108860778528776) (lf 12685107373) (lf 12685107373)) (node (lf 104576584825608357357961290) (lf 945864778902454298) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (lf 3408175)) (node (node (lf 52231030431771) (lf 7896134315027861192776) (lf 52231030431771) (lf 52231030431771)) (node (lf 5839052807) (lf 7305712370893166362636) (lf 5839052807) (lf 5839052807)) (node (lf 999920078052524192) (lf 129753378816036) (lf 999920078052524192) (lf 999920078052524192)) (lf 3178869)) (node (node (lf 1062952877965025444) (lf 909817295487451172) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 130306155323533) (lf 8707601871202370748430) (lf 130306155323533) (lf 130306155323533)) (node (lf 134706483601589) (lf 1126007667170279492) (lf 134706483601589) (lf 134706483601589)) (lf 6420178589958019465240))) (node (node (node (lf 918828892453732493) (lf 7379535384781250838556) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 16577388695) (lf 8707538817509052563464) (lf 16577388695) (lf 16577388695)) (node (lf 47834326425623) (lf 8707773012386257649686) (lf 47834326425623) (lf 47834326425623)) (lf 3547567)) (node (node (lf 47830836371463) (lf 7822239234749645635624) (lf 47830836371463) (lf 47830836371463)) (node (lf 12819325111) (lf 9224317867551502254088) (lf 12819325111) (lf 12819325111)) (node (lf 6241869901) (lf 135247849914394) (lf 6241869901) (lf 6241869901)) (lf 3506497)) (node (node (lf 1319065) (lf 1062938031873163272) (lf 1319065) (lf 1319065)) (node (lf 110514274869385) (lf 7453376395475658784780) (lf 110514274869385) (lf 110514274869385)) (node (lf 16846250187) (lf 8707755013380910923826) (lf 16846250187) (lf 16846250187)) (lf 3416479)) (node (node (lf 3288670225) (lf 909834887673495620) (lf 3288670225) (lf 3288670225)) (node (lf 114912858267791) (lf 8707754993589701623822) (lf 114912858267791) (lf 114912858267791)) (node (lf 136905775308983) (lf 9002956972751445442630) (lf 136905775308983) (lf 136905775308983)) (lf 6715371531134182948888)))) (node (node (node (node (lf 1543626759) (lf 8043564126041450856472) (lf 1543626759) (lf 1543626759)) (node (lf 133602945163411) (lf 115459526295634) (lf 133602945163411) (lf 133602945163411)) (node (lf 14027432081) (lf 9224470993237368012814) (lf 14027432081) (lf 14027432081)) (node (lf 139105067229371) (lf 1062960569982451786) (lf 139105067229371) (lf 139105067229371))) (node (node (lf 927837191354318991) (lf 7527028273677414498334) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 1531963) (lf 7453223270889304653832) (lf 1531963) (lf 1531963)) (node (lf 9076770979996205891734) (lf 9076897045045469675542) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3522841)) (node (node (lf 12416393353) (lf 7379508373079091216430) (lf 12416393353) (lf 12416393353)) (node (lf 1548465) (lf 8707502790911056789516) (lf 1548465) (lf 1548465)) (node (lf 6376087631) (lf 9224173767756588924964) (lf 6376087631) (lf 6376087631)) (lf 3162451)) (node (node (lf 89464347826477860678565896) (lf 909815644944941070) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (node (lf 120410416439435) (lf 1098955282677825548) (lf 120410416439435) (lf 120410416439435)) (node (lf 1135037413930401964) (lf 9003074055346641010738) (lf 1135037413930401964) (lf 1135037413930401964)) (lf 6420169578360718196752))) (node (node (node (lf 92369178460297) (lf 6198817663272125448220) (lf 92369178460297) (lf 92369178460297)) (node (lf 103915996995749) (lf 7453115184498247565320) (lf 103915996995749) (lf 103915996995749)) (node (lf 8929206034056095482002) (lf 8707601875600417259542) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 1139548161054572732) (lf 1126015363751673938) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 7674638256168252850312) (lf 7527109338470707314718) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 1548349) (lf 7305793433487435923464) (lf 1548349) (lf 1548349)) (node (lf 16711885001) (lf 1062947375842476058) (lf 16711885001) (lf 16711885001)) (lf 3260709)) (node (node (lf 85837127663781805736280076) (lf 7896107283534492270646) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1459212463588810756) (lf 9395453964) (lf 1459212463588810756) (lf 1459212463588810756)) (node (lf 1056849) (lf 111061680865316) (lf 1056849) (lf 1056849)) (lf 3490145)) (node (node (lf 7315234853) (lf 115459526115354) (lf 7315234853) (lf 7315234853)) (node (lf 100344827939109294114947084) (lf 9224047654872394416142) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16846315699) (lf 7748542345840383574084) (lf 16846315699) (lf 16846315699)) (lf 7600977371862391160848))) (node (node (node (lf 9887797121270329483268) (lf 6862963500321660567580) (lf 9887797121270329483268) (lf 9887797121270329483268)) (node (lf 93696104730989123407855638) (lf 8707502788712033533960) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 134704738771141) (lf 882787997316579350) (lf 134704738771141) (lf 134704738771141)) (node (lf 3227907) (lf 134156257230956) (lf 3227907) (lf 3227907))) (node (node (lf 14295670937) (lf 8043699237328807100446) (lf 14295670937) (lf 14295670937)) (node (lf 12685058205) (lf 7748542312855034740744) (lf 12685058205) (lf 12685058205)) (node (lf 122610245066955) (lf 1098987168514752538) (lf 122610245066955) (lf 122610245066955)) (lf 3277107)) (node (node (lf 855771900802154638) (lf 10805583898) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 113263121064130) (lf 8707664920497642422284) (lf 113263121064130) (lf 113263121064130)) (node (lf 16242262210) (lf 9224480012531250675748) (lf 16242262210) (lf 16242262210)) (lf 3408249)) (node (node (lf 8707709976289488437388) (lf 1062939682818326564) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 130306960629901) (lf 7453286324582622838798) (lf 130306960629901) (lf 130306960629901)) (node (lf 139104664330421) (lf 135253084520516) (lf 139104664330421) (lf 139104664330421)) (lf 7379409281792660979736))) (node (node (node (lf 43432789811215) (lf 8855274910680699322396) (lf 43432789811215) (lf 43432789811215)) (node (lf 3825655833) (lf 9224047651573859532808) (lf 3825655833) (lf 3825655833)) (node (lf 135804250415315) (lf 9224281846451064619030) (lf 135804250415315) (lf 135804250415315)) (lf 3244301)) (node (node (lf 10256777031044749778950) (lf 7600896320263237877800) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12819292335) (lf 1107960283043528712) (lf 12819292335) (lf 12819292335)) (node (lf 8389369941) (lf 1108015258624950298) (lf 8389369941) (lf 8389369941)) (lf 3227973)) (node (node (lf 1315075283132653572) (lf 76974471200780) (lf 1315075283132653572) (lf 1315075283132653572)) (node (lf 119310502109321) (lf 108861046964236) (lf 119310502109321) (lf 119310502109321)) (node (lf 68727060930605) (lf 7748542335944778924082) (lf 68727060930605) (lf 68727060930605)) (lf 3539325)) (node (node (lf 11879702673) (lf 13154656324) (lf 11879702673) (lf 11879702673)) (node (lf 122609439662223) (lf 909805197034340366) (lf 122609439662223) (lf 122609439662223)) (node (lf 2039929) (lf 13288407110) (lf 2039929) (lf 2039929)) (lf 7600815246673852039192))))))
set_option maxRecDepth 524288 in
private def p28657 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1dc03780070096037c18a8efd01ca038c129846908ba343c6918d25054e134441787dd0eda0be4040870a9dfb0c6c18c80ed1dd6151426081610356227206fc1331dfe3bf477f81331dd612f426080e901be049c77382d511793c0603c8f01062a0c6418d81d71e060394071825308d2343c69582a70ae620bc3c1855e9e073bac2a284bd0982130c0b080e90f22094c2f0858d0abd3c0677f8ef10fa6080c0d54ef182ee3bac25e84c101d22274771c2dd04060ca276aceff1dce0b5c7784ecf832204cc01680290056009476a8ee31d9d3bd6124818c9d9f04cc051806f0096001c03b8133029e03b403c84711dea049c767883d1dfa037e06f8eeb096e10ec2a2854b098213a446b483d863601e40b083050a8a14ac29a8eeb103e020441e4ecf9dfe3b3c2388efd049a05dc7764eff82e6057a77ac0ed08e209340a780791dce20bc0768471049a3b9c77a8efd81ca1f7c77dc4b91df3106c77bc34307113bd618c80ed1dd6130445e82f71da13bce2b9855e905f0c6c03c816105f60c142a285351dd6204e417808110253b9e1598ee702be3bc63ee812111793bbe44d82990fb93ba635883130cea1bda773c17302ee1f7276ac1c7039a04cc0a7802d005200ac0128ee31da93b9614c8edd851e065a76ac0ed026611c40c28edd1daa065a771c24901c60a640c54edf8a2e190a76ec32902e605dc3e94ed586023b3a768c199060e07aa767c89d02421f4a763c2f705653af6196800a93b30924390c1a3031511c6071847101d11c2e45781210fad19961958ebc832303140c88133029e03b4014800f004a000433285bb0b7e17047638d5f1a9e11e407f842f0e421a42364c74d0d9919960c88133029e00a40008ecf0cca020476a46658052028c000866504aa03f4348865d0d921c2c76881b7036119960518229053e04c435286650d9a1c3c768829f13b13b4676280769d9f003c7688ecf009634fa769c1310d4a199436681b49d9f3b44008800f1db63b3c6914ed18322053c01480011dc6095407e86910cba1a84098829f048a089a0c8c0c503213b1e122818b01c603a40d18471897a3baa0c8c19108e2049c099814f0102078401480a30002066412a80fd0d221974364870b1da601dc1d583909d6b09140714e858722287674281b2832311c40f0813301da003c01281910b7e3b1c0258a1d1a8a3b7475a4ec78aba002a75aca1d032609140d18ed08323049c0a7800f0322012c7638eb51a7d3b761228edc9da3038c76880e89d8f00a40078001036e3b1c7734ed3836e06ca0c8c471024e04cc0a7802901460044007800100de01c40db8ed31d8e078411482d71dbe348c1e881909dbf07841ee81918322075a769c133014601bc0db8127029e00a40008ee31d8f095407e86910cba1b240d94a2784d60ca2238c0c508e11a0e2df855e88e304cc076800f004a11c426886830b7e17045138ed31a9d1a0e093814f00520004774847109a23b940038127098a04cc0a780ed0052028c03c800f04520894770868300ee0eac7718001036a3b7c36483e907da197434880ff08da10fc7634eed83420ca2341c02d005200ac0128001036e01a4776838d011a1a0c32e86c903593bb644f87e1119e0a4c090c17709820482775c177024111c6772804b024e053c0078eeb08e216fc6a28199048a063411081cd05f20ae2775c02900023ba612a80fd0d22197436481b493b306dc0d644719dca012c00384fb024e053c01480a902e2003c0008225048a27640da86c90cba1a0c348808d01fe0fa428f846d08e20d8c6964ee78452089416a8ee31a8a275c158823b065207ec0c8c20303213b960938133029e00a40518011001e000403781b7035a1b2432e86830d22023407e825500160cac196832f0662157477284d107da36c2772cd231dc709141124ee182e60bec0af4edf800202341c886830ed61c2a76ec0e901c6098c7684edb8656002a76cc3931daf1c343914ed5872a1db4385829f0cba08a4348825501f93b4e12280e901c6062c25e829902413b0e1698ec29da312f40904ecf865e002a766c75d0d093b2e239846f0a813b26063800a9d8f0d8c6974ec587560e4a761c6510a0e0c4c0a08ec18de23afe3bb86aa9d7b116c21e476d82621a94332870f07291cc639184d78eba1db2238c47708e2135c2a087310f021cda75dc5bb0abd3ae6062800a8e9f16ec2fe471b8e9e1e0438d4eb7865a0d8a3a2c7690e89196636386590e8a161a75ac24503193ace128818c8a7b1b94373866f0ce21bc435683130a7a050234ac74d0d293a3674683948cbf197c0014eb19d161a8a336c66d0da119a63678667800619a43334eaf872a3ab674281b49d571dac34147218ed61c82386c75d0e193aa600b81829d4f1b2c0bf86610d791b0e33686c29d4b0cbc1e5834a9d471ae43634ea18dfa1c7a73bc0031cee060a74fc2151d2e10b2393c7350e4d3a763a687249d37030c0054e99885e085c74bc7270e6a1b8274ac6d90d731da435c4e938466085233ec7690cf93a463a686de9d1f0e4c746c0030e1a3a2e3ae865e9d13005c0bf4e879d020cf2742c6cf0e231cd43884e8387620e4a740c7090dfb1da437e4e7f809202c404e4e7d819a08a273dc1811cf3000c73bc6b90ed2195a73ac049001539ce3ae86ca8ab7156c2ac8e71891a10fa737c46d0851) (ReplayFast.packedGroup 6 0x8d229ec80f0102209a23dc7c701021f3a06fc0ed00f205dc77584a50a8a152c25e84c1098612dc0b0889d11aa234c46c88490ca6036c45a85c90506037c0c884fd09fe233c46d82e70652052c174806d11520b241c2c2370626078e37287770de10646329844d0e5619bc39c875f0a8211ec30140df840607f4454870b059208dc372866f0de2078c18940d3829e03b4014802b014e05c403c800d001e037c30880d304f60c5c18e8eff03221f4c149828d0fb21f6c29e82b91ddd064618e831705323b3c15c889a81a7037c0a780ed005a00a401580a7015205c403c8011001a003c012882f01a61f4c0c883848baf12fc30643858fbe0044006800f004a175c18c81ab16860c6418a86110266061412287d516a603941c28b5505563c0e3ee8efd85ee3b7e17c81989687184409980e301d6031c25c838516d6134c1c487e90a8e153427545d78022003400780250bae3b7c12082d5049a1f741558b429dbf3c143ea87df02663c340628247048a03947878b448baf04cc006800f004a038c07580c5018e11042eb8b4316920aac76ac4d316eb10b45a6c1310e461a8e3ae86a28baf06341568ed48323009401480ed105e053c016800f001a00440b880a90056037c06985d7004a028c014802b0fa600b43ef8319062a2d340c881aa870b0c6418a846708d20e1431f82d30fdd06463088245057606425a6c13301c60014356cefd00e1175e0128029105e04cc35685d705aa06422ebc6110bad1ab6014802d0fbe00ac3e980a30022003c35680e301d60014062806f00e2080c1a189d31a1e0ca415582d70fb91ab6308818d039a175e15c8191855a1f72069c13301da3bac06984bd0982175c074889d062a0c640d58611048a0aec15688bc81bf04cc0a780ed005a00a401580a902e201e4008800d001e037c0c88317063a0c8c77f8ee50fa61f7c14987d90596068c5a2838501d5064606f814f01da00b4014802b014e02a40b88011001a003c012882f169a0c5418c819101a61f4c3ef86ad0faa3c445a9c2cf0012031c06c87e50a02050435786730da61c5c0e281ab0af609445a987e106960ef42c18b6b09a21fbc3f4850d0c852d4e2bd841b1dbe16b43f5857f0fdd1ab6356814f01da034c5a987de85630ac42df826b04452d4e3ec82cb00120c6418a8133018e03ac25c838516ea2d4c1c4854d0abe16c42354b5386320c542b981da870b119c1a184690fc214140a086af0ce61c5c1e0857b0c861fbc2be87eb084216b20c8c025001e003400881710152029c0158029005a037c076882f169a0c54099814f03221f7c78180e316a60e12789c5730b3d0e1609980e301ca0e145a28b7188d2094a1c2c4b90faa1e0c128860f0fda3c3c5b8838507122db42a684150c0211ac1b1848b16e53c3e167846706861f8428281410d5e19cc36981c50af6160c32187ee96a709147838b529e0700a401280ed105e053c015800f001a00440b880a9005a037c5a681910fa604cc7878185168a2d4c0728f0708d23c0a787c025005203b4417814f001e00340088171015200ac01680df032204cc0714f07856209ac3c8c5bf0451064609980ed1dd6129425e84c1098612dc0748791113a235446988d90a02194c78388a9059e0642783c18506922d125a6c14f01da01e45a680d30fa63c1c0628f0d063e3c3c788c18d03553c1e06987df00f23c143ec82cb018a3c3417287ef0ca2141c0a086b10cea1df431985c50b96171c3f287ed0972183a5a6c13301da175c3e987df1e0e038c5a68f0f9e1a0b541268f0f0fb93c367738f0d06520684787c2a716853c361538982969b038c3ea80e5048a09044c08b4516a60ca41a1820b0fc21fac2c08b4d1e1715cc2ce4f0781c63c1610182dd030a3bc64c083288d5b080c16e818503a9175e09980ed1dd63bc425284bd0982130c25b88a911aa234c46c82cf0a02194c0c8c1410d561ab433786710e721cb4765844881bf053c076802d005200ac053817100f2003400780250322037c2eb8f048a7b0b2c29e4f05814604cc002807100de05c403c882f1e0e034c3e987df063204cc78240d39dd6034c06884c1059622d2784c17706513c1e0998ed5058a034c3e987df04063c1677e8f01830a06aa77ec41b01d612e477b40d39dd6034406984c1098622d446988d9050614042e486e7828208dc35687630dcd3be62db855e905f01e40b9882f02bd037e0c8814f01da00a401580a702e201e4006800f01be175e13d8317063a3bfc1598eef058a3b3c3e98293051a1f6429e87da81bf037c0c88133029e03b401680290056029c0b880a300f20044006800f004a3be418d8efd105e175a41ec0690015189631284ec905f20bc093883c9dfb15740998eeb0a8a152c2a884bd09820584074889d11a60d242808f0100ee01bc454804b059e3bf2780c1851e0616c46954ef9826603b477f8f010baf1f4c3ef80e501c6175c25c8f031df201da781c18505ba094a780c55d02663bac778854b0aa212f4260807700de22a4469834900960b3c2808efd87c205042bd86b1038a19d436a40df832204cc0a780ed005200ac053817100f2003400780df062e0c7477f82b31dde3b3c3e9829301c53b3e162827b052a0a641478897113214f610782eb0a7a08d206fcecf032204cc0a780ed005a00a401580a300f2004400780251e02)) (q (ReplayFast.packedGroup 6 0x3ac25c8467068601c44be82bf082a212215fc0d3001a028c3af8005043a03ac00780110ef2080c409834300e2031c59c80c5088206dc0048029014e0afc0f081b10d961984391842b08da11dc1b18b36857f028c075834300e225f419482bf02e211ec29e81391d822042409cca7166a26dc1ae481188f60b2c0b880a308d20d0c038897d12fe2ccc5a08329045e0b5c18982a310251d7e10e815f005a00a43af88110fbe01f41838814902320443af831b043a034c0518011001a009407284b9105e10544158b3508ce212629985569057105407284b910560e22417c21d10221d7c0698011001a003c0128b3f01ca12e418d80a31056329c0c2825100de01dc003841b0a22155c1c1846b090a0d8a415c31906863c0403b4811843a038a3afc21d02be00b401480790ebe1f7c03e881503fa07aa3afc21d01a6003400780250ebe038a38bc4150e2e155a3afc0a301ca1d7c3edc97d16620934776477b8fb601f4408475f88921b9677d8076889306144d98ee286bb0734194421d82be034c01680a701520044006800f004a0872174c5bd09d908760768171014601e41ae86e505d20c6418182fd1dd612dc26084bd0aa215140d5821d000e1dec3af421d9dd612dc26184c1097a15442a587eb08e21de40048349166a26e403881d107c20e5c224821d0b011fae3af818500dd1b9677584b7098212f42a8854502ee1b940748ee30ebe01bc003877b80960d84201435d81da3bac26080a30ec20c1c1ae47618ec2020403f88ae8ec3234403e892486bb03b41ae86e59dd6130425e8005001203443bc82031e1206ac0e6834916690d760768eeb096e130425e854b0a8a05dc0748ee30ebe01bc003804b06ba1b943b086258872189421d46e58dca3c223bcc06f031a2cc23b0c1a1195632a465683ed08ee255a3afcb350e7f0cac1a4472d860206620b0c17302c11c5e1ba84028dcb09340d546a18552085a348c6770e8519764148825078220aa311c6710ec104ee09d861f8a821aac3bb8738843b187c27a821d126a078c49f461f926e078c4a0458192b224cc49e865303c511264a58653128a251c4a483bd89ea087212ecee90271087628e844881a705c405480a7005600a40a780d3043a01e407683171dfe09743e9829b0fda000400782930fb20a343ed8653078204ac350865d0d2203fc2548eef0f820c7413d83bd046e17142e485c70fca1fbc28a80d70c7e187c11282b287830bac0f143bd82e202a4053802b0052053c069821d00f203b418b8eff04ba1f4c14d87ed05261f643e08325063a09ec008800105920b3416087d50fde04ac225851b0d421f840a5865d00ca1a4407f84a9077a1f942e484fd03210ef63c180d70015097618e827b0022003c000829505320a3c14e883f1132225c45280dd11421724256823705920b0444a812b08961a8444f865d09fa1a440c880fe846f194c11b86e50cde1bc43af831304ba180a10ec3bd043a0c640a78029004a003c006801102e202a4053802b005a034c06f815f0f821f7c3e980e10fca3c043ea86230fc21c5c27e85810fd610842d6857b07811c5e012800f002200a401681710152029c015814f01a6037c0af87d3043a0c641de8f010faa0b0c7814623829e00a4012800f002205c405480a7005600b406980df02be1f0410e8315077a03540ba87830c45112e0ba851900da052a1dec025001e00440b880a9014e00ac014802d029e034c06f815f043a1f6418c87d31e22087418a814f00520094007800d002205c405480a7005600b406980df02be1f040ba882f0fca1cfc0a584f30a1e146428d87e90fc21fbc42486510b963c0c30986330ef21dec33886730e5a1c5c22584d107791cfe0a7802902be0094007801102e202a4053802b005a034c06f87df01da0874183870b01021f8c3e08175028a1cfc7814449894e109c2a0844911371ce4395c7770e551cfe20a82e9060614cc3ed855703c612fc32987ec8ceb19d439f8540909308740af8025001e00440b880a9014e00ac014802d029e034c06f82c11e0520be10e8315029e00a4012800f002205c405480a7005600b406980df02be1f040ba87830a2a035c0a58065001508760a78029004a003c006801102e202a4053802b005a034c06f815f0f8220bc16f81750fa61e0c03c80d501c21f9442487d50652082c3f5821d0b021f84311c5190c46052a2c0c4fd0b020f02311c067001508760128029005a03b401587d30f820b7c007878301c221243ea87e501aa000416182d10fba04ac3f786a10a36197434880ff08da3b9c1238245043a18fc21d86230fd2109c6a5484984063c02417c14f00520094007801102e202a4053802b005a034c06f815f0fa61f04417831f0e330b8c78846d5894a12d425f84b90fce1fb43f282830b9213fc0c843c1838a0f0436a87410e3120be0b880a70052053c0698025001e003400880a9005600b406f815f0fb21f040ba87df0fa603b405183290406082c0fe87d50fd61c2c164865501021f8c2998827029613cc28a85190a361f943f087ef0b96160c0e286370da61d4c3bd482782ea051420a87d90aae129425a84bf09721f9c3f680e70fca0a0c00280c70b92064403984f50fd20e5c27447cf8ed61a420afc0ed00f205cc0af87c786020c140cc42359a9e13446a241e3858209f4107831303c6) (ReplayFast.packedGroup 6 0x1fa20f1c13b08f6056e20a81750a2a12e4424415982e20a5414c828f053a05640ad807f03c623b4479890d0ca60f043bc88fc83c70a741478299052a09ec26080dd03c6105412e8363038a23c448a89111226194c25685c909ea1b4a1b1c0f911f223ac47b88fb09ea12b42e4819083c7243c47788f50ca60f043bc88fe82b30a741478299052a225c44c88a50ca60f043bc8eee81bf03640af802d005200ac0548171014601e4008802501be05643e987fb00fa01fc3f987ff03c60b7c3c281750952038440085810a8a152c25a880301f20ef43fb880505fe035419481fb02ea04e40a5839f072e01ca0f1c7f50ff6105425481e3100216042528545096a12fc4018809077a0a0c2e48805032213f41b187fc8b03200420a825d038a20141de880283c71fec25c81e28953105432a8807057f08042d541e383c61fea0acc0ed02e201e4775812101b6037425285450aa2130c25b889d11da241c486890900fe17243298283077a24140c8890b09fa0d8c48140df81b2057c01680290056029c05481710022003c01280df02b21f7c03e88150d5e07f40ba830706520b64173883b0ca2063c32e4159804a003c00880a9014e00ac014802d02be036406f817501da056416f84a90d9615142a584b5097e12e415f81fd0cc10afe03e80ed02e20afc3c3881d1042206c32983bd0b02207a365c6af00fa03b40b88079057e13cc40e80e10d96206a369c54111361132365c41504ba207c1de86510ca6208c41085db0c1d12a625486af83fa0b7c35744a98f0605c403c82bf095215142a584b5097e12e43f387ed0fca194c1de87e90b030354005839f027112a620a84f30fce16043f686530951160620a860f0bba09742ed87e50fd21fbc32883bc895309743f483bd01c21f9212ec1750b010566012800f002202a4053802b005200b40af80d901be034c0ac825d09511abe0ba86608b03143c36544a980fa05d4076817100f20afc4078415095212942a2854b096a12fc25c881d1042206c32982830b920ef40c8881f09fa205c1cb871707c601b40c68ca68953105403e817100f212a4410865309e620742c08175109116062878515103e0ef440d44f3882a14b41ad8406895301f40e2860d103a03e42fa877a82b3009400780110152029c0158029005a057c06c80df01a6056412ec1fd060e05d438c832882b303b40b880a300f20afc3ec817502b21fb4141825d094a15142a584b509721b543f387e50fde1724173814b0322209c1c2c4fd08961f8212ec25d038b10540e2425d8fb205d40ac87ed0ca60a0c20a87e70952078c3f285c903220ef427986cb0fd1078e20a81750a2a21220acc4150f0612fc3078389070e1834234835b0b5e1ab43f287e7086e1fa421389c10779037e07681711dd6048406d80dd019e12942a2854b098612dc06f807d02b209740fe8385031e1abc0f1827d0506250a0f1c6af0da6078c329895b01f2250a1c2c2d905f23c220f1c1e30b020b044a185c907091b4e49c80f9128d1abe49780f9126909760b88761124e24a43c9891f125a1724141865303220ef427e892b12460e5c09cc62509d1037e09980de81b3057c069802d005200ac0538171001a036413d813904ba1fec44e885b052a0a740ac88ed0d5e243212ec27b05260a6414d88250fbe1f2c36988388273036413d815f01a600a401580a702e2003409c8edd0fa61f0c0ac807f0ffe1f5c12e82cb0fea1f6e14581968faf105419186550b56201a3bcc31d062e0acc15c80c50e1716fc11246d382b21abe165865304b904ee040807f0fad04e606c82990526034c051800d001e009407180eb000a3bec03881a3166103660af80d301da00b4014802b015205c4006802501b204e43fd889d10b63bac0ad84a5097a130c483890d0a02194c09d413981b2057c06980ed005200ac05380a902e2028c03c8011001a003c01281210fa601f403f87f302721ffa337c5b10abd04e607681210fa604e433746ab83f6076a337c97d1662062c0c4824d03f619861838328827303b40908139082a0bfc3fb80f9100612d40e2c35b070d04e620a80ed02421f0c38587db0ff20b1409c86ab0d5e19bc33987390da60714002806f00e207ec40982dd0796198420241c581da04843e1870b0fb61fe4162841501ca1de402587e30fe201dc0e283430a2215ec1f047e3809610540fd881305ba01a4330832908b61ff420189bf12be14141ad8ecb10051f6e16a87db018a0aca3edc2d501ca0acc12289b3194e0ca41a181fb00ed1de625c84151d7a01c43afc34307051c2e07180eb000a1de403881fb0686204a365c5270aad0afe15f847a8d5b0cac20a8527043a1c5c2ab839709720d2a330c549065114f61a1851107c50d8e1cb8404857f020403f870a843b1424285834a81b308740af80d3005a00a4053817101460044006800f004a1d7c00282bf0fbe01f40ac881503fa0d8c06c87eb03550d8e0028779060e20943e580eb059604e4355866f0de207f4409818f08ce11a4414827d1d860c4c41d865505ca190c2c98836857f1d7c1b182bf000a034c0068025167e0c640518f0100dd11ee3f1807d10311126378831286c7034c0068b3f043a1d7c0518005004a1ab215fc75f000a034c051800d001e0afc224806f0fb50afe007800d0022034c051875f000a1de41018813043a))) (q (q (ReplayFast.packedGroup 6 0x225633386e1042517b623685ed1d6e0fa43a98cf290cb0abc1134721851a09e2125c24b0e41130e26180e690bf09340c6461b8c36157a42dc1a1032920ee1ed865c870b0ec41c24839814a017a41bc1bf105520be5348011186d20ae0ce800f02fd207612a81988fe315942b08dff1aa206fc67988230fe2005c0078dd306ee2bea3f8c4d1103a1fc4414c743104f0e54412c46d07d23ada411c4d106be0d841f4846d0feb0e5476b87428fdf1fd41f4835f06ca0cf437f87051ce61b0c3f748218762207e2688ed90e851d1e32f80031ce61ae40d98183053e1d1a40ec7230e3e39cc35c87ee90371b0440cc01b0ccd205e12a88018332065c0f0819b100120563fd818304aa1af40cc88139ce607840d8481189a21d0c15387231d3239cc407c255101306d4403c1e1033120161b2880387d20d7a400cea703611ffe00c80a5001a197c33f805e8ffb08cc3fdc2131d2a060a3fcc26d03311fde2df80c904da08a23fac1bf0762005c3f883908fe70a9c37c47f18e121c4c35c866d0fdf05fc3f6c1b1095b066c25647eb865619ba3f3c2a70fcb08540d987e3845606dc0c647cb865a19ba3bdc44508551dde08d80e48ed707041da85868ed31c9c215475d88563a841a04757876a0e423a9c4d1054e0e5410b874d8dc61c4a3a3c22b044d1d0e268842e8e831c441ca473587821ce237dc50b09d500b60b6802c8cf305b433c44a9859612a2312c3310c491bb60b68ec28c0f12bc3e5434b86560d2a302c6510ef5180e329860682e3194c302413f82da04fa09ec16d027905be3298602815f05c405740ab82e202aa08cc16f023104560b78114822f05bc08b46338ca218ca31ac6510c69168e32a85a28d671bec35946b78e821ada335c6ed0cd51b8e37686e28d531bb435446a78e6a1a9a340c7350d011c763a9871c8e671ddc39947158eee1c52352c74d0d491cf63ae87468cff1d7433f467b8ed619ea39dc7690ead15063a185408e731cf42a046f78e76150237ac7390a810c4e37b83128caf1bd418940038cae000a335c66b0005196e32d80028fc30cac73a40ad82e202b20aec16b02b91e1e0bc878688f70cbc23d475182e21d42164c655059119de1988676843b0cac10e406d897201b2069c17501a514f620d853c818305e406040bb82f202ea05cc179017102fe0bc80be868f0cac1a340bd82f202f20a5c17502950e9619783a482cf05cc0b3416382e6058a21dc331087510e61988438886f0cc421b434586560d121b0c32d06c10d7e196835e887b0cc421e443f866210fa1d0c32f07410ea619783a887470cbc1d143a7865e0e9a2adc0cb0ab505960b9816488970b8c22546f9842e1b240d946918626150434886f88ddf1bbc18947df86261bec37c46df842e06d4364c6c90dbd1f6602480b100e51f5e12a82168cc7198c001408b814a022a343c7350d0d1dbe3a6876e8fab13541ca47d384da04423dfc6190e6210ba368c6d10c321bb43b947b98f721efc04387ac8f7b1d843de4685829e007c04680031d161a123e5c16d050a04622eac5d50abd1f0e294864e8f27106c28585568b4b19542d24787884602f23c2c5df0f07144c31f4781852e176c305477b85a618d2378c5430a8e0f92330c4b50a5a172e20a85568a0b1504330815c81530b3432881ef0b0602a437885ca8697165c1a5414182e2015428281408c6f05b416780530281172e32884ff0b9618da3bcc0031d6204aa3bac5b30662031c22e843c88f7012c1d142d182e20a2425882d101590a1e23d833e833f0a1c0cf476387961d7e02580708eab1d54347c7410d1d1d460fc8411015519e628386790e3218da39bc48d02151c961968377068d1c663be86b18e821ac238bc5af0abd1bc614e86f08e070cb42af46f3865a032c2d98e708dd30ab40d946e786ee010236ac219056d1b2e16985070d8b05b40a046b58ea61b1234cc7630d311abe379831285e305bc178468b8d321d8c345469f8f021ba234ec7410d391a36026800a8207040c775467985a6050233bc0c7087519ce2a080ab0ce21cf2330c6610e6d19c6339868c8cc31e0435a465d86560d2a30fc42b1d2e084a2e4c11b018604322d3c1a5031513ce19584f28b03133c0e244fd89a60712279c469069509f613e8180895b07840ca44a982da1b9a252c33d08f709f40bf43c18ce61d421dec1ab032d0e16008833c86c7012c00542f1815e0b4634586710d320462164c1f90822169a14ec7770ee90a6600b83410e0a1b0c0c1427d8d8209ee39a8702846f16cc2af41e38cee1a7a0e2c2a91d310646217815f80061c943a6866282b739cc3914159800600dc32b813b8ed219e206fc48d1d6d0366267842c81a7143c0a540a985e209f418940a7814e0b1c1618864814f217c168888280db106c3af402d8c3e0502015c02d005200ac05380a902e201e4008800f004a034c0af80d902ea037c13d815902761f4c3fd807f0ffe1f5c20a815b1002160425285450a9612d425f8803101203e41de87f7100a0a2c3fa85c9032213f43fe83970e2e0f8c0368187194d04ee03c813b06460c5c0f5413b851a056403c813b0ef611ec0e2807d01f22054279881c838b056409d847b051a1dec14d8293063a09ec0b887df0fb21fb432981e30fca12b42e4823705921f540e284b50fce0e140c841c5882a071412e87e7077a) (ReplayFast.packedGroup 6 0x8a27afc4e5074d3d762df82269eb70ec41c84287802e0a1a7acc04d0aee0e9a7abc45d09393d5616e82d7063a0c5413c892909393d4e065848f0b7210ea7a8c29b0c1d04fe283829d1d7e18d4156813e85070a0c2e3816e9e9f027c29881070602058a513c3c9144d165e17285970c813d3625a84c102193d2e0a180e29e93125c75b4f4789ca16f41d3800508793d161ee83469e87142c288843c9e8301d40388205017d20962a5814508ae0a5607480e5052a3baa15ec01f1d561f3c046882502010aee15d831505793cde0df8f369e7f3ccc4744f3d824a220a13ec01704fa0cfa79dc1a5032d25360e081b0910f221c46f81231299218648c8861024622aa794cf2910c122b642088ad024e229a3ebc1e10fad3c461ca83e91e223ada79cc2ad03693cde00788009e6b116c32e4f3392aa048c4494f3185521b7a797c1bf0e8d3cb6246843e8ccb031c3324f2b89aa0ab47574f29824a22aa793c26d02113c96268842c9e471c341ca4f21802e0cf278fc6230ded3c76222833e9e373a441094a1d943a0e4a78cc3ab00e93c5e39e85848d0f1a1c0464f1580960f2c1d24f1188da10ba787c18503ad3c3600b83409d5b3ab41c84f09834a0622252c01709493c1637f8e73035d3c0e1988eff8b72157a77dc0171d0d3bbe33481b48da31b440da4eed8ede1b32774c575065e157a469c8d30e013b9e393827b088a0cfc771c9b908513b5e066843e8e831d043674ecf899e10ba48fc91f0e4523d626788f49d9706940ca4a2d8aea012c1e883a494530aa437c4a278aea0e92148c2910c1925fe05e80bb041201124abc14b05be039a49ac50909d9243e17181da916b07ac0fe81968c770c140b245ed8142026c2ebc1ff0181174e0f0881c8b070e242a3849c8ab70ec41a083930882131421e443784aa065a1b6c66903650ac60cb823f83c2095436f42398ac210dc6e983b1145617b43f78935047208fc6cb836d03c206d4482801500222e7457d82b1034a25fa11fc935076208fc729855b0d9a24147488011042a2bec11585a68ab706cc0db8eb286db06540cc81a30b0508fe49a8565076208fc36786cd0e223a441c8892b07d2037c646423f945a28a40da81e1032a06640d2825506da2bea11cca2b0b7a0a7c2e98d97019a08fc49482291e0e08e42c1863b12fe0ca221bc7ef0bda0cc42de855f145622d448786cf0d9a1c447488935086e33cc2eb855b191a24ac6cb80cd08b6255a2adc3310196123406f855b00160d8404b86ac8baf28ac2de829f054e365c0668929047208a42eb858312ff07ec0c4490f8fde28ac2f685bd036206d40db829f031206341498cf3054e365c0668583045122d60f084368c7706542c1c1a10bad10de51585ed0fde17ac49a81950332068c0d08255086e394c2eb8d970b061b34748892d19e5160e2c18b9d038206cc2e9c2a719e5160e5158cf312fe1f9c15386d903661cec2c1839107d23adc1af848508fa0dcc2ab84531075160e0db818d04560eac2c1865d0882174a2ebc0cd047e289a21bc5bd066211641a4837506e6175c47e85e1086e18ec48744478346098c0cb436f8a6a05921b6c0110762085c370827b0e22199c1c2834107220e4c00c836d06de111c28f88b49d870a6c2eb4ec182c60282758c2dd03f60ca2745c98b065139c64df8328967313141c94601888a174a2e7c6010b9d23de24c810a90cb2ce437f870d07220fa447b8eb6847f16fc11f88649be3062c0c4822b036e084c36481b09a630da45464c37882e0d7a082c531020a12725a9c8a516871b3c37087e696730cec1b2836111ef11b447b4b358382017a4e0c42b13730d9423683608bdb15842f68e3c92ff1c4c336870f12bf3a443f3495b882610123ebc7d70331256615386de92af16f421e8937098a0dcc40183948fdf1fbc4a5c5611aa125261a084410879251e008801b0cbd25162b08d3092870ec41a04941803624fe32f88f30e1a23fa49ec21712733a4433149378b7a10f421d847d11f91fbe3f789358aca24ce2b08dfe8fe30a9c66747ef837e1fc42b089331ba60ec400b87ee926715840638a2b08b616f421d843d08fa23f4497c37306be104c1a2492d854e085a495c25b042d24a606682268fe31fc4493c5611c7924962b08df092471af448fce73036524560d986c90429244e1bb8360922301c40fd82e303ad243e2428556921b131421e8441121722a41a04909818e115c21e49078b7a031c22d8677087a0d1423e837311f92416367827b0e22240e19e88ff900a0e4247ec4dd09c2155a47dc4590cb923e62de843e91ef10ac391871f0e1a1bf41c88805067523d676c842e91e722a419e48f1872a23be76b842c91db3a4410b47f589a21fd2343c6870d9d23ae0af842a8ed306c43b486ce91b70dcc1af48d9801e206246ac7cf0201234e74e842e8d6f1adc18948d187d2053405048cf898a0e5245ac3f10e3a1ce2457cea3036122a637e8002914b1c9c38888a189a20e4c216889f8756110432e489d84a2169a2f6c5610bd9226e1b88a86830f06940c345ed8bda15946ff48998d9e06c22f6c7f1145617b46cb889919e613443a187230e1a0e4c1da8b9d048a0ac40d0818a856309144ec82b106ba063244cc5bf145611b423c8c8d019209b43fb810d1e0e065c11282af052a3bb22f6c5ed102233ca44bc0190ccd)) (q (ReplayFast.packedGroup 6 0x5cc463816906420c9c0fc841102a6045416582cf026a24c448e82f1005e3c3c480415382ee20d40bc87bb02e6231c0aa815105ea0bcc08b8921127604de017818f120104560a9841103f21a4418981370d1e1a743a8814f0229054e0fc815702a60c4c34e811482e3077c0148177106a05c413f82ec83bf00a42aa83270caa3fb20b8c0290b8e0a140b88177106a05d443e81790f7605cc4638f3d0aa60c940b4831308921a7414e81f7120200bc303894f03be183a0fbc0290b8e0a140b881790f763cf435b81f7082225422e3c173118e0bcc176c14112750a160ba802910fa05cc46383210a9e0b2c169893105da3cca0fbc177106a05d443e8173118e154c0b4831308921a7414e8f5103be253c28084af0d22054c08a41df8b8a176479985070c6505c60bc87bb03f21adc4a8402982e61fa40b88123005212ac25888e311ce067e2a4831b0be6193a014c17302e2048c0bc87af058a1fa40b48029114600bc0fb82850d6e239432a84110b8e0bac45d814111ce15bc178828503ee00bc0b9817506420c9c0288053115a04640ef869b02f61ad40cf45c7850a1a7a014c17302e2048c3f4802904fe0a2445d814111cd0bb62ed86428283152418d85f50c9d00a60b8812302e600a417682eb1162063c45d402982e2048c0bc81730f5e1554193802903f2224a014c1710246235c0b982c51e7a154c0b487df0efe00a445b814111ce3d442e285db1fde18cc474414182e2048c0b98029116e1fa40bc87af02d2235c16286af0d320c4c7e086b711ca1ac43ef872f0efe0c842a785c70c8617142ef88e10a02009a014c16902e2048c46b82c50d5e1a643f488910231009e08c8141089a009c01488f28b8f05c416281231e7a05cc0ba8321064e3fbc47486050c66171c2bf88b71e1e22b27e0c0310231235e0b986550d6e2392448c17302e2048c2aa832711221954449c5ad11c922460b8817302461fa40bc87af0062235c012822b058a154c0b481750aaa0c4c3588141110e224477b88e0912305d40bb844101d51d9e23b842e8ddf176c2ec80ea8d3f00bc0fb8fc1023105c62a7832102ea05c444986410c8616c43c6825f8c3a157a0b8c17302ea214417787e9058e097c4488289096219440ba81790f4a15240b48555064e0c6c2d6888f03f21f7c3b3869f02e217ac327469f82ea0c9c2aa85ad0ace223a12fc5490636193c163865102e605d442882ef02f21e943f481690aaa0c9c2f585f510ea03c413f85ad111e07e415386ef0d3e097a79ec54906361844326488182e605d4465812511011f760b981751e791f260b9817502ee1f2409287dc9fe3224409188e69fdf048c28388e88fd305cc0ba81770fd2048c3e84f1f8ca60a242588f1f02e13fb62d689508d6f155419385ac82bb03c413f86b702b93cf679e88cc9fd70f2c78a83a70cc21ab41a34fe98ac635427f3c35f1d6e0d942368ea09e473c8c3914fe58712108420d85a09f1f06f40bf45dd9fbe3e3a232c2970bba183a22fc45f08ca155a7f1c3c9074d3f860df81b29fbf0d8420a8eb69fbb3a8c0c146878d0e06d25a6c1dd09a62d327edc5730b6218e43164fd983820ed450e4237866208da7b9c0111ee53f5e36e8723042a10b41158fd5888203a27e9c3cb07453dae17b818d1ed6062a7e8c3750e7d1cc621687310c2d3f3e5138527074d047e08f803e9f9b15542a783e102f205d40384fcb82f205dc0204fc988f23a627e3c17902e6026a7e2c17902e60fec04d4fc382f205cc0ba8071072e026a39bc17302ee032c39b4fc18d321aba7dfc2d30c653ef6192832703553eee2da82249f73110411580ea9f6f18a43264fb586e20d9c4b74edd83523b7402347db85261f6a7d9c1d103190776269842e83b3076418f81dc9edf00841f6868b9ede197a251c045007e12d42118556822f0a2425881170d1602b224fc4a30a8a127a7d8c32b065a3ebe2aa855307013b86144816e85f703342e08fb104523b8417d816509123eba7d8c5c1019a0c0408381651f5f14ac21f4fad89a610b27d5c4b909660d827d4c4ef09da149c7d3c4851d6d3e962a1854d08093e8e1d383f307f23d0428784ea9f43073c0e4832886bb071c1ae4ea188563a8419f4f9f860614bc2fd864e9f3b0fdc1ff83490aae0dd41b04f9b9e9e3ada3c2c2e10f091cb602481e90e5a0262330c04d07f60e921a4c32d06b619841a38511069130de7be8c370b550afe1af8eb7096a0e22100c201057e3df41af4f998aee3be21a5c34b0bd13e5e13981989f2b11dc2154f938a4e101a7c8c27503313e3e1c483609f1b1434320428b830e0a2c79d4f8b818e03927c4c4bf09760d22330c6610a5a0d2425985568b9719741d383470972149c28485ca9f0f0d7c75b87938a4a1e4a7c2c3b306793e0e298863a9f03133c4784f7f8d521c4a7bec4210b553de60d28f789aeb35d41b48d669ef714442ab4f4b849a3d2a7bcc18905ba062a7bbc49702193dd6299864c9ee70da419e4f718a66193a47cc4e511f11e4e25a87928be30a442f8855e9edf1c341c84f6d878e0dd42ab4f6b851a0b5a083c301020e14c40b342d784060b5c1944f6982f205dc7b44f2782e605dc7934f69834a00fa75ac17502ee031475a4f6782ea05dc06280e49ecb170421d4f638b36167417085170c7d0afe20b82be9ec314c40b0462b8c56) (ReplayFast.packedGroup 6 0x7e425584ca805f05cc0ba8115024600ba036c327063607aa017cf3d02ea045443e89c9054205dc0ba81150fa201b40bc87a5014e00bc42e80ad05da0a24329887d02e62144177878d004e05a43578623050605dc0ba81150fa2217405682ed051212c4190854f0c7e171477085610c0502b60bb81750aa61bbc7a840a780da029c0ba811510fa05cc42882ef02f21e940138553064a05a4056868f027e045c176860b026a1e047ed887112c20b04189411782ea05e408a87a5014e02b4347806d10fa05cc42882ef02ee1f4401385530a920c940b4831b0ca60a2408b831301da03c407982c3058221d4446886310e209e424e858d0436077a09fc17502f204543d280a7015a1a3c0b9885102ee1f4409f82ed022e03c407988750bf6223209fc06d02ea045443e817310a20bbc3c6802702d204d409f83130586218c2c685ef0abd04fe0ba81150f1a009c1418960826b05dc0ba81150fa209fc0a08874824721440bc87a5064e0c6c03c807d03d621b2036c175022a1e342a4831b00da22247b8864d0b6e0a12036c175022a0c3409184ff111605cc4e48503110e14e443e82c70ca2029c42882ef02ee1f440bc87a502d201fc0ae887502820bb414486570ce21c7405680ab004a00c402888850a7a01b41c5834d07dd048e1868f3d02ea045443e82c70ca205cc42882ef02ee1f44013857b02d218d43bf87df04fe0a241678874814f05d408a887d02e6214417781770fa205e43d2878d1392009c2bd855302d214fc29d840f0822221c26585950b12164418680a71e7a18d43bf87df04fe0a2443a85f105d904564e48115027e048c1528134824705e40b989c9022a048c3d7802702ea195432884cb11d216442c988df00ee01544ae413f82f205cc4e4811502461ebc013854902ea0c6c0fa81f9115a132c2c585930c9a193c09bc5b70c5904d60b989c9022a048c3f4813504fe0a2416788ba826b045416281690cae11241e0813513920454013857b0aaa0c9c2d185ab099504d60bc81731392045409187af058a009c2bd8175081e104444384cb0b22165418688ad00a604fa08ac177106a119417684b10ca60c3c09a81790f7605cc46389c902d212ac4a881f9082204540aa815105ea0bcc08b8921026e0baa232c553064a0c46266860e861f05dc41a827f05120bac167c14105d90b2e2de855e826b2724013830f06220b3c09a82cb05a6247449889550b26254427d81790f7610440bb88350aa60bc425784b1129e119417644fb923a24c40bc87bb02ee20d41928327004a00bc78089008593104439a82c8877f1c541df44cd804e3f6c08744cb82e605d4447812311c912ae2aa83270b550bb64e482ed12a50c364e4817302ea3cfa176c17302ea3fc2175c9c902e605d449d88b9024a21ca166c04b074d0a761c08040850b009c2b9862d050715cc30d42818b7609bc12fc0c50451078e0bc817303c507de0fc85a283c7001c04d41df8662157a0cfc57500960f441d341718aaa153c197832b07c105be01481b082af19a40d84153809a05e40b98028821f152418d864c804f009c4e4402983c20262013c15302ea00a4013812902e6049c0b788430a9e0c843218857058e13e408781790f3a1adc429841103f219540bb87c11e7a15240b48555064e0c6c327864d02ae16dc31686f50e7215dc14e86710c6a15f42bf884b115a0f940eb8051030a02bc017883e82df009c0b980290252049c0ba854f0642190c42b82c709f2043c0bc879d0d6e214c20881f90caa05dc3e0854902d20c6c140864f0bd6055c37b86910c460bac1418845028221520abc17502e605dc0ab87c082a7043c0ba8029004e04a40bc8173024e1e7435b8853082219540bb87c11e7a05a42e2815310ae13e416386330efa19d40abc4ab0962213c0cf885482a705d40148027025205cc09387890642153c32085b104bd043e0148027025205d40b981270f12152418d851d099a132c28f884f02a62132013c17902e61554193810f0f52055c01487c9004e22040b98175021e211c27d854902d21554193831b02de16b432788c90bd6159c78f416f805205cc087851d099a132c28f88c5118205cc3c785490636054e327864d0bf2054c2bb855e82a715242aa840109162852013c15302e6043c014816f03be009c28e817082a705cc0878555064e19540a941df82e6043c01487c9095605c60cf88c482df05cc0bc87a90aaa0c9c0abc41102a5009e014817302ea043c42384fb02d219d437a85410efa3afc39581e3004d054e2d688c8804f00a40b98175021e211c27d87c91e7a154c19280270b8a183a013c17302f21ea40ba88470642153c7df88cd0c8617642ed88c311660a041658fc1004d043e0ba8029024a1554193810f0b5a21fa087c029024a15240ba831b0c9e19342f5810f1102054c27c88830c3a055a0a9c0290f9212c4144817902ea04943d0841103f219540a9852102d20c842a783271e3e1a4433a856f0eca21640b785c50c861f7405382cd1e1e21ba087c175024a1f240b981770282067c439810f01e226c20abc1750f160c842a784f909ea220c43d85d50c85054e0bc8175005204943d087c9061a05540a882f505e6219c43986b7028221fc4408411022e00bc0c78858805300a42aa83271fda05dc014883502e2254c258828903be05d443e81790f76)))) (q (q (q (ReplayFast.packedGroup 6 0x223e062888e92ab134474149538ac6365249cc0c5127123161d888c4915b22b406580cd1849253e45980cb18a124ee0618c4c9273158c6c0493187561f62494c5631915248606180c718b90d4e3a18353072924460618c5a91a30784468490188ee1d0a47fc1bf0d930a9c42186c91d2523a60808129042d239e15481b48faf1b8c3eb48e58ac633ac0658c2c86ab0d543a148e3818630a2470c2a70b95237e153836c91af031c0618c3c91ab031c70b48cd818e3522465c5631c9923263938538918b134476c88c09187031c6a548c1888a3c9245dc0c71a7122e62b18e2086a311141a848b7838206ca459cc8101923632458c013037a39da456cc2b019232ea451c53502c5224e0628cba9123158c65e488f81863122446c5631b2d222e13b880091130eec4854887854e0f12442c60b054e21621a8c35706a23a82441c03f0f0e0112440c3bb11e521fe2b18b9c90fb3a5410a487b854e21e636786e10fad1fb60de87ed054121de119853890eb031c0628d6490e704c435386e090e30a9c2f743c59d96069415840cf800a0f1406783a490df158c640486d803a008c53d428b8516061c126832890cf07840da46f7801e1bda3ebc7d70369218e0df86c10d9e21763f68e8890b31b3c0d948578042199a42accd3054e35ba146c199051a0652429c8d50db521461558b4c909f053c3ef4847804219aa422c5630f51210e15381b2907f158c679423f832e08fc0ca4839818630c23f4c22b03011f7e75587cf011a174c08045df803a177a3eec1950fa3066414681aa8f93158c57d47c18ac6374a3d4c0c319191e960618c408f43030c53d478f8186310a37fc041007e0d940cd84a48adb15b42528f210ad61bfa301c0f51d3115b62b685691d12180c2c2478b84ee065a067c005016e1e2c06780708f1b158c6b3478b816e105402047898dc61dca3c0c56319991dfe2b18ac48efb158c6474765804611dc265451d86d2111428e833e8eab158c57647518ac6385239ec56318bd0b2626882c88e73158c53a47358ac62a32395c56315c11c862b18aa28e3b02c400289110fb11bfe78b86fe8e2b00740118a728e03158c71e46f780361bbe73c88368d7f07fc19446b5800a1ad235bc119003622a235ac0b11cfe026c357c30502c51a7e7f48d348d3b09bc400469b9d261b6436e86b91ce6060425681b48d33158460546978d821a3e13d871111fe3c8233cc27b0e4e19d64e0833e8ce307ac0cc4657891a0d8232ac3b1127d190e1d483a50a4a1bea31ac2dd03ad18ce12982df01c9018e25b84b501ca018c0204297852e183a311c17502f201ba30ec133025d186e13781bf1001182e01186668a83005c2a0460784de064a302c6310c2d180e39e86bc8bff3a5c21545fb81aa01d21ebc3d7016e01ca2fcc3df0be7051403a45f1854e1b8c33580fb042d17be49c82148bbf0da447945db97f611145f945d9854e06fc2e5c80104aa1be2189c3c50625171e1fc8fa68b5b06643908194877b0c5418f831d04f20ef21bdc37b06c116960cc81fd0355168e7638edf0565165e0d481968b2b18fc2d04593983615846084457818e115c0a280e88b2305dc0ba80e28b1b2f8c2b08be88b170a9c0da458984aa064a2bfc1811e361afa0e9cbfd0ac22fd20e5c1d303960ca22bec565183513ee06684fa8ae31b0c37184368adf05142354567846610da2a0c6b90dfa1cec0c0833f0ae2174229fc50317f114f626882a71d3d14ee26883928a731b04290c6e1086f10dc0c0451d8e023a747ca45038ac6304221bc19b086e084a27fc0c509f709bc112434f8e521c14215834f067d13d65ed844517a913c6066822489df0a7c09144cd8a1214441d344cb8cd61ca43a144b189a20e5201bc113006d12ae119818108cb1ae436c8e9288931344747440f85520f3a1f7c2a712723a4a1e7c1bf1fba3f821e0c46d04aa17fc2fe4313879e155a188c4eb004d0c3e119830d8556134c74f42f58f260ea2168c4c505a10bbe1d282ed9f0e0ea2175c02308ee23aa168c3ab074d0b3e09981b700e90b260af842c858f12dc7ab42c380963faa160c3731ed90a962e583a483f30b4c33c40ab83f202aa0f9c1f30b490a860098f8e85130f247e74285800a3f0a141c00d107109fe2838fbe843715d47f141f788d21cfa0fac5c11dad077e0658f2c82d3012c7e9415d8aee3d7a0aac0c91e4d05462bb8f46828301347e2413f897e3d4209bc32b1f1104d60668f64824f145c2cb41258b8239f2091c5c1125104660088371067d02ae20880ab0eaa07da08bc4f10a8613ba018c277033100be0e88188804f152418d8027005e19343278573026d00be0b98175139200bc0188129024e009c3c48283021d029e08c844d0e561a5a018c175005e272408b81250f92048c27b84f510f600c44e4802f022e04940ba81790f4212ac43f80a70f9204d403c807d00da219a018c175006221e209ac17902ea1e8420881f905a100c60bc81750f42154c2aa802500623bdc43b412382f205d401789c9022e04943d084ab10fe148405387c90962194c013857b02d2159c1644117804e05cc3c785490636193c32681158ae63be2053c02f1392154c1928173014e049409383111195029e01789c90aa60c9418880a6815b125c1b040a782e605d4440812910a900be08a802f139205d443e81790f4a) (ReplayFast.packedGroup 6 0x5c461840f1282317c36086cf03063a24119819b1a16065415481e1035d2506004855f0b5e00142228c8f018625046058c30881f33a46738233081d17de1628017037e2384682872d0bed257e26982ab11a7007c0a78e8f0cc50e3e268838e8e5b30a4162438f87620b1400b872d07d20e3c384870f0dfa3a7419e89b9085d1cb61af8eb706ca11b44698f208bef0b1400b85f71fce0fa439682c50cc2339460d83fb178d17de46185f6928311145e445f7858a06fc002866119ca306c2bb8bc707f63adc2fb84c507460eac2b68cf28bef11b422284410ab2005c217871f0d723a240c1819b0456065c12a85f7038a179473448c38d8a0b12433c0c51b09213e06187df818a3152343c0150ccd110e0628cc286771a5408042ed9296356a162c2c505da110c461833b0f4a400c5ec82a7029e1a1c6ae84d302621a9c3b886188d0f007c4f08009000a15dc7cc82ef1ab60fa423c892b109e1b6a176c33b000a050417685770886230c16283fb1d6e11b400290031aba0a9c0ee8b4d0e46053473988670141110e1628cb0877314547a042c591860cec1628940876f39cc0db8842858b031480884250666299c761900d07d20fcc1628d971fe22bea162c9d920220b1400080150022291c55b897914c20a9c0a7823f0ac21a1c0d08b0d03c2066413a832906ba217a162d011058a2adc530801f1fe50b16808800500360dc4440895f029e3a5c35b89470cb61f7c1d583b70772110c3518473084e04b40988133058a3d044c8802c92bf006c4af8be6a01b40441998a67201a00440618a78a01b40447d380c31f23315453c80191fe53b0e002835f057e15342a3855508360bbc1d1857709d5299e0a08a66928325046794a67800a0fec176835f057e15dc32ac54d0a8e106c32a49418cc2404454889d90022006c1b889c91152046419e84450776340c59f8eb3036e0d744a38e730ac206c468281e11f21195627583a28677230c8068655067619821c2c0c314cd0cee461900d128213444aa87090dfa0ec43878e9d067611043a288c5202219544118365070a3b0c3d04941a00e195680980c50caa40441d889411f0e2a424a0c9411519195680883b109a223144aa86550e121c3c37e87451d3a0cec22088231d862ae67e08ab8a02f11e40c85013818a33946c2900fa022403c809501580221ada809cae500223fce33186671fe517fe23c85ff125540467b48f08a01f006c572500d9962230c69f900b9f82400a4a0c0111281402600f884e8cc3030c61742f5800a0fec1af8eb708da0bd40ee85771b510bd60a083fb05ea19827f5c7231fd61ca2803c0c318f124ee062893a9d870944759818b036e161c31785e70bd216bc7614889802a2222802c0c3188d190e3218eb6a007031468d4c238186308a7fecff11ff940060618c849fff13541c94ffd943e3c245764f798aee1a0a784cf791d9606947848197031607ec17f87db0651240e1d889029ff734fc3f78d5a9ff3106c15f4ff7826203d410b4ff58fb63ac27f9ce910d9e1f9a4b0c5fd12c23ada461c0c719da031c4618f7f018632147b88ff180223fbe00d895f928e198c739895e9fdb00643354feb9ce61b8c3f34fe38c5e3f82165c57705953f8611585e69fa70a9c0a788be9f9f030c7e2c0c718d13f0e61380cb19ad253e2b08da69167253c06688b29f830a9c268881108da3adc1f487530ba63aba7dfc2670b2d1f5e33687d69f4f030c5dd4f8f8ac2326a15ec2bd042d24b6370892c9f0f00447c34f8986c204fc2fe4f8786e2006c4794f7f818a36427b8caf1078a0a9c67646558022006c32a4f6d89aa231a362c6c510c53a060df81b09cff0d944a1c3ab1d2d24c60db89308e5b3d6c7408942823f0014058872d023e39fc0e581e700de050c194469b802e08cc34d4f658d861b8c2b3469b854e1a6a7afc3b30d1d39fe05880051cfe02641ff81628e5f15ec1d583bb0e3a2d62362c3b10d1d1ace36286b30e5d3d5e1ff83f70aad3d4624883ff1d6d310e00b8c429e8f007c3334f3f818e33b279ec53101353cce119853c87bf111400b82330a821b6438f83df00053cb61c98f7f02610f7e21580fb0425051600280b1028a0f7c038487390e6085a38ec00501621c743968099114639fa78dcf1b1e3d3c8e2688f2311813c7e2688f1e9e4f13443358f1f8e521c4c4144f1b8be2204278bc14f054e04c208fc1a9023d3c3e09980ea9e0311146454ef7845604cc21380eb022603fa771c177064205d4192825301d53b860de85ca9db30a9c43cc66710f13b5e0df885c86773b8c19d4ec7800a323a755c0c519813a8605880709d2f007c4794e95826203e410b4e8f8d4a04c2741c25512b10af615e86da9cfb221c5704e77878a2b82145c3c514b1034659f80d11521071e0a78b7481a33da40d28ecb032e0bfc06881eb051602c408f835c81a306940e381ff030e034401f4e3d910e28f270ac2a71a05323e0a082ec991719ac640c7290e0a19d262fc00504f61c9c78682d1085912a60a7801f054e199c32f87790d9e1b843518843042e085409881c1095131764f082ed17b1310e00f86670d9e30aa254c257098e12a2615c1bf108530a600b85d8983706fc605c017003e000c32f86b91ce621722b6c1bf0ad92a8e00f866a92c30c0c7ba495d89060d821bdc48306f50bb633083fb05d9)) (q (ReplayFast.packedGroup 6 0x83415d8005045e0a9c43d823f0cc22bc41bd81a7079a16ac37d84eb0a1a1662330c0111031035611780a905a21a4400a80170022198463d811701da083415382bb004e03545a488bb1a9e2a8426a811f10f62f543acc6a70dd7053c09840d5800a404457b8a4115be13540e88fb310f603543888ec500e919863488011002e02a40d7866111991ac605481af1c811a4616880a90d221ac463d8117041a0aec01386eb15e20a9c11780ed10f608fc333819b003e352c38e81bd05423a8c421471d972e047c60446eb845e006c76c46b185a208bc7f780a91ee11a4616880a9035e23540d7822f0d223524076887b11b2199c3478aef003e0eac1d98c070e3a2e52348cfef0cc3404457742d181523cfa0a2c4d111de14ea054c0a9028a0b44004855f0b5e16dc117820d000a0a9c15d86b1002a00443308ec70c860fcc1fc869106f60f3437d84eb0a1a16642cf8207186d0f361d38027079a155a348c69114662924526814f088a3b52330c6b1002e02a4330822e8d6302a41538009028a157c2d785b7045e1ac43758ec70eb21e8443d86a70e4e199c5ef801f183d1d663ac8445190219b43718aa30fce2f623acd01110f63d1c5ed46eb8152051435880090abe16bc15387591f821e8471746b18012157c2db85af054e08bc7e086b10f1e1bac3d0c4451d261b8c640478f800a1bac2228c810cda1b8c55187e718b91bae43d86a70e4e199c5ef801b16251ac6358822e85a300242af85b70dd60b443d0822e8dd700242af85b7045e06bc3c780170dd5051611780a9028a005c3eb85750cc3198400b87599f821d62330cfc10cc11f5e00887d705a3005c80882d08faf06bc5814145815208bc00481451f3215d43d0c1af10f61a9c393866717be398a3c7c87b0d4e1c9c333801b17be2c22375cb031fe2355a0a2c22f015205147e086eb1c651d668088d3e8dd721ec35387270d972f7c33346b591b221ea358ce3315ca0aac269825c8cc32b947f88d3e85a306bc6ab425d8036251c331819103731a8c7488e94828b06bc2b98f1b1c5102a60dc8011002e005400480a90abe16bc2db822f05a2051433086b10c861ad41bd86cb033e09742628cb5085a1ca415487d68d97404459846b58d2228d2358c0090abe16bc16886610d6240446584661888a32cc8088a92828b0b44004855f0b5e16dc0768ec71ea2198422286b106f611140768d07167e051435a83e91eae3e044de46b1800a2a245408a3510ca07447d983ab0bf519867a889cd16822a4c0a2837b1eae1ad20dcc22f015219840dc4691800a0f447d146618012157c2d78ec70cc23204335801f178d19862228d02837300242af85b70cc206bc34884451fce0fa46838f81137a06e467146918012157c2d781af19fa27340dc46618012157c2db85af0036198433583af1a1519d64788fe68cc306ec3358ce7075f111464041bb899e034633581ba815302a400a80170022034465842d1835e32bc8088a8e815308bc10680a905a231ec2ba81170576009c0dccc7b01da2a4467289cb138e341c26782a9202232c42fc8b3f023e06e20ddc1910e26209a0dccbc7003e302c1c28191127e06e40dd825904ae11cc23783af075a1a422fcc3b3037a28721ebc1b70bf109862228674815306bc0548260870b0aa449e40a985a215d41178ce5138e33cc26780a885a306bc67d40a980360aa44a386670d6e24fc73984d70dc206d40d98617042a02a410b42619a0e15cc67d422f85a2005c008822f11ae030c8088a72845f0b4400a8017002200243ac855f0b6e16bc117425d800a28b40e883d7033e0f4412e8074845f17ac1c2878f088a08bc0618660845f0aac269830d1f5a2dd411787230e521a8c371812f042e0bcc13086eb0d621b2c398478f8f1e40443d0475981860b4400b801112820e12330d005202229fa1c2cc2320220e12168c0c305a11806317859e85a332140618601001219842af85af0b6e306c1688c990c27111418742d1800a328422282330ae21ca438288c1085a3c341688c7e8c030024330855f0b5e16dc60d80c3119220e461984450466317c2b886e10eb21ca410a86010c2610b2464c8e3107230cc2678445046623242164661818619844a0c941186131ee0048114862319b478f42b78636153c19082b70621306e4708c1b0cc2030c6618c7b1d8e0834153823f18823e9c0d28f9098f700242af85af018631ea674c4451f5931ee7e08c3b18fe31ec2698ee71685330e4a08c3111c125060d78575128130c67e08c7898533d8c0c648f1899e0fa44784c1b801216dc2af8573035e25060618c92920719b43618ed68e5f1c1438989028adb249c723438f9b4e15846cb41af818e06ba17ac1bf058b0ab41b641af835e3dfc4a0838f035e0b1443187270ada1cbc60d82f497bf134c15681dd127703dc09842f5818a0bd45f3472f835e213a2b6c2c510c606bc49d80ed18362f7c46c80c5058a05ec557872f0ada36025efc0c517bd250675581af835e0b1400b894094cf031c6774941818e25024c8c3fb1d6d25062ec8cec91c3031c800472d84b61fca19dc01f029e0cec33141af8e5a06bc470825b058a1fce0df87f291c306bc3d4c5610f51230e0618c9c8c870014321472d835e17de2b08cf2881f030c64d41af8e5a17dc68282c5002e06fc47082c5037e00242af85af0b6e) (ReplayFast.packedGroup 6 0x2fd42ec801f1bfa0fbc2ba87171c012f7e08f893297b71ea470743df87be0cbc38b8e0a8bb71c5c2ed4a2f803e198c74886950882053c51747d789a613f43eb819097ab007c0804bc7854e085436e8e7310852a0608980e6945f234c3bc8ef70429271e0f08e828ba33bac2a5814a8783111411985d108560f04109475d86c62d1a2f8c3410eba17c438249399fee184a0e3c2ab09a6071a3c4c7890c2d24ce197868c9203013464748ed8c723c4a461c5651a090f3600283cc908b15942b18ba0838b15845bd411f838a211408f489d818630e212bc0c318cd047e08f81c5018631b20e2c2570ac6071467948219266383212bc11f19ba071641082570022005c0e2889d0ae615dc2b18e2112021c8c3868955160628bc7848d569043047c584889d04ae047c0e28577002e004446182a709a2071444e8573023e381c41083b112aa3cb438780f911d9230e6968a071e122b4212bc8c30eca095c46181c5113a15dc49c425784ae230e461811f1611230e0e2889d0ae615dc08f8e07054e37a426888210762271a44eca811186111444e81c5001215942b1855f0b6239625a4c0230201214e429892a91872f1c0088009038a2d2444e856317aa1a0c4614bd5913a1e847ca4bc785d622725a4c89d002e0baa44ec009038a227408f86831af122765408b49002e004408f8e0d054e17fc222889d1c152d265a48445023e07140048bd496932d2408f8a81178e34dc8088e030d6e2b6a5a4c1c5023e00245a4844517ab19bc7054b4996922f1e15385fe9693047c54081c500122d243378e109693047c1ef8e02961303146bc4a81838a002477c4a738ac633e2533c66710c5272e7398e910fc925160c5818d03460d72466c27503d20662461cab32022345a3dfc5651b4d18564a28d3683df194430a41c583de071441f46ed876228720f7c11f19ba07160e281ef11850976262819e83df0714062825d0dda00440f78d1f20222af20f7c2a70dda004412e81ef038a158c6ae83c516011bb60f780c5038a158c6cd825703dd09760f78023038a0314004801705d619ac33384450e521b04367890104ae36ac76b88cd0e2e09662b28dac84af008c76c41ef838a047c70741c584ba071442784770f7d07160e2884504b9071612e82ab09a611dc011842f038a0644391825704b200543518e7309ae04bc0da86e90c2e07bc3764613802a19aa12ec0c5023e35e430980c3055a299c08f8e0b18da0974008889d9a6a227456b425d89a6047c12e89cb1a69299e2228fad0e461ca473986e3042e0954403493b83c23ce2309c0c30c26005c08f86cb8bb2381a309c11f18da047c15684d314ce383408f82ad0012005c30987170aea134c6f4881110f624ec35386ca8c27184c08f8e0a8edf3a443b782151fc6185a533cc6d139b096c7e449cba0222b5a4e3cf2d01ee112249dc7230e521a8c49d866a8f7f134c15687be9357211c394494189a613446f748f189a637ba08fc425023d13d609484f491c7074475948cd919a15cc2ba8d8a919b368c2bb8d82823f031408f4675888a19d208fc129119a047c47184f5000a365c6c285751d8e2f9c00f88f1002a005c5b083cd1a3523c6004866b0e5215846d38c7b0e2e36a46748da49053082405f411f825206bc6ce811f18f60e3a08fc1af025223347558d9d1e3e1aa4076882909a20e2c15d8117004e36a408f82ad0dd62f9a08fcf1f0cda36a455b82ad2022047c0d9900b11df06f45b0482989a2004400d89470cd61c343948828900f201c79c48e38252330246ac42307112336094884e9073030c4d544f5835e3672054c0a909ea1584723471d91aa3532321c89710f517ee1e8859e879b07447d983d10bf504a60948643079a233400b82a712561b84333801f04b603b427a81af0df206f47208a230e3a20e2466c4f50152391a41cc2a7125623345784129825213d441c88d58ac2351a466c6610dc120e627a8f3f079a13d42b08ffc82530f3427a80a91a9a299c27a80a920223fc457a410188f2096c33181910d2a3a4408081291255190e2fb8642904f0f442ce46438152341227ac3cd104e190c27a47d781ea2142321c6fb002e06bc7e0864304b611e427e833b0fae38cc731883918391f5e00487d70aee157c76385b118311f5e0d78e2f0fae38a2321cfc10df6005c05486431c6221ec0d786a70e4e199c00f8bdf1842399441cc5751d8d190e0d780090c8615dc2af85b11ccd190e71587d71c6913d641383cd0c8602a40d78fc1054e356c12d8479125613f474c86db0dc21314393842b088a20e427a88c98ac2355227ac009000a15dc2af8ec7075216c427a83e9201120e669e8d450fae3502413c3cd0c8602a465886fb002e002441c855f104e3b1c68185b11a0a341c154892b178e3a4400f8662904f002441c855f117616c441348bb8df6340a41cc1af19f615d40d78cfb0ae6209e682825b08f233942c08d069033007c0dd47d780121e3a3d4cfad0f431c9c43d478f8ae619ba37dc017088a3d9464046b18c72179a348c3f91d6d190e1e686430d2211e412d8ff1054e24ac37c86e1036e1c9c759842b088a15848088afc8d2317dc321c3cd015234147f8840fa0222c321e6c7a90152103a1bdc4e9004d0b467c78c8c845f006479340d58a9e13aa054c0d50d6202a416880091f3215d432183f907e6))) (q (q (ReplayFast.packedGroup 6 0x87c0e88fcd036e0eac0bc81731ed205c4499814101320a1408f81e1004e0a7c1c18a0912e63c147b9438386420c6c06682b282e301b410f8f6900d20ccc0e88fcd073205c42a983830bba002c08f81af0e0610cc51046ff9f6a25d41b48a0a87330c8418d83990aee1bfa1c1c21f1ed215542a484070666154c1c1817902e628444bc89a706d212963b084a50f6e021c3d544a582f205cc3de421f80d2087c1d58321064e075c1e8858f0949087e19981b7075615542a7838b07c20f8c0e8858f00d2087c4f04c1f8a9205e40b985550802026a10fc21f071615242aa8327063610047e381eb032a066c74486c10d7a1c447398c1b872606cc262829f004d0ba650a85490a9e285c17485490a9e13a250bc3210636281a50ac5490642153c18d85bf0b82139c37fc2b9004d087e19687030016047c21a89db0252005c4f6821f100110d6190831b086912960db89d70dfe275c190831b094a0cb4381800b023e285421ac0cd086a281e1598026894b25c45038369094a067450b46ff82f205dc37f4c13823a118c0724c0b8e4e1c44788483b980e20ec7e88556980f1184233855697eb16ec1124297826e04fc14b818a97bf0bf415c4bdb8a5a1272261c4bb09852f563e18199060a0ca25a5c26f0f87065c0fe81988c7b069c0f38194851f18f47c6828f0c8107d632787c30a5e07d225ec4b7097a10ea27fc5bb09fd2d2632e8380945f082406049cd830a179a4afc2ad05523292259c4b30a26155a49ec04b09d923c6180810d02c123a61578f5c9147216c66a88f11bc5216e42d8dfb09aa335a42dc4d1099e3382412c28b0c9d203e2d585a08d7f0bfc35f45ff8406243a2f9c04b1d350a3e22a85fe82070a3c08143138096188c2ab83130be509960f3885a8477099411d82248faf110407347d381c6039c28a814a8f0716d411347658eca1de63bc84d109a6371a3bccdcf09aa36fa3b2ccd31996133c6644235846a32d465684cf195508d611a84d509a634e23aec5c1019a10f235bc0c90fa5195604c88a3013913c62e084f08c0716ec114451b8a36052a2ffc5b3087916762ce859905cb0b943c145f18a1212cc292855689f713ec39f45db898617922a1c3b3072513ee32e87930879132e39f834709663dea254c3cb068d10de26988d281173b34045442b85523a7a1efc25103150b2e20a865480c712cc03142bd865e0b2a145c32f1f310a261978f7883f3031c41241f38ca207e20e9c5b909f5040620581f281f715d4144403781f6158c08080fd01f611dc01b8011102239f201bc10101fa03ec011811f0eca0a9c175865b0882111433d8e2304a2062c73b80e703360da401b410181f6158c08080171aa1040607e80fb0eca34ec3b28b491c4a008c23b82eb07de176430587d70882388c70f86c10dc2389c2d7810081fb03ec2b1832f023e074c07e80150022002c02582a707bd074e197811f01fa005400b8363169503f615380fb0c161b3c23b80230322196c3e786e1101e23a207dc11f01f6005400880fd054e3f040e9842b171a083c145814f15ca0694765819703c2095415e442b83a603f47e080fb002e34fa0e9c0fd065a03ec08f800b0022005402581d3110e291a1efc3c51485074e07e832d01f6047c005804b03a5083e1968e7483a7005c0dcc015169d03f607d801101fa074c10784d10371083e4438ad083a703ec00b8d3483732d0c7f58711085a0ce429d40fd81f6004400b8015023e03f4107804b1c7903f6197875c81f703f407d8fc10372074c6008bd51c61074e0dc81d305e3158471842cd8b62084a0e9c2cd0372389415385ff088a388c2d8821303a50b360dc82a71c66134c4e68e30837306e41668e290bb2403c69f42cd8b6e084e1968ef283a7387c2ec8d3b065a047c0e98441088a388c00582511d66179c024818b04060b940ed41d3865a047c2f883bb1cea2e220dcc42b1802083415d8425022e03b47a888cd02c638cc26982ab0fae231c07b80f91279040631c81b881f7040415380fa83733f8421b410181fa37a207dc4d101f6132c32f81b90cc503ee268810102621a8c36e8723042e03ec3a1410181ee180a07ec0fd020210ac1998425023e03b42c9832f120201341fd89910aee15d41af84b50caa12742a185251cea0f9c1d1410181fa074c00f81011c19074e07e811f1266074a07ec2cd0856047c49980fd17b22d0c808866114c1083e19786b681fb047c49980fd0aee15d4254895f0bb2398a07ec3df0bb60bc400f80030d7203f412a8197033606041078a2e81fb007c3318e910cb61f3c32f86a30882053c19d80fd0426109c089822b1e1e04b22edc6fb023e24cc1978717183112a62ec8c1687bf1bec08f8933065e0f7c215caa319020a9c51743df8e2e304a166c3df17be0b342bb857517b62fe4703844509510b361ef8bdf17ea0cbc21282a7059a28bc2ed42cd8cc63a44153821704aa197c739866b0e52242c216842b0756131407c82cd07421de41f4819903c21a140d6805b16352fd600f801b133a2f447848a568d6f047c00543df97be0f7c2bb85750d6e257c70746b78bb22fda1efcbdf07be2fd2178c01f0cb61f3c00186b90cbe3b3455187050e52053c35b890b075610b4215833f098a11bc20683a107d21a1404481e103e206540cc819b04aa3a240c080fd00ae08b41784bf5865e) (ReplayFast.packedGroup 6 0x27a211bc5d30d4103c6063832106360ad414e82370dc61ec4078897d051e26da3b9c8d910b103c60bc817501e21d7c4c240f182f205d4078875f132903c6198802702f205d407881b700ee0ce40da81e108621b843b0c81d0d4110c6262839902f205cc35386eb12f6013404c43398732009c26286cf0d4e1bac346897a81e30e6401384c502ee1ba437c86cf0d9a1a9c74881311fee03c407c8667105a20cc19c843110611b8e14e89e913060a3e0258170846f0a74063832106360ad401384c5073208dc4f489f3136a005415688d3133605044f580230cce1b3c3748761037a274211bc399053a16cc01384c506421ec411b89b7139e0054371862f051e185c2ba87710e06182c4dd46e380a20c842aa83270dc6076c2ba85ab0b311b8e3db89c50c0315d42cf42378f620a7401384c5073208dc50187b900b21ecc30b85750c0101663b887730d4e19b4371812f03663fdc02c86668f73014419083270ec2075211bc29d0f621ee42ba82368f73009c262801500a20c8419381db0f6e1ee40de8eb313bd1ee61cc88d3134a05044428a0c8f6f0eec0e089188f670e640b9817713fa070437c88a701e2202a3d8c2a70552273a3d1c1bd03611d8e00386228e6f15cc195855e84fb066c1b2827c89cf031c27343918e260e4232dc55302ea153c0bb80eb08d6031c2c844358b6e17f21ccc07f13610ade2a4854f065e0cc4274416f8cb600d20aac11f13d901fe03f8155142d01fe0aa816e80fb05e40b9817500fe1ee403e891700a621a203ec07d010223720f1c017030105be0f1817902ea0e641bd816f00961d8c4f4817182f205d4311817100e105be0f183990e6e27a421a81e313da047c0b782b6886b078c21a87bd13e11cde0f18983073227b41bd84c501da05e40b9817502ee1cdc4f581410dce266c4b58019001a19ac394883901ca042c2208e6e8e6f078c4c187a313a21ec400687368f63078c4f6837b02ea05dc06180e5126611044cd89ab08591e8e190832502ea05dc0bd80c30b222dc407247379ed225aa034c17902ea01dc038804b00d10e660f1873713d6032c0b981770216123c1cc449986420c6c2728a0683c712640f18737019605cc0bb810904ee20f224cc1e3019605cc0bb810b091e12623cfc06d00ed187e129859089cf05d40bb845b01c912961e4834689331594518416f82de075a201c1d705160dea0b7c17302ee09dc0b781088803100408f82a7136d100615389be83c7078c1a680c3056e030c0b9817704ee042215bc5530a9205cc0bb88f683c7078c0ba8177018603942c88441045605cc0bb810902160954236861e83c7282421a840283af152415b416f8516075a03fc17902e605bc03f81e300b61e9c04387b083c705e40b981750f3e021c3ce407f82e605d402b807f00aa21020b7c16f00aa12920b7c17902ea1ecc02d87a280db01a47b4816f0a921554200806d064e0c6c0f589a7142225e43db8a2a80db01b40bc817306420c9c04d81e300920a7408a81da82df0c8418d84e70566009c2a4855500da21ac2458eb7080a0fa42628a1b072a1c4c33684e7093206dc0bc8173053a2134002816e90d7139c1bd44998b7216dc24c443582e605dc0618497021501b614e886b0b7a0cc40368321064e10d443585bd00da307c063884c90d70dec2a4854f09d215242a98155093a01b414e85bf036e05e40ba8321064e009c14f886b065a3adc4268ef307d200140ed807107563a1450d486b80da0a742df8321064e307c0038435809210d2426c321064e0cb473a843489cf3ad4034406d80d23ad403643998aca27c2036c325063601b41cc827903310e661cc837a880728942b08a1e873301a403685490aaa1cdc201883d0aa63da42aa8737070e0e6422d873e8733154c2aa838709ce0e642b189a2907b284c2b08a0a8f7b15844f747b78aa615242aa834d06d6100c1c383988e831c44467465b8cf6196a2c7c3ab1439139e37f89fb06d625b2252c17302ea21ac03e884c83af032c0eb44998a920c842a7831b056a139c01344359de6076a1bdc5490a9e10d20ebc5490642153c18d80c906f501a60348327064207540eb817902ea01c400382e9853a15cc174855e886b13a450b43a98e8206c21cdc0191cf220aa14ec5490a9e13b4142406987060c9c19081d703aa0f744e9858f00d2285414e896d001e05541d4429d8aa605e42aa81770e060a72034c383064e0c840eb81d507ba27dc034858f0aa605e42aa817713d20e6c4b680411f620e040058703086a27e47e089b687370e6c1c183270642075c0ea83dd13a6003c1d4c383036e0eac190832703ae07541ee89ad13ee006c33586670e261b3c60d439b8a920c842a783270636075c0ea83d1073620f4065837b85660dea1cdc5530a9205cc0bb832d00120cc4084810b04ee12621cbc22b0b210e0e19983210aaa153c18d817107c60e0c1cb84a487070e0c190832702e2076c2c7854f0aaa0ccc1f181b707560c940bc817306360e6c002811f0752026c3db84e512e626843ff8e8a8f6f15242a780c709d51eae15388d28ec309442c8439b8a9e1554199817107c60cbc190831b00160e6c252c02705720a241594433802a23ca1ccc17902e612921c1c171064e0c847b481d4850b009c190831b0571087e2a981750a9e05dc2c880e504a211aa0b8c0690666)) (q (ReplayFast.packedGroup 6 0x400f833d12f61c147b486c30542266207ec057005201b41e889ff075623cc00b80151ed2260206ac17902ee03544b3804113fe015c014806d07a225f400a839900d2050473f899681df200c04440d593fe0e6401483ab1f0e270a036c9ff00ae153c2aa802907ce154c1c18549062501a602b802913fe0e0c2aa854f00d20f9c025862280d303540148069073227fc1d58f6900d903560bc81771f5e03540208fbc81ab3ebc03489ff00520e641d5817902ee011c036c96f1f0e282a034c05700520f444ff8069002a263a034c399004600a44ff83ab11e627fc2aa855307023f2c37f405b850a0e6202bc02913fe0e0c2a7855507c61d8c17483e080ab170422e82470bcd00ae0a7802b0f5d00a601489fe80a7016c097402980a6005c00a8011005201544c08f6912c501560bc81750f3d00a6029801502f205d4014875f02e100a6014849900a6005400b83971302014c00a832506420c9c18d839703ae087a029c39906420c9c18d805300ae0144034801f1392053c32f80550d46075403680d50566009c26286eb043e10040aa40d580a60a24014406d857a00a2034c02900a60e641928321064e0c6c0348997009a05047ac815d13761314738805988ee0162034c05700a200a4029839902ea05dc0348005009a01b44d080fd133603942a983210a9e05dc23582470fa501b62bb807f0a920c940bc81750aaa0c9c18d81770932139447c8027074207ac203819906b60864020847080d300a4029815d1446014c0348141134d01a608f8053073203f40148577074e01a423c8477142627ac2db826f0c5501a602980290aee0e9c2628057073205e40b98059133a10bc0c88723003639cc04c896f1ed207843d189d480b3008c0c84057931e0e5c029c17902ea0164029879f12f9014e02c839906420c6c036805500ae014c077866b0cbe1c4c73989bd07261314013829f056606cc75a81bd1365015e02c83b31379015602b805480a705d40bb87cd02f205dc40680530f35015e0bc817302ea015c42580530f59015e0bc817302ea016c02b879c80b30164034802900da03544768eb30c261c4c0b9817504fa0ecc2a184c509a23ca43ba81bd13b509f60ba81771432275c4448fb91161035602c80690c261c4c0ba817704fa03ac115828f1162275c14080d4851f05d40bb8eb51f160dea140c9e31dc611144ed875d13ae13142a1427d80b201a401485530a9e11042358889066216f448583b31de6286206ac3b3121501a60bc817500da01dc4c7405980520e642a4832502f205d4190854f064e0c6c0bb801b00da01dc02c8069053e009c27480d512c60a9c7b489831de2048c1158f67007e0104220827c81ab0a7c0b98175076621842de8027056e13141cc801b00460a9c2a181bd03821c2439d80d51de625da06acf6913a227544ef8123059a0a3c140822b13c618bc4f285cf13b901660bc817500da01dc1cc801b02ee26244b88f6913ae06f402a80ef00b101a60bc817500d201b403b817306420c6c06a80990136307c0f083e9053a0ecc75784c509a2009c4c582b3019a3af214ec1e11d5903560bc8175005201b403b839900361554193829d1ed2258c1d980d5038216ac7858976853b05e40ba806d00ee0e6400d829d12c625a41d981bd01a90a760bc8177007e01040cd836502f205d40368077131e0ecc19e87050d862784002832102ee060411587d280d30e6400f801b004600a40bc8177133a25944cf8f69133200fc020819b06ca0a744d282cd00d225ec1d98f210e0a196c36187e8853b0e6400f801b12ca3da44cc8023133a267c481872e850b006c00f896482e3005c15a40f189aa234a02cc0590f3101560bc817302ea22ac42080550f4d00a64ff8029053903561cc817302ee06cc40688ab01e21b3a03ec1bd12460a8202cc17502ee1f1402a880c8053035400a807d073201640b88029134d05c600f8eee80b301640f0819904de054e5188561145500a606a807d02f205cc02680290282284400a839e81ab01f402c8399067203540b8897b050a261c011829d02a63bba1cfc39900463bba142c141053905c62a482850a9e24f40b843398a9205e40ba854f002e0ad4142893d00e10ad675a898081ab0e6400f807d02f205d44c78077036e0db203ec059053e009c2c885490a9e24f42768339009a0e7c14f80d5024608ac1cc807d055a26544d4801f1d6a22c415a407d845625f44cb807d1d6a26ca03ec01506420c9c0bd81bd03aa060c03e88130d79164602c829f01aa0334218c33100150ce64db82ad14050ad64f382ad13650a3e2aa8327101d0356013854901a9075e08f8e8a81e303bc333408b8116197a02cc687051e075c19880f106420c6c15a829d00b20e5c4c9899512fa0aa40138339036a078421886e11d262d0c4c0439782f205d43af4059853a0e64343828f0a9e0c84078863f06360ad401384c5072e28044db8a030f62016430289fd0aea16442cf822b036e2f1a30cc1bd0d910e5e14e832106360ad400a8399004e13143d8839711a6186449989a8872f0c94190839712ce3da430f4397873219843708397042918661cc8027098a016430c468786420c6c15a8027098a0e640bc817313d227cc14e89b50dc60ab400a88d3133601340a089eb00461a1c367802903690a3e06381d681e303c40eb415582aa) (ReplayFast.packedGroup 6 0x290c56a804b15c22a344628fc115f22acc1228fb28733004457d8407000a1ce43cf80110666122c2b18aad07321c662b08aba8917101c00280110666122c2b18a870732158454a448b841a1e9c39c879303461c64203800500220ccc15385610ac61ebc3d6848b07322b5a245c049000a0ccc5838a6515b60ec4245848d1ec229f4238814f0286019c2d188be8f5b1ce415381a103460044115824d042a1eb403647af854e06847d9875f045608543d6c6dd1ce6202413a8b0c8f4f101c38c804b000a004419985610ac62ba41cc8ad08f27126439c4769832e271c0ca4719802200542038a43000a0ccc38c83990f391c6600880150e31034e39c8407000a1da43d3825108ba1dd42d987930bce03a417380d28f4f1da4203800500220ccc57e856315b20e642b08b108f3f17041134769880e1ce400880150ed229245798afd00962b9c54985610ac62c4456c84ff15711da63b48011002a291a3cec56114951da639c8251050a092c20380051d660194238827301d211040e681b71f2e0a3c0f0811108da1da43ccc01115e11e4e0028eb304a2117403280e8844f0914113817304491ce600b862580222a9a245c04b000a11462ee854b0a8a114431243998b72122c1b083990bb90d4e26887110e4e0d4a390c8cd0f8601b2218c26308e1101e00b843100220ccc20387211539101e196800b018e101a218c0110862047c75e879315aa1ce455684ff0f351ce6218811f1d7a00443c98739006e2a1a3c9c56300222bea27fc24509fd1ce63c98431023e3af4008873914dd1d8e0f48f968ebf27643b14431802210c406280c70ebd10c621887988f37158456d47999d7a00443cc47938f261d3c00880c31d7a1e663aa8ad28f27047c75e80110f922b5a3b1c285049a01b23afcab115da04a42b18ad28e9f0cc4764473b8ac62bf238dc2a912291c6651e856314851c262b2856315fd1bfe19783628c77321c6398239190505a675b88db02d114ae295863a8dcf0534371c46d02210d661ac842707290be62dd823b847613fc1378b4b04520be40cc46d589161b4621f843b8876142675b8fdf0a4e14247d5807e85fb3adc29982fd1f6d1afe29682c089c715dc3f543438aee09c41a184e3074d17ce19785f28d5b14b431946ab829e11dc5a646a181d20b6c28d468787763dca338c233002606f43fd465b84d209d40eb40b9841202e2319c3470e7e104c15b462b86be0d8420981708c47112c28c832b0016063403382df0295187e2bb87ca8c070d84192810b023a0e222f8c277006218ec08845cf9e9a17722cfc19b03c516667cb836784e60c14084429385260d9c698429391363362129c11b087a10ec07380e509120b7c2878253052605da2c8c63301cd155e262894886470c7c19182528aab34bc1198df68997255c07240a99d6e3f7c054440b801a198a184c30909950fc616a82f70da9040620581010e360fc22a9c315063e07aa2a7c6ab03f60c540f5454986ee0d7a28ec20b1ef913ee1548dbc89cf0ce459881c1195d132e29b816285c701243ec82e300e112ce2518d3303822d1a251c1bf037a2df209fc13f0c1a16bc2f342f985aa0be4036415d831a062c1108edf02b912660ca81970316062416bc2ff05ad117e513821b01aa12920b4cea5053a05a222cc3cb02a510ce0088015146d101e550811f1535100e20a807e88030c8c2d543e789223ada1f1cc57188a08cc64f43e186d62aac556836715650dae6ba836b06e235821cfc0f918b10e6625c843a872f13441538f2c82af06f40098156870723c40b242b386320aca09ec71902790dee36786a7025d0d762cc8207840e16aa1a4c3491b460ab465f434985520a9c6804339837a06fc59e4329818e116c01343279d6e3f7c293807e864b030c08d810a86430ab436841a9834e06a4036431b95122b8c54f8ae711fe2aba189c5b308b2009a177cea703650ba62bb8900804f10ec01384fa85af009c7fa42c3804e1afa160c02709950ade0138c06856b009c25942a5804e20ea14ec0270be10a3e0138bd4850b009c4a24281804e0bba13ec0271ead072e01381ca84e3009c22f421f804e0b0a10cc0271f39075e013835c82f3009c7d04177804e128a0bac0270f2505ce0138f6a82e3009c1a4415d804e0b5a0aac0270581054e01382a48283009c758410f804e241a07ec027126d03be01388fc81ab009c35640a9804e212203fc0270aad01b6013832880d3004428e405787921972014c2710c05009e0a9802909ce015c0878027005215dc03f85530a920c94193831b04de1fac3078435093605043384027821e015c2a4854f09d2009c014807f0aa615241928179064e05dc137819700d2126c3738eb5035501a613780290aa60c943a786290fd6183a02dc3c90aea166202bc02909ce100a014c057005201b41e88069028227fc02d898d1346005405480d506ca3f2a06ac39913fe250c01440a993fe0e6406a805700d2050402d89a3003e00a403683d1131a005432f8ecd029e154c2aa838912ea0294077405b80ae01a40a080fd06ca3f2c02d839913fe00a41d58f8700ae01b41e8806902ea05dc4b18015121611047b380e512d6031c05440fd81fa0e644ff802907563e1c02b806d07a201a40a0896300b610ca07ec177064e015c014806d07a201a40a08883033627fc1d5839901fa))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19740ba873e86fb0df403f43198f3a114c3e58403068d030604e80c10bae0c64760479d878e1e721d0c57500ae0f243cc829d07420d6c25245258a4a14b41d043a5809a0e921e9c3d306fa0d1a24dc713093522162dc832890fb03ac0c6486b86ee07da434c2ad086d1ab60e0884289bf137c356485590aa0ab41548cb690cb067417748618ac2333242ecac50ac22b3242ccb990ac22e4a426c84d0026003454d484d968a003c51d484b802e0044550415980320562424c1bf115e05f2377c00f0ddd21060d081a300d9093e0d081a3050a093c03641579cf2055a41ec1bd0d8619b442e42e381620b8a3c1cc6f088a31a21a8c2470f050a6675482990d8211043888b390eb90d3e1a8866b069d05de0bb8da4899b133425c807e82fb06fc0be483b803e194241cc9c109051fb61bc835f0832010a3c3c5611755194e1cc8baa8ca3111423c88ea873315845ce41ff96ba158c5ab404582363b2c0d28044811f039c0718fab07310116022803f011e07fc3c341f5862a07d20b6c2330e3504b60b5816d0259173632886530b990d661ac8335069d1c9605180768d2f1b0436787ec8c9f0ecc327868f03361b3c0ca81e10f45193e1d986970541163e43e8ea88ab7197c335870d09371c142ad447b87aa0d121dcc64f04490e7625a849a84130c64104407183520652037c06f00e206dc2c7415782ae12b4150421f84c601b20b4c00507963a94254816908f61c947d5837307f60fe41dc807e82d3087c1ce81689067001475284a91e2a133425c83fd00fd0f9e406800506be0f9c0aa807f043a0e8a418c1c10ffd20b61ba847d06c120a62678c0b0d9e1b8411b88e6903b3f045e948139f8234fa104c2090ca9203e0078013147120361ba895c82c33d840b085351d6d202e4058d9309aa35fa405c4d109a6362a146c199051a1f7418c82788ff7006429047eb862e06aa38dc1bf0e351fa62b08dba8f9b030c62c45218006199c35c85208f9315846ef4785801e29b23aac0131631176e2ed88d90d811c1e2ed86450d811ac632d819686230c44374444b813a00ec46a4205800a3adc79e809c81d7112c075406b840a01ac48746ad89b601fa2f3c5e30bce12ec148464f8f2608a21b7c64d0b6e193a04ac09506dd18b613b81108bbf0ecc7c345db833a003c0c045ab88c6176a1a1c04b06850b4e00885de82bf057c0c6413d85a604f2014c0c9005110ae1bb842a8b47030c6094063800a018a1e6c32f0799166e06387cc8a5f031417c4433802e10ca283c0090abd13a612881728907005c19f441f818a1d520e8c52f0bf900be7a283dd03a200bc7d9851d1e16057a159c423007620a2100c2010329057e0c4865d068e1e1428e85a081af007406b815e81370014050809b083e0acc2eb441f800a1ab42f6441d823e1f0206bc56319e6158c006841d173a1c8c386802501ae0eac1e5853b1c41035e1a68005068e197425c80d700e2108c1c3441d823e374a200cfc11b950d763e481bd037e2c7a16ec2a71ddd02ee05d804085ab12d4211807e82ef32646818ddd006e391205ec48300fd02ee03f84b7017a02ec104817684ff158c72a413d84fe141c09e42b3883e0d1a0e9c5b10ae6157c0e985b10c720cbc19882b30ae618b429484e90a9a142c1ae42b38d62074c16e82470b45074e15984010f1e0cc419788ed03a6142c27441d391da15cc31c859b083a1ac47ed82d503a5100612386b0856723b42b986390b3610742d885e10a8a10020e9c2b30b55009e062845b0b82009a092c1d304de049217ec5250942152c2764029865a16ec01482fd0abd0d6633587070e260d641a7424384ea09a4036423d847a090c03647cd848e117407347cb8aee13941d047c9962e07045eb47c5966e2e045ab8b7d11fe2d1a3dec3c9094a12e432e40fb8792289c07d84148d7f1afc1b047b984f61c9c13047b78b7210fa1bdc6e9055a0dea20ac65d068e105415b43cd80960f3400547b3809202c432a47b1865a04a4005463387f20fcc15b86330f5f055432e46af8236010204ec09b0d5e0272322c00f112d183633e86fd00c20d040998fd488031914200860c8f5b032c2e0826d0f4f0494112479f8a8e154424d479d878601fa1a1c5771e2a12a4752841506851ac62d886b08f3713c4092c79302491e661f988da8f270b5477e87c30bc91d5612088e88e731214229807e8e330ec477d83928e130f1c1e183f902aa257403f45e58fb601b2257c5590bc9029e25780a68d5b1054211809a87eb095419d43a587ea0e9228ac36117b60d7a288c5bd0651122e08d810888d72764061826d048a0572215c9130d5a0d7a110c2b90441101e288807e8733145423540d3848e3eea003c011002a291c39c848b09fe0e640698407000e004438487190eaa2a2c5418a87088a21941d88a8f1f6604541158a97099e10aa3aac0110e72122c27f8ab70e320e6406987390f323fac46047198022101c0258ae48e13101c02580110e561c24203804901a600442b18a5d151a0fb47914709873200443aa448b80221c241cc80d3080e1ce4008801509161e6c1cc840700221c643c9804b0ac22bd45748fc115291e4e00880150f391c6639c8407000a004400a87191472111c1228499031a05740d0826b04da05e448784708e331ce4203800500221c642238245050a09ac0ae448b95da) (ReplayFast.packedGroup 6 0x756066843904d6098c22f848508fa0dfc3d685c103aa10ec0e58ebd0b42013c31f82e700ed0756066843904d6170421d81d50aa607ac0fd859483ab06543e8831f0406165209ac45f08fa033421c837f052212142e0813502060de403f82b508aa178209ac1d5019a10e4135826308be121423e837f0f5a17041c5813506f210ec03f81cb1e860ad42d04135819a10e4135845f08fa0dfc2e0838b026a0e2421d41d58a3a08020e5cf55039607540fd8070856b143415a875c87130e242a6859b032a1f44101831f0955166e1c4854d0aa607ac0fd84ab8c7e3f92081c1030b3503c61c58d9701e2123475b83e901ea1da43b08d5503360a9c24686d50956396a3b0c7d51e561c3c0f08e910ec103c66cb838b01ea323407880c706fe164a078c2a701e2395a497ca7d00322ef2491c1bd0305246600f8c54922f0ab407848db91b6294c00f8a6a91b7006400d8bb287ef0fdc46d4429913e10a2487c2a701e92436009847a91a3083c5cb475389a20a9c4ac875311a221ca3b3c7270ecd242e0de8bc6920f36743c78da4920b083c5c64903841e2e2a47ec0491d3523e63358713076624342a141838466060a47bc01700262daa087ce81037e3f7207ec45b021e0f5407e447f88b611fa3f4c7e91b650c8e18f83230fa50c9624683248c4f16f431348f39ce63f5a474ce4d0fde395246ac711096122ee115840288930b24220865d0756112243ac5b70e6d20ce01b8c9281ab035425447a79a4200dc61c4747979e005458b442787923c2a201c441084e100a33bc4e50b7a19921d2c3cb074a20ca232c233054e060e23281828c0f013407d45a38882074c70344dd802e21d2256c8ff1be5121e23481d287030e0403b447f925e03f223dc1bd0e8d0df61af85150a5a154420240f581ea1fda0a5c19b0c0d03d61be8cb10b461ddc07a847f185e11ec0a58d0688ff2314660437d9962168c3bb80f50fee16dc39b837d08f710ac548437d801e33ec0df8c2f11b205fe36086cf02fe12b474040ef8b6e116c33b8665090e11fc26e80ef06fa11ea2d1c5a30eed032606482f88b4715243fb414b8552003c46a411d83ee11a40618edb0f4e197420d83870a9604742d184cb0286052a455c475032120fe064826d0771160600d80d0887715e438141df801e23a20b1c5bd03bd03d6667883f11561ddc45d8cb119ba152408f82f9084a045c672816302c203d20b1c11f05f223347a8816301eb341c267843b0576005c61780d10552231c07a80f70b0110ee1968017023e331461284cf01a2007c21d88f1907a1c4c2a148bb9962339445d87f70d8a33ea45dc8ab19621ddc08f82f90fee0b3445d8cc08ff708cc00787fa91d7006c32848e988f2006c0c848ab915633b22a4c32d04ee152246ec0bd12c1235600d838491571ddc06388aa8ba70aa41c2c3850ba63bba455c37f0fef20fc66e4529891e14a2112c0c90b7e09b411287f68eef17dc68240b38b7a107c03680b30c4f137448440b3890a11f403f88ab03ce02cc7a7453984663d1c29c46059a0a159466e4211802e0aa4302825504221b6436e86b91ce6060425688e68c0b065c0cc819b03c2078c75188e68b3f08cc2cf44ef84b6007c44a4299802e0ecc0de8905036613bc14c44ed83663bb4302448984e21782240c3dd0cb90d3e11984451d3d0d16222834e826b147c09a42fd8456189a09ccf350656123409c80de826b03342e0845b0cca04d417e8481091213b42a68f430a1e0d143bb83868a3f03342e08f3508b619947a18135090a13b2080c51f0201233e24686d489df08ac277484980923ae221dcbc11cea2cca0efc48d03be032c21d462b84562122084c1091f0604322f8c179185115260cc80c31e92125c2a4800b012e14d42f845c98c560d1a2ccc2511d6607dc09080ea8697094475984690695059674d811b0b92030c0248599021212540b248c584de16ec1958197169610ac75d81ab063a1f6c31482229183090c03688bf860e06623ebc2511d6607dc01e80ea8f4f0cac08d8e9b018611a432e877701ce0b7c0a540eb88d203ac32e462782361f5a294c5b90662032c7a987b70abe14a431389348de722a408c4173848a05ca129c0cb08b6094a314c62917bd1b562d980cb08761bca278c0cd0b82123421d81de887317043d3417389e205cc091437f8b721b52180c441098a10e204ac5c9064a0c0404a8eb686fb0dfc1be42258f260892203c413080d052e28c8067029522c62de8676816b02d40d3803e887312340658438915f304471083ed1bfd22ae23e827c904b06f451446918a6610122d4c1bf037a2d7a1c1c4cf09aa32ea12cc2591af9042e1c1810a8b3b3c2c0af451b85ce146a2a4c4970221108621084a4897315d42ce43f3868e197480884b9070d0d6e2a4891307f20fcc1ad82b70689149618188251ee9137e25285a888bf170406686d088a7012c22f443f88a6137c03f83a70a4a001421f450b8c3a1974227845306c20dcc348807e82731f2c22d80c70a16149c09c48a7824e1904170818c9137226c15382ad1af9226e65c82a919c122266fd82ad19ad1f2e22d80c708710e0620d83808e73096c37c461d8c3a121423e879d07e60d6c39c83448c3b236c242847d0f3a1ce432e42d582d21bfa04ec04d013a0b541af45d787aa0d1a05ec4910179100e30e80e882eb)) (q (ReplayFast.packedGroup 6 0x8de1968237059a10e47188ddf1cc21b146ad44398ac2041c11c8e4c881f311c3d18b2e86f338e472e8bb10bbe2c5219bc575120107e61bc8aa88207000441680c70856040c0fc8279066d101e2a1870f0e261a947488938877b0ecc743854286ff23640bf43798d8a2c1a19bc28d077a079c0f485e50fa50c962b08c8c800304d400042fb862e1932120c0e10425000612080010b8e192a13ccee51dd5090615e8000846f16f43378eb307be11743ba86211399084677786e1046d00061088001026a38c20aac61d0a160d8475b83f902a9089e37f85168423000408341cb9c72158471341678ac2395a0b1ce31020f158471040b7837a200412a8a28811b37140d78e2880e31f0c0cb87eb1169011e12a80398f863b42000c001019a00e475e838b009d01061b985d680730e2c0008039011a147a01cc039000203342e0804706fe089c003885d001e037a01cc00102e600042e080cd0772098c135845f090a11f41c5810705f60c941bf832d00721d74484807f06f202dc1af84390082101c0e580dd00ed00e600085c1019a0ee4135845f090a0e2c7d489351e86143c22b8fa501ca09041af803900e20b5c03b41078422000207ec4df08a9000609a800081bf1894693408d818e03f2000c0df06a2103c8088047089e031c20780df0c4e16f4023838b0da2058c23e848500fe0de41af84190826010476e8113020e03d42c980c70da211b40468c630002053c07f87cf0db61432046c01718820d7c1f48001029e03fc3498ecd011a07840cc82791dfa0a9c7e983371179041e0b38107062a0a3a207c52501be058c023848b0956103c27844ab8916031c06f85bd008e0cb43688ef308da15ac255823918c115ae6ef800104b621840a782a710a515a63c2882e8a1b0a9c4958dde81bf04d406f42b19a56003c5674095865a032c04a40df85620e2c06f40118a1a005c0088a988a1b343c0078aaa85631434081850d20220ac4292c047000e2fba286c50d08560ac45ec82b1008e005c5f745178e8e005c3aa450d8562011c21f838b0a0a20b40fccf3503f20f547d4807f090a1f2a282c007179e003c52a443f887e003c0098a32887f29440068b16856310fc80882b0895731940088a7c85630ac421f8103008e001c63142b1887e4044158843f008e12ac55e8011020635ba278cd6d00222aea26fc011002a28e2255c2b1087e12ac08180470716001c65b8161029e13540fc82bb10aa3ea446344ab808e001c0818455955600345aa43f587ea2b3400a8a4a87eb00340088b72856310fc1588103818e040a158c43f0562404402380071bc10ac621f82b1008e0fd422a800715991156023838b001a00445b981f902c233447d482bb10aa053c7b643f584b60fd422a8a850917001c023447f8ac22b1222ac0470022218221fc047087e310400b800f18c610ac53c443f887e346c023843f089e003c2158ab6889f346c00b8d6a887f11fc0238455001e10fc227842b1629113e2158047001e113a21fc38b087e122c1bb80f5029e0aac26a88030ed9122e023800f161910fe1c5843e88ab115423fcd5d071603d41fa825b1ab510fe12d843e837306e46934455802e378400b838b01ea0fd412d8dde889f1584580443f81ea0fd60a782ab07e9103e2b08d6687eb135443943e38f92374a180c0e90427062c2ff818c81e331143f78c3e808f03c40b980468423170406683b904d6117c242847d083e189c0d487ed00fd03c602380cd06fe13c40788f8f008e03341bf838b042203d2078c0f1008d08461fa8592834f084c5af4103885620b44ec845b1e6a3bac31180e4808f04d402385930a22069c19685bd1de6040a040c757076a25340408b34834f0cb42de8ef31c9a08e472a410382c616f4081801f1f1d040e2b08ddf02063982023c1350b26113c00c81a7129e011c8088ab2834f113c00c801f04220c041c583e301bf037c2468fdf080a14d409c81a687c7007c2b08c65085624ba180c38b008e11fc808813915890846227801f08aa084400c830085633b2c0d282a905610c062b0840e842308444678f8e8423084421f827b0e2215846af8301194508461c585610422037c1f4876101e9084662283e30421115622a804688ff404453a44558666006400f901114ea123406586570bba1514260810a887f158421f444f889e11544a78d9708ab199c22a86e10d9e15842e987e71a19115633386e10d9e174c3f38cf8889f011c4a785610ba639aa21fcd5f10ee39b204ac00b091a025201ac5690ad600d221dc6e10d9e0aa43f24301891a0d8406f836507d2120c1808394887315e42af43f588be1e6c23683f482ff06fc0bf4319889e0c62219c44f087d069e7ef81a682bb111c0ae416584ee059220bc32d0d050e26299852484130f2425c41fd83fa0822113c0c5044d0d46063847e81d703ac75942e79efa137a16dc517114d08ee062823a858f1f5c1ef42b58792180214dc433109908f6061848a8053125c01440d3818a034a0fdc0c506a1075600a860c827f0a6c09f41a78186180a0b5c16b0a0904d6063837e824723246af4103835e156a078c0cd0872095422f87ad071611b407a8c8d06763042023c0f10716033421c826b08be121423e837f0f5a170409a835f080a3e944ad8419082e3ea43ae81d502060b1c02381a7035208f409182db0bcd) (ReplayFast.packedGroup 6 0x145e64b8c91106e29fa287c02302ad14362b28e468a1736f438d8db48a13359441e8b5a867b0a4c19e43fd809a151c1fe85ec89e308e46a640f181e230ea26fc32d1d75136e1fd804d08560b5406040b38b6a02ca264c26d00e21fe2255c3fb08560b5404d44979a6e1fbc699448f80361122246c79906ee12341af403f807e3b9403642018402082c61b448d86ee1afa245c0271a710afe1af82cb057d0e867e08d42821b09dc086408b8032022a10dc3a10436142402b44898662032c346410d8c5a0434772828e890b16bc304848888ab0aac3754305891e00c43c5862d060a115223fce7505351146247803108a214ac316447d85b20ae222fc1e10b11115e2ba871688ab154c0d44451891e1eda227c2550dcd022e006808a886722dc006866886330f242ba85bd02a210cc2a38318889711047d644398b660ca207dc00501f510661e488fa880f095406943f5888205421e2c0c304ee3dda1dec2791dca09dc2d2878a8747298400f8a78815b030c056849704ee173a1ccc1bd12290e3600c8156859306f4164438595f60de62b08b0c864b009c1c582fb9f8203d2177c001181104d60948dca811300045b586c51729009e01380011a95009e1c580f5004e022443d88d911c1009e013838b01ea022400786430ed2066c15382ef10f606f446c8001026a1f841bc4135800204ae5dc8c050a921a62044c38b041a009417d4027871603d410680250002009c0948ac31a4a1ad449040858756197c3518ecd029e234c095838d02661c9404440278002352c1c580f5041a009400081351096193c362887b0cce009c0428661064a0de6594854910b10c961c580f5041a04d443d8001004a212c33380850c8a083c6044085854e21ec353869b0c9e0e2c106802500020cb45208af30f1e2bdc26a8761026202141078a5a804f00045778661190615240138e4286031fcc12a8f3685f700045784061837a004c41e886307761d2c34080610b0d0bc608d86af06be10644bf413d859a38aa030c13d00c101f61bb8001122601f41af42c98026205c338429984a20c0203ec52d0a2a154403e41f5837a06ca012c025202203d209cc4cf07660d444dc88f4820715c43ad4081803e2a8c7a380030e261b3c33e8080817702b43c58277007a3dda013c561004d01f625b854b01750096215807d004a361203ec02500fa040c6e0803718ea15240838e248207009403e8dc5006e040c2a48c7882070094178407d804a000470c40258856404403e8025020604e408f820f09a2346c4788b60827301f404a410380fa35aa068c0151f0901f67e09011004a04d40008129054e1da40cd80011a9601f446840af800235247af8b94804f00046a386c51c7500968088027000200944058103012a02bc2a480d11a3e2f3461a8f1f0d52257c37540d18a92005c068891917cd02be012838e812b00046c84025804e040c7e080011812000408b8025046a353c15580950a92058461e814f0576231a04ac0010e3900960008117004a02542a48017015e0aac0b082bb118e1d840428384815f00043d58c88804b000426a81390a92322400b801f0cbe3b3433186a51e8e1b3c0a784c9004a24fc1d983ad071a1a1404481f1015e1a2415388431d7e18dc09541398002392c2b08e3e820700040138779026a0f8c6b585491e3e1aa45f78de105561bac631402783ea009c08185490272346c01b8c4083eb009c0818139002e15247e08be7065a315400f8aa305921cbc2228906827304e401341738d521baa09ccfc11ad5009e0008d4b020600046c88549000204d400b80270e5e30245518c84804f000400b8549065a009c3c78c09190a14e472241358002372a081c0951f820e3a04ac0010ad9009e4198e408003009c2468001132204d40818095004d04d609c80268207009c065848d08a1027625f809c804f04d4013409d85f6183a013c103004e0272059c255077102760b981f5020602740fa83250532040c06685c10002083c1fa80b301ea0de45748d4318fa2e3c00d847a86f3326c1bc8d5316a2177c554437986f20ab426a85f917550c9614c8d2903ea2b34632801b001e040c06685c10002083c23d8b7282e705cc0814299820605cc4a581f5020602741d18325020607d400b80cd0b820ef414c801b08f60e6214cc299148d0ef6000832d10910e8e6318103019a170400081f508fe006c007847b0ac2083c5b642998532041a0fec1e703fa0652059c0cd0b82000422f8f070772098c059409d8002171c1fd845f057e153404e41f5820600043cd863d04c609ac0fa806c86a300541de428d818e3b6a11bc2a9054e30ca0aac01511f1040e11b815506a2040a11bc001046e01341fd890113220cdc2ac8485013a136c1d18f43051a06bc1f1428d9cc215847264237871e0b440008237051a38c46828ddf1cd61da4153876109aa0fa42038eb706be2eac23e84850092112a146c28d202217dc153892b0dc215846e9866115f50a3612d823701ea0a9c49586e100021be436f81b70ac2041c0f08d511cae374c14680170d1e02dc1d587d9173908de19685bd046e3bcc21c8e311a0a377c72a8e61054e0ec41e28f87161908de11b800101ea0a9c2278e311bbe399c6ad8619002e21dc46c868f0d922eac4988b0c889f096c49586d90d721b7c0f08561032a3544729859f1ba5))) (q (q (ReplayFast.packedGroup 6 0x21ec3d486a70e4e04bc0ee8133094e056c1e88ea1157e23643e6415b8a0236d4285816d04621acc226412381ca024434f86071d4a1104091815b113632e46bb8fad037e247a0adc9531d4a11040df88911f5a056c37441238122039475284410f521fda072c06f023e37846d480910c0e3a9434f85871c12338447f84691c25024634f806f023e024407281231ac232dc5aa84d3002601644474123823e175c5b740e58d3e181c09185cb03fe35e400985a901ca200413b8c548247024434f85d716fe048c59f8b2d09a61d9c43d4123818601ba048c06f023e378415d869f00de181c0ec80911b522eb400981bd0246200412a86f91136039411b4123837a004c445409184b2030c24f80911c1e06f40728ca3046e11d448d40e58026143a048c5ed170901be0378091041e24cc09180e4835716cc70c41238b8e03dc2d98d7f0bae2e1a07bce1d004e364a072c06f1a950246037893301ea039404882bb022e03dc73a8e49055a048c45187948247045c156879509aa1d4207bce49172e004c05b8d9081cb01bc2f2409185f21802037c09100de083c49980f501ca005c07b812309a606ac33a813910463c7c1b286a90d8619b438c84d3055a3ce409781e103e60654398861703361dc40c087270456100c0ee41ab85f2058a091c2f90396193c5d640f7812203940378933041e03dc00b8123064a04e45b041239b0a02dc48240f781ea178401b86090a920c940e540e580de24cc11a80f5041e024430e82f9024607bc78f86a9055a03940f087f9026206ac5a88c450bfe03dc30941ab9882180c5a740e59e7219b478f8d3e80df039417c8933022e024428481ab01ea077c26982ad038a39d46f4855d0f2a01bc41f83b907e20bdc15c82d90861077e2b284d3002e0be402c83111cea157441f8c9a8357039470782f90ae105f61a986e081cb24cc08b809105761a7c07288a301ea226c3ca817d1cea2dfc00b80b70bf235c20becdef1afa17e401b8b8511fa31c2072c0910d3e24cc15d811701ca03d426982ad0f2a39d400b817d171a16545b0417d86aa02dc6c240e5926602ae07a8da90b2a38ca048c09103da083c49980f5022e112c0558de11b8a3c7c33682ad03ea2dba055c0f5041e0be41fb842b0356098c136826b01ca05f478f866d1276134c1fb820f015505f607a84d30156078479c86cf020e0e1446c8c7c8157080403c81950fba28bc18f820305720ab448e87bb12a206f40df80aa81cb10ac07a820f039613444118f1f024219b407281e1081e1e8c5d881df1499039678f86c310460dd410083f7041e06543ee819b145e0c7c1018f9b0fa60fa41ff827d04561fd415b817d01ca146c28c85a10a2e11e4732444b812207b4499823503de349c17c80f51e3e19b43548823085606ac131826d0246048449d842b07ee03d41078195145e3e6c1ff82b701ca04cc208c2ad025d07be4998d3e83db024449981ed01ea045c17c81ef0eca37843f482f90822212418844118aba20fc24f858908ee1e5a0f7c2f90fc207bc0e2c2f9062238340e282ad09a6004c0fa86cf0d4e1c9c333813103ba053407b846d0d6e31b2188c2f902c60d5442241ef8ae2383a0f6c5e7012318842258933022e188c07a8025041e0aec048812d855a009409688ef062104b64078b59155e36040de8864812303d415584d3041e167c7e0887b08da1a9c098814d01222da431385a48123167c43d87271f5a129c15584d30d4e04bc28081330262148c096846d1d6e01e476d84031fae025c04882010fba08ac26b87bb12a207b41cc81ef082219ca225c6211266189431180f509a60ab431b864b0cae19846b08b57037a07d450e86cf07561c9c225865c8cc30d545b04657855a134c6b88b591ac6004c0fa8edb00b21b3c6268727006209dc0ee80930dc5192e6c28d7906aa15945b14355855a004c0fa83550d9d18de15684d310f61a9c3888727026204bc09681dd1f5a0534280846d088218dc31686570b2a1f547ff83ab0812192c32e8b668caf134c15681310cae11dc07c882516ed195e59388bb073118de43d872703ba3eb415684d30d4e04bc28081330262053409687110c6e16543ea8fff08122dfc325c4a708da148c0a688250c32095407c86d3022226ba31bc63716ee23cc0fa463788da11dc23a8c7d171e189e08882551049188e31089330c46189615d811700921f8400588550eca1e52311c0f51b520a9c5d680131dc1188634f89330c3b03d469f8fc11a3518366878ca70b3e34aa304cc7f0c9e2cba301c4790bfd180629582f90a1917fe1d988f48bdb15945d845e785f214267f486148917122c68a40d19aca2d6c284870501a117967f48d2e8bc3347c5b2864f1b15169662d8b690b4a2b022ebc013016d173e00b801316dd06a659680b7193900fe0d4803e8b971efc6bc45c785f215b22e0cd7f18e61ad456f45b3804e36422d2c1bd0ee5167e0ee84fd0e46095473988068b371c8c739880888fb1c4443d43558e221c9c33383550fa901be73a804901621e540378efd08f916561a9887a8b13159463245878ac6395a2b8c5651cd515ae25185ca88af0cbc22b4551816e2e5a186c4410619088613f88208357065c0cc87c3035607a418e87db044115362b18dd08a731984431452d855a10ca295c9251bf1149600d81568a3f0be413fc56504fd) (ReplayFast.packedGroup 6 0x3c4012863d0b7e3c1c1dc841f043d03c60798d29005a00ec1748d3f03f2041c0f7822501e23e1c6a94107807600b417482fa81e700ec01682e901e6041c0f6802703fa23140128d8f1562003c79b817f04ee236462741fd81e615b20f6c0f3007600b41748e18820f03cc01d802d05d2122c69c8d49118a13c2079c02d01e623140f683251b3a07b401681ff020e03cc4628325018610ac0fe880f02fe081c55b86f718a9081e55988d918a107f601681d987ee07620f6c02d01e600ec46282e91b0a00ec01681ff05d238a4016842b00760ba4572802d00760ba418080f481e700b4083842b000a00ec0ff82e903da089407a81fd0fba07840b1820701e6324a103c4d1037e3a041d486cf07d21c443938eb70a7611b421441ed8156058a083c03b005a07fc17487e1040e041c462880d004a0ef41e2803b005a0ba40128263101e16a40f68d9518a62ad440d882a83db00ec01682e9004a07b45ae8a390dee2c8a0f6c02d00760ba40f680f484c7360c5578d810dee3132083c03b005a0ba40ff87e10856081c1c78225020e08942df88e91f1e1e1c1c2801b1219041e0838e251c562ba437b8c7c84b3004c0078a3e840f1f8401d802d03fe0ba41068025040e203419283bd078a09645728e290dee31e212ccae1171231d4007852484af21ec18088d918ed081e01d802d05d20c940b141ff829a00b40f988c51a3507ce016803b05d23fec6ab41ef83e6344a0eccf51054905ae4a583a0829b00ec01682e9025f204c07a4123802e081a07cc013001e290201fc03f190d02462b188b2807f320c3f78c72805b0244016803f05f22082058c2af0c5100fe01f8091818a00b201fc51f005b00f40488d79012200b401f803b001207fa01fc02d0122053407c8eab0aca213c07680231b4e23346c28d9d03b206fc0b5800f156e02c431e87b3007e078417181b1075607bc36740f9807600242bb8ef90f7d0246016811f000a01e404880f904ae27d46d780f5054e13443a9887b0d4e1c44393812f026214ec2588743024610b212bc0f510f61c44393823f914237a211bc115104103e60e58091805a047c004803b0aee3be404880f901f61fa207cc02d0122002401d85771df2047c3f4802d0122002401d85771df203e41d284e30c0a1f1415380130ad5024601d80f90122047c004803b0aee3be407d8230812300242bb8ef9023e0244118c5651bbd024600485771df2138c2b280911a0903e608f80051fd23484654889d054e08c469684d10ea60954408819901f207847694231801200ec2bb86071df20e9469b84b30e71081e0078ac2805b00b46fa802d0e01081641e83b3072107fe08a87be83e7346411c8d1c83db004c1da81ef02fd07666ce8b6100260ed40ab8357103d00b60168d79005a22320b5c66702fd05367f48d10805b00ec49980f5005a07640f6816b0b6e1cdc26882a7102221ec0a2846d0d4e1c9c098842d029a18b40f980371b6d07ce3c18c5883df1c4429d414589a2074c2208145085a0eac39183b711d907b649981d91bd105ae0ec8820805b0764499803b01ea00b46f4816b09a20a9c43d88110d4e1c44393846d026214ec216814d07561104316865d03da36d401b8c6a83db1fcc4aa839e82d7134469982a710223f642368b470fc21e9c690862d076205341cb402d9bd2125c0f684d100f20a9c43d81df0bf21a9c3888727006e04bc098853b12aa1d0c21685010a460eb450784a702d60c2c01641ed8fc212cc26882a710f62f1c353872704561d0c201842c83bf36d43f78dba83b324cc0e5c0f50b2a22e20e2c017001e2b02082c1bd172d03de6ee892316dd02462b28e6711fe3982037c2b5040e016a01dc06f018a01bc01d8091020a07140e58337004a03dc0ec8d651afe1374558864f16b6030c62788d90036251c367893f0d460eac449880b01c9076601381291b7d072e27a8dca838b34540948d24812301bc062803b00de0414048842b0916030c07a85b30b8104b61ee84f2820b00ec01ec7011be900ee037803d020a00ec062811f0eca030c096802501ea07146248d630022160455541c590f63f0456088d918b504b608f8d231a1e20a4695403b80de0314037803d07f60d7c4c8846d066e041408f812d0186081401d8d6b0b3e333a01dc11f10aa35bc6698ddb060208fc01d8ace825b047c306410580de0314082806f007a02441fb81c503960c940558f5101ea0a9409641cb80de00f404881631ea2233432641c580de00f4048861c820b01bc01e8091020a231471983251b510416062810481e703cc1c24105839602ae192838e81230fdc1fd899109560d7c1f384b5020900f603780c5012201bc08f800500f200f40558dbd13ea358427d8daf099e03d443d87530f521a9c3888727026204bc1c983950e86048e29182f30a02102409140ab80de047c07a8779023e1e3408f887b0b2a1c9c2178477122100f60ec80ab01221a7c03781c51282045c15d803d1af103ce007848e807b0ab43d4887b08821a9c38887270e7e197409881dd07563ffc12b88d901e62b4441a803d047d07660558091038a2234037859510f61c9c0ee8477200d071604880f4815702ac707412381f2129c0b540ab812202aa072c005055a1ba4167812e812301bc06280910d3e01bc08f80e5024621546b58051023e001420e8cc709a6)) (q (ReplayFast.packedGroup 6 0x6b607a82a70ad505360098157003e06f4009878f100237a47038c6d0fde09dc70640df8656013c0054061804e01845e880df029a031c5f9414d865e15dc06f8ef917fa10940a680fb17ee030c5db872d1785037e19780df06c62c6a0c1c4e50ee9037e009818317f60cbc30884e30f1e2fac06f8bf68307060c37f8b1a8307004c0de8183054e2f0a030c02700c20cbc2bb8ef90c29018619785770cde018401380ad065e15dc77c80d503de0af40d680171b6107be08f87e8835b0cbc2bb8ef9057a15546fc84ef1f9d02b601380ac80c3009c0308d3481e30064379406181e21bfc271832f004e06b419785c50c221e3c6638b3700c2336a0d6c2a70f1e15ac00b8db682ef02940b740f1804e03c2097c01700262d9a083cb7b16ce11142a040f7837a1b0436786e1054206b410b819b08bd03c637f80ad9c16337430c8b7e80bb006400783ef1c15009e01380f100ba02b2078c02700ba0004078812f091503c602e802501e20b3419280c315ca095c07a40f180ba0c940128e2f0ff62b9202ec001051606ac09483e2804f009c02e80ac81bf176403040ad864a300202ec027000230240138bd9004e184402e82270dfe02b42e282cd182e17640bb40ad97de1bec60c405d80ba0b54271843f040201c412a80ad036e109c1ae40ad8ffa1be41538bc8804f00040f780df004a02b401380f109162b7c0e2801901ee0b345338e1681ef0004013802515be07fc24540ad83de037c01280f7020e0b3417d80ad0032348c0038667040d02b654d8a9f154a001c3f783b103f224fc056801f14d1041e06f8025020e006417d8d23000e19ac69183af1a81041e01282fb153d03de0f780df004a041c0fe82cd01ee03d2083c025020e07f6322820683e70dc42208a8102b1041e192810681ef3f040e285d915c5037e00080df1a96037c00086ff11ee2e5c0de80f70c3e391207bc46519d9037e07b80df0c3e1bfc6938d59169e111400a8c811546310405d82ec81bf187c69380df1ab22a9c2228019191503de30f80f682ef333c59f806119f503de0f986ff02ee1bec5b780130fe203da0bbc6ff000237745d481bd02ee046c7df82f1064616441b288830882066c14341f383fa1914370807104aa085c15381f3059a1bfc32286c109ce20ac67941f38dfe07ca0fec6ff00e209540fe861f161507f637d8671147507be00081ef004e07f470c41ff8ff6386a0fec00100ba0b542718d4b000207f43fd8e4483fb2a2c520861915e507be02e81ef025e07fc0fe420790f603d20ffc6450dc201c412a890f042d07f61928ae483df017416a84e300e209540fe81ef154e00345a741ef801e07ba0fec07104aa138c16a81f3154e0064333892d196107ce0f787fb0c8a1b8470a821683df2c2c3388a4680e301c40cc41ed801e08ba06ac0051e2a0f2c06a83a6835700142bb879905020fe435f84cd0f5d069e08f8db8829b2fcc08f8bea821f005c0078abe820f00045608adf0df62b9a02ec48d004900ce22080e901ce04cc089805d066a00ca079c01f0036295a046c08d111902ae1d981d4811b00b40638fe90156023401683311cea03d443d860b0163158c0098b9c815700b401d80ab015f158c64640ab891214a2046c02d06621a32044c001104100ee0168001044100b601d802d002215cc044808d09be15b2046c03b005a0ba40d58089807600442b9802d082e00ec008802d059a0ba4044808d015602bc19282e90af60b342db80af023e193c10781a6815700b404680890076004405582e9059a02be6c286fb1c5d023601d802d002202340578875064a35aa057c02d0156023601d802d05d2004408388751b8902260a68d1a802300ec01682e901e602242db88cd002202340f6820d05f2137c5a5826f09ba00140588199032e088c0f0819b04561f6c31a818100da1b0416f810f1c2e37240578f190d1d07b6008803b005a0ba40f68e17004e363a0f6c02d00760ba4079801101e202242db808d004a15243628adf0a7231ca078cdbf004e3592046c23b091500460168089007616dc07982e90022023411d811f1b860bec6b4408d811a03cc016832d00760ba404482f9004a11fc00880f10a9207b4327820f064a2d7a0f6c02515c631dc00d815712050236079802d00760ba404482f90022370c1928d68802300ec01682e901e602242a480f103da02341968ef90b6e004413780b10332065c11181e1033618aa008c11f004a03d47e0801118920dfc55541ed81e200b4044803b03da1b1417482f9004a152410781ef155e14e462641ef8a920ba430886fb03de29c451f803700c107be308830100c22e320f6c1ed01e600b4196803b05d2022417c802508fe03c42a4817f03de2aac46c8c4883df0c9401641ed81e600b401d82e91b8903c601680f300760ba40f680f11aad07b608f8d23018a0bec68740f181e207b41d880f3005a0cb401d82e901120be4012847f0a9224fc0a68a99003630d20f6c0f31a4d03c6016803b05d234fa044c0f3007600b4174832d01e207cc0f68e171b920c943278d8f109202220f6c1f301e203cc01d802d05d2386436282391b9903c607981ed01e2047c6ec40f1805a083c016810701e203cc0f68dd90c9e2e920f6c02d01e203cc08386c507c5041e01d802d05d2058a078cd57007600b417480f31a7e1fbc694811f0762) (ReplayFast.packedGroup 6 0x2b607a8161118e053c7e08c3a810f021c01a800105aa012c3d88d26812b203403f4087806a021c012805d17b200046a5842b037232c415484370b3e31043d2846d02363adc1fc810a810f00d45ec803500ba2a9c00080191a962d3c658800d08160a9c21b86a51d223a7462087a50231017601a80271ab900d601a805d1af1018601882770211017601a8bf9010e009c01a805d012a018444d80f500e7135403940959bde0aa407a80c710f6058c35385b908a2319c00f86eb0cce131400b843d08b636ba043c087006a37d2043c061006a01746f480f50552133c039c87b0d4e1c440988395010e0c82030c027006a383a02ec06100f601cc030804b00a20cbc01a8027012a1bfc051805d0aea28b40cf80cf1f250176056805d1be636c47e78c4319ad017608f8db500ba331c0df814f038e134c1bd8851094e056a056cdfb023e36f204ac07300c2012c01a80270146043c0568095145a067c29380d101762b4c00c82a90171034629384fb157e006405cc36d07ae13aa04ac0ad021e02e405d8df315a60aa404a40b9821e13ec6da8abf012b06fc04a40ad9bf602ec6de40a3879613ca04ac01906d901ce013803500c2383c03980a30aea067c262889b19be08cc48a8095036e18bc2fd40a39c1e337c0b68cda80e70184025832f1d9201ca03dc04b065e3b22039c035004e0a9c0308e0f01461bfc0398e930dc21b743538e7300f60f440cf84c501c901ee03982330a16047c03d40a39c1e3a9422087a9007902563c48e9280e7069c6fb4061804e00d470785d716fd017674d8c5880af0f24279404789820e1a01ac04717ce011c000805d006a015c01280611b1a35fc55880951aca0dc400c800f033a03c41cd8707127e05bc0ac8441036e08ac1d580a30226039c0028072812b00940008ab10032003c0ce8d7f0736197c37781b70d46363c1ee8f4506ca05bc0518077026603d41c1841080c3011c02e803500ae018400c800f03763612030c05d008e00d402b8025155e2acc2678561157603d42a48f1f055a05cc53540578002041c6c8403580ba011c0008027006a0ccc02b8025015a36346bf80d106e22ac202bc04700023644013804700ba00d45b08017066606f4400838f04ee018404a84571b3900d60008057004a203c0568d8d16b62ac40528019006902b605680de806b06f441586bb0d7a19ec7398035036207840ca87dd0172082c10187b4815b0064012880f037636045ac81bd0735015e6b5820100ae16a40a68ab7101e0e6c056414d829a0e3a0b2c7290e0a20e2083c2d51ad602ee08f86fe80bb009c6d48047804e011c02e83251802000405d8017025202dc37f8b208177080415480bb00e2095437c8825020e0b545f7410786ba015c58c40bb8b2605345f7405d808e009c60e4047804e011c02e82a90176003c00c8645042102ee1928047004a2b9202ec02500020c947138aeb0e0e003c0ce87fb04560e6c71b81bd037e2e44716812d1b8e04a40f980f0808f009c0008047002e04a402e81070dfe154400081290dfe005c05b8b9d0f0e02ec59f80370351041e0008129002e01c412a82a9016e085c3708645020d01760008129002e392472b86ff175a06f41cd8b0f1a0e0a9c01b80f70b1e327417e8678808f01740bb82a9040205940a680470aea115c6ee8233059224545b781b7104d011e1548dd9037e011c37c417780e2095415482170df2209437081bf0c8a2c0c5648453148d01761008de11cae0b5402b8bad1cc60b2402e8e6910d62c3a0b2c42b07c505363cc8913017a0f1c1ad41198556134c0ee8119042d051600c81768233113c09841078dfe291a02ec00f03860e6a02bc32d0aea0f2402b805b0baa12e2013c05d004e346a081c00d0101017602e80271af1025662a801f14ce35aa02ec32d004e017404a810317ba1b145f285731df21632081c38b004a294c0078be30b1a21d44068be5077a20dc1e286b911b6000a04ac027012a0174013838b020607b407a41038716037e0128ab6815b203c559838d16b9018600b8da518aa007c780405d804e3614145838f004f01740138d3480bb009c5fc8061004e017405680c71be902b607a887b0e221c9c08f8de9114236da03dc4ad1bed0176013806100f602b402e80f5104221ec6db80171e8e37d41828c6c815b040c07a88210b6e1cdc70388ff1c150176056805d021e03d456b80191fda237c3828db71bfe06fc2d18118815b040c02ec0f500ba2b5a03dc061004e37a403d80ad01ea0a9c0a284d11b6e0d3c70540ad9b6e005c056407b804e018403d8de901be0f7432e844101ea13443d0842c81bf009c030807b1bd20cac056800f15ae03d415384d110f6208435381650dd631b2056c6cb01e901ee0308027015a037c03d8b7906622ddc11b81ac80f7009c06f80ad00c201ec6fa83310f1e053203dc1bd025e37a434b88010d023d1c08383b3040a017c03d866682070c4c6fa40df80c2037a056c061004e02b40818b7e835b2d9c09784a316fa1fbc5c1880114ce09dc00f8b24820706f408185b1025e205411581ad03a618e42f184bb100217d414841ad825e06b2083c1df04ee3162081c14d17022d9c119812f16f6041c2b086d90e3e2e0c2db8103078105360978157003e06f409782c910023804637856104ee3842056c061004e02b45bf832b0299)))) (q (q (q (ReplayFast.packedGroup 6 0x1c14394811f04c23b5c03d80a3014e16d403e847b0dfe2e9a053c705002e1ca4130811f02ae1bfc5d740a3803e005c32f8e7300061ae476b8aa30e0a1ca41309017098a028c2da807d19f5028e00b8e5f02ae067c5d4407b90d201ec7368e650b6a01f62ba870280f721a423c833b016639a2038c00f004e01c4039c22505a101c62df811f002e007c797806f1042007c7808e61059a399a037c11f107611e403782550676337468182cd19f501be3c887930e1500fe01f8bf4801f003c013852f04fd016e0108e4105ea392201fc229005308ac14f803e801f003c0138821041a2c2417c400f804e14bc1f18029004e2314007806300b623141c2402980522fe40148bef0052009c462859280b701f41bb891305aa0df201fceef1cf607840a54029805200fc02d806f004e03247078de918da245c66e406f80b600a40138db7019231b400f806f08a6186c703406f82ae2dfa02dc8210053009c014826f007100a6014803f0ada018c02d806300dd016e64d801f00b639aa037c2d1003e059c02dc1bb02c500a602d83e300b6009c2dd802904de06640cb88b503363bf4111822b1cf6007c6314063804e13243fc826d0b2e154c147823c80b7009c462856d004e231402d806305a1016e02d802680c7009c46282d501da007c03e807100c6055c5d5406384aa11e419d85f680b710ac264403f80b200fc6db802707c60cb408a869d037e376201fc03f004e37d402d822518d9016e07a8aa30e261ca411f403f804e16fc39b8225118a016c01f805d803e199c0bf8e4080b7017402d8c8c80bb3e3c02dc0f515463c7c0b140598512009a01ac05b084201ba013c027006a3fa2025c0cb08a100d601a8059004e028c067802700ba012c053807b016203d4031843908b612042b180d1055601ca068ce5b11fe3942031c34d00c5017603d805c80c716f43a7843908b6199407782531162138403184a0817711dc0ee40a780f6009c0e5870080f7028c025802701760354068834d014e01ec06f40a787a6029a06fc013175a158c5cd816d08722e7a06ac67701a301ec2e740bb804e028c05d80cf802e1f0205dc0bb004e02c41e5865d0882158c3808e570f5233ca058c0270162028a05dc32f0aee3be401380a30176005c11840bb8aee028c00980270176035442240bb8dfe2112056c3ed004219ac1ac8f6e8147028c02c40a78632106425287bd079201bc5a485130c7e082418f82e6814700d4013834d10ae21ec3fb405d9172009a02cc88d004d015e4548f1c8097009c446802700b2003c02b804b087e141402e8a590146298c096843914be296c61583530d9d028e15388ff1d26297c370848106a6116c52d405d854e141421f800f08a6297c47f8c2b14c61b3421c83430159015e02c800f0e6a009a025c059001e005c013804b054e015c02e8439038a1dd41f684c51d5e1db42b281e1029e2b34018856880bb0174091859503890176051812d001e01741f680a7054e06fc74283ab09e50176007872a80af003c00b877f00ae0a9c00780130176034474986e10e22033c007801304b2144402e8a4c81a32924067c45b090102ee007831b07da02ec2dc8565162223fc58340bb960630ac36787410cc9015e153800f002e028c02b80bb02460714565817d1d2502ee153832b07ba197422080bb022a033c5798adf15ee3a4c3a6805c819f033c1f6853d1f0208cc58940cf95d60c3c57340bb8176159457a40bb8aca2ba47998b1080af015c18d80a78b2a2bba051c0f90b2a096202bc57b11fe30ac18d8af30d9e0fb446a404b8096015c21c807b0535015e02582a7001e004c00b80a70176033c0518057148902ee19780bb0f1e2b1a05dc343090e2912053c04b054e005c61586cd014e033c056c0a3001e004c07c8a4d08d2134c2b2876f0b5e292a053c00f002e138c3bf404b801e004c00b80a7009623fc564800f16060f2479a404b95962924025828c814f02b4153800f002e029c05d80cf8536048c15886ab0be615a205dc00f002602ec1198b0308a60f2407c8a4d061a197205dca4908a62c12056c00f014e0cbc0078013002e02b45638565022a2b32056cb030aee0cbc22985651df2292a053c8ff0e75016601a802700b2029c07a4059804e016406780ad00420d3433587050176037c0688a7281bf0a4c19e848307560fd205dc021030602ec068c2a90aca0db40df80de817710e466940ad819e02ec0134059819e33b40138059019e02b4010866b0e0a199c3c08369023e159478e886301a2037e682845719f5034601086ff02ae2d02056c021150a000c35c86631d220cbc2b38a6715262a3c3c780ad0bae2a5a067c0a7004d01660138059014e02ec2348ea50cba0eac1e483390ffe0e6c59d40bb804214841198d02814f215c43d405995220ccc42b86cf017611a432e83c900b230ac577405988d219741e485c50042215c3678333069a14841168059023a30ac53b40598042198c34a814f014e016205dc8570dc21b042b38af3019e17cc05d40cf94920a9c07b40bb8042198c35286950a4208cc1168a7b029e3c5c053c2eb08ee131c05380fe8173156419440ad950a2a2c05d8a34810f0074527405d87da1f5201ac503004f00d469a80351a36000401a8087091603d440e8035010e03d401382bb00ba0aac0008117046a122c056854902d5) (ReplayFast.packedGroup 6 0x1724037870902e20fe432e815304e2156404e896080bb024402e877d18dd024664b8bbf106229fa02ec05d125231aa02ec63103821964046401798c6005c08f88ad005a23947e14017802e318c08f8005018a024402e8fc48123313c0008c4a802f1cf408f8091002e0074062803f0ac6221c53a40178e7a04e409980c5002e3fcc01f4017802e001c80888d682730244099c11f0e7904c608f83e2825b4044562412980f2008402d801914dd049e77f8220824b008400c8abe8247159428683451cb1046e38a834510d904660d08188822f00a419881150075042e1c2807b0ca50336066800105f20882084cfeb0175041e23b81dd19c9041673a83310203404401440f99f3e3adc7ef853307121012068cee504f204844ae407d834a1ac40c340398bba160c03e40358a7e00d460c80f9003e00e40688101062a02c2080c0351832007c24c81a1049623042c940f9803e0b3401340f3864e0a740ba40d1806a30641668c1d16422fbc1778139180100e601a8c1908ae164a01ac01f0a7e00e477485750b8a080408480010932068c6148179006a09ac13a85c2806b066400f8105003e14fc01c8ee9093206140848553034600d480883cd0b8a00042e1854917ce03445f88a55176a036458c40d1805a034201cc0350a7e164c00f8201202200e41348275020e21040bc80f905c2168408084130d2100d629f8109003e171401a810b01e5043e00f84990342068c2e4851d052e0dcc2f881790ab216740f583d911ba16b2085c01f005e013a079c01f0212171401a80f317ce041627f859281e70cb400f800b005e4044000820d018603cc5dc810514b503ce00f8c1d01e63002084c573065a3be42c94107803e065417f81eb03920622082cc0d163a03645f040f793b205e407b818882033fe41af40d9801a006c06c408780b6021c5db40ff800214fa07cc18b031a073c42040b18496093c05840f7908205e442f40898876133c04440f3899e302c21d405583f6091c062805508ba1a82055c1bd03ea02ac36340f1911a35e204dc1c1076a000c32f868b0e8a39cc386858501362532077c79f073a0b0201ac3c9006a1974172815e81d737a45a98df481cb17bc3f1836c819722dc0e083bb0195037e1158bc681a303443e940d98cc6197c15489ca81ab09340e6818c81a3174423840cf802a2202065c1d50d8d032613d8711002a0ecc2ab854281673c7c6c240258dfe0092058c1d7031102b62308fd0814f15dc22c409587ee3d4404a40a397ee39d45be409b82020e4a013c4691d6607dc1ef84f304a20d2c0938026811b0aa445b40898e221c9c1c9889f01b1020e1fd893308560b54041809b0a622642041c32b009a3a6c0414085826e183a041c79909b501f6000851480f700340a240738f8236da038c545090901be3cc83e680bb00043d8405b804603ca02cc25101d500fe046801e807700ec00f40118022007a016c0010251003e0bd800e805300b400f4027897e04fa00fc0270a5e0bb4007c027001e049413f8027001e0494044400f803e3024013800f00b200fc00f805a801f017401f801f0052003c00b875101ea0fb40108e8d09aa3922031c1b7010901662b2803f803e009c02c803f0192321201fc01f007e391a02cc059003e00a40078e19002e018c07a4059803e37d401f801f0052003c013805d044a321c02c82f918f601ba02ec027001e007c01f801700ba391c63d82f880df1b146414063922e392202cc22518e500fe493801f801e047c01382f90b26003c00b801f015a003c01f811f05f2009a01fc02902c5007e007811f004e0be4013800f00de00fc038801f00b2009c007806f007e01c400f811f004e018c2da83b904da326a031c01700e619d40318ca280e7018c64f401f823e005c00f80a71c1a005c40c8e6a80e3003c08f802705f201c201fc06f001e047c014802700e600fc17c8e3918fa09b41dc85b500f6028c07a403f80e601f42dd801f00e6047c00b803f00fb005c71c886901e901ce08f8073044a0be463e40738b7e047c00b801f15463cbc39487050eb601cc03e807a80e7047c00b8f2f088a3c743bd85cd068210b4039847308de103427b8a050dea11ec1df407d85f204f46f6407b85f238d2037c56500dd01ce00b866b02c901be01480f5004e003c014806f00e617ac41085eb001e047c013808300f901ce00b801f08f2194403d80f480df003c013806f0bd601ca037c5bf023e005c00f8f2f00dd016670680c918d900a602c80291811016e43780c91c8d00a60148059001e005c0138c8504da20042f98104805301640078017004e02cc2b28029003e392467682c5055a016c0de80b111a500a600f80170b7e15dc723826f0a0e1e44014870a816701640078027124e37d42e381af1c8e39042ba84de816309745cb40a78b7600fe137803e80f721a419d84071cd1016603d800f023e009c02c82f90af90166007811f004e0be402c807b001e009c05880171186008442380a70e5222ac2168c9b088a09b40698e668163005c23b80210322230c053c4d30ae101ee007811f004e0be403d859281471114156859b1f5901ee013800f00e201ec03182d0810716d41dc826d05a101f600b807d1e0211143dc86cf01460ab42698f3901062dd2051c063193901f60318c9880f7208400f80170cbe39cc00186b91546)) (q (ReplayFast.packedGroup 6 0x37a2047c02b011d0436195800a800b001414c408f800a023a055c0050155032600280c8819700140654107800a0a52051c005014500960028024806700140194061800a0182082c0050219040e002847e81f7001410740f9800a100a079c0050ab503b6002849a81d300141b340e7800a18b2071c005099503660028ebc81af00140ae40d3800a130a068c0051e95031600284bc8183001423840bd800a16aa05dc0051ce902a60028932814f0014082409b800a039a041c005087901e6002811080eb0014071406f800a03a2005c00500150176002815480ab001437f403d8662049a015c0a71dd5009e2438026802f01e40074011800a07ec06984e900520cc402a8e75003d00263f080058012158402e806f002e05a40d58005007a10940149011001200ac00883790ca60364735406f80121584037800500ba00ac01e8fc11a0901be002816280b33ecc25785e90cde190200bc03d0262001602c803d084a00a402e90110056047c0088005199e3f045a18dc50d4e0a2c00b8de117de134c22a4059807a1094014805d0932068c2e4880d06e602a40d088c1002203b480880d10181002601e811f010602f4808800900b204b4570806f15fd016600480bd0106017401e802b023e004402c8dd51c4a06ac0b48e5d01b22e8202cc009007a047c02c8dc10516375c01582a9001200f408f8dc1017a017480884250022001466680171686134c3ac8bec80b3004400d8009017a017424c81a1005617241b9806f00b2387c67282a7086601d45c4406f80ba06ac0374075854a19243af4009871602f402e9011007a0314016805d007a00ac7e0808319ee017401e802b1f82047c666805d007a00ac7e08009167602f424c81a103460014044880d008233e432380a91182075c1ed814900e9002605e805d007a00ac08f80110012036404d811500b2375a04dc00d0022006c02e803d00563f0405d8cf10206026a05ec03d084a00a2041c03d084a00a405e803d00ba047c24c819b01ae03cc07c8dd71c4e17240b48365174601ec0418c1481f3004406b802b04b617ac07680c501f2339415386df03c2066418185ac81f3017401e811f0356374a079c05d202200f408f812d160206ac57040d781ae00f40158b530bed035e02e802b007a047c7e08ccc817b00ac01e801104b611e427e8cf280bb02ec05e80d71c0a00f42128029023e36cc015801120222b5404480d91bca01745bd40d7807a109405d80bd0052047c6d9802b0022035c7018cd9054e2d4c4958de50dba017407d8e7316f622dc6fe40d7817602f401e84250052047c6d9802b051637945a98cd8817b158406b80bb1c1e02f405d803d005610947068029051637a45a98cdc817b02f401e40d7807a047c039803d084a00a405d802b002202246f4805d20222dfc05fc0d915ad02ee01e84250052404413f856315f600f405f8011069a035c7ca84410e7e197420d83870176110439f84b5007a109401481370a96197420d84990342002408a828b086a0f9413a875e8177158c72b803d0022035c212802900560364008803d08ee3b3c05d80bf069a109459d805d020d02fe20e803c817b047c039402b818a365c01e811f018a35ac2b1802a80b317241b984990342068c01e8425002203b402c810e805700ac58485c906e600f42128029093206840d1801101da03140028561017a171405f821b021e362205fc56110ce00f421280292022004406281ab02d201bc55d84431b4236b45b1801b0a5902f601e8425005212640d180c5017a06ac0378da6817b004407680c5017a361a015cb09018a0e3c2e48373007a10940148499034203cc808801101da031407c801b1d561124268800d16c207645f380bf02c200aa07cc03d084a00a480880c5156d031e2b28cf6807b031c01e40c38bb6381205ec2c70b3100f601e80bd026a3dfa05ec56d101a00a424c81a3034217241b99011002203b406888c1018202a605e80a88183119c126813880b300a400880ed00b1029e09084b706c102460c2819705ae0652008c0c3002100b60168a8c80e307ac2a7811880bb0014053805c805b2acc7e08ae0802f0fec17482be802302bc00b801118b2047c7e2401780221f7c0168c628023027403880170122030431d801718f203e40488071027a32540088b530ac233c209ec0c1012208e464d40f9818202440388017018a3134629823918ad024604880c1818a315407c80c1190903e600b8c78818301c40088089193902462db8091005212640d085c900b20a5c3238373202203e40cc8f8903a207ac0b8800503b2030207cc499034217243238373202200140c7875f145e195407c4059a02201640fb84c104f104e643e865c826714d42988eb681e717241b98375043a03ca038c07102660b42087c80d00120454062813907b2025403f8649021d04e6004811502be073c460413381ee04a613a88be80e300a401dc8850075005e00b82d080bb01c40144017802e03ec02e809d800202460578c6c80bb00247cc805d0052005c0378b2d00e300141e580910951017600b802900a2404402e88cd00e202742a2864c813b1e7418483fc80e301bc1f985470c99017600b802900de40443ef805d013a0f0c16d807104f20162043c129010d0276279801680bb005c808800500ba0eac1a3809185960fca037c0050f32) (ReplayFast.packedGroup 6 0x12009c001005200240098031002e03dc0384017860e00c2009c001002e00a44ec80850026003c07785fd117e0dba00bc00100522764004827504ee03dc00b802f849a00f200bc001005209d41218841023202440c54013802609dc24a853700f1004e00080130052276400785450a8e0e1c1a380090182093400b84a5005e19244208071032500be00080290486024408c4017800200a400486f10c9203da009c0010052003c2a28547070e0d1c1d5873f09fe0024195824101c204542528035031a06dc0178b7f00261a04367889b0365004e1418ad6801f002406c800f0026013c00085c906e600a40568499119a3d4404a854910820adc0a38106802700040148499034217241b980ad01b2004c01d83ff0432025c15b841503321464083806f049a0442009c001001e17241b98029015a126406c80091d6e005c24e807f056e197428c806f049a004c420401780023adc2e48373005212644ec80090266124c01d8017014607a412680f7007b084c060403b8012194c00085c906ca00a424c819b070a01ec2c9400f800200a424c819b0b920dcc1b280ad001202a43198eb7001e12440858592801f0adc3ce865c8013003c01d8009044100ce0008563111a1c0405781091cad00be0008563111a1c0472b8089117100264ec80092022035408680330122062408c8841048622fa004c03b001200bc80880d50be60474110878b020a00c40308841092a0784323803d07aa19741a380dd084601dc0db81b10d9e043c00087f7114a1c046fb8dfb1112216c2768df2807b011c160403b81aa12640208841054a1f1c01d849304e601e201dc0090932172415980ad01b227648088033012200ec372810680770384033865c8067063403280c08047091406b401f845600ca00bc09f01420124517400f8012007a000c0cd0002003c00b8d78801f0004007804b0441005e446800f009609fa009c763009d003e01d85b9041a003c01f80130002008c1948017000e069403e8ecb032e1f6c048824d04ea00f40364017802e00ec2dc83291ba500f616180b50086031406d83808047008c442803a804700f40098055001e158c026803b0b720cc400980bb013a008c0298c0f01e62ffa029c00f0ac601341988013017600044238713115e39347ad8e20809b00ec106800f007e004c01790110f82001c029403d8f82003a009c013041a003c01f803b066216e42af9011000e00f405c8ac8807b003c009800d10fd00ee13f800e8027016c01d800f013a182c3678013007a01342b186ad199901362a6800e807b003c465800f007a027430586cf00261ab4026867719c90136007809d0c161b3c00986ad011a29ca01ec013001e232c04e800f084a008c32f870d000619f430587490d9e02340e083b5010222dc4a686ad0eae1dac02f839305460fac27c81f103ca136439986d68077016c01e800f013a008c2b180030dfa004c2b2803b009a16e402e8ae10d0e387a02ec00f013a008c2b180f31c99016e0078565001e158c72a8053801e02740118563066204542e98e56807b004c01d800f013a008c2b1860b0d9e000401e805315f2033c356829280a7003c04e802300061bf434383690ac600ec2b2804d0b72197c351820d067e0b4c22083ab01060544262834919e2014c1b6404d9c9e1a1c57f403d801e049c04e85630c161b8406382a71256395201dc00f041a404401f40178ac6003a009c87f001f000400b8b7f00aa005c0098001001e2d9c0008b7b0ac222145c1400f801e00ec0178511000215e401e403b8076004e009801700022dfa009c013001e00044438cdc80270cc405d8001002603fc56b809d066202ec000805b000e33746ff82a711be018c7c3400f802e003c0008331003e02ec5a34017801e000400b85bd009a005402e8117057a34cc69680ed0cda1ab4654405d809a005c2de809d000202ac05381a51bd2017400d8ad681570af400b40a7809a000400b9011066616f4028819503c237a406481210d9e162a051c1e703d201b2026c0011b6e144400bc0011c1e000404e800f002e34d201dc0011b6d005e80880be802700046f4400f8002003c15382a919c205ec07a400f802608cc115800f0076005c0008331009a0af405580a702062e045b387750f1e131405184a30dd902ae15e80011b6e000419880cb0156379c3c78dea809b004c115800f007604bc00083310186002c02680b71b7a02ac6f740c380022dfc081800e814f000419880bb16ed004e01d809d0002004c09683990186085437086d90dba1ae4739800f11ce23640f081950336078c5b380a7157d030e0078001170a029c0618adc825b083400980011135040e19880ba8027004c007803b025e0cc43c78103073204b2097c001066202ec097412d879e005c00083310145040e15e817b121d004e0008103002606f4485880104aa1ff466f41038002003c198810301762e02081c03b001e0cc40818255032e06640cd81e1017604b207ac2bd01e904b6000812f03021af4739858b166d040e01d817b001e000408180a7025e15fc3fe819b0966065408b81e11e622e12081c03b02f6003c04e80010662040c56b801b025900ee0bd803a825b08cc44a41278aea3c0a025c5290912012a090ccc7184e2a1c59b85df19b1047e135825e81af09ac06b411184ce09cc036410f9172))) (q (q (ReplayFast.packedGroup 5 0x2334110400f800a000c0048023000e00940078871004f000c3fb400f8002312c1f08aad1ae6003c6bd4025800200240038003000a158c013802507c2363402b8d98804f000408d4025804a21c46164025800221c46758a8d00d233d2011c003000a01ca00fc195000200a4002801507be005c12480d10146062400080030012021c0f08029048a0924002814100e608843fb80070c8e199c01986cf113606d200bc001013615bc03a4015801209e2001c0010052000c00a8ecb1e76078412a8017004a2d8436f82a7167d005e0008029048a169a00ac003002a005c2a48652802f00040018015003e2e4c5218017000e2cac00d866b1e0232045cf8441004d007e0008017000e00540018653148e2e5c2a48b2d003640547808441004e2ea200bc015000600145b74015800a007c02a8015000235ac66784011b89005602a80fb002a15840118017005600b42a483a30032006c5dd402d805a3f04601801915d100b65e58019152900ae00080170052008c00a8561000e01543338f010cd621ec6408ce5088224fc1d8802b1a12238c67f402b8a92009c68140178002008c00380fb0056005c333887b19d900ae0008af08047000400a856101f6001400f802b005a008c6c8402d803e3302015c8db0a922fa400c8aba8047001c02a8005003e19ac05940158002001c02a80fb000a007c00a8d81197a36345f1822f15650056000800701f600546758c050c862bb200ac0010052001c02a80fb000a007c016801519ca2f1400c8f01127e33d41d888e319e100567e0887b112e2ffa001c00100524044002801f000600541c7401f800200a4223801108d6091404740158002014400180150052001427f854901fa2f9c46d8ab7003e199c01c86cf04ea03dc01781a107be06540f0894d1ad23c046cf401f8002364200ac0010052099400a838f0a9223340174015800200a42358023005d000e000805101b2001401585490ada0f8c01d83850006164c05481631f821dda001c0150032029401c865f000619ac12a867f0276320400f8894807700040228028805700040149011000200a4028802b005e06843e1819504aa07846f8402f800200a407b803b005e01b201cc197033606640f0808b100a01ea015c00500a20c5c0158129000200e42a58fab01c500ee0008029063a076c77a4027800200a412582510056026a00bc0010032006c0954013854e070406f80ca801f006c02b4005800a00260008100800b003c1108001001e0024014800513b213fc0098265119a02a408680f700da093410980c10062024c3fb80e708da005c380888d102222e200bc00101d635e2002c469004e) (ReplayFast.packedGroup 4 0x39418a801b001e3162012c02709a211f42a140218002009c0058003005200146d78de316ee00446b880370026319c6f3800f062a03da00fc00d10f100660008003005200146b084ff0fd1005e0018d7880230004001802909fe11ac636852b000200a427f80110006382c2228009000e005c2b0901515b5005e56a88eb1c05005600884ff0245002e0008029001617cc06a800f800200a423580090006001403982210fee001c082878b04ee00c4236819b0346210439081e101d214fc089800f05ba0f840ac8ab6801f00040018009003200845698ab710222b42005c0010012000c014800f0016021c13289d90ebe028c1818198801f0c7412681430181002e0008015002e00a4005801f0509002e0008015002e00a4007800a803f0004014800f848a08ac007400b800200a418b80090182007c0c680650015007e0008015002e00a42ae8efd023e003c115818d036e00b200bc0010a9600a4058825108c60c5406980bd0aba016200ac0010012000c014801501a2007c0d18841002e094475988e3018201940358025005500b60048003000a01cc3fb800711be03c2015c001036e00240018029000a01cc11080070cb6066433381e11131009604387c70146026200bc00100520054068801f108200240018005002e08ac122800f010e)) (q (ReplayFast.packedGroup 3 0xc2b18029002a00144468002800b000c2b1802700160024002800d16da2b1400e82a7003d0036001856300122bec001801d0012001c76c80268007000c00c8011002d000e00080270052003c054800b0012000c00282a700262afc5b38beb001a049407240138012000c56b8013004e002400386428027003c05480270016000c58d803500262fda007c001000637d4010802700160024001800509a2003c00c801116ae2ab41b58350801f00040108003004e002c0148005054e006c5b38037164a003c43d87a11022093435380f91e49006e0008027054e00842688003001200a40028fd9004a2afc6da800d01ee) (ReplayFast.packedGroup 0 0x40048023000e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28657 : (runProg 6 (evenMask 217) (s28657,get4 s28657 0) p28657).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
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
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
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
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z741 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1311 := (m.upC 25 0 [24, 27, 57] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1379 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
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
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1480 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1486 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1505 := (m.upC 28 1 [30, 24, 60] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1632 := (m.upC 31 0 [29, 27] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1648 := (m.upC 31 1 [29, 27] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1652 := (m.upC 31 1 [27, 23] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1705 := (m.upC 32 1 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1725 := (m.upC 33 0 [35, 37, 1] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1733 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1912 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1918 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1958 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1967 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2027 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2028 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2153 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2158 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2178 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2193 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2208 := (m.upC 42 0 [46, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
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
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2327 := (m.upC 44 1 [45, 40, 60] (by decide))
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
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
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
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2468 := (m.upC 47 0 [39, 63] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2638 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2967 := (m.lowC 57 0 [56, 59, 61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3146 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3190 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3249 := (m.upC 62 1 [60, 58, 46] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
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
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4060 := (m.poolC true [11, 19] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 44] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 44] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [42, 44] [32] 0 1 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 44] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 44] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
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
  have Z4981 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 38, 44] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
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
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5110 := (m.poolC true [13, 22, 44] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5122 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [13, 38, 44] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [13, 44, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 44] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 44] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 44] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 35, 42] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 35, 44] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 37, 44] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 41, 44] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 42, 44] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 44, 55] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 44, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 44, 61] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [19, 26, 38] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 35, 38] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 35, 44] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 42, 44] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 35] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 35, 37] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 35, 38] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 35, 42] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 35, 44] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [35, 38, 42] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5879 := (m.poolC false [5] [15, 63] 1 0 (by decide))
  have Z5895 := (m.poolC false [12] [15, 63] 1 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [15] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [15] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 12] [15] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [15] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [15] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 33] [15] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 34] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 40] [15] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 51] [15] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 53] [15] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 54] [15] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6043 := (m.poolC false [5, 12] [63] 0 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 40] [15] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 51] [15] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 54] [15] 1 0 (by decide))
  have Z6087 := (m.poolC false [5, 54] [63] 0 0 (by decide))
  have Z6090 := (m.poolC false [5, 57] [15] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 60] [15] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 17] [15] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [15] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 34] [15] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 40] [15] 1 0 (by decide))
  have Z6146 := (m.poolC false [6, 51] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 54] [15] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 60] [15] 1 0 (by decide))
  have Z6250 := (m.poolC false [10, 24] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6259 := (m.poolC false [10, 34] [63] 0 0 (by decide))
  have Z6278 := (m.poolC false [10, 54] [15] 1 0 (by decide))
  have Z6294 := (m.poolC false [12, 17] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6314 := (m.poolC false [12, 34] [15] 1 0 (by decide))
  have Z6318 := (m.poolC false [12, 36] [15] 1 0 (by decide))
  have Z6322 := (m.poolC false [12, 40] [15] 1 0 (by decide))
  have Z6323 := (m.poolC false [12, 40] [63] 0 0 (by decide))
  have Z6326 := (m.poolC false [12, 51] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6333 := (m.poolC false [12, 54] [15] 0 0 (by decide))
  have Z6334 := (m.poolC false [12, 54] [15] 1 0 (by decide))
  have Z6335 := (m.poolC false [12, 54] [63] 0 0 (by decide))
  have Z6338 := (m.poolC false [12, 57] [15] 1 0 (by decide))
  have Z6346 := (m.poolC false [12, 60] [15] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 33] [15] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 34] [15] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 36] [15] 1 0 (by decide))
  have Z6371 := (m.poolC false [17, 36] [63] 0 0 (by decide))
  have Z6374 := (m.poolC false [17, 40] [15] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 51] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 54] [15] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 57] [15] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 58] [15] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 40] [15] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 51] [15] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 58] [15] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 60] [15] 1 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6542 := (m.poolC false [33, 40] [15] 1 0 (by decide))
  have Z6546 := (m.poolC false [33, 51] [15] 1 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6554 := (m.poolC false [33, 54] [15] 1 0 (by decide))
  have Z6558 := (m.poolC false [33, 57] [15] 1 0 (by decide))
  have Z6566 := (m.poolC false [33, 60] [15] 1 0 (by decide))
  have Z6569 := (m.poolC false [34, 36] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6574 := (m.poolC false [34, 40] [15] 1 0 (by decide))
  have Z6578 := (m.poolC false [34, 51] [15] 1 0 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6583 := (m.poolC false [34, 53] [63] 0 0 (by decide))
  have Z6586 := (m.poolC false [34, 54] [15] 1 0 (by decide))
  have Z6594 := (m.poolC false [34, 58] [15] 1 0 (by decide))
  have Z6602 := (m.poolC false [36, 40] [15] 1 0 (by decide))
  have Z6606 := (m.poolC false [36, 51] [15] 1 0 (by decide))
  have Z6610 := (m.poolC false [36, 53] [15] 1 0 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6626 := (m.poolC false [36, 60] [15] 1 0 (by decide))
  have Z6630 := (m.poolC false [40, 51] [15] 1 0 (by decide))
  have Z6634 := (m.poolC false [40, 53] [15] 1 0 (by decide))
  have Z6638 := (m.poolC false [40, 54] [15] 1 0 (by decide))
  have Z6646 := (m.poolC false [40, 58] [15] 1 0 (by decide))
  have Z6650 := (m.poolC false [40, 60] [15] 1 0 (by decide))
  have Z6657 := (m.poolC false [51, 54] [15] 0 0 (by decide))
  have Z6658 := (m.poolC false [51, 54] [15] 1 0 (by decide))
  have Z6659 := (m.poolC false [51, 54] [63] 0 0 (by decide))
  have Z6674 := (m.poolC false [53, 54] [15] 1 0 (by decide))
  have Z6694 := (m.poolC false [54, 58] [15] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 60] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 10, 40] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 10, 60] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 12, 53] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 12, 54] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 12, 57] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 12, 58] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 12, 60] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 53] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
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
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 36, 53] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 36, 60] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 40, 57] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 51, 58] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 51, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 53, 58] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 53, 60] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 54, 58] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 57, 58] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 57, 60] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 58, 60] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 12, 57] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 36, 53] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 51, 58] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 51, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 54, 60] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 57, 58] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 58, 60] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [6, 10, 60] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 58] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 34, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 36, 51] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 51, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 51, 60] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 54, 60] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 57, 60] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [6, 58, 60] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [10, 24, 51] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [10, 34, 57] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [10, 36, 53] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [10, 36, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [10, 51, 53] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7385 := (m.poolC false [10, 51, 57] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [10, 51, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [10, 53, 58] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [10, 53, 60] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [10, 57, 60] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [12, 36, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [12, 36, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [12, 36, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [12, 51, 53] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [12, 51, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [12, 51, 58] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [12, 53, 60] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [12, 54, 60] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [12, 57, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 36, 53] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 51, 58] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 58, 60] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 33, 51] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 34, 51] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 36, 51] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 51, 60] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 57, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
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
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [34, 36, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [34, 51, 53] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [34, 51, 57] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [34, 51, 58] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [34, 51, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [36, 40, 51] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [36, 40, 53] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [36, 51, 53] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [36, 51, 57] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [36, 51, 58] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [36, 51, 60] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [36, 53, 58] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [36, 54, 60] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [36, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [40, 58, 60] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [51, 53, 58] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [51, 53, 60] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [51, 54, 58] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [51, 54, 60] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [51, 57, 58] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [51, 57, 60] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [51, 58, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [53, 54, 60] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [53, 58, 60] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [54, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [57, 58, 60] [] 0 0 (by decide))
  intro h5 h9 h21 h50 h51 h55 h57 h66 h67 h74 h77 h83 h85 h114 h116 h119 h127
  have u5 := negOk (f:=f) (i:=5) (fun eq => h5 ((cell (p:=z) (x:=4) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := posOk (f:=f) (i:=83) ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mpr h83)
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u19 := (R u83 Z936 83)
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
  have u63 := (R u127 Z3211 127)
  have u128 := (R u127 (R u112 (R u96 Z3300 96) 112) 127)
  have u81 := (R u113 (R u83 (R u65 Z872 65) 83) 113)
  have good : Claims4 f s28657 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4945,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u96 Z1236 96),Z6558,(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R Z2024 u119 119),(R (R Z7148 u55 55) u119 119),(R Z2024 u119 119),(R Z2024 u119 119)⟩,⟨Z3054,(R Z7784 u116 116),Z3054,Z3054⟩⟩,⟨⟨Z310,Z5145,Z310,Z310⟩,⟨(R u32 Z1425 32),(R Z6779 u77 77),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2219,(R Z7377 u116 116),Z2219,Z2219⟩,Z3378⟩,⟨⟨(R Z538 u9 9),Z5368,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1604 96),(R Z6873 u116 116),(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2361 48),(R Z7482 u77 77),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3637⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z6046,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,⟨(R Z1865 u116 116),Z7006,(R Z1865 u116 116),(R Z1865 u116 116)⟩,⟨Z2750,(R Z7706 u116 116),Z2750,Z2750⟩,Z3881⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4976,(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R Z1301 u81 81),Z6634,(R Z1301 u81 81),(R Z1301 u81 81)⟩,⟨(R u112 Z2073 112),Z7172,(R u112 Z2073 112),(R u112 Z2073 112)⟩,⟨Z3139,(R (R (R Z7804 u55 55) u116 116) u119 119),Z3139,Z3139⟩⟩,⟨⟨(R Z352 u67 67),Z5201,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u21 Z1474 21),Z6799,(R u21 Z1474 21),(R u21 Z1474 21)⟩,⟨Z2240,Z7396,Z2240,Z2240⟩,Z3443⟩,⟨⟨Z616,Z5537,Z616,Z616⟩,⟨(R u96 Z1650 96),(R (R Z6897 u55 55) u119 119),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u48 Z2405 48),Z7522,(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3699⟩,⟨⟨(R u83 Z1016 83),Z6142,(R u83 Z1016 83),(R u83 Z1016 83)⟩,⟨Z1918,(R Z7025 u116 116),Z1918,Z1918⟩,⟨(R Z2786 u114 114),Z7725,(R Z2786 u114 114),(R Z2786 u114 114)⟩,Z4757⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z5058,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u74 Z1339 74),Z6724,(R u74 Z1339 74),(R u74 Z1339 74)⟩,⟨Z2136,(R (R Z7316 u55 55) u119 119),Z2136,Z2136⟩,⟨(R Z3208 u128 128),(R (R Z7823 u55 55) u119 119),(R Z3208 u128 128),(R Z3208 u128 128)⟩⟩,⟨⟨Z405,Z5260,Z405,Z405⟩,⟨(R u32 Z1520 32),Z6840,(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨(R u112 Z2286 112),(R (R (R Z7440 u55 55) u77 77) u119 119),(R u112 Z2286 112),(R u112 Z2286 112)⟩,Z3495⟩,⟨⟨(R Z697 u10 10),Z5667,(R Z697 u10 10),(R Z697 u10 10)⟩,⟨(R (R Z1737 u33 33) u50 50),(R Z6943 u77 77),(R (R Z1737 u33 33) u50 50),(R (R Z1737 u33 33) u50 50)⟩,⟨(R u48 Z2471 48),Z7543,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3763⟩,⟨⟨(R u21 Z1105 21),(R Z6323 u77 77),(R u21 Z1105 21),(R u21 Z1105 21)⟩,⟨Z1950,(R Z7071 u77 77),Z1950,Z1950⟩,⟨(R u113 Z2939 113),(R Z7742 u116 116),(R u113 Z2939 113),(R u113 Z2939 113)⟩,Z4904⟩⟩,⟨⟨⟨(R Z272 u5 5),Z5093,(R Z272 u5 5),(R Z272 u5 5)⟩,⟨(R Z1385 u19 19),(R (R Z6744 u55 55) u119 119),(R Z1385 u19 19),(R Z1385 u19 19)⟩,⟨(R u74 Z2177 74),Z7357,(R u74 Z2177 74),(R u74 Z2177 74)⟩,⟨Z3322,(R (R Z7844 u55 55) u119 119),Z3322,Z3322⟩⟩,⟨⟨(R u74 Z504 74),Z5293,(R u74 Z504 74),(R u74 Z504 74)⟩,⟨(R u96 Z1558 96),(R Z6857 u116 116),(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨Z2333,(R Z7460 u77 77),Z2333,Z2333⟩,Z3560⟩,⟨⟨(R Z772 u77 77),Z5951,(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R (R Z1815 u67 67) u115 115),(R (R Z6988 u55 55) u119 119),(R (R Z1815 u67 67) u115 115),(R (R Z1815 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2577 49) 51),Z7688,(R u51 (R u49 Z2577 49) 51),(R u51 (R u49 Z2577 49) 51)⟩,Z3860⟩,⟨⟨Z1148,(R (R Z6386 u55 55) u119 119),Z1148,Z1148⟩,⟨Z1971,Z7121,Z1971,Z1971⟩,⟨(R Z2993 u114 114),(R (R Z7765 u55 55) u119 119),(R Z2993 u114 114),(R Z2993 u114 114)⟩,Z4928⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4949,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u96 Z1244 96),Z6574,(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R u48 Z2032 48),(R (R Z7154 u55 55) u119 119),(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3081,Z7790,Z3081,Z3081⟩⟩,⟨⟨(R Z322 u5 5),Z5167,(R Z322 u5 5),(R Z322 u5 5)⟩,⟨(R u32 Z1432 32),(R Z6785 u77 77),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨Z2228,Z7382,Z2228,Z2228⟩,Z3393⟩,⟨⟨(R Z559 u67 67),Z5376,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u127 (R u96 Z1608 96) 127),Z6877,(R u127 (R u96 Z1608 96) 127),(R u127 (R u96 Z1608 96) 127)⟩,⟨(R u112 Z2375 112),(R Z7486 u77 77),(R u112 Z2375 112),(R u112 Z2375 112)⟩,Z3661⟩,⟨⟨(R (R (R Z932 u66 66) u81 81) u114 114),Z6070,(R (R (R Z932 u66 66) u81 81) u114 114),(R (R (R Z932 u66 66) u81 81) u114 114)⟩,⟨(R Z1870 u116 116),(R Z7010 u116 116),(R Z1870 u116 116),(R Z1870 u116 116)⟩,⟨Z2763,Z7710,Z2763,Z2763⟩,Z4124⟩⟩,⟨⟨⟨Z152,Z4992,Z152,Z152⟩,⟨(R Z1306 u81 81),(R (R (R Z6657 u55 55) u116 116) u119 119),(R Z1306 u81 81),(R Z1306 u81 81)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7299 u77 77),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u127 Z3146 127),(R (R Z7808 u55 55) u119 119),(R u127 Z3146 127),(R u127 Z3146 127)⟩⟩,⟨⟨Z360,Z5212,Z360,Z360⟩,⟨(R u21 Z1484 21),Z6804,(R u21 Z1484 21),(R u21 Z1484 21)⟩,⟨(R u48 Z2248 48),(R Z7402 u77 77),(R u48 Z2248 48),(R u48 Z2248 48)⟩,Z3449⟩,⟨⟨Z634,Z5545,Z634,Z634⟩,⟨(R (R u96 Z1658 96) u128 128),Z6925,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,⟨(R u127 (R u112 Z2430 112) 127),Z7529,(R u127 (R u112 Z2430 112) 127),(R u127 (R u112 Z2430 112) 127)⟩,Z3706⟩,⟨⟨(R u83 Z1023 83),Z6166,(R u83 Z1023 83),(R u83 Z1023 83)⟩,⟨Z1923,(R (R Z7031 u55 55) u119 119),Z1923,Z1923⟩,⟨(R (R (R Z2888 u116 116) u119 119) u128 128),(R (R Z7729 u55 55) u119 119),(R (R (R Z2888 u116 116) u119 119) u128 128),(R (R (R Z2888 u116 116) u119 119) u128 128)⟩,Z4773⟩⟩,⟨⟨⟨(R u65 Z221 65),Z5063,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u74 Z1347 74),Z6728,(R u74 Z1347 74),(R u74 Z1347 74)⟩,⟨(R Z2158 u10 10),Z7343,(R Z2158 u10 10),(R Z2158 u10 10)⟩,⟨(R u127 Z3256 127),(R (R Z7829 u55 55) u119 119),(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩,⟨⟨(R u65 Z446 65),Z5264,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u32 Z1530 32),(R (R Z6844 u55 55) u119 119),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2304,(R Z7445 u77 77),Z2304,Z2304⟩,Z3519⟩,⟨⟨Z717,Z5712,Z717,Z717⟩,⟨(R (R Z1762 u66 66) u114 114),Z6952,(R (R Z1762 u66 66) u114 114),(R (R Z1762 u66 66) u114 114)⟩,⟨(R u112 Z2476 112),Z7547,(R u112 Z2476 112),(R u112 Z2476 112)⟩,Z3816⟩,⟨⟨Z1134,(R (R (R Z6334 u55 55) u77 77) u119 119),Z1134,Z1134⟩,⟨Z1956,(R Z7079 u77 77),Z1956,Z1956⟩,⟨Z2962,Z7749,Z2962,Z2962⟩,Z4910⟩⟩,⟨⟨⟨Z283,Z5106,Z283,Z283⟩,⟨(R u83 Z1395 83),Z6765,(R u83 Z1395 83),(R u83 Z1395 83)⟩,⟨(R u74 Z2182 74),Z7363,(R u74 Z2182 74),(R u74 Z2182 74)⟩,⟨Z3326,(R (R Z7850 u55 55) u119 119),Z3326,Z3326⟩⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z5305,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨Z1572,Z6861,Z1572,Z1572⟩,⟨(R Z2343 u77 77),(R Z7467 u77 77),(R Z2343 u77 77),(R Z2343 u77 77)⟩,Z3572⟩,⟨⟨Z777,Z5974,Z777,Z777⟩,⟨Z1822,Z6993,Z1822,Z1822⟩,⟨(R u51 Z2634 51),Z7692,(R u51 Z2634 51),(R u51 Z2634 51)⟩,Z3866⟩,⟨⟨(R u83 Z1191 83),Z6494,(R u83 Z1191 83),(R u83 Z1191 83)⟩,⟨Z1977,Z7126,Z1977,Z1977⟩,⟨(R Z2998 u114 114),(R (R Z7772 u55 55) u119 119),(R Z2998 u114 114),(R Z2998 u114 114)⟩,Z4932⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4967,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R (R Z1275 u9 9) u17 17),(R (R Z6586 u55 55) u119 119),(R (R Z1275 u9 9) u17 17),(R (R Z1275 u9 9) u17 17)⟩,⟨(R u48 Z2050 48),(R (R (R Z7159 u55 55) u116 116) u119 119),(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3105,Z7794,Z3105,Z3105⟩⟩,⟨⟨Z330,Z5184,Z330,Z330⟩,⟨(R u96 Z1446 96),(R (R (R Z6789 u55 55) u77 77) u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2232,(R Z7387 u116 116),Z2232,Z2232⟩,Z3424⟩,⟨⟨(R Z564 u67 67),Z5397,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1633 32),Z6881,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u112 Z2385 112),Z7513,(R u112 Z2385 112),(R u112 Z2385 112)⟩,Z3668⟩,⟨⟨(R u83 (R (R Z983 u67 67) u81 81) 83),(R (R Z6087 u55 55) u119 119),(R u83 (R (R Z983 u67 67) u81 81) 83),(R u83 (R (R Z983 u67 67) u81 81) 83)⟩,⟨(R (R (R Z1894 u5 5) u33 33) u53 53),Z7015,(R (R (R Z1894 u5 5) u33 33) u53 53),(R (R (R Z1894 u5 5) u33 33) u53 53)⟩,⟨Z2774,(R (R Z7714 u55 55) u119 119),Z2774,Z2774⟩,Z4216⟩⟩,⟨⟨⟨Z159,Z5005,Z159,Z159⟩,⟨Z1312,(R (R Z6694 u55 55) u119 119),Z1312,Z1312⟩,⟨Z2110,(R Z7304 u77 77),Z2110,Z2110⟩,⟨Z3163,(R (R Z7813 u55 55) u119 119),Z3163,Z3163⟩⟩,⟨⟨Z380,Z5230,Z380,Z380⟩,⟨Z1505,Z6832,Z1505,Z1505⟩,⟨(R u48 Z2261 48),(R (R (R Z7407 u55 55) u77 77) u119 119),(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3456⟩,⟨⟨(R (R Z644 u5 5) u9 9),Z5603,(R (R Z644 u5 5) u9 9),(R (R Z644 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6932 u77 77),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u112 Z2434 112),(R Z7533 u116 116),(R u112 Z2434 112),(R u112 Z2434 112)⟩,Z3733⟩,⟨⟨(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R Z6278 u55 55) u119 119),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1065 u5 5) u17 17) 21) u53 53)⟩,⟨Z1930,Z7036,Z1930,Z1930⟩,⟨(R u113 Z2924 113),Z7734,(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z4799⟩⟩,⟨⟨⟨Z247,Z5068,Z247,Z247⟩,⟨(R u74 Z1353 74),Z6734,(R u74 Z1353 74),(R u74 Z1353 74)⟩,⟨(R u74 Z2166 74),(R Z7347 u116 116),(R u74 Z2166 74),(R u74 Z2166 74)⟩,⟨(R u48 (R u32 Z3280 32) 48),(R Z7836 u116 116),(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨(R u74 Z488 74),Z5269,(R u74 Z488 74),(R u74 Z488 74)⟩,⟨(R u32 Z1534 32),Z6848,(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2313,(R Z7451 u77 77),Z2313,Z2313⟩,Z3525⟩,⟨⟨Z736,Z5743,Z736,Z736⟩,⟨(R u51 Z1775 51),Z6957,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨(R u112 Z2481 112),(R (R (R Z7553 u55 55) u116 116) u119 119),(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3829⟩,⟨⟨Z1140,Z6358,Z1140,Z1140⟩,⟨Z1960,Z7086,Z1960,Z1960⟩,⟨(R (R Z2970 u50 50) u57 57),(R Z7754 u116 116),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩,Z4916⟩⟩,⟨⟨⟨(R Z295 u66 66),Z5122,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨Z1402,Z6771,Z1402,Z1402⟩,⟨Z2198,Z7369,Z2198,Z2198⟩,Z3333⟩,⟨⟨Z518,Z5346,Z518,Z518⟩,⟨(R u32 Z1577 32),(R (R Z6865 u55 55) u119 119),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R Z2347 u77 77),(R (R Z7474 u77 77) u116 116),(R Z2347 u77 77),(R Z2347 u77 77)⟩,Z3615⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z5998,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1834,Z6998,Z1834,Z1834⟩,⟨Z2648,Z7697,Z2648,Z2648⟩,Z3871⟩,⟨⟨(R u32 Z1209 32),Z6526,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R Z2002 u55 55),Z7136,(R Z2002 u55 55),(R Z2002 u55 55)⟩,⟨Z3029,(R Z7776 u116 116),Z3029,Z3029⟩,Z4937⟩⟩⟩,⟨⟨⟨⟨(R u1 Z89 1),Z4971,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1281,Z6610,Z1281,Z1281⟩,⟨(R u112 Z2065 112),(R (R Z7167 u55 55) u119 119),(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R Z7799 u55 55) u119 119),(R (R (R Z3131 u53 53) u57 57) u63 63),(R (R (R Z3131 u53 53) u57 57) u63 63)⟩⟩,⟨⟨(R Z347 u67 67),Z5196,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u96 Z1456 96),Z6795,(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨Z2236,(R (R Z7392 u55 55) u119 119),Z2236,Z2236⟩,Z3434⟩,⟨⟨(R Z591 u10 10),Z5455,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R u96 Z1645 96),Z6891,(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u112 Z2389 112),Z7517,(R u112 Z2389 112),(R u112 Z2389 112)⟩,Z3677⟩,⟨⟨(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),Z6114,(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z988 u67 67) u81 81) 83) u115 115)⟩,⟨Z1905,Z7020,Z1905,Z1905⟩,⟨(R Z2781 u114 114),(R Z7720 u116 116),(R Z2781 u114 114),(R Z2781 u114 114)⟩,Z4736⟩⟩,⟨⟨⟨Z185,Z5018,Z185,Z185⟩,⟨Z1335,Z6720,Z1335,Z1335⟩,⟨Z2131,Z7311,Z2131,Z2131⟩,⟨Z3189,Z7817,Z3189,Z3189⟩⟩,⟨⟨Z400,Z5247,Z400,Z400⟩,⟨(R (R Z1516 u77 77) u85 85),Z6836,(R (R Z1516 u77 77) u85 85),(R (R Z1516 u77 77) u85 85)⟩,⟨(R u112 Z2279 112),(R Z7435 u77 77),(R u112 Z2279 112),(R u112 Z2279 112)⟩,Z3488⟩,⟨⟨(R Z692 u10 10),Z5653,(R Z692 u10 10),(R Z692 u10 10)⟩,⟨Z1730,(R Z6939 u77 77),Z1730,Z1730⟩,⟨(R u48 Z2456 48),Z7539,(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3759⟩,⟨⟨(R u21 Z1096 21),(R Z6311 u77 77),(R u21 Z1096 21),(R u21 Z1096 21)⟩,⟨Z1941,Z7061,Z1941,Z1941⟩,⟨(R u113 Z2933 113),Z7738,(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z4817⟩⟩,⟨⟨⟨Z264,Z5077,Z264,Z264⟩,⟨Z1372,Z6740,Z1372,Z1372⟩,⟨Z2170,Z7353,Z2170,Z2170⟩,⟨Z3318,(R Z7840 u116 116),Z3318,Z3318⟩⟩,⟨⟨(R u74 Z495 74),Z5274,(R u74 Z495 74),(R u74 Z495 74)⟩,⟨(R u96 Z1548 96),Z6853,(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2318,(R (R Z7455 u77 77) u116 116),Z2318,Z2318⟩,Z3553⟩,⟨⟨Z741,Z5771,Z741,Z741⟩,⟨(R Z1787 u33 33),Z6984,(R Z1787 u33 33),(R Z1787 u33 33)⟩,⟨(R u113 Z2515 113),(R (R Z7561 u55 55) u119 119),(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3848⟩,⟨⟨(R Z1144 u85 85),Z6371,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1967,(R (R Z7091 u55 55) u119 119),Z1967,Z1967⟩,⟨Z2984,(R (R Z7759 u55 55) u119 119),Z2984,Z2984⟩,Z4924⟩⟩,⟨⟨⟨Z300,Z5139,Z300,Z300⟩,⟨Z1409,(R (R Z6775 u55 55) u119 119),Z1409,Z1409⟩,⟨Z2205,(R (R Z7373 u55 55) u119 119),Z2205,Z2205⟩,Z3351⟩,⟨⟨Z531,Z5358,Z531,Z531⟩,⟨(R u96 Z1600 96),(R Z6869 u116 116),(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2351 48),(R (R Z7478 u77 77) u116 116),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3619⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R (R Z6014 u55 55) u119 119),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨Z1851,Z7002,Z1851,Z1851⟩,⟨(R (R Z2731 u85 85) u119 119),(R (R Z7701 u55 55) u119 119),(R (R Z2731 u85 85) u119 119),(R (R Z2731 u85 85) u119 119)⟩,Z3876⟩,⟨⟨(R u32 Z1221 32),Z6542,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨Z2014,(R (R Z7141 u55 55) u119 119),Z2014,Z2014⟩,⟨(R u127 Z3037 127),Z7780,(R u127 Z3037 127),(R u127 Z3037 127)⟩,Z4941⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),Z4946,(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u5 5) u9 9) u17 17) u33 33)⟩,⟨(R u96 Z1238 96),Z6566,(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨Z2025,Z7150,Z2025,Z2025⟩,⟨Z3075,(R Z7785 u116 116),Z3075,Z3075⟩⟩,⟨⟨Z317,Z5146,Z317,Z317⟩,⟨(R u32 Z1426 32),(R Z6782 u77 77),(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2223,Z7378,Z2223,Z2223⟩,Z3384⟩,⟨⟨Z548,Z5373,Z548,Z548⟩,⟨(R u127 (R u96 Z1605 96) 127),(R (R Z6874 u55 55) u119 119),(R u127 (R u96 Z1605 96) 127),(R u127 (R u96 Z1605 96) 127)⟩,⟨(R u48 Z2362 48),(R (R (R Z7483 u55 55) u77 77) u119 119),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3639⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z6058,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,⟨Z1866,Z7007,Z1866,Z1866⟩,⟨Z2754,Z7707,Z2754,Z2754⟩,Z4056⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4977,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R Z1302 u81 81),(R (R Z6638 u55 55) u119 119),(R Z1302 u81 81),(R Z1302 u81 81)⟩,⟨(R u112 Z2074 112),(R Z7293 u77 77),(R u112 Z2074 112),(R u112 Z2074 112)⟩,⟨Z3141,(R Z7805 u116 116),Z3141,Z3141⟩⟩,⟨⟨Z353,Z5203,Z353,Z353⟩,⟨(R u21 Z1477 21),(R Z6800 u116 116),(R u21 Z1477 21),(R u21 Z1477 21)⟩,⟨Z2241,Z7397,Z2241,Z2241⟩,Z3445⟩,⟨⟨Z621,Z5542,Z621,Z621⟩,⟨(R u96 Z1652 96),Z6921,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u48 Z2408 48),Z7523,(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3701⟩,⟨⟨(R u83 Z1017 83),(R Z6146 u116 116),(R u83 Z1017 83),(R u83 Z1017 83)⟩,⟨Z1919,(R Z7026 u116 116),Z1919,Z1919⟩,⟨(R Z2864 u55 55),Z7726,(R Z2864 u55 55),(R Z2864 u55 55)⟩,Z4760⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z5060,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨Z1340,(R Z6725 u116 116),Z1340,Z1340⟩,⟨Z2138,Z7317,Z2138,Z2138⟩,⟨(R Z3210 u128 128),Z7825,(R Z3210 u128 128),(R Z3210 u128 128)⟩⟩,⟨⟨(R u74 (R u65 Z434 65) 74),Z5261,(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨(R u32 Z1521 32),Z6841,(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨(R u112 Z2287 112),(R Z7442 u77 77),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3496⟩,⟨⟨(R u74 Z714 74),Z5669,(R u74 Z714 74),(R u74 Z714 74)⟩,⟨Z1749,Z6948,Z1749,Z1749⟩,⟨(R u112 Z2472 112),Z7544,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3764⟩,⟨⟨Z1114,(R (R Z6326 u77 77) u116 116),Z1114,Z1114⟩,⟨Z1951,(R Z7073 u77 77),Z1951,Z1951⟩,⟨Z2942,Z7743,Z2942,Z2942⟩,Z4905⟩⟩,⟨⟨⟨Z275,Z5097,Z275,Z275⟩,⟨(R u83 Z1388 83),Z6745,(R u83 Z1388 83),(R u83 Z1388 83)⟩,⟨(R u74 Z2178 74),(R (R Z7358 u55 55) u119 119),(R u74 Z2178 74),(R u74 Z2178 74)⟩,⟨Z3323,(R (R Z7845 u55 55) u119 119),Z3323,Z3323⟩⟩,⟨⟨(R u74 (R Z506 u66 66) 74),Z5298,(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨(R u96 Z1559 96),Z6858,(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨Z2335,(R Z7463 u77 77),Z2335,Z2335⟩,Z3561⟩,⟨⟨(R Z773 u77 77),Z5954,(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R (R Z1817 u67 67) u115 115),Z6990,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R u51 (R u49 Z2578 49) 51),Z7689,(R u51 (R u49 Z2578 49) 51),(R u51 (R u49 Z2578 49) 51)⟩,Z3861⟩,⟨⟨(R u21 Z1162 21),Z6390,(R u21 Z1162 21),(R u21 Z1162 21)⟩,⟨Z1972,(R Z7122 u116 116),Z1972,Z1972⟩,⟨(R Z2994 u114 114),Z7769,(R Z2994 u114 114),(R Z2994 u114 114)⟩,Z4929⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),Z4955,(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81),(R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81)⟩,⟨(R u96 Z1245 96),(R Z6578 u116 116),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R u48 Z2038 48),Z7156,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨(R Z3101 u128 128),(R (R Z7791 u55 55) u119 119),(R Z3101 u128 128),(R Z3101 u128 128)⟩⟩,⟨⟨(R Z323 u5 5),Z5173,(R Z323 u5 5),(R Z323 u5 5)⟩,⟨(R u96 Z1440 96),(R Z6786 u77 77),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨Z2229,(R Z7383 u116 116),Z2229,Z2229⟩,Z3394⟩,⟨⟨(R Z560 u67 67),Z5377,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1627 32),(R (R Z6878 u55 55) u119 119),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u112 Z2376 112),(R Z7487 u77 77),(R u112 Z2376 112),(R u112 Z2376 112)⟩,Z3663⟩,⟨⟨(R (R (R Z933 u66 66) u81 81) u114 114),Z6074,(R (R (R Z933 u66 66) u81 81) u114 114),(R (R (R Z933 u66 66) u81 81) u114 114)⟩,⟨Z1871,Z7011,Z1871,Z1871⟩,⟨Z2764,Z7711,Z2764,Z2764⟩,Z4148⟩⟩,⟨⟨⟨Z153,Z5002,Z153,Z153⟩,⟨Z1307,(R (R (R Z6658 u55 55) u116 116) u119 119),Z1307,Z1307⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R Z7300 u77 77),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨(R u127 Z3147 127),Z7810,(R u127 Z3147 127),(R u127 Z3147 127)⟩⟩,⟨⟨Z377,Z5213,Z377,Z377⟩,⟨Z1485,Z6829,Z1485,Z1485⟩,⟨(R u48 Z2249 48),(R Z7403 u77 77),(R u48 Z2249 48),(R u48 Z2249 48)⟩,Z3452⟩,⟨⟨(R (R Z639 u5 5) u9 9),Z5546,(R (R Z639 u5 5) u9 9),(R (R Z639 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R Z6926 u116 116),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u112 Z2431 112),Z7530,(R u112 Z2431 112),(R u112 Z2431 112)⟩,Z3708⟩,⟨⟨(R Z1041 u116 116),Z6250,(R Z1041 u116 116),(R Z1041 u116 116)⟩,⟨Z1924,(R (R Z7032 u55 55) u119 119),Z1924,Z1924⟩,⟨(R (R (R Z2891 u116 116) u119 119) u128 128),Z7731,(R (R (R Z2891 u116 116) u119 119) u128 128),(R (R (R Z2891 u116 116) u119 119) u128 128)⟩,Z4774⟩⟩,⟨⟨⟨(R u65 Z227 65),Z5064,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1348,Z6729,Z1348,Z1348⟩,⟨(R Z2161 u10 10),Z7344,(R Z2161 u10 10),(R Z2161 u10 10)⟩,⟨(R (R u127 (R Z3258 u119 119) 127) u128 128),Z7832,(R (R u127 (R Z3258 u119 119) 127) u128 128),(R (R u127 (R Z3258 u119 119) 127) u128 128)⟩⟩,⟨⟨(R u65 Z447 65),Z5265,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨(R u32 Z1531 32),Z6845,(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2308,(R Z7446 u77 77),Z2308,Z2308⟩,Z3521⟩,⟨⟨(R Z721 u77 77),Z5714,(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R (R Z1763 u66 66) u114 114),(R Z6953 u116 116),(R (R Z1763 u66 66) u114 114),(R (R Z1763 u66 66) u114 114)⟩,⟨(R u112 Z2477 112),(R (R Z7548 u55 55) u119 119),(R u112 Z2477 112),(R u112 Z2477 112)⟩,Z3817⟩,⟨⟨Z1137,(R (R (R Z6335 u55 55) u77 77) u119 119),Z1137,Z1137⟩,⟨Z1957,(R Z7080 u77 77),Z1957,Z1957⟩,⟨Z2965,(R (R Z7750 u55 55) u119 119),Z2965,Z2965⟩,Z4911⟩⟩,⟨⟨⟨Z287,Z5107,Z287,Z287⟩,⟨(R u83 Z1397 83),Z6768,(R u83 Z1397 83),(R u83 Z1397 83)⟩,⟨Z2183,Z7365,Z2183,Z2183⟩,⟨Z3327,(R (R Z7851 u55 55) u119 119),Z3327,Z3327⟩⟩,⟨⟨(R u74 (R Z511 u66 66) 74),Z5340,(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u32 Z1573 32),Z6862,(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R Z2344 u77 77),(R (R Z7468 u77 77) u116 116),(R Z2344 u77 77),(R Z2344 u77 77)⟩,Z3578⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z5986,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z1828,Z6994,Z1828,Z1828⟩,⟨(R u51 Z2635 51),(R (R Z7693 u55 55) u119 119),(R u51 Z2635 51),(R u51 Z2635 51)⟩,Z3868⟩,⟨⟨(R (R Z1198 u85 85) u119 119),Z6498,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨Z1988,Z7128,Z1988,Z1988⟩,⟨Z2999,Z7773,Z2999,Z2999⟩,Z4933⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z4968,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z6594,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2058 112),(R Z7160 u116 116),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨Z3115,Z7795,Z3115,Z3115⟩⟩,⟨⟨Z340,Z5185,Z340,Z340⟩,⟨(R u96 Z1450 96),(R Z6790 u77 77),(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨Z2233,(R (R Z7388 u55 55) u119 119),Z2233,Z2233⟩,Z3425⟩,⟨⟨Z565,Z5403,Z565,Z565⟩,⟨(R u32 Z1642 32),Z6882,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u112 Z2386 112),Z7514,(R u112 Z2386 112),(R u112 Z2386 112)⟩,Z3670⟩,⟨⟨(R (R u83 (R Z984 u81 81) 83) u115 115),Z6090,(R (R u83 (R Z984 u81 81) 83) u115 115),(R (R u83 (R Z984 u81 81) 83) u115 115)⟩,⟨(R (R (R Z1896 u5 5) u33 33) u53 53),(R Z7016 u116 116),(R (R (R Z1896 u5 5) u33 33) u53 53),(R (R (R Z1896 u5 5) u33 33) u53 53)⟩,⟨Z2775,Z7717,Z2775,Z2775⟩,Z4384⟩⟩,⟨⟨⟨Z163,Z5006,Z163,Z163⟩,⟨Z1316,Z6713,Z1316,Z1316⟩,⟨Z2125,(R Z7306 u77 77),Z2125,Z2125⟩,⟨Z3181,(R (R Z7814 u55 55) u119 119),Z3181,Z3181⟩⟩,⟨⟨Z389,Z5236,Z389,Z389⟩,⟨(R (R Z1513 u77 77) u85 85),(R Z6833 u116 116),(R (R Z1513 u77 77) u85 85),(R (R Z1513 u77 77) u85 85)⟩,⟨(R u112 Z2269 112),(R Z7408 u77 77),(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3458⟩,⟨⟨Z671,Z5610,Z671,Z671⟩,⟨Z1712,(R Z6935 u77 77),Z1712,Z1712⟩,⟨(R u127 (R u112 Z2435 112) 127),Z7534,(R u127 (R u112 Z2435 112) 127),(R u127 (R u112 Z2435 112) 127)⟩,Z3735⟩,⟨⟨(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R Z6294 u77 77),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1067 u5 5) u17 17) 21) u53 53)⟩,⟨Z1931,Z7057,Z1931,Z1931⟩,⟨(R u113 Z2927 113),(R Z7735 u116 116),(R u113 Z2927 113),(R u113 Z2927 113)⟩,Z4805⟩⟩,⟨⟨⟨Z261,Z5069,Z261,Z261⟩,⟨Z1355,Z6737,Z1355,Z1355⟩,⟨Z2167,Z7348,Z2167,Z2167⟩,⟨(R u48 (R u32 Z3283 32) 48),(R (R (R Z7837 u55 55) u116 116) u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R u74 Z489 74),Z5270,(R u74 Z489 74),(R u74 Z489 74)⟩,⟨(R u32 Z1535 32),Z6849,(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2314,(R Z7452 u77 77),Z2314,Z2314⟩,Z3531⟩,⟨⟨Z737,Z5744,Z737,Z737⟩,⟨(R u51 Z1782 51),Z6958,(R u51 Z1782 51),(R u51 Z1782 51)⟩,⟨(R u112 Z2483 112),(R Z7555 u116 116),(R u112 Z2483 112),(R u112 Z2483 112)⟩,Z3830⟩,⟨⟨Z1141,Z6362,Z1141,Z1141⟩,⟨Z1962,Z7087,Z1962,Z1962⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R (R Z7755 u55 55) u116 116) u119 119),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩,Z4921⟩⟩,⟨⟨⟨(R Z296 u66 66),Z5127,(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R u83 Z1403 83),Z6772,(R u83 Z1403 83),(R u83 Z1403 83)⟩,⟨Z2202,Z7370,Z2202,Z2202⟩,Z3335⟩,⟨⟨Z519,Z5353,Z519,Z519⟩,⟨(R u32 Z1578 32),Z6866,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨Z2348,(R (R (R (R Z7475 u55 55) u77 77) u116 116) u119 119),Z2348,Z2348⟩,Z3616⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z6002,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1845,Z6999,Z1845,Z1845⟩,⟨(R u113 Z2712 113),Z7698,(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3872⟩,⟨⟨(R u32 Z1210 32),Z6530,(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨Z2004,Z7138,Z2004,Z2004⟩,⟨(R u127 Z3031 127),Z7777,(R u127 Z3031 127),(R u127 Z3031 127)⟩,Z4938⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4972,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1284,(R (R Z6614 u55 55) u119 119),Z1284,Z1284⟩,⟨(R u112 Z2067 112),(R (R Z7168 u55 55) u119 119),(R u112 Z2067 112),(R u112 Z2067 112)⟩,⟨(R u127 Z3132 127),Z7800,(R u127 Z3132 127),(R u127 Z3132 127)⟩⟩,⟨⟨(R Z348 u67 67),Z5197,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u96 Z1457 96),Z6796,(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨Z2237,(R (R Z7393 u55 55) u119 119),Z2237,Z2237⟩,Z3436⟩,⟨⟨(R u74 Z593 74),Z5458,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨(R u96 Z1646 96),Z6892,(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u112 Z2390 112),(R (R Z7518 u55 55) u119 119),(R u112 Z2390 112),(R u112 Z2390 112)⟩,Z3680⟩,⟨⟨Z989,Z6126,Z989,Z989⟩,⟨Z1906,(R Z7022 u116 116),Z1906,Z1906⟩,⟨(R Z2782 u114 114),(R Z7722 u116 116),(R Z2782 u114 114),(R Z2782 u114 114)⟩,Z4742⟩⟩,⟨⟨⟨Z186,Z5019,Z186,Z186⟩,⟨(R u74 Z1336 74),Z6721,(R u74 Z1336 74),(R u74 Z1336 74)⟩,⟨Z2133,Z7312,Z2133,Z2133⟩,⟨Z3190,(R Z7818 u116 116),Z3190,Z3190⟩⟩,⟨⟨Z401,Z5253,Z401,Z401⟩,⟨(R (R Z1517 u77 77) u85 85),Z6837,(R (R Z1517 u77 77) u85 85),(R (R Z1517 u77 77) u85 85)⟩,⟨(R u112 Z2280 112),(R Z7437 u77 77),(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3489⟩,⟨⟨(R Z693 u10 10),Z5658,(R Z693 u10 10),(R Z693 u10 10)⟩,⟨(R (R Z1733 u33 33) u50 50),(R (R Z6940 u77 77) u116 116),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u48 Z2462 48),(R Z7540 u116 116),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3760⟩,⟨⟨(R u21 Z1100 21),(R Z6314 u77 77),(R u21 Z1100 21),(R u21 Z1100 21)⟩,⟨Z1943,(R (R Z7064 u55 55) u119 119),Z1943,Z1943⟩,⟨(R u113 Z2934 113),Z7739,(R u113 Z2934 113),(R u113 Z2934 113)⟩,Z4854⟩⟩,⟨⟨⟨Z267,Z5078,Z267,Z267⟩,⟨Z1376,Z6741,Z1376,Z1376⟩,⟨(R u74 Z2171 74),Z7354,(R u74 Z2171 74),(R u74 Z2171 74)⟩,⟨Z3319,(R Z7841 u116 116),Z3319,Z3319⟩⟩,⟨⟨(R u74 Z497 74),Z5275,(R u74 Z497 74),(R u74 Z497 74)⟩,⟨(R u96 Z1549 96),Z6854,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2326,(R Z7456 u77 77),Z2326,Z2326⟩,Z3555⟩,⟨⟨Z742,Z5776,Z742,Z742⟩,⟨Z1796,Z6985,Z1796,Z1796⟩,⟨(R u113 Z2516 113),(R (R Z7562 u55 55) u119 119),(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3849⟩,⟨⟨(R Z1145 u85 85),Z6374,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z1968,Z7092,Z1968,Z1968⟩,⟨Z2985,Z7762,Z2985,Z2985⟩,Z4925⟩⟩,⟨⟨⟨Z307,Z5141,Z307,Z307⟩,⟨Z1413,Z6776,Z1413,Z1413⟩,⟨Z2208,Z7374,Z2208,Z2208⟩,Z3352⟩,⟨⟨Z532,Z5360,Z532,Z532⟩,⟨(R u96 Z1601 96),(R (R (R Z6870 u55 55) u116 116) u119 119),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2352 48),(R (R (R Z7479 u55 55) u77 77) u119 119),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3620⟩,⟨⟨Z883,Z6030,Z883,Z883⟩,⟨Z1853,(R Z7003 u116 116),Z1853,Z1853⟩,⟨Z2734,Z7702,Z2734,Z2734⟩,Z3877⟩,⟨⟨(R u96 Z1229 96),(R Z6546 u116 116),(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨Z2016,Z7142,Z2016,Z2016⟩,⟨(R u127 Z3044 127),Z7781,(R u127 Z3044 127),(R u127 Z3044 127)⟩,Z4942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z28 65),Z4947,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1241 96),Z6569,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨(R Z2027 u119 119),(R Z7152 u116 116),(R Z2027 u119 119),(R Z2027 u119 119)⟩,⟨Z3077,(R Z7786 u116 116),Z3077,Z3077⟩⟩,⟨⟨Z318,Z5152,Z318,Z318⟩,⟨(R u32 Z1430 32),(R Z6783 u77 77),(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2226,(R (R Z7379 u55 55) u119 119),Z2226,Z2226⟩,Z3385⟩,⟨⟨Z551,Z5374,Z551,Z551⟩,⟨(R u96 Z1606 96),Z6875,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2363 48),(R (R (R Z7484 u55 55) u77 77) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3641⟩,⟨⟨Z920,Z6062,Z920,Z920⟩,⟨(R Z1868 u116 116),Z7008,(R Z1868 u116 116),(R Z1868 u116 116)⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7708 u55 55) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z4060⟩⟩,⟨⟨⟨Z141,Z4981,Z141,Z141⟩,⟨(R Z1304 u81 81),Z6646,(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2083,(R Z7296 u77 77),Z2083,Z2083⟩,⟨(R u127 Z3143 127),(R Z7806 u116 116),(R u127 Z3143 127),(R u127 Z3143 127)⟩⟩,⟨⟨Z354,Z5205,Z354,Z354⟩,⟨(R u21 Z1480 21),Z6801,(R u21 Z1480 21),(R u21 Z1480 21)⟩,⟨Z2242,(R Z7400 u77 77),Z2242,Z2242⟩,Z3446⟩,⟨⟨Z622,Z5543,Z622,Z622⟩,⟨(R u96 Z1653 96),Z6923,(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u112 Z2428 112),Z7524,(R u112 Z2428 112),(R u112 Z2428 112)⟩,Z3703⟩,⟨⟨(R u83 Z1018 83),Z6150,(R u83 Z1018 83),(R u83 Z1018 83)⟩,⟨Z1920,(R (R Z7027 u55 55) u119 119),Z1920,Z1920⟩,⟨(R Z2865 u55 55),(R (R Z7727 u55 55) u119 119),(R Z2865 u55 55),(R Z2865 u55 55)⟩,Z4763⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),Z5061,(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u74 Z1341 74),Z6726,(R u74 Z1341 74),(R u74 Z1341 74)⟩,⟨Z2144,Z7318,Z2144,Z2144⟩,⟨(R u127 Z3249 127),(R (R Z7827 u55 55) u119 119),(R u127 Z3249 127),(R u127 Z3249 127)⟩⟩,⟨⟨(R u74 (R u65 Z440 65) 74),Z5262,(R u74 (R u65 Z440 65) 74),(R u74 (R u65 Z440 65) 74)⟩,⟨(R u32 Z1522 32),(R Z6842 u116 116),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2295,(R Z7443 u77 77),Z2295,Z2295⟩,Z3512⟩,⟨⟨(R u74 Z715 74),Z5710,(R u74 Z715 74),(R u74 Z715 74)⟩,⟨(R Z1759 u114 114),Z6949,(R Z1759 u114 114),(R Z1759 u114 114)⟩,⟨(R u112 Z2473 112),Z7545,(R u112 Z2473 112),(R u112 Z2473 112)⟩,Z3810⟩,⟨⟨Z1121,(R Z6330 u77 77),Z1121,Z1121⟩,⟨Z1954,(R (R Z7076 u77 77) u116 116),Z1954,Z1954⟩,⟨Z2946,(R (R Z7744 u55 55) u119 119),Z2946,Z2946⟩,Z4906⟩⟩,⟨⟨⟨Z281,Z5100,Z281,Z281⟩,⟨Z1390,Z6746,Z1390,Z1390⟩,⟨Z2179,Z7360,Z2179,Z2179⟩,⟨Z3324,Z7848,Z3324,Z3324⟩⟩,⟨⟨(R u74 (R Z507 u66 66) 74),Z5303,(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨(R u96 Z1560 96),(R (R Z6859 u55 55) u119 119),(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨Z2338,(R (R (R Z7464 u55 55) u77 77) u119 119),Z2338,Z2338⟩,Z3564⟩,⟨⟨(R Z774 u77 77),Z5958,(R Z774 u77 77),(R Z774 u77 77)⟩,⟨Z1818,Z6991,Z1818,Z1818⟩,⟨(R u51 (R u49 Z2589 49) 51),Z7690,(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3863⟩,⟨⟨(R (R Z1173 u19 19) u55 55),Z6394,(R (R Z1173 u19 19) u55 55),(R (R Z1173 u19 19) u55 55)⟩,⟨Z1974,Z7123,Z1974,Z1974⟩,⟨(R Z2996 u114 114),(R Z7770 u116 116),(R Z2996 u114 114),(R Z2996 u114 114)⟩,Z4930⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4957,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1254,Z6582,Z1254,Z1254⟩,⟨(R u48 Z2041 48),Z7157,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨(R (R Z3103 u116 116) u128 128),(R (R Z7792 u55 55) u119 119),(R (R Z3103 u116 116) u128 128),(R (R Z3103 u116 116) u128 128)⟩⟩,⟨⟨(R Z326 u5 5),Z5178,(R Z326 u5 5),(R Z326 u5 5)⟩,⟨(R u96 Z1444 96),(R (R Z6787 u77 77) u116 116),(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨Z2230,(R (R (R Z7384 u55 55) u116 116) u119 119),Z2230,Z2230⟩,Z3395⟩,⟨⟨(R Z562 u67 67),Z5379,(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z6879 u55 55) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u112 Z2377 112),(R Z7488 u77 77),(R u112 Z2377 112),(R u112 Z2377 112)⟩,Z3665⟩,⟨⟨(R (R (R Z934 u66 66) u81 81) u114 114),(R Z6078 u116 116),(R (R (R Z934 u66 66) u81 81) u114 114),(R (R (R Z934 u66 66) u81 81) u114 114)⟩,⟨Z1873,(R (R Z7012 u55 55) u119 119),Z1873,Z1873⟩,⟨Z2769,(R Z7712 u116 116),Z2769,Z2769⟩,Z4172⟩⟩,⟨⟨⟨Z154,Z5003,Z154,Z154⟩,⟨Z1309,(R (R (R Z6659 u55 55) u116 116) u119 119),Z1309,Z1309⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R Z7301 u77 77) u116 116),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨Z3156,Z7811,Z3156,Z3156⟩⟩,⟨⟨Z378,Z5217,Z378,Z378⟩,⟨(R u21 Z1486 21),Z6830,(R u21 Z1486 21),(R u21 Z1486 21)⟩,⟨(R u48 Z2254 48),(R Z7404 u77 77),(R u48 Z2254 48),(R u48 Z2254 48)⟩,Z3454⟩,⟨⟨(R (R Z640 u5 5) u9 9),Z5548,(R (R Z640 u5 5) u9 9),(R (R Z640 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6928 u55 55) u119 119),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u112 Z2432 112),Z7531,(R u112 Z2432 112),(R u112 Z2432 112)⟩,Z3710⟩,⟨⟨(R u21 (R (R Z1063 u5 5) u17 17) 21),Z6254,(R u21 (R (R Z1063 u5 5) u17 17) 21),(R u21 (R (R Z1063 u5 5) u17 17) 21)⟩,⟨Z1925,(R (R Z7033 u55 55) u119 119),Z1925,Z1925⟩,⟨(R (R Z2892 u116 116) u128 128),Z7732,(R (R Z2892 u116 116) u128 128),(R (R Z2892 u116 116) u128 128)⟩,Z4775⟩⟩,⟨⟨⟨(R u65 Z233 65),Z5065,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u74 Z1350 74),Z6730,(R u74 Z1350 74),(R u74 Z1350 74)⟩,⟨(R Z2162 u10 10),Z7345,(R Z2162 u10 10),(R Z2162 u10 10)⟩,⟨(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R (R Z7833 u55 55) u116 116) u119 119),(R (R u127 (R Z3261 u119 119) 127) u128 128),(R (R u127 (R Z3261 u119 119) 127) u128 128)⟩⟩,⟨⟨(R u65 Z452 65),Z5266,(R u65 Z452 65),(R u65 Z452 65)⟩,⟨(R u32 Z1532 32),Z6846,(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2310,(R (R Z7447 u77 77) u116 116),Z2310,Z2310⟩,Z3522⟩,⟨⟨Z724,Z5720,Z724,Z724⟩,⟨Z1765,Z6954,Z1765,Z1765⟩,⟨(R u112 Z2478 112),Z7550,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3823⟩,⟨⟨Z1138,(R Z6338 u77 77),Z1138,Z1138⟩,⟨Z1958,Z7084,Z1958,Z1958⟩,⟨(R (R Z2967 u50 50) u57 57),Z7752,(R (R Z2967 u50 50) u57 57),(R (R Z2967 u50 50) u57 57)⟩,Z4912⟩⟩,⟨⟨⟨Z293,Z5110,Z293,Z293⟩,⟨(R u83 Z1400 83),Z6769,(R u83 Z1400 83),(R u83 Z1400 83)⟩,⟨Z2189,(R (R Z7366 u55 55) u119 119),Z2189,Z2189⟩,⟨Z3328,Z7852,Z3328,Z3328⟩⟩,⟨⟨Z512,Z5342,Z512,Z512⟩,⟨(R u32 Z1574 32),(R Z6863 u116 116),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R Z2345 u77 77),(R (R (R Z7470 u55 55) u77 77) u119 119),(R Z2345 u77 77),(R Z2345 u77 77)⟩,Z3613⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z5990,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1831,(R Z6995 u116 116),Z1831,Z1831⟩,⟨(R u51 Z2638 51),Z7695,(R u51 Z2638 51),(R u51 Z2638 51)⟩,Z3869⟩,⟨⟨Z1201,Z6506,Z1201,Z1201⟩,⟨Z1990,(R Z7131 u116 116),Z1990,Z1990⟩,⟨(R u51 Z3019 51),Z7774,(R u51 Z3019 51),(R u51 Z3019 51)⟩,Z4934⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4969,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),Z6602,(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2061 112),(R Z7162 u116 116),(R u112 Z2061 112),(R u112 Z2061 112)⟩,⟨(R (R (R Z3127 u53 53) u57 57) u63 63),(R Z7797 u116 116),(R (R (R Z3127 u53 53) u57 57) u63 63),(R (R (R Z3127 u53 53) u57 57) u63 63)⟩⟩,⟨⟨Z341,Z5193,Z341,Z341⟩,⟨(R u96 Z1451 96),(R Z6791 u77 77),(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨Z2234,Z7390,Z2234,Z2234⟩,Z3427⟩,⟨⟨(R Z588 u10 10),Z5405,(R Z588 u10 10),(R Z588 u10 10)⟩,⟨(R u96 Z1643 96),Z6883,(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u112 Z2387 112),Z7515,(R u112 Z2387 112),(R u112 Z2387 112)⟩,Z3672⟩,⟨⟨(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),Z6098,(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z985 u67 67) u81 81) 83) u115 115)⟩,⟨(R (R (R Z1897 u5 5) u33 33) u53 53),Z7017,(R (R (R Z1897 u5 5) u33 33) u53 53),(R (R (R Z1897 u5 5) u33 33) u53 53)⟩,⟨Z2776,(R Z7718 u116 116),Z2776,Z2776⟩,Z4536⟩⟩,⟨⟨⟨Z164,Z5007,Z164,Z164⟩,⟨(R Z1328 u10 10),(R Z6716 u77 77),(R Z1328 u10 10),(R Z1328 u10 10)⟩,⟨Z2128,Z7309,Z2128,Z2128⟩,⟨Z3182,Z7815,Z3182,Z3182⟩⟩,⟨⟨Z391,Z5237,Z391,Z391⟩,⟨(R Z1514 u85 85),Z6834,(R Z1514 u85 85),(R Z1514 u85 85)⟩,⟨(R u112 Z2273 112),(R Z7410 u77 77),(R u112 Z2273 112),(R u112 Z2273 112)⟩,Z3460⟩,⟨⟨Z679,Z5611,Z679,Z679⟩,⟨Z1723,(R Z6936 u77 77),Z1723,Z1723⟩,⟨(R u112 Z2436 112),(R (R Z7535 u55 55) u119 119),(R u112 Z2436 112),(R u112 Z2436 112)⟩,Z3756⟩,⟨⟨(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R Z6306 u77 77),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53),(R (R u21 (R (R Z1068 u5 5) u17 17) 21) u53 53)⟩,⟨Z1934,Z7058,Z1934,Z1934⟩,⟨(R u113 Z2928 113),Z7736,(R u113 Z2928 113),(R u113 Z2928 113)⟩,Z4809⟩⟩,⟨⟨⟨Z262,Z5070,Z262,Z262⟩,⟨Z1360,Z6738,Z1360,Z1360⟩,⟨Z2168,(R (R Z7349 u55 55) u119 119),Z2168,Z2168⟩,⟨(R u48 (R u32 Z3284 32) 48),(R (R (R Z7838 u55 55) u116 116) u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨(R u74 Z491 74),Z5271,(R u74 Z491 74),(R u74 Z491 74)⟩,⟨(R u96 Z1546 96),(R Z6850 u116 116),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2315,(R Z7453 u77 77),Z2315,Z2315⟩,Z3533⟩,⟨⟨Z738,Z5745,Z738,Z738⟩,⟨Z1783,Z6982,Z1783,Z1783⟩,⟨(R u112 Z2485 112),(R Z7556 u116 116),(R u112 Z2485 112),(R u112 Z2485 112)⟩,Z3831⟩,⟨⟨(R Z1142 u85 85),Z6366,(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1963,Z7088,Z1963,Z1963⟩,⟨Z2978,(R Z7757 u116 116),Z2978,Z2978⟩,Z4922⟩⟩,⟨⟨⟨(R Z298 u66 66),Z5133,(R Z298 u66 66),(R Z298 u66 66)⟩,⟨(R u83 Z1404 83),(R Z6773 u116 116),(R u83 Z1404 83),(R u83 Z1404 83)⟩,⟨Z2203,(R Z7371 u116 116),Z2203,Z2203⟩,Z3337⟩,⟨⟨Z529,Z5355,Z529,Z529⟩,⟨(R u32 Z1580 32),Z6867,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2349 48),(R (R Z7476 u77 77) u116 116),(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3617⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R Z6006 u116 116),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨Z1846,Z7000,Z1846,Z1846⟩,⟨(R u113 Z2713 113),(R Z7699 u116 116),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3874⟩,⟨⟨(R u32 Z1215 32),Z6535,(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨Z2007,(R Z7139 u116 116),Z2007,Z2007⟩,⟨(R u127 Z3032 127),(R (R Z7778 u55 55) u119 119),(R u127 Z3032 127),(R u127 Z3032 127)⟩,Z4939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4973,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨Z1287,Z6626,Z1287,Z1287⟩,⟨(R u112 Z2070 112),(R (R Z7169 u55 55) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R u127 Z3133 127),Z7802,(R u127 Z3133 127),(R u127 Z3133 127)⟩⟩,⟨⟨(R Z349 u67 67),Z5198,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u96 Z1458 96),Z6797,(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨Z2238,(R (R Z7394 u55 55) u119 119),Z2238,Z2238⟩,Z3437⟩,⟨⟨(R u74 Z595 74),Z5459,(R u74 Z595 74),(R u74 Z595 74)⟩,⟨(R u96 Z1648 96),Z6894,(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R u48 Z2402 48),Z7520,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3684⟩,⟨⟨Z1005,Z6134,Z1005,Z1005⟩,⟨Z1911,(R (R (R Z7023 u55 55) u116 116) u119 119),Z1911,Z1911⟩,⟨(R Z2783 u114 114),(R (R Z7723 u55 55) u119 119),(R Z2783 u114 114),(R Z2783 u114 114)⟩,Z4751⟩⟩,⟨⟨⟨Z187,Z5031,Z187,Z187⟩,⟨Z1337,Z6722,Z1337,Z1337⟩,⟨Z2134,Z7313,Z2134,Z2134⟩,⟨(R Z3206 u128 128),(R (R (R Z7819 u55 55) u116 116) u119 119),(R Z3206 u128 128),(R Z3206 u128 128)⟩⟩,⟨⟨Z403,Z5258,Z403,Z403⟩,⟨(R (R Z1518 u77 77) u85 85),Z6838,(R (R Z1518 u77 77) u85 85),(R (R Z1518 u77 77) u85 85)⟩,⟨(R u112 Z2281 112),(R (R Z7438 u77 77) u116 116),(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3491⟩,⟨⟨(R Z694 u10 10),Z5665,(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R (R Z1735 u33 33) u50 50),(R Z6941 u77 77),(R (R Z1735 u33 33) u50 50),(R (R Z1735 u33 33) u50 50)⟩,⟨(R u48 Z2463 48),Z7541,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3761⟩,⟨⟨(R u21 Z1101 21),(R Z6318 u77 77),(R u21 Z1101 21),(R u21 Z1101 21)⟩,⟨Z1946,Z7066,Z1946,Z1946⟩,⟨(R u113 Z2936 113),Z7740,(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z4860⟩⟩,⟨⟨⟨(R Z269 u5 5),Z5083,(R Z269 u5 5),(R Z269 u5 5)⟩,⟨Z1379,(R Z6742 u116 116),Z1379,Z1379⟩,⟨(R u74 Z2172 74),Z7355,(R u74 Z2172 74),(R u74 Z2172 74)⟩,⟨Z3320,(R Z7842 u116 116),Z3320,Z3320⟩⟩,⟨⟨(R u74 Z498 74),Z5277,(R u74 Z498 74),(R u74 Z498 74)⟩,⟨(R u96 Z1556 96),Z6855,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨Z2327,(R (R (R Z7457 u55 55) u77 77) u119 119),Z2327,Z2327⟩,Z3557⟩,⟨⟨Z749,Z5879,Z749,Z749⟩,⟨(R Z1813 u67 67),(R Z6986 u116 116),(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨(R u113 Z2518 113),(R (R Z7563 u55 55) u119 119),(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3854⟩,⟨⟨(R Z1146 u85 85),(R Z6378 u116 116),(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z1969,Z7118,Z1969,Z1969⟩,⟨Z2988,(R (R Z7763 u55 55) u119 119),Z2988,Z2988⟩,Z4926⟩⟩,⟨⟨⟨Z308,Z5143,Z308,Z308⟩,⟨(R u32 Z1414 32),Z6777,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2217,Z7375,Z2217,Z2217⟩,Z3372⟩,⟨⟨(R Z533 u9 9),Z5363,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u127 (R u96 Z1602 96) 127),(R Z6871 u116 116),(R u127 (R u96 Z1602 96) 127),(R u127 (R u96 Z1602 96) 127)⟩,⟨(R u48 Z2359 48),(R Z7480 u77 77),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3632⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z6042 u77 77),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1857,Z7004,Z1857,Z1857⟩,⟨Z2748,Z7704,Z2748,Z2748⟩,Z3878⟩,⟨⟨(R u96 Z1232 96),Z6550,(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨Z2018,Z7143,Z2018,Z2018⟩,⟨(R Z3049 u115 115),(R Z7782 u116 116),(R Z3049 u115 115),(R Z3049 u115 115)⟩,Z4943⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z30 65),Z4948,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u96 Z1242 96),Z6570,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨(R Z2028 u119 119),Z7153,(R Z2028 u119 119),(R Z2028 u119 119)⟩,⟨Z3078,(R (R Z7787 u55 55) u119 119),Z3078,Z3078⟩⟩,⟨⟨Z320,Z5160,Z320,Z320⟩,⟨(R u32 Z1431 32),(R Z6784 u77 77),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨Z2227,Z7381,Z2227,Z2227⟩,Z3388⟩,⟨⟨Z557,Z5375,Z557,Z557⟩,⟨(R u127 (R u96 Z1607 96) 127),Z6876,(R u127 (R u96 Z1607 96) 127),(R u127 (R u96 Z1607 96) 127)⟩,⟨(R u48 Z2364 48),(R (R (R Z7485 u55 55) u77 77) u119 119),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3651⟩,⟨⟨(R (R Z930 u66 66) u81 81),Z6066,(R (R Z930 u66 66) u81 81),(R (R Z930 u66 66) u81 81)⟩,⟨(R Z1869 u116 116),Z7009,(R Z1869 u116 116),(R Z1869 u116 116)⟩,⟨(R (R Z2759 u50 50) u53 53),Z7709,(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z4068⟩⟩,⟨⟨⟨Z146,Z4983,Z146,Z146⟩,⟨(R Z1305 u81 81),Z6650,(R Z1305 u81 81),(R Z1305 u81 81)⟩,⟨Z2084,(R Z7298 u77 77),Z2084,Z2084⟩,⟨(R u127 Z3145 127),(R Z7807 u116 116),(R u127 Z3145 127),(R u127 Z3145 127)⟩⟩,⟨⟨Z359,Z5211,Z359,Z359⟩,⟨(R u21 Z1483 21),(R (R Z6802 u55 55) u119 119),(R u21 Z1483 21),(R u21 Z1483 21)⟩,⟨(R u48 Z2243 48),(R Z7401 u77 77),(R u48 Z2243 48),(R u48 Z2243 48)⟩,Z3447⟩,⟨⟨Z628,Z5544,Z628,Z628⟩,⟨(R u96 Z1655 96),Z6924,(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u112 Z2429 112),(R (R Z7527 u55 55) u119 119),(R u112 Z2429 112),(R u112 Z2429 112)⟩,Z3704⟩,⟨⟨(R u83 Z1021 83),(R (R Z6154 u55 55) u119 119),(R u83 Z1021 83),(R u83 Z1021 83)⟩,⟨Z1922,Z7029,Z1922,Z1922⟩,⟨Z2866,(R (R Z7728 u55 55) u119 119),Z2866,Z2866⟩,Z4769⟩⟩,⟨⟨⟨(R Z192 u67 67),Z5062,(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u74 Z1343 74),(R (R Z6727 u55 55) u119 119),(R u74 Z1343 74),(R u74 Z1343 74)⟩,⟨Z2153,Z7319,Z2153,Z2153⟩,⟨(R u127 Z3250 127),(R (R Z7828 u55 55) u119 119),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩,⟨⟨(R u74 (R u65 Z441 65) 74),Z5263,(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨(R u32 Z1523 32),Z6843,(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2302,(R Z7444 u77 77),Z2302,Z2302⟩,Z3517⟩,⟨⟨(R u74 Z716 74),Z5711,(R u74 Z716 74),(R u74 Z716 74)⟩,⟨(R (R Z1761 u66 66) u114 114),Z6950,(R (R Z1761 u66 66) u114 114),(R (R Z1761 u66 66) u114 114)⟩,⟨(R u112 Z2474 112),(R Z7546 u116 116),(R u112 Z2474 112),(R u112 Z2474 112)⟩,Z3813⟩,⟨⟨Z1133,(R (R (R Z6333 u55 55) u77 77) u119 119),Z1133,Z1133⟩,⟨Z1955,(R (R (R Z7078 u55 55) u77 77) u119 119),Z1955,Z1955⟩,⟨Z2959,Z7747,Z2959,Z2959⟩,Z4907⟩⟩,⟨⟨⟨Z282,Z5104,Z282,Z282⟩,⟨(R u83 Z1394 83),(R Z6764 u77 77),(R u83 Z1394 83),(R u83 Z1394 83)⟩,⟨(R u74 Z2180 74),Z7362,(R u74 Z2180 74),(R u74 Z2180 74)⟩,⟨Z3325,(R (R Z7849 u55 55) u119 119),Z3325,Z3325⟩⟩,⟨⟨(R u74 (R Z509 u66 66) 74),Z5304,(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨(R u96 Z1561 96),Z6860,(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨Z2342,(R Z7465 u77 77),Z2342,Z2342⟩,Z3566⟩,⟨⟨Z775,(R Z5970 u77 77),Z775,Z775⟩,⟨Z1821,Z6992,Z1821,Z1821⟩,⟨(R u51 Z2633 51),(R Z7691 u116 116),(R u51 Z2633 51),(R u51 Z2633 51)⟩,Z3864⟩,⟨⟨(R u83 Z1180 83),Z6398,(R u83 Z1180 83),(R u83 Z1180 83)⟩,⟨Z1976,(R (R Z7124 u55 55) u119 119),Z1976,Z1976⟩,⟨(R Z2997 u114 114),Z7771,(R Z2997 u114 114),(R Z2997 u114 114)⟩,Z4931⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4966,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1255,Z6583,Z1255,Z1255⟩,⟨(R u48 Z2045 48),(R Z7158 u116 116),(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R (R Z3104 u116 116) u128 128),(R (R Z7793 u55 55) u119 119),(R (R Z3104 u116 116) u128 128),(R (R Z3104 u116 116) u128 128)⟩⟩,⟨⟨Z329,Z5183,Z329,Z329⟩,⟨(R u96 Z1445 96),(R Z6788 u77 77),(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨Z2231,(R Z7385 u116 116),Z2231,Z2231⟩,Z3397⟩,⟨⟨(R Z563 u67 67),Z5394,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1632 32),(R (R Z6880 u55 55) u119 119),(R u32 Z1632 32),(R u32 Z1632 32)⟩,⟨(R u112 Z2378 112),Z7512,(R u112 Z2378 112),(R u112 Z2378 112)⟩,Z3666⟩,⟨⟨(R u83 Z967 83),(R (R Z6086 u55 55) u119 119),(R u83 Z967 83),(R u83 Z967 83)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7014,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2770,Z7713,Z2770,Z2770⟩,Z4212⟩⟩,⟨⟨⟨Z158,Z5004,Z158,Z158⟩,⟨Z1311,(R (R Z6674 u55 55) u119 119),Z1311,Z1311⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z7303 u55 55) u77 77) u119 119),(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3158,(R (R Z7812 u55 55) u119 119),Z3158,Z3158⟩⟩,⟨⟨Z379,Z5225,Z379,Z379⟩,⟨Z1499,Z6831,Z1499,Z1499⟩,⟨(R u48 Z2255 48),(R Z7406 u77 77),(R u48 Z2255 48),(R u48 Z2255 48)⟩,Z3455⟩,⟨⟨(R (R Z643 u5 5) u9 9),Z5588,(R (R Z643 u5 5) u9 9),(R (R Z643 u5 5) u9 9)⟩,⟨(R u113 (R u65 Z1704 65) 113),Z6931,(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u127 (R u112 Z2433 112) 127),Z7532,(R u127 (R u112 Z2433 112) 127),(R u127 (R u112 Z2433 112) 127)⟩,Z3715⟩,⟨⟨(R (R u21 (R Z1064 u17 17) 21) u53 53),Z6259,(R (R u21 (R Z1064 u17 17) 21) u53 53),(R (R u21 (R Z1064 u17 17) 21) u53 53)⟩,⟨Z1929,Z7034,Z1929,Z1929⟩,⟨(R u113 Z2921 113),Z7733,(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z4779⟩⟩,⟨⟨⟨(R (R Z244 u77 77) u85 85),Z5067,(R (R Z244 u77 77) u85 85),(R (R Z244 u77 77) u85 85)⟩,⟨Z1351,Z6732,Z1351,Z1351⟩,⟨Z2164,Z7346,Z2164,Z2164⟩,⟨(R (R u127 (R Z3262 u119 119) 127) u128 128),(R Z7835 u116 116),(R (R u127 (R Z3262 u119 119) 127) u128 128),(R (R u127 (R Z3262 u119 119) 127) u128 128)⟩⟩,⟨⟨(R u74 Z486 74),Z5268,(R u74 Z486 74),(R u74 Z486 74)⟩,⟨(R u32 Z1533 32),Z6847,(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2312,(R (R (R Z7449 u55 55) u77 77) u119 119),Z2312,Z2312⟩,Z3524⟩,⟨⟨Z735,Z5733,Z735,Z735⟩,⟨(R u51 Z1773 51),(R (R Z6955 u55 55) u119 119),(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨(R u112 Z2480 112),Z7551,(R u112 Z2480 112),(R u112 Z2480 112)⟩,Z3826⟩,⟨⟨Z1139,(R Z6346 u77 77),Z1139,Z1139⟩,⟨Z1959,Z7085,Z1959,Z1959⟩,⟨(R (R Z2968 u50 50) u57 57),Z7753,(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩,Z4913⟩⟩,⟨⟨⟨(R Z294 u66 66),Z5116,(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R u83 Z1401 83),Z6770,(R u83 Z1401 83),(R u83 Z1401 83)⟩,⟨Z2193,Z7367,Z2193,Z2193⟩,Z3331⟩,⟨⟨Z517,Z5344,Z517,Z517⟩,⟨(R u32 Z1575 32),Z6864,(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R Z2346 u77 77),(R Z7472 u77 77),(R Z2346 u77 77),(R Z2346 u77 77)⟩,Z3614⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z5994,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1833,(R (R Z6997 u55 55) u119 119),Z1833,Z1833⟩,⟨Z2646,Z7696,Z2646,Z2646⟩,Z3870⟩,⟨⟨(R u32 Z1203 32),(R Z6510 u116 116),(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨Z1999,(R (R Z7133 u55 55) u119 119),Z1999,Z1999⟩,⟨(R u127 Z3026 127),Z7775,(R u127 Z3026 127),(R u127 Z3026 127)⟩,Z4935⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z4970,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R Z6606 u116 116),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨(R u112 Z2064 112),(R (R Z7163 u55 55) u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R Z3130 u53 53) u57 57),Z7798,(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z342,Z5195,Z342,Z342⟩,⟨(R u96 Z1452 96),(R Z6792 u77 77),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨Z2235,Z7391,Z2235,Z2235⟩,Z3433⟩,⟨⟨Z590,Z5422,Z590,Z590⟩,⟨(R u96 Z1644 96),Z6887,(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u112 Z2388 112),(R Z7516 u116 116),(R u112 Z2388 112),(R u112 Z2388 112)⟩,Z3675⟩,⟨⟨(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R Z6110 u77 77),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115),(R (R u83 (R (R Z986 u67 67) u81 81) 83) u115 115)⟩,⟨Z1899,(R (R Z7018 u55 55) u119 119),Z1899,Z1899⟩,⟨Z2780,(R (R (R Z7719 u55 55) u116 116) u119 119),Z2780,Z2780⟩,Z4676⟩⟩,⟨⟨⟨Z165,Z5017,Z165,Z165⟩,⟨(R Z1333 u10 10),Z6717,(R Z1333 u10 10),(R Z1333 u10 10)⟩,⟨Z2130,Z7310,Z2130,Z2130⟩,⟨Z3184,Z7816,Z3184,Z3184⟩⟩,⟨⟨Z392,Z5242,Z392,Z392⟩,⟨(R Z1515 u77 77),(R (R Z6835 u55 55) u119 119),(R Z1515 u77 77),(R Z1515 u77 77)⟩,⟨(R u112 Z2275 112),(R Z7434 u77 77),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3465⟩,⟨⟨Z680,Z5612,Z680,Z680⟩,⟨Z1725,(R Z6937 u77 77),Z1725,Z1725⟩,⟨(R u127 (R u112 Z2437 112) 127),Z7537,(R u127 (R u112 Z2437 112) 127),(R u127 (R u112 Z2437 112) 127)⟩,Z3758⟩,⟨⟨Z1095,(R Z6310 u77 77),Z1095,Z1095⟩,⟨Z1936,Z7059,Z1936,Z1936⟩,⟨(R u113 Z2930 113),(R (R Z7737 u55 55) u119 119),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z4816⟩⟩,⟨⟨⟨Z263,Z5071,Z263,Z263⟩,⟨Z1363,Z6739,Z1363,Z1363⟩,⟨(R u74 Z2169 74),Z7351,(R u74 Z2169 74),(R u74 Z2169 74)⟩,⟨Z3317,(R (R (R Z7839 u55 55) u116 116) u119 119),Z3317,Z3317⟩⟩,⟨⟨(R u74 Z492 74),Z5272,(R u74 Z492 74),(R u74 Z492 74)⟩,⟨(R u96 Z1547 96),(R (R Z6852 u55 55) u119 119),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2316,(R Z7454 u77 77),Z2316,Z2316⟩,Z3538⟩,⟨⟨Z740,Z5762,Z740,Z740⟩,⟨(R u51 Z1785 51),Z6983,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨(R (R u112 Z2487 112) u128 128),(R (R Z7557 u55 55) u119 119),(R (R u112 Z2487 112) u128 128),(R (R u112 Z2487 112) u128 128)⟩,Z3842⟩,⟨⟨(R Z1143 u85 85),Z6370,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1966,Z7090,Z1966,Z1966⟩,⟨Z2982,(R Z7758 u116 116),Z2982,Z2982⟩,Z4923⟩⟩,⟨⟨⟨(R Z299 u66 66),Z5138,(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R u83 Z1406 83),Z6774,(R u83 Z1406 83),(R u83 Z1406 83)⟩,⟨Z2204,Z7372,Z2204,Z2204⟩,Z3339⟩,⟨⟨Z530,Z5356,Z530,Z530⟩,⟨(R u96 Z1599 96),Z6868,(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2350 48),(R (R Z7477 u77 77) u116 116),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3618⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z6010,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1848,Z7001,Z1848,Z1848⟩,⟨(R u113 Z2724 113),Z7700,(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3875⟩,⟨⟨(R u32 Z1218 32),Z6538,(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨Z2010,Z7140,Z2010,Z2010⟩,⟨Z3035,Z7779,Z3035,Z3035⟩,Z4940⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4974,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨Z1296,(R Z6630 u116 116),Z1296,Z1296⟩,⟨(R u112 Z2071 112),Z7171,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨Z3138,(R Z7803 u116 116),Z3138,Z3138⟩⟩,⟨⟨(R Z351 u67 67),Z5199,(R Z351 u67 67),(R Z351 u67 67)⟩,⟨Z1466,Z6798,Z1466,Z1466⟩,⟨Z2239,Z7395,Z2239,Z2239⟩,Z3439⟩,⟨⟨(R u74 Z605 74),Z5511,(R u74 Z605 74),(R u74 Z605 74)⟩,⟨(R u96 Z1649 96),Z6896,(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u48 Z2403 48),Z7521,(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3697⟩,⟨⟨Z1015,Z6138,Z1015,Z1015⟩,⟨Z1912,(R Z7024 u116 116),Z1912,Z1912⟩,⟨(R Z2785 u114 114),Z7724,(R Z2785 u114 114),(R Z2785 u114 114)⟩,Z4754⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z5057,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1338,Z6723,Z1338,Z1338⟩,⟨Z2135,Z7315,Z2135,Z2135⟩,⟨(R Z3207 u128 128),(R Z7822 u116 116),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z404,Z5259,Z404,Z404⟩,⟨Z1519,Z6839,Z1519,Z1519⟩,⟨(R u112 Z2285 112),(R Z7439 u77 77),(R u112 Z2285 112),(R u112 Z2285 112)⟩,Z3493⟩,⟨⟨Z695,Z5666,Z695,Z695⟩,⟨(R (R Z1736 u33 33) u50 50),(R (R (R Z6942 u55 55) u77 77) u119 119),(R (R Z1736 u33 33) u50 50),(R (R Z1736 u33 33) u50 50)⟩,⟨(R u48 Z2468 48),(R (R Z7542 u55 55) u119 119),(R u48 Z2468 48),(R u48 Z2468 48)⟩,Z3762⟩,⟨⟨(R u21 Z1102 21),(R Z6322 u77 77),(R u21 Z1102 21),(R u21 Z1102 21)⟩,⟨Z1948,Z7067,Z1948,Z1948⟩,⟨(R u113 Z2937 113),Z7741,(R u113 Z2937 113),(R u113 Z2937 113)⟩,Z4868⟩⟩,⟨⟨⟨(R Z270 u5 5),Z5091,(R Z270 u5 5),(R Z270 u5 5)⟩,⟨Z1383,Z6743,Z1383,Z1383⟩,⟨Z2176,(R Z7356 u116 116),Z2176,Z2176⟩,⟨Z3321,(R (R Z7843 u55 55) u119 119),Z3321,Z3321⟩⟩,⟨⟨(R u74 Z501 74),Z5280,(R u74 Z501 74),(R u74 Z501 74)⟩,⟨(R u96 Z1557 96),Z6856,(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨Z2332,(R Z7458 u77 77),Z2332,Z2332⟩,Z3559⟩,⟨⟨(R Z771 u77 77),(R Z5895 u77 77),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R (R Z1814 u67 67) u115 115),Z6987,(R (R Z1814 u67 67) u115 115),(R (R Z1814 u67 67) u115 115)⟩,⟨(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),Z7566,(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115),(R (R (R u113 (R Z2521 u81 81) 113) u114 114) u115 115)⟩,Z3859⟩,⟨⟨Z1147,Z6382,Z1147,Z1147⟩,⟨Z1970,Z7120,Z1970,Z1970⟩,⟨Z2991,(R (R Z7764 u55 55) u119 119),Z2991,Z2991⟩,Z4927⟩⟩,⟨⟨⟨Z309,Z5144,Z309,Z309⟩,⟨(R u32 Z1419 32),Z6778,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2218,Z7376,Z2218,Z2218⟩,Z3375⟩,⟨⟨(R Z534 u9 9),Z5365,(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1603 96),(R Z6872 u116 116),(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2360 48),(R Z7481 u77 77),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3635⟩,⟨⟨(R (R Z906 u17 17) u50 50),(R Z6043 u77 77),(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,⟨Z1859,(R (R Z7005 u55 55) u119 119),Z1859,Z1859⟩,⟨Z2749,Z7705,Z2749,Z2749⟩,Z3879⟩,⟨⟨(R u96 Z1235 96),(R (R Z6554 u55 55) u119 119),(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨Z2021,(R Z7146 u116 116),Z2021,Z2021⟩,⟨Z3052,(R (R (R Z7783 u55 55) u116 116) u119 119),Z3052,Z3052⟩,Z4944⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28657 ok28657)
