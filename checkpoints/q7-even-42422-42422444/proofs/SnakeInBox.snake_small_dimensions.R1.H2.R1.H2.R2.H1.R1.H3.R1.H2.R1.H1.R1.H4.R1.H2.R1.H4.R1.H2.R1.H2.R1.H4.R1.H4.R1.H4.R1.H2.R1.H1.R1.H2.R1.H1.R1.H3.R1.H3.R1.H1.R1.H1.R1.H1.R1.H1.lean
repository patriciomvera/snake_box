import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1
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
private def s35665 : Store4 := (node (node (node (node (node (node (lf 17314168838) (lf 3441021) (lf 17314168838) (lf 17314168838)) (node (lf 59926403915789) (lf 7822230229749414133804) (lf 59926403915789) (lf 59926403915789)) (node (lf 1062963875027697860) (lf 1125977980355788814) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 1675407239156768820) (lf 134153707094086) (lf 1675407239156768820) (lf 1675407239156768820))) (node (node (lf 9887797112474236461066) (lf 954852741669879836) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 134153036562613) (lf 2105454) (lf 134153036562613) (lf 134153036562613)) (node (lf 119311307530437) (lf 891795194289373206) (lf 119311307530437) (lf 119311307530437)) (node (lf 9372081034555501134042) (lf 8707809066472044118084) (lf 9372081034555501134042) (lf 9372081034555501134042))) (node (node (lf 151738242007064) (lf 954858789453594670) (lf 151738242007064) (lf 151738242007064)) (node (lf 4094009373) (lf 909801896485994504) (lf 4094009373) (lf 4094009373)) (node (lf 67626072629275) (lf 134150754304026) (lf 67626072629275) (lf 67626072629275)) (lf 3522833)) (node (node (lf 87971467575436) (lf 1117004868713644108) (lf 87971467575436) (lf 87971467575436)) (node (lf 46734412161093) (lf 945832893065084940) (lf 46734412161093) (lf 46734412161093)) (node (lf 974887) (lf 409638) (lf 974887) (lf 974887)) (lf 3293509))) (node (node (node (lf 1006706695) (lf 756694357259911184) (lf 1006706695) (lf 1006706695)) (node (lf 61026184060967) (lf 7822338320538517733428) (lf 61026184060967) (lf 61026184060967)) (node (lf 114912858267791) (lf 78072707956750) (lf 114912858267791) (lf 114912858267791)) (node (lf 2023543) (lf 135255768875116) (lf 2023543) (lf 2023543))) (node (node (lf 7527046286980976582788) (lf 918823944785068062) (lf 7527046286980976582788) (lf 7527046286980976582788)) (node (lf 135802102669463) (lf 630578717978099720) (lf 135802102669463) (lf 135802102669463)) (node (lf 65426780905495) (lf 909809593067388950) (lf 65426780905495) (lf 65426780905495)) (node (lf 9445872513900345131196) (lf 9002956972751445442630) (lf 9445872513900345131196) (lf 9445872513900345131196))) (node (node (lf 118208171548823) (lf 1080962877555081268) (lf 118208171548823) (lf 118208171548823)) (node (lf 4228341807) (lf 1125974681821495304) (lf 4228341807) (lf 4228341807)) (node (lf 6241820749) (lf 882795691481808932) (lf 6241820749) (lf 6241820749)) (lf 3293467)) (node (node (lf 855771900802187414) (lf 1117009266760155220) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 5839052807) (lf 7748542315054057996300) (lf 5839052807) (lf 5839052807)) (node (lf 62129722466349) (lf 135247849472038) (lf 62129722466349) (lf 62129722466349)) (lf 3539279))) (node (node (node (lf 40134926082057) (lf 1144003925214478352) (lf 40134926082057) (lf 40134926082057)) (node (lf 7583703085) (lf 9530515470) (lf 7583703085) (lf 7583703085)) (node (lf 5436416017) (lf 7748542316153569624078) (lf 5436416017) (lf 5436416017)) (node (lf 1144050111280234678) (lf 909835981346619442) (lf 1144050111280234678) (lf 1144050111280234678))) (node (node (lf 927837191354310794) (lf 92369916067880) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 8120639513) (lf 82472499068936) (lf 8120639513) (lf 8120639513)) (node (lf 972895731106496662) (lf 9002920917566147346454) (lf 972895731106496662) (lf 972895731106496662)) (node (lf 140754603131070) (lf 1107996566927294538) (lf 140754603131070) (lf 140754603131070))) (node (node (lf 972865490711134344) (lf 107214866546746) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12819226783) (lf 9076473701182937939980) (lf 12819226783) (lf 12819226783)) (node (lf 778333) (lf 882795691481907236) (lf 778333) (lf 778333)) (lf 3260709)) (node (node (lf 160532187643941) (lf 1135039058432458864) (lf 160532187643941) (lf 160532187643941)) (node (lf 50032947060747) (lf 675618012786769934) (lf 50032947060747) (lf 50032947060747)) (node (lf 9298240007368015970476) (lf 1098989367538040870) (lf 9298240007368015970476) (lf 9298240007368015970476)) (lf 3440993))) (node (node (node (lf 5033385995) (lf 1080953530968047640) (lf 5033385995) (lf 5033385995)) (node (lf 168229171789875) (lf 2105382) (lf 168229171789875) (lf 168229171789875)) (node (lf 118211795902611) (lf 7453178242589612261398) (lf 118211795902611) (lf 118211795902611)) (node (lf 69827377979483) (lf 129749754937394) (lf 69827377979483) (lf 69827377979483))) (node (node (lf 114910844559501) (lf 94568939323436) (lf 114910844559501) (lf 114910844559501)) (node (lf 94905178124558541550665754) (lf 891787497707978760) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 16711885015) (lf 8707601877799440515098) (lf 16711885015) (lf 16711885015)) (lf 3449251)) (node (node (lf 10404369013426501148682) (lf 113260637044808) (lf 10404369013426501148682) (lf 10404369013426501148682)) (node (lf 2105535) (lf 909804095509151756) (lf 2105535) (lf 2105535)) (node (lf 1597603) (lf 9002902910864219226148) (lf 1597603) (lf 1597603)) (lf 3359035)) (node (node (lf 31338833174565) (lf 9297933718055750565916) (lf 31338833174565) (lf 31338833174565)) (node (lf 59928551710733) (lf 7231862345302922264590) (lf 59928551710733) (lf 59928551710733)) (node (lf 16175177937) (lf 15838576690) (lf 16175177937) (lf 16175177937)) (lf 3309941)))) (node (node (node (node (lf 1204363) (lf 3359103) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 9150395803058917769260) (lf 130304007577741) (lf 130304007577741)) (node (lf 1062963875027648652) (lf 111060204470286) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 139104664576213) (lf 129755928952906) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 112709673787531) (lf 1116982328255512604) (lf 112709673787531) (lf 112709673787531)) (node (lf 31339772796967) (lf 16778272890) (lf 31339772796967) (lf 31339772796967)) (node (lf 1098997070630109380) (lf 10066739222) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 2072701) (lf 9003074065242245660740) (lf 2072701) (lf 2072701))) (node (node (lf 30238650343447) (lf 1116988376039227438) (lf 30238650343447) (lf 30238650343447)) (node (lf 12685107373) (lf 1107960283043086344) (lf 12685107373) (lf 12685107373)) (node (lf 120410684874907) (lf 891797393312727066) (lf 120410684874907) (lf 120410684874907)) (lf 3326229)) (node (node (lf 1302559) (lf 954876381639639118) (lf 1302559) (lf 1302559)) (node (lf 178126521466949) (lf 1107962482066341900) (lf 178126521466949) (lf 178126521466949)) (node (lf 16712081577) (lf 14093533222) (lf 16712081577) (lf 16712081577)) (lf 3539273))) (node (node (node (lf 1543626759) (lf 819744752043212816) (lf 1543626759) (lf 1543626759)) (node (lf 12752126127) (lf 9298113875234985246772) (lf 12752126127) (lf 12752126127)) (node (lf 114363102478478) (lf 7748515294555805351950) (lf 114363102478478) (lf 114363102478478)) (node (lf 66528440148023) (lf 16778215534) (lf 66528440148023) (lf 66528440148023))) (node (node (lf 43433863553039) (lf 963859941058854942) (lf 43433863553039) (lf 43433863553039)) (node (lf 135252279746710) (lf 5534662808028219293704) (lf 135252279746710) (lf 135252279746710)) (node (lf 103367511432038939215052822) (lf 1098960780235522070) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 2089087) (lf 1098987168515080262) (lf 2089087) (lf 2089087))) (node (node (lf 963857191877664914) (lf 837769597188259894) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 4228309023) (lf 7231763265011608305676) (lf 4228309023) (lf 4228309023)) (node (lf 6241755165) (lf 90167335764004) (lf 6241755165) (lf 6241755165)) (lf 3473693)) (node (node (lf 270365) (lf 981902377450422358) (lf 270365) (lf 270365)) (node (lf 40136939708425) (lf 945832894944395276) (lf 40136939708425) (lf 40136939708425)) (node (lf 1639371844329504812) (lf 107759522054182) (lf 1639371844329504812) (lf 1639371844329504812)) (lf 3277139))) (node (node (node (lf 92919001391241) (lf 774708756306296856) (lf 92919001391241) (lf 92919001391241)) (node (lf 11879702701) (lf 945833995731091470) (lf 11879702701) (lf 11879702701)) (node (lf 14027448465) (lf 8707809036785230168078) (lf 14027448465) (lf 14027448465)) (node (lf 13872528070710259286072) (lf 1098987168514752562) (lf 13872528070710259286072) (lf 13872528070710259286072))) (node (node (lf 82209907356971112272592904) (lf 954855490918711336) (lf 82209907356971112272592904) (lf 82209907356971112272592904)) (node (lf 16711622839) (lf 675614718278418440) (lf 16711622839) (lf 16711622839)) (node (lf 1777753) (lf 9076743922658138800150) (lf 1777753) (lf 1777753)) (node (lf 1056881) (lf 1098993765584846930) (lf 1056881) (lf 1056881))) (node (node (lf 1269787) (lf 927848738104918074) (lf 1269787) (lf 1269787)) (node (lf 516157) (lf 90169349013516) (lf 516157) (lf 516157)) (node (lf 761937) (lf 1062939679261081636) (lf 761937) (lf 761937)) (lf 3424553)) (node (node (lf 8412526037914533249156) (lf 1144052854756982908) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 1486237360290619402) (lf 7748308128972945932302) (lf 1486237360290619402) (lf 1486237360290619402)) (node (lf 69826572574799) (lf 1098993765584617510) (lf 69826572574799) (lf 69826572574799)) (lf 3539297))) (node (node (node (lf 10403045515) (lf 1144003925751349272) (lf 10403045515) (lf 10403045515)) (node (lf 3825639475) (lf 409633) (lf 3825639475) (lf 3825639475)) (node (lf 8929206034056162730178) (lf 738672805616582678) (lf 8929206034056162730178) (lf 8929206034056162730178)) (node (lf 13946306041455445753914) (lf 135247849963570) (lf 13946306041455445753914) (lf 13946306041455445753914))) (node (node (lf 7674638256168252850316) (lf 963864889196724268) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 104466222637210) (lf 1107960283042988040) (lf 104466222637210) (lf 104466222637210)) (node (lf 16711884953) (lf 10335076378) (lf 16711884953) (lf 16711884953)) (lf 3211529)) (node (node (lf 120409073885339) (lf 119857706909768) (lf 120409073885339) (lf 120409073885339)) (node (lf 2105533) (lf 9395650572) (lf 2105533) (lf 2105533)) (node (lf 1876165) (lf 909817292064899108) (lf 1876165) (lf 1876165)) (lf 3350935)) (node (node (lf 10920724719606218129416) (lf 9298113862040845713436) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 100344827939109294114947084) (lf 738668411596603406) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 1153054011597390000) (lf 108864805060676) (lf 1153054011597390000) (lf 1153054011597390000)) (lf 3408249)))) (node (node (node (node (lf 1597587) (lf 3473791) (lf 1597587) (lf 1597587)) (node (lf 130304812884109) (lf 9372026949020989390894) (lf 130304812884109) (lf 130304812884109)) (node (lf 43435743043599) (lf 134149948997646) (lf 43435743043599) (lf 43435743043599)) (node (lf 139104664461525) (lf 137452510462026) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 112711552868493) (lf 756694358199435294) (lf 112711552868493) (lf 112711552868493)) (node (lf 34638307680295) (lf 1107993268392067105) (lf 34638307680295) (lf 34638307680295)) (node (lf 134154915848388) (lf 115458787917846) (lf 134154915848388) (lf 134154915848388)) (node (lf 114852675792889672658288700) (lf 9224480030123436720196) (lf 114852675792889672658288700) (lf 114852675792889672658288700))) (node (node (lf 47832447049751) (lf 819754099167117364) (lf 47832447049751) (lf 47832447049751)) (node (lf 12685058205) (lf 891787500392595464) (lf 12685058205) (lf 12685058205)) (node (lf 120410617757850) (lf 1107970178647736346) (lf 120410617757850) (lf 120410617757850)) (lf 3375385)) (node (node (lf 86441664369572614550798350) (lf 1080977171206242382) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 1026937276495052932) (lf 8707745985290935238668) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 16644866216) (lf 16509747238) (lf 16644866216) (lf 16644866216)) (lf 3293515))) (node (node (node (lf 4764917767) (lf 927831143100301328) (lf 4764917767) (lf 4764917767)) (node (lf 12752117902) (lf 630578723279699976) (lf 12752117902) (lf 12752117902)) (node (lf 5436465229) (lf 9076680867865308987406) (lf 5436465229) (lf 5436465229)) (node (lf 136905775538391) (lf 891820483057057842) (lf 136905775538391) (lf 136905775538391))) (node (node (lf 113809185431691) (lf 1116982328389730334) (lf 113809185431691) (lf 113809185431691)) (node (lf 3825655849) (lf 7305550239107557474312) (lf 3825655849) (lf 3825655849)) (node (lf 135804250415303) (lf 882787997719232534) (lf 135804250415303) (lf 135804250415303)) (node (lf 115457138711704186634747966) (lf 9224471024023693590598) (lf 115457138711704186634747966) (lf 115457138711704186634747966))) (node (node (lf 1253401) (lf 954863187500105782) (lf 1253401) (lf 1253401)) (node (lf 8523341855) (lf 8707502790911056789516) (lf 8523341855) (lf 8523341855)) (node (lf 8523604059) (lf 107763145932836) (lf 8523604059) (lf 8523604059)) (lf 3408159)) (node (node (lf 1319069) (lf 1135024766928781398) (lf 1319069) (lf 1319069)) (node (lf 12101460473106039095364) (lf 9003074034455920082956) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 139104127639757) (lf 945864778902454310) (lf 139104127639757) (lf 139104127639757)) (lf 3424599))) (node (node (node (lf 92369178402948) (lf 837759151089598488) (lf 92369178402948) (lf 92369178402948)) (node (lf 11879686313) (lf 10067386390) (lf 11879686313) (lf 11879686313)) (node (lf 1080978823360118928) (lf 1098956382189502478) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130777) (lf 1062960569982206002) (lf 16712130777) (lf 16712130777))) (node (node (lf 79724190736521) (lf 1116985077504344104) (lf 79724190736521) (lf 79724190736521)) (node (lf 12416524441) (lf 738665108229881864) (lf 12416524441) (lf 12416524441)) (node (lf 5973401625) (lf 1107967979624972310) (lf 5973401625) (lf 5973401625)) (node (lf 2105585) (lf 1108015258624966764) (lf 2105585) (lf 2105585))) (node (node (lf 32437539397643) (lf 981886984287633466) (lf 32437539397643) (lf 32437539397643)) (node (lf 499745) (lf 7748371178268217606156) (lf 499745) (lf 499745)) (node (lf 1777873) (lf 7453367401470543560740) (lf 1777873) (lf 1777873)) (lf 3457327)) (node (node (lf 30239321546759) (lf 7822194189957278826520) (lf 30239321546759) (lf 30239321546759)) (node (lf 8634004080183119200394) (lf 84671925010446) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8523735087) (lf 134148204118054) (lf 8523735087) (lf 8523735087)) (lf 3285391))) (node (node (node (lf 15944059559947) (lf 783715955829489692) (lf 15944059559947) (lf 15944059559947)) (node (lf 64324987412517) (lf 13153894433) (lf 64324987412517) (lf 64324987412517)) (node (lf 8929206034056095482002) (lf 7748371183765775745046) (lf 8929206034056095482002) (lf 8929206034056095482002)) (node (lf 140204713140459) (lf 7453376426261984362564) (lf 140204713140459) (lf 140204713140459))) (node (node (lf 14161207443) (lf 1135001675037114412) (lf 14161207443) (lf 14161207443)) (node (lf 1548349) (lf 111059801817096) (lf 1548349) (lf 1548349)) (node (lf 67626206978131) (lf 1107970178647638042) (lf 67626206978131) (lf 67626206978131)) (lf 3293453)) (node (node (lf 8043618171440365453450) (lf 138551552344136) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1450145) (lf 115458116829196) (lf 1450145) (lf 1450145)) (node (lf 15906676901) (lf 8707809048879858073636) (lf 15906676901) (lf 15906676901)) (lf 3473729)) (node (node (lf 11879653513) (lf 7896017198347805163550) (lf 11879653513) (lf 11879653513)) (node (lf 114912724082829) (lf 882783596853903374) (lf 114912724082829) (lf 114912724082829)) (node (lf 16577880275) (lf 13154238532) (lf 16577880275) (lf 16577880275)) (lf 3506553)))) (node (node (node (node (lf 13221568645) (lf 878285499884830736) (lf 13221568645) (lf 13221568645)) (node (lf 1062952877965025420) (lf 7822257255745224917044) (lf 1062952877965025420) (lf 1062952877965025420)) (node (lf 100949364644900102929465358) (lf 891790796242960398) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 9298276040563618382004) (lf 135254024044626) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 7526974222789667537028) (lf 819744752982736926) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 65424633258007) (lf 1098993766457311314) (lf 65424633258007) (lf 65424633258007)) (node (lf 65426781003847) (lf 135249997512726) (lf 65426781003847) (lf 65426781003847)) (node (lf 139105067245757) (lf 9076707920249398837318) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 10256777044239291965446) (lf 927840490224205876) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 16980091037) (lf 945830695921139720) (lf 16980091037) (lf 16980091037)) (node (lf 6241869909) (lf 9076689881661633511450) (lf 6241869909) (lf 6241869909)) (lf 3522841)) (node (node (lf 105014032031887) (lf 963886879429279828) (lf 105014032031887) (lf 105014032031887)) (node (lf 5302198343) (lf 7453376395475658784780) (lf 5302198343) (lf 5302198343)) (node (lf 16846250187) (lf 111055640870950) (lf 16846250187) (lf 16846250187)) (lf 3490125))) (node (node (node (lf 40133852209159) (lf 963877532305375248) (lf 40133852209159) (lf 40133852209159)) (node (lf 3288719377) (lf 738668412871671822) (lf 3288719377) (lf 3288719377)) (node (lf 5436448841) (lf 8707754993589701623822) (lf 5436448841) (lf 5436448841)) (node (lf 140204310192311) (lf 107759522054194) (lf 140204310192311) (lf 140204310192311))) (node (node (lf 113811198828687) (lf 783718705078321192) (lf 113811198828687) (lf 113811198828687)) (node (lf 3825639449) (lf 639585921259388936) (lf 3825639449) (lf 3825639449)) (node (lf 118211661586583) (lf 891795196973989910) (lf 118211661586583) (lf 118211661586583)) (node (lf 140204578889919) (lf 9076743951245441122378) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 84628054252200188107210760) (lf 1116992774085738550) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 17114325179) (lf 675616913275142156) (lf 17114325179) (lf 17114325179)) (node (lf 6376054815) (lf 11006754852) (lf 6376054815) (lf 6376054815)) (lf 3522847)) (node (node (lf 1351717) (lf 1117012565295038554) (lf 1351717) (lf 1351717)) (node (lf 12101460473106039078920) (lf 9224470992137856385036) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 139104127393965) (lf 1107994367903711270) (lf 139104127393965) (lf 139104127393965)) (lf 3440987))) (node (node (node (lf 1812045835) (lf 927831143637172248) (lf 1812045835) (lf 1812045835)) (node (lf 16174686377) (lf 11007172644) (lf 16174686377) (lf 16174686377)) (node (lf 185823237144659) (lf 84672461881366) (lf 185823237144659) (lf 185823237144659)) (node (lf 136905641107641) (lf 1062964968028782642) (lf 136905641107641) (lf 136905641107641))) (node (node (lf 114908697059465) (lf 810742501865848876) (lf 114908697059465) (lf 114908697059465)) (node (lf 33539064487963) (lf 9002749773083725561864) (lf 33539064487963) (lf 33539064487963)) (node (lf 8120901705) (lf 90170288537626) (lf 8120901705) (lf 8120901705)) (lf 3293443)) (node (node (lf 50029859659787) (lf 1135014320964337722) (lf 50029859659787) (lf 50029859659787)) (node (lf 1564861) (lf 9395552268) (lf 1564861) (lf 1564861)) (node (lf 1876131) (lf 9076680879959936892964) (lf 1876131) (lf 1876131)) (lf 3309875)) (node (node (lf 3691307015) (lf 7896017195049270280216) (lf 3691307015) (lf 3691307015)) (node (lf 44535388921925) (lf 693632415322816526) (lf 44535388921925) (lf 44535388921925)) (node (lf 13577380161132323242032) (lf 13153894450) (lf 13577380161132323242032) (lf 13577380161132323242032)) (lf 3506545))) (node (node (node (lf 24740957921293) (lf 878304192388087836) (lf 24740957921293) (lf 24740957921293)) (node (lf 134702591025317) (lf 13557047370) (lf 134702591025317) (lf 134702591025317)) (node (lf 7852433491) (lf 9076536757075279380502) (lf 7852433491) (lf 7852433491)) (node (lf 139105067163867) (lf 7748542345840383574084) (lf 139105067163867) (lf 139105067163867))) (node (node (lf 5704491033) (lf 837765199141748782) (lf 5704491033) (lf 5704491033)) (node (lf 8389107771) (lf 134149546344456) (lf 8389107771) (lf 8389107771)) (node (lf 52232909840411) (lf 111061009776666) (lf 52232909840411) (lf 52232909840411)) (lf 3408145)) (node (node (lf 4093878299) (lf 963882481382768716) (lf 4093878299) (lf 4093878299)) (node (lf 1630403) (lf 137448349712396) (lf 1630403) (lf 1630403)) (node (lf 974959) (lf 9003074047650059616292) (lf 974959) (lf 974959)) (lf 3178821)) (node (node (lf 26941055082509) (lf 6862999537914772619308) (lf 26941055082509) (lf 26941055082509)) (node (lf 130306155323589) (lf 1062927584633077774) (lf 130306155323589) (lf 130306155323589)) (node (lf 68727597867093) (lf 111063962566726) (lf 68727597867093) (lf 68727597867093)) (lf 3244411))))) (node (node (node (node (node (lf 1138821) (lf 3473789) (lf 1138821) (lf 1138821)) (node (lf 11068532865974057410572) (lf 7896017206044386557996) (lf 11068532865974057410572) (lf 11068532865974057410572)) (node (lf 936861435992506508) (lf 9529868302) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 1675405039931916340) (lf 135253218738246) (lf 1675405039931916340) (lf 1675405039931916340))) (node (node (lf 9887797121270329483274) (lf 963859940924637212) (lf 9887797121270329483274) (lf 9887797121270329483274)) (node (lf 134152768102564) (lf 16375513121) (lf 134152768102564) (lf 134152768102564)) (node (lf 134704738771155) (lf 945838390623125526) (lf 134704738771155) (lf 134704738771155)) (node (lf 9372081034555501134010) (lf 945863681269973060) (lf 9372081034555501134010) (lf 9372081034555501134010))) (node (node (lf 151738242203672) (lf 963865988708352046) (lf 151738242203672) (lf 151738242203672)) (node (lf 8389107757) (lf 945830694041829384) (lf 8389107757) (lf 8389107757)) (node (lf 104576584825608357357961242) (lf 135250265948186) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (lf 3178773)) (node (node (lf 103364831715482) (lf 1135019267223158860) (lf 103364831715482) (lf 103364831715482)) (node (lf 1459212463857270853) (lf 1062926485121548300) (lf 1459212463857270853) (lf 1459212463857270853)) (node (lf 581671) (lf 13153894438) (lf 581671) (lf 581671)) (lf 3342661))) (node (node (node (lf 1543577607) (lf 774708755769425936) (lf 1543577607) (lf 1543577607)) (node (lf 61026049777679) (lf 9298086853637220974644) (lf 61026049777679) (lf 61026049777679)) (node (lf 113813078204559) (lf 1098956382189010958) (lf 113813078204559) (lf 113813078204559)) (node (lf 69827109511255) (lf 137454792163436) (lf 69827109511255) (lf 69827109511255))) (node (node (lf 1171471) (lf 927831144039825438) (lf 1171471) (lf 1171471)) (node (lf 135802505322647) (lf 8707493781512778776584) (lf 135802505322647) (lf 135802505322647)) (node (lf 103367511432038939215151174) (lf 945838390623223830) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 1153060609606975676) (lf 9076743949046417866822) (lf 1153060609606975676) (lf 1153060609606975676))) (node (node (lf 118209782161559) (lf 1116991674574110772) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228341791) (lf 639588115450806284) (lf 4228341791) (lf 4228341791)) (node (lf 8389369941) (lf 891802890870767652) (lf 8389369941) (lf 8389369941)) (lf 3375389)) (node (node (lf 855771900802187406) (lf 1135023665269669972) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 13826056386) (lf 909804097925365772) (lf 13826056386) (lf 13826056386)) (node (lf 68726792233005) (lf 137447141163046) (lf 68726792233005) (lf 68726792233005)) (lf 3162451))) (node (node (node (lf 9740061028098951421958) (lf 734172511369134104) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 3288670225) (lf 78073983025166) (lf 3288670225) (lf 3288670225)) (node (lf 7583965201) (lf 8707773007988211138574) (lf 7583965201) (lf 7583965201)) (node (lf 2039929) (lf 945864778902454322) (lf 2039929) (lf 2039929))) (node (node (lf 1187857) (lf 107213658587176) (lf 1187857) (lf 1187857)) (node (lf 12416639157) (lf 675614714251886600) (lf 12416639157) (lf 12416639157)) (node (lf 1108004270019068054) (lf 9076707893861119770646) (lf 1108004270019068054) (lf 1108004270019068054)) (node (lf 1056895) (lf 9076897073632771997770) (lf 1056895) (lf 1056895))) (node (node (lf 972878685320454294) (lf 918836589504331834) (lf 972878685320454294) (lf 972878685320454294)) (node (lf 17114325167) (lf 84671790792716) (lf 17114325167) (lf 17114325167)) (node (lf 778321) (lf 891802890870865956) (lf 778321) (lf 778321)) (lf 3309861)) (node (node (lf 160532187676709) (lf 1144046257687216240) (lf 160532187676709) (lf 160532187676709)) (node (lf 1486237360290627659) (lf 7231799294908138962958) (lf 1486237360290627659) (lf 1486237360290627659)) (node (lf 9298226494919463764140) (lf 1107996566926999590) (lf 9298226494919463764140) (lf 9298226494919463764140)) (lf 3473761))) (node (node (node (lf 9597722763) (lf 1116982327987077144) (lf 9597722763) (lf 9597722763)) (node (lf 168229171806259) (lf 10804936742) (lf 168229171806259) (lf 168229171806259)) (node (lf 133605361361107) (lf 693636813369327638) (lf 133605361361107) (lf 133605361361107)) (node (lf 69827377979451) (lf 1099008059235991602) (lf 69827377979451) (lf 69827377979451))) (node (node (lf 114910844559497) (lf 918828892922937388) (lf 114910844559497) (lf 114910844559497)) (node (lf 11585104751533025091610) (lf 909801896485896200) (lf 11585104751533025091610) (lf 11585104751533025091610)) (node (lf 14564384921) (lf 738675008666370074) (lf 14564384921) (lf 14564384921)) (lf 3482023)) (node (node (lf 102815008792731) (lf 116559171977288) (lf 102815008792731) (lf 102815008792731)) (node (lf 1548473) (lf 1062926485121449996) (lf 1548473) (lf 1548473)) (node (lf 1089999767986520226) (lf 9076689887159191650340) (lf 1089999767986520226) (lf 1089999767986520226)) (lf 3391803)) (node (node (lf 22542605918217) (lf 9297996768450533867548) (lf 22542605918217) (lf 22542605918217)) (node (lf 59929625468997) (lf 7305649321597894688782) (lf 59929625468997) (lf 59929625468997)) (node (lf 16175177905) (lf 901170) (lf 16175177905) (lf 16175177905)) (lf 3342709)))) (node (node (node (node (lf 1335435) (lf 3383707) (lf 1335435) (lf 1335435)) (node (lf 103915460010125) (lf 9297969755648862617644) (lf 103915460010125) (lf 103915460010125)) (node (lf 1695823) (lf 115458251046926) (lf 1695823) (lf 1695823)) (node (lf 139104933028053) (lf 13556891722) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 112709673787525) (lf 1134996726765027356) (lf 112709673787525) (lf 112709673787525)) (node (lf 31339772796951) (lf 108862456250418) (lf 31339772796951) (lf 31339772796951)) (node (lf 118761551708356) (lf 107762206408726) (lf 118761551708356) (lf 118761551708356)) (node (lf 68727732084845) (lf 1098986069003452484) (lf 68727732084845) (lf 68727732084845))) (node (node (lf 47830836387863) (lf 1135002774548742190) (lf 47830836387863) (lf 47830836387863)) (node (lf 12685107357) (lf 882780301137838088) (lf 12685107357) (lf 12685107357)) (node (lf 138003407855771) (lf 945840589646479386) (lf 138003407855771) (lf 138003407855771)) (lf 3211543)) (node (node (lf 17044242358287) (lf 963883580894396494) (lf 17044242358287) (lf 17044242358287)) (node (lf 1026937276964839618) (lf 7305793435686459179020) (lf 1026937276964839618) (lf 1026937276964839618)) (node (lf 16644964580) (lf 15838576678) (lf 16644964580) (lf 16644964580)) (lf 3162443))) (node (node (node (lf 2617368583) (lf 837759150552727568) (lf 2617368583) (lf 2617368583)) (node (lf 11812593806) (lf 9298122882434240004148) (lf 11812593806) (lf 11812593806)) (node (lf 114363102445710) (lf 8707745986390446866446) (lf 114363102445710) (lf 114363102445710)) (node (lf 69826975031351) (lf 135256305746036) (lf 69826975031351) (lf 69826975031351))) (node (node (lf 43432789794827) (lf 963877533244899358) (lf 43432789794827) (lf 43432789794827)) (node (lf 135252682399894) (lf 639585916427550728) (lf 135252682399894) (lf 135252682399894)) (node (lf 119311441748167) (lf 1107967979624480790) (lf 119311441748167) (lf 119311441748167)) (node (lf 69827243729007) (lf 1107994367904038982) (lf 69827243729007) (lf 69827243729007))) (node (node (lf 963870386017198226) (lf 100066497462326) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 8523341879) (lf 7305550241306580729868) (lf 8523341879) (lf 8523341879)) (node (lf 8389369885) (lf 1098968476816818212) (lf 8389369885) (lf 8389369885)) (lf 3490077)) (node (node (lf 270361) (lf 1080981569252753494) (lf 270361) (lf 270361)) (node (lf 44535120453641) (lf 9002956940865608237068) (lf 44535120453641) (lf 44535120453641)) (node (lf 13429788193594314162220) (lf 1098986069003108390) (lf 13429788193594314162220) (lf 13429788193594314162220)) (lf 3293523))) (node (node (node (lf 756688309946753156) (lf 783715955561054232) (lf 756688309946753156) (lf 756688309946753156)) (node (lf 11879702697) (lf 78073983516686) (lf 11879702697) (lf 11879702697)) (node (lf 16174948557) (lf 945833994456023054) (lf 16174948557) (lf 16174948557)) (node (lf 13872528070710125068344) (lf 1107994367903711282) (lf 13872528070710125068344) (lf 13872528070710125068344))) (node (node (lf 82209907429036952849072140) (lf 963862690173468712) (lf 82209907429036952849072140) (lf 82209907429036952849072140)) (node (lf 12416622761) (lf 9002686722688942260232) (lf 12416622761) (lf 12416622761)) (node (lf 5973401685) (lf 9224317875248083648534) (lf 5973401685) (lf 5973401685)) (node (lf 2105599) (lf 1108000964973805650) (lf 2105599) (lf 2105599))) (node (node (lf 17044376608779) (lf 954865386523361338) (lf 17044376608779) (lf 17044376608779)) (node (lf 516145) (lf 738667308058443788) (lf 516145) (lf 516145)) (node (lf 1056861) (lf 90167335862308) (lf 1056861) (lf 1056861)) (lf 3457321)) (node (node (lf 8412526040113556504708) (lf 6641602564839673528336) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 120410416455883) (lf 675618016813301774) (lf 120410416455883) (lf 120410416455883)) (node (lf 69826572574767) (lf 1108000964973576230) (lf 69826572574767) (lf 69826572574767)) (lf 3244397))) (node (node (node (lf 13624270987) (lf 734173611149213724) (lf 13624270987) (lf 13624270987)) (node (lf 33538661834789) (lf 1318962) (lf 33538661834789) (lf 33538661834789)) (node (lf 8043744303020015894674) (lf 7231862349700968775702) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1702428837122097210) (lf 137447141654578) (lf 1702428837122097210) (lf 1702428837122097210))) (node (node (lf 7674638256168252850312) (lf 981879287706239020) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 137451705696443) (lf 9127215112) (lf 137451705696443) (lf 137451705696443)) (node (lf 1117012018962530456) (lf 84665751093274) (lf 1117012018962530456) (lf 1117012018962530456)) (lf 3260681)) (node (node (lf 120409073901723) (lf 131952334995528) (lf 120409073901723) (lf 120409073901723)) (node (lf 1515697) (lf 107761535320076) (lf 1515697) (lf 1515697)) (node (lf 1876133) (lf 9002920925262728740900) (lf 1876133) (lf 1876133)) (lf 3375425)) (node (node (lf 11879653541) (lf 6641602572536254922782) (lf 11879653541) (lf 11879653541)) (node (lf 100344827939109294114897932) (lf 9002749776382260445198) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16577896691) (lf 111063828348996) (lf 16577896691) (lf 16577896691)) (lf 3424633)))) (node (node (node (node (lf 873787397950750852) (lf 3506559) (lf 873787397950750852) (lf 873787397950750852)) (node (lf 846773498580074636) (lf 819754093060210740) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 61028197556239) (lf 135249460641806) (lf 61028197556239) (lf 61028197556239)) (node (lf 139104664330421) (lf 129756465823826) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 112710479093893) (lf 774708756708950046) (lf 112710479093893) (lf 112710479093893)) (node (lf 34638307680279) (lf 108859033698337) (lf 34638307680279) (lf 34638307680279)) (node (lf 1761367) (lf 129752439291926) (lf 1761367) (lf 1761367)) (node (lf 114852675792889672121417788) (lf 7748542346939895201862) (lf 114852675792889672121417788) (lf 114852675792889672121417788))) (node (node (lf 10256632915856673923078) (lf 837768497676632116) (lf 10256632915856673923078) (lf 10256632915856673923078)) (node (lf 16980091061) (lf 9076689871766028861448) (lf 16980091061) (lf 16980091061)) (node (lf 137453652033690) (lf 9002893898167406329882) (lf 137453652033690) (lf 137453652033690)) (lf 3408153)) (node (node (lf 86441664369572614550765582) (lf 1117005968225271886) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 8412670172895966150788) (lf 882782500161093644) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16644964520) (lf 16778215462) (lf 16644964520) (lf 16644964520)) (lf 3342667))) (node (node (node (lf 4765048839) (lf 954852740864573456) (lf 4765048839) (lf 4765048839)) (node (lf 1450033) (lf 9127075848) (lf 1450033) (lf 1450033)) (node (lf 5436465225) (lf 9224254820455253835790) (lf 5436465225) (lf 5436465225)) (node (lf 140204444672215) (lf 909834881834975282) (lf 140204444672215) (lf 140204444672215))) (node (node (lf 96217938927759) (lf 1134996726899245086) (lf 96217938927759) (lf 96217938927759)) (node (lf 3825655833) (lf 7453124191697502322696) (lf 3825655833) (lf 3825655833)) (node (lf 119311441649815) (lf 9002893895968383074326) (lf 119311441649815) (lf 119311441649815)) (node (lf 115457138711704186634616894) (lf 9224480031222948347974) (lf 115457138711704186634616894) (lf 115457138711704186634616894))) (node (node (lf 1677910025) (lf 963870386754863158) (lf 1677910025) (lf 1677910025)) (node (lf 12819325111) (lf 639588120282644492) (lf 12819325111) (lf 12819325111)) (node (lf 6376087583) (lf 108862657576996) (lf 6376087583) (lf 6376087583)) (lf 3440927)) (node (node (lf 1319065) (lf 1144031964036055126) (lf 1319065) (lf 1319065)) (node (lf 99135164195684672269221896) (lf 9076861010750892507148) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 139104396091597) (lf 1062958370958917670) (lf 139104396091597) (lf 139104396091597)) (lf 3490135))) (node (node (node (lf 92369178460297) (lf 878304192119652376) (lf 92369178460297) (lf 92369178460297)) (node (lf 11879686289) (lf 882790198017556506) (lf 11879686289) (lf 11879686289)) (node (lf 1728595) (lf 1107963581578461198) (lf 1728595) (lf 1728595)) (node (lf 16712130745) (lf 111058056986674) (lf 16712130745) (lf 16712130745))) (node (node (lf 97316511015053) (lf 1134999476013858856) (lf 97316511015053) (lf 97316511015053)) (node (lf 16711622825) (lf 90169080578056) (lf 16711622825) (lf 16711622825)) (node (lf 5973385289) (lf 1125982378402889750) (lf 5973385289) (lf 5973385289)) (node (lf 3162371) (lf 9076897092324469669996) (lf 3162371) (lf 3162371))) (node (node (lf 50029725442059) (lf 1080966176089964602) (lf 50029725442059) (lf 50029725442059)) (node (lf 1056825) (lf 8707601870102859120652) (lf 1056825) (lf 1056825)) (node (lf 140751985574048) (lf 7748515306650433257508) (lf 140751985574048) (lf 140751985574048)) (lf 3162419)) (node (node (lf 3691323431) (lf 9297933715856727310360) (lf 3691323431) (lf 3691323431)) (node (lf 8634058123378647646346) (lf 7231817309306648477710) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 7449731119) (lf 135247849963558) (lf 7449731119) (lf 7449731119)) (lf 3375473))) (node (node (node (lf 24740957888523) (lf 810737553593761820) (lf 24740957888523) (lf 24740957888523)) (node (lf 7852171315) (lf 13288128545) (lf 7852171315) (lf 7852171315)) (node (lf 1744981) (lf 8707601875600417259542) (lf 1744981) (lf 1744981)) (node (lf 140204713140443) (lf 7748524331441874059332) (lf 140204713140443) (lf 140204713140443))) (node (node (lf 14161240211) (lf 1144008874291871788) (lf 14161240211) (lf 14161240211)) (node (lf 4094124085) (lf 115457848393736) (lf 4094124085) (lf 4094124085)) (node (lf 51133398278171) (lf 10335174682) (lf 51133398278171) (lf 51133398278171)) (lf 3326221)) (node (node (lf 8043618172539877081226) (lf 139648916504648) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 2105521) (lf 129751768203276) (lf 2105521) (lf 2105521)) (node (lf 16443547845) (lf 945846089083928612) (lf 16443547845) (lf 16443547845)) (lf 3506497)) (node (node (lf 12416524425) (lf 6641602578033813061672) (lf 12416524425) (lf 12416524425)) (node (lf 130305886871749) (lf 891790796242862094) (lf 130305886871749) (lf 130305886871749)) (node (lf 16846315731) (lf 134153572876356) (lf 16846315731) (lf 16846315731)) (lf 3539321)))) (node (node (node (node (lf 11074117765) (lf 734172510832263184) (lf 11074117765) (lf 11074117765)) (node (lf 1062952877763625100) (lf 9297996781644673400884) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 100949364644900102929432590) (lf 909805195020877838) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 9150688575524852891828) (lf 137453047332946) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 7527046280383705464964) (lf 837759151492251678) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 65425170161703) (lf 6051162634893771505672) (lf 65425170161703) (lf 65425170161703)) (node (lf 47834326425623) (lf 137449020801046) (lf 47834326425623) (lf 47834326425623)) (node (lf 139105067180221) (lf 9224281872839343685702) (lf 139105067180221) (lf 139105067180221))) (node (node (lf 87421443301523) (lf 954862087988478004) (lf 87421443301523) (lf 87421443301523)) (node (lf 9298010295745849426076) (lf 9224317867551502254088) (lf 9298010295745849426076) (lf 9298010295745849426076)) (node (lf 6241869901) (lf 945840591525789722) (lf 6241869901) (lf 6241869901)) (lf 3195163)) (node (node (lf 105014031999119) (lf 963886881576763476) (lf 105014031999119) (lf 105014031999119)) (node (lf 5839069255) (lf 7748524300655548481548) (lf 5839069255) (lf 5839069255)) (node (lf 1941613) (lf 115454224252966) (lf 1941613) (lf 1941613)) (lf 3539277))) (node (node (node (lf 22541666230281) (lf 981874338628845584) (lf 22541666230281) (lf 22541666230281)) (node (lf 7583703087) (lf 88520215805966) (lf 7583703087) (lf 7583703087)) (node (lf 7583965261) (lf 891790798927478798) (lf 7583965261) (lf 7583965261)) (node (lf 1144050661371822294) (lf 1098986069003108402) (lf 1144050661371822294) (lf 1144050661371822294))) (node (node (lf 783713206245908618) (lf 810740302842593320) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 8120639541) (lf 9224011622776840503304) (lf 8120639541) (lf 8120639541)) (node (lf 135804116164759) (lf 9076689879462610255894) (lf 135804116164759) (lf 135804116164759)) (node (lf 140754603163894) (lf 1062960570116702282) (lf 140754603163894) (lf 140754603163894))) (node (node (lf 101715094462601) (lf 1135007172595253302) (lf 101715094462601) (lf 101715094462601)) (node (lf 12819292335) (lf 7231799293808627335180) (lf 12819292335) (lf 12819292335)) (node (lf 8523604047) (lf 134151425392676) (lf 8523604047) (lf 8523604047)) (lf 3178789)) (node (node (lf 29140078370853) (lf 1135026963804553306) (lf 29140078370853) (lf 29140078370853)) (node (lf 1663051) (lf 5682272792713718054926) (lf 1663051) (lf 1663051)) (node (lf 9298240007368016167116) (lf 1126008766681628710) (lf 9298240007368016167116) (lf 9298240007368016167116)) (lf 3318163))) (node (node (node (lf 5033271307) (lf 954852741401444376) (lf 5033271307) (lf 5033271307)) (node (lf 16174686353) (lf 311329) (lf 16174686353) (lf 16174686353)) (node (lf 185823505580115) (lf 693636809342795798) (lf 185823505580115) (lf 185823505580115)) (node (lf 16711884985) (lf 115456103563314) (lf 16711884985) (lf 16711884985))) (node (node (lf 114910844559503) (lf 878300894926897196) (lf 114910844559503) (lf 114910844559503)) (node (lf 34638576115739) (lf 9076536749378697986056) (lf 34638576115739) (lf 34638576115739)) (node (lf 5973286937) (lf 738675004639838234) (lf 5973286937) (lf 5973286937)) (lf 3318163)) (node (node (lf 50031738740763) (lf 1144016570873266234) (lf 50031738740763) (lf 50031738740763)) (node (lf 1564857) (lf 76969169698828) (lf 1564857) (lf 1564857)) (node (lf 1990891) (lf 9224254832549881741348) (lf 1990891) (lf 1990891)) (lf 3326259)) (node (node (lf 10846928735012546469894) (lf 7896026202248525037592) (lf 10846928735012546469894) (lf 10846928735012546469894)) (node (lf 51132458688581) (lf 738668406764765198) (lf 51132458688581) (lf 51132458688581)) (node (lf 111225898279995991998988336) (lf 13288128562) (lf 111225898279995991998988336) (lf 111225898279995991998988336)) (lf 3539313))) (node (node (node (lf 42333143965709) (lf 89620667236380) (lf 42333143965709) (lf 42333143965709)) (node (lf 134702859460773) (lf 14093533217) (lf 134702859460773) (lf 134702859460773)) (node (lf 5973385285) (lf 10066640918) (lf 5973385285) (lf 5973385285)) (node (lf 139105067032763) (lf 909834884250943556) (lf 139105067032763) (lf 139105067032763))) (node (node (lf 5704687641) (lf 95668450951214) (lf 5704687641) (lf 5704687641)) (node (lf 4094074925) (lf 135249057988616) (lf 4094074925) (lf 4094074925)) (node (lf 67626072694859) (lf 115459056353306) (lf 67626072694859) (lf 67626072694859)) (lf 3440913)) (node (node (lf 6241361947) (lf 963882483530252364) (lf 6241361947) (lf 6241361947)) (node (lf 1663171) (lf 882782497342373900) (lf 1663171) (lf 1663171)) (node (lf 909383) (lf 1098968476817408036) (lf 909383) (lf 909383)) (lf 3195205)) (node (node (lf 59926672416805) (lf 810742495758942252) (lf 59926672416805) (lf 59926672416805)) (node (lf 114912724033677) (lf 78072707858446) (lf 114912724033677) (lf 114912724033677)) (node (lf 68727597867061) (lf 115462009143366) (lf 68727597867061) (lf 68727597867061)) (lf 3342715))))) (node (node (node (node (node (lf 1204357) (lf 3506557) (lf 1204357) (lf 1204357)) (node (lf 97318390243469) (lf 8043591158634331406380) (lf 97318390243469) (lf 97318390243469)) (node (lf 1062963875027697804) (lf 107761669537806) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 1675407238955171892) (lf 137452242026566) (lf 1675407238955171892) (lf 1675407238955171892))) (node (node (lf 9887797121271134789642) (lf 963877533110681628) (lf 9887797121271134789642) (lf 9887797121271134789642)) (node (lf 134153036538020) (lf 16375881844) (lf 134153036538020) (lf 134153036538020)) (node (lf 134704470319301) (lf 82470754369558) (lf 134704470319301) (lf 134704470319301)) (node (lf 9298289549712696230074) (lf 9002956971651933814852) (lf 9298289549712696230074) (lf 9298289549712696230074))) (node (node (lf 151738242203676) (lf 981880387217866798) (lf 151738242203676) (lf 151738242203676)) (node (lf 8389107741) (lf 74774173073416) (lf 8389107741) (lf 8389107741)) (node (lf 104576584825608357357895706) (lf 137449289236506) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (lf 3277077)) (node (node (lf 846764701413228684) (lf 1135019269370642508) (lf 846764701413228684) (lf 846764701413228684)) (node (lf 178125984563269) (lf 76973196328972) (lf 178125984563269) (lf 178125984563269)) (node (lf 16712081637) (lf 13288128550) (lf 16712081637) (lf 16712081637)) (lf 3424585))) (node (node (node (lf 2617319431) (lf 783715955024183312) (lf 2617319431) (lf 2617319431)) (node (lf 11142328850567662002190) (lf 7896161325630509187124) (lf 11142328850567662002190) (lf 11142328850567662002190)) (node (lf 114363102478534) (lf 7305793436785970806798) (lf 114363102478534) (lf 114363102478534)) (node (lf 69827109511223) (lf 16375513198) (lf 69827109511223) (lf 69827109511223))) (node (node (lf 25840603766799) (lf 927848736225869854) (lf 25840603766799) (lf 25840603766799)) (node (lf 104465954168982) (lf 630578722004631560) (lf 104465954168982) (lf 104465954168982)) (node (lf 103366625961301253300994070) (lf 1062931982679687190) (lf 103366625961301253300994070) (lf 103366625961301253300994070)) (node (lf 1153060609606910140) (lf 1062958371093446726) (lf 1153060609606910140) (lf 1153060609606910140))) (node (node (lf 118209782210711) (lf 1135006073083625524) (lf 118209782210711) (lf 118209782210711)) (node (lf 8523341883) (lf 78074720927756) (lf 8523341883) (lf 8523341883)) (node (lf 6241820701) (lf 909817289648685092) (lf 6241820701) (lf 6241820701)) (lf 3391773)) (node (node (lf 855771900802154638) (lf 1135023667417153620) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14362927298) (lf 9076707888363561631756) (lf 14362927298) (lf 14362927298)) (node (lf 1639378441600868428) (lf 891820483057057830) (lf 1639378441600868428) (lf 1639378441600868428)) (lf 3195219))) (node (node (node (lf 9740205143287027277830) (lf 734173610880778264) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 7583703081) (lf 882794047180668942) (lf 7583703081) (lf 7583703081)) (node (lf 14027448525) (lf 909805197436993550) (lf 14027448525) (lf 14027448525)) (node (lf 13872528070710259515480) (lf 1062958370958917682) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 9346855575561) (lf 918826693899681832) (lf 9346855575561) (lf 9346855575561)) (node (lf 12416639145) (lf 7305586267904576503816) (lf 12416639145) (lf 12416639145)) (node (lf 1108004270018969750) (lf 945838392502534166) (lf 1108004270018969750) (lf 1108004270018969750)) (node (lf 1056893) (lf 9224471026222716846154) (lf 1056893) (lf 1056893))) (node (node (lf 7969822190145161576584) (lf 918841538850160698) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 17114325151) (lf 693631311784656908) (lf 17114325151) (lf 17114325151)) (node (lf 778273) (lf 909817289648783396) (lf 778273) (lf 778273)) (lf 3326245)) (node (node (lf 99517413531813) (lf 1135043456478969976) (lf 99517413531813) (lf 99517413531813)) (node (lf 1486230763086635018) (lf 7305586271203111387150) (lf 1486230763086635018) (lf 1486230763086635018)) (node (lf 9298240007367613317292) (lf 1062964968028782630) (lf 9298240007367613317292) (lf 9298240007367613317292)) (lf 3490145))) (node (node (node (lf 10403029131) (lf 1134996726496591896) (lf 10403029131) (lf 10403029131)) (node (lf 1482805) (lf 108856349081633) (lf 1482805) (lf 1482805)) (node (lf 120410819158163) (lf 9076491721079005593622) (lf 120410819158163) (lf 120410819158163)) (node (lf 68727731871803) (lf 1108015258624950322) (lf 68727731871803) (lf 68727731871803))) (node (node (lf 6493974569610265067656) (lf 927836092177694764) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 138001394393243) (lf 1062924286098194440) (lf 138001394393243) (lf 138001394393243)) (node (lf 16711885013) (lf 9002749782979330211866) (lf 16711885013) (lf 16711885013)) (lf 3514795)) (node (node (lf 120407194837147) (lf 117658683621448) (lf 120407194837147) (lf 120407194837147)) (node (lf 1548465) (lf 76973196230668) (lf 1548465) (lf 1548465)) (node (lf 1941733) (lf 9224263839749136498724) (lf 1941733) (lf 1941733)) (lf 3506491)) (node (node (lf 26940786647049) (lf 7822338307344378200092) (lf 26940786647049) (lf 26940786647049)) (node (lf 59928551661581) (lf 7453223274187839537166) (lf 59928551661581) (lf 59928551661581)) (node (lf 132507057660081) (lf 16375513138) (lf 132507057660081) (lf 132507057660081)) (lf 3252619)))) (node (node (node (node (lf 1597579) (lf 3408255) (lf 1597579) (lf 1597579)) (node (lf 130304812884133) (lf 9371756731943835041836) (lf 130304812884133) (lf 130304812884133)) (node (lf 52232104534087) (lf 129751902421006) (lf 52232104534087) (lf 52232104534087)) (node (lf 139104933028021) (lf 134153975529546) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 95118293082253) (lf 1135014318951071772) (lf 95118293082253) (lf 95118293082253)) (node (lf 31339772698647) (lf 945863679390810145) (lf 31339772698647) (lf 31339772698647)) (node (lf 134154915848402) (lf 108861718052886) (lf 134154915848402) (lf 134154915848402)) (node (lf 114852675792889672658419804) (lf 1126007667170328644) (lf 114852675792889672658419804) (lf 114852675792889672658419804))) (node (node (lf 47832447000599) (lf 1135014320159031342) (lf 47832447000599) (lf 47832447000599)) (node (lf 16980091067) (lf 9002893888271801679880) (lf 16980091067) (lf 16980091067)) (node (lf 138003407790235) (lf 1062934181702942746) (lf 138003407790235) (lf 138003407790235)) (lf 3277079)) (node (node (lf 86440483642843358226989070) (lf 963883583041880142) (lf 86440483642843358226989070) (lf 86440483642843358226989070)) (node (lf 954875284410613892) (lf 7453367388276404027404) (lf 954875284410613892) (lf 954875284410613892)) (node (lf 136355549839528) (lf 901158) (lf 136355549839528) (lf 136355549839528)) (lf 3244363))) (node (node (node (lf 4764852231) (lf 89619861930000) (lf 4764852231) (lf 4764852231)) (node (lf 104465417232526) (lf 8043735281518988918842) (lf 104465417232526) (lf 104465417232526)) (node (lf 113813011087502) (lf 882783599672721422) (lf 113813011087502) (lf 113813011087502)) (node (lf 7986667575) (lf 137455329034356) (lf 7986667575) (lf 7986667575))) (node (node (lf 43433863667727) (lf 981874339568369694) (lf 43433863667727) (lf 43433863667727)) (node (lf 1515577) (lf 78074452492296) (lf 1515577) (lf 1515577)) (node (lf 135804250415315) (lf 7453367393773962166294) (lf 135804250415315) (lf 135804250415315)) (node (lf 69827243728991) (lf 1126008766681956422) (lf 69827243728991) (lf 69827243728991))) (node (node (lf 963870386419859607) (lf 918834390481076278) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 4228243487) (lf 7453124193896525578252) (lf 4228243487) (lf 4228243487)) (node (lf 6376087639) (lf 1125990074983694372) (lf 6376087639) (lf 6376087639)) (lf 3522845)) (node (node (lf 270353) (lf 1117010366271782998) (lf 270353) (lf 270353)) (node (lf 44535120437257) (lf 9224317869750525509644) (lf 44535120437257) (lf 44535120437257)) (node (lf 1639378441399271468) (lf 1107993268392067110) (lf 1639378441399271468) (lf 1639378441399271468)) (lf 3342675))) (node (node (node (lf 83572548509828) (lf 810737553325326360) (lf 83572548509828) (lf 83572548509828)) (node (lf 11879702673) (lf 1098956383061966862) (lf 11879702673) (lf 11879702673)) (node (lf 14027432081) (lf 9002956941965119864846) (lf 14027432081) (lf 14027432081)) (node (lf 16712130805) (lf 1126008766681628722) (lf 16712130805) (lf 16712130805))) (node (node (lf 82209907429036952849072136) (lf 981877088682983464) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 12416622745) (lf 9076473698983914684424) (lf 12416622745) (lf 12416622745)) (node (lf 5973401673) (lf 1062931982814380054) (lf 5973401673) (lf 5973401673)) (node (lf 2105597) (lf 9224471030620763357266) (lf 2105597) (lf 2105597))) (node (node (lf 32437673631771) (lf 963872585778118714) (lf 32437673631771) (lf 32437673631771)) (node (lf 516129) (lf 7231862344203410636812) (lf 516129) (lf 516129)) (node (lf 663585) (lf 1098968476816916516) (lf 663585) (lf 663585)) (lf 3522857)) (node (node (lf 30239724216359) (lf 6641539518842936737816) (lf 30239724216359) (lf 30239724216359)) (node (lf 129207314784459) (lf 9076473702282449567758) (lf 129207314784459) (lf 129207314784459)) (node (lf 62129856700463) (lf 129749754937382) (lf 62129856700463) (lf 62129856700463)) (lf 3309933))) (node (node (node (lf 13624369291) (lf 756694358065217564) (lf 13624369291) (lf 13624369291)) (node (lf 4094074931) (lf 1056818) (lf 4094074931) (lf 4094074931)) (node (lf 8929188018558074372242) (lf 7305649325995941199894) (lf 8929188018558074372242) (lf 8929188018558074372242)) (node (lf 1702429936633724986) (lf 1108019656671526962) (lf 1702429936633724986) (lf 1702429936633724986))) (node (node (lf 7674638256168252833928) (lf 1080958479508570156) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 137451571470490) (lf 107761266884616) (lf 137451571470490) (lf 137451571470490)) (node (lf 1794139) (lf 891797393312628762) (lf 1794139) (lf 1794139)) (lf 3178765)) (node (node (lf 6862900449933387776138) (lf 136350381572168) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 1515681) (lf 108861046964236) (lf 1515681) (lf 1515681)) (node (lf 16443613413) (lf 9076707901557701165092) (lf 16443613413) (lf 16443613413)) (lf 3408193)) (node (node (lf 12416524453) (lf 6715425577628246376478) (lf 12416524453) (lf 12416524453)) (node (lf 114912724082885) (lf 9529769998) (lf 114912724082885) (lf 114912724082885)) (node (lf 16846332147) (lf 115461874925636) (lf 16846332147) (lf 16846332147)) (lf 3449251)))) (node (node (node (node (lf 9463472261) (lf 3539327) (lf 9463472261) (lf 9463472261)) (node (lf 1062952877965025444) (lf 7822239241346715402292) (lf 1062952877965025444) (lf 1062952877965025444)) (node (lf 61028197523471) (lf 137448483930126) (lf 61028197523471) (lf 61028197523471)) (node (lf 9298276040563618513108) (lf 14093762642) (lf 9298276040563618513108) (lf 9298276040563618513108))) (node (node (lf 112711552966797) (lf 783715955963707422) (lf 112711552966797) (lf 112711552966797)) (node (lf 30239992635415) (lf 111058056986657) (lf 30239992635415) (lf 30239992635415)) (node (lf 48934106587207) (lf 10067230742) (lf 48934106587207) (lf 48934106587207)) (node (lf 114852675792886373586534460) (lf 8707773038774536716358) (lf 114852675792886373586534460) (lf 114852675792886373586534460))) (node (node (lf 10256777031044749778950) (lf 98966985834548) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 12684992669) (lf 909801898902110216) (lf 12684992669) (lf 12684992669)) (node (lf 137453651968154) (lf 9076680874462378754074) (lf 137453651968154) (lf 137453651968154)) (lf 3424537)) (node (node (lf 87421577519247) (lf 1135020366734786638) (lf 87421577519247) (lf 87421577519247)) (node (lf 1630279) (lf 9076680866765797359628) (lf 1630279) (lf 1630279)) (node (lf 16846266603) (lf 107756703334438) (lf 16846266603) (lf 16846266603)) (lf 3391821))) (node (node (node (lf 1122313) (lf 954870333050617872) (lf 1122313) (lf 1122313)) (node (lf 3288719405) (lf 675616918576742412) (lf 3288719405) (lf 3288719405)) (node (lf 7583965263) (lf 7453376396575170412558) (lf 7583965263) (lf 7583965263)) (node (lf 140204444672183) (lf 945863679390810162) (lf 140204444672183) (lf 140204444672183))) (node (node (lf 113810124972175) (lf 1144003926154002462) (lf 113810124972175) (lf 113810124972175)) (node (lf 8120639543) (lf 7748272096877392019464) (lf 8120639543) (lf 8120639543)) (node (lf 135804250415255) (lf 9076680872263355498518) (lf 135804250415255) (lf 135804250415255)) (node (lf 115457138711704186097745982) (lf 945866979804856394) (lf 115457138711704186097745982) (lf 115457138711704186097745982))) (node (node (lf 3825410071) (lf 981884785264377910) (lf 3825410071) (lf 3825410071)) (node (lf 12819325103) (lf 9076437672385918910476) (lf 12819325103) (lf 12819325103)) (node (lf 6376054863) (lf 111061680865316) (lf 6376054863) (lf 6376054863)) (lf 3473695)) (node (node (lf 1319057) (lf 1144031966183538774) (lf 1319057) (lf 1319057)) (node (lf 12101460469257547055112) (lf 1098955282677874700) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 139104396091565) (lf 108859033698342) (lf 139104396091565) (lf 139104396091565)) (lf 3359067))) (node (node (node (lf 1138699) (lf 89620398800920) (lf 1138699) (lf 1138699)) (node (lf 16174686381) (lf 891797397272313882) (lf 16174686381) (lf 16174686381)) (node (lf 50033618231379) (lf 6051225692985136201750) (lf 50033618231379) (lf 50033618231379)) (node (lf 16712114393) (lf 1098989367538040882) (lf 16712114393) (lf 16712114393))) (node (node (lf 114908697059469) (lf 1144006675268616232) (lf 114908697059469) (lf 114908697059469)) (node (lf 16711622809) (lf 738665109035188232) (lf 16711622809) (lf 16711622809)) (node (lf 8120901717) (lf 9076897045045469675542) (lf 8120901717) (lf 8120901717)) (node (lf 3227907) (lf 1126034055449444462) (lf 3227907) (lf 3227907))) (node (node (lf 50031738724379) (lf 1116994973108994106) (lf 50031738724379) (lf 50031738724379)) (node (lf 401441) (lf 738667312084975628) (lf 401441) (lf 401441)) (node (lf 1925349) (lf 882795694300626980) (lf 1925349) (lf 1925349)) (lf 3195187)) (node (node (lf 2751782919) (lf 6715425574329711493144) (lf 2751782919) (lf 2751782919)) (node (lf 8634058124478159274122) (lf 7305604285601620901902) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 69826438094895) (lf 137447141654566) (lf 69826438094895) (lf 69826438094895)) (lf 3457393))) (node (node (node (lf 42333143932939) (lf 819744752848519196) (lf 42333143932939) (lf 42333143932939)) (node (lf 4094074917) (lf 13556596769) (lf 4094074917) (lf 4094074917)) (node (lf 64327135158341) (lf 738672809643114518) (lf 64327135158341) (lf 64327135158341)) (node (lf 140204713140411) (lf 891820485741428804) (lf 140204713140411) (lf 140204713140411))) (node (node (lf 115459056910483) (lf 810743601377476654) (lf 115459056910483) (lf 115459056910483)) (node (lf 4094124077) (lf 129751499767816) (lf 4094124077) (lf 4094124077)) (node (lf 51133398212635) (lf 107762474844186) (lf 51133398212635) (lf 51133398212635)) (lf 3211535)) (node (node (lf 1286173) (lf 927853684363739212) (lf 1286173) (lf 1286173)) (node (lf 9445588753034933305504) (lf 9396142092) (lf 9445588753034933305504) (lf 9445588753034933305504)) (node (lf 16443547813) (lf 9002956954059747770404) (lf 16443547813) (lf 16443547813)) (lf 3522881)) (node (node (lf 828759099802157192) (lf 6641611587432091074604) (lf 828759099802157192) (lf 828759099802157192)) (node (lf 112713566560397) (lf 909805195020779534) (lf 112713566560397) (lf 112713566560397)) (node (lf 1126035163149394130) (lf 135253084520516) (lf 1126035163149394130) (lf 1126035163149394130)) (lf 3187075)))) (node (node (node (node (lf 13221601413) (lf 878287698908119056) (lf 13221601413) (lf 13221601413)) (node (lf 1433647) (lf 954862082686779444) (lf 1433647) (lf 1433647)) (node (lf 114912858300615) (lf 945833992576712718) (lf 114912858300615) (lf 114912858300615)) (node (lf 9298262528114529304756) (lf 15838593132) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 7527046286980976582794) (lf 878304192522305566) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 65424633159703) (lf 630578717172793352) (lf 65424633159703) (lf 65424633159703)) (node (lf 65426781003799) (lf 882787994900512790) (lf 65426781003799) (lf 65426781003799)) (node (lf 139104664527037) (lf 8707809067571555745862) (lf 139104664527037) (lf 139104664527037))) (node (node (lf 118207768879251) (lf 963869287243235380) (lf 118207768879251) (lf 118207768879251)) (node (lf 1564735) (lf 1062924286232985608) (lf 1564735) (lf 1564735)) (node (lf 8389369947) (lf 11006165028) (lf 8389369947) (lf 8389369947)) (lf 3244315)) (node (node (lf 7010483411371519295630) (lf 981901277938794580) (lf 7010483411371519295630) (lf 7010483411371519295630)) (node (lf 4899528711) (lf 8707754992490189996044) (lf 4899528711) (lf 4899528711)) (node (lf 68727060930637) (lf 7382384678) (lf 68727060930637) (lf 68727060930637)) (lf 3359055))) (node (node (node (lf 40133852274697) (lf 1080953530431176720) (lf 40133852274697) (lf 40133852274697)) (node (lf 3288703017) (lf 78073982926862) (lf 3288703017) (lf 3288703017)) (node (lf 5436448785) (lf 9002902898769591320590) (lf 5436448785) (lf 5436448785)) (node (lf 1144050661371822262) (lf 1107993268392067122) (lf 1144050661371822262) (lf 1144050661371822262))) (node (node (lf 927828394321764490) (lf 819747502097350696) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 3825541145) (lf 6051207670890045292552) (lf 3825541145) (lf 3825541145)) (node (lf 135804116066455) (lf 7748542320551616135190) (lf 135804116066455) (lf 135804116066455)) (node (lf 1153061709118619838) (lf 9224434997425697816650) (lf 1153061709118619838) (lf 1153061709118619838))) (node (node (lf 119307280507017) (lf 1144014371850010678) (lf 119307280507017) (lf 119307280507017)) (node (lf 12819292319) (lf 7305586270103599759372) (lf 12819292319) (lf 12819292319)) (node (lf 6375989279) (lf 135250937036836) (lf 6375989279) (lf 6375989279)) (lf 3195173)) (node (node (lf 1315079681447624741) (lf 1144034163059310682) (lf 1315079681447624741) (lf 1315079681447624741)) (node (lf 50033081294923) (lf 675618011981463566) (lf 50033081294923) (lf 50033081294923)) (node (lf 9298240007368016167084) (lf 945866977925742630) (lf 9298240007368016167084) (lf 9298240007368016167084)) (lf 3375457))) (node (node (node (lf 1812062219) (lf 963859940656201752) (lf 1812062219) (lf 1812062219)) (node (lf 32439284441139) (lf 1318950) (lf 32439284441139) (lf 32439284441139)) (node (lf 185823505596499) (lf 7231817313704694988822) (lf 185823505596499) (lf 185823505596499)) (node (lf 9445854497302812229816) (lf 1098993765584617522) (lf 9445854497302812229816) (lf 9445854497302812229816))) (node (node (lf 97316510998665) (lf 819749701120606252) (lf 97316510998665) (lf 97316510998665)) (node (lf 67623924949019) (lf 9127116808) (lf 67623924949019) (lf 67623924949019)) (node (lf 8120901657) (lf 7453223280784909303834) (lf 8120901657) (lf 8120901657)) (lf 3326211)) (node (node (lf 50031738707979) (lf 112161125400648) (lf 50031738707979) (lf 50031738707979)) (node (lf 1564849) (lf 882782497342275596) (lf 1564849) (lf 1564849)) (node (lf 1925283) (lf 7748524313849688014884) (lf 1925283) (lf 1925283)) (lf 3359031)) (node (node (lf 1384489) (lf 6641602571436743295004) (lf 1384489) (lf 1384489)) (node (lf 59928551710789) (lf 90169483231246) (lf 59928551710789) (lf 59928551710789)) (node (lf 13577380161132323012656) (lf 13556596786) (lf 13577380161132323012656) (lf 13577380161132323012656)) (lf 3178869))) (node (node (node (lf 42334217707533) (lf 918823944650850332) (lf 42334217707533) (lf 42334217707533)) (node (lf 103366442524836) (lf 901153) (lf 103366442524836) (lf 103366442524836)) (node (lf 7852466261) (lf 82466727837718) (lf 7852466261) (lf 7852466261)) (node (lf 140204578791643) (lf 9002920942854914785348) (lf 140204578791643) (lf 140204578791643))) (node (node (lf 5704687645) (lf 918829992434565166) (lf 5704687645) (lf 5704687645)) (node (lf 4094074909) (lf 137448081276936) (lf 4094074909) (lf 4094074909)) (node (lf 50033349713947) (lf 129752707727386) (lf 50033349713947) (lf 50033349713947)) (lf 3457297)) (node (node (lf 85837127663781805736280076) (lf 981896879892283468) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 1728707) (lf 891789696731332620) (lf 1728707) (lf 1728707)) (node (lf 909351) (lf 1107975676206366756) (lf 909351) (lf 909351)) (lf 3227973)) (node (node (lf 33538124849165) (lf 7527082324569524437036) (lf 33538124849165) (lf 33538124849165)) (node (lf 130306155323533) (lf 1098956382188912654) (lf 130306155323533) (lf 130306155323533)) (node (lf 66528305913909) (lf 129755660517446) (lf 66528305913909) (lf 66528305913909)) (lf 3391869))))) (node (node (node (node (node (lf 1335429) (lf 3539325) (lf 1335429) (lf 1335429)) (node (lf 130304007577765) (lf 8855247897879028072492) (lf 130304007577765) (lf 130304007577765)) (node (lf 1062962225558880396) (lf 108861181181966) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 139104933028083) (lf 115462277578826) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 95117487743115) (lf 1080953531236483100) (lf 95117487743115) (lf 95117487743115)) (node (lf 1499191) (lf 16509747233) (lf 1499191) (lf 1499191)) (node (lf 134704738771141) (lf 1107967979624382486) (lf 134704738771141) (lf 134704738771141)) (node (lf 9372076526007534436538) (lf 9076743947946906239044) (lf 9372076526007534436538) (lf 9372076526007534436538))) (node (node (lf 1237015) (lf 1080959579020197934) (lf 1237015) (lf 1237015)) (node (lf 12685107381) (lf 1098953083654127624) (lf 12685107381) (lf 12685107381)) (node (lf 138003407855819) (lf 882790193923768346) (lf 138003407855819) (lf 138003407855819)) (lf 3293461)) (node (node (lf 103364831715468) (lf 1144026466477916236) (lf 103364831715468) (lf 103364831715468)) (node (lf 178126521434181) (lf 1098955282677383180) (lf 178126521434181) (lf 178126521434181)) (node (lf 16175112361) (lf 13556596774) (lf 16175112361) (lf 16175112361)) (lf 3457353))) (node (node (node (lf 4764803079) (lf 810737552788455440) (lf 4764803079) (lf 4764803079)) (node (lf 104465417232526) (lf 8043735278220454035508) (lf 104465417232526) (lf 104465417232526)) (node (lf 936862535504150670) (lf 7453367389375915655182) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 8121147447) (lf 16509747310) (lf 8121147447) (lf 8121147447))) (node (node (lf 43432789811215) (lf 954852741804097566) (lf 43432789811215) (lf 43432789811215)) (node (lf 135252682408119) (lf 9076428662987640897544) (lf 135252682408119) (lf 135252682408119)) (node (lf 103367511432038939215151126) (lf 82470754467862) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 1153060609204256956) (lf 9224434995226674561094) (lf 1153060609204256956) (lf 1153060609204256956))) (node (node (lf 819742003801809042) (lf 1144013272338382900) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 4228309039) (lf 639588116256112652) (lf 4228309039) (lf 4228309039)) (node (lf 8389369933) (lf 1062939679260983332) (lf 8389369933) (lf 8389369933)) (lf 3440925)) (node (node (lf 270367) (lf 1144030864524427348) (lf 270367) (lf 270367)) (node (lf 117661570228418) (lf 8707809035685718540300) (lf 117661570228418) (lf 117661570228418)) (node (lf 1639378441600868396) (lf 945863679390810150) (lf 1639378441600868396) (lf 1639378441600868396)) (lf 3227987))) (node (node (node (lf 84122371432581) (lf 756694357796782104) (lf 84122371432581) (lf 84122371432581)) (node (lf 7583703057) (lf 945833992576573454) (lf 7583703057) (lf 7583703057)) (node (lf 16174948559) (lf 9076707889463073259534) (lf 16174948559) (lf 16174948559)) (node (lf 113643749955258445950812216) (lf 108859033698354) (lf 113643749955258445950812216) (lf 113643749955258445950812216))) (node (node (lf 26939175854093) (lf 927833893154439208) (lf 26939175854093) (lf 26939175854093)) (node (lf 12416639129) (lf 7453160220494521352200) (lf 12416639129) (lf 12416639129)) (node (lf 1108003719927611542) (lf 9002956946363166375958) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 1056889) (lf 1062964968163213394) (lf 1056889) (lf 1056889))) (node (node (lf 972878685320454280) (lf 927843788759089210) (lf 972878685320454280) (lf 972878685320454280)) (node (lf 9371806279240076607646) (lf 738667307253137420) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 761945) (lf 945846087204618276) (lf 761945) (lf 761945)) (lf 3211559)) (node (node (lf 8412490009117514285188) (lf 1144050655733727352) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 1486237360156401674) (lf 7453160223793056235534) (lf 1486237360156401674) (lf 1486237360156401674)) (node (lf 7584210991) (lf 115456103563302) (lf 7584210991) (lf 7584210991)) (lf 3514795))) (node (node (node (lf 13624254603) (lf 1135014318682636312) (lf 13624254603) (lf 13624254603)) (node (lf 31339638579237) (lf 108860308766758) (lf 31339638579237) (lf 31339638579237)) (node (lf 120410953375891) (lf 90170020102166) (lf 120410953375891) (lf 120410953375891)) (node (lf 69827243499579) (lf 134148204118066) (lf 69827243499579) (lf 69827243499579))) (node (node (lf 7674566190327676371080) (lf 954857689941966892) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 138001528610971) (lf 74774172975112) (lf 138001528610971) (lf 138001528610971)) (node (lf 14564368537) (lf 9076536759274302636058) (lf 14564368537) (lf 14564368537)) (lf 3547567)) (node (node (lf 120407060603027) (lf 117660831105096) (lf 120407060603027) (lf 120407060603027)) (node (lf 1548449) (lf 1107962482066243596) (lf 1548449) (lf 1548449)) (node (lf 2007269) (lf 7748542328248197529636) (lf 2007269) (lf 2007269)) (lf 3522875)) (node (node (lf 10920724719606218145800) (lf 9298077833243826683932) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 100344237589254090412032012) (lf 7748371179367729233934) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16174948529) (lf 16509747250) (lf 16174948529) (lf 16174948529)) (lf 3375481)))) (node (node (node (node (lf 1335443) (lf 3441023) (lf 1335443) (lf 1335443)) (node (lf 130303739076749) (lf 9298113870836938735660) (lf 130303739076749) (lf 130303739076749)) (node (lf 61028197556295) (lf 9530359822) (lf 61028197556295) (lf 61028197556295)) (node (lf 136905641074869) (lf 135253487173706) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 112710479126669) (lf 1144003926019784732) (lf 112710479126669) (lf 112710479126669)) (node (lf 65424767508519) (lf 1098986069003108385) (lf 65424767508519) (lf 65424767508519)) (node (lf 134154714497220) (lf 111060741341206) (lf 134154714497220) (lf 134154714497220)) (node (lf 114852675792889672658419772) (lf 9076897070334237114436) (lf 114852675792889672658419772) (lf 114852675792889672658419772))) (node (node (lf 30238650327047) (lf 1144009973803499566) (lf 30238650327047) (lf 30238650327047)) (node (lf 12685058221) (lf 8707754990291166740488) (lf 12685058221) (lf 12685058221)) (node (lf 137453652033738) (lf 1098962979258777626) (lf 137453652033738) (lf 137453652033738)) (lf 3293463)) (node (node (lf 86441664369572614550798358) (lf 981897979403911246) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 1026932878448541828) (lf 7748515293456293724172) (lf 1026932878448541828) (lf 1026932878448541828)) (node (lf 16107995304) (lf 16375513126) (lf 16107995304) (lf 16107995304)) (lf 3260747))) (node (node (node (lf 2617434119) (lf 918823943845543952) (lf 2617434119) (lf 2617434119)) (node (lf 104465417232526) (lf 9298113888429124780108) (lf 104465417232526) (lf 104465417232526)) (node (lf 1712209) (lf 9002893891570336563214) (lf 1712209) (lf 1712209)) (node (lf 140204444672243) (lf 137455463252086) (lf 140204444672243) (lf 140204444672243))) (node (node (lf 81605370723245044522893318) (lf 1080953531370700830) (lf 81605370723245044522893318) (lf 81605370723245044522893318)) (node (lf 3825655861) (lf 7231763262812585050120) (lf 3825655861) (lf 3825655861)) (node (lf 119311441748119) (lf 7748515298953851863062) (lf 119311441748119) (lf 119311441748119)) (node (lf 115457138711704186634747998) (lf 9076897071433748742214) (lf 115457138711704186634747998) (lf 115457138711704186634747998))) (node (node (lf 963870386419851410) (lf 927841589735833654) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 8523341871) (lf 7748272099076415275020) (lf 8523341871) (lf 8523341871)) (node (lf 6376087631) (lf 11006263332) (lf 6376087631) (lf 6376087631)) (lf 3359007)) (node (node (lf 1319071) (lf 1135024764781297750) (lf 1319071) (lf 1319071)) (node (lf 48933166948361) (lf 1062926485256241164) (lf 48933166948361) (lf 48933166948361)) (node (lf 139104396091627) (lf 909835981346619430) (lf 139104396091627) (lf 139104396091627)) (lf 3359063))) (node (node (node (lf 92368641532036) (lf 819744752580083736) (lf 92368641532036) (lf 92368641532036)) (node (lf 16174686383) (lf 10066599958) (lf 16174686383) (lf 16174686383)) (node (lf 16174948497) (lf 1062927584767868942) (lf 16174948497) (lf 16174948497)) (node (lf 136905775554777) (lf 945866977925742642) (lf 136905775554777) (lf 136905775554777))) (node (node (lf 82209907429036952849055752) (lf 1080956280485314600) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 16711622837) (lf 84671522357256) (lf 16711622837) (lf 16711622837)) (node (lf 8120901719) (lf 1098960780236013590) (lf 8120901719) (lf 8120901719)) (node (lf 2105593) (lf 1099008059236008044) (lf 2105593) (lf 2105593))) (node (node (lf 50029859676187) (lf 963877535123947578) (lf 50029859676187) (lf 50029859676187)) (node (lf 499761) (lf 7453223273088327909388) (lf 499761) (lf 499761)) (node (lf 106390194915959185433296928) (lf 7305793448880598712356) (lf 106390194915959185433296928) (lf 106390194915959185433296928)) (lf 3391789)) (node (node (lf 3154452519) (lf 6641602569237720039448) (lf 3154452519) (lf 3154452519)) (node (lf 129207314800843) (lf 693632410490978318) (lf 129207314800843) (lf 129207314800843)) (node (lf 8523735119) (lf 1108015258624950310) (lf 8523735119) (lf 8523735119)) (lf 3342701))) (node (node (node (lf 1155085) (lf 774708756574732316) (lf 1155085) (lf 1155085)) (node (lf 3557187621) (lf 2105394) (lf 3557187621) (lf 3557187621)) (node (lf 8929206032956583854226) (lf 7453223278585886048278) (lf 8929206032956583854226) (lf 8929206032956583854226)) (node (lf 140204713140467) (lf 1126035154961088562) (lf 140204713140467) (lf 140204713140467))) (node (node (lf 10403111059) (lf 1116987276527599660) (lf 10403111059) (lf 10403111059)) (node (lf 137451705688218) (lf 108860778528776) (lf 137451705688218) (lf 137451705688218)) (node (lf 51133398278219) (lf 84669777625114) (lf 51133398278219) (lf 51133398278219)) (lf 3244301)) (node (node (lf 8043492070650799079562) (lf 138549404860488) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 2105529) (lf 111060070252556) (lf 2105529) (lf 2105529)) (node (lf 15906676933) (lf 9224281854147646013476) (lf 15906676933) (lf 15906676933)) (lf 3440961)) (node (node (lf 11342749833) (lf 7822230222052832739358) (lf 11342749833) (lf 11342749833)) (node (lf 130306155323595) (lf 78068681326606) (lf 130306155323595) (lf 130306155323595)) (node (lf 16846348531) (lf 129755526299716) (lf 16846348531) (lf 16846348531)) (lf 3473785)))) (node (node (node (node (lf 11074084997) (lf 734170311808974864) (lf 11074084997) (lf 11074084997)) (node (lf 1062946280693858444) (lf 7896026217641687826484) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 100949364644900102929465414) (lf 882783596854001678) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 9298276040563618513076) (lf 134154512400466) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 6346382602072256233604) (lf 810737553727979550) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 65424633258023) (lf 1098993765584617505) (lf 65424633258023) (lf 65424633258023)) (node (lf 52232641470487) (lf 134150485868566) (lf 52232641470487) (lf 52232641470487)) (node (lf 139105067245805) (lf 909835983762571334) (lf 139105067245805) (lf 139105067245805))) (node (node (lf 10256777044238889312262) (lf 918833290969448500) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 16980091053) (lf 9076707886164538376200) (lf 16980091053) (lf 16980091053)) (node (lf 1126020317460381850) (lf 891797395997245466) (lf 1126020317460381850) (lf 1126020317460381850)) (lf 3490073)) (node (node (lf 105014032031895) (lf 1144027565989544014) (lf 105014032031895) (lf 105014032031895)) (node (lf 47834058006599) (lf 9224254819355742208012) (lf 47834058006599) (lf 47834058006599)) (node (lf 15906726091) (lf 108856349179942) (lf 15906726091) (lf 15906726091)) (lf 3457357))) (node (node (node (lf 22541666164743) (lf 963859940119330832) (lf 22541666164743) (lf 22541666164743)) (node (lf 3288719401) (lf 882782501436162060) (lf 3288719401) (lf 3288719401)) (node (lf 5436465169) (lf 7748524301755060109326) (lf 5436465169) (lf 5436465169)) (node (lf 136905775308983) (lf 1062957271447273522) (lf 136905775308983) (lf 136905775308983))) (node (node (lf 113811198713999) (lf 774711505823563816) (lf 113811198713999) (lf 113811198713999)) (node (lf 3825639465) (lf 8707502788712033533960) (lf 3825639465) (lf 3825639465)) (node (lf 135804116164807) (lf 9224254824853300346902) (lf 135804116164807) (lf 135804116164807)) (node (lf 115457138711701987074490430) (lf 9002956974950468698186) (lf 115457138711701987074490430) (lf 115457138711701987074490430))) (node (node (lf 5973155865) (lf 1080963977066709046) (lf 5973155865) (lf 5973155865)) (node (lf 12819325087) (lf 82472767504396) (lf 12819325087) (lf 12819325087)) (node (lf 8523604055) (lf 129753378816036) (lf 8523604055) (lf 8523604055)) (lf 3490079)) (node (node (lf 1351843) (lf 1080983768276009050) (lf 1351843) (lf 1351843)) (node (lf 12101460473106039095304) (lf 1107962482066833420) (lf 12101460473106039095304) (lf 12101460473106039095304)) (node (lf 132507057627309) (lf 1098987168514752550) (lf 132507057627309) (lf 132507057627309)) (lf 3391835))) (node (node (node (lf 1006739467) (lf 107212584845336) (lf 1006739467) (lf 1006739467)) (node (lf 11879653521) (lf 11006148641) (lf 11879653521) (lf 11879653521)) (node (lf 1522266157846528083) (lf 693636808537489430) (lf 1522266157846528083) (lf 1522266157846528083)) (node (lf 16712114361) (lf 1107996566926999602) (lf 16712114361) (lf 16712114361))) (node (node (lf 97316511015049) (lf 783720904101576748) (lf 97316511015049) (lf 97316511015049)) (node (lf 1531963) (lf 738665113061720072) (lf 1531963) (lf 1531963)) (node (lf 5973385241) (lf 9224480004834669281302) (lf 5973385241) (lf 5973385241)) (node (lf 3260675) (lf 1126035154961088622) (lf 3260675) (lf 3260675))) (node (node (lf 32437673615371) (lf 1135009371618508858) (lf 32437673615371) (lf 32437673615371)) (node (lf 96718788214909369626001440) (lf 9002749775282748817420) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (node (lf 1990885) (lf 9002893903664964468772) (lf 1990885) (lf 1990885)) (lf 3277107)) (node (node (lf 3691372583) (lf 7822230218754297856024) (lf 3691372583) (lf 3691372583)) (node (lf 1679437) (lf 7453178238191565750286) (lf 1679437) (lf 1679437)) (node (lf 1974385) (lf 1126035154961088550) (lf 1974385) (lf 1974385)) (lf 3482023))) (node (node (node (lf 42334217674763) (lf 837759151358033948) (lf 42334217674763) (lf 42334217674763)) (node (lf 7852171301) (lf 13557309514) (lf 7852171301) (lf 7852171301)) (node (lf 5704933445) (lf 9002749780780306956310) (lf 5704933445) (lf 5704933445)) (node (lf 139105067229403) (lf 9002902928456405270596) (lf 139105067229403) (lf 139105067229403))) (node (node (lf 3557007385) (lf 819750800632234030) (lf 3557007385) (lf 3557007385)) (node (lf 4094124061) (lf 9127706632) (lf 4094124061) (lf 4094124061)) (node (lf 52232909905995) (lf 108861986488346) (lf 52232909905995) (lf 52232909905995)) (lf 3375377)) (node (node (lf 1946378253) (lf 954875282128011340) (lf 1946378253) (lf 1946378253)) (node (lf 1614019) (lf 134149814779916) (lf 1614019) (lf 1614019)) (node (lf 15369543845) (lf 1062939679395774500) (lf 15369543845) (lf 15369543845)) (lf 3547567)) (node (node (lf 1417261) (lf 6715425585324827770924) (lf 1417261) (lf 1417261)) (node (lf 130305886871693) (lf 945833992576614414) (lf 130305886871693) (lf 130305886871693)) (node (lf 2007157) (lf 137452107808836) (lf 2007157) (lf 2007157)) (lf 3219847)))) (node (node (node (node (lf 13221798021) (lf 734173610343907344) (lf 13221798021) (lf 13221798021)) (node (lf 26941189316623) (lf 1135006070465953844) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912858300559) (lf 1062927584633176078) (lf 114912858300559) (lf 114912858300559)) (node (lf 9298276040562678857908) (lf 134156257230956) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 7527046286980775231620) (lf 89620801454110) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 93696104730989123407757334) (lf 76974940848136) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 52232641372183) (lf 891795194289471510) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153060609606975724) (lf 945864780781600838) (lf 1153060609606975724) (lf 1153060609606975724))) (node (node (lf 100615985504407) (lf 981883685752750132) (lf 100615985504407) (lf 100615985504407)) (node (lf 4228341815) (lf 1098953083654619144) (lf 4228341815) (lf 4228341815)) (node (lf 6241869853) (lf 90163309232164) (lf 6241869853) (lf 6241869853)) (lf 3277083)) (node (node (lf 720663361889681550) (lf 1080980469741125716) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 5302181895) (lf 891789699415851020) (lf 5302181895) (lf 5302181895)) (node (lf 68727060930605) (lf 134148203626534) (lf 68727060930605) (lf 68727060930605)) (lf 3457359))) (node (node (node (lf 40134926016521) (lf 1134996725959720976) (lf 40134926016521) (lf 40134926016521)) (node (lf 3288702993) (lf 10805690382) (lf 3288702993) (lf 3288702993)) (node (lf 7583965257) (lf 9076689875064563744782) (lf 7583965257) (lf 7583965257)) (node (lf 1117028513516011702) (lf 1126007667169984562) (lf 1117028513516011702) (lf 1117028513516011702))) (node (node (lf 927837190414786698) (lf 837761900606865448) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 8120639529) (lf 675614713446580232) (lf 8120639529) (lf 8120639529)) (node (lf 1108004270019068102) (lf 909809595483504662) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 140754603163838) (lf 1098989367538335818) (lf 140754603163838) (lf 140754603163838))) (node (node (lf 828750302635278472) (lf 102265520717882) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 17114325175) (lf 675616917301673996) (lf 17114325175) (lf 17114325175)) (node (lf 8523603999) (lf 137449960325156) (lf 8523603999) (lf 8523603999)) (lf 3227941)) (node (node (lf 160531650773029) (lf 1117024659922944112) (lf 160531650773029) (lf 160531650773029)) (node (lf 43435877294091) (lf 82472901722126) (lf 43435877294091) (lf 43435877294091)) (node (lf 8855504637150434525356) (lf 111058056986662) (lf 8855504637150434525356) (lf 8855504637150434525356)) (lf 3408225))) (node (node (node (lf 5033287691) (lf 981874339165716504) (lf 5033287691) (lf 5033287691)) (node (lf 168228903354419) (lf 1056806) (lf 168228903354419) (lf 168228903354419)) (node (lf 120410953392339) (lf 7305604289999667413014) (lf 120410953392339) (lf 120410953392339)) (node (lf 2056315) (lf 1108000964973576242) (lf 2056315) (lf 2056315))) (node (node (lf 114908697043081) (lf 837764099630121004) (lf 114908697043081) (lf 114908697043081)) (node (lf 11585104751533025091634) (lf 74770146443272) (lf 11585104751533025091634) (lf 11585104751533025091634)) (node (lf 14564384981) (lf 7748371185964799000602) (lf 14564384981) (lf 14564384981)) (lf 3350935)) (node (node (lf 10404369013426366930954) (lf 112163272884296) (lf 10404369013426366930954) (lf 10404369013426366930954)) (node (lf 1564833) (lf 891789696731234316) (lf 1564833) (lf 1564833)) (node (lf 1990819) (lf 891802893555384356) (lf 1990819) (lf 1990819)) (lf 3522871)) (node (node (lf 26940786663461) (lf 6862963500321660567580) (lf 26940786663461) (lf 26940786663461)) (node (lf 42336231399437) (lf 738668407570071566) (lf 42336231399437) (lf 42336231399437)) (node (lf 13577380161132188794928) (lf 14093533234) (lf 13577380161132188794928) (lf 13577380161132188794928)) (lf 3277173))) (node (node (node (lf 42334217805837) (lf 927831143905607708) (lf 42334217805837) (lf 42334217805837)) (node (lf 1098981675520925860) (lf 1319022) (lf 1098981675520925860) (lf 1098981675520925860)) (node (lf 7852433477) (lf 882787994900414486) (lf 7852433477) (lf 7852433477)) (node (lf 140204578660539) (lf 9076707919149887209540) (lf 140204578660539) (lf 140204578660539))) (node (node (lf 151736094523416) (lf 927837191689322542) (lf 151736094523416) (lf 151736094523416)) (node (lf 8389107765) (lf 891787497708077064) (lf 8389107765) (lf 8389107765)) (node (lf 67626072694811) (lf 10335666202) (lf 67626072694811) (lf 67626072694811)) (lf 3490065)) (node (node (lf 103914386186381) (lf 1080976071694614604) (lf 103914386186381) (lf 103914386186381)) (node (lf 1613893) (lf 909804095509250060) (lf 1613893) (lf 1613893)) (node (lf 974919) (lf 1125990074984284196) (lf 974919) (lf 974919)) (lf 3260741)) (node (node (lf 59927477723173) (lf 7600869300864496861228) (lf 59927477723173) (lf 59927477723173)) (node (lf 130305886822541) (lf 1107963581577871374) (lf 130305886822541) (lf 130305886822541)) (node (lf 68727329169461) (lf 13288456262) (lf 68727329169461) (lf 68727329169461)) (lf 3416479))))))
set_option maxRecDepth 524288 in
private def p35665 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bbe3f286ee8dd31fdc37447c18fea1f722a7c7c90a9d1efe3e1854e8f7b1f042a747738f7e153a3b8c7bd0a9d0d5e3b983568da71dc41ab40018da6000236ec6dd00011bd61bb86f4831f069c0c74191834e06420c6c1a7031903360d680cc8327069c0c94f7f887e3dfa366c6cd1fa53d4e3668f52836b06d47ec4f85803a3efa79dc1b31f813b6600f8fa893c30ddc7e346d1835a3ee2367c6c91f090f4616589e0871f0ddc79d40ed836a03b2073c1b501cd03960da80e481d706d407541b186ee0e3a074c1b501d106060d88180830b06c40c241af86f60f420d2c1af034906860d781a08bd31b442f4438d86ee0e321c9c377072511b61be846c88d30df423446cb8d923b621c5c37707150e961bc83a487470de41d1446f86fa11ba238c37d08e10f561bd83d4828f06cc0a34141836605020a1c1b302850f4e1bd83d28d4f1b3435346c18d961b0232ec6cf0cb9071e0db81c6839306dc0e441cb836e072a0cfc1af033d068e0d781a28d7f1b2c35f46bd8d961af235dc6cb0d751a9636686a48d471b3435146a18d9a1a8234fc6cd0d3d3f2e0da8fd69f930ddc7e54efd83663f223b7c1e706ae1dbc3a4c7ed0e911dd61ab854f1dfa1dd23b5c76b06ad3f7e1ab87770ee93f760ca80bc9fb7018c068809a8e3301a438c423184463612115c22b06ba08c236bc6d700013ef600a8fa6837b09c40de4719832a0302308cfbd0e31182630486110ac53dfe3648f7e9fb3094c0744fd7889e096c0754f5386321a92397c4451ea50d3e0c8872f10161bdc39180cb069e05f22eec6c90bb93f560d9812103493f4e30986a2830f06c40c34fd184a608627e7c3050d253f367ca87109f9700642b4838e9f93048c1638fc09f8f15bc1c74fc58b12013a1f5c38108720faa37ec54f0dfa064a7e1c4d307020eca7e0c4e302850e461c683910ade10127dfc3f500ce0262380c7011f7b1ddc3c44fbb8fb21bfe3e386fe9f73091c22180ca9e33146c78c4fb78bd63ed62b385629f672014395c7c70e553ec62f585629f5f15cc2b1473986f2158a373c6e70e713c4678885de9f5b0b747804fab860a14ac3488f830c8d3ea62bb83909f1701a47c5474b8fae1d2a7d3c0ef1ead3e961ab81390ede1c563f687149f471dbc1ab475f8fe60a7c373875e8ebb202c3ae47258e4a05f27d0c7f10e2f1f1c38b4f9f8476177a7cec06b00253e6e09181448d2b17ec34a4f998a9e032c37187c28dfb3e543de46e38dc61bf27cbc7d31f2b202c3974f9388b23e4677f825e9f1f06dc2ba81c89f030e247c081c08fab1b9c38045c58dc61f52043c087002517062e285550b811e1e3f7861f8fae1e1a30cc61f0aae18627c6c37f09211d36373874c9f1703bc0094f8980ce004a7c3c06d00253e1612384430bbd1a5617f86949f071fa43fec7ff0ff90e0e1c187830dbe070a7c0c7430f031eec3c04f7f848a177a7becf150fd13dee02f83c49ef301a40b94f7788ba1ea600087a90fa21b5a7bac19502dd3dce25c83a69ee309dc0e14f6f89f6116a4f1c6cb0aa5278612881c503e9277e4ef82f905ea27824efc9df0606278a0c1c1b103053db6032809a9ed712c421546e18a9e1b843e04f698d8614643338f638a9e3d8c3594f678b923d962a78f171ec720243de4f61862206c40b381828fd70d5c3b786e18dc21fac3244f5f83620c2c19983749ebb0cec152446b88d614427adc36b1eb30d6c1134f5780ca004a7aac299053a2d6a7a9c3cb084d1db63b6835688d711ac23685f30a293d461bb83909e8b3d141ab4f4f836e07d24edc29913b53d3603280969e9717bc31d4f49899e1c9277ec6e70f911c2e77e870a8f8b1b843f547258a9e1c943ff87be8e9f1ffc3a746e58dca1f142a747998f8e1e627a3c3571e2e3d163b58809901620227a1c3cb0a213d063fb870a9e7f116c0b087a70e3b1f9438e4f3d85ba376279dc56907213ce62ca85c29e6f094418781c504253cd62f785629e670c3c13f4f318b2a15942b14f2f861e09441ba413f836604fa796c5950ac529be5378a6b06e9298652e8a6106e93cae19982e89e530de40094f2788ba1e363c6870a9e4b15bc2b1414583660512791c377002506760d7833703393c861e38f1f8ef21e9a3b0c80b0ec13c7636885b7089609542f44f1b8c9a18fa78cc3bd07cd1ade361853b0d6d3c5e36186b69e2b1ffc3924f138d921774788c3570faa1f5c3b845a78d8a1b242d34f0f8f4e1fe63f287f89df715d42b147af90161eba777c7d30f3b202c3ce43a786f20e9a3d5c45b0db71eac30286db0fc11c363e8870c8e373bbc1e446d58daa000237ac0631df51b6600086db0db102be0c58161015e1c6c3fb86f48f1b1fdc3d247798fca1e323a2c7790fea1d4a36fc6df0e893c361bd801d07ea0e4a785cee90f453b860008ee103851c0e3fa87029e1301640bb815e9e0f098477f845a9e0b1eec3d54f038fa21ea2780c45d04c63bfe3d587bb0eb13bf63fb87549df700740094ef982ee041277bc29704c53bd63a9873b8fea1cea779c27104c11bb63fa86ec8eaf1f443ab4ef1878e3bbe000878d0fca1b52776c063017d1e463dd87909dd70f741e34ee98fea1de2773c06301a202fa772c1c11dc70004770c73b0fea1b4a76fc06104020f840bb80849dbb018c00947478fee1d1a76dc49308ad3b6621f82450bb9) (ReplayFast.packedGroup 6 0xcfc35e50938aee424a891c68b0c09448627d9020a23f005c83f511d8e12041288dc1c7061e072288cc4bd0255445e0248146a22b0ea41c2511189f64442889c507205d44461e4910f9e3e11727bdc7791ef5443618581690305442e19e812503494426128830905d9441e38487aca207440c1c4510587ae0e22881cf0b08b5440626f82eea1ff141c1e950fd866e05ac0d04fdb80c6034400a8fdb013243ee18a8182a1f301ac2cc83d2a08718dc82150f781e212ec2f8846c8edb0c7c157876ca1eb1d3c10150f38a5601fc2d1817d1f661a4a878c2bb0bf6191a877c33f0c721af2876c3170b721a92875c4e905aa051a874c25b01d9439e2748142a1cb051c7e48490a0e312f41d3504d8ab2163281ac3ff20693f9604f809904a603aa1b0c36120e13d7e1b0904c8eef0d847f2455386c21dda1bac3611ebd0bbe1b0855285db0d841ba428585da0d641774283850a0d8c1414a81802a04f486b43739e0a1f821b7cfbf08b50d861b08a8086d3426c2ee436186e60dbc1b483610afa2982871c3f51f913d8e29f83311ec5438619886b4a1bf11d440550dd90121ad286dc45f0a2143662ae855f0d0205ac34150d781a2013286ac17d0da2434e3718728a1a305d438181049f9f3f3c22b50cf852a097a7eec0691fb9433625c84709fb700547ed47018e020eda865c4fd08b5432603083c8a18f1f143de50c58eae097a7d6c4ff1f59430e03580c0a1831cec0e140af80ba00a405750bf80ce0fd40d74fc380c23f0a85ec3050e4b01ec39250bb8fce202435950b9830e05b285bc02f0f5142d60d4830100fe1c92859c18f0dce153a858c239032203343718734a15f09dc0e050ad88be143a855c49108d942a602e86d8a14f0f7c7d350a5921e172448350a3886a42863fe87728d9f1b3c7dd86d0a13f13ec22e509d8796143a330c6610fad020e02b8082a137171440847ff8b2a1ffa84cc59700ce0fdc0d7509789363e9a84ac7d90bbd424e00f81b0a1230d040d1508f89be0e9a846c5f30a1603cc237508b8676422616382a6a10f1de41e246f38de61e4a842c7fd0ed9420e1ee8389078e11cc276846ea103021437786d4a0ff15ac0f79059038e0e8c12a9022a0fb03c4653507b866e0ba283cc56b0ac541de28580f3205d41d618382e8a0e7142c3435071861e09241ba506f88363bbc2ee506d87ba404a835c5ed0c261a12834c4750c09419e14b825ea0cb139c0a150638f8a192a80ac49d2029418622383a2a0bf009436e4f459e8a1ad27fac779078d3e3e12d80be84f33fd47eb41ed83da09e47c7505d80363b7282dc47f20a140b61d28493205941662b581ef0b1d415e8048458a0ab1114214505389720e92828c3dd071140ae81586d48e8b1d14130504f84c61d5c36b40a18e8a0e2204ec0a100060272826c5f308da12ac2a9504b8d060cfc36050498d0e1a0418686a6a08f0054028504586261a9a821c2c90cb94106820809885570a6413142a985560d6c1545041862a085281fc4851ea140f67fa83888f231e447d4503b852e2b0a81cc581201540de2c7858b05a6197281ac01d036140ce34286a706b21b02818c573036140be2f9847081a7034c04b502d88b21e9c815c7791f533ea41e250299fea0e12813c0230dad409622585e8a047111c2f450218792407e78f845aa03b0f747d3501b88f211627dac5ed1f693f0627e8fc0a0330a647fb50178f52116280ac29d005e0462809d0091f4d40463798782a01f112421241bf83c606fa806c019071d402e2bf85791b69402624983a4a00f3d0408c50058e6e0d5a801c7c5101d0a6e39b8764851f0a6c1478774a0031e7c3df4fff8b1e162c1698ffd89c219727fdc7630ed93fe61bb85690ac53fde138825e9feb3ba40004ff3854e0b1c0944ff181a2013a7f7c6d91fdb1d6412f4fe585ca3f927f5c27304bd3fa62bb8efa9fcf11340754fe585ce0dd27f1c319030d3f863f487fd0d213f6612f86030f821d4a041c0c501053f5e1ee847707113f4e1e48fcf89263f1e20583a69f8713f41d183a50816124c7e0c3c91e3e1f927dfcf050e853ee618b86a69f5f09bc7b44fab88f209cc7c94fa988160e8a7d3c47710153e7e1388f6984be3bd40e14f2380ca00747914f5d86ee17b47d74f2f8dca204a2d2c6890bae169277dc01f0395202e22c8f0b07111ffe0db85ed1df51fde12f870b022d1fd61bc8fa68fdb0f841e247e589fa11723efc5db0b8a1efa1a7c1a9069d1f761928f6887230ddc1c847d78d8a3eaa3e8c2c51eb91f2e21c8fc28f8f006402843eb8a420faa3ddc6c51f9d1a5636386948f671b247cf477785963cba325c6c70c95192636386488c8b1b1c322417d835205f2359c6c30d651ad636186b48d5f1b0c35746b18d861ac2064c1ad0191191e36386468d1f1b1434740cf835a033a065c1ad0195176636485d88bbf1b242ef4139835604e2348c6c50d211a36362868c8d271b1434945db8d92176a3b3c7770ecd1cb63bb872c8ed31f1c3d947378f8e1cda36ec7690db91d6e3b4875a8e131da438446f38ed21bca390c7bb0e411c3e3dd870e8e0f1eec38346f18f761bc23cfc7d70f3d1e5e3eb87968ea31f5c3a847b18fda1ec23c2c7ed0f091ede3ff87b68f2b1ffc3ca47638ffe1d8a3dac80b0f691f263e887de8e3f1f4438f47058fa21c123e1c7e50f95)) (q (ReplayFast.packedGroup 6 0x421a90cc6a90c7948563e48602a40b13f41e350c18aaa0f5c40384ed08b61eac3d185a3218147f613884590db61e8c39d8ee90386168c1c44bcf8f023c145e751eb863e1dba5ffd1eb071128761398a25073628725fec7ad0f062f3e22c839b070d28ee51d847f179e2ff25fcc02f241d2fde9028bfa979f15f46284a3ba4322fdc51d92150afa15945fa8bf907ba41442bc877d17fe1de425b91fd24222f3a90cd21517ee28ec5fd8c450aca313c1ee90510b02486c3be878318a62f2c3bc84b7005e483c8fe8bd8a42b46842be92058af62fca8d0d22717f528ee5fb8bdb1476487c2be858118a62fbe25b83a494772ff45fd857b17e62fec51d85570af22ffc25b856517f248141eb83f107121dfc3e48bef04e2181434591a11801481625b80670aae15540d790ff083a0bbc898c651189718ec898863e97b748645ed4bf797ee485490c8c4b243e15f4911857d188a31449028c20a44f160c61d521597ee487c90a8bf70afa488a912c4b30749488e90d8bcaa4431d0c0e0521b8b024714629521597ee486c90a8c4b8afa312a90ac0670aaa15f4628921507a60f5c1c487830eb6480461052158aca313c276921508b5487e2c1921d8afa30ea90dcbf7243315f45f44bf797b62fdc5fe8bfb0aca2fe42bd8bf3242f0e942498459242b1e8c8ffcee923fe0e22909d20f0f5a1f92908c0611f51483e03086dca41b13f4864520b8b0230fa904c27120cd481e28390ff22de0f52778c4fd00c23bc2902c02f24021d643c08f0507821b62901c1d304bd480613890cea3ff09dc39d87c11ee2168c83451fd8aae03cc23884ed1f8e0f0a8fdc7c90e8147e6328863aa3ef09c460851f3a36a47ca8fac75909da1e0488283d2a3e7155c8b851f184e247be16e84ff1e0d47b60d783d507ae13b488151eb89da0f5c1e951e9820a3dc40ba91e783ee027a3d4c7a908b540160d590049f4b06ac7d24f11835a3c420f4c1ad03d11f7e0d687de8fd706ac3f54f7b80be3dea87ac2f721e9439627390e49ec7069c7b150b58a5242d23eec5310fb91b4e18f86d28dc306ac37051978866465a8a3c1ad228d1db6179876ca3af11148eb51cf8476473a8bdc1b722f543ce18190f2a3a715a42c850d7802a435a78cc4311e31472e26e91caa373110c8dc51598a5645624dac5351369451626e9144a19b03c486650ff8b3243fa3ddc52b0f7515c62b891d2a39b0ce48e65199867a46628a9c57122a547961a286bca3c70d140d2504389c2410a874c44f21d140d62b79034a1cf0b548735129867244a28f0c013009a03bc8efc2d10285477622480e8a3b70c5c35251d984de07028ebc55103620e342b9848c9f0b01941fa8f8502ce0f4a8eac35d06d60a921f4c52107d1474e00d820f038d474611d85dc8da70bcc15786d2a39f17342ee475d849608be19d822e8e230dac1b2827c853f04e414f875d0e21473633f86bea3970b0432451c9814610aa8e3c715027146a601e84412352153a8e2c4bd07493e9626e82c11f49470e2fb864aa38317cc2b15095819e1bfc84a4f11848e110c78841e9848600ec15e86d30e9607a28dfcef90e06000236dc2710db61162403c06707a51d9e3b38806a37b19bc7fc51bb8be212dc23851b9848e176a8dbcfb302f91f7e12384430fbd46d62cb806707ee0f4a8d9c1ef038d46c62b3864d0b1546be2b3864d0b19443e88783c68fd70b0426e87eaa3531f548d450e18a7e43828d6cfe10c9546ae31986c0a35305dc06751a78f7a46963d884a68dc31b1c16084dd0dc1468e37186d2a00b0424159900503254686283846904160bba8cfc1070292114c07a519d88f211dc6ab519b89ce051a8ccc1250341465e26685350a9d411e074904701d5465612980eca327017436e5191890e0bba8c7c0330db93f060308fc0a31b138c2738468a3170c3c13e5189862e0924109518787a611141ea51858b2a17b434b8684a30700641c651819faa138c090835b028545fe36b87050eae04148bec15504c10f263c983c8a2f7085c4714f75800a000c7ba517988ee45de1c391758efe45ce7818f0e87833c3c1e08388a2e31664824516f888a17cc817910108dd45b6240838e9e1f11dc22d4ed986ee3b62530c7050e810dc622d8f0f0cd50a6e19182e3053606421b6c5690b1d0d9e11480ba86bf0db41b3837106be29842be8a7ea2d711dc881516989360a547d5516783ba012a8b2c68b08fe09dc302516384de09828b0c64d0c2d1c8e7ca8722a2bf07742c8515d8e2a3e8a8adc53f066206428acc3050d21434e0be90d30195455e2b3864d0b2144ae224912aa2ab155c2ad830f0626170a01cc039070d454e00d820f0395086e034819501de42e210bc21706ca086a7bdc02d08223dec36a5151848e110c2ee514f86f20dec8a6c4470849452e1a086c0936b14f429d88ab068a26d28a4c0a5065a064a8a3c43d0a421ef28a2c2c10c8d083627f845a8417137c1d24207841a081c1764205840a082c176514388b23c2e7858386a2830cfc31c86c08d9b0c4c366513f80d6108c0d7513d8b323cd289dc49b08b144e623f8387020644de3848782a26b15dc0e4512da25a44d420984151c8144d672984111c8d44ce1a281a2a2630cfc35f512f8bf632a2896cc211832103c60d4fb18aea3ec2895c24d016e03a2894c67f0d79449e1a186c0a24b) (ReplayFast.packedGroup 6 0x2bb40998a450e0e1c3c36c80ff0296044c14a8d82948b15ac5228d3095f3059c2b3802d1be637b407980f10ad633d46458d311d1229163ac92011b0500b60168af901e229142b38395191237942b5819d1a5e2f84575402d805a2be40798a450ace3794679847f00ba3a2481e86d70e860f5c382856b23d234ba57cc1671bbe29162b58567072a3fb4522819d07ae44e407980f115f241f46338ad304e62f4a83ec27120fa11fc1c487831dd21c243ad81051de60544000918f004e2b7283ecacf17a6316257ccd3b000a002464b8af904de42a27f6d1391fda03cc83e80f3005a002466c805d1d1211fc1398759207a09841eb82dd21fe34fa83ec02d20fa45fe2c18ce8a2ef159467e4feda272159c69d80f101e6159c6808c971b1e09bc7f6513982ce44562c18d88a17f14343424fed852a3a247f650a980620ea409991150ef61e0c37487090dbe011407f81c3018605d40fb8096a0fb017474486d70e861c1423f903d200f0f5c8f44f85a07a1b5c3a183d70e0a47a2780c50d07a93a2601690a888d3159c2b28e8882cf15540b3857707ea42fc229800523ae0e548e4846882cf160c0b38d829dcf159c7454d5da00e1d5258ec0d1012d059e2b585551aba00240d78395163a028c90d81669abb0e546ae8b1c943b15ec63a80ef143a3392764c131022d35766ae802d0b0611dc5fe86dd00ba36a663d80ef19d135761eb909698d731ac66d4d578262040a58ec567187a29140ce926107960fdc1eb85830af62c746ce8e1d070a1dfc3e487830eb638942ab855504e23bcc83482d70d121a2c3428e28963b15ec1d4839b163e2c744f78b0498d703bc6344c3d8af634e2619cc7501de338a522c56708d20674522857b0ad237c2617c47f1af52f8e23f8d4c948b15ec2c18555100e15945228ae70af6160c5f18c8501e2371a5f3d07d1cb52f8e2bd858317c637441388bd297c7399c5f0c27717a704cc89c4a45801235cc6bd8d4b1aee43fc23282831afe1a7c139847f17cd11a62b38468944f160c511c57b1b5111a60ce8469143e11a42bd85690aaa49a47454a1f8af615a46aa44698aaa201c27684690af6155440384ed143e0ea48bc4a1fa4d22c7a4f7c47523f911a62bd8d7b15ae11d41d4917683671e947808f4102ae04620b3c0050012059c5ea419d800a15540ce80f301de11a40688f8502ce0f5c93e8131036648d4271804f03ba27bc50f8d5d1d4249b47394a1f9446287c73b8e49144b11dc1378f809447357c2be8d2293df123c4f79265144615ec7644a23a4da42bc71a8da7195e1d043ab920093df0a0c4f78a1f144611dc9334a23944632cc71d849b04de2892511cfa71f02126c1378ca8943f09dc23c927893df467414189ef18ee425c6ab49ef93de35046358273093628924f7cfa70712126c3c18c690e12275e139810282cf0014004880702ce0262234c19d01e6155492f8469187a30dc9348a3b07ea3092234c19d01e603bc2b484671476305c6178bc309363eac14a8bf0833b1554234819d17c630f451d8c2507ea4a149348c3688d3155c0688fdb24fe03d493e81b308d2463491a446987963b9a0cec5692506119c078819c88cf28ec614419da5062f84917828301ea28ec60b8bc300622f4c5228c2f0aae15542b28c2b033a11cc4eb89ef08d2119c2bf8c3093df30ac6178507079630cc34f868b143e0e6451149d78012201c87f84ed18660b7492082610ff71d6c3fd419d97a62f0c0029287033a118424884e7033e01444e681dd218906764eb8a27033a45fc0ac89eea50f30ac617850708ca30cc34f8be78d1628a25f0c55517ce28ec5f0928587ea201c2329182a507114c07a927f147615a422980f524fe3012940c6dd22fe1eb422d527f81a23f6c93e81b3027a48d293ec005009949ee27e806107ba3fd47eb4fbf9f7e42ba93cc10314c242ba93bc477070d49c6068800524e144e61d49138a4eb13f403087a8a4e713f403084790f510f2603084fd241e0f22938d0d723bf477c027526f8af6126c63a526d84ee11fc0819137a26e0e22935c24d05d93b9e0048ee6a4d311e440384ed08b61e8c381873b23d30014004827723d13df67be91caa4cf15ec74552658af635ca773c0d11dce02f4931c3410341498623b80090aaa47b27facff50ef9497e51d856917c1497626f848aa4b7060c04b525980c22f4292bcf0520ad4956033923505de10740d752538b0215f4629525187ba40aa927c0df0851493612a825b0135492e28983d49fcf025c7f3809ea4930014028523986220c3c91c836506220c3c0758096a48f00c436c5245860e09fa921c3dd212d3c2e89d83a91e154906345866a9dff3bfc22c4f619ec2027a864c0df01353f1e7e390c8a47f0ea4814523d8f260e641e2523b868618f291cc09f089a025a91bc33305d948d61f882ee97ab026487d809a88cf119c2568bd497b30c2c0c149d79432289c0ad89d697af1afc31e4bd580ce285e8c382ee93e3097c086810293db154424849d5942e27b408589d493b32f5c5ec840f17a927364e689f1021227624e6c111021a2732919c099062a026a4ebc19f13dd05060a089d6a4630d040d2522f84ee09bc611522d8f060e22862c1c1218a1d02915c3430d7d48a637387f29e571a9c7958682a447137c248421184220824176521b889210aa843c77d073e))) (q (q (ReplayFast.packedGroup 6 0x31c666f80ef18e101d62b48075144d3b9e64b80f11c2d35de2bd8ee69abb35741314d718ad6159c63b4be38ad62f8a672c56b0ace33926b5c1a9035603fa689d1cb19c33e8409c4c5d8af635da617ce1301e2324a3f1ce1301e633f203ac565143e317403a8d13185e11fc67087e30ad635c40788c728fc701841398031241e491c00087e30eb21c0c302860304be0984082810305320b748e58f830f7533862b58d7101e63382617c56b185d344e50f8c5d00ea30cc23f8e1301e603c48bb8c9300c200c4000903d248e1c0c39d83d723d249820a8c10502a2098262ec565143e01d462e8d13192603bc8bb92730066362a689d1691b1531d68a1927298bb01d4619c5671c3d30be2b38d7897ff15947044bab8ace34ea510c06109fa3c841ccc475219501d61cc8a1f07ba01845108bab00ea11fc843905080eb01d40788d12975711dc8a14b5187ca2be689b8ef8943f00b42c18d868f931bc43a143998ad61f241cc8a1f19b1288681486dd2479287e1bf859b005a101c07980ef143e0f7457c85f7091e28845a8901108fe2d3e02d903c944317dc141847904e6288257cc0f318ba00b407980ef143e0f747d38567093631da50fcb4f1ace31bc1f2909687331f248bf837f0b3600b420380f3073217dc138848f0506287c1ee847f1441287e1bf85f7091e09c42cd802d080e11fc51083e516dd0e6650f83dd01de03cc1cc805b15f22eaa50fc02d07091f2650f87c90af6338a3e4ca1f00de00b407980ef17fe11fc1398c2f20a21e0c3bf87090f92040c08286050c0615fc29583051efa05f2617cd6718de45a46924bff81de03cc50f802d18ba2f8c1ee926f1f4d2f8e2b38d6a943f45fc50f827117c61d0c3ac87e10382070c779825f047a07fc18f82b108fe459417186030ec2160c3638a5b0ed52f8e079878117fe416c01685831b79287e016838507ba03bc07985671c2e425c64b439981de00b403a8073070b159c70640758062497a039c6dd0f061e4c1ee83c507320e12016c56b143e01d4016807300b22d22039c07301e601d466c4a1f8ad62f8c03a8a1e97c715ac617807301e201d40168b4b18d200c42b285671a922f8c6194c2f8ad601cc0788075185e00c42bd8c74985f1594039921b00021c0c0798075185e33842b38d7908fe42a2617d21b0dba1e0c03a83e50712159c2bd8c2ea02300c464840738ad601d4039926498bb159c2b58d7488d34044042439d8ace39721c1c5650ace398a03ac075210203c4644908101e211a403a927f18ba0e0c2b48c8a870709c423f913904020f941ce838298bb49fc84080f101e611a403a928304e2317402c8ee1040244e262ec56918b94a0e9418c58a4ff4204078807524bf159c64b508180e642046ef51c9994603bc685508188d206e4039802d210217dc138925f0aca15a47098217091e0a0c100847f140142060398d138ace385a59ccb8101e22ce2234c075005a11a40788b3688d301cc016857b175101d6039803100ea11a48e485691c6a03cc68380590aca159c0008e371c761cec3f74469a10203cc03a8031005a47242349261248e01642b48cf488d309bc2b4846904023b8402c85671a25472603a91c8a10301d4840525f8ad237b2840c57b00e615a474140758062420490d925f00ea4a0c3a1927f01e61fbc2b28d0ca4ff01cc03a874324fd01d638387810db209dc03a528388fe3b3a93fc7ef24cf159472c525fa4364204016925f24c3159483e525f84e21c1c3c0924700eb11fc082807507112d165a280f31701486e016858316b141f61388759240241f2840d21b0062497c03985671cba03cc2b28d0f1cc601640bb83e50402420292fc5670aca486c018925f04de340402c8ee10402387a92fc07301e6385a5d5c5671755486e016856716ed28762b38e3a80e715a40398453143a15ec71c51fd84ee398a039c45300e546fe23a913a80e728740394ecf80b209dc8df4c3387ca40f25fecd0d01de32925e7cc8901de33ca5dac3e500b240f20a9c0590db901ce2bd8ecf02a6159c23b8bfd0e121b7c5da921b22861b7402c874b04ee3dc40398104976b3b3c0a9856b0ace11dc5fe86df0af60f9440583a1207a01643a58c330fdf08047b8474b992e03bc68741538afe15ec2c1802d23fa11dc5da8bfd179e09dc38486df0fc2041408186050c06070c0e0852b060a472c160823d0fd21fbc78a874f0e9605f410181e723fe009c1d4800102a645e2767c57b093600c492f85671f4e0f9490d8477179e44ec3a187ad0dba01dc7b88ecea4bf15ec2c1802d23fa159423b913b0f462ed48ff8b62a4831c0c3a9514387420e748a151dd84ae4772854c2731df128762bd90a90ad615a46aa90a90af600b42b3921b23fa0f942b4848f1439486e2b28d778ad635da50ec56b0ad24674141880b0926126c1d0903d00b228728fec56b16a9472601685690af62e4a77acef504c1463623c913aa27315946494ecf8aca3b3a3edc1e70e9a1f6a5dac567176943fe02c86d8a15300b42c1857b0aca15a4698827120fa2ffc513507d8e86070c7f6cd8b1d1308045ac4d318ace38925ffc475179d2f863c18bd397fe3c3a57cc5831f4e126c63d4a4580ae1b620a5c47717f900b62b4802d029637620b3c5651c6d052e57c802d0ace059c1ca8df31bda03cc078856b19ea322c0ce803104e6) (ReplayFast.packedGroup 6 0x3f6e2be8d389f3f0a547f74f858afa38726b9c57d1ae5329614a904e8e8b11fc139874520a12eae0ba8fe495f315ac0b38d1c8f0f19243c383b694770ff417747ef84ee11fc57c47e38db23e123c8c1332392409a0b3c1b9194a059c3c881490fc628ec82d802f04ee11fc5d58ecf00c23e7c62e8b7f1fb61fbc5804fdb81a240741eb8fdaa0b7059c6c04af987be2be280ec47f04ee00149368f810262459a7cfc5f720392eae23f8ecf17552ffe9028c5d18052eae23f8277000a1b64000903d0e861c0c1eb90af020647a40ee813102662eaa51dc79102ce3294014805d1476000438186d90e86001413b847f1d9e42bc81e810303ba078c1eb813123d22eae0288aa0947700a43c8805d00021c0c36c874302ce3294002827708fe42bc08181dd026204cc0288ade8fdf078c09992788fc7059c89b479182ce1e440798cf28f231fbc6ef8167994a17dc0dc81670f221f8c51d802f24021d6436c805d00b201848658c5d17fd28ee0b385651b151f8e3f781670aca1f8a3c8c02d033b15946fe4167994a09c42fb81b9000a067491e8167005e0a549008f9f0eb21d4c10087810db21cec86581c118ba07740f1879100c22dbc7f88af08f231fbc3c880f319f20f745d54791a0b6381a0b3cca5247a06740dc85f7248603cc674816700b201848658c5d1b0d059e674923d033a0dfc2cd8107248e49441ee902b0f22008c83e8add02ce28ea928c19d247a361c923cc5d17d9490e3f78d88a47b1fbc014923d24021d6436c857d00ba38540798cfea47b067401487ef247a017436c8759203236245f78d90a47b36240798ce8a43704cc0814a3b84e217dc0dc847f16a228ec591419d84e217dc0dc87ef005a48f490d802f052a48047cf87590ea6080436c873b1bf62db40e080f303c633dc5778061033a37e291ec7ef005a00a491e86d924361d64900523d80ba33dc0798dfaa43700b46c2520580c23772652cd3119493bce7798384986715946194d318afa34c28f0c0611c19472638281029cb715f472d51bf80c249428bfc42105dd45de2719270a2d314348da47ef8aca1fba1e0c7811e0a0f02867d1e1009d3fd61ae82149f8f3fd41c447ef8ad61fba69bc4fd0f5a1e4c3f284931f8d1fbe8b484771f821fbc6f0875b1a6e09bc8678d8aa2d300b43f78dfca2cb1b747e0514388ee3f0289cc50d07a534062be8d8a98e3016459647ef8ad61fba5d5c5671a0249b4857813102660774567d249159d1fbe3f783dd1fae1e0c36f8bab1a5e31c4857926d03ba04c4099924915d53f3e6b4857d1a491fbe5d587ef1bb939ae7e783c288d308042344da39b4615f4735427980be09e2234c05908d11fbe2b587eea19728ec592446987ca05dc23483889de731742b38c109db71eb481e83d707a60e942768eda8fdf11dc5d590cb0bee44dc62e8fc10dbe1fbc36f8709005242a46f185791a5e29ac5b48de71de647a289bc02d1bb5432e5d58c708fdf2f7c3f7901c9847159c61150a987ca015c81e50978afa2e7a843c47717a61f848b250818ace39220b3c16724e1407651d8b26a0233664803c57d1ca539662be8e46975739641ee847713e209bc139856b17553df638f816093e33e9c1c487830e121d6c4f84e598ad6396279fd23507a5345e0c58f3e99db345c2be8cec9cb33df413990071f421d6412f8299052a347423a89ef09263962803c02d1a6611d401691ff0ea648046c24f7d8ad63df2800c57d1b1d3f063d690569efb3df41c24fa188ee495a7becbab08ee15541378bd30eb2097c14a8ca49de731d491a4eeb8afa357a671c57d19c5396613885570eb21f84900825f0c060a1c321863f1b212f4e00487811e0a2f4a6bbc14901e935360149192882f400420b4d0d85ba381266dc15908b932962b38d8e993b159c7004c7589620e9262ec423074500b62b5802c82cf15442008fda80eb018427e8eea80e70184902402d805a01cc2b28c5c805b01cc0b3802d00ea15941cf4c6b993a03c471a439f994a03c472c402d80e6059c03a802d18ea336c635856f073e38ca63ac56500ea32940778d0d070601d40168e5108ee31d20b3c07302ce1594635c0750ad238da0b3c16718d600c403980750706159423f8e5901e634340308ecf0dae000481e8b830e0a1cec8034cdf8a221a1a66dccdb0ae615bc7314cdb9c6e15b471d416780e631ac03a83830ad2059c23a8d77237e0f5c1ef87a30e061cec8f48b6898d700b403a80730aca3942510c47908b501ce0398075005a351466d8c6b18d203c45108d4699b700b403980751a8a00c466f8d4701e6336c03085670ad235346a08d0787ba11fc81e4cdf805a01cc03a8d45093615a480e8d409443159c2b48d4d1a82287e1ee8a2080e715a40394a1d995203c472e43a1866e0682039c075005a01cc50f8e33143a0e7e5a28c9d01e238d493983a1073e3f0250ec07500e6287c50e4b45993a03bc6834a1f968a287c1ee8ef3144201d466f8c889e43472407980f118b53bce03a8bce99bf03c46ef4b4580ea31c2039c0751bb2287c5a2803100c201ca5a2ccdf143e0f746bb859b006201d40168005001209dc23f9051207a1e0c02d87090dbe2d140828f7123d205d40fb8097089a10026bbc49b21bd337e6bb8a1f006201cc030807524860e7407985671a1d31c62b38de498ab31c407980f118a9)) (q (ReplayFast.packedGroup 6 0x76e386811882272b8c08983a3083a34e452c857903b634f2089cae30226308c5d583a30846450c2cd800517da017436e802120fe2b725d5d1430e120e8c211841d08ee166c00280091b1a15e46d4907f17da00a48548a5d15ba36445ac813318ea48d45d5810095c7308c0898d1b1b0e2b8c93d8da89ac3323c0778cf89a97127477f82aa95c72b8c6c64d1f80be2fb2631c47718c52b8e83683a308ee041c2cd8037000a36648a187090af2370c5e98ae30266040c1328273039237040f5864d2046162a68dcd1b184611dc69a817919b203bc6334d1b9846114c01b837f08ee346c1ee8fd70efa1dfc3bc8f031cd613ec405849d1a7a34fc2f78c751a5e27c4132827319e234ea68dc1131a49339e2f58cf099cb3f5c27d9174993b17ac3a34a7f99fe03bc64a48158b02389a3bdcf170326169e37388148227169c08947478c9a186a2d3c5810afa0e8c20e8e2714fe076e63a82ee8227044c0ed826901de09b62be8cfe84d315f464a41db984615f423b81791c15044e7ed8c23193a33941ee802f08ee3f5c13c877b0efa1e0c3bf8f410e8e1de43e1875b1e0639ac27d84ef09ee15f46f18477005e00dc002829519ce27c4131826504da09a40e481cb053607740fb811303b616b42d485a703560c84348823b210933c63268bfe99cb15f46728e5319cf0a548a1875b1fd533962be8e530b0215f41d1859b006e001414a91430eb6097c13281c90396094475f8ec1204646c2669c5811c1d32768cf8c22992317ac639c64d0c75318e13989f098ab15f46b44bd383de2f4c9244c23959e38545678c22986715e46e54c2f8c9a072c8ed8616984715f46c44bff8916186a5fec02f237d2f9e3a583a497a7439c2c84b81804a40aa567cacf17de389c2c08d8c96a30f749084af98af2379a567cbef0af215f46c8416184e6448a087c161021e098a545c5791b85298e35f863a94331a04400c3390d811f8e67d80ef19211d7e02f8c0a8e9745dc86b47458b324952389c1671cbd189e72b8bf91b41119e632829519e10e0e16e8d3e857b16648e04167829200e61d284bd096e03d201bc02d006e059c01c80ef19ed067601590a882cf00dc0b3802d0aaa0dfc0ce8c9f151603c47218477210217dc2b2856b091e39146a1817904ee47fc7208b510f46421c5e98b7d1e1e116472687e124d2430427684930c060fc493691f30c8604c427589e2833b00dc0168039033a03c401b802d070609bc233847716a232745b6874523fe37e43a987a3057a430412f8f0f02ba36140ec903c88cf00dc0168dfa873b15f474f4383806e00b42b58d32857b1554004826123ea3c1a0bdc2731ac105e627e806107ba3f1a01cc03702ce00b46464037806e00e40b381790aca2ff20bcc03902ce00dc79084770c4e159c90b874a806f00e401b805d17fd00de233839d08ee1d7c07881490c4e06e401c816706fe0e0c2fb8277159e0a0c24791431f42459438486df0fc204140818ef91ee241a4301817b02f20af401b823d09ba04e438987fd21ea1a4c50c865f0509119e1ce84770ebe189c01c855500123f0c2338c5d10021f8c13b91ff159e2d443d192251e1e07542768a631e7e2d6a3f1cc230056159c6cf446788ee189c01c8d990ace39548ff8acf03aa00021cec75f01e2189c0dc803906fe0e7493385f708fe09dc5a88b810fc6366c078802b004a119c57c8b02959f189c85786df228520062aa80090dba3b6a3f1c47f0fc51d7e0a480f508a600e40b38be70afa31f2313c56b0072352c2be8d1e82a312dc65540398072189c137815108ee450c38486df020604c43af80ef23b2077467481e3159d1d7e313826f02a2450c36f91d908ee1c24081813102ce077463d924903c62b020a8c03902a203bc0788cfa82a300e40b381510afa31640798c828c4f00e40b3880108ee450c7d0875b0fc230bc1398feb0c060a1c321875f18c603bc619862718a9318e2b2856b18e51d7e40091430eb630bc7f5827304c20c7c7d087e120d211dc38481050a560be401c868b0ebe0f7481682e300b61d94395817c8ebf318c4008fa10fc211dc61782730c06190c8a1875b1fd60a1c01c875f01de30cc62a4c6390023e843f08477185e09cc30191430eb6189c7f54c558ad6339a619c557097a18fa3afcc2f100209cc7d087e120d21a2c8a1875b1fd6098418f82d708ee180c384810305821a2422981670aae155407a8c330c4e15f43af91ca986732fc85f8cd2985f059c01c8ce501de35c2400c03902ce15ac62a415182a203bc0788d1a82a3318c0798cc4807315940a88167007205447e181670ace3b9a01cc745007230ba3a2c27308fe01841ee874520a23f1c3c1815522390546779905b186600e67d087e122861d6c384847702ce09cc834860302a247bc9408103020a098416084dd02aa1eec78788010f461c5477480390271416e77981670aca30ba779cef320b644dc2b590caa26f450c3ad86df0e1211dc13791d90386054494082611ad6040c12f823d006e0af40ff82db03a2297c3b750cba286347462e901d17b5416e82d816720fb36240788c7aa0b7059c2be8c9501e23852779c16720b6361c8a1875b08ee407477982731fd605440ec9280a0b7323c0788e06a09f1afc320501d8056464a57cc0d1074a047493e41519f42450c3ac870902a1059e57c81670ad6) (q (ReplayFast.packedGroup 6 0x2dda1c2c64d0ace17bc34b907d22c209941c282870c7e137c260438584be3da43ac81f70f022f9a131c7ad17c1083632685eb05ba13fc10691ef0f4e1eb413287f90eb645841318689050e486433440af870a38a41c2866d0aca159c2b580af1d363b146b78ebd201227ba057c5650ace15ac2aa85cf1c5a0e9423a8493015d173e7588d6508ea17442e743858cda159c0a484530ff6145c1428a2d08ea0e12516c2dd09fe114c1bf848f14591fee2b3856b19a6317423b91ef0ff62faa669c47723de334c0bd466d8cda38a433684771a2f0b7410687ad0eb6098c14a8d8c8ff70b7427f805d1a2d19b623b866c8cd717ac3a3907d04ca1a2413087fb0cd530061bd8f9c8cdb19b460085d11c2130063368e1108b21eb46a6866d0afa300462e8dba8cdb47bc13991ef04ca13fc16e83710d12458480045d1892638141d38fc10846353460a45cf9d6227bc75340af88b21e9c3fc9165070634fc27f866d1a66173c2e880af18ba2f728b2c4590f5a202c6a683d722ca305489f8e04a2cb3bcc700913f1821043e16e810ea2c317ac8b04f398d2e3ce2107c0050012083a89cc1c3226f1a240fb85c2a24717b453f51218b3244e2780c5991e010466386815b023106ce018849b036611726dacdb50af236e288ec76105c5441e0d491068f1f15ec3c7510783560402882c58318f5044e08990f58b0642027f5c4df0c7d318e2bd8e68892f11dc1398fab18c63fac24b87590ea61c1c3c087c1020a040c1c386030a5210e437050b7889642da865c1dd0b1d43063268cf10aa246c485fc591216f09642f44dd58af63752756c57d1d59421e2cb8fb6a10315ec6c6507f8afa37fa83ec5eb0c9a1852838d03920b636e2089c11320d337fc2be8d84a0b715f42c08eaaa043165c2f44fcf89fa38426d7ce970afa36ba089c45302253d8634b85ba8e1f00bc38786d8841f46d41fb820f1ec2454a3c6c78d08b1044e0a081131bc53f1e02f86d89dff09bc8a186df0eb63b4690191d88e1f12743874dc5858a0a9a66dc3450d811c3e3878f0519b534b616e8ca497cf44142e14bd3893a11d477f901896c3127414c86d71eee1c343ab811902b60aaa5a4c299093a3e4a569c5ed1e61286634b8a19230929fe34b861c93e315f476847e3804604cc08b414182823b6a3b4c5811b0d04765e983a503de04749244141828231d41af8fc6828305045b0474980723712385c70b04bd05063b48a7f02823f3c23b826f228627c438486df07ae04140e1807f0fc50f6e137825f0eb6450a0a0c4770ed2041c07a8149028209bc8a189f10e121b7c3ad83df07b6040c08291d90386097c130813502660bdc0be823d052a1c9c3a481e682831da4083902114fe34b402f805b02822f745a48be715a5050663a81409a5b11dc3b483a3074a102c249912108b242dc696414188ee1da41bf813320b6123c141814104e634ea6bcc2731af105060838035026605025f5c26f04e62faa53fc76914fe041c01b8bd315ba407e2be8af694ff34048108a7f0ed2407c099805b20b611dc83481030e12450a834c26504e6454c5bb505b98ea11dc01b837f0bd619346788c4b04ca124c0819057a20e1162816d24104bd408601b8af91a0300e4680501f88ee409c7819056964715f45914b198afa2c6280ec4fd203e01ca7ebc75b1f8134066808e1c994b00bc6524fd385ba388a79fc4fd1e7d3f1e7d083a29f4f11d47e04fa1883a0bba7bec3df20593cfe36e8f770f263f4a763c47520ad3716763857d1b893cb63d784a89de711d48f84cd384de11dc8f74bfd8afa3b1a3b4d1c50ed12be6008800f0bde3cb23b4c269238a31ea389c5971b15189e1d184fb081640820b3c42320e105460ee91d8822715f46c040398072044c5f781668073044c01c8e5b1b3500e63b48149022605441d191430846189c2be857900723682313cd9d203a30820b3caf91bc5054608990110e26044c3b483a516a2059c0a88bfd0c4e15e46ce4ca78b02379a389c71302264042389c7691f86044c6cd85810e2505460788ca70af20542545ccd3151636fa773cc7b05323642089cacf02253b6e6d488158afa20526d4cd8d1ac315e46c84d1b8b0215f47654c339866371a089c769029203d4083811319df3b5483e4113822644dc3b44b518f262d42642c57d1d6929fe6c38a6b8afa382a3b4c76901e62fbc53544678532119a535cd030af233fa3b4cb610ed229fc1d1914308ee32146f185791bce00dc36f87090846044c2cd8c0314d600a48548c7515c62da491a91e91bc932165e78a7fa2861d6c36f870908ee044c002800904de097c0e1810503ee08040ba8a7f13e20a541eb809f16b129fe53f857d1b511da63b48b619daa36223b4c76916c241b48084b6188ee044c13789f107ae0f941ee91430fc709bc00280090e121b7c3ad81050386097c0ba81f7052a027c5b047698ed21f8a3c7cc8501de33ba3b4cbcf022609bc23b839522861c2436f875b0206070c12f82611ac207fc18f83dd1a361e3c1718fa70a5a1d9431684d10ed212a26dec57d1b793b562be8e149cd7108c1d34cdb99b640520edc05d0052062c0ed86d69c8b15f47124d998afa3b526b8c57d1c4d346e27d878e97570174014818b1efa1b5a3c7c3dd0746102c1e1878f1e06402422e4ae38c9a46c42c882592045296630a831304f9) (ReplayFast.packedGroup 6 0x194c40583d7000e1564005855d0362360c5f081af1b0e0f741ef8d8b16b217842df858f08a2094c06f8f4e97c306dc68e800710160f5c2ac81b11b06190c6c78d8104e2111c2c781dd17ce070448a874107024852405c80b0ca62fac6c283a3088a111c5f04beb9b1e202c3298d81036e347413889ef17c211145f38915124224641cb891d0c66249c2e48d8c97cf06dc1414be19b0206dc68e8d8f04e215642ae891712fe09fc18783130b7e238c4c1859f1b15202e2ac880b1b0a162c4f7c00b0aba111c2258d8d035e25d42078d8690171564830858a8db742046c28559000e3d446c183a509262b3c6c486db1b1e3b6c2588be11b191b6e6c081b71a3a09c42ac855d08ea27bc7e0880b0db6362c36f83d722712f8e8408d8497c329742bd8edb1b0a46c41d18bd3888e0bba3fdc3f5036117d66f882231b05125e48388d70b3e242a1c2c2231bc507e623a82628007160c0fc907f00060a541c240038b2e156c2aa8003052a114c1bf857d1db6389488f8af72182099412f875908ee04cc3838102870b160424b41f98b02000c0db829506f6125c2fa40038b0615f469c80030b2e15f476d8dff1c3a0e943fd849313de3892001c1f9052a000c1c241f98b0607e25d5c32920091fee2b387fa8fbf1b243ef4b778d923c425b0c6c31ec50af61bd82bc96bf0dec89e4a858b32481a53bc56722c1299e2c1905a94cb159c83e4a3f8b32382a50fc05f24b11dbe21a91ce8ed301b4890474780da3c02387c0151fe119b60d691a88cd701b467441f983f23f6a2fac57d1db63edc71241f9852a07e4261c1e3073309bc86242ab859a09fa0fcc0af03f201540368ce9015e0dc467141f983f234747ed81f985560dec08980130bea0e641bd81130026157452e8bed1b1a07e45ac925518ea35820fcc029074a296c52f810708a6015c36e80010db23f0439d875908e611d46c784c304ca3b8412f81c103f207f414582930edd130e2af85590e8e186c32a84c287330dec0898399002519a62be8c0e8beb36141ccc55d052a0e1623b8a3f04c50dc613785ce8557317483441b386f23b720aec1b71f61056612883170431055e18482e882a71a5c340411980ba2fb2087c57f1b2102be05790810062126c14a810f036605740ac8d5c821f0a54018849b0dae3ddc08c8ca4815f054c057810f06e2055c2bc8d8c82af1274017870f16c21d64155815702ba3c9a1b8c107055236442b3802f06e2383c1c28061241e11cc2e78ca50f26099416e80751c5e448c7104371852a0de40a4810706e238bc2cc8fb518ba067c609818b11310dc614a84ff05ba3eb45d584931cd6304a16dc57d1dad0b6677181be82a70b6c16c847502a602bc7e183710ed20e146e1437188ea16641b8849d0532352c22c880b03b61e941eb8f41227e055c5f64385805e49d4707437194ee364216dc2d908ea02bc701849d1a9611643d28d851e82055e017901502ae2d8216cc0af05b238ac1b891e105b62d821b8c49d0532076c62e8c1085b700bc7e18dc085b302bc75785811b6d054e087837908a602bc2fa82d902a611d47e182db036e15ac2b18a8b015e165c1b883850af238a21c2ced70afa375a1b8c475015e13fc16e8d1706e2352c2be868b1b9d0b6e1c18d4b1a790b6605781531de62f4c7174153815e38ac24e82991f5a38b2087d071015f02bc7e18107015e043c0a982db004600bc326856705b2348c57081ef0b210b6e32685670bde484c93a849308e63d2c31f87470d720b0c15242d982a6043c0578107005e11dc2298179070a36ca0a9c0af1f86054a106c1b71e61054e05781531c0211d450f839924ea1e8c01780231dd2348c6d98ae1071207bc1ef857116bd054e27e806102a611d41cc827124ea1e8c78385cf00461cec3e082db05b2299453381c10386180c15f823d0edd054e6db802f08ee49d2087c10f1f8602ba087c0af09fa0184106815308ea0e6493a87a70f5a00bc38e875b021e36ea106c5670bd613f4030820d08e61d1c13285cf1b760b7433545cf805e3e7a106c20d24ea00bc6dd41539d6234b46db40af815e054c2e7866d0cd215ac5f18d25052a188424b46698bde114c5428e0d0cd2450a542c621150907260f7801703912a166c38a77852a125a3fdcae3074519b63fd85671c1a11d47eb866c947f1d6c516c26f04bd1fee2f7845318ea1fec7e0847308ea38343a382651b0e29dc017829504be1d6436c805d181245fc1d147fb8eb619a4706866da402361a334c75b18ea0dfc6c3829504be099467845cf815e054c6fc43858b2a0e122c9c57d1d2d054e83481530aca041c2c985cf0ace15ac62e866d08ea19a23fcc57d16a919a67e08d4d17b9164e2f785510962194431f863b23aa1ae42c945cfa0d2054c2b385ce8ba300bc5f645cf98ba173c23a8d311b1d164e15285e9058a164a0a9d0690b320dec79a8c750cd2174462e8c750bde054c239874720fa099434b85990ff22fb452e8d8b00ba00a492a8e891dc11fe62cc802f052a097c3ac86d921fe01745928a3f24a9054e7e08d4d0b322fb451f802f24aa054c59246698cd217460a4810718ba067c11581b71a7234742e88bdc8cdb34ac2be8d7a8cd305240838c5d033e173c23a822b1c4a363c60885d18316088c44a45cf9f821d6c6a685cf24022fb22e7c5991b1e2a14017925502a6))))) (q (q (q (ReplayFast.packedGroup 6 0x3cea816d00b02854056272846ca017138c273846ca00b095c0764bf597ea2fec2078bf2a00315ac8d94ff180ca019c28a4fd9867a04ac0cf4f478a761b0c12385c91e8d3f5e09581a09f6318fc35e4fad859a050a7cfc48b20621232380c4d9007e1c040664f8786f63e1a7cec3bd0a3614163b987b70a093e367c686488a9b0e5c1db4355872e106a1a6c54d06aa0d342a28f9b8b92177484d86b49f1b079c3a687f29f07214442980129f030c541094f6384a2084a793c33b24d53c6e12982129e2311542814f078aee071a44ec89b113a004a780c30b05d106d604681b4952f023c0c24a8f9f06192a52ec44f14b92a365478a8d08fe2a5a547c47708f22a3a77ac31104f929160158a449dcf0c54176825104a6012a771ca73150715ec53e4a6994d23b9c5418ee2839315ac0e44a8384e609bc5418a570aea0722771c2871dc629a2773ca69050e0994771d02d1ad53b76188818693ab0b1c4ea4ed7858e3e6a75ec32d03213ac6161923693ab138c7cd49cd939a2752753c0e303e2014a74dd17d08b53a2600f91349c030f2c28a4dc99b92369c23c8daa9b9311fc23b8dc89b9f0e8c2634d65834202ea6aec2f31a9b0adc3b54d31816a067a52ec25b01d1233619d824f05d91d4e2df85bb062e1a8a36dc4df142d05463a98a5d02a21b6c1d18be28db7111c8d841519b2205441d2900a82a323340a886db08be4972466ca5d0aa21b6c3a98007090a475c46683a3097e1d4c52e80070ab238040d848cd919a360436d8753090a36240a884ed08e6116c3d6875b04be0a1c3d18703020604c42af800f02563c6c6ae4a5d82a21b6c23988cd09da1d4c52d8a5f14ba36040db8d1d23220bbc6c18483041636246c2845b1e0e1e8c3d687030e763ba43ad8103020a070c0e0838704be0acc17b823d075247aa696cf370b1d345e225858a99e31564652c4470b152f4e4c1917b1433167c4bf48cd9b0206dc1378d1c8eaf016c1ef83c68c1f15ec6c2415182a2364c0db8d1d1b0209bc50c800b0aba373c1e98d870ea6001c2ac860f05ae41ac8c289171b160f740d88d828c1f183c3838759036e34748b18d808c1f06dc68e8d8104de286423981050eae3bd43a98a19036e34746c0826f02ea373c3078613038606dc68e80070ab2002c2ae81f7013e170c7f6460f82a2364c0db8d1d1b0209bc307800b0aba373c1e98d870ea6157c00385590c2e245c34b8d8b07c2345a3abc175119a003c00582d702aa34b20a8c1b71a3a36041378a1908e605443828757020a2f4c1304151836e34746c0860f0ab21d040a848cd943211cc3a98d81036e347413788cd1b2632946c184851b12116c78387a321a234c2652c8cd1b261d4c50c81b71a3a3604137891f0c26373c4be8473001615741e98d870ab20f746c585c303ee0c3c8c581c306b61d0c175870712a204145e9c1751a6123363a98a19036e34746c0826f123e1574003906b060e09f416682cb10be01444668add008225a250cc60f001615746e783d31b0e1d4c2af800f000e15641c9846f0c2a360c6c48a1907ba362c34b8d9309f6353250cc0071b9e15641c98d830abe003c2378d8908ee25da307c00b0aba373c1e98d870ea629746c081b71a3a157c00780070ab206c46c18e8909c228646c4846f194a182c30783dd04de362c48f85bb077a2f4c48c4a199d12124c50c8cf108b128663d18ee90db6002c2ae8dcf07a6361c74d84fb1b26359400385590362360c3a9855f08e6414450c8d8a9d3736040db8d1d000e373c2ac81b11b061d4c4be896907022674307826f123d3a263a983a51b0a15fc3268d909cd71644717c58b04b23d3a6e7cdcf1b51196632c84e9025604a4716c33d054d373e6e7875314ba0bbc700c44b2361373e8408c751b09370e8c389e29b83185c31f83111b6f0b0c13e4d6f85860b2430b4d658c9a1d4a6aecc7b1b0236441548ee7093a24ca6a6c4771339352e14282eb066e05ba698cd81001e002c16b82dd1a5b05c46744d25860e09f2678c4730db532963a98d81036e34742af800f000e15642378473090a360c13783891f021e0c0ee8709020604c40288add00822454405c60f0b21043e0878d848ea7202c0db8d1d1b1e36041388a5d0abe001c2ac8be7122a1d4c56e8ca5074a24746c283a91b063d442398d251b12126c24c8c7b1b2233c44f186410c760a1c3218fd899e315640038f51001e06dc27384e523a604ac2c58259058a07d2652cbe7101636040db8d1d1b1e09c452e80070ab22fac6c18ca508fe246a652ca5d101644023a9c80b14ba001c2ac8cf11b062fac2ac800719e2360c7a8847317ce202c0db8d1d1b1e36041388a5d001e0e9448e8d851a4a362424d8c7b194a0a1c12f87530e761f04301864302a305442c84d25a2da0bba678cbe7101606dc68e8d8f1b0209c452e800f000e33c448d8d25123a0bbc273884d00a207748628287021a329463d4d2597ce33c46c081b71a3a363c138891b09be3e3268bc1c323ce2d62678c47f1b1d338e2ac82cb059e1642669c91512320e5c48e4ca58256139c1774beba2023d424f7c20111c1202e405855117c2111c2f083a31b1636144f780070ab2002c2ae83d70362360c0d78bea97c3156481b480b800e1564005855d10160f5c5f0858b0362111c2f08d83035e362c5f5c3dd1b0d18068fd860097c3) (ReplayFast.packedGroup 6 0x14d41aa52bf8356137437251938c663ff26fec443232530066998dfd04022db21c8c4d308e600d41bf801907663d441c8802d18012e4627182ee8b83042c09c438d87ae168c1c085c1071a2e4295ec22318294aee1fa9092a00b1124802465b8c56240a164c2c90ab20b4c32d9296a54b4a7c95288169ba337441388d9ca0772b544884b09961240ec56652b991fe26442e58996a56f44b412e9242a56b157400583d5131e4a8c8964b0995d20a7458452af925e073447f528fa51e213a164c2c9255d2b5e17982ff12ad195e7cb819285932b5c16985590592194e227858e85930b5416782d32566195c16489110ca60dac1ad8229104e246400588f5017e07340548aaaa567001c02852a1909600ec4124ad785aa0b4c329836b06b608a4164929915ae054294cd299109d2b5e94781cd008223ea55ec9370d9e20a232bc657036e2b52329c657000e06dc16982cf05aa0dac1ad88bb2542194c55e88c700a208a436088b911aa1754565cad715962c1255ecabd05a64ac62ac9297963e0bba55ed2a1059e0b4c45d8657000e0b2416a84e100a22af258fc4470b1d2b2e1388b1e95872084003804b118e211c45e800f0016049c44880bd0212029c5544abd908e003c0db812b252e2af4561827115954a8616982d5108e4abc2ac858f1182113c95052af8cb60bba956c2972557327c24c8ca299ab32ac63c827119a94aa641092a7807a2302574c299052a2ba2952c03f10a9388e4718e2313054a8e49a891f04ba2542568c1b715a20a5c1378ada95a306dc1378ad0a54300f44104afd85ba2bf294fc03b008220b226bc4d709b6258a902c873240a246a81fc0070ab240fa94ec14d18b54a6e45c81bb11ad4a6645e804112554a5e45e810d11954a56472839711d14a4e9498933021222a2949c10b021a2262948c87b11060e5c43f4c8781f603dc4404c8386b608a2640cc81190e1264641528f908e073442545a7831e169c359528d8d9209143b5528b8a7214fc4d946478bfa0aec3235289836e09f2943c49b1d954a161d39190a4df49bc65d51918b06392a583c00f00160a1419a8b069a7b0e94259917095f72bec0db8d3d1bce09bc0a882a919320a5409989112322213a701c5831c054a0e163833f054d4a0626f84af211a068293fc933072e24aa93ec151001623fc0608223182549ee2c18150a4f3092c113508b801e04a4845812ea4e7160c65d526f8b06321a936cc8724d715f46685269887a149c06586930ffa1be2933c0fd01f6210a932c007001615741f881af24c3112404c5237a46e236292fc9c5134617f44924a598abe15640db8283059a296292cc00f000e002c4a8814f1139345e2ac8d16a4ab15641688e2ea4a309447a7524793260e5c4b64fd99fb2068a6bcc30d05d535266bc8d48a487256c2ea88f8a47f47941a284bb034147f60db91fca33b46746a9847f1ae948d6003800b036e085c1849234a47b166c10083e122f548de47380fd10dd48d604c8253042948666ca92178afa38e290ac57d1bc5484613b8de49bef37646fb82dd19e9483623f84791bd9481e23b8df29cab09bc72a4bb1800e15640058393013e2e4423f8bb0a40b03e442651ff836e09448ff5203836e47fe1848212970f0b44003800b013e026412880491e9d2a3e1378b868d2b0aec34a85fb151d16d618b81b70b6a47f612a8214a3f710ec2ef51f584de47f28f9c92501fa268a8f8c8f501fa24028f5c2490451479e1178904a393472466c4fcf9f9e386a7d9ccf909f633ea58ec00700162c72728cfb322b1352e007800b060e352a71bce3707be39428f0cb6b07ba2dba711c1b71286261c3318e2316f2080469f51db80fe2dca77ac1b71de9473e4ab89550bf2252a8e4cb43040233f28e0c07900f6238a8dfc5590b1d46ce2ac855d036e085c2dd8255042546a629784311f3937be70483df1bdd19964be89430cca388a8cfc1b70e21465644585a310f941d619b9074a327091c0665191859a04fa3e4c129025e139c3e45185832a04a2583c16f06160baa56cc31903052b565838ad504e62b62583c26f04ee2c1a8bfc445036145f60d8844517d545de28a8470a23f0df488f408786f200540db90010ad607bc08e8087009d45d626f84be9e4f017c208911092bf25744af856286bf0d7c7934beb86be2faa466c35f11991b6e1af86da9b870d7c6e14a1786be285a880c35f22013ac61af8eb09dcf0d7c7734a3b86be28ea7d0c35f1f4145c61af917e8e8b0d7c3a24a8586be2a128b7c35f246908461af8210a2db0d7c8c8420586be0812103c35f040d459e1af916ea2130d7c884436186be0d827afc35f1ebd1dde1af877693c70d7c4f1455386be154a177c35f05dd0bb61af82eca2cb0fcc2b7838aa21f13ec887516181224652783c01f1e0e15ac849913f8b6e163a7abc0151ead44f65f7848aa27304a43e4c2c7028d020e3e480828faf198c3eb513580323002891c413078944868048114a23f17cc7984f398ada3ce2800c017200119b626d866ca1ff04cc02150d18dba07e2792c59506ee3c927e6cfcd031943062f7863e8fdb016c3f6509b8826483283ec477207941c636091708e3f1b5c38f8f08a0d709bc77c49e187e62782834c1e31dc93e4e2498f92a0c30104081505b83ea163a16cc02505b1118e2318562a06f009c91f503185a2)) (q (ReplayFast.packedGroup 6 0x27ac2e485cb13fe27d405c822c88c7175c2a884630ea6155c2b7848908be298a231c55b0b2e1afc287845f0c750ec636485d7008e15442178313062e236418c89dd061a27e446d836306ca0d6430583910c420ec434f856508c616fc2cb86bf0a1e283422f8325140614dc2d88f170b9608a44fa45b193fa14a40d488130dca134487289ce88c70fbc2d884630a1d0ec61b180470aa20e44310860b085e0c6418b831313ba06a446c830d13f2197c33986790cee28347fc8325091227ec229845f1406133429b86b3101e204c3d886e5094614a41cb89fd088a27fa023c313062e0c644ee83b10a4a28040238a090b8313941774047862e0c3418989f90b822834192831913ba0ec42928a012202280c29489fd0a96150446c88db05e20d941ac80470c4627ac17784e7139e19bc50386050cbe42ec8e5466f9406188c4fc83250fd6091c11d89cb13ea02cc11646058b661a7c304916d204210022e0c31706260c644ee83b10a3e28141ac86048b5f0d6418b83130632277428f860514090ec618b831307620c644ee85af0aca0bbc2e0858a8b5f0c5c189831913ba16bc50482ef0b8313a44f945af862e0c4c4fd83b1140e10fc2e0831913ba06a446c830d13f20bc41ac84d90b5e283496a86bf0d82281433786710c4205541778ff90dc21024037817d0e4e3c543e28773239614b44e784e314051b864fc8a0502aa0d6435f865f0d8213640d482f106ca27f48d489ff0dc24b4487c8c7508491b86502852d0a66280c4f584b50962069487c84248b5f0bbc18b83130dc20c344fc832513f613641d88a07087e170418c89dd03524b5c2d78a02a5af14dc31186e510261fc435986450cbe17dc34f46e1862e0c4c4fd83b1140e10fc88082ef1406139c29b86230dc2273a96ac6730d7a46c434f43b1862e0c4c1d8860714191aae0908f3a8c0f0d941ac86bf0d3617a21d8c31706260d941d892d313f90ec6177831706260c644ee92d7076116162b4838a87634b6418c8317062627740d485c113f6161450484d908721dc440482ef061a27e419283b125aa3c5a1d8c31706260c644ee81a90b8227ec26c84390f7a1e1435586e10c0e273c50184e714020e041cd83b0a5b30c6418b831313ba06a42e089fb0b0a282426c84390ee22024177830d13f20c9435992d58c464b52303c31706260c6430389dca5af14dc96aca030c0f44042d7c4e313a116161b28585062e0c4c46c88db0c0e158c2d785e894a7195417746078c0e294c961c65105dd294e18b8313063227741b1865d258627ce27289d08b830c4c18b88d911b60d6436486c30d8e281c5068a0905de161432886bd0cde19c42b14587806a00f40a389ce827f052409f454786460642044c6bf1419011e18b8313026a011c4ff830d13f20c8c18c89dd029a1b1c0d488d911b60bc41b285470a4a14a428f8a0113fa28141e5910105de280c27389cf13f6042c160818f0e663e5438a876b0b8200d401e8041139627cc07680eb0116022405b801313ea119411d850f140e19e433b85870ac504d618b830d062627e4191831913ba05341ac81350a52147c4fe8a05089a112c22289cb140e27fc05381910e6a17148a885c9141a181633986be826b10bc18b830d06260c644ee86c703521a2409a8f9509aa1dc209ac42f0d8e06a409a8f150ee6135626c89fa826b27e4191814d0322063c014842f09aa11cc36382f102fa015c06386d9139e1f8426e8135257e1fc4302864a89ab1b1c0d48a0109aa153c37380c713a1011e0238313062e294c501831913ba149417784df1401011e189831714a6280c18689f906460c644ee814d0d8e06a41b192d51402274426a8f3b018e041c02392c913954b56189831714a6440450152d38b6617a2529c317061a0c4c4fc8323063227740a686c703520d8c1b28a530dce4b4c8cb89faa5a70d941b18313062e0c644ee830d13f205341918a530e661ec426783590a4a147c5008a0505de139c4e789fb02160e5c25486210c46283433986bc94a7133c36381a90322063c05180a7020e042c4e589cf01d600d44fd8433072e0edc30f87bf0a4a419450043918c16197209fc14d034627aa023c2f10e623c540be806f0e661e143738f95062e0c4c07e88db08e6274418c923706c60d9409f8143028e011c4fd84d325a6153c3648a07089e29747c58a530b660e4420452d3862e0c4c2178439087e27f450385b3201a102209fc55109d2138c0768a0913f6280c02486c713e6465c15f89ff0ed644ac11b89f4818f27e4191814d034e0d8c1788365031e064408380a3028604fc8738f3b0aa213245048a0313f61b1c08889f7018e272c02480e913e601bc15f817d0e4e1cac3e283570c9208dc310862313ea449c50640c78d8e27e4191814d034e0bc4052844113ea1dcc78a817d018e1dd415f87d113e54b4621c87731e2a05f4037807b01d2272a529c0fd13fa1cc47ca8f1502fa01bc076918313f610e41c084d314a61dc24e8c9d1139e03e450049d181fa03dc4e852cf814a08e406652cd82120acc09c464789aa191a964c1a7086e029c96452cb88aa14b48d352c98a7a1bf2963c14d0a7242d216ac2d509d205123e5d1470f0a1f2a962c3370349434e08f81a09eeb3dd47c5434b86960d248695161889a4582961c4e905aa1972960c62b0d65176e21d85da86ab) (q (ReplayFast.packedGroup 6 0x1d8c17049f79b92078c8ce49f5847a0bec1ab49f3866a44224f5c6bf0d8210ac21484b10e8927761838eb08e4b10f439249d18d8a10c485e49cf888a0bba4e5c56911b700641d2900d0746137c8bf82ee8fb7159c57147b789ca3faa3cdc5991eb91dee12f924124350ffe1ff8fc88e5b0d641b282268e2b15dc77d8265243611cc76c46fb8be211b425682ee8dc305cc0b7830b030d1b6e1bb80130ab2082c7a846b584963d640fa46ab85860a9c1ac827e8cf301448328ed88cef095c07242a185920a8431f466f82de4b140b8465786ca0dac13f46318db611ba317c3450341182629b92c08c0b047c0d2421984b20b14176420d843208341094549814a0cb42a08549216116c622092ce86ab10cc1aa45af816a478a2c3cf7f007e1f6a2adc53f015a17543bd455785a207d2299c76f015a0cb432b4435886a41ba20dc4350b9a1dbc777841a89ab14c4195862509471acc801864888cb14ac182817c88c70e8c9128fa088770d0c35e44178b7646242df43cfa2b63e5c8a8436d852e3fba169c5690b160db416983b39ffa0e921d8c33322110d4e18682ec827f45447dd8dfc826f1bec37187150f7e0d4c09c413585a60bb208dc6c30b9610ec7b240c7835214ac85087ba81130c6454b4047862e0c4c18c836313ba06a4023842f0aa202245008525026e031c4e5844f0892113450389fb13fe27f4364838113a2050c0a3813f006a1efc30f83b8818f02240238313062e0c6418680c306b20bc41b189f913ba04dc50085250aa210bc0d489d10286051c01a80c7140e111c22589fb230627fc4fe809d070204fc03d8a37026a153a063c9d106c615440a380350286041c1ac82f113f204dc5008525085e06a4364811b00f627f422289fb13fe04fc3b887bf1f2a1ebc30f80c713d604845018397076611dc252413f8a6a14f4501812113d5046e12386c91402149421781a911b604d4067854f0df23c540be8149029a055409f89eb140a048408d8a0308d614d420f89fe826f280426989fa8113011c18b831306c60224503844b13f604dc26c84db1412273c116c60b21c904de18c8317062627740238089140e112c4fe8529089e272c03d844713fe02744fd8551085e06a418689f906c60bc41ac8587026a1e6c09b878906fe0ecc78c83e7072e28142068a030a9e117c51880191f3d04de1ac82f106260c5c18689f906322774023842f0112281c22789cb089627f403d852906c615444fd8587026a111c4ff81a913da122c3058a090d8e153c8cb852f1406117c50241358e5a1f540be80c9014604fa044c0470aa210bc18c8317062627740d483630d920224502851f026a113422289cb13f627fc2978137140613341cb87bd0f0a161c1db4137862e0c4c0448a05008e04d422289ff0a5e27ec22689cb061a27e418c89dd02aa147c3648551085e06a41ac81371412136437287710fb21ed48a885c9141a1afc32f8699076104de18b830d062627e418c89dd011228140238135088a27fc297844d1396147c3648551085e06a41b182f106b2182c1c891ab091a18843188a0d08c212ec19285c9205a3d1c7b28137139d04d618b830d062627e418c89dd011228140aa851f008e10bc178835913fa04d4296852f0a66280c4ff89eb0892272c4fd807b048e05f486a872901461b8c7ea80cf007a273a09ac317062627f418689f9063227740448a0502aa147c3648047085e06a417883cf141204d44f5822d139601ec20b817d1e92280a116c35906260c5c18689f90632277402386c9011228141168a0d02aa06a422489fb13fe13648d4865f0d7d105e36481a900f605f486a8f1501461dcc8c084dd139d0f3e18b8313045a283404480470aa20d8c1ac860b072246ac3178551091a124423883cd8ad200140d8422d862e0c3418989f9063227740448a0502aa147c023855106c60c943338531045a282430583910c421acc40687b70763140c229848c845b14c418b830d062627e433383250632277428f86c9008e10bc0d48363026a27ac11688130dca4afc26789cf0d56280a116c6b30d6a188c31285c90b96280c4fb89ff13ea02e48854089808e154418c83170626277418689f907622824044865f0d361a643398a0d064a08b44fe852908c6280c22f848c845b10bc2268445139627fc123853b1f35022618b831307622824023842f06b208b42268445139627ec4ff824709b2022434f859b07de177c28787d308a6117c3d78a03072e14d425186210c461af45064089862e0c4c023822d089a0ec450486c90aa20c3418c836305e20d941ac869d079a143c28a8465090a117c20380891fe23d3400a816d028e273c2d7866f14190f3618b8313045a236446d83cd0c1108b618b83130762282418c89dd06b227f4294822d0112117c28786bf141a13541dd845f06320c5c18989dd13fa14a436480470aa210bc0d483cf097e0e5420e89ff0a76172420b43cf862e0c3418989f9064a0c644ee89fd0a521b24023842f035218842ab83cf13fe14ec7b34557862e0c4c46d88d90c11022634e8317062628241ac8a030112118e26786c9008e10bc18c8317062627740d4830d13f20c9496b422d86320c5c18989dd13fa14a41d88a090d92175c023842f03520c344fc836506b21a7c23186bd141a0c942b285bf0b2e143c22f8a03099e188c29b81351eca) (ReplayFast.packedGroup 6 0x12244f2894f10a60bdc4af4853800e259c4ac891b124a21cc48a885311b1259e24b895d0b9623b24aec5a10b4627024acc1b723ea35224a7c9a7111e03f449349418abe19042ae868306663d2c164894105492526224804e928b4ae485285d50b9a270a42bc98b1146215c4cb4941a1ee003c09482c90c9a439242bc4cd16c11f7e2ae8f4b0592157c34186410666003c15281290fbe43dc42b90e4921b313c59983e5185922ae2248961113e25cc2ad88fa914b06dc92247df8ab215747a582c90abe1a0c3208333001e0a9409484e9000e1f7c1c9848d10af157c63947df8abe31cc7a5855d0abe1a0c320833305920a94340830910ae15642e1800f025213a424488a511560c2c2c784e90592445c3ef48ab8592156417688ab0b1d215e2af8c7310ad230e44988b321e621aa42bc0070ab206c42ae8f4b0592157c34186410666003c152812909d212447a5800f0abe1904164855d0d060ccc152812909d2001c2ac81b10d020c242e186210cbe11b4452858f196622ac1ba8f4f13ca01246f8885712fe10fc17b48578702215c4d3832f120122ae0f890ea914b22342f382ee911b002c2ae8777204606bc288488589a613344cc430982ae0c240b491b3042248d243cc5270a52222a17bc97711420bdc4c34867a4b205540a688ac90af10e41c089991066229c4cf89a7099a06b429c8e5113ce20441f185c52371214e03f838c90731b2436389be8fbf25744708963105a227c43d896512d6149429c84cb0b421f7a41ac343066a1a0a40ec53d0a65206619b816b03451c96193832b1421003634b856d0bda18540068a710e4a3e823ffc1cd0b9a2fea392c30f059e1ffa20dc39708351a3619982a68cdb0d14060436195562b9c20a8ae085ef134c5b042078312124c9498111109d07a644788710ab621fa0a9c551080500365388fa10bda1a5c2b68615059e462c5388fa1061e17b42b686970c2a0b3c529825505da0c742c485b70caa2994006820706fa00441bc85950b3617dc32f81b90ae206140a986832096453c1b084bf19b603040978a5d21ce20e442b81e910a625644a4894110f2251426d86c50862031a0f4c1e9106a206407c881c83d327940f486c5134a223407c886683d306b40f487fd0d1a25c4486888d130a219c266823905ee19b439241e983d21dcc17c897090af26d429c88a483d31dcc46181e910ad1dce0d684cd0ee520e64f288ab12f626c44cd898d1072259c4a78885034e14f40a684d313a1054e7d08a530d2e081c538830f0bda15b430a82cf04aa0bb41be837b067214440a94a538ada163c7d086970b2a15b42dd85ed0c2a19545388a3b1e6d081e1bb837b14e23e8418785ed0ada1a5c30a82cf0b2a294c2dd8d2d1fe2408410390031fd540861878553038a400a1b0c34306c1081e008800d040e15c40c38339068a05b2801c011001a0d7419c8345042602540b64ff186ee0dec2ca86970bda1a0c1738feb8422100a696c6970b2a15b42f6861514e23e8452985bb07fa34b2529c5e114a53e3e1278f8e9f4f13841774fa19e7216542b686970b7a112c2f68a530c293e6e24e829d12653e5e29a84330d8a031a3ffc7ff04f9169653285a523613dc600a81b29e0f09cc5474d758c6a44926a3c67123791eae0028beb074917c67828ec686df17c423840918f5644dc1b78f7080a73f248069001039207bc0488053198f0b34832420f80ce006c0db820f0025018e03180d11ac932ce125833b045131de3268c7321821ae41524c6983de3c1a517c0bd24c602fa514cd7504e6351a50dca1b196611dc6634a1b88f211fc6574a0f98ee09cc6344a0b901e1ec4254412d825a04ac07781a293f327e450582f5143527e618182ff05f227e2500ca01141e0bec5144a0186060bfc500477388821dca4f4c397014e30fa4f3c5371eb127964f489e50a4614944f349e593d227942958a2e93d31484293852913d13e260d686e49eff182c2444f6784de09dc65449f793ee2b527acc6c31ec91836189860c9e9b16cc2004f49924e246444b855b11e93d1694d81bb112623cc472855b865a156a78cc0070ab23d440db804113ee258a77dc0f701f2246a561c13125522b0a777c8932292208a771c6c31e891e5e29084d30f7e1e5c1f54ec984462efa5abd20d240e385a547ca8f16ad3ac6361832521ba357272ec67b0d491836167860d04fd394619886b29c7739442324a87803a0fec5f54a7f8aa2130253ec44b05dd158e2c181510ac529ce1f682ee94e317b42b68a7e8d3b00ac55645558c9a15548d8859104b207d230cc69d0c2a455430c41538bda16540a94a57883a0e8a527c63d146f0ce435f47ab88f209dc3d5471f80b21c7a388c71113b928ce7a891b1089645b2504c41f035d1e362b483a522fa0e8a375d22505dd052e7718a5b1412293c51b8a330046052c53881ab035a069c3c68ed914ae078c02186eb0e1a44823c6ca3714662824527900908e6008c0d581a70f1928de0a589cb14e11e363c68114941328241d24a0d8dba3e9a504c4bd150e15e453e414b941a29cc5048709029528361d2849308ee415c504c477220d281e0db9078940b3d04764409d813a170c7b68ad8940711342df40d380c6034a4ffc37b1f1127f627f85011c0d27ee2a884268edb17c425b90aa8ec709bc72e84771c750b86179825d0eda)))) (q (q (ReplayFast.packedGroup 6 0x3d2c16482f70236003c19d82a5025213a420d83e9020e157432f868706de0c34174814906ea0ada20dc42f05dd0fa62af86411e960b2408d833b054a041c0d382f70c42157432f83e90d0e0c3417488cd02920dd44d989bd1386132c28c86c925950fa6007855f08e611b47a586410592046c19d82a5025213a4083928b034e07a417b86210cbe19ec4e782ef088e0ec4288814906ea169c4d9895b1386148426583230d9242ca1d8c41f0455046e0f481b71e960bdc30682c90abe1904310800f000e002c32f811b06b20c6418682a5020e04a427482ef139e0e942178449017610b48898f9f0836253a08dd28b05ee3d2c164855f0c821884007800b0cbe0ec408d867b06660ba415282ed029205bc083823306ea243c46a832d0432095c0c789c310821cd405284430dc6032c0378fe282370ec47a582f703d24a2c0d382c90c42003c0038559001615740db865f074a194417789cf085e111c22481b1017610b41dd91131efe046c32686a70b3616fc128821324a201bc01a85411ca2203440887950dc617142ad83e912024b3c419455b92fe1ecc47e4541938625cc4c389a70d921e5a20dc3750836252c0a688808837106c5b0843f899622144b2441b8a4a148443e411ba516069c45f88d5119622e446088c9119e231419184cd0a42046a1d8c1e91e960d7c22392c286bf07748df42b7934e182c24640958b72025410b4245874a10aa0f4c1b71e960bdc30682c90abe1904310800f0016157432f83a703d21a1c1ea830d06660ba41528149020e04a427482ef06be03041228f49034e4a2c1ba8997121e44b419680ad031e3e5439b83b111aa0adc20d85b511e63d1451c89f488370adc4cb890f015a0cb40db89450eba09ac5f443b186660bb411981b707620864479894505f6292c2a08be8848b002c060855d06660a9408382ed07aa0e9c0db88ad115222d445188970a5a2254122912d065e175444883b10432095c44988af103e0bec0d680a91e8e099c5f4435f80160d7c05e822a848b228c45a842f0466002c0db80c1112a0cbc2ea86b310221b8c2e28245103e02a40668be9069b078c5fd424584b622ac36588ae83d30e9c0db8f4b05ee18342af86410c42003c003800b0cbe19ec0f4831d06ba0cec0608245113a22a445a88a3112e225429b86b30baa20442e2834d112208dc7588a8315250d362c4876f115d0916164928b048a3d3c01a8589128a0d34728880f10221e142e2841b11fe25844c8843f23a1106e254890311f61334219854c869b4a2c4d98997121e25cc4e180ad0835091694581a7036e1834122895b132e249c46a890f046e02b41a68d5d1f2a151c0a4814d15b2223a1a6ca3d0afa292a122c1a70d863944404834d095209122a0c2670ed5091647a88b910ae091411e89070b6a235a254c0ad0baa303a1a6c9471232231c47f82371ab907a617b867b036e3d2c30682c90abe1904310865f054a041c254834d034e4a2c2a087df0d860cc4728881310121cdc0c980a3045607a47a4831905da08cc42b855b128e3574463485791f2357445c47df8c42002c0db895b132e249c44788d506460bcc18c82b70eba16d4466890f01823d140568bdc8ebb265c0d389c3251a3e540c980a3015a08ac4874541869a0bdc7a582c90abe1904005865f0a82265c447831905da08641258945121e03042ecc0ad181d1506945855f0c820b2415281070c420cc472888111026171439b819301461d740f4831905da08641198257128a1934353859b0bb220f40538990869b06dc7a582f70c1a0b242af86410c42003c003800b0cbe227445488b510d6228c44b83250a6e0c6435982ed10120d3444882190496095c0608945112a207c0548c0e869b08cc36183251aba06b41a6881f04b622ba254c55f0c823d2c16482a5020e0bdc33d86210cbe15044d988b512b6265c4b98539064605341cb84cd031e12a43d887328a83150446187df127e215c44f48c39152253442bc14d06e91f7e0078007001613343ef889d11460c941cb8a0b0d651f7e26683751ca2053440789470f620e5c25442f79e960b242af86410c42003c2ae865f0d061a0419982a5020e04a427482f7139e1f7c2a185411186215c4b789af11662654266839714163942461c86b11061504948887b1ca21334505454382d23c022a0c5410a85215e3ef855d0abe3d2c007864105921a0c19982a5025213a417b89cf0c42197c29588c30a87150c29b853b10ae2592461cf4b0aba157c34186410666003c16482a5025213a417b89cf0a560c140d487df0d86041c310865f10a60dd41988e51101a204c3fe87370d26064c0a482e902ae0d94051859b0ab206dc1179025092e163c2ad80a503ea012441848539152228c446889e8fbf15742af86811e96003c32082c90d060ccc152812909d20bdc4e781070c4226cc45a89c9132e14e40d386c510a60ba418587de911b13341cb84330611214e36289cf132e05a43efc2ef111e25cc217852b099a0e5c184cf2d0ee10bde2af86411e960b242ae868306660a9408386810c42197c18482f706ca0ba40a481690b4e230c1ba88f3111e43cc4e445a79142261c1bad28b0662169a17bc7df0ab215747a582c90abe1a0c340864106660c242e1800f054a04a42748621000e002c32f837513ba08a404f8941111a0bbc21781b10c9a) (ReplayFast.packedGroup 6 0x203c17b8d09113224a40a68874901f0a6444c892910ea053467b462d83060d8c83244a58c4218b4252480d8ab2157422284470b751296154800b113224a4252892f224e112447b882901761fce0528bbe894b226419184a5177e02b43f944a5913214e4051819312561ccc26683970f6212923dcc621074a1ee401f47f3814e23dc41483430c47093411342b7807e157c00782b7025e188c1d282ef09d2402c31f849d0b021dba3efc55f001e402c3dcc58109391dbe2af84e90c7e003c80583a51c0612723b3ca590c351276640849d1b72126c6e5449d893a12846d84765852e0a74955462999024ab49364623874a0adc380803f040e003c09787650c521d9415b8701007e081c007812f0ede188c15b8701007e081c007812f1956327c955924722261092314c62924dd1d9615b884f0c4624e4160803f09a2226429c892b0ab216442c5825903ba046c3808207001e04bc0db8765125e449c47b86c108560cb41ad80a303ea064c01a91c70e651d960db8397193e0e64636476199920a5c651471180161c42311c2b7007e081c007812f0c460bba388c2290456093405e46238abe003c00381b709ca0e3c32a846d0506188a380c55f258618fa103c2072526211215bc2b705921b2e16282de8c47286c48d82bf9ece283a15bc11b067e003c2ac82a5054e04a431a82ef031b04f40a7d2550b2100fe2af800f029e04a401f82ef20160ada01fc11b001e053c097833f02520b1c1538635135a18840c6803f05be0afc7a742df8ab2164215fc365120622a400385590016157410c825704a226ac41b80bb11d2345c05289790b7e026c2d0807d166100fe217822b196608a412680a3119608cc41b8965057e1c0426c803f0b063e320c6c11b001e053c097833f0ab6240c0c6821f051b0b7c0a8421f80160a320c6c11b001e053c097833f02520b1c153855b120618d44d681071152157c2ac81b70cbe1b2c4a6818d029205344418ad9135e3bd46e08622831b054419681b7031a247413e831105060bc418988830bee0b8c4d7876722b1063619686c7034e0aec17982e30eca1d8439b876b043e0632365c9ad0abe15640db86750e2226bc30b8623923a17ec2c6c26f1a75156e3658228844308ac481414f9152046c2af865f029e25342c6855b0d720a94499863f0c46042442e84e905aa0bbc110825d1f5a2472110c22102a10a3606c80ba844322a419181a700160a3411080e30d9602ec48182df870a300a110cde314da29bc11482f112060b7c1108ffa8d97038c003824b009d188e644855b0b1a046c35c82a51266053c4a688a904ba2474311814d1dea220a311c55b0b1a046c35c82a5029e2534499825d123a003c0058c591dea05b22adc2a91266188c4d6855b0d961dbe0a8829719311b2e31189ad0ab632ac2c08c7c8ab70aa42ad4623855224cc2c6814f129a22a408d800f00161dbc3658673135205cc311815b08cd1b2e32182a9126625342af8559135e1ee448e861704ba17ec36547b9935e22a4154893302122174321894d0abe003c2ac800b198e3bd44cc861502da220c2fc814d08ce343a3b7c58d029e2534454811b001e002c3dc86730fbe1dbc77a816d253a220a3b7c9af0c86157c2ac876f12391f7e1548933129a22a4007800b04ba247477a816d110605343ae47b9855224cc4a688a9001e002c4d481730c46056c3aecc57052e31922c6c8a9029e253419181a70ab20d6c1b582ad059226b43ae885d0f72247416588cb0fe61f7c17a82f911d226bc2da858c8fe708dc11489028fbf137436381b71fbe1fcc8e182828f731d7442e82c9135a1b1c1b5835b1152053c4a6832305e61ee415482c50c42232c1148903046e1faa3dcc2650eba217416489ad029e253408d855f0ab224cc949863f04ba188c33989af0edf185c897475d859226b40a7894d0236157c2ac82c7059a24cc31f891d04ba188c33989af0c2e17ec65486cb9b3e0a747364623929a22a4007800b135205cc0ad8d1118b60a7467545a7a0ca26622a0c3072511053e2a0811b067219fc4d48675135e147432f814f0b4e26b4311893323aa0a944ee82ad058e247442e82ff09ba46b2311c1510abe0a1c14a829d0c7e379a2d3c2c9054a156e94990e710b9053e0a885411152046c19c867f1352053c33a89af0abe15642ad893325260a5414e885d19e6379c172863f059213a416a82ed05de07c42f3858e8ab70aa48ea863513ba26b42fd891c8a8309a40a8414f8292053c174830b1105140e4878623121111564ad862312a9110e88e876a82f709bc0bd441b836e09bc51443e987f206c21bac6230c5224f21b7c9c70c5624e217bcc9f053a365a15bc55f001e001c2ac81b70252139c09e84e914b226647a89255123a186c4fb88ca83d3318c725411b9db6157c00780070016197c31086411e960b2417b81e9023622a445a85370d860adc45384cb06de19ec44e83250d66204c32889cf05de228421784490a423e2440f436f899622d429b855f0aba197c34388ad061a0ccc174851908aa0a940a48503020e46943dc42b783d20bdc7a584e50c16001c2ac89cf045b0bbc0d889ec823707a417b8f4b0592157c32086210ac2003c32f811b06760a94083812909d2106c1f482b7139e0bbc1d8822d134e11ac0a48374845b003c09482c904590ade310855f0c82)) (q (ReplayFast.packedGroup 6 0x12860db8837104620c44168323872e300217cc92f1322251c48c86c905ef0c7c17042b7976612645d342318522468a10fc1e3027d063e725849b1cbd046e43b887310ea4a4412e8e4a807f156408d803f056e0e9417b818f0646087c154926f040e0b5401a849f0b1e012489383490461087e19182c9031e0adc1d2803f02361ae431a821f0942132c27982f90a3f092c11442f98892111421785590016157432f8349085a461c339867f0b760be445788a11166167464942f98a66150417c87f311f10be629c81a7177e029447d88fd1216133417c851e8a831fcc48345338a72069c417882d107e20ac26682f9107a147e29386c90b3a428434944f38e220d2427988a311fe2644364823b0a3e1fcc418451f925e23fc19381a7036e095c4b081f505da133401a804905e2216496682b322b913ce3888349085e06dc27984cf04ae07d4176803500920bc428f80ad11ee23ec42584cd0a9a1844966451f913222544578845064e08ec2e681ab05663c4a267c4cf112a02a440f44f3978a2ef45e583971d9223ea267c0ad014e2092265c18f06460adc1d2811b0c6a087c35c91bf0943002c2ae84470896113c38881af093e0b542c484a1254a2afc5628ac71592103c95744a19586211a24fc44f000e3f1210fc11b064618d435c818f056e0e9401f820705aa00d42ad821f094201242c482318996225444f881f115e133411888a30b9a0e5c0548c3a84631b2411c81ad085e003c003800b0aba197c222842d1142461c339867f11662274293859d05f21a4c40188050dc6171437280cd0bb6127c11844cb885e002c2ae81a70a72044447b8937125620a436484cd014a16c437b86e30f3a1efc265892f088a10b449691870a4e19cc49d44cb8b9a0d52250c351237d0e362e6813e86a3001c227804e8647063c08d855f06460d441c6818f05ee0adc1d28551007e0aa410382df05a2051401a8049094204444958829094a111c4f4892e894b15642c544a18c5a156444c88b1113e0ad42c5842f088e228c24bc3970f0d0d460c782b702360d241a18350871b063c17b83a524de063c08d855f06471ae419143518abe1b0411491d50c7d0d2600580bb08920302191c63f05ff1b2c152418f85ee0adc1d28551085e00fc08d855f001e15642ae865f020e04bc094833f058e0a9c31a818f08e20c8c34283510a821b1430b82ff115a26e448f81a70a72133c87887f10dca148c246899c85ff1544217851d05fe0e3426784cb06910e360d3851d0a5a1b143de92cb0f8a0d24878848d12350d2624689a085ff22c444b84cf05fe43c42fd8fe086470cfc2ac865f0cea3294191432d8a3e146c43e43239a2e002c00781730aba461c21780070e220304196844f0b6a026c19188ad131e25a441d897d11d60e5c053807d16550c8e00580c106920c8c45888a1113e228c40f86c70a3606b444643238c5a0c8c3638955248e056c52a432d801615748c3842f1072002c0608349001e05cc316838d0646228444f88a3115e225428d83bd0b9a2a544464323834e0cb44a3897502b60c8c28d90b2865b069c19688f911fa056c7ce432d834e0cb405686fd13b213d42798c40871b22b44c789b70a6624121a8c551085e157c2ac855d0d0a26ec4e285410a5a1b1c2678617071a1114225871106a10e3645981a71306146c965848d1345063e08d800f025e0cfc09482c7054e18d408382f7056e10bc01f800b0aba06dc32f86730cfe128425287b10f92063c0ba816d0a2206bc1d89265088e1124406821710720e34459895713064b1c478438d82ea279400384970a72229c450889f103e224c03d838c892f06a42a780c70dce125c77785a314311f263d8842f088a112c2268711069220e41a887c9114e207c29181ad10a51f260d388570f92267c407899090af258c47d8961105a148c19692c88f93069c3e4890111fe203e291888c8f93069c1968533131220c429187b9814a1bf21a8c8b3132a2704299890a831f1ec4007812f02520b1c217818f1166268c44589c51306069c29c85211dea1b1c3de89250f8a191a0c7c7b1001e04bc09482c70ee2063c29c8349116221ac45084471dea22bc44b859d0d29063e2ac800f025e04a41638107085e002c2ae818f0292144465281ae831f157c2ac8615001e001c005855d036e063c77a8f3302da170c04f91c910dd063e3b8818f034e0d4445888a7112e43c42fc8fe08f63133c26589a0869314e429a88a2831f1b143b8854f0f7a1b9437387c5100a063c45890f1112d063e0c783490646473c34847718a46149c4bb44a58aa2157c0078559001606dc252851102da370424644a58aa2001c005855d0916475c1f681ae8943046c33f8673001e04bc19f8129058e0a9c31a810705ee0adc01f845320ee444c87b84a10c5a1294435888b034e14e444486c7085e129c3d787710a4e345c43e44a5801e157c0038559001606dc6e087c9030227b406f83fb17a9128608383a5085e12842528539029a0c8c0c787330f62129c316c4cf099a25b2252c1a9085e22c445986c7099e14ac8d38535114611142238449085a2284457881f0146167403d86ce894306a444d895512ae14e436384cf0a56469a17bc11b001e188417b812f250604a217bc621056e0e9401f811b0abe003c15487b908a641dc817846d0cfe129410384a10c5a) (q (ReplayFast.packedGroup 6 0x171405181af16de103c418899112ea168436743f98abe190447988e911da23743158bb70b6217242e288e4825b0fe409688e28f67157c2ae8677030a1a6418586828e57001c2ac800b036e026c04c8315042a1ca6128858e8c5b1294164803f000e156419e82a5023e18b402686afa4a2163a349c5590aba3d821b4c53b06d119de2af855d02ca058c343462d88a200fc19e83a50c5a10b43b481a28c5b001c01f84a505920cf4152811f009a15642ae85bf054e031c2af81b7032a31cc2c781f506ca3caa2e2c0b9045516c647988ed0b96235a1bac33d21110dbe1ba836f135916760db8e691afa3aac2a2c26f19a50dd61ba89b30c4a24ca299c33d1b89147e1a0851e86d30da4357452f8c6a1292191c1b710ba2154191884889e73f8c29542e196c6160c5ce42a1801e002c339867502e1082643788d901ee2122096c3f9025a21ba0aacc4318560f7c59840c78a82031c31a82a10949031e2a0803f068a15442af800f001618fc16480c70ce619d4104817122663f5c0aa80d9028d055601f8345001e002c06386730cea08240b88fd70abe11c40db85410c7e183416482a10aa2001c32f852f02aa0c5c176825109e505562ae800b230e0b84299844510fe20c44c88947125e263c48c81a9047e1b240aa82f685c323b446e886f11be208c46c88eb0d92091c18f81a902aa0b82299c5590aba16fc0058007012e003c0b881b723920fe45b78b6916e213f4951452f807e0d14007800b018e19cc33a820902e23f5c899855f0a8218fc1648551000e102c05f8229049613ce027814687f30fe403c84f287f3206c03e887c85f320a412e882a812b06dc04a42098a82031c2af863f063208242cd85328413197c15080c70cea06dc2af85410c7e1834164803f068a0c6417682330aba002c3399187074a082421691330292003c23892b5237e095c1fc852f085e0be2297c42d132224dc4a9892104ba44b217cc6c90bbe1f4c2e287b505f2167448d42f98a3210fc17c81ad0a8a3c4441b42f985f214bc3df459d9066252c49881ad0da508262af85410c7e0b2401f8345018e0c6417680db041206540c3859d18ee1a9a2cec0070ab215741fe821101390fe62a880070ab2182c7bf86a722fe0fe422842098abe18fc164834506320bb40c2859d041214ca2cec0db0016157c31f8551000e026c51d85338c9a1a9a063c03f068a031c29591330a66167406a81808b3b001c005859d013606022cec00b088a02fc1148365030514ce01f90fb0a57157c2ae81650a6513ce096882e86bf2574279431b836e2d8c5a981e3154504b68e0807f1045031e150835f0abe150431f82c9054200fc1a285590aba0c6c06385bd221246fa063c55d00160c6c33f91870abe150431f82c90542188401f8345074a001c32f80c7088a113434980bf2266478c0a48777020e08cc0968097092b09448df412d874a10bc0db82170f3a12840d484950d8a14ac09688e911ca238429a888c825b06dc6008079025a2dba24ac1b7042e16c44ca412d80f21194394872b0dc6201406587bb0822167c4c840c7801e157c23882c9074a10bc003800b036e48d404f812d0b3a20bc4bf8979130621f44be917b0d92167c8e0852d18022e9c24a80c68b3b0b24003800b013e04b42ae9187001e157c23883a50b3a18b421680a30fe621bc445823f12ba01f418192688c5b0b24003800b013e1144096c345074a11241c685db23c604b402486768b3b20f441f881b1076208c2ce807f16de43cc27e8ba68637157c2ae868505420e9401f8007001606dc32f831b088a11244068099042e18b405187b3105e25fc4c1887d22f6167c8e08b728f6706dc003800b0132085c3d9880310de277c445807d0f91200e0db82170fe747043f988f112ba2dca3f9c1b7042e470418287c911da16745b947c9847e257493447b3836e085c41e883f1036208c2ce91da8ee7470486a4727904600f4424462da2661434216431b8abe150431f82c90542188401f83450ab2157418d844d0b760e348f1812d020e153446788cb118a231c460886d0d9214d443c81a9111915360db8257009207d21c6c3a5036e036c06c80d51e9e085c2ed431b874a00fc1a282a10d26002c05f9133029200fc00583a5068a15041508693017e44cc83b855f0c7e0b242a8842f036e197c31680350f620bb43268283091a0c6c1c687730b36085c03787b30e4e1ca43c286e30f7a20dc418882d099a15323dec0cf048e08e448347b388ca47ca1c6c81b10fe221c43880a907191dce8f986c50f7614ac40187fd0b8a47c43d989ab107a26443b9896a8f63001c0f8804e8ee714d43b9479d836e21bc9488c008d27001c2ac855d045208ac8f5824b01a616f42ed462d8abe150431f82c9007e0d142a8800b017e478c0a3812c8b6306dc4d788f1064625ba24fc2c90ab20d947a7858e8543150401f83450aa2157c0058447089e168c05f91e30bce0a842d8863f025a127c0a346118bc2085a2d8c00b089e111c1a285a3017e18d430285b08543157c15045db836e232c45b88c7064623022d8c44f000e01347a782de8b47093c114455b817e478a2a0ccdb007d14ce0b1868489e723b42ce88f08997478459842b7856e238447288d7252a02a460342b7800e15640d8855d001606bc2af81b718020adc4af839712e90ade03e91e1056d) (ReplayFast.packedGroup 6 0xad440788e510de235c47188f30a7606a419385d5086214a47b2480f874e06dc600929103520c0403f897511fa261c29d83270baa08d4771474f927224bc49e887511ba24b4363853b086242d2297c55f007e080c0cc862d032a0a9440745258eca123e5a082951711063e14a818e8407031c177803f0a4a478c101811f11a9080e01f852523c60d143a38149018e0bbc264862d001e06dc32f812b054e188431a822b091e14bc5f385f7233e09f48c585e905e2181c188859b001a3ce48b6815300de23ac32287e90ffa1d3c34788f1121608d410148eb938a38ec44448c384460542297c00f007e14948f1812b0c5a0d1429782a6891f1494316803f068a003c8f1812b054e18d43a380c70abe001c2ac800b091e186c40f916d0c2e1a6420082a11fc60bb4926858a8837106c07d8858883706dc896841b02f613ac23c887c89d706dc20a840f245e2f92247c00f007e14948f1812b0c5a0d1415386350ab2162c83b800f007e14948f1812b0c5a0d141538635018e0bbc275848f000e06dc461825903ea17a41ff80e90099230e2ac800f007e14948f1812b0c5a0d1415386350b21149606382ef0a4a184e3288f4a8a4b230c01f8677018e0bbc316855f0aba06dc71688d5034a4b1418e835906ba0d04341852511d62504309827e9283031c17784e520ee001c2ac82190bd2207c2d981b1091d23ae17788d5036e09f400383a705de13ac2ce89450b12014457d45258992139c3b789651332220c4d9898b120606a429284330a7617547ac48d5801e1564467c12b119b13a40c648c3807e19dc83b80c705de18b42af855d0c42230c0b586831c5a0bbc1ba8621074e003c0db812b06de1834464c4e506d30da415b43758c4213a41ba836e91871884007800b02e219bc346812b09d20dba455c6411db518b62af82c90c5a0b1c44fc63f1db522369528821254e211a316c2c90ab218b401f835b001e3f5c445c2c50b2122160c3888186d2481243ec1b71cce21e61378d7a90d72d5c48d4857933203f648e80fd110518b616485590c5a164240fc55f0ab21a5c30b480f8c7e1b02316d0770c5a0b2401f80070ab20b14165881f086a19dc1b78697101e123c0d8883f8b66162a407c00f0256157c31f883f101e0da4426480f901e214e0db810d19aa3bec439483f9332499c48e481f858a157c164863f06b61b02407c911100b03ec498480399763354669462d86d6031c2f4862c8fa724e449a892d0d8e46a449747b3874e12740db8765021a32ec63c854519551e7636391a88c5b15642cfc2c90b150e3643088490b3e21921b4d267190e216a15bc91d12221d9424e4219874a157c31f836f128a16720abcf07151e09dc5a540c7807e157c00780070ab215440638157089606c41c682b706d20d6c1b182c9086a1a9c16f821905963f5c83b8bfe86d3055c2278007056e01342f3838d0896002c22380c7074a00fc7a7862d06d216d404d83230f66176c94f812d153d18b60ab85e7089e001c15b804d1e9e0e342258559036215740058447035e031c2a885610abe003c31686830d021ddc248846a8c5b113c003804d089615640d88447074a002c0db85b50d4e411404d83190646176c3ce929f01f227b456a891a856f055c2f3838d000e112c2ac81b1089e111c06383a50aa200fc2af800b0c5a1f4c1b485b50d4e026c1ac8319094204b411480bf0c0a068c32090770cba122415b836f12ca25e44cc838117290da60ab844f088e031c1b4803e8fa7055c223844f018e00fc1b4862d02ae179c1c6844f0896031c01f8007001616d434c87d301361eca3e9c44b089e47f409680070016026c2af82ed067a19043e9858906de389c3f9c57d16cd1f4e2a88351028d18b6164860985a20b7a21ac36306b6157c2ae86830d0205ac174438d8bc2055a155c1b705550da62af855d0d060cdc1b44157818e0e942a8803f0ac2157c00780070ab215740db84a50592055c226844903620e34306858f0a9a095c0fa80d901be3f6483b86771efe05642df869b041905660ac879d1df60c8e1918858871b031c01f84a502ae112422682c90abe15642ae86830d0216ec40c90cb07190fe633b8ad886d3157c005855d0d061a040b5881920f602fc1b2822882af00fc06384a505920e942a8842f0abe1564005855d036e197c1fc84450c120ff431681570b7a183434b869b0cba1884320858f067a0a9408f851f05da3a9c4a280bf046610d43e98841107a0da441847d38fe64a443e9807917091fce5888b9f018a30ea3e9c1b719a64a4403c8f06886b10d441141578abe15742dc86830d020cdc0b581568c130fe406384a50592001c2ac800b0c1218b404b872b0f6b163c2af855d22120944341831705d91cae0db83591fe918b622280c7007e002c33b862d017e1c960d18359030518b601f85590c59182601f85590c1218b628f858e8c1300fc1d280c707f2111430481b7042e128400580bf086a01e43ce8677030a0d640d14435928a23cc47488ed11ca238446b8537048e4a5405484348c1346fc28f894516e90fe601f80c7094a0b242a8855f036e197c31686410cba1a4c39582170f6604b45ba81b7074a085c09683f9180210bc3da8b730f92270c4d5883d12d625fc49b8725110e1b0c29b81ad099a18242948f2e8f9316844c385cb11f91ed6005855d0456)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x94c42a887b01ee2452129c1390cbe052425285250602001c02683a10596094c431888901ee248a129c139000e013432f8149094a149418083a1055a0b2c2af856104b20d8c10682090b3a056436384d90a82176c40b852f109a08fc17b885102d6217c26a88690542094c2fd88648bb700f440d80f7104d1676427887501ee24422a0c15115d613643638159060a205c421844104610c1614a82971a250c06003804d02b206dc46888bd1182211c410886d0d8e0b0401e8441046222dc182821684630c0411f8079019e2a741188aa0860b166c2da85b711a6231429383050f7601ec8db45258ab2457a279c4f30301128e11d82471049125e164803f0abe157434982111ffa464c19b81970976337a235c34523550fa65d7831b8afa2d8a15dc07d23c20c6a129c8651c76210a10cc55f0aba067c8f192c520e5054e1a08228827300fc09282a9067a0a94162811b8c6e0b7a063c0070ab227b41f486a6812b10841d1408982f6392413b8d4280ff06dc141885d10c6213442a886510b217ec1cb817b1c9100fe01f811b068a01fc2af862d018e0bbc0448095001e054c31f90d3226618842648559043204e442e8863057639ac42a8007006a013405a88590866125a09cc03f00fe197c31680c701120ae41a2855f05de025400781530c7e434c8998621020e1324003855905be0e8401a804d150207c409c80b50302162c17687170bd2181c3f8859b0c92094a1d0c5591c5d086601f811b068a01fc2af862d018e0bbc0448095001e054c31f90d30c42041c26482191246213448a82c11a260dd601a8041007a22ec41382571e9d086606382ef007e0d1403f855f0cbe18b40448095001e054c31f90d32266188408384c90ab206dc13e8283233e0bc418883130bee164400385591e9e162c01a804d0bd202d42cd82530c8a08643f488650ffa1a3a129c9ad132625b44448f971389086632282c119c1054e1a284e90c6a3f5a08dc03f0c5a031c17780890c26025600785591c5a233a044c03f018e0bbc03f83a10aba157c317868303420d641ae833d0d0e0254007811b222602246988f430432054c3208183000e002c0db8099042604b43f942198c5e157c3208007001606dc1ba836f09ca18340c18bd5042604b42924153801e046c88980950aba157c01f807f0c5e0e840d0833d0c821a0c06382ef1c4e0fe40a940898c5e157c0d0833d0c820d041ae819f05de002c2ae8a2f035e022496989451c4e054e0db836f0c1a157c320837511920dba08dc095007e01fc317855f03420cf4320855d07421a1c1a083590d06031c17784c90c5a15840078007001606dc288842508d6120c272827f0d4e060c1b782190b3a046c2da85b3013e054c218825302a110c649788f70baa24f2129c177091d054e6328d1108ce1d3a04ac55d0abe00fc03f862f07421a1c0cf80c705de1584007820b18ba11aa03fc0c7007e01fc0a982530a5602543b483a50849094e1d2807f018e00fc1298369832a10aa129c62d018e0e9401f85db03320a9438081530c5a094c003807f007e0e942ed80b5009a49440cc85590b1e1b042184253818e0bbc1d284e904a615644664153807e054c0ca80c700fe10ac0a980c70dd5054e1d281528407157c2ac81b7050609f434c861482a718b401f81530bb6066415280c70e02128c005800702a601fc01f85db016a025c83b80c705de18b40078559036e38b42a084e51ea2080c0b882e504fa1494096852f08121f7c006836910a6220c4748079106d1496003804d0016025c1b485248407001c2ac80c705de01fc01f81530bb602d42a084e51ea218b471684a3009a002c04b90770a1a100c09682030a4a178c7aa87df90ea03e449845e38afe2cf22edc07f018e003c00584270a1a19ba2a0c03f0a8218b4716836f0946001c0268afa8a5f210c4248079102d14961018b4102662a9a251c153018e0bbc274825384a618b42af8f4b0d720a9431f4253818e0bbc27384e914b218b401f8e2d10ae1f7c3b7420390ba213c0d4c525093905660d681a882a700fc33b807f074a05640ca803f068a18b415280c702a506a60d5881682b3031c215407f818e18b401f820303320654152807f02a71c0436040d3863214aa03fc0070ab2031c177807f09ca3d44274803f040606643a383a720ee002c0db867721b2183406983170d321a6c200809f02b20e9c003800b013e0c8c0db80510bb63c6456a920481a7001c2ac80c705de13947a8862d0aba0bb40d480d302a6094c2f185be84a7195435341a98016094c12480be80ff157c01f8203033218b40ca82a50c7e0e9c83b80c705de132432f852f06de01fc0d4843123d62514755928719a110c62af855d0b6a09543bb868283530dbc0d4407f807e080c0cc862d032a0a94297836f018e0bbc264865f00fe06a64d689331366262c15a832b0a76128a03fc52f007e080c0cc862d0ab2002c2ae807f035210c47c785be8863080c01f852f00fe06542af85590aba10c487e883f0d0110c62af85590aba20fc34141a98abe15743bb82ed0d361a0a03fc03f0a5e19dc10181990c5a0654152874720ee052406382ef000e197c03f8401080a034c58e8f4f23a501fe1d3855f0c7e12741b784c9000e002c04f874f091e04b405981a911de222403f89808353001c005809f074e127424784c90d8e) (ReplayFast.packedGroup 6 0xfc007800b0a56031c33740d381ae0a8404b8345007e3f5406d800707f23f2c12d805103e6034a1fcc2a1068a00fc2ac82188543157406d855f0d0e0a841778097089e15641fc85538b3e1dda1fcc559089e095c2c742a1812e035c2ae855f0d0e0cdc01f8fd5000e154415080e781d2039c12b80508543036c33b800701ae00fc2ae855f0d0e0cdc7ea84df0ab215445f5800b07aa0a84158cfe5013e01442a98880854300fc27085510ab23d342c540db81ae157c2ae81a322660cdc34340d7812e00fc06d80d70562161c1fc808f054218bc25a8cda87f300fc09c8097016a036c06b82b109c6435c2c386750ce60d1494083a3000e15642a88beb09c2137c264855f0016197c2c585910a8216d41d0861b013e0d8c0a88183029206541fc85db0bc62d5c42d45e38ab2157c30d855d00160f540d586070bc625da303ca1b026603ec5828b0115fe103c48c45e3931226743ce89a08bb70a5450d891b04ba252a2c3c03f01b613842ac84e30562435c73581b7007e036c26f855f09c2156430a828309c60d8c2c381950b3b060c4404587807e036c2ac84e109c606dc26f855f0c2a0a0c06b862f0a56220221ac36304610ac601f80db09be157c27085590562185427181b708691496104888089e706dc18b8f1a87f3213c0d587d28563035c01f80db068a13cc15082b081af00fc06d855909c2162c04b83f901ae034401f80db09c6154426f81b70bd2003421ac28309e622021fcc097007e036c00385590aa2138400584a504b643a42c883a1086a0fe42da92d3013d036e04b82ef089e036c06c8524843346ac2c540d3801e002c176877701a605c204bc587007e025c27182ef02421564005858b05be111c1d1851f098202fc10c4587807e025c09090e68193032436786f912d6267c4bf879507d5124641386cf12410dd631984c4812f00fc2af855d036e025c2c383750c1a41d42484587800e013404b85418ab2338c73542b18342031e25a86c0812f025c01f855f0ab2031c18c82b10cee1504279846b0c361a9c8b4858705de336c1a2855105be12d4258851f034a10947764541812e0ac433b80c7063200fc88085410d4e161c16491928b0f15642f0858a8a8300fc04b80c722020c643058187000e002c2a08d17013515062ac85b50b150ac604b8ad9018f025c01f855f0ab2157429580c70562185c5ec849188d61a0a158c52b05610bde26f82f6856300fc26f80070ab206042488a870361031e003804d007e157c2ac855d036e18740c18bd906ca0d8c34181f50561025e003804d007e156400581b7018e026404b852f04aa16dc225821505de0d8c27092510b2114be24a852e89130b2435742098abe15640db86150505031e0db8209018e0a0a17bc45f21b612241f681b0818f0824003804d05ee15640db80c70c1a1642063c03f018e082483a8007009a0bdc2af8559001615743418685068a46fc8d586152202436c26ac447089606ba127c559036e1352104c24f041214be003804d0a4b15640db84a509ab0b2482d424f800e031c01f855f0ab2002c2ae888109be0bbc223844b035e06c47cf90db0922093c30b869920f61a1c31791330976452c05f424f807e157400584df05de112c22381af21b6157c30586850d020cdc8d54209818e00fc2ac800b06ba068c1048259049e02fc223830185de13842c84209818e0d9483d803f06ba06841b5820903ee157c2ae8301094a46ac34186a7071b182c44043018ab2157412985bf007e157c2ae824309c2464c7fe82ef0d0e12ec1f785108487001c02682318ab239aa104c5590412090c12882550b1d08261188007009a21bc10482f70ab206dc14180f91016239a129c03f0ab2157434b800d1e7216f426f8a7c8487001c026803f0ac2157c2ae81b7042e094c106920306b20d8c34d81f50d06090c158d19305bd090e01f91ab103d08c60638007009a056409c85610abe06dc32f884f10aa205c42182311092085c2cd8253109a0abc17e82b1041a480c1b1869b10a207d4432831f108e1b143dd824321090ac6119825104920954423928f0b0e2182129c1b7061e467c109423190aa205c2208843000e01340ac807904a60bdc42392a5056208c217bc1b70596467c0fa4253902e210c03c823f10aa1104003804d02b2213418092a5108e094c7a7835b06c60b240d1907b10c6028c42886c701961b8c369425386ca41ec428825d16d1031e003804d027200fc0db825305921384177837505ee213c40b8843109a0abc17e84d503ee01e418092a5108e16240fa824b10c20d94425832716ee22041c6860b018d135617b825306ea06dc42484d5042e436434b852e85ef094c1ba803f02720bdc26a90d90a4a1934297c2c9000e01342ac852f0b6a1aba297c007009a06dc47088d90e4e2b52292c03f09c20b240db865d07221a5c10b886f01f2239a26ac46b007d0dd601f82c9036e183413e90d906b246aa17bc4e105de10bc1648007009a056417b8915122221cc4138375056601e4118ca3104610bde003804d05ee135443d80791059135627082ef03ee04b4222844b05f60ae40ac859d09aa00f403c8aeb02a22b4443f888705220a5c3198f47111d0bde003804d05ee0c0401e84d581ee206a180c1b715d609bc54d42f781ee21ea129c149000e013409c865f094a149418083a10596)) (q (ReplayFast.packedGroup 6 0xc1c1858880845b112c4a283392356345a072c00b012e030401f855f001e1574072822d150a0f5433f830f05de113409c8c0e861f1384271863d024e373a116c0e507ae0e8c0058097018200fc0038559234204e4226822d05de0c3c26f84e3011e1384292422d801603041d182e7234206dc244830d05d20d6c452822d0379122669485831abd08b61388ea91ef63afa0dec8f5123202b444b40e58016025c060808d000e15642ae80e5045a1a9c2df8bd9013e29740de422d8016025c060855d035e0394174835b114a0ce4046803f0abe1a0486d8bd9000e1564007800b013e099c5ba8127025a153452e858e81cb023404b803f001e001c2ac800b06ca0d8c183830b013e2dd409680e914ba03941168267024e01242c742679e762202116c5510ab2001c11641bd827204b459940d7913224bc05688f6811b035c0de826701be156401f808d07a33e9c2c5408d81ae06f413380df011a00fc2da82ef09be1384271852485cf44b414688fe84cf099c1739251043e0d6c2d142e781ae06f4133822b01aa00fc2ac830084cf06f413380d7037a023404b803f0ab20d2417784e10b22138c26f83d11101099e2ac8fcb0419087e2ac859f24a108461d18aad0422301c1d48c04842325ac2e68960837b035c04b803f0abe003c0038559001606f42a884df09c2138c5f5804d0422087405d85910b16150412892510b6a3c742f4861b06b60d8c16280990306049c24a9169211a1b042148c7502722efc1468aad043e0a545ab8930843f36246e48bf11e162fca108c03f037a138c2a884e10992001c026855905be094492883d10b160d6c2da8f1d0bd2168c485859b11fa23d448485270d2906f604b800b036e13cc0de8211043a230c05d8bdc842306f424485b50ab2087c2c581b7062e163c12882150592494401a859b05de111421780d700de16dc115917124f606dc69941bd89e600fc24485b50ab2087c2c581b7062e163c12882150d2e410c164919301ae084418e800724a200d42cd800b05de111404c842f0c1a190c0ee868900de07dc04b82e7037a161c2db89f30456028c2488abd04ce097413582f916ee254a2dbc907104a23f425191fb1f761ef22c3c00b043a230c05d8c1085cf157c2ae858705ce1a1a2d7c4d30f95161e04b867b068e08ac8b881510a87160c6ed44f3807e12242da8559043e162c0db83170b1e094410a869720860b248c980070b36035c00582ef088a0264108860d00de13cc0519171092214ac6e885430b06391a2a1c2711c4914ae0db8d3889e7025c115834705cf0b9c5ec41bd84e218040de421f89120c5c2da8097001606dc05e822b027213cc4a28be917f63084295872b042a3ee41b58251235e0a9c6298297105224dc10f88bc8a57025c00580bd045604e424485b509e6251461081b717d2035c037859b0d2e31441388283092113ce24485b5007e156417784510b1616e439591aa899f438435888b10c4a2262244c0d7000e002c0db82ef0912112c9268099062a125e2f0821489130bbc06b803f0ab2122439584971a2e0b248d587b4892f035c244872b007e001c00581b701320c5410a8251092a46ac82644958abe157434085430d0512262ac855d147616ea235c44507f310ac1a6c4b105dd0c3e5f5840281af035c0db8217061e156489f430f836e085c06b85b90b6e00fc2af85590aba47fc128868304260d6410c420d8912129206bc1b7042e00fc06b85b504aa46cc9018f8106b20c3c8f5820d089e0bbc88082b189c62202106c55d0abe1a0c3428097007e002c05d820d035e2034177842b09621b02106c0970016003c0b6803f0a221b0425685e105dd04e626788a31062029447f40dd913620ac05288f881af06dc10b855f0ac215742ac85bb062e125410640d3869a2ae2063c21709e616ea04bc097007e035c06e8a5d0ab20ac404b80d7007e031c06980dd07f2001c07385510746142c26084bf024205942268559036204e42af81b721b218f43068f7f11010fe62ae800b000e039c22681af036e067c0d190db02420d641ad818101c309f444040dd81ae031c04b800700160374177844d01c2027c0b2872481c3157400580d3012e0374177844d035e113c06b80e1033e068c39584970949038604b80d3007e037417783a301c2031c09c855f0a16130425f819707f219cc18b863d05920bb21fcc03f01ba025c177844f0ab24364158c46b0b15037606980c701ae04e401f855f000e002c2a884df09c2138c06e850b02ca14ac0cb83f9056114ae6e791e30c790fe606380dd02ca00fc27184df036e001c2ac8f5101a61d1c2a88401001a0a86141888081bb00fc270855101a6035c06388190abe1564005855d033e068c89984af06ba1a0c28881af25a6162a069c0d7012e00fc22482ef01a6067c06dc4b30855034e04b80d70892031c2868428818f035c04b803f0ab2034c22482ef09c2036c0638fcb0b15036e003803f012e035c069844901ce0bbc06d855d0cee023c2d78807096627ea063c007007e025c06b80d30892039c06e80c705de138c02884e109be036c2af800f0ab2002c337817109660c343bb8427059646d430d86a6818f00fc04b80d308920bbc06d90d9068a031c2d740e785de138c07340d381b6025c01f855901a643641a282a105de113c10c42a181ae036c06990d9068a) (q (ReplayFast.packedGroup 6 0x112417784e309c2137c04f8559036206dc0c18769211a06ec360830384ce0c0c8ce830f84ee1d8a181c8e71202229c498885b1342269c17d82350652189436387ea84cf003c09388971222246c4268109143507f60ab803f00f2001c046800b01ca026c22482ef09c6435c270855906b639aa0c2c0b70455055e01f808d00f203940c281fd225604b40038559036215740db82832446220427182ef02ae111c1d8891b0b7e2ec48f0891682af06dc0ab41fd830a00fc03c80e5011a025c0db81fd05de137c27182a083fb15642ae81b70892111c1a4812d0b7e2dd40e688d7120e23f42d0895904cd07364618b24830b039401f8079011a025c2ac800b0aba07f40e69005048202ec0c283a11e9e464c2c4835d06ca12542df86a6830b15641b182c9030a162c3b48447085109060db824b190607d20e6c1fd01ca01e4046803f0abe001c2ac855d0482111c2df81f1060607341144303807e07f400380790aba156404680e50482112402682d1088e15445f08097001602ec79d803f097a10b43b4818085d3080470e42b191260294411429b80fa132a144c8d7104a01f447e424185de1384271804d04ae162c2f48fe30b85080e027805108922e420fec03f00f2156416f84e1252d07361ac86a7106906ee17784b10849039601f8079012e003c0038559001611145f581bb01ca060420183cb0dc103960dd803f00f2111417784e309c2001c2ac808f009a39ac04b800b06b60dac1b380e4837700fc03c844505de138c26f81b70541039601f855f20aa11ac1e583f720e101e60468097007e157c0078559001615740db807904561c4405e835906b60cd41a1883504fe1a1c35380d305de4404187850b03060ac417740d3889e280a03cc08d012e002c0db80c101ca05240dd81cd01a6235c44a88ff11ee20940d383290a7a10dc11f81910e6a3e5437180cb00f221c4174824111ea0bec157876b149a290c1388a3881a707340dd80e50292002c04b80c1011a197c1468219044a080c17280d30556246444b891111b2209c0d383290a7a08d421b8ebd0e6a3e5437180cb03fa054452082890ed5034e00580c1043208940078007024e0c9c4978911114a0b2c2e9804b01a622f2101c00b018208641128149001e05b410181cf0482049c19341cf9226246444b81cf11b1090618882aa839b06ec07287470292002c04b80c1011a003c32f81cd02da0e8c1738241036e23dc47c825d11ea0c44671827e84830e8c10181d717ed080e44c88dd125e24a40e7c53d05ea0a6a0e6c00b012e030407281bb0292003c17281cd055a0b24120820305560b2c0938303064e22f449785d3039e2fea193c00b01820a345df8491052a174c5fd43038016025c06082e9801e049c44a88f705d2212a120c00b012e03040dd81b717b6073416481bb01ca002c04b80c1011a089446b889511fe23dc120890925360bec29e86c705a22eac4254225a3ee0a32101c097011a23d448c88971222236449181a7065214f411a86c71d7a1cd47ca87510ed60c0c49282250cea175449341cd837603940a4800b012e030404688a50eee095c12d81cd0406304410c82711242246448887ff117508660db8bdc8407235c44a88ff11ee23d445c8907034e0ca429e82af05f64a347ca8190839b06dc5ef828d253623d20ddc0e50e8e002c04b80c103760e8c17341bb812e035c0db81bb04ba080a0ddc09701ae04e4072800b018202340dd889511fe23e41948327048208640e682ad055e22940de4241811a235c119823d04821ddc45c890703e63f2a193c8ff0e8e105420983a31b5d086646b81b705f6080e14181bc839b025c44a853d034e00fc32f8ee3121e200433a867f0c66242c482890911f61b1428e843309b21dd20ddc09701ae039404688c3064e080c0dd8893046a086444881cd02a108660468097112604e432f82570eee0ab416482d1059622c442281bd0d8e06ac26e82fb0ed63e8c40487c5099e22d440086750c4243c445941bb812e035c09c80e5001603040468559015a239410c8553118604e40db82570cae231c0de81cd037634a210cc5591f96096c3bb82c903e61642101c4f3113503960058097018200fc2ac80e504320d5c09c80d7089e3f2c12d8a5d05de17a484c83a309be1384173859103e6080c0de825d113623e4279c0ad128d0d5e0058097018208b4607424f8622060a116c57d02a10866072800b012e03040468219045a149c2798c0f049e0d5c47f892f04ba054448c81cd0596231a293c00b012e030460144f381ca0864116800b012e030404681b7181e093c1ab88a3125e09745e88919029a09fc188887e86af20e427988af137e23b449b8907034e14f419482b505ea08d41ab81510e6e0a540c944f3836e173447b825d04cf0a0c47a424f92a623e42e68946845b002c04b80c1007e0b248c98945181d08660728097007e156409c8219094a0b248c983470b1e095c1764219807e03942af85590aba0d64116831304321a0a116c36306ca00fc07280970272157c00780070ab2157425284e12326093c17786830d0e163c17b83190092049c13340e5812e023401f855901ca08b4279894506720862279c00b0182001c5ec809f14ba04e40968b228923002c06088a310b20ba60848bbe845b039401f822d05de137c271848905d20d6c452859c8913) (ReplayFast.packedGroup 6 0x32720dfc30d1cb9052e0a58a7a83130d2c1a7417d8c9a17ac2b3861506263272080c0ef0251030e10b8251208102ae002878c808b28cc0d84043853236b2004c0270f4a126c7a08009031204cc08a40098012044c5134009804e1eb436e87a509361e8c38186e9005a0014004857b0b063d440d8847307ae011409981012436010c0028dbf0ff62d92021c26500e2010c0ee8e891a5209bc6ce40458f5a1b743d3877900b6018402f83c309de13dc3d187030f4a3d0409981012436045c08a82fd06520644391817c8013009c3d686dd09361e947a0802d081615ec022805b00c20efc02f840d0b0604cc08b8115065206443988f951e2a04cc3d18703000a00247a881b108e6040490d9107055e0bf4232817d0a961dac05580bd17f502ae11981330f461c0c3d387c30f4a1ba401a80c3089a458402180ed0e2a08f40f2928d206a16ac69340458af6009c3d686dd0936114c08387a51e821ba40138133022e045429e80ab037e10641d58437008906fe19487a10dce35dc0c84185840206fa045c44d080a10040458f50812f001c046c185009901e615982c1127100fe01f808d012e01e412984e10ab215441f4d0bf0b15032e4ba88a1014e20ba04bc0cb2562025a158c559163d025e04b80cb237d025e15880cb00f2023404b80070ab2002c2ae82ef04a6113c1a8844b017a06c40d7822b0577001c005809b1172235c47e82bb10490ac615882ee86cf09f430d42b18016025c10e836701820ac40658079011a156412983e90896163a1f4c0070ab2002c2ae81af07d2026c06f844f074606c410891a087d3001c2ac81b102a90d9e06592b0856308ec46180cb00f2023404b800700160bbc12983670892111404d82b105d22dd21b3c21d0ab2194c09c429b8ac637fa065c367043a025c005855d05de0d2414d80cb142e13b428683e90b8e303a1f4c00f00162a1401f84931186054467f8e15005601747bb423b918614aa065c09706ce0874177834900f2023412980070ab2002c0db80cb0892111404d81b102aa0ac44618b7505d234e20aac219047607341c888e302aa0f841f28c2687230804606423b989e311491e8b7481970a6c04b8367043a0bbc1a48079011a094c1d18391019610d42d083fd043a04e4056844d1141032e04b808d00f20d9c177825305360e4410e80cb0272230c22689750b423872065c097011a01e41b382ef04a60a6c1c8821d0692032c22689750b423032065c09706ce0bbc01f8079011a094c14d83e90476175c21784511062101c03780cb0dfe1f6411d85d7043a46c42ee857924f90fa61d185d7000e15647a8903f236245d21c8c3a3043a0d2444988e5015a17349138bf486370ea409f429b812e0d9c10e82ef069201e40468253000e1564005839107d20c6c223844f03620e8c09c809b04320a6c4718155121a073491e8c0885370ff44ba829b10610c6e10e8349000e156400588af11da25fc20184490362026c41e831b00fa2dd2201c991015a100a1f4c21d06924154225844d083626421c8c079011a094c1778367012e00fc007800b150a0e4422589cf09210e4610e8349000e1564005855d035e112422381b1013622bc476883d12fe029403e81cd12190d9e03c808d007e003c005855d06ce0e4454282ef04a60fa426a890687d30bbc00588d7000e125447f89cf089223f4412809b0b4201f41f444958bae102c248c3a3236212fa1c8c08d06ce235c03c809705de094c1a48391089a113c22488fd120e23fc1d185a1086b0ff421a8ea508263a5221ac41508223aea1c8c3490722415447f841b8272100e1d183fd980e303c2078c088723209446b80070ab2002c04d88fd00fa2dd40d8831b80fa478418d436780f2023404b855f000e1564005855d036e08ac125824104520d641ad88350d2e0bbc04a80d9017a408c57189cf0b16026c1c8860d030e49ec0db8c01246d0d5e46c884901f6239a193c1a7035621120bdc17b24be17e449142fb85923ff217bc33524f10b962378dce84871b1436389c4839f0d7c4ac417b8bfe497a0abc8d705f623d204ec9190baa23d203cc09d00f20b1401f904305bd03961fe809a813b00fc03c914101ca410c046809d06ba0d948ea82a7024612d425d82ef02ae1a9c24a848d1101055e2ac855d0bca345c2df409d82ae15742af807905da0ccc34186a70d0e0cec072803f2086023404b80070ab206dc32f8efd0486060c0c381490a1a142c17285bf013a113c88085911e9e034421483a305ce073c20d817b131213ac1398878839f06f40e742e58ab220fa121c00f000e1564005816d04860bdc88042439dfa22020fec53f0325055e03c803f2086025c2af800f001615741ac82a5054e048c25a84bb05de07f418683190d0e05b4288824302ad07f603c8359054e00fc15284b505de12ec09190430abe1574340868305ca14440fe8243889a090a0fec079054e00fc15284b505de048c821800b0aba055e0d784490485039601f855f0aba06dc32b82c30d56277413f863906261a0a03cc08d000e002c03c80e502ae026c04f844903fa10a43b4803f03062b641ac89eb092907f601f8079000e023400580e502ae026c22482ef09c6138486b843502ae00fc03c8007011a002c072809b08920bbc27190d709c207f42a08079000e023400580e502ae026c0c28097007e)))) (q (q (ReplayFast.packedGroup 6 0x345c177465d8d0e0e6c01f8513050a053447c84ad095e10ec154895b125218946f3452b807e0a140a686870736144c22f894b0ab2001c7a888f9012a38041d88943127e0bbc1c084ab1b2a160c718439b807e0a140a688f90d0e02542af800f073614ac1d885130c5b40541774563842e237c6978de104022da2295c14d007e0a144a3894d074a24fc1cb8dda8a07085c46f439b807e0a140a688f9245600fc142814d129a23e434380950abe003c31d845507360ec428982ef201602321cdd2851b41053604a800b0aba0e6c0a6867b035d05361cd814d0d0e025432e803f0abe003c2ac8e010a2611b4295890f0cc6242c28184e50c160bbc34f84470c59140e1cd8903029a157c31d85031bcd14ae01f8687012a003c2af851308da0ec4177900b09ca02321cdc687012a197401f855f001e001c2ac851308be3d44295839b1c021a3c1d882ef20161384046c0070ab2164404682408737157c01f85590aba0e8c2fa85610ac5053634380950cba00fc00780070ab2002c2ae85130736117c7a8852b0d2206bc0a6843b0df618cc68b414d801602542ae86870736197401f85130ab2001c22f8f510a561a440d7923f218622546798c03029a04e4438844d011e039a348c03f0a26117c700922b0d1f23f4480838111f50e6e01f83a50bea48ac481839b11f519ee01f86870a260e942fa867b012a06dc1e586910a7a45bc34786450806085c10092948d2300fc007855f08da0e942fa81b709060a0c33f8cd28d1f00fc0db853d22de1914201821713dd1a2647f8903072e23ea343c5610abe15642ae8689074a158c3434689812a002c2ae91870cba00fc142927b0d0e31741a686888d0f0254318865d007e0a1468485f51c8613fc4a846318abe003c005855d0c6211c204ac65d007e0a142af800f0d0e49ec342809522ee376c2af800f08de137c01f91bb22e21a2635d828d045619e648789050cce23e204ac6851bba49ec32e803f050a19e44a885f50d1e0254344468f8cba377433c86850d1e25a493d803f050a25442fa8151000e15645f5834d05de14ac26f84b3133a0aa41c089350b02076472f8ef11a211a3e93d803f050a1a144a883a50be91a26146822b12091a1e32e803f050a1a1493d8ddd0d0e254428083a31a111a1e01f83a30be91a1601f85148d07251c4cb866313291a0600385591ea119fe908867b836e34ba33cc4fb0a02342a33bc5830be919d60db8283007e0a142fa8089122519ce19d87108cbb00fc6d146578abe003c80584af0ca73f6409446459bc23f4c67e43c782261d22124c3d708e60f1c78f8f6e84530e941d184930816444210ac24904520d6410a4639897a04ba31ac06717a918b62cb8752883f107c17746199812088c6c346139b12088c6054607889e02fa302d139025d180610a9233042d17fe0998b16816702cc84845f9a1da1a941898fe88beb376c6868cf68bcb02d402645e3852a1dea2eec0190db5176e0f3801d13fd175e00d89fe8bab0d6c0fa45d38aa212341c5c38b088a0e8a2e3d049100240ca2ddc56907d116e6002802d1ea116de3f1826f0e1516b601f8fb48b5700fc88f45a58aca17847ff45a1a2ca295c880459f80d628222c3cd3d074515b625982ee89631e4c25845538b0230c22a5c5811cbd14f61f782ee8a573cf467a45278b023a1a14ec29d03b5147613b8a288233147402e81191806302c0018bbe8a3b33cc62c8cfb000633a21c8cb2507222f7213dc27b05d90f761ee85ac8a23428c348450b891a3d4209ac251026913ce6a28cdd1ace02bc63744eb8aca2dca26ec02b00662caa26ac50b2375133e00a89fe899711dc27e9102897f1b5436e877909631e0c8414353866a0d4a24ac4e109231134177447d85a201240a241918a7a0642232c0690181079e129802d8ad200b2023c0470d41045e0f3802f022d079e0f38bbd004a2aa20f3c02b0052079a11ec465215d079e0108abe822f00a40118aaa80870a5c1cc40378186013a016c11703ce00b401b857d0af236b402191c518fd00b601b802d0479119e2be8e8288c315f465844379f7e288214cc3e11de108f62be8da483cf00dc90c4117806e37c2082ce9b0209010e01b802d1bd210dc01b83a5096e010c21b8491006e159c1d28493096e045c0f38ff70eaa3d0401b87e315d9079e5868e8f004604cc14c826f0fed045e21b83a508c212dc25584910ad6159c1418107006e0aa4021811708cd010e14a8042822f09c401a83a50926041c01b802d1fee0e647d78a1514261d540ee823d08fa3d0492483b50262050c3c48117055a1d3401781e6892315ac01b802d1a9e34841d284b70b02356221bc437052a00dc6c144658e863c1480d4437806e37b421b8037005a1192233c567006e00b473b83a504de0e646d5849304be07740178755140a4922232c56704de37a45ab8f93074910fe2be8df0886f00dc2b58d21006e10d62be8d5488370f5c80e44198b2242dc2c5440d8bea3012203c3dd20a211cc2d24405847e01f4934440396862da416e8b788803117c7cf43fd8b921ada0d5c0190cf104de0d58136853f0acc14f43c38ace339a112c22504310b9e21682e6877f1d74083846682f711cc0bd43ab8ada18620fec33103f90d3e239843e841f0dec107434b867a181217ec0ef2309094e00e87fa823b15ac08e41e58ace) (ReplayFast.packedGroup 6 0x60416e8c151c36017417784e309ce0e947a885f51bee000c81b83f7027a2bf20c0c07b02b610ec0a8803f050a254411588f9030213fc95e8e288303184c70a415b807e002c2ae8513230d01ee07b8063007e0a142af800f036e402c177815b0a2a0ec420e818111f201ec137823b17b901ee07b83b1088a112401f82851056250c48988f9049e21dc932807b039a2dd20c0c151007e19da0adc0f70abe003c80582ef088a00fc142800b0aba06dc8c3846f0302219c1c1839b02b61b3412782cd2316203443b886f232a19120adc913112e056c48f438380c600fc14281b7070634fc69a850112a10e6e137806281ef03dc1cd8063007e0efc20a82dd1c220f2c60a4415877e03dc1cd8bd119f20f2e20983aa81ef03dc1dfc39b00c600fc11588ff0756230c1dec3cb182903de2ae800b07aa03dc21d855d001606bc1cd803f07e2112c1f783a30bea08ac1de81b7042e0e6c46b83ab082a0e421dec1b7042e0e6c1d584150b9a0e44476439b81ee00fc142800b0aba06dc4a3839b035e0f5411588f9077e10ec1f883ef077a140a21dc03f0abe003c289900b05dd0ef60fb83a7001615740d781b707e211341f783bd09410efe0db8b9109c614f41f8844d042e20ac46f83bd81520e421cdc685001e002c01f8285000e0efc44e894701ee254421d84e307360bbc11588f9015a1aec31984a9077a345c4a144a98c3231121cdc03f050a003c0058007077e2274115839a887700fc142800f0abe11c419143bf807e0a14342895101ee0c4c0c0c55f001e067c090847081ef00fc14280f7030210ec11583bf128e490c34289511c52382c2808cfe877f03dc1df83aa887700fc00791330252100e8778126877f018c01f815108060b747088c15257a0efa201ccf917a2230c1dfc41311fd0e6e01f8285128e23e492185d8830303dc01f8285001e001c005818107363e0c1df868512a10efe007800b007e0a140cf8007113a251c1df88f9015a30545e8850118110efe276800f001600fc142819f000e2274396822f125204242018063001e31841df8bbb082246ec62f440390ce060c43b439b8302067c07b8063007e003c1cd84ed07ee100c1178151052a24bc44c815b19f22f4468284110cce17d449e91bb0875100e1fb800f0abe13b4238819f00c600fc0a8829508060b743338bd101ae43bc4878491918633fa201c3f700c6054414a84ed033e00fc0078e11182a341406b815b0552228c8dd84110be90fde031803f18b20b7464d439b833e03dc1cd8bbf0d0a263c456822b015a24121cdc0f7007e14541cd43cb85ba2f421d5c063007e33fc16e8e28845f4754117439b8302067c01f855f001e11c44c7885f115a042449a91d521de08bc4de84a91209060607b819f007e145c142818106472544189c03f05423ecc68242a193fa00fc7e74181807e145c031818105ba384470d8c9b182a13f40c588ac8303054401f851700c633ec6828c5919f22f4427d8295131e22b449a80ad23aa479a07bc03f0016157407b924a829b45cc36b40fb928a04e455c40f78aba002c1ea81af0ab203dc1778a730a7a45bc225844d030203ec22f858f000e01342ac858b05923d3c8cf888081f7001c177844d009a06dc10b83a3089600fc2af800f1fb20c8c85581291a2e0b248df8f4f0d6a19348ea81390d764a4c4a28bca81ef157400581af007e157c0078559036e03dc241846d09c2186c30a83130d4a09f42d982cb237d03de1d1803f0cae03842fa855100c6157c0078007036e0a0c07b846d19a6139412e80f90552475431d833f054a0b140289047111a2b5207cd27f125d03de0db82830aba002c1ea8551035e117c27088810302060c1fb83650bd21292070c3a30aba002c1ea803f050a003c00381b7127e3e0c4a380e1050619d44898397129a117c07d894a81c300fc142855f001e1564241846d1296138430a8ad9012b03e443b4063829a0a343438095007e157c007851301c2107c80581b700c61a1c01f8513012a038420f800f0abe11b424182831c020a14003800b054202d431a818107363e0c48980f710ed0e6e0318687007e144c04a80e1083e38040038635030206dc007855f08da120c141867f0806245c439807b104d0a860db80630d0e00fc289809501c2107c007855f08da120c14184e518961aec09482a906de19fc4e68caa81c3018c007855f0d0e00fc0a6821d0a2611b404a855d18ba0a1400581af017e19ec226893f128e25341778397090619d2031c14d043a1a1c04a803f001606dc289845f00c60f2c15080c1017e11342488b91095e06841ac835b152e0382150c28d0299096e4a580fb1225018e04a8687007e144c22f800f029a125437d82ef095e0aa4255855f2016002c2ae81af073608741428559036e10ac35d852b04b617a42c88563016a0d1c2ce806303e6060417683ab0541167604a8687029a00fc289839b001615740d785590a56087424a82ef095e12ac215825b0b22157c007900b08be06dc2a081f506c616722b1c007001606dc6b2804d0ba9096e005835d04b63592295c0950d0e05341cd84a4892b157424a439b8aba1384177839b092b167c146439b843a002c1e58495017e0a320a6c095007e0a14005855d036e05341cd852b035e1974270853d22de158a32ec14d007e0a1400580950aba14ac0d789550cba)) (q (ReplayFast.packedGroup 6 0x2cc35d895b012a253406684550c560b247168928819b02cc01f86bb012a012c1d38285128e01ec066819b01ee299c6e940f792b6490c2e485a312a50336059803f0d760a14025894701b633440d08341248502ce310803f050a012c4a3809500f6028c2af800f000e002c031895b0c82038419e80f7023e3e0c06680b31966168c415815f117d033601f828500f6012c031895b012a25344a38535014623e4921832f1e2e20443cf8355127d018e01f800b0d7e48ac336404b812a01ec01f855f00963b6c320922b0d7e0d141a487008097036c01f8285012a253403d8063001e001c00581b7021602e405a833d01ee23e441586bf023e08e44ad8f830d860cbc06682a71b8a0b2416188bf0096255422a891300763e941358ada819b00fc1428095129a001c005800f021603dc08f8f8309a201ec05c88f9067a1afc4ad832f0a6e02d4415823901b6028c310893f088200f406686f7026e20243d786b3094e114c278851312a1042e06d803f050a02544a6807b0146003c003800b113a14e408586bf12b60cc40fe8737102604a4310822d1e2d04a60078ff30551042e01f8285012a2534007800b000e227429c80db00f6028c2af8559063a0d641ad833f0676064c47c834901763e5439b881302160aa4094843b0a9a11c44a8819f09d216420cfc07b083e0c4a085c95b0d86253429c81a7007e157c0db862118963c5c2e589530b12324445f827f0d4608dc4898ad71a99036e01f8285012a157c00780db0d0a45dc19140f78552157c317833d0c760b2415240e1801619cc06040db807e002c2ae80db2496041c01f828500c6054414a89290552025403d855f083e312c16484e9054a0cf408540db820e00fc142806302a20a5449482a9012a01ec2af800f08da036c20f84e51895036e007855f08e201ec005855d035e28bc22682ef0876038204ac03f050a025447c807b0ab2036c17780f7089e03640c0c2410b1d03de01f828501ee251c04a88f92456256c03d80a3001e001c0058a2f017a20ac0cd851f0242168c45f8f8302bf254c01d85c9027d03de06d82ef085e00fc142809511f248ac4ad86c300f6028c00780070016107c2248447088a171428a893f1056254c4a1889d12a206b4123851b0a7e03dc428815f1f321b4426c86f712aa3e5416481fd020e3cea0afc9430ab215740db806f00fa105c10a88de81ef06b426d803d0a9e1f546fe40db807e0a1404a88f909c61384046803f050a001c005800f09c63e0c04a88f92456256c06d8929065603dc2af84e10c7a137c6e7846f01c2145206dc03f050a025447c833b02bd025603d803f050a003c003800b0aba087406d919901820d2405d815b09c6137c7c1894b02be0d640c082a91a7a12bc04a84248303036c03d821d00164664060815b02be0d6401f8285000e003c2718f8309be252c05d83490aba12b40dd80958a260f4c54b809482bf138417f84e10ab212d46e2859082b70d2417740f7820e018c01f8285099212cc25a84af09be1384289868112aa24fc4a8862501ee057c0ad8d151d2213fc743415f9a323acc27f8ea282b70acc1d4830481ef0a7c6d683a91b71036e01f82851252075c0a8407b807e0a140078007001601ec06d819f04463e0c44e80f712520424115815e81ef088c01f828501b608bc47c82a901ee056c49f8181000e1564005855d08d60f4c0d889430a26117c20683811295088e06d83f702b6060407b8063007e054414a838304560eac111858311ee17d4154841d06990e0e031803f0779057e47c8bbf118632520adc18100f603dc01f8285001e001c0058fd9064e0e940ad84530c6213b47008383129a22744a1810b127e14e421c807b007e0a14003800b001e3e0c26880db00c605446468bbf18b22944019805d0db21b543ac871d1dee057c29491a6870700fc1d2927b0be9042e00780070016042c7c1415b81ee0e940c0815b0855081e2af86510c7d068e949820710b9036e03d800f0ca6060407b80db083a15b206dc0f701b6156458f842b01ed036e07b807b001e0e0c09381a306ba0d6c00381b703ea013422480da870703dc0c0807b000e0e0c224844702b6013425d91bf058a3d3c1ae8dc4870703dc06dc0db05dd0606115818082172534085889c830303dc0c08428849f3e0c49f803d1055060612780f70d0a00fc007842d030246ec35d424f81ee111c1278449007e0a141c188f901ba256c4a985cb181d0e0e0a882cd8afa0eaa0c0c24f00f603dc2248007009a1a14031803f050a0c4c0c0895110be25a441d803d15f9093e03d80f70892001c02684470ab206dc0d1835b06ba416a03dc24f2266157c0cf812106961904848807b00c605445e88d03052e124447b424f80f603dc127822b17a20b3420e8cff0af633da166c03f1a0a0544142800b0aba10ec1668dc319fe088c33c42cd82a2138c1d282a18b0633da127c03f050a03dc150822b00f62f4406e8449049d0a8611580f70d0a01ec031803f0abe06dc0a8824f0892060467c8cd904de287c2e783f7219a19da0c0c68517a20c4c4568905014a20ea03dc06301ee00fc142815100f6060434282a112a20b747088c151c3600ac127803f050a25440038559088a25a40d8897d1bee0e0493a424f85de109c27183a4830301ec0a88063007e001c2ac800b0aba056c21d83d307ae) (q (ReplayFast.packedGroup 6 0x15640cf418182160384073804b001e15640c08f79033f066415282c90b21060604e80e702160aa401f855f0a1e44c420f410b813a039c08580b5034611240038051074a15642c8815b03024a640c986290337232c42e804112c9064e2af800f0c5906060d18ac082b7157c320865113c5042e073800700a2027401f855f0ab2002c44685910b1e042c05d81a32456190456485791599042e223804b007e157c0db81990d7e0bbc320865502be0a0c81d40e7a37e111c04e824481bb157c32091e3034502762ac809d06020ac404ed031013902ce2ae85590b7e0d7c5e9409d813a1564003804b007e003c00581b701660bbc22384450892013410f858b01360b240fa835d06ca069417590b88167042c26f84e10aa202cc04e8559000e45f401f855f036e03741d0804d012e1aec07381a5063a0d6413e861b0d46220412185590abe186c025800f02ca06d4237835716ae24044d389a110b624c450082350c4a1faa073c03f0216156427080dd07421aec003809d0aa2013407381f1012e137c059917d0abe003c0db810902b60d6413e861b030244340da846f0605060626f888082b7012c01f800f000e002c1769109061605bc04f872f09564272084c04b001e002c0b683470325037608584df09921544059809d0ab2001c8be803f06b60dac7ad80b90596069435e81f301d604240af811b09be1564270855f0c36154421580dd0956099a08dc8fb109600f441240dd844a0a3412e80dc8217154404e8f6a8113160c04440b3813a156415486370b16111c1fc409d8096003c003800b036e027415491d50c6e038408580b3058a07d415285e521ae066a059c09d02360aa204ec00702b6080c0ad8181013a0874025803f0abe003c003800b016601ec2c482ef0c7a138c35f85e521ae293c0cdc359217102ce2ac83d102b602cc00385510892050c026415b830202cc04e821d01461564003804b007e002c2ae81b70336138431982ef02b6111c2228449033246fc0fa92510c9a0d942df809b04fe1a8c1758e23039e209c4fc892506be244c49388d90cc610120cdc0b304610606059855903360bbc27081811cd5057e584815f15bd064e0bf82ec8303066c059818106b20bbc27190d7036e09f417784df09c622120c0c19b05de138c0038051016607c426f82ed0912066c17784e3000e1794025800f1ef2060405b85090849060601f84c718ba143a059c04b001e001c005835b06c60b2405c80b30302066c17784e301db179486b90b88167064c16480b301da218c42780b910a20d6c01f855f0ab21af40cd886905de189426f885b05be0b2c426861b04ba17f473640ed8592156407685908337154421084c483270b241ad8181807e157c5eb415f96122ba455f40ed81720b241b1835b013a087401f855f0ab20b2c2c5807b0d7e0bbc31e84c909be186c351815102122c240768133191104261b1803f0ab20b242af861b0d4602e415689391252244449e893112760bcc2fe86630a4646b2076c03f04b603b44888927124a0a5414b866319ad03b612e8804813b02740a840e181720ccc15240db865204247e692cc813b160c04e40cd8af62b9a046c1b70496023416481f48167275405940b7895645c2059c03f0abe138c16a814522e213141ad8bd6813b054404e803501b6028c0258149007e001c05988f911f602dc42585e509b6056c44a84e109be242448082c1146e243c8ad87330f8a1e14325847f076902e601f8180816f028c0258149007e001c27182ef02b6111c2228449033205ac0b18907009e2094175890510e20cb4168910905e21dca059c007016e0134818804e813b036c01f855f01da02742a884470842112426280b92456090431e82d501c2223405940b9807e157c47c88fb11ee209452780b305aa00f4425409d81da00fc17784e302be033462e84ab013a143c05c88fb109623dc5848041007a22e441282571e9e06061ad836305d502e601f80b9160d033617784df09c613842af8559036e03320afc2ef09c203b406d803f0abe18f49158a4f11f103b601f82a90c6e33c4076833305d604de1b182a481b70b5c06d82a90c6e33c4076c13723aa0aa431b810b007e43bc17784c909be12b4076808d0552188447d8909109620941608441007a1e1a076c0a30096052401f800f001602dc05a80ed11f6243c44a89011ef205b4037808f22b6143c47e868f0e620eec21c85210f2a0f9a09bc2a90c6e042c310803f21de028c0258149000e1794028804d0fa2112488089091096243c44a84d70582456c91486488217156427180f7994a0bba06dc2d7013a012c01f855f001e036c27182ef098213142238445089203dc47b892b126e24b4414922b01721b2431e893d1ef2226416a853f08be00d42d7893081ef03dc64640db85ae027464680db05de111c22480e101ef0a546ed40e1800e01342ac818111ed036e16b809d191a138426f80db011a23da06dc0db016e02d442581091129036e2af80070ab206dc02680cd8a82023447a861b011102ce57f829515890276025803f001e001c62e9171084212ac1a6850f09c60aa47bc80b9016a179447d884b11ee209401e8b08812b0274493404b82a20b34025407b8016111c303404b80f600fc142800f012a253406d804b074e02cc35d895b019a0384494812f0c5649ba066c03f050a) (ReplayFast.packedGroup 6 0x2d62228447011200fc2ac855d101a182c3a9408982b6001c05a805103e603dc01e92250aa2012c1b4808881fb05ec07e891a811300f400380b500a206dc07b92250096157c00785590202049c8be84df096a12bc6e283592512186c0a8808910d502d60ac84a5007a003c7e580b5024e0b7c0c6c2c50741056607b8551007a012c0078007031a138c259804d05be05641d0418d81ee154401e804b074a056c0c4c2fd0855056e07b803d0ab206320acc2c506d2049a07bc55901ed050e1ae836505d50446901835d05d5042e01f830705d503f60bd925f0bf6268205dc1b70b1a379204ec18f0939025e4d4855f0d521904499803f012e25343338e6f1bae0a5466b40978abe1aa4320804b02c602360d18c98807b012c0a480070ab2027401e808d012e0b442a6810b01fa02ec8ff8143036204444b28837136625e4474843d00fa05640b581691152220c94585290312028c052822082b30b442a6883712f201f4361843d035a002c2ae83d31352478429887970b4d04468ff855f0c820b442a683a5001e056449e898712e621044798439099a01f4088847103510446025814902d605a445a888f0a72044451a90b482b347fc2af864105a215341d2804b02b618ac0ac8169025a123c5b341598abe003c238815882b714dc3618559000e06c40258149001615744958829125a23742668439035a01f485a8875032605a43cb83d323c1050e04b803d05a2050a0acc49d0c56063c93540bb807a025c16880bb0287050c085803d012e0b442a6808d013a00fc2af800f099213a480584e706de427452c876f12ca20dc4d989ad133224744d48441035a1b0c32385190a62431a05dc0fd007a025c168854d013a0e940258007001615745c38f6d02c605a44f980bb07a627ec0a140fd821600f404b82d10a9a023404e804b007e157c0038559001606dc0ac80fd24663db494480c302864194873861b0b3613241b786a30ede26bc4d6891d0ee21a520acc10b007a025c168854d011a027401f855f001e001c2ac844505de1324274900b09ce0dbc84e8f5114b21dbc4d4861b12ca20dc4d9894d13322a3422087dc81fb02342af809d0216190401e809705a215341d2800f000e15640d880fd02b611cc1a7846d093a067c29081bb02b220b44148439070218ac1958a91034106ee24e893d12e61d941c08e3d052a32d20acc55f0c820e94007847308da12741a78159125224fc19581ba82b30d3c2af8641074a003c239846d093a0c940dd892b0c56056414a8c98837714dc36191470f0a10f40d68521070206ec1b781a083770b5401a83b8834315f44f3419f811a157c04e810b0c820e94007847308da12741a7803d012e0b442a6803f0ab215744af892d105e250c4c384410c5606b43ee876f12fa0bbc28783b111fa326414a849482b700f404b82d1011a056c83289a682b7042c01e809705a2056c0c9d0651261056e07e809d021600f404b82d10c561dbc0a141598c5607a207ec08d0abe02740858641007a025c168854d126626cc4a685a7106e259422089790ab2001c0d881b7069e14841c0815911d2094479b8f8101f9056636181ad007e01f411f82f5172a2d745cb86ad051d042e01e808d013a157c076c2a921ce18ea04bc2df21ce00f2046c03d013a039c19f808d09d200fc2af8096811b00f404680e706b6001c17789490289039e01f86be811b00f404e803f0abe0b4404689e309d2039c1528fb081cf00fc2af833f012f18fc35d408d807a0b442a88142807b0274085803d0892025c07383390119039e04e803d08920e94177842b012e03842af809d0c82042c07381b7007a095c0fa80ed000e17940d1818102130dbc64c40978216039c0db803d04ae07d422480ed013a012c01f800f000e1564005855d05de05640ad82a9012e0bb408485e502e605b484e8ee7063206042e183e88303056c15481a3000e15640db84e50caa3d4414181808213095c0d291dd044e04220adc55f23f1025e0ac803d0892042c07381b704ae07d404e83a500960aa404b815a8303099c50d8cd5133224c431589a682b70d1c0cc842a82b300f422482ef0216027401f808d067e081c35d408d807e157c1528fb102b61af201ec10b01ce027401f855f000e01347a7835d23aa413c08580e7000e01347a7835d007e0d9417591d504b208cc04680ed013a1af40ac919f00790566003804d001e002c0ac815f049e09740a88ddf1bce3e6c644415982b223dc495884f125224f4414893708820ae419082f30b963c4a01ec007009a244448a884d104e00f40af410b81ce027416482c5007e0d6c2af863f0d7a0dbc0f98afa81db15640c08ca50302157c04e80e703260b1431f82cb0216003c238804b0a1211b41d281b7084e0bbc24180ed02be40ea076c0b906c6012c0078007001603b20c9c181001e02742af84710096142407383a5000e0e84807804c8303042c073809d074a00fc003855900161574164858903261114224804d1e9e49441b285bf01361a940598ae50b062c3a085c09d01ce00d408582c90b12064c7a79251088a11241b2803f0aba15642df86a5000e002c04d80b3030e04b45b9410b801e02742af8471009614241d28559229a162a073c1810216039c04e819f03420b240c982a506760d220d0c09d0abe042c154803f1895067e08580e70096))))) (q (q (q (ReplayFast.packedGroup 6 0x6dc0038f51050603f405a84ad0176099a067c151036e0a0c14b80bb122102d60a885811c55029e0b488808147012c08080b50146029c2af863f009600fc007800b225205b47d88359030d028e025855f001e002c05140b5809604042af800f0ab2002c05a80e1055247540b6863b02fe0cfc44582ec816b012c0808037074e157c007800b036e068c31f80b502da02e4894836f197632ac63c826f1a4a334a05ac55f034600f40258101006e0e9c01f8559036e05fc0538fb106b609f430b8c8d006e06dc15f8cd2815b00dc1d381b71005029e2af863f0346012c080810881470384154816d0c76061c19f8136812f00dc2af800f09be0b9201ec03f007a02d435f408d812e26ca01ec08d007a033a04cc037074e06dc48880f91c9609bc6b1408d811a02d401e86cb0abe0a9c15281250c75023605a8111007a012c01f855f001e1564005816d06321a8c177808d2202186c04c82c3054e12d415240998ab200fc005800f009604440b683190d46157c30d808d09c613242fb80370132029c06d81230146264c31289968147035c05180ad045603da091c8b10c4a22d206bc31f009605240c8922901ad036e4aa862512b5035e025814901ae218c06d80350a81035e15a864a814f00fc005800f009604440b683190d4617dc01b8149125e213c49c8929127a226429d8079014e151c8318732814f226401b892f0146029c06b86231051026600781270abe18f401f800b009604440b683190d460c9c01b85f71ea6054404c892f109e24e4494893d126224ac29d86c7228a0c9421987e70fe21b94404852107fa24b42d98936813300dc1d19191052a49ca046c55f001e18ec094812f06de02640464111807e35e205ac0b505dd03de48789090c4a23da05ac0f7016a00fc1ac86a30d4a0d741ad803d006e012c2af800f001606dc088820b09be1b34241810102464264287817306a60ccc19c80c105ce1edc0d1836f18f2151465d4123816a03dc025811109be04041ac835d06b600f401b855f001e002c0c3816d06a60ccc19c80c10f6e068c1b780e902722f32088c03f06b21a8c1ad803d0abe15640db836681ef0cf401e8345019f157c064c63d1db502d601f83590d4600f404c82ee814b25148d040998abe15642738766807b00f43268eda811300dc1d1815f01f22b1201ec1b70c1a00fc351831905de13a42728880806f012c01e8089006e032405a8037013202240db80a50c1a00fc2ac855d088e11142df838d0d3d02d601b8007014a00fc2ac85b5062e1a8c05a82ef0892013410640b5811200f400784e10c9e1962052c037011200f402580a5016a203406440b5806e022401e804b036e085c05a80c985de13841d28188816b0264003800b088a4982052c0b5101a029205ac03701120b2401e804b001e0bbc27081010256194471640a58132012c0038447088a11247b6815a8133029401b80070132022427082ef08920134223849e814b00dc0038099011213841778449009a111422385590016061c106809a813300dc04482c9007a012c007800b0aba040409581651c5a02648c392c2813300dc01e804b05fa0e942164037811213a401e804b007e003c00385590016157409a812105de111c2228449006e02640b680a5101a16fc1868110814b002c01e81350242012c007803702de05b404484e905de11142249235037e04b4003800b05de11142248099088e1564044803d0abe10040bd80f70c3a471417d4037811213a409a82ef08921114223803d0242012c2af800f000e1564005855d02b205cc01b817f062a0c6418880b3080216fc30e8b7312b201f201bc08909d20bbc22484450592001c00581b7014a061c04d8037028d029604482c9251213a41778445088e15642ae81b70b7e02943948212814b156404484e9026a0bbc2238445016a166c01e812102b211242178123000e45f4164806f028e00d4052882d106620bc41382f907023762052c03f035a029491580c9048e4252064c99f138625ac457897f0d8614fc3cb40a58192033c45780a5120d056604484e9026a0bbc2248445088e10bc01e81210ab2001c8be82c9020e012c01f855f001615740db830b02d24a241758a17160e0c741ae8339069210b48e284b91ffa163c2ab803524ba061c30e806f0d4a166c067899f138625ac4db88af120e20f426985190d8614c40d387b8826b022427482ef007a056404484e90592012c01f855f001e001c2ac800b036e111c22284490362013c0c781351ea6030c7b68edd030e02cc1ac8b7300fa256430e8a7709160a9c2388165025d01f641388d900fa245a09ac18f000e0564224804f0ab211140d88447085e00f401a808909d2041c0258149007e157c007855d036e166c40685bf016a0c647f1860d08da1a8c09a806f07860c740cb908b025e0cfc53480cf1356270c4b588af120e20f426686c30a6e02942a486fc819f128c2ef87d90dfe1e64067882d10660fac417418f800e0564224804f088a111c2ac800b0aba06dc04c818f101a16fc18b8f62831f00f4003800b088a112404c8447074a012c01f800f036e085c09680f70d4a0d64186816d02e2065496a872d16ea2dcc0e685b10f92241a07bc1b7042e03da0bdc007001611142248099088e022416481b70c1a462c406815b825a02cc5b94159a1d6022207bc0b305c1) (ReplayFast.packedGroup 6 0x236044804b007e003c00586bb0d7e28dc1518173025e12ec2874049806e00f42288049237d022e00580370aba06bc01e804b000e15640db8351089e06c405e85e10456030c09c8f6d011501e6044803d0aa200dc025803f001e002c2ae808f00f2112c0d7808d0976143c04e408d801600dc2ae803d089606bc046844f0aa23b5c0058037017a0e8c01f822b0d7604e48d0800b006e15740d783a304560b9c2ac8007036210c404c88ff0d1e2fd414b8c30813300dc1d184a9180e2ab404c840c811b00fc856803d0aa2012c007800b013901e6044803d0096003c005809f00f20fb41fd808d0dc101e603c822b011200dc01e809f089a04e42a883a30096003c00581b7014605cc046916f0a7a085c1c888d711c2208c4768211180e0c6c20640a38ab206dc04b85570b1d027e044803d0aa200dc025800f001615740d7808d013b05cc05c8146811b01e4115808f011200dc01f850f1ee612ec35d8945011a04e48d0408d8ab21294164808c80f3022401e803700961c647ee871100f203541ac821a8133103c1d48960811f003c044803d0aa21812046c54d0b1d022601e8037009600fc0ca811f032e048404485e7011e47941158945011a389a047c03f0abe413a044c1210096065c08f803f0abe413c0258195023e048404481b70aae065c113803f23ca054404780991c4e02741c2823b052e2bdc0f188bc813b243c32d88f6813300dc1d3803d001615744a284311186112c48788ff12061a240d784130c563a62047c037074e00f4005855d011e2514218844b035e0b9c14b8c12811f06dc55c8c5317d230840f1829711790226090804b032e047c0ca855f0276039c320807f044e0bb4044808d806e0e9c81c4089806e0e9c01e80070016389c4a2844f089648cc7e485e10112230c2be86891b7102260db8217001600dc2ae81af074e30fc0aa868880ff00f407187b0807b00f4044808d00fe157c047803d21ce227a047c07f007a157c04780ed007a0234044408f807a0b1c044833f054a023609e82ee81170e440aa88d6811300f42ac82ef09d2053a03fcb91007901e604b8037066a054c388403d807a00dc02580070ab215740db8079059201fc04780890b12025c0fa83a30116435c90182ef0b7a13842728655071e194417e808d114a102434680b312b20adc769408b80f23e9c045803700f202242c4808f05ee01fc0258339066e0ccc4a2810103460bbc32a8cce8117023c04b8007036e01e4164808903ea013407480370b12157417b803d009600fc2ac800b05d6442418585bd013e02640b583d50b82022a04cc037074e012c2af800f001604040b780e1239a068c32089452072334204bc03f028502260478079006e002c17784e5012e026406086510111026604b804b007e0cd4583810b014d025e025803f02c605ac6a588808113003c03c82ef09c2023c164868d02561394046800700a200dc1d192c503460224446819b253203ac24e824d251e467c3d9408f80fe01e404782ef001e157c00384e109ca19541c784710175023e03c808f0096059417784e5036e220432a8282811f01e47d3804b0202023c01f82ef0d7e025a047c04b00f23e9c01b855f011e119419d83431155025e272808d0301023e02580791f4e040403f803f011e0cfc17781a30d76193c64b408f80f23e9c01b83a704560d741ac800b001e012c0b6807f00f20b2401e80370abe15642ae81b7068e025c09c81b501d2023c13e85c3037a17a44a2887d0c3a4404080864d0551025e03c804b012e142417784e10202060204bc35d181e00dc03c803d007e001c4a2858900a2411c4468abb15622acc207868280ff17dc03c81b70506170403f891b04e609dc697407f80f217dc2e0808d036e0a0c23f84790a3a01e403f808d8abe003c7d3846c80ff01e41778037000e156427083a31ea2334c7394079814601e419e82ff007e028c03c833d0abe049453180a300f21564299859080f3028c01e80370096157c0078559001615740db8079032a04ac17784df096a12cc30a8283045603f4292816507aa0b9c0678e2a80f3028c025855f011a05941778079016a01e4051808d0096059401e803f23ca01fc880888080ff15642af8617006e0e9c1b7807f015a026408689ad135e24742fd8e2a80f3028c04682ef0992012c0b290fd007a00dc01f855f001615740db8283041217dc8b6848308e6440410587b70a1e47941b7815100f2025c3b091ed1969025e0a8803f013a0a544a689af1366198c7374079909e24e449d893d125221d403c87d6811b012c01f800f0016023404b8d4b02e1025e6718ef4811b00f42af80a3011a0bbc04b80b58f6e220204bc4c90ab2157c30b8037007e003c8f28097074e11c41b7807f016a01e44d689af1366220c48e89a90bf61982046c0a3007a15642af861705de023431f87b7095a03f434080ba811b00fc2af800f23ca025c238836f011a02d601b83a70ab2157c30b807f0f660262051c04b007e157c007800b014605bc0b9830b05d60ce419980c8814700f42af80070ab206dc05191011ea20bbc30a828301fa02d425780bb836e0a0c05d886a816b06dc2ac855f007a028c88086150506001c17780b5110200dc01f800b0aba0aa48ea82df095a1f440c6850f018201340d7808f01d102d601e80a322020bbc2ac855f0c2a)) (q (ReplayFast.packedGroup 6 0x3b62f780ac81d7005400940e784da33a2072c20105b1038e80682491f910386012906881bf272c03d40db8c9a17ac06d40dd83c601fa06dc4bd1895036614a84c2800f001c2eb40d7800e176a069c0070f35033e0038f708197001c39c40c9800e3dd2063c0071ead030e0039134817f001c7c340bd800e417205dc007036502e60038f34816f001c15e40b5800e2d7a059c007219d02c60038fbc815b001c79840a9800e3fe2053c0071e4502960038f8a8147001c7ae409f800e1fd204ec0071f6d026e0038f288133001c37a4013800e004a04bcee503a63fba04ac0070ace0df479a864d0bde414c25b8c910c7e1ae43388d6f0549023e1c58f5e811b001c792404d809a0e92045c02b1f8d0226239800c810f001c569407f88ea09c492b922080fb0064028813d0a1501ee00383770bd619347db855523a60d6c16282cb0c7a29dc6a386be80f3005c0f783a3010e416402780b114b900f6003803c807f193401f8c9080c705f413e81e4809b02dc1d1404b803e1e32024c1e3052a431201fc63f067e07b4152403d8ace1ce201dc00706f6421a01bc007099d003e8ef804c8017139c026400780f200f40058007089a013401d855123bd002e01f800b006e15740d7800f00f2012401e85591f92114406f80d9011a034c5b9822b23c223f201fc00b006e15740d7800f00f2012401e80070ab206dc22783510bc201ec0d880c311fa026c8f08b72801f012401e81b700de00fc007844f0bc201ec10b8288807f01e401e807f006e002c226803f017e054c05e403f845601e401e8007089a0134225807f00de012401d8551006e00fc0db890700960c741ac82131f5a23d40ab807d128a018c35d8139236248bc10c407d809220940d684a300f200d401e842f006e04fc7898139055e0d2c47b404b806e00f4225844d009220944838079006a00ec01f81a50d7e04e44a2813e801f01f40378079009200f42ac855d036e003c47e841700960364115404b80de06dc10b8037009600fc005812d1ea6260c04480bd02c605943324089a2f6012447e803b006e06dc91880cb072101f6037803d006e0f5c03e808d08a101f62ae855907ae16fc007800b006e06bc00381b11bdd003e0378079007600f4025803f001e002c0db859b042e02cc3528f53061a0d64096816d01b2069203cc55900fa163c03e8079048202640248907007600dc0258149007e002c0458825017e069435f8895027225141e7890e80fb01e40448049007a00dc005844f00f623fc05f811b15ee15f41b0407b807a113c01b804b001608ac2d181990179018e01d80370016156c4a24049809200f4005821d006e02fc031807b012d012610e804900fa2bdc0478079007600dc04a80990272022c0d24099807a156422782570b160b247a74095807a15642c7844f1119023e044807d2341022601b83a280fb012403c8037043a00ec01f88c3177e01f44a291e30d761afc1ad835d067e3d3c0d1863305bd01f64618049006e00f400385590016157422581af0362026203cc03b007a15440a282d50c11012601b803d0096001c005855d036e0e8c03c844f08960d442f081af1f92030c7b680491186055203cc037074600f401d8551007e15642ae858f0b1601e4226847d012e037c35d83751aea023406e80d3177e230c04740798ab200f42c580370746087401d8551007e001c0268049128a230c60386bb0d7e0dd432683590556089466940498ac2157c2ac855d053500ee00580370aba00f4044844b035e012c2278fdd0092001c0268559036206dc115803b00f2223403e85e10bce180415d407d91862ab203cc03b006e012c01e8089089e3f74005855d089606bc1d1822b05ce01e40248007009a09647a782c5059602e4218809504ba4adc4a3403b806e012c01e8089089e3f74005855d089606bc1d1822b05ce01e40248007009a15640d8803f0abe06dc04e8f6d0076162412c8f4f058a0b2c2f0836301722dd43528e2300fa185c48682f9018a2b2a01dc037009600f4044844f1fba08ac005855d089606bc0248007009a0e8c4468ab916222c5401d84111061027601e8089089e002c2258007036e02749198610813b00f40448255036e125a044c0790112025e01b855d007a11341d18559036e163c2c58257059207d406c80df0456251404680d3011f00fc04780b30d3e193481c8e26811f37342c18ea4811b00f422685590aba06dc0634089809214bc044403b806e00ec47f88b925422c442088b14807700dc0548859118e00ec57b4089806e012c7ee822b00f225140248089000e013457b408b800e0d6c1ae804d1e9d01e601f86bf068a01e2044c03700963f741158945181e00dc0258fdd045625140db8089006a012401e803f000e002c04683a31a2e0b240fa8365012e022c07283f10d4a38a46ff8e0b08221a0a045c08b047600fc2ac855d036e023c2de860d0d46182c442408f96ea0ba40628822811b00f401b8450811708ac08d40898092223402492b3006e012c7ee822b0112065c03c80fa811308ac01b803f0d7e251457b40798092012c01f800f08060402024c0370016022401e8049089a02f42a8844b020e06dc115813900f245bc1f782170722239444988d7103a23b203cc03d009211340448037001602f411581390746112c04680a48093022403c808b0091) (q (ReplayFast.packedGroup 6 0x362c18ed5001a01ac6048fc3180d0036006807300d601d404180a5018b00743c640a580d6029205bc37901d5029602e802b0dae3c0c6f580a51d8e3832052c3790b5a02362be8a3e80eb00ac03a801d0ad237e4040d27508e60e4c1eb8ef080eb017401586dd0f26164c84d8ea500ea39d2039c06b00e616542b28379017216b4040808380ba04aa040c05d00561b643ac810a80e7017401586dd0f26164c84d8dfe801b01ac0628081001a01cc0418c37189202344e58ab4811b0394597408380e60034040806b073a272c5fe80a5190a0f840418b1880e70034040806b011a01cc03589cb016e00947e18ab2816f031436b8f03016e044459640b78dae3c0c05b82990afa311205bc111188501ce61a8b2b00e630e2046c00d010201ac062808d00561b5c78186d90e8615f405b8111174502de4e581111d76061458a408d801a01ac015857d173e3a5c14c8ea4801b0034040808d1a350036040806b018a003405b808d023102de01586d70dba3c0c3c98127022202da093cb9921362e7a006c08100d600340938fc3011a0222093c00d01021654054920a821b11cc20d400d810201ac062802b0dae3c0c006810d022340243f2410d948a1d64086408d8bde0232086c56f0b2a0ddc2d680b9021715f47298ec124123afa006c0c50b2600ac36e8793213629143ac856f0b2a0ddc05c927508e64034006810d1c8e482413880e11625020603580c50102042c0888b8f1cf230a4740802b024e0002088c0c502222e345c58b29025700ac79f41118222309c615807387c201cc3c581278dda3b7a088c02b0dba1e4c6f5909b1be1042e040806b018a16540888e7318520de4015810b1d0a38d41388fef052e049c7434111810201ac0628111171a2ca401586dd0f26426c5c941118102044461283790b2a159405c85528223020403580c50056044479f8a450eb200ac71980010e0605dc13780ff0b9e3fbc8338131195a0a1c88c8e7e822300ac36e87931ce2041684d8e74816f15f45d140898b02311a040c08906f201ac040802b016e2cbc62087ef189a04142348087189104163f78c4d08e604140068c491dbe1bcc3ab410589ea13e43f78c4d07be291c524865f08e611ec0068c491dbe080437786f10dda1cfc3e6878b038616a41ee87ed04ea144205bc02b00d602dc5938b2d04de13f478787a30f5a1cec3ad8104816f02dc0158c1b04de11dc77c87050e0e1d043ac8105838203260e8825e810302241bc806b018a1b74082808117420e941d18b51174e13ac2ca808701721694214408180d6031400086ed1c0e3b7c0358e070dba1e4c3ab806b1c0e0f7c81e84732052000437684f909ea05dc3f78081035a1104064800d1c2503262698a99061e1efc30f80c8820b01ac0628089029a01ac06286d71e06000438186d90eb213f40888b7f08ee09bc082411189fa0004774870308ee0e245da81111d9e042c094ce551df104468358e3682170de404340c9a0d20eda044c06b011200ac26e8c35186e02de1ef84ca811301ac06280010dda1c0c05b80c917363a4c76f87ef07be3a7475080892079032627e847717323be41378e40816f031405b809784de025a062c06100ba31c205bc0b70056137461a8c3707be45aa05bce4116fa390c1ef8477169d021614a81da80d7160c03580b7010a3baa05bc5f30b320dec2d680cb0b5600b4085406b80d602146b940a58afa2ea2049c5831bf5021603580930109020e10080830309024e28687470ed23b540799166810b02dc136406b8b06024c035812b0ed20fd421a8093010a34bc0018c66810b01ac04980851a65024e2c1806b02561da41fa8747018a108c088837b0ed214340498747084604a2049c0a501260322062c06b02561da41fa843f018a04ac3b4850d00d6019c08981290cde024c04d40c580d604ac1bd876907ea0f5c04280b11bd22bbc6ed81e314490216912874480d73f6c035808518ba16640548a6680d7160c04280c50e8e108c6f480c5010a1d1c211850d00d6044c3708195025332340018dda818b04a40428c5d054102162c1812f025209b4091876907e60f5c036850d20fe04dc53985dd026a19bc08b81750cd2015c36a86ef010a020410080c515e904d609a8768827303bc07d41378ed21d1c222802d0f5504d69128a72825f10fc095876907ae404c6038b6d005604b602b907c825709b4094c0b71fb50346068800a824f159405c412584de0db2091c57d16e904860c28e1c816f160c05b41198b022cd2069c5811be902de06980d7087e02dc83f80d30e8a31742cc80d7024248941bd85ad00ce114c0a48119023e1b740fc8e448243489401b83a518ea044c2498c05023737d414e8c8a81a741fc62e811b0242048c21f80d31c8a047c80f857d20d209c46f14123816e41fc62e811b0242047c36b8f030b320dec76385ad1c89048605b907f18ba16641bd8121005e00ac5df85ad139647146088c05182617c43ac92091805048662e811b0dae3c0c2cc837b0b5a0e944e584930afa11646f884751c49047e012869c8237016402e8b24822315f473a410d8b023aba05bc57d016d042e2f985070b32042a05bce1506f616642d685070be616ac05b802d1bfe042e8dd85c68213016c38d410185ea110a07ec0550db903ee00c8012815317bc05440f989323dda07bc2770f21) (ReplayFast.packedGroup 6 0x327a034c583006601a4039c0ab1cb101a60899216809b01845e74043806601ac034858300d6010c019804d1bf216ac6f580391c1101a60558110809b022473c40438b0600cc03580430156164a021c06b0066044c03a40338b0600ca01ec29504de173c7d7825f00ee0282019c033001a013483f40339daa160c021808b001a00cc034808f06fe01ac01e907f014e01cc012858704de0124834805b166d00f65788df903c60e94249803d047a3832045c0430b0600cc0068069011e022c051801d017641fa051c0a90246016c05140a9804a2baa051c6d90e860ddc575818501523782046c58320fd010e76a80a3011a03242c18033001a2bb46f4826f03c6010c1cc80491bea0a1c64581950c71032690b808d811a025c90a40a98b2a159405c8ca68147160c76a808d001a028c05440b797162cec8e28b94815302a404b8de9019e2daa054cddb019e2da2051c05b014637646f4826f0b9e322c8e280d28147016c1ef8477207a0e243be87830ef21d6c051826f01922892051cfa91bb50236019806b0119024686b870f026207740818a610381023632f8149029637ac6ee8e0714f20402039c57d00e500ce2c1803320fe0e9476a84b7102900ce2c1803301ce0234048802501063f0c57740918216484a046c033011701ac2be8a8b147e02a2019c5830066039c03fcfc320fd00ce2c1803300d601fc03a803d0b26383406e8af080ff01ac6f5800d00d6039c0458b6f00b200cc03580e7007a36bc23b92571f821d6438486dd025201fc0e88ff6807b15f401e408b819e37e201ec5ed147e00f474b405d8ace00640224033801a039c02e808b09fa01846ec809916d202346ed803301f20a6406585951bc102364e583a315d6102c046408b89fa018423b81792206022c1eb8de11bb616542b283790b5a02446f2408d804a1c6a045c033231e1c6c3d6878308ae0e5c1c3400d811601ac00680e7011a03bc07980a3183a31045e4826f0ebe173a051c08d0226022c0028c050f1a487a045c00d01ce023404580f31da9022e035808d000a044c045805f1bd61e34088408b801a039c04680a3022603bc04583711915028e089854301563762045c06b001a160c04580a2811b19a42c180b7011a4854045c05f0116160483f8759005635c406f8e4504e23fdc0e98ee4811b01ac00680e7242a02dc05180570ad20ddc0358581011a029c5d2408d811a02e2051c02b0ad20ddc08682710b0215f451f80b901463b0a04bc097020b07640ea8398816f04540828c05001a039c05b8583180e302c26a9252816f485400680e70b0604640328c07016e047c04bc47704de025c1e087430eb23b4208ccc0704de046404b914307b61b7c0e881c08233016c5924115820a01ac6044105887e4854082805f0056025a082c06b001a039c90a865f14ea29e40808e070b0616046fc84d51c1d04061378477020a1d0c3ac91d9038607840ef8100820b1e0478281048223160c6fc410184be09841488100821b1b643ac865f1dc23b9412f826103c2077c14882f505c629d453c8ffa820b3c3c22c8389070e14b428d84cd0872141207dcaa513962e7a075c57d0b0639d2072c3770271032e6f380a91bb10216042854a811f0ddc07d40858aca16542f780cb0b56390a02ec06b200d00362c1808f001a021403080e501d6041401786d90eb248042be8c3b00ba0254628410581e22efa075c0f118322f0405585ab005e483c60b8b51183d039603080f101ca15f41b88c9481cb018401586dd0afa391c05585ab1c722d44730408f80d629aa042c583001a01ac047808501ca018407580250dba04140558d37185104160168005186e020461240eb81ca03ac0558fc3185103ae61b8ab101063092042c00d00d6023c072857d01d602ac71c8085074e102c741802b079103ae01580e5005a001407580811bf502160158493010a484c65784bd0a4d03ae03086dd0f26041473940e5822600b46fd8141078e2be42a5408f811200142be80750f1a3a5a044c1131d260504727400d8b06003202ecc53024a3082006c00d00d60174044921d03c600942f9808f0b56414c07280610db21d0c07591d9182d03ae36c8743097e476460f40e5978e036460d408980ba0034035808915622acc0308ab30be6023c2d59053155e2adc08b84be811301740068089011e4872044c08900c2017400680e5184a305c13785cf20a62f0a072c08900ba003460385ab20a630345a88bf9177d022602e800d0be601ac61a80e5011102962c08e6480bb160c052800d00d603ac83f805d011f16ac2b48bef011e121424082d305de179c81183a280bb00340358581087e16ac02e802b0be612fc086856713e212dc3b6846d0aa210a4847410d8b5617cc06589f1012a12dc8dd876d08da19f4272863a81d7164c02e802b0b0203ac0c586d70e1a0e9424984b70bfe0452075d05319862b1c04a80e104ee3302052c0a5001a160c075810c81cb272c072410d84d20214085c57d09260e946ff40eba0a641fa052c5830149039625b8c75227a11b2052c06b014a3f241eb89cb00ba00ac2c986dd0f26448c6ff40a5801a01ac015805d0dba02942f9907f20a616ac1d28493096e0394258811a81cb388414e8c92814b164c82983a5092612dc650829d1cad020e7e4810d201901d62be8e7a80e737fc6f889cb15ed)))) (q (q (ReplayFast.packedGroup 6 0x27c5df4075811a00542be812f00ea04046f840758afa2b3c054805b15e603f46f64065824e006c2be808d002a04ac0328de3087e047408f812880cb006c2c08acf00ca04940478af320be1e0c3e780751bd904be025808c82570234093801b0f19049e046804b0afa2b3c76a843f020311dc0808b7480eb01d47094125959e1d7c08e8dec822b0cec91d40a38bd6277405140e7803607b42ba820501ce072c0f5827a80fb07bc0e4807d059e474a080c05b1ef903f61ef8b80811f0234567808f242a15f470a80fd1be2000c2318c9481fb023c0468acf02020452061c0c30a15023e535857d024a023c00d812722a615c408d82cb16ae0a046f88de3011a00f408e8ed5023e48e407e8fc0824f15f4092808f0036046c6f88de3011a00f408e811f024e387c60882791c2d049e08d81250afa37c46f1808d007a023c00d811d023e049c094ce1d04f2303a093ce130ebe341a092c08f023640d408a41238b0615f43c68e46823b034405d408f8afa023c705411b959e0232084c0251629023e2be808d159e00f46f1804b16ae04245ba805b1efa2bb4012808e821337b45b8810915e5039e00d80e6823329fc5f541158aee3b6c76c80c30919043608980ea821700248c6410987be016c82f922c802f31a400b404f83de455a00bc01703de400488d8fd1009d023e5678deb1be6023c5ab8ded04e6000493a85cf1fde0db43818cf519160a1c6fa89d701de04c488c408f811e37aa080c3f3212503e664a8dff02ce303a074c06707e24322015c02b004a2ae201bc0370029039e10281c680fb01f405740e58afa2c82057c1ef035501f62bb81ef00f9003e2a880ae8017003c00540e3959e174a06ec0911b0d00f61dd803c81a32b3c0a040b3816634a2067c4fb01c502fe07980be81130e941d1849308160222065c0ab01663552064c0b31afd031e0598d38815f159c05740c38aa219441f4406d8b420e9200cc0ab0131004e23c89d6801f236c01680c2801701b41bd8a570032039406b80130b720f34016800b001e03a4285825709ce1f1a05bcc3d1a6502ce2be8d1c81630fec0d8409785ba025a057c65507d1029623c816080bb15a400c8fc900ba1064328850a8147193452740a1800a278204bc4ff0e3d022636e90170f260f1423983d70b0901d62038e18802b0054808803d9396013401e8015014a039c03a80ef0112044c6a08b45001a00bc71f84fb02260e941d1849308163ddc084805f16f61d2c60b4089802a00f45678e5a80eb005401e80a501ce019403a805b074a0e8c249840b214e350400691111c7d01d61bc80c716d101965678dde807b272c01e801500ca044c6ca4065814a039c01e801506f2031c6ca80a716b500f600a8acf1b35005602689cb002a019462a8015014a33e4032803d1dfe00540528cf900ca00f403a8e7f074a124c25e8cad052a0e647d581dd22ae39f203ac58100c900f656783791cf2359c0a080c71742160475c83a5097a32f414a803d073211fc0ee91571d6d019600a8d868017002c059400f8032121c007844d00e900564e5804d00ca005406480a106f22b3c0a080c7012e029c3fc4065809a0de456780150282032406380a1159e35cc567857d0b023b2c5d491c504de016c2e78cc4802b013405180c90142032c00a80af0c420e54044806500b62e5c05b83a509f609bc14a84931f221172032c3a50746124c25e840b22220dc465b401586f2031c00a8065016231d41d180b324e2493a057cc75159e0de46a983a504de12f465785cf00be016c61480af171d02266ad80890451032e06980a081470284006804d086902865678d8302820de405080cb018e028c0488b5907be0de41d283a30926443c86f8d931b1e021c3ed40cb814a33a2050cacf1b0605041bc80c9018e02840538b588193029407340afa4e2031a054cacf1751029e1ef9012814b272c05380a51bb9029e05280a7019202a42c080af009a02940a48acf238a13ca057c04d1ad9029e05280a7019200340548e111de602bc6478e0d0b02036c70740c9814a361a054c0a51bd5029e0528acf1b7a3ad2052cfc31845028e5678d8881432b3c619409583c64762048c05b16b1023e02d8b6a8117080468e4089969a016c6a8407384de01ca042c19902e501fe2308c7e80f3015c5ac407785ba458a03ac0e906d6095c83287c680e709cc69540698096360a026c11d06f2005c03c8012808b17ac0224023804643fa006c1b9001901162b58c2e8087159c0224033800a00ca01cc4731aad00362c1800c80670344938400d80660034055907e801b00cc01c80e701e600340268033022610fa01cc00d008600cc03480f1007202ac0308371191900e683f8073007210fa039c5ab1f0901a60198043001a01fc03480ab073901a603f804d9bf605046f6400d8b0600cc00680ab1bb500360198069001a039c07980751c6900366ec803300d201ac0068043009a00bc03080010e761c0c03980751cb200e42d5902b1c6e398c1eb8b8308fe47a203ace43010a0f1a039c03300e63764034800d0066010c026801100ea039c0798e43010e0f1a03ac02f241e377c6ed8b510b560254052404d809a01dc2c18f2100ea02ac6358039143a0e7c13b87ef08fe16ac0708b3901222c0a03bc58300ee31ac055807480ef004403a8039010e0e7a03ace4301e2) (ReplayFast.packedGroup 6 0x36e201fc00f004a114c0838039000a1e340168119007d01ae012800f0072017c0348005008e1e34017802d0936002489d909f08e6361c1c980a10bf2299401440698062001401c80618f1a00bc042405f8062001401c878d005e021400280390f1a00bc007810703da02bc0668ae0808f001401c878d005e011a018c02f1b2600c4012802f003e009a018c00f004a014c24d802f007202846c3909f0f5a00242bd803100be0ffc57b405f805e024436e4053800a00e43c6802f1b0900e60178075004900be2c18003004e003c14a803900a6017c012802f04de3fbc0898faf03ee03ac2be80250072044c002806118ba034c5858071074a03a41a64061804a044c00a8b0a80bf009c1378049001d014e01281130196353a01cc003000a1e3405b8027001e160c002878d052a28b413783990eb201240ee87070afa00e45884027800a009c0918d80804f00940898dd8804b009c08d8024802f014c00b4027804e009688a80251b36017c6d840259cb60094068809280bf0344012403f8bd6003c0838005007d009e8408acf1b09009601380251b4d0146055800f020e00b400285eb0c9a046431f40278b06009a01cc005201a00e4028402788ce02ac6fd400f80d203c40078cee804b02ac02f400f801e00143c68113087e01d2007c06b00c2009400781131b0636040138d870142007a013c1131b0600b4002802680d70184007811314460014012806100d6361c007802d004f02040138083019901ae035800f187a0184012800f005a004403d8add004e01fc5ac80970afe364c0378d9080ff018408992bb1b0501ee0898d8321c6044c6c1802d002d01de8cd85b880d73604030c583001d009600785830f1e003e03480ef19da044c007810d1b49003e03d8d85016e150c007806109fe0092030c06b1d59009600782dd005a09bc03b91ef0eb211cc3908f0d1e12425a007c00f0222361a007c07b1b0a02dc030802d000a0034040802500fe003c726407f800a00b4082808080f7000c6c2406f8b3202e2034cc7b0b0615f465c80ab220a01fc089806901a23232034cca3159e327a032d06d1b0501666c784791b1e2b7407b80b2809b01148408d8506f203b476d40479baa36ea014ca67021d00866c68d89159e183a00fc453003e013c76d401f9b1a36245ac860f001701bc00f800b1b0e037401080a71b05008668e89cb0042363c03d8eda8043272c56e847904ee1e4463d91c51b51002e00f80211b06002c4e58d8d00f63582010c0211b160f94809402180b2002e0058d8e803f01340238add003e360c01483e51b1631745f68057004228346c7805980763b6a00fc56b003e3b6452b89e10b820fa2023c069014e361a014c04d15ba31745f680210259002e5678d8908f20e94249901b0f463c0c76d8703097a31ec00580591df2409c132827715ba072468e400b8cd633a42fb8acf0052360c52b800b15ba04cc023806d00c9011e2b48a5700de17dc56780b500da364c6c5808f0b761a2c00f90eb1a3a085c0458277008e274a014cacf1b1231745f6802908f2015c854871321a1023e02180c28113131c4ed4085987a348a014c0290ba1018e0318d8480eb044c6c140719726015c616406b800601aa022c00d00063f6a011c05b16a900762c08003003a037c16d401d80e20094011801d00da3b1481a8bb900b62b3c0448ecc803b01c402281e3159e00748e283a5092608f468d407193960392011c075238a366400ec04503c60074804823c803b2b3c4e580451d9a2c6c665827703c604cc07090af0e7a1d0c37487070046486c07f847300e20e3c00e8bac80eb15a4071806585a616ec2f4836b0765018e0018d33001a3812027cbe3009e007456781b901be15a4061404f97c647145f1806315ba31ec6c58acf1b12360c52f8a5b0372013c137877b24360a2c14987050e061d043bf87a3038649dc1c4845b08b207ec0ff83ad075e0f8c296877480c7005401b80d71a02360a02fcdc70af636c2020c26f23b2040c0209178809f2b3c2398dc903ca018c326856705961642022c0030191003e0678afe8007013c022800f000601d402f4045811e017c001801b001e019402280d2809f017c007808f0006329c022c04d159e039c1ae8067041e006c2ba85eb0c9a455c08a80b500861f6c02280db038a013c7f38f5314ca423c245404f959e02ec060819901e9003e533809f06fe023c00180e706ba0d6402f8067041e006c1bd809d009e455c2cc8045038a02147f38f5314ca060c05f800f0915021604f805f011e15d4001801b041e039c1bd809d0b320d7402280a322ae071404285830afa000c02f837b1d3e044c05e40858c9a0d64033808524b603541f440858a1203cc042409f811e000c02f801b0aea03ac78680b122d901d6068800680cb019c0f3809a8007017c001859706f6023c0ae8eda8007205490a808f0aea017c046857d016a0e5403280750152000c23b809f033a03e204fc57d01b6333203ac08f0aea017c2be80b5159e2ea400180db167d01962be8df1003e010c047405f94d602341bc808f00ca021c00a839500ea006c81a915304ca16042be92151be204740548477023e017c2e78627151203f202fc05f013e178c55640fd88ee1ea400086d720fa13dc27787031e060f646b5810308b2134418440a9959e385204fc05f143e)) (q (ReplayFast.packedGroup 5 0x247468b0b04de13ec0f18049086e32c406d8e8a80133b6c1dd85690012038c00584290745002e76d8009001a00748e2857d000643d4008822900b603ec7838049167d001e2be8003008a001c6aa80c5004608a2003c0031afd001600c8d83002e007c6c98be31b12002c23b800515ba001c6c386271ede01541e087a3001e1d0c3818ee900360e1c68e826f20c20702003c01717c6002c0028add1b1211dc003859700ce083c8da8263016613b438486df0081001e5f180070017005c6c4800b16b1001e00b801f1b2636246c58ce51b0e3b6c02780071a39007e010801917c6007c6c3804d00ca362a00fc0171b1216645f183791db617bc50380ad003e02ca00cd0f51b0a009c6c380190096308c00a80251db6471402c8c7a804f009402580730166272c23180d718ba045c5f680791dc201b47f64025a1ea36140138d93004a361c52b8edb007619342dd4027a1ea36142b98377010e3b6c06f864d0832424a012c01721ea361400c82291b1100661dd80dd0032347a00bd0f5159e046c6c240139ed201247f64005800a00da003c005000d00460028098801f001404d40098096037a002c02f000a363c012800f00a6126c004901a800b004c32f800500721e34031800500721e340148025001e114c004913b08e600e4028817d03ca00fc6db4009801e0094008802f00120332008c00500721e340088043005100460178d8f004a003c0138039201a11cc018913b0f5a1d6c0098011002e4064016857b01da374a00bc039000a005c030402d80724034012800f004e11cc018913b0f461f047e4802d04e2180c32184188063005c01c900d08e6004c002878d005e009c0128453001e004469180311b1e09c45a48db901da0172018c00500721e3401780431b69005e01c800f020e00b400b4013800a00e43c6802f004a114c0188035002600cc691807d15c100ce01780351b1e011c0188039004e0094229800f005a001424d80331b0e028402f900d00fa142c693807305061a7c26f868b1455017e0128039005e00cc6c380a1002600d46c78047004e003c572918d06e60292019c00f004a126c009802f006a363c02380271e4e427c5f687a30f82017c01980a515c900ce01a8047006200e4017802508a6003c083900d00fa033c019806880bf00d40238031007200bc012845300be01f406783ff00d3016c5a3405f802600bc56e4013805e00d46c78025001e042c01780351b1e011c00280390f1a009c012800f026611e400987070e061f843d180a51ede36cc0508d86806b001401c878d005e009c0128453001e041c02f803500d207b403b806b026600fc154849d0112) (q (ReplayFast.packedGroup 3 0x60028001000f005c76a4001800a15f40038df1000a15f4001800b1ad2002c002857d002a042400480010e7615f404a8b1480170024002857d0006272c06b806d18ba00ac06380010e762bdc0908b74801300142c0857d0006272c00483a518ba3b0424984bd197e2c546b482950b6d00262b480050afa002402b800b04a62dd2005c003018e272c2c0857d0016003406f8cbf162a01241388e54801b160466180d9162d002e8e280c51749002600285810afa00248e284631d8100260028003018e15f413789cb0ad20024129806d17962ae414a80128013000c0638bc700922aca003c005000e3b6c006803d0afa) (ReplayFast.packedGroup 0 0xc2be80011bc5000e0028d808003001404680050002001c0018eff018d)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35665 : (runProg 6 (evenMask 217) (s35665,get4 s35665 0) p35665).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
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
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z567 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z678 := (m.upC 13 0 [12, 9, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z943 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z946 := (m.upC 18 0 [19, 2, 50] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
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
  have Z1310 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1354 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1356 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1378 := (m.upC 26 0 [30, 18, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1396 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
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
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1485 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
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
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 15] (by decide))
  have Z1633 := (m.upC 31 0 [29, 23] (by decide))
  have Z1634 := (m.upC 31 0 [29, 15] (by decide))
  have Z1638 := (m.upC 31 0 [27, 63] (by decide))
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
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1775 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1784 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1785 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1875 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1880 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1892 := (m.lowC 36 0 [37, 38, 32, 44, 52] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1941 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1988 := (m.upC 38 0 [36, 34, 46] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2001 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2084 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2113 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2116 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2122 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2146 := (m.upC 41 0 [40, 57, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2152 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2156 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2184 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2229 := (m.upC 42 1 [40, 34, 58] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2315 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45] (by decide))
  have Z2458 := (m.upC 47 0 [46, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 15] (by decide))
  have Z2461 := (m.upC 47 0 [45, 43] (by decide))
  have Z2462 := (m.upC 47 0 [45, 39] (by decide))
  have Z2463 := (m.upC 47 0 [45, 63] (by decide))
  have Z2469 := (m.upC 47 0 [39, 15] (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2498 := (m.upC 48 0 [50, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2510 := (m.upC 48 1 [49, 16] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2519 := (m.upC 48 1 [56, 16] (by decide))
  have Z2520 := (m.upC 48 1 [32, 16] (by decide))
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
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2589 := (m.upC 50 0 [48, 58, 34] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2933 := (m.upC 56 1 [58, 48, 40] (by decide))
  have Z2936 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3008 := (m.upC 58 0 [59, 50, 26] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3032 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3128 := (m.lowC 60 0 [61, 62, 56, 44, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3133 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3135 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3152 := (m.lowC 60 1 [61, 62, 56, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3156 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3157 := (m.lowC 60 1 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3223 := (m.upC 62 0 [60, 58, 46] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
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
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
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
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3990 := (m.poolC true [7, 21] [16] 1 0 (by decide))
  have Z3994 := (m.poolC true [7, 22] [16] 1 0 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 35] [16] 1 0 (by decide))
  have Z4014 := (m.poolC true [7, 37] [16] 1 0 (by decide))
  have Z4018 := (m.poolC true [7, 38] [16] 1 0 (by decide))
  have Z4022 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4024 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 42] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 42] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 44] [16] 1 0 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4058 := (m.poolC true [11, 19] [16] 1 0 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 35] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4090 := (m.poolC true [11, 38] [16] 1 0 (by decide))
  have Z4094 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 42] [16] 1 0 (by decide))
  have Z4102 := (m.poolC true [11, 44] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4126 := (m.poolC true [13, 19] [16] 1 0 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4134 := (m.poolC true [13, 22] [16] 1 0 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4154 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4158 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4162 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 42] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 42] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4182 := (m.poolC true [13, 61] [16] 1 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4186 := (m.poolC true [13, 62] [16] 1 0 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4218 := (m.poolC true [14, 37] [16] 1 0 (by decide))
  have Z4222 := (m.poolC true [14, 38] [16] 1 0 (by decide))
  have Z4224 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4226 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4230 := (m.poolC true [14, 42] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 42] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 44] [16] 1 0 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4254 := (m.poolC true [19, 21] [16] 1 0 (by decide))
  have Z4258 := (m.poolC true [19, 22] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 35] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 35] [32] 0 1 (by decide))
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
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4334 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4338 := (m.poolC true [21, 38] [16] 1 0 (by decide))
  have Z4342 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4346 := (m.poolC true [21, 42] [16] 1 0 (by decide))
  have Z4350 := (m.poolC true [21, 44] [16] 1 0 (by decide))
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
  have Z4394 := (m.poolC true [22, 41] [16] 1 0 (by decide))
  have Z4398 := (m.poolC true [22, 42] [16] 1 0 (by decide))
  have Z4402 := (m.poolC true [22, 44] [16] 1 0 (by decide))
  have Z4406 := (m.poolC true [22, 55] [16] 1 0 (by decide))
  have Z4410 := (m.poolC true [22, 59] [16] 1 0 (by decide))
  have Z4414 := (m.poolC true [22, 61] [16] 1 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4418 := (m.poolC true [22, 62] [16] 1 0 (by decide))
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
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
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
  have Z4516 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4518 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4520 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4524 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4526 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 42] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 42] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 44] [16] 1 0 (by decide))
  have Z4538 := (m.poolC true [28, 55] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4554 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4562 := (m.poolC true [35, 41] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [35, 42] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [35, 42] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [35, 44] [16] 1 0 (by decide))
  have Z4574 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4582 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4590 := (m.poolC true [37, 38] [16] 1 0 (by decide))
  have Z4594 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4598 := (m.poolC true [37, 42] [16] 1 0 (by decide))
  have Z4600 := (m.poolC true [37, 42] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [37, 44] [16] 1 0 (by decide))
  have Z4606 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4610 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4614 := (m.poolC true [37, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4622 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4626 := (m.poolC true [38, 42] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [38, 42] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [38, 44] [16] 1 0 (by decide))
  have Z4634 := (m.poolC true [38, 55] [16] 1 0 (by decide))
  have Z4638 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4642 := (m.poolC true [38, 61] [16] 1 0 (by decide))
  have Z4646 := (m.poolC true [38, 62] [16] 1 0 (by decide))
  have Z4650 := (m.poolC true [41, 42] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [41, 42] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [41, 44] [16] 1 0 (by decide))
  have Z4658 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4662 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4666 := (m.poolC true [41, 61] [16] 1 0 (by decide))
  have Z4668 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4670 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [42, 44] [16] 1 0 (by decide))
  have Z4678 := (m.poolC true [42, 55] [16] 1 0 (by decide))
  have Z4682 := (m.poolC true [42, 59] [16] 1 0 (by decide))
  have Z4686 := (m.poolC true [42, 61] [16] 1 0 (by decide))
  have Z4688 := (m.poolC true [42, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [42, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [42, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [44, 55] [16] 1 0 (by decide))
  have Z4698 := (m.poolC true [44, 59] [16] 1 0 (by decide))
  have Z4702 := (m.poolC true [44, 61] [16] 1 0 (by decide))
  have Z4706 := (m.poolC true [44, 62] [16] 1 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 42] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [22, 55, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 42, 61] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5955 := (m.poolC false [3, 5] [63] 0 0 (by decide))
  have Z5981 := (m.poolC false [3, 20] [15] 0 0 (by decide))
  have Z6039 := (m.poolC false [5, 10] [63] 0 0 (by decide))
  have Z6063 := (m.poolC false [5, 33] [63] 0 0 (by decide))
  have Z6115 := (m.poolC false [6, 17] [63] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 18] [15] 1 0 (by decide))
  have Z6119 := (m.poolC false [6, 18] [63] 0 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6123 := (m.poolC false [6, 20] [63] 0 0 (by decide))
  have Z6127 := (m.poolC false [6, 24] [63] 0 0 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6141 := (m.poolC false [6, 40] [15] 0 0 (by decide))
  have Z6143 := (m.poolC false [6, 40] [63] 0 0 (by decide))
  have Z6155 := (m.poolC false [6, 54] [63] 0 0 (by decide))
  have Z6159 := (m.poolC false [6, 57] [63] 0 0 (by decide))
  have Z6245 := (m.poolC false [10, 20] [15] 0 0 (by decide))
  have Z6247 := (m.poolC false [10, 20] [63] 0 0 (by decide))
  have Z6311 := (m.poolC false [12, 33] [63] 0 0 (by decide))
  have Z6315 := (m.poolC false [12, 34] [63] 0 0 (by decide))
  have Z6353 := (m.poolC false [17, 20] [15] 0 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [15] 1 0 (by decide))
  have Z6401 := (m.poolC false [18, 20] [15] 0 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6403 := (m.poolC false [18, 20] [63] 0 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 24] [15] 1 0 (by decide))
  have Z6413 := (m.poolC false [18, 34] [15] 0 0 (by decide))
  have Z6415 := (m.poolC false [18, 34] [63] 0 0 (by decide))
  have Z6449 := (m.poolC false [20, 24] [15] 0 0 (by decide))
  have Z6450 := (m.poolC false [20, 24] [15] 1 0 (by decide))
  have Z6451 := (m.poolC false [20, 24] [63] 0 0 (by decide))
  have Z6452 := (m.poolC false [20, 24] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 34] [15] 0 0 (by decide))
  have Z6461 := (m.poolC false [20, 36] [15] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6463 := (m.poolC false [20, 36] [63] 0 0 (by decide))
  have Z6465 := (m.poolC false [20, 40] [15] 0 0 (by decide))
  have Z6477 := (m.poolC false [20, 54] [15] 0 0 (by decide))
  have Z6478 := (m.poolC false [20, 54] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6481 := (m.poolC false [20, 57] [15] 0 0 (by decide))
  have Z6482 := (m.poolC false [20, 57] [15] 1 0 (by decide))
  have Z6485 := (m.poolC false [20, 58] [15] 0 0 (by decide))
  have Z6491 := (m.poolC false [20, 60] [63] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 34] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6557 := (m.poolC false [33, 57] [15] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6585 := (m.poolC false [34, 54] [15] 0 0 (by decide))
  have Z6613 := (m.poolC false [36, 54] [15] 0 0 (by decide))
  have Z6641 := (m.poolC false [40, 57] [15] 0 0 (by decide))
  have Z6643 := (m.poolC false [40, 57] [63] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 58] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 10] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 36] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 60] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 58] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 40] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 58] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 20, 60] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 36] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 58] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 36, 58] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 54, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 54, 60] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 34] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 6, 58] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 40] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 60] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6984 := (m.poolC false [5, 24, 36] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 36, 58] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 54, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 54, 58] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 57, 60] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 10, 12] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 10, 18] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 10, 20] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 10, 34] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 10, 36] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [6, 10, 40] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 10, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 10, 58] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 12, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [6, 12, 36] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 18, 57] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [6, 18, 58] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [6, 18, 60] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 20, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 20, 34] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 20, 40] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 20, 57] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 20, 58] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 20, 60] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 34, 36] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 34, 54] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [6, 34, 58] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [6, 36, 40] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [6, 36, 53] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [6, 36, 54] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [6, 36, 58] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 40, 57] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7312 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [10, 18, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [10, 18, 40] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [10, 18, 58] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [10, 20, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [10, 20, 34] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [10, 20, 40] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [10, 20, 53] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [10, 20, 57] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [10, 20, 58] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [10, 20, 60] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [10, 24, 36] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [10, 24, 57] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [10, 24, 58] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [10, 34, 58] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [10, 36, 40] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [10, 36, 57] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [10, 36, 58] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [10, 40, 54] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [10, 40, 57] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [10, 40, 58] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [10, 40, 60] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [10, 53, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [10, 54, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [10, 54, 58] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [10, 54, 60] [] 0 0 (by decide))
  have Z7395 := (m.poolC false [10, 57, 58] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [10, 58, 60] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [12, 20, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [12, 20, 40] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [12, 20, 53] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [12, 20, 57] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [12, 20, 58] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [12, 20, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [12, 33, 57] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 33, 57] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 36, 57] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 36, 58] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 54, 57] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [18, 20, 53] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [18, 20, 57] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 58] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7580 := (m.poolC false [18, 24, 36] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 24, 58] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 24, 60] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 34, 57] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 34, 58] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 36, 40] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 36, 57] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 36, 58] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 40, 57] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 54, 60] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 58, 60] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [20, 24, 36] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 24, 40] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 34, 40] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 34, 53] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [20, 34, 57] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 34, 58] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 34, 60] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 36, 40] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 36, 53] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 36, 54] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 36, 57] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 36, 58] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 36, 60] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 40, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 40, 54] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [20, 40, 57] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 40, 58] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 40, 60] [] 0 0 (by decide))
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
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 34, 57] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 34, 58] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 36, 40] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 36, 53] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 36, 57] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [24, 40, 57] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 40, 58] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 53, 58] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 54, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 54, 58] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [24, 57, 58] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [34, 36, 40] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [34, 36, 53] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [34, 36, 58] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [34, 40, 58] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [34, 54, 57] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [34, 54, 58] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [34, 54, 60] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [34, 57, 58] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [36, 40, 57] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [36, 40, 58] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [36, 53, 54] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [36, 53, 60] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [36, 54, 57] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [36, 54, 58] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [36, 57, 58] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [36, 57, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [40, 54, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [40, 57, 60] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [53, 54, 58] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [53, 57, 58] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [54, 57, 60] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [54, 58, 60] [] 0 0 (by decide))
  intro h2 h9 h10 h21 h50 h51 h57 h67 h74 h83 h85 h89 h100 h110 h111 h116 h119
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u10 := posOk (f:=f) (i:=10) ((cell (p:=z) (x:=9) (s:=0) (by decide) (by decide)).mpr h10)
  have u21 := negOk (f:=f) (i:=21) (fun eq => h21 ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := posOk (f:=f) (i:=51) ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mpr h51)
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u83 := negOk (f:=f) (i:=83) (fun eq => h83 ((cell (p:=z) (x:=18) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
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
  have u52 := (R u116 Z2628 116)
  have good : Claims4 f s35665 := ⟨⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),Z3876,(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u9 9) u17 17) u33 33)⟩,⟨Z1114,Z5436,Z1114,Z1114⟩,⟨(R Z1971 u110 110),(R Z7106 u83 83),(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R (R Z2968 u50 50) u57 57),(R (R Z7657 u21 21) u85 85),(R (R Z2968 u50 50) u57 57),(R (R Z2968 u50 50) u57 57)⟩⟩,⟨⟨(R Z269 u2 2),Z4162,(R Z269 u2 2),(R Z269 u2 2)⟩,⟨(R (R Z1356 u74 74) u89 89),(R (R (R Z6480 u21 21) u85 85) u119 119),(R (R Z1356 u74 74) u89 89),(R (R Z1356 u74 74) u89 89)⟩,⟨Z2164,(R Z7323 u83 83),Z2164,Z2164⟩,⟨Z3152,Z7749,Z3152,Z3152⟩⟩,⟨⟨(R u10 (R (R Z481 u2 2) u9 9) 10),Z4394,(R u10 (R (R Z481 u2 2) u9 9) 10),(R u10 (R (R Z481 u2 2) u9 9) 10)⟩,⟨(R u32 Z1533 32),(R Z6831 u89 89),(R u32 Z1533 32),(R u32 Z1533 32)⟩,⟨Z2315,(R (R Z7431 u21 21) u85 85),Z2315,Z2315⟩,Z3399⟩,⟨⟨(R (R Z719 u74 74) u110 110),Z4610,(R (R Z719 u74 74) u110 110),(R (R Z719 u74 74) u110 110)⟩,⟨Z1723,(R Z6985 u89 89),Z1723,Z1723⟩,⟨(R u51 (R u49 Z2590 49) 51),(R (R (R (R Z7567 u21 21) u83 83) u85 85) u89 89),(R u51 (R u49 Z2590 49) 51),(R u51 (R u49 Z2590 49) 51)⟩,Z3639⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3986,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1155,Z5618,Z1155,Z1155⟩,⟨Z2010,(R (R Z7124 u89 89) u119 119),Z2010,Z2010⟩,⟨Z2999,(R (R Z7680 u21 21) u85 85),Z2999,Z2999⟩⟩,⟨⟨Z299,Z4218,Z299,Z299⟩,⟨Z1396,(R Z6720 u89 89),Z1396,Z1396⟩,⟨Z2209,(R Z7345 u89 89),Z2209,Z2209⟩,⟨Z3206,Z7779,Z3206,Z3206⟩⟩,⟨⟨Z545,Z4454,Z545,Z545⟩,⟨(R u32 Z1574 32),(R Z6880 u119 119),(R u32 Z1574 32),(R u32 Z1574 32)⟩,⟨(R u48 Z2359 48),(R Z7491 u83 83),(R u48 Z2359 48),(R u48 Z2359 48)⟩,Z3447⟩,⟨⟨(R Z773 u111 111),Z4662,(R Z773 u111 111),(R Z773 u111 111)⟩,⟨(R u51 Z1785 51),Z7009,(R u51 Z1785 51),(R u51 Z1785 51)⟩,⟨Z2750,(R (R Z7586 u83 83) u89 89),Z2750,Z2750⟩,Z3688⟩⟩,⟨⟨⟨Z161,Z4046,Z161,Z161⟩,⟨(R u32 Z1216 32),(R (R Z6123 u21 21) u85 85),(R u32 Z1216 32),(R u32 Z1216 32)⟩,⟨(R u48 Z2048 48),Z7145,(R u48 Z2048 48),(R u48 Z2048 48)⟩,⟨(R Z3051 u115 115),(R Z7697 u89 89),(R Z3051 u115 115),(R Z3051 u115 115)⟩⟩,⟨⟨(R Z352 u67 67),(R Z4274 u100 100),(R Z352 u67 67),(R Z352 u67 67)⟩,⟨(R u32 Z1432 32),(R (R Z6767 u21 21) u85 85),(R u32 Z1432 32),(R u32 Z1432 32)⟩,⟨(R Z2237 u111 111),Z7374,(R Z2237 u111 111),(R Z2237 u111 111)⟩,⟨(R (R Z3262 u111 111) u119 119),(R Z7813 u119 119),(R (R Z3262 u111 111) u119 119),(R (R Z3262 u111 111) u119 119)⟩⟩,⟨⟨(R Z613 u74 74),(R Z4516 u100 100),(R Z613 u74 74),(R Z613 u74 74)⟩,⟨(R u96 Z1606 96),Z6930,(R u96 Z1606 96),(R u96 Z1606 96)⟩,⟨(R u48 Z2456 48),(R Z7512 u89 89),(R u48 Z2456 48),(R u48 Z2456 48)⟩,Z3493⟩,⟨⟨(R (R (R Z907 u2 2) u17 17) u50 50),Z4714,(R (R (R Z907 u2 2) u17 17) u50 50),(R (R (R Z907 u2 2) u17 17) u50 50)⟩,⟨Z1880,(R Z7057 u89 89),Z1880,Z1880⟩,⟨Z2784,(R Z7609 u83 83),Z2784,Z2784⟩,Z3760⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4106,(R u1 Z212 1),(R u1 Z212 1)⟩,⟨(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z6404 u21 21) u83 83) u85 85),(R (R (R Z1279 u9 9) u17 17) u57 57),(R (R (R Z1279 u9 9) u17 17) u57 57)⟩,⟨Z2113,Z7299,Z2113,Z2113⟩,⟨Z3108,(R (R Z7723 u89 89) u119 119),Z3108,Z3108⟩⟩,⟨⟨Z395,(R Z4330 u100 100),Z395,Z395⟩,⟨Z1489,(R Z6809 u83 83),Z1489,Z1489⟩,⟨(R u112 Z2274 112),Z7406,(R u112 Z2274 112),(R u112 Z2274 112)⟩,Z3333⟩,⟨⟨(R Z644 u9 9),(R Z4558 u100 100),(R Z644 u9 9),(R Z644 u9 9)⟩,⟨(R u96 Z1647 96),(R Z6963 u83 83),(R u96 Z1647 96),(R u96 Z1647 96)⟩,⟨(R u113 Z2520 113),Z7536,(R u113 Z2520 113),(R u113 Z2520 113)⟩,Z3589⟩,⟨⟨Z991,Z5100,Z991,Z991⟩,⟨Z1934,Z7085,Z1934,Z1934⟩,⟨(R u116 Z2878 116),(R (R (R Z7638 u21 21) u85 85) u89 89),(R u116 Z2878 116),(R u116 Z2878 116)⟩,Z3848⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3880,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z5440,Z1137,Z1137⟩,⟨(R Z1976 u110 110),(R (R Z7110 u21 21) u85 85),(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨Z2978,(R (R Z7662 u21 21) u85 85),Z2978,Z2978⟩⟩,⟨⟨Z277,Z4178,Z277,Z277⟩,⟨Z1362,(R (R Z6491 u21 21) u85 85),Z1362,Z1362⟩,⟨(R Z2183 u110 110),(R (R (R Z7332 u21 21) u85 85) u89 89),(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨Z3158,Z7760,Z3158,Z3158⟩⟩,⟨⟨Z518,Z4410,Z518,Z518⟩,⟨(R u96 Z1547 96),(R Z6837 u89 89),(R u96 Z1547 96),(R u96 Z1547 96)⟩,⟨Z2339,(R Z7435 u89 89),Z2339,Z2339⟩,Z3420⟩,⟨⟨Z724,Z4622,Z724,Z724⟩,⟨(R (R (R Z1737 u2 2) u33 33) u50 50),(R Z6990 u89 89),(R (R (R Z1737 u2 2) u33 33) u50 50),(R (R (R Z1737 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2672 116),(R (R (R Z7571 u21 21) u83 83) u85 85),(R u116 Z2672 116),(R u116 Z2672 116)⟩,Z3660⟩⟩,⟨⟨⟨(R u1 Z99 1),Z4002,(R u1 Z99 1),(R u1 Z99 1)⟩,⟨(R (R (R Z1196 u83 83) u85 85) u119 119),Z5636,(R (R (R Z1196 u83 83) u85 85) u119 119),(R (R (R Z1196 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2027 u111 111) u119 119),Z7130,(R (R Z2027 u111 111) u119 119),(R (R Z2027 u111 111) u119 119)⟩,⟨Z3009,(R (R (R Z7684 u21 21) u85 85) u119 119),Z3009,Z3009⟩⟩,⟨⟨Z310,Z4230,Z310,Z310⟩,⟨(R (R Z1410 u83 83) u89 89),Z6732,(R (R Z1410 u83 83) u89 89),(R (R Z1410 u83 83) u89 89)⟩,⟨Z2214,(R Z7350 u89 89),Z2214,Z2214⟩,⟨Z3211,(R Z7791 u119 119),Z3211,Z3211⟩⟩,⟨⟨(R Z560 u67 67),Z4470,(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u32 Z1578 32),Z6891,(R u32 Z1578 32),(R u32 Z1578 32)⟩,⟨(R u48 Z2363 48),(R (R Z7497 u83 83) u119 119),(R u48 Z2363 48),(R u48 Z2363 48)⟩,Z3455⟩,⟨⟨(R u48 (R u32 Z793 32) 48),Z4674,(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,⟨Z1822,(R Z7018 u119 119),Z1822,Z1822⟩,⟨(R (R Z2757 u50 50) u53 53),(R (R Z7593 u83 83) u119 119),(R (R Z2757 u50 50) u53 53),(R (R Z2757 u50 50) u53 53)⟩,Z3703⟩⟩,⟨⟨⟨Z184,Z4062,Z184,Z184⟩,⟨(R u96 Z1229 96),Z6143,(R u96 Z1229 96),(R u96 Z1229 96)⟩,⟨(R u112 Z2065 112),Z7153,(R u112 Z2065 112),(R u112 Z2065 112)⟩,⟨(R Z3077 u52 52),(R Z7702 u89 89),(R Z3077 u52 52),(R Z3077 u52 52)⟩⟩,⟨⟨Z375,Z4286,Z375,Z375⟩,⟨(R u96 Z1446 96),(R Z6775 u119 119),(R u96 Z1446 96),(R u96 Z1446 96)⟩,⟨Z2242,Z7381,Z2242,Z2242⟩,⟨(R u48 (R u32 Z3284 32) 48),(R Z7827 u119 119),(R u48 (R u32 Z3284 32) 48),(R u48 (R u32 Z3284 32) 48)⟩⟩,⟨⟨Z618,Z4524,Z618,Z618⟩,⟨(R u32 Z1627 32),(R (R Z6947 u21 21) u85 85),(R u32 Z1627 32),(R u32 Z1627 32)⟩,⟨(R u48 Z2462 48),(R Z7517 u89 89),(R u48 Z2462 48),(R u48 Z2462 48)⟩,Z3510⟩,⟨⟨Z933,Z4730,Z933,Z933⟩,⟨(R (R Z1897 u33 33) u53 53),Z7061,(R (R Z1897 u33 33) u53 53),(R (R Z1897 u33 33) u53 53)⟩,⟨Z2795,(R Z7615 u83 83),Z2795,Z2795⟩,Z3764⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4118,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u10 Z1310 10),(R (R (R Z6449 u21 21) u85 85) u89 89),(R u10 Z1310 10),(R u10 Z1310 10)⟩,⟨Z2130,(R Z7309 u89 89),Z2130,Z2130⟩,⟨(R Z3128 u57 57),(R (R Z7728 u89 89) u119 119),(R Z3128 u57 57),(R Z3128 u57 57)⟩⟩,⟨⟨Z403,Z4346,Z403,Z403⟩,⟨(R (R Z1513 u85 85) u89 89),(R Z6816 u83 83),(R (R Z1513 u85 85) u89 89),(R (R Z1513 u85 85) u89 89)⟩,⟨(R u112 Z2287 112),(R (R (R Z7411 u21 21) u83 83) u85 85),(R u112 Z2287 112),(R u112 Z2287 112)⟩,Z3352⟩,⟨⟨Z654,(R Z4570 u100 100),Z654,Z654⟩,⟨(R u96 Z1651 96),(R (R (R Z6971 u21 21) u85 85) u89 89),(R u96 Z1651 96),(R u96 Z1651 96)⟩,⟨(R u116 (R u113 Z2551 113) 116),(R Z7542 u119 119),(R u116 (R u113 Z2551 113) 116),(R u116 (R u113 Z2551 113) 116)⟩,Z3613⟩,⟨⟨(R Z1015 u52 52),Z5176,(R Z1015 u52 52),(R Z1015 u52 52)⟩,⟨Z1948,(R Z7091 u119 119),Z1948,Z1948⟩,⟨(R Z2890 u119 119),(R (R Z7643 u21 21) u85 85),(R Z2890 u119 119),(R Z2890 u119 119)⟩,Z3859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3884,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1141,Z5583,Z1141,Z1141⟩,⟨Z1990,(R (R Z7115 u21 21) u85 85),Z1990,Z1990⟩,⟨Z2989,(R (R Z7666 u21 21) u85 85),Z2989,Z2989⟩⟩,⟨⟨Z289,Z4190,Z289,Z289⟩,⟨Z1371,Z6561,Z1371,Z1371⟩,⟨(R (R Z2188 u74 74) u110 110),(R (R Z7336 u21 21) u85 85),(R (R Z2188 u74 74) u110 110),(R (R Z2188 u74 74) u110 110)⟩,⟨Z3181,Z7768,Z3181,Z3181⟩⟩,⟨⟨Z531,Z4422,Z531,Z531⟩,⟨(R u96 Z1557 96),(R Z6852 u119 119),(R u96 Z1557 96),(R u96 Z1557 96)⟩,⟨(R (R Z2343 u110 110) u111 111),(R Z7442 u89 89),(R (R Z2343 u110 110) u111 111),(R (R Z2343 u110 110) u111 111)⟩,Z3432⟩,⟨⟨Z748,Z4634,Z748,Z748⟩,⟨(R Z1762 u100 100),Z6996,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R u116 (R (R Z2678 u100 100) u115 115) 116),(R (R (R Z7576 u21 21) u83 83) u85 85),(R u116 (R (R Z2678 u100 100) u115 115) 116),(R u116 (R (R Z2678 u100 100) u115 115) 116)⟩,Z3668⟩⟩,⟨⟨⟨(R u1 Z103 1),Z4018,(R u1 Z103 1),(R u1 Z103 1)⟩,⟨(R (R (R Z1200 u83 83) u85 85) u119 119),Z5955,(R (R (R Z1200 u83 83) u85 85) u119 119),(R (R (R Z1200 u83 83) u85 85) u119 119)⟩,⟨(R u48 Z2032 48),Z7135,(R u48 Z2032 48),(R u48 Z2032 48)⟩,⟨Z3028,(R Z7688 u89 89),Z3028,Z3028⟩⟩,⟨⟨Z330,Z4242,Z330,Z330⟩,⟨(R u32 Z1418 32),Z6739,(R u32 Z1418 32),(R u32 Z1418 32)⟩,⟨Z2223,(R Z7358 u119 119),Z2223,Z2223⟩,⟨Z3233,Z7795,Z3233,Z3233⟩⟩,⟨⟨Z565,Z4486,Z565,Z565⟩,⟨(R u32 Z1582 32),Z6896,(R u32 Z1582 32),(R u32 Z1582 32)⟩,⟨(R u48 Z2404 48),(R (R Z7502 u21 21) u85 85),(R u48 Z2404 48),(R u48 Z2404 48)⟩,Z3462⟩,⟨⟨(R u112 (R u96 Z819 96) 112),Z4688,(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,⟨(R Z1839 u52 52),Z7028,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2768,(R Z7598 u83 83),Z2768,Z2768⟩,Z3719⟩⟩,⟨⟨⟨(R (R Z191 u67 67) u100 100),Z4078,(R (R Z191 u67 67) u100 100),(R (R Z191 u67 67) u100 100)⟩,⟨(R u96 Z1238 96),(R (R Z6247 u21 21) u85 85),(R u96 Z1238 96),(R u96 Z1238 96)⟩,⟨(R Z2079 u100 100),(R Z7167 u119 119),(R Z2079 u100 100),(R Z2079 u100 100)⟩,⟨(R u116 Z3086 116),(R Z7707 u89 89),(R u116 Z3086 116),(R u116 Z3086 116)⟩⟩,⟨⟨Z380,Z4302,Z380,Z380⟩,⟨(R u96 Z1456 96),(R Z6793 u83 83),(R u96 Z1456 96),(R u96 Z1456 96)⟩,⟨(R u48 Z2249 48),(R Z7393 u119 119),(R u48 Z2249 48),(R u48 Z2249 48)⟩,⟨(R u112 (R u96 Z3310 96) 112),(R Z7844 u119 119),(R u112 (R u96 Z3310 96) 112),(R u112 (R u96 Z3310 96) 112)⟩⟩,⟨⟨Z626,Z4534,Z626,Z626⟩,⟨(R u32 Z1634 32),Z6952,(R u32 Z1634 32),(R u32 Z1634 32)⟩,⟨(R u112 Z2481 112),Z7523,(R u112 Z2481 112),(R u112 Z2481 112)⟩,Z3540⟩,⟨⟨Z944,Z4959,Z944,Z944⟩,⟨Z1920,(R (R Z7070 u21 21) u85 85),Z1920,Z1920⟩,⟨(R u51 Z2805 51),(R (R Z7627 u83 83) u119 119),(R u51 Z2805 51),(R u51 Z2805 51)⟩,Z3823⟩⟩,⟨⟨⟨Z249,Z4134,Z249,Z249⟩,⟨Z1316,(R (R Z6453 u21 21) u85 85),Z1316,Z1316⟩,⟨Z2135,Z7313,Z2135,Z2135⟩,⟨Z3133,Z7733,Z3133,Z3133⟩⟩,⟨⟨(R u65 Z447 65),Z4362,(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1519,(R (R Z6821 u21 21) u85 85),Z1519,Z1519⟩,⟨Z2301,(R Z7421 u83 83),Z2301,Z2301⟩,Z3378⟩,⟨⟨Z669,(R Z4584 u100 100),Z669,Z669⟩,⟨(R u96 Z1655 96),(R (R Z6975 u21 21) u85 85),(R u96 Z1655 96),(R u96 Z1655 96)⟩,⟨(R u113 Z2555 113),Z7547,(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3617⟩,⟨⟨(R u116 Z1034 116),Z5241,(R u116 Z1034 116),(R u116 Z1034 116)⟩,⟨Z1954,(R Z7097 u83 83),Z1954,Z1954⟩,⟨(R u113 Z2933 113),(R (R (R Z7648 u21 21) u85 85) u119 119),(R u113 Z2933 113),(R u113 Z2933 113)⟩,Z3863⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z3976,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R Z1145 u85 85),Z5601,(R Z1145 u85 85),(R Z1145 u85 85)⟩,⟨Z2001,(R Z7119 u89 89),Z2001,Z2001⟩,⟨Z2995,(R (R Z7671 u21 21) u85 85),Z2995,Z2995⟩⟩,⟨⟨Z295,Z4206,Z295,Z295⟩,⟨Z1376,Z6643,Z1376,Z1376⟩,⟨Z2203,(R (R Z7341 u21 21) u85 85),Z2203,Z2203⟩,⟨Z3191,Z7774,Z3191,Z3191⟩⟩,⟨⟨(R Z538 u9 9),Z4438,(R Z538 u9 9),(R Z538 u9 9)⟩,⟨(R u96 Z1561 96),(R Z6865 u119 119),(R u96 Z1561 96),(R u96 Z1561 96)⟩,⟨(R u48 Z2349 48),Z7459,(R u48 Z2349 48),(R u48 Z2349 48)⟩,Z3439⟩,⟨⟨Z764,Z4650,Z764,Z764⟩,⟨(R u51 Z1771 51),Z7001,(R u51 Z1771 51),(R u51 Z1771 51)⟩,⟨(R u113 Z2724 113),(R (R Z7580 u83 83) u89 89),(R u113 Z2724 113),(R u113 Z2724 113)⟩,Z3677⟩⟩,⟨⟨⟨Z150,Z4028,Z150,Z150⟩,⟨(R u32 Z1209 32),Z6115,(R u32 Z1209 32),(R u32 Z1209 32)⟩,⟨(R u48 Z2041 48),Z7140,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3044,(R (R Z7693 u89 89) u119 119),Z3044,Z3044⟩⟩,⟨⟨Z346,Z4258,Z346,Z346⟩,⟨(R u32 Z1425 32),(R Z6744 u119 119),(R u32 Z1425 32),(R u32 Z1425 32)⟩,⟨Z2230,(R Z7366 u119 119),Z2230,Z2230⟩,⟨Z3250,Z7801,Z3250,Z3250⟩⟩,⟨⟨Z590,Z4502,Z590,Z590⟩,⟨(R u96 Z1602 96),(R Z6921 u89 89),(R u96 Z1602 96),(R u96 Z1602 96)⟩,⟨(R u48 Z2408 48),(R (R (R Z7508 u21 21) u85 85) u119 119),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3467⟩,⟨⟨Z883,Z4698,Z883,Z883⟩,⟨(R Z1844 u52 52),Z7035,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2780,(R Z7603 u83 83),Z2780,Z2780⟩,Z3737⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4090,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨(R u96 Z1245 96),(R (R Z6354 u21 21) u85 85),(R u96 Z1245 96),(R u96 Z1245 96)⟩,⟨(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R Z7295 u21 21) u85 85),(R (R (R Z2107 u9 9) u33 33) u57 57),(R (R (R Z2107 u9 9) u33 33) u57 57)⟩,⟨Z3094,(R Z7713 u89 89),Z3094,Z3094⟩⟩,⟨⟨Z386,Z4318,Z386,Z386⟩,⟨Z1472,Z6803,Z1472,Z1472⟩,⟨(R u48 Z2259 48),(R (R Z7399 u21 21) u85 85),(R u48 Z2259 48),(R u48 Z2259 48)⟩,Z3325⟩,⟨⟨Z633,Z4548,Z633,Z633⟩,⟨(R u96 Z1643 96),(R (R (R Z6959 u21 21) u83 83) u85 85),(R u96 Z1643 96),(R u96 Z1643 96)⟩,⟨(R u113 Z2510 113),Z7529,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3560⟩,⟨⟨(R u51 Z956 51),Z4985,(R u51 Z956 51),(R u51 Z956 51)⟩,⟨Z1925,(R Z7078 u119 119),Z1925,Z1925⟩,⟨(R Z2862 u52 52),(R (R (R Z7633 u21 21) u85 85) u89 89),(R Z2862 u52 52),(R Z2862 u52 52)⟩,Z3831⟩⟩,⟨⟨⟨Z261,Z4148,Z261,Z261⟩,⟨Z1348,(R (R Z6463 u21 21) u85 85),Z1348,Z1348⟩,⟨(R u10 Z2146 10),Z7318,(R u10 Z2146 10),(R u10 Z2146 10)⟩,⟨Z3139,Z7741,Z3139,Z3139⟩⟩,⟨⟨(R u10 Z472 10),Z4378,(R u10 Z472 10),(R u10 Z472 10)⟩,⟨(R u32 Z1523 32),(R (R Z6826 u21 21) u85 85),(R u32 Z1523 32),(R u32 Z1523 32)⟩,⟨Z2310,(R (R Z7426 u21 21) u85 85),Z2310,Z2310⟩,Z3393⟩,⟨⟨(R u10 Z677 10),Z4598,(R u10 Z677 10),(R u10 Z677 10)⟩,⟨(R u113 (R u65 Z1701 65) 113),(R (R Z6981 u21 21) u85 85),(R u113 (R u65 Z1701 65) 113),(R u113 (R u65 Z1701 65) 113)⟩,⟨(R u51 (R u49 Z2586 49) 51),Z7558,(R u51 (R u49 Z2586 49) 51),(R u51 (R u49 Z2586 49) 51)⟩,Z3632⟩,⟨⟨Z1107,Z5432,Z1107,Z1107⟩,⟨Z1962,(R Z7102 u83 83),Z1962,Z1962⟩,⟨Z2958,(R (R Z7652 u21 21) u85 85),Z2958,Z2958⟩,Z3869⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z3877,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1119 u21 21),Z5437,(R Z1119 u21 21),(R Z1119 u21 21)⟩,⟨(R Z1972 u110 110),(R (R (R Z7107 u21 21) u85 85) u89 89),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R (R Z2970 u50 50) u57 57),(R (R Z7658 u21 21) u85 85),(R (R Z2970 u50 50) u57 57),(R (R Z2970 u50 50) u57 57)⟩⟩,⟨⟨(R Z270 u2 2),Z4166,(R Z270 u2 2),(R Z270 u2 2)⟩,⟨(R (R Z1357 u74 74) u89 89),(R (R Z6481 u21 21) u85 85),(R (R Z1357 u74 74) u89 89),(R (R Z1357 u74 74) u89 89)⟩,⟨Z2165,(R Z7325 u83 83),Z2165,Z2165⟩,⟨Z3153,(R Z7750 u119 119),Z3153,Z3153⟩⟩,⟨⟨(R u10 (R (R Z483 u2 2) u9 9) 10),Z4398,(R u10 (R (R Z483 u2 2) u9 9) 10),(R u10 (R (R Z483 u2 2) u9 9) 10)⟩,⟨(R u32 Z1534 32),(R Z6832 u89 89),(R u32 Z1534 32),(R u32 Z1534 32)⟩,⟨Z2318,(R (R Z7432 u21 21) u85 85),Z2318,Z2318⟩,Z3412⟩,⟨⟨(R (R Z720 u74 74) u110 110),Z4614,(R (R Z720 u74 74) u110 110),(R (R Z720 u74 74) u110 110)⟩,⟨(R (R Z1733 u33 33) u50 50),(R Z6987 u89 89),(R (R Z1733 u33 33) u50 50),(R (R Z1733 u33 33) u50 50)⟩,⟨(R u51 (R u49 Z2591 49) 51),(R (R (R Z7568 u21 21) u83 83) u85 85),(R u51 (R u49 Z2591 49) 51),(R u51 (R u49 Z2591 49) 51)⟩,Z3641⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3990,(R u1 Z90 1),(R u1 Z90 1)⟩,⟨Z1167,Z5630,Z1167,Z1167⟩,⟨Z2016,(R Z7125 u89 89),Z2016,Z2016⟩,⟨Z3005,(R (R Z7681 u21 21) u85 85),Z3005,Z3005⟩⟩,⟨⟨Z300,Z4222,Z300,Z300⟩,⟨Z1405,Z6726,Z1405,Z1405⟩,⟨Z2210,(R Z7346 u89 89),Z2210,Z2210⟩,⟨(R Z3207 u110 110),Z7780,(R Z3207 u110 110),(R Z3207 u110 110)⟩⟩,⟨⟨Z548,Z4458,Z548,Z548⟩,⟨(R u32 Z1575 32),(R Z6888 u83 83),(R u32 Z1575 32),(R u32 Z1575 32)⟩,⟨(R u48 Z2360 48),(R Z7492 u83 83),(R u48 Z2360 48),(R u48 Z2360 48)⟩,Z3451⟩,⟨⟨(R Z774 u111 111),Z4666,(R Z774 u111 111),(R Z774 u111 111)⟩,⟨(R (R (R Z1814 u67 67) u100 100) u115 115),(R Z7012 u119 119),(R (R (R Z1814 u67 67) u100 100) u115 115),(R (R (R Z1814 u67 67) u100 100) u115 115)⟩,⟨Z2754,(R (R Z7587 u83 83) u89 89),Z2754,Z2754⟩,Z3697⟩⟩,⟨⟨⟨(R Z162 u2 2),Z4050,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨(R u32 Z1218 32),(R Z6127 u89 89),(R u32 Z1218 32),(R u32 Z1218 32)⟩,⟨(R u48 Z2050 48),Z7147,(R u48 Z2050 48),(R u48 Z2050 48)⟩,⟨Z3052,(R Z7698 u89 89),Z3052,Z3052⟩⟩,⟨⟨Z353,(R Z4276 u100 100),Z353,Z353⟩,⟨(R u96 Z1440 96),(R Z6768 u89 89),(R u96 Z1440 96),(R u96 Z1440 96)⟩,⟨(R Z2238 u111 111),Z7375,(R Z2238 u111 111),(R Z2238 u111 111)⟩,⟨(R u48 (R u32 Z3274 32) 48),Z7815,(R u48 (R u32 Z3274 32) 48),(R u48 (R u32 Z3274 32) 48)⟩⟩,⟨⟨(R Z614 u74 74),Z4518,(R Z614 u74 74),(R Z614 u74 74)⟩,⟨(R u96 Z1607 96),(R (R Z6934 u21 21) u85 85),(R u96 Z1607 96),(R u96 Z1607 96)⟩,⟨(R u48 Z2458 48),(R Z7513 u89 89),(R u48 Z2458 48),(R u48 Z2458 48)⟩,Z3495⟩,⟨⟨(R (R (R Z908 u2 2) u17 17) u50 50),Z4718,(R (R (R Z908 u2 2) u17 17) u50 50),(R (R (R Z908 u2 2) u17 17) u50 50)⟩,⟨(R (R Z1892 u33 33) u53 53),Z7058,(R (R Z1892 u33 33) u53 53),(R (R Z1892 u33 33) u53 53)⟩,⟨Z2785,(R Z7610 u83 83),Z2785,Z2785⟩,Z3761⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4110,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R Z6406 u83 83) u89 89),(R (R (R Z1280 u9 9) u17 17) u57 57),(R (R (R Z1280 u9 9) u17 17) u57 57)⟩,⟨Z2115,(R Z7303 u119 119),Z2115,Z2115⟩,⟨Z3109,(R Z7724 u89 89),Z3109,Z3109⟩⟩,⟨⟨Z398,Z4334,Z398,Z398⟩,⟨(R Z1490 u21 21),(R Z6810 u83 83),(R Z1490 u21 21),(R Z1490 u21 21)⟩,⟨(R u112 Z2275 112),(R Z7407 u119 119),(R u112 Z2275 112),(R u112 Z2275 112)⟩,Z3335⟩,⟨⟨Z647,(R Z4562 u100 100),Z647,Z647⟩,⟨(R u96 Z1648 96),(R Z6966 u83 83),(R u96 Z1648 96),(R u96 Z1648 96)⟩,⟨(R (R u113 Z2521 113) u115 115),Z7537,(R (R u113 Z2521 113) u115 115),(R (R u113 Z2521 113) u115 115)⟩,Z3591⟩,⟨⟨Z992,Z5146,Z992,Z992⟩,⟨Z1941,Z7086,Z1941,Z1941⟩,⟨(R u116 Z2879 116),(R (R (R (R Z7639 u21 21) u85 85) u89 89) u119 119),(R u116 Z2879 116),(R u116 Z2879 116)⟩,Z3849⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3881,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1138,Z5441,Z1138,Z1138⟩,⟨Z1977,(R (R Z7111 u21 21) u85 85),Z1977,Z1977⟩,⟨Z2984,(R (R (R Z7663 u21 21) u85 85) u119 119),Z2984,Z2984⟩⟩,⟨⟨Z286,Z4182,Z286,Z286⟩,⟨Z1363,(R Z6498 u89 89),Z1363,Z1363⟩,⟨(R (R Z2184 u74 74) u110 110),(R (R Z7333 u21 21) u85 85),(R (R Z2184 u74 74) u110 110),(R (R Z2184 u74 74) u110 110)⟩,⟨Z3163,(R Z7763 u119 119),Z3163,Z3163⟩⟩,⟨⟨Z519,Z4414,Z519,Z519⟩,⟨(R u96 Z1548 96),(R Z6844 u119 119),(R u96 Z1548 96),(R u96 Z1548 96)⟩,⟨Z2340,(R Z7437 u89 89),Z2340,Z2340⟩,Z3424⟩,⟨⟨Z735,Z4626,Z735,Z735⟩,⟨(R Z1759 u100 100),Z6992,(R Z1759 u100 100),(R Z1759 u100 100)⟩,⟨(R u116 (R (R Z2675 u100 100) u115 115) 116),(R (R (R Z7573 u21 21) u83 83) u85 85),(R u116 (R (R Z2675 u100 100) u115 115) 116),(R u116 (R (R Z2675 u100 100) u115 115) 116)⟩,Z3661⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4006,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R (R (R Z1197 u83 83) u85 85) u119 119),Z5641,(R (R (R Z1197 u83 83) u85 85) u119 119),(R (R (R Z1197 u83 83) u85 85) u119 119)⟩,⟨(R (R Z2028 u111 111) u119 119),Z7132,(R (R Z2028 u111 111) u119 119),(R (R Z2028 u111 111) u119 119)⟩,⟨Z3018,(R (R Z7685 u21 21) u85 85),Z3018,Z3018⟩⟩,⟨⟨Z315,Z4232,Z315,Z315⟩,⟨(R (R Z1412 u83 83) u89 89),(R Z6735 u83 83),(R (R Z1412 u83 83) u89 89),(R (R Z1412 u83 83) u89 89)⟩,⟨Z2217,(R Z7351 u89 89),Z2217,Z2217⟩,⟨Z3222,(R Z7792 u119 119),Z3222,Z3222⟩⟩,⟨⟨(R Z562 u67 67),(R Z4474 u100 100),(R Z562 u67 67),(R Z562 u67 67)⟩,⟨(R u32 Z1579 32),Z6892,(R u32 Z1579 32),(R u32 Z1579 32)⟩,⟨(R u48 Z2364 48),(R Z7498 u83 83),(R u48 Z2364 48),(R u48 Z2364 48)⟩,Z3456⟩,⟨⟨(R u48 (R u32 Z796 32) 48),Z4678,(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,⟨Z1825,Z7019,Z1825,Z1825⟩,⟨(R Z2758 u53 53),(R Z7594 u83 83),(R Z2758 u53 53),(R Z2758 u53 53)⟩,Z3704⟩⟩,⟨⟨⟨(R Z188 u67 67),Z4066,(R Z188 u67 67),(R Z188 u67 67)⟩,⟨(R u96 Z1232 96),(R Z6155 u119 119),(R u96 Z1232 96),(R u96 Z1232 96)⟩,⟨(R u112 Z2070 112),(R Z7154 u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,⟨(R Z3078 u52 52),(R Z7703 u89 89),(R Z3078 u52 52),(R Z3078 u52 52)⟩⟩,⟨⟨Z377,Z4290,Z377,Z377⟩,⟨(R u96 Z1450 96),Z6776,(R u96 Z1450 96),(R u96 Z1450 96)⟩,⟨(R u48 Z2243 48),Z7382,(R u48 Z2243 48),(R u48 Z2243 48)⟩,⟨(R u112 (R u96 Z3300 96) 112),(R Z7828 u119 119),(R u112 (R u96 Z3300 96) 112),(R u112 (R u96 Z3300 96) 112)⟩⟩,⟨⟨Z620,Z4526,Z620,Z620⟩,⟨(R u32 Z1629 32),(R Z6948 u89 89),(R u32 Z1629 32),(R u32 Z1629 32)⟩,⟨(R u48 Z2463 48),(R (R Z7518 u89 89) u119 119),(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3512⟩,⟨⟨Z934,Z4800,Z934,Z934⟩,⟨Z1899,(R Z7064 u119 119),Z1899,Z1899⟩,⟨Z2796,(R Z7616 u83 83),Z2796,Z2796⟩,Z3813⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4122,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1312,(R (R (R Z6450 u21 21) u85 85) u89 89),Z1312,Z1312⟩,⟨Z2131,Z7310,Z2131,Z2131⟩,⟨(R (R Z3130 u53 53) u57 57),(R (R Z7729 u89 89) u119 119),(R (R Z3130 u53 53) u57 57),(R (R Z3130 u53 53) u57 57)⟩⟩,⟨⟨Z404,Z4350,Z404,Z404⟩,⟨(R (R Z1514 u85 85) u89 89),(R (R (R Z6818 u21 21) u85 85) u89 89),(R (R Z1514 u85 85) u89 89),(R (R Z1514 u85 85) u89 89)⟩,⟨(R Z2292 u100 100),(R (R Z7412 u83 83) u89 89),(R Z2292 u100 100),(R Z2292 u100 100)⟩,Z3355⟩,⟨⟨Z660,(R Z4574 u100 100),Z660,Z660⟩,⟨(R u96 Z1652 96),(R (R Z6972 u21 21) u85 85),(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u116 (R u113 Z2552 113) 116),Z7543,(R u116 (R u113 Z2552 113) 116),(R u116 (R u113 Z2552 113) 116)⟩,Z3614⟩,⟨⟨(R u116 Z1028 116),Z5209,(R u116 Z1028 116),(R u116 Z1028 116)⟩,⟨Z1950,Z7092,Z1950,Z1950⟩,⟨(R u113 Z2921 113),(R (R Z7644 u21 21) u85 85),(R u113 Z2921 113),(R u113 Z2921 113)⟩,Z3860⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u67 67),Z3885,(R (R u65 Z34 65) u67 67),(R (R u65 Z34 65) u67 67)⟩,⟨(R Z1142 u85 85),(R Z5588 u100 100),(R Z1142 u85 85),(R Z1142 u85 85)⟩,⟨Z1993,(R (R Z7116 u21 21) u85 85),Z1993,Z1993⟩,⟨Z2991,(R (R Z7668 u21 21) u85 85),Z2991,Z2991⟩⟩,⟨⟨Z291,Z4194,Z291,Z291⟩,⟨Z1372,(R Z6585 u119 119),Z1372,Z1372⟩,⟨Z2189,(R (R Z7338 u21 21) u85 85),Z2189,Z2189⟩,⟨Z3182,Z7769,Z3182,Z3182⟩⟩,⟨⟨(R Z533 u9 9),Z4426,(R Z533 u9 9),(R Z533 u9 9)⟩,⟨(R u96 Z1558 96),Z6854,(R u96 Z1558 96),(R u96 Z1558 96)⟩,⟨(R (R Z2344 u110 110) u111 111),Z7450,(R (R Z2344 u110 110) u111 111),(R (R Z2344 u110 110) u111 111)⟩,Z3433⟩,⟨⟨Z749,Z4638,Z749,Z749⟩,⟨Z1763,(R Z6997 u119 119),Z1763,Z1763⟩,⟨(R u116 (R (R Z2679 u100 100) u115 115) 116),(R (R (R Z7577 u21 21) u83 83) u85 85),(R u116 (R (R Z2679 u100 100) u115 115) 116),(R u116 (R (R Z2679 u100 100) u115 115) 116)⟩,Z3670⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4022,(R u1 Z104 1),(R u1 Z104 1)⟩,⟨Z1201,(R (R Z5981 u21 21) u85 85),Z1201,Z1201⟩,⟨(R u48 Z2035 48),Z7136,(R u48 Z2035 48),(R u48 Z2035 48)⟩,⟨Z3031,(R Z7689 u89 89),Z3031,Z3031⟩⟩,⟨⟨Z334,Z4246,Z334,Z334⟩,⟨(R u32 Z1419 32),Z6740,(R u32 Z1419 32),(R u32 Z1419 32)⟩,⟨Z2224,Z7359,Z2224,Z2224⟩,⟨Z3234,Z7796,Z3234,Z3234⟩⟩,⟨⟨(R u10 Z567 10),Z4490,(R u10 Z567 10),(R u10 Z567 10)⟩,⟨(R u96 Z1599 96),(R Z6897 u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,⟨(R u48 Z2405 48),(R (R Z7503 u21 21) u85 85),(R u48 Z2405 48),(R u48 Z2405 48)⟩,Z3463⟩,⟨⟨(R u112 (R u96 Z822 96) 112),Z4690,(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,⟨Z1840,Z7029,Z1840,Z1840⟩,⟨Z2774,(R Z7600 u83 83),Z2774,Z2774⟩,Z3722⟩⟩,⟨⟨⟨(R (R Z192 u67 67) u100 100),Z4080,(R (R Z192 u67 67) u100 100),(R (R Z192 u67 67) u100 100)⟩,⟨(R u96 Z1241 96),Z6311,(R u96 Z1241 96),(R u96 Z1241 96)⟩,⟨Z2083,(R Z7168 u119 119),Z2083,Z2083⟩,⟨(R u116 Z3087 116),(R (R Z7708 u89 89) u119 119),(R u116 Z3087 116),(R u116 Z3087 116)⟩⟩,⟨⟨Z382,Z4306,Z382,Z382⟩,⟨(R u96 Z1457 96),(R (R Z6794 u21 21) u85 85),(R u96 Z1457 96),(R u96 Z1457 96)⟩,⟨(R u48 Z2253 48),(R Z7394 u119 119),(R u48 Z2253 48),(R u48 Z2253 48)⟩,⟨Z3317,Z7846,Z3317,Z3317⟩⟩,⟨⟨Z627,Z4538,Z627,Z627⟩,⟨(R u32 Z1638 32),Z6954,(R u32 Z1638 32),(R u32 Z1638 32)⟩,⟨(R u112 (R (R Z2487 u110 110) u111 111) 112),Z7524,(R u112 (R (R Z2487 u110 110) u111 111) 112),(R u112 (R (R Z2487 u110 110) u111 111) 112)⟩,Z3553⟩,⟨⟨(R u51 Z945 51),Z4964,(R u51 Z945 51),(R u51 Z945 51)⟩,⟨Z1922,Z7072,Z1922,Z1922⟩,⟨(R u51 Z2806 51),(R (R Z7628 u83 83) u119 119),(R u51 Z2806 51),(R u51 Z2806 51)⟩,Z3826⟩⟩,⟨⟨⟨Z255,Z4138,Z255,Z255⟩,⟨(R u10 Z1317 10),(R (R Z6457 u21 21) u85 85),(R u10 Z1317 10),(R u10 Z1317 10)⟩,⟨Z2136,Z7315,Z2136,Z2136⟩,⟨Z3134,Z7734,Z3134,Z3134⟩⟩,⟨⟨(R u65 Z450 65),Z4366,(R u65 Z450 65),(R u65 Z450 65)⟩,⟨(R u32 Z1520 32),(R (R Z6822 u21 21) u85 85),(R u32 Z1520 32),(R u32 Z1520 32)⟩,⟨Z2302,(R (R (R Z7423 u21 21) u85 85) u89 89),Z2302,Z2302⟩,Z3380⟩,⟨⟨Z670,(R Z4586 u100 100),Z670,Z670⟩,⟨(R u96 Z1656 96),(R (R Z6977 u21 21) u85 85),(R u96 Z1656 96),(R u96 Z1656 96)⟩,⟨(R u113 Z2556 113),(R Z7548 u119 119),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3618⟩,⟨⟨(R u116 Z1035 116),Z5314,(R u116 Z1035 116),(R u116 Z1035 116)⟩,⟨Z1956,(R Z7098 u83 83),Z1956,Z1956⟩,⟨(R u113 Z2936 113),(R (R Z7649 u21 21) u85 85),(R u113 Z2936 113),(R u113 Z2936 113)⟩,Z3864⟩⟩⟩,⟨⟨⟨⟨(R u65 Z67 65),Z3978,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1146 u85 85),Z5606,(R Z1146 u85 85),(R Z1146 u85 85)⟩,⟨Z2002,(R Z7120 u89 89),Z2002,Z2002⟩,⟨Z2996,(R (R Z7672 u21 21) u85 85),Z2996,Z2996⟩⟩,⟨⟨Z296,Z4210,Z296,Z296⟩,⟨Z1378,Z6717,Z1378,Z1378⟩,⟨Z2204,(R (R Z7342 u21 21) u85 85),Z2204,Z2204⟩,⟨Z3193,Z7775,Z3193,Z3193⟩⟩,⟨⟨Z539,Z4442,Z539,Z539⟩,⟨Z1570,Z6868,Z1570,Z1570⟩,⟨(R u48 Z2350 48),(R Z7470 u119 119),(R u48 Z2350 48),(R u48 Z2350 48)⟩,Z3443⟩,⟨⟨Z767,Z4652,Z767,Z767⟩,⟨(R u51 Z1773 51),Z7002,(R u51 Z1773 51),(R u51 Z1773 51)⟩,⟨Z2734,(R (R Z7581 u83 83) u89 89),Z2734,Z2734⟩,Z3679⟩⟩,⟨⟨⟨Z158,Z4030,Z158,Z158⟩,⟨(R u32 Z1210 32),(R Z6118 u83 83),(R u32 Z1210 32),(R u32 Z1210 32)⟩,⟨(R u48 Z2044 48),(R Z7141 u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,⟨(R Z3046 u115 115),(R Z7694 u89 89),(R Z3046 u115 115),(R Z3046 u115 115)⟩⟩,⟨⟨(R Z347 u67 67),Z4262,(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R u32 Z1426 32),Z6747,(R u32 Z1426 32),(R u32 Z1426 32)⟩,⟨Z2231,Z7368,Z2231,Z2231⟩,⟨(R (R Z3258 u111 111) u119 119),(R Z7808 u119 119),(R (R Z3258 u111 111) u119 119),(R (R Z3258 u111 111) u119 119)⟩⟩,⟨⟨Z599,Z4506,Z599,Z599⟩,⟨(R u96 Z1603 96),Z6922,(R u96 Z1603 96),(R u96 Z1603 96)⟩,⟨(R u48 Z2409 48),(R (R Z7509 u21 21) u85 85),(R u48 Z2409 48),(R u48 Z2409 48)⟩,Z3488⟩,⟨⟨Z894,Z4702,Z894,Z894⟩,⟨Z1871,Z7053,Z1871,Z1871⟩,⟨Z2781,(R Z7604 u83 83),Z2781,Z2781⟩,Z3756⟩⟩,⟨⟨⟨(R u1 Z201 1),Z4094,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R u96 Z1247 96),(R (R (R Z6401 u21 21) u83 83) u85 85),(R u96 Z1247 96),(R u96 Z1247 96)⟩,⟨(R (R (R Z2108 u9 9) u33 33) u57 57),(R Z7296 u89 89),(R (R (R Z2108 u9 9) u33 33) u57 57),(R (R (R Z2108 u9 9) u33 33) u57 57)⟩,⟨(R u116 Z3098 116),(R (R Z7714 u89 89) u119 119),(R u116 Z3098 116),(R u116 Z3098 116)⟩⟩,⟨⟨Z389,Z4320,Z389,Z389⟩,⟨Z1478,Z6804,Z1478,Z1478⟩,⟨(R u48 Z2260 48),(R Z7400 u89 89),(R u48 Z2260 48),(R u48 Z2260 48)⟩,Z3326⟩,⟨⟨Z634,Z4550,Z634,Z634⟩,⟨(R u96 Z1644 96),(R (R Z6960 u83 83) u89 89),(R u96 Z1644 96),(R u96 Z1644 96)⟩,⟨(R u113 Z2515 113),Z7530,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3561⟩,⟨⟨(R Z957 u17 17),Z4996,(R Z957 u17 17),(R Z957 u17 17)⟩,⟨Z1929,(R Z7082 u83 83),Z1929,Z1929⟩,⟨Z2864,(R (R (R Z7634 u21 21) u85 85) u89 89),Z2864,Z2864⟩,Z3832⟩⟩,⟨⟨⟨Z262,(R Z4150 u100 100),Z262,Z262⟩,⟨Z1351,(R (R Z6465 u21 21) u85 85),Z1351,Z1351⟩,⟨(R u10 Z2151 10),(R (R (R Z7320 u21 21) u83 83) u85 85),(R u10 Z2151 10),(R u10 Z2151 10)⟩,⟨Z3141,(R Z7744 u119 119),Z3141,Z3141⟩⟩,⟨⟨(R u10 Z475 10),(R Z4382 u100 100),(R u10 Z475 10),(R u10 Z475 10)⟩,⟨(R u32 Z1530 32),(R (R Z6827 u21 21) u85 85),(R u32 Z1530 32),(R u32 Z1530 32)⟩,⟨Z2312,(R (R Z7427 u21 21) u85 85),Z2312,Z2312⟩,Z3394⟩,⟨⟨(R u10 Z678 10),Z4600,(R u10 Z678 10),(R u10 Z678 10)⟩,⟨(R u113 (R u65 Z1704 65) 113),(R Z6982 u89 89),(R u113 (R u65 Z1704 65) 113),(R u113 (R u65 Z1704 65) 113)⟩,⟨(R u51 (R u49 Z2587 49) 51),(R Z7561 u119 119),(R u51 (R u49 Z2587 49) 51),(R u51 (R u49 Z2587 49) 51)⟩,Z3633⟩,⟨⟨Z1108,(R Z5433 u100 100),Z1108,Z1108⟩,⟨Z1963,(R (R Z7103 u83 83) u119 119),Z1963,Z1963⟩,⟨Z2959,(R (R Z7653 u21 21) u85 85),Z2959,Z2959⟩,Z3872⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3878,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1133,Z5438,Z1133,Z1133⟩,⟨(R Z1974 u110 110),(R (R Z7108 u21 21) u85 85),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R (R Z2971 u50 50) u57 57),(R (R Z7659 u21 21) u85 85),(R (R Z2971 u50 50) u57 57),(R (R Z2971 u50 50) u57 57)⟩⟩,⟨⟨(R Z272 u2 2),Z4168,(R Z272 u2 2),(R Z272 u2 2)⟩,⟨(R (R Z1358 u74 74) u89 89),(R (R Z6482 u21 21) u85 85),(R (R Z1358 u74 74) u89 89),(R (R Z1358 u74 74) u89 89)⟩,⟨Z2170,(R (R Z7328 u83 83) u119 119),Z2170,Z2170⟩,⟨Z3156,Z7751,Z3156,Z3156⟩⟩,⟨⟨(R u10 (R (R Z484 u2 2) u9 9) 10),Z4402,(R u10 (R (R Z484 u2 2) u9 9) 10),(R u10 (R (R Z484 u2 2) u9 9) 10)⟩,⟨(R u32 Z1535 32),(R (R Z6835 u89 89) u119 119),(R u32 Z1535 32),(R u32 Z1535 32)⟩,⟨Z2319,(R (R Z7433 u21 21) u85 85),Z2319,Z2319⟩,Z3417⟩,⟨⟨(R Z721 u110 110),Z4616,(R Z721 u110 110),(R Z721 u110 110)⟩,⟨(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R Z6988 u89 89) u119 119),(R (R (R Z1735 u2 2) u33 33) u50 50),(R (R (R Z1735 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2665 116),(R (R (R Z7569 u21 21) u83 83) u85 85),(R u116 Z2665 116),(R u116 Z2665 116)⟩,Z3654⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3994,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1172 u21 21),Z5632,(R Z1172 u21 21),(R Z1172 u21 21)⟩,⟨(R (R Z2024 u111 111) u119 119),Z7128,(R (R Z2024 u111 111) u119 119),(R (R Z2024 u111 111) u119 119)⟩,⟨Z3006,(R (R (R Z7682 u21 21) u85 85) u119 119),Z3006,Z3006⟩⟩,⟨⟨Z308,Z4224,Z308,Z308⟩,⟨(R (R Z1407 u83 83) u89 89),(R Z6727 u119 119),(R (R Z1407 u83 83) u89 89),(R (R Z1407 u83 83) u89 89)⟩,⟨Z2211,(R Z7348 u89 89),Z2211,Z2211⟩,⟨(R Z3208 u110 110),(R Z7787 u119 119),(R Z3208 u110 110),(R Z3208 u110 110)⟩⟩,⟨⟨Z557,Z4462,Z557,Z557⟩,⟨(R u32 Z1576 32),(R (R Z6889 u21 21) u85 85),(R u32 Z1576 32),(R u32 Z1576 32)⟩,⟨(R u48 Z2361 48),(R Z7493 u83 83),(R u48 Z2361 48),(R u48 Z2361 48)⟩,Z3452⟩,⟨⟨(R Z775 u111 111),Z4668,(R Z775 u111 111),(R Z775 u111 111)⟩,⟨(R (R (R Z1815 u67 67) u100 100) u115 115),Z7014,(R (R (R Z1815 u67 67) u100 100) u115 115),(R (R (R Z1815 u67 67) u100 100) u115 115)⟩,⟨(R (R Z2755 u50 50) u53 53),(R Z7588 u83 83),(R (R Z2755 u50 50) u53 53),(R (R Z2755 u50 50) u53 53)⟩,Z3699⟩⟩,⟨⟨⟨(R Z163 u2 2),Z4054,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨(R u32 Z1219 32),Z6130,(R u32 Z1219 32),(R u32 Z1219 32)⟩,⟨(R u112 Z2058 112),(R Z7148 u119 119),(R u112 Z2058 112),(R u112 Z2058 112)⟩,⟨(R Z3073 u52 52),(R Z7700 u89 89),(R Z3073 u52 52),(R Z3073 u52 52)⟩⟩,⟨⟨Z354,Z4278,Z354,Z354⟩,⟨(R u96 Z1444 96),Z6770,(R u96 Z1444 96),(R u96 Z1444 96)⟩,⟨(R Z2240 u111 111),(R Z7379 u119 119),(R Z2240 u111 111),(R Z2240 u111 111)⟩,⟨(R u48 (R u32 Z3280 32) 48),Z7816,(R u48 (R u32 Z3280 32) 48),(R u48 (R u32 Z3280 32) 48)⟩⟩,⟨⟨Z616,Z4520,Z616,Z616⟩,⟨(R u96 Z1608 96),(R Z6935 u89 89),(R u96 Z1608 96),(R u96 Z1608 96)⟩,⟨(R u48 Z2460 48),(R Z7514 u89 89),(R u48 Z2460 48),(R u48 Z2460 48)⟩,Z3496⟩,⟨⟨Z920,Z4722,Z920,Z920⟩,⟨(R (R Z1894 u33 33) u53 53),Z7059,(R (R Z1894 u33 33) u53 53),(R (R Z1894 u33 33) u53 53)⟩,⟨Z2786,(R Z7613 u83 83),Z2786,Z2786⟩,Z3762⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4114,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1307,(R Z6413 u83 83),Z1307,Z1307⟩,⟨Z2116,Z7305,Z2116,Z2116⟩,⟨Z3115,(R Z7725 u89 89),Z3115,Z3115⟩⟩,⟨⟨Z400,Z4338,Z400,Z400⟩,⟨Z1502,(R Z6813 u83 83),Z1502,Z1502⟩,⟨(R u112 Z2280 112),Z7408,(R u112 Z2280 112),(R u112 Z2280 112)⟩,Z3337⟩,⟨⟨Z648,(R Z4566 u100 100),Z648,Z648⟩,⟨(R u96 Z1649 96),(R (R Z6967 u83 83) u119 119),(R u96 Z1649 96),(R u96 Z1649 96)⟩,⟨(R u116 (R u113 Z2549 113) 116),Z7538,(R u116 (R u113 Z2549 113) 116),(R u116 (R u113 Z2549 113) 116)⟩,Z3595⟩,⟨⟨Z1001,Z5158,Z1001,Z1001⟩,⟨Z1943,Z7087,Z1943,Z1943⟩,⟨Z2882,(R (R (R Z7640 u21 21) u85 85) u89 89),Z2882,Z2882⟩,Z3854⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3882,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1139,Z5442,Z1139,Z1139⟩,⟨Z1988,(R (R Z7113 u21 21) u85 85),Z1988,Z1988⟩,⟨Z2985,(R (R Z7664 u21 21) u85 85),Z2985,Z2985⟩⟩,⟨⟨Z287,Z4184,Z287,Z287⟩,⟨Z1368,Z6541,Z1368,Z1368⟩,⟨(R (R Z2185 u74 74) u110 110),(R (R Z7334 u21 21) u85 85),(R (R Z2185 u74 74) u110 110),(R (R Z2185 u74 74) u110 110)⟩,⟨Z3179,(R Z7765 u119 119),Z3179,Z3179⟩⟩,⟨⟨Z522,Z4416,Z522,Z522⟩,⟨(R u96 Z1549 96),Z6845,(R u96 Z1549 96),(R u96 Z1549 96)⟩,⟨Z2341,(R Z7439 u89 89),Z2341,Z2341⟩,Z3427⟩,⟨⟨Z745,Z4628,Z745,Z745⟩,⟨(R Z1760 u100 100),Z6993,(R Z1760 u100 100),(R Z1760 u100 100)⟩,⟨(R u116 (R Z2676 u115 115) 116),(R (R (R (R Z7574 u21 21) u83 83) u85 85) u119 119),(R u116 (R Z2676 u115 115) 116),(R u116 (R Z2676 u115 115) 116)⟩,Z3665⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z4010 u100 100),(R u1 Z101 1),(R u1 Z101 1)⟩,⟨(R (R Z1198 u85 85) u119 119),Z5733,(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R (R Z2029 u111 111) u119 119),(R Z7133 u119 119),(R (R Z2029 u111 111) u119 119),(R (R Z2029 u111 111) u119 119)⟩,⟨(R u51 Z3019 51),(R (R Z7686 u21 21) u85 85),(R u51 Z3019 51),(R u51 Z3019 51)⟩⟩,⟨⟨Z320,Z4234,Z320,Z320⟩,⟨Z1413,(R (R Z6736 u21 21) u85 85),Z1413,Z1413⟩,⟨Z2218,Z7354,Z2218,Z2218⟩,⟨Z3223,(R Z7793 u119 119),Z3223,Z3223⟩⟩,⟨⟨(R Z563 u67 67),Z4478,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u32 Z1580 32),Z6893,(R u32 Z1580 32),(R u32 Z1580 32)⟩,⟨(R u48 Z2402 48),(R Z7500 u83 83),(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3458⟩,⟨⟨(R u48 (R u32 Z797 32) 48),Z4682,(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,⟨Z1831,Z7021,Z1831,Z1831⟩,⟨(R (R Z2759 u50 50) u53 53),(R Z7595 u83 83),(R (R Z2759 u50 50) u53 53),(R (R Z2759 u50 50) u53 53)⟩,Z3706⟩⟩,⟨⟨⟨(R (R Z189 u67 67) u100 100),Z4070,(R (R Z189 u67 67) u100 100),(R (R Z189 u67 67) u100 100)⟩,⟨(R u96 Z1235 96),Z6159,(R u96 Z1235 96),(R u96 Z1235 96)⟩,⟨(R u112 Z2071 112),Z7155,(R u112 Z2071 112),(R u112 Z2071 112)⟩,⟨(R u116 Z3080 116),(R Z7704 u89 89),(R u116 Z3080 116),(R u116 Z3080 116)⟩⟩,⟨⟨Z378,Z4294,Z378,Z378⟩,⟨(R u96 Z1451 96),Z6777,(R u96 Z1451 96),(R u96 Z1451 96)⟩,⟨(R u48 Z2247 48),(R Z7388 u119 119),(R u48 Z2247 48),(R u48 Z2247 48)⟩,⟨(R u112 (R u96 Z3306 96) 112),Z7831,(R u112 (R u96 Z3306 96) 112),(R u112 (R u96 Z3306 96) 112)⟩⟩,⟨⟨Z621,Z4530,Z621,Z621⟩,⟨(R u32 Z1630 32),Z6949,(R u32 Z1630 32),(R u32 Z1630 32)⟩,⟨(R u48 Z2469 48),(R Z7519 u89 89),(R u48 Z2469 48),(R u48 Z2469 48)⟩,Z3515⟩,⟨⟨Z941,Z4924,Z941,Z941⟩,⟨Z1905,Z7066,Z1905,Z1905⟩,⟨Z2797,(R (R Z7623 u83 83) u119 119),Z2797,Z2797⟩,Z3816⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4126,(R u65 Z238 65),(R u65 Z238 65)⟩,⟨(R u10 Z1313 10),(R (R (R Z6451 u21 21) u85 85) u89 89),(R u10 Z1313 10),(R u10 Z1313 10)⟩,⟨Z2133,Z7311,Z2133,Z2133⟩,⟨(R (R Z3131 u53 53) u57 57),(R Z7730 u89 89),(R (R Z3131 u53 53) u57 57),(R (R Z3131 u53 53) u57 57)⟩⟩,⟨⟨Z405,Z4354,Z405,Z405⟩,⟨(R (R Z1517 u85 85) u89 89),(R (R Z6819 u21 21) u85 85),(R (R Z1517 u85 85) u89 89),(R (R Z1517 u85 85) u89 89)⟩,⟨Z2295,(R Z7414 u83 83),Z2295,Z2295⟩,Z3372⟩,⟨⟨Z665,(R Z4578 u100 100),Z665,Z665⟩,⟨(R u96 Z1653 96),(R (R Z6973 u21 21) u85 85),(R u96 Z1653 96),(R u96 Z1653 96)⟩,⟨(R u113 Z2553 113),Z7544,(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3615⟩,⟨⟨(R u116 Z1030 116),Z5235,(R u116 Z1030 116),(R u116 Z1030 116)⟩,⟨Z1951,(R (R (R Z7095 u21 21) u83 83) u85 85),Z1951,Z1951⟩,⟨(R u113 Z2924 113),(R (R Z7645 u21 21) u85 85),(R u113 Z2924 113),(R u113 Z2924 113)⟩,Z3861⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z3886,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1143 u85 85),Z5591,(R Z1143 u85 85),(R Z1143 u85 85)⟩,⟨Z1996,(R (R Z7117 u21 21) u85 85),Z1996,Z1996⟩,⟨Z2993,(R (R (R Z7669 u21 21) u85 85) u119 119),Z2993,Z2993⟩⟩,⟨⟨Z293,Z4198,Z293,Z293⟩,⟨Z1374,(R Z6613 u119 119),Z1374,Z1374⟩,⟨Z2191,(R (R (R Z7339 u21 21) u85 85) u119 119),Z2191,Z2191⟩,⟨Z3184,Z7771,Z3184,Z3184⟩⟩,⟨⟨(R Z534 u9 9),(R Z4430 u100 100),(R Z534 u9 9),(R Z534 u9 9)⟩,⟨(R u96 Z1559 96),(R Z6859 u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,⟨(R (R Z2345 u110 110) u111 111),Z7451,(R (R Z2345 u110 110) u111 111),(R (R Z2345 u110 110) u111 111)⟩,Z3434⟩,⟨⟨Z761,Z4642,Z761,Z761⟩,⟨Z1765,Z6999,Z1765,Z1765⟩,⟨(R u113 Z2712 113),(R (R Z7578 u83 83) u89 89),(R u113 Z2712 113),(R u113 Z2712 113)⟩,Z3672⟩⟩,⟨⟨⟨Z141,Z4024,Z141,Z141⟩,⟨(R u32 Z1203 32),Z6039,(R u32 Z1203 32),(R u32 Z1203 32)⟩,⟨(R u48 Z2038 48),Z7137,(R u48 Z2038 48),(R u48 Z2038 48)⟩,⟨Z3032,(R Z7690 u89 89),Z3032,Z3032⟩⟩,⟨⟨Z335,Z4250,Z335,Z335⟩,⟨(R u32 Z1420 32),Z6741,(R u32 Z1420 32),(R u32 Z1420 32)⟩,⟨Z2225,Z7360,Z2225,Z2225⟩,⟨Z3235,(R Z7799 u119 119),Z3235,Z3235⟩⟩,⟨⟨(R u10 Z568 10),Z4494,(R u10 Z568 10),(R u10 Z568 10)⟩,⟨(R u96 Z1600 96),Z6899,(R u96 Z1600 96),(R u96 Z1600 96)⟩,⟨(R u48 Z2406 48),(R (R Z7504 u21 21) u85 85),(R u48 Z2406 48),(R u48 Z2406 48)⟩,Z3464⟩,⟨⟨(R u112 (R u96 Z823 96) 112),Z4692,(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,⟨(R Z1842 u52 52),(R Z7031 u119 119),(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2775,(R (R Z7601 u83 83) u119 119),Z2775,Z2775⟩,Z3733⟩⟩,⟨⟨⟨Z194,(R Z4082 u100 100),Z194,Z194⟩,⟨(R u96 Z1242 96),Z6315,(R u96 Z1242 96),(R u96 Z1242 96)⟩,⟨Z2084,Z7293,Z2084,Z2084⟩,⟨(R u116 Z3092 116),(R Z7709 u89 89),(R u116 Z3092 116),(R u116 Z3092 116)⟩⟩,⟨⟨Z383,Z4310,Z383,Z383⟩,⟨(R u96 Z1458 96),(R Z6795 u89 89),(R u96 Z1458 96),(R u96 Z1458 96)⟩,⟨(R u48 Z2254 48),Z7395,(R u48 Z2254 48),(R u48 Z2254 48)⟩,⟨Z3321,(R Z7850 u119 119),Z3321,Z3321⟩⟩,⟨⟨Z628,Z4542,Z628,Z628⟩,⟨(R u32 Z1639 32),(R Z6955 u119 119),(R u32 Z1639 32),(R u32 Z1639 32)⟩,⟨(R u113 Z2507 113),(R Z7527 u119 119),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3555⟩,⟨⟨(R u51 Z946 51),Z4979,(R u51 Z946 51),(R u51 Z946 51)⟩,⟨Z1923,Z7073,Z1923,Z1923⟩,⟨Z2807,(R (R Z7629 u83 83) u119 119),Z2807,Z2807⟩,Z3829⟩⟩,⟨⟨⟨Z256,Z4142,Z256,Z256⟩,⟨(R u10 Z1324 10),(R (R Z6461 u21 21) u85 85),(R u10 Z1324 10),(R u10 Z1324 10)⟩,⟨Z2144,(R Z7316 u119 119),Z2144,Z2144⟩,⟨Z3135,(R Z7737 u119 119),Z3135,Z3135⟩⟩,⟨⟨(R (R Z455 u74 74) u89 89),Z4370,(R (R Z455 u74 74) u89 89),(R (R Z455 u74 74) u89 89)⟩,⟨(R u32 Z1521 32),(R (R Z6824 u21 21) u85 85),(R u32 Z1521 32),(R u32 Z1521 32)⟩,⟨Z2304,(R (R Z7424 u21 21) u85 85),Z2304,Z2304⟩,Z3384⟩,⟨⟨Z671,Z4590,Z671,Z671⟩,⟨(R u96 Z1658 96),(R (R (R Z6978 u21 21) u85 85) u119 119),(R u96 Z1658 96),(R u96 Z1658 96)⟩,⟨(R u113 Z2557 113),Z7549,(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3619⟩,⟨⟨(R Z1036 u83 83),Z5418,(R Z1036 u83 83),(R Z1036 u83 83)⟩,⟨Z1957,(R Z7099 u83 83),Z1957,Z1957⟩,⟨(R Z2942 u89 89),(R (R Z7650 u21 21) u85 85),(R Z2942 u89 89),(R Z2942 u89 89)⟩,Z3866⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z3980,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1148,(R Z5610 u100 100),Z1148,Z1148⟩,⟨Z2004,(R Z7121 u89 89),Z2004,Z2004⟩,⟨Z2997,(R (R (R Z7678 u21 21) u85 85) u119 119),Z2997,Z2997⟩⟩,⟨⟨Z297,Z4212,Z297,Z297⟩,⟨Z1380,(R Z6718 u83 83),Z1380,Z1380⟩,⟨Z2205,(R Z7343 u89 89),Z2205,Z2205⟩,⟨Z3202,Z7777,Z3202,Z3202⟩⟩,⟨⟨Z542,Z4446,Z542,Z542⟩,⟨Z1572,(R Z6874 u119 119),Z1572,Z1572⟩,⟨(R u48 Z2351 48),(R (R (R Z7489 u21 21) u83 83) u85 85),(R u48 Z2351 48),(R u48 Z2351 48)⟩,Z3445⟩,⟨⟨Z771,Z4654,Z771,Z771⟩,⟨(R u51 Z1775 51),Z7004,(R u51 Z1775 51),(R u51 Z1775 51)⟩,⟨Z2748,(R (R (R Z7584 u83 83) u89 89) u119 119),Z2748,Z2748⟩,Z3680⟩⟩,⟨⟨⟨Z159,Z4034,Z159,Z159⟩,⟨(R u32 Z1212 32),(R Z6119 u83 83),(R u32 Z1212 32),(R u32 Z1212 32)⟩,⟨(R u48 Z2045 48),Z7142,(R u48 Z2045 48),(R u48 Z2045 48)⟩,⟨(R Z3047 u115 115),(R Z7695 u89 89),(R Z3047 u115 115),(R Z3047 u115 115)⟩⟩,⟨⟨(R Z348 u67 67),Z4266,(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R u32 Z1430 32),Z6765,(R u32 Z1430 32),(R u32 Z1430 32)⟩,⟨Z2235,Z7370,Z2235,Z2235⟩,⟨(R Z3260 u111 111),Z7811,(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩,⟨⟨Z600,Z4510,Z600,Z600⟩,⟨(R u96 Z1604 96),Z6923,(R u96 Z1604 96),(R u96 Z1604 96)⟩,⟨(R u48 Z2410 48),(R (R Z7510 u21 21) u85 85),(R u48 Z2410 48),(R u48 Z2410 48)⟩,Z3489⟩,⟨⟨(R (R Z905 u17 17) u50 50),Z4706,(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,⟨Z1873,(R Z7055 u83 83),Z1873,Z1873⟩,⟨Z2782,(R Z7605 u83 83),Z2782,Z2782⟩,Z3758⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4098,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1255,(R (R (R Z6402 u21 21) u83 83) u85 85),Z1255,Z1255⟩,⟨(R (R (R Z2109 u9 9) u33 33) u57 57),Z7297,(R (R (R Z2109 u9 9) u33 33) u57 57),(R (R (R Z2109 u9 9) u33 33) u57 57)⟩,⟨Z3101,(R Z7715 u89 89),Z3101,Z3101⟩⟩,⟨⟨Z391,Z4322,Z391,Z391⟩,⟨Z1485,(R (R (R Z6806 u21 21) u83 83) u85 85),Z1485,Z1485⟩,⟨(R u48 Z2261 48),Z7403,(R u48 Z2261 48),(R u48 Z2261 48)⟩,Z3327⟩,⟨⟨Z638,(R Z4554 u100 100),Z638,Z638⟩,⟨(R u96 Z1645 96),(R Z6961 u83 83),(R u96 Z1645 96),(R u96 Z1645 96)⟩,⟨(R u113 Z2517 113),Z7532,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3572⟩,⟨⟨Z989,Z5089,Z989,Z989⟩,⟨Z1930,(R (R Z7083 u21 21) u85 85),Z1930,Z1930⟩,⟨(R Z2865 u52 52),(R (R (R Z7635 u21 21) u85 85) u89 89),(R Z2865 u52 52),(R Z2865 u52 52)⟩,Z3842⟩⟩,⟨⟨⟨Z263,Z4154,Z263,Z263⟩,⟨(R (R Z1354 u74 74) u89 89),(R (R (R Z6477 u21 21) u85 85) u119 119),(R (R Z1354 u74 74) u89 89),(R (R Z1354 u74 74) u89 89)⟩,⟨(R u10 Z2152 10),(R (R Z7321 u83 83) u89 89),(R u10 Z2152 10),(R u10 Z2152 10)⟩,⟨Z3145,Z7745,Z3145,Z3145⟩⟩,⟨⟨(R u10 Z478 10),Z4386,(R u10 Z478 10),(R u10 Z478 10)⟩,⟨(R u32 Z1531 32),(R (R Z6828 u21 21) u85 85),(R u32 Z1531 32),(R u32 Z1531 32)⟩,⟨Z2313,(R (R Z7429 u21 21) u85 85),Z2313,Z2313⟩,Z3395⟩,⟨⟨Z695,Z4602,Z695,Z695⟩,⟨(R u113 (R u65 Z1705 65) 113),(R Z6983 u89 89),(R u113 (R u65 Z1705 65) 113),(R u113 (R u65 Z1705 65) 113)⟩,⟨(R u51 (R u49 Z2588 49) 51),(R Z7562 u119 119),(R u51 (R u49 Z2588 49) 51),(R u51 (R u49 Z2588 49) 51)⟩,Z3635⟩,⟨⟨Z1112,Z5434,Z1112,Z1112⟩,⟨Z1966,(R Z7104 u83 83),Z1966,Z1966⟩,⟨Z2962,(R (R Z7655 u21 21) u85 85),Z2962,Z2962⟩,Z3874⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3879,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1134,Z5439,Z1134,Z1134⟩,⟨(R Z1975 u110 110),(R (R Z7109 u21 21) u85 85),(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨Z2973,(R (R Z7660 u21 21) u85 85),Z2973,Z2973⟩⟩,⟨⟨Z276,Z4174,Z276,Z276⟩,⟨Z1360,(R (R Z6485 u21 21) u85 85),Z1360,Z1360⟩,⟨Z2176,(R Z7330 u83 83),Z2176,Z2176⟩,⟨Z3157,Z7752,Z3157,Z3157⟩⟩,⟨⟨Z512,Z4406,Z512,Z512⟩,⟨(R u96 Z1546 96),(R Z6836 u89 89),(R u96 Z1546 96),(R u96 Z1546 96)⟩,⟨Z2338,(R Z7434 u89 89),Z2338,Z2338⟩,Z3418⟩,⟨⟨(R (R Z723 u74 74) u110 110),Z4618,(R (R Z723 u74 74) u110 110),(R (R Z723 u74 74) u110 110)⟩,⟨(R (R (R Z1736 u2 2) u33 33) u50 50),(R Z6989 u89 89),(R (R (R Z1736 u2 2) u33 33) u50 50),(R (R (R Z1736 u2 2) u33 33) u50 50)⟩,⟨(R u116 Z2667 116),(R (R (R Z7570 u21 21) u83 83) u85 85),(R u116 Z2667 116),(R u116 Z2667 116)⟩,Z3656⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3998,(R u1 Z92 1),(R u1 Z92 1)⟩,⟨(R (R Z1195 u83 83) u85 85),Z5633,(R (R Z1195 u83 83) u85 85),(R (R Z1195 u83 83) u85 85)⟩,⟨(R Z2025 u111 111),Z7129,(R Z2025 u111 111),(R Z2025 u111 111)⟩,⟨(R u51 Z3008 51),(R (R (R Z7683 u21 21) u85 85) u119 119),(R u51 Z3008 51),(R u51 Z3008 51)⟩⟩,⟨⟨Z309,Z4226,Z309,Z309⟩,⟨(R (R Z1408 u83 83) u89 89),Z6729,(R (R Z1408 u83 83) u89 89),(R (R Z1408 u83 83) u89 89)⟩,⟨Z2212,(R (R Z7349 u89 89) u119 119),Z2212,Z2212⟩,⟨(R Z3210 u110 110),Z7790,(R Z3210 u110 110),(R Z3210 u110 110)⟩⟩,⟨⟨(R Z559 u67 67),Z4466,(R Z559 u67 67),(R Z559 u67 67)⟩,⟨(R u32 Z1577 32),(R Z6890 u89 89),(R u32 Z1577 32),(R u32 Z1577 32)⟩,⟨(R u48 Z2362 48),(R Z7496 u83 83),(R u48 Z2362 48),(R u48 Z2362 48)⟩,Z3454⟩,⟨⟨(R u48 (R u32 Z787 32) 48),Z4670,(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1817 u67 67) u115 115),Z7017,(R (R Z1817 u67 67) u115 115),(R (R Z1817 u67 67) u115 115)⟩,⟨(R (R Z2756 u50 50) u53 53),(R Z7590 u83 83),(R (R Z2756 u50 50) u53 53),(R (R Z2756 u50 50) u53 53)⟩,Z3701⟩⟩,⟨⟨⟨Z178,Z4058,Z178,Z178⟩,⟨(R u32 Z1221 32),Z6141,(R u32 Z1221 32),(R u32 Z1221 32)⟩,⟨(R u112 Z2064 112),Z7150,(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨Z3075,(R (R Z7701 u89 89) u119 119),Z3075,Z3075⟩⟩,⟨⟨Z356,Z4282,Z356,Z356⟩,⟨(R u96 Z1445 96),Z6771,(R u96 Z1445 96),(R u96 Z1445 96)⟩,⟨(R Z2241 u111 111),Z7380,(R Z2241 u111 111),(R Z2241 u111 111)⟩,⟨(R u48 (R u32 Z3283 32) 48),(R Z7823 u119 119),(R u48 (R u32 Z3283 32) 48),(R u48 (R u32 Z3283 32) 48)⟩⟩,⟨⟨(R Z617 u74 74),Z4522,(R Z617 u74 74),(R Z617 u74 74)⟩,⟨Z1624,(R Z6946 u83 83),Z1624,Z1624⟩,⟨(R u48 Z2461 48),(R Z7515 u89 89),(R u48 Z2461 48),(R u48 Z2461 48)⟩,Z3500⟩,⟨⟨Z932,Z4726,Z932,Z932⟩,⟨(R (R Z1896 u33 33) u53 53),Z7060,(R (R Z1896 u33 33) u53 53),(R (R Z1896 u33 33) u53 53)⟩,⟨(R u51 Z2794 51),(R (R Z7614 u83 83) u119 119),(R u51 Z2794 51),(R u51 Z2794 51)⟩,Z3763⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4116,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1309,(R Z6415 u83 83),Z1309,Z1309⟩,⟨Z2122,(R (R Z7308 u21 21) u85 85),Z2122,Z2122⟩,⟨Z3121,(R (R Z7727 u89 89) u119 119),Z3121,Z3121⟩⟩,⟨⟨Z401,Z4342,Z401,Z401⟩,⟨Z1508,(R (R Z6814 u83 83) u119 119),Z1508,Z1508⟩,⟨(R u112 Z2281 112),Z7409,(R u112 Z2281 112),(R u112 Z2281 112)⟩,Z3339⟩,⟨⟨Z651,(R Z4568 u100 100),Z651,Z651⟩,⟨(R u96 Z1650 96),(R Z6969 u83 83),(R u96 Z1650 96),(R u96 Z1650 96)⟩,⟨(R u116 (R u113 Z2550 113) 116),Z7539,(R u116 (R u113 Z2550 113) 116),(R u116 (R u113 Z2550 113) 116)⟩,Z3596⟩,⟨⟨(R Z1014 u52 52),Z5163,(R Z1014 u52 52),(R Z1014 u52 52)⟩,⟨Z1946,Z7088,Z1946,Z1946⟩,⟨(R u116 Z2885 116),(R (R (R Z7641 u21 21) u85 85) u89 89),(R u116 Z2885 116),(R u116 Z2885 116)⟩,Z3858⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3883,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1140,Z5492,Z1140,Z1140⟩,⟨Z1989,(R (R (R Z7114 u21 21) u85 85) u119 119),Z1989,Z1989⟩,⟨Z2988,(R (R Z7665 u21 21) u85 85),Z2988,Z2988⟩⟩,⟨⟨Z288,Z4186,Z288,Z288⟩,⟨Z1369,Z6557,Z1369,Z1369⟩,⟨(R (R Z2187 u74 74) u110 110),(R (R Z7335 u21 21) u85 85),(R (R Z2187 u74 74) u110 110),(R (R Z2187 u74 74) u110 110)⟩,⟨Z3180,Z7766,Z3180,Z3180⟩⟩,⟨⟨Z529,Z4418,Z529,Z529⟩,⟨(R u96 Z1556 96),Z6851,(R u96 Z1556 96),(R u96 Z1556 96)⟩,⟨(R (R Z2342 u110 110) u111 111),(R Z7441 u89 89),(R (R Z2342 u110 110) u111 111),(R (R Z2342 u110 110) u111 111)⟩,Z3428⟩,⟨⟨Z747,Z4630,Z747,Z747⟩,⟨(R Z1761 u100 100),Z6994,(R Z1761 u100 100),(R Z1761 u100 100)⟩,⟨(R u116 (R (R Z2677 u100 100) u115 115) 116),(R (R (R Z7575 u21 21) u83 83) u85 85),(R u116 (R (R Z2677 u100 100) u115 115) 116),(R u116 (R (R Z2677 u100 100) u115 115) 116)⟩,Z3666⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4014,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨(R (R Z1199 u83 83) u119 119),Z5800,(R (R Z1199 u83 83) u119 119),(R (R Z1199 u83 83) u119 119)⟩,⟨Z2030,Z7134,Z2030,Z2030⟩,⟨Z3026,(R (R Z7687 u21 21) u85 85),Z3026,Z3026⟩⟩,⟨⟨Z326,Z4238,Z326,Z326⟩,⟨(R u32 Z1414 32),Z6738,(R u32 Z1414 32),(R u32 Z1414 32)⟩,⟨Z2219,Z7355,Z2219,Z2219⟩,⟨Z3232,Z7794,Z3232,Z3232⟩⟩,⟨⟨(R Z564 u67 67),Z4482,(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R u32 Z1581 32),Z6894,(R u32 Z1581 32),(R u32 Z1581 32)⟩,⟨(R u48 Z2403 48),(R (R (R Z7501 u21 21) u85 85) u89 89),(R u48 Z2403 48),(R u48 Z2403 48)⟩,Z3460⟩,⟨⟨(R u112 (R u96 Z813 96) 112),Z4686,(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,⟨Z1833,(R Z7027 u119 119),Z1833,Z1833⟩,⟨Z2762,(R Z7597 u83 83),Z2762,Z2762⟩,Z3716⟩⟩,⟨⟨⟨(R (R Z190 u67 67) u100 100),Z4074,(R (R Z190 u67 67) u100 100),(R (R Z190 u67 67) u100 100)⟩,⟨(R u96 Z1236 96),(R (R Z6245 u21 21) u85 85),(R u96 Z1236 96),(R u96 Z1236 96)⟩,⟨(R u112 Z2076 112),(R Z7163 u119 119),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨Z3081,(R Z7705 u89 89),Z3081,Z3081⟩⟩,⟨⟨Z379,Z4298,Z379,Z379⟩,⟨(R u96 Z1452 96),(R (R Z6781 u21 21) u85 85),(R u96 Z1452 96),(R u96 Z1452 96)⟩,⟨(R u48 Z2248 48),(R Z7392 u119 119),(R u48 Z2248 48),(R u48 Z2248 48)⟩,⟨(R u112 (R u96 Z3309 96) 112),(R Z7843 u119 119),(R u112 (R u96 Z3309 96) 112),(R u112 (R u96 Z3309 96) 112)⟩⟩,⟨⟨Z622,Z4532,Z622,Z622⟩,⟨(R u32 Z1633 32),Z6951,(R u32 Z1633 32),(R u32 Z1633 32)⟩,⟨(R u48 Z2471 48),Z7522,(R u48 Z2471 48),(R u48 Z2471 48)⟩,Z3528⟩,⟨⟨(R u51 Z943 51),Z4953,(R u51 Z943 51),(R u51 Z943 51)⟩,⟨Z1911,(R Z7069 u83 83),Z1911,Z1911⟩,⟨(R u51 Z2804 51),(R Z7625 u83 83),(R u51 Z2804 51),(R u51 Z2804 51)⟩,Z3817⟩⟩,⟨⟨⟨Z247,Z4130,Z247,Z247⟩,⟨(R u10 Z1315 10),(R (R (R Z6452 u21 21) u85 85) u89 89),(R u10 Z1315 10),(R u10 Z1315 10)⟩,⟨Z2134,Z7312,Z2134,Z2134⟩,⟨Z3132,(R Z7732 u89 89),Z3132,Z3132⟩⟩,⟨⟨(R u65 Z443 65),Z4358,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R (R Z1518 u85 85) u89 89),(R (R Z6820 u21 21) u85 85),(R (R Z1518 u85 85) u89 89),(R (R Z1518 u85 85) u89 89)⟩,⟨Z2300,(R (R Z7419 u83 83) u119 119),Z2300,Z2300⟩,Z3375⟩,⟨⟨Z666,(R Z4582 u100 100),Z666,Z666⟩,⟨(R u96 Z1654 96),(R (R Z6974 u21 21) u85 85),(R u96 Z1654 96),(R u96 Z1654 96)⟩,⟨(R u113 Z2554 113),Z7545,(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3616⟩,⟨⟨(R u116 Z1031 116),Z5240,(R u116 Z1031 116),(R u116 Z1031 116)⟩,⟨Z1953,(R (R Z7096 u83 83) u89 89),Z1953,Z1953⟩,⟨(R u113 Z2930 113),(R (R Z7647 u21 21) u85 85),(R u113 Z2930 113),(R u113 Z2930 113)⟩,Z3862⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z3974,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z1144 u85 85),Z5592,(R Z1144 u85 85),(R Z1144 u85 85)⟩,⟨Z1998,(R Z7118 u89 89),Z1998,Z1998⟩,⟨Z2994,(R (R Z7670 u21 21) u85 85),Z2994,Z2994⟩⟩,⟨⟨Z294,Z4202,Z294,Z294⟩,⟨Z1375,Z6641,Z1375,Z1375⟩,⟨Z2202,(R (R Z7340 u21 21) u85 85),Z2202,Z2202⟩,⟨Z3189,(R Z7772 u119 119),Z3189,Z3189⟩⟩,⟨⟨(R Z536 u9 9),Z4434,(R Z536 u9 9),(R Z536 u9 9)⟩,⟨(R u96 Z1560 96),Z6861,(R u96 Z1560 96),(R u96 Z1560 96)⟩,⟨(R Z2346 u110 110),(R Z7457 u119 119),(R Z2346 u110 110),(R Z2346 u110 110)⟩,Z3437⟩,⟨⟨Z762,Z4646,Z762,Z762⟩,⟨Z1770,Z7000,Z1770,Z1770⟩,⟨(R u113 Z2713 113),(R (R Z7579 u83 83) u89 89),(R u113 Z2713 113),(R u113 Z2713 113)⟩,Z3675⟩⟩,⟨⟨⟨Z149,Z4026,Z149,Z149⟩,⟨(R u32 Z1206 32),Z6063,(R u32 Z1206 32),(R u32 Z1206 32)⟩,⟨(R u48 Z2039 48),Z7138,(R u48 Z2039 48),(R u48 Z2039 48)⟩,⟨Z3035,(R Z7692 u89 89),Z3035,Z3035⟩⟩,⟨⟨Z336,Z4254,Z336,Z336⟩,⟨(R u32 Z1424 32),Z6743,(R u32 Z1424 32),(R u32 Z1424 32)⟩,⟨Z2229,Z7361,Z2229,Z2229⟩,⟨Z3236,Z7800,Z3236,Z3236⟩⟩,⟨⟨(R u10 Z581 10),Z4498,(R u10 Z581 10),(R u10 Z581 10)⟩,⟨(R u96 Z1601 96),(R (R Z6920 u21 21) u85 85),(R u96 Z1601 96),(R u96 Z1601 96)⟩,⟨(R u48 Z2407 48),(R (R Z7507 u21 21) u85 85),(R u48 Z2407 48),(R u48 Z2407 48)⟩,Z3465⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4694,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R Z1843 u52 52),(R Z7032 u119 119),(R Z1843 u52 52),(R Z1843 u52 52)⟩,⟨Z2776,(R Z7602 u83 83),Z2776,Z2776⟩,Z3735⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z4084 u100 100),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1244 96),(R (R Z6353 u21 21) u85 85),(R u96 Z1244 96),(R u96 Z1244 96)⟩,⟨(R (R Z2105 u9 9) u33 33),(R Z7294 u83 83),(R (R Z2105 u9 9) u33 33),(R (R Z2105 u9 9) u33 33)⟩,⟨(R u116 Z3093 116),(R Z7710 u89 89),(R u116 Z3093 116),(R u116 Z3093 116)⟩⟩,⟨⟨Z385,Z4314,Z385,Z385⟩,⟨Z1466,(R Z6802 u119 119),Z1466,Z1466⟩,⟨(R u48 Z2255 48),Z7397,(R u48 Z2255 48),(R u48 Z2255 48)⟩,⟨Z3323,(R Z7851 u119 119),Z3323,Z3323⟩⟩,⟨⟨Z632,Z4546,Z632,Z632⟩,⟨(R u32 Z1642 32),Z6956,(R u32 Z1642 32),(R u32 Z1642 32)⟩,⟨(R u113 Z2508 113),Z7528,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3559⟩,⟨⟨(R u51 Z954 51),Z4984,(R u51 Z954 51),(R u51 Z954 51)⟩,⟨Z1924,Z7074,Z1924,Z1924⟩,⟨Z2840,(R Z7632 u83 83),Z2840,Z2840⟩,Z3830⟩⟩,⟨⟨⟨Z257,Z4146,Z257,Z257⟩,⟨(R u10 Z1327 10),(R (R Z6462 u21 21) u85 85),(R u10 Z1327 10),(R u10 Z1327 10)⟩,⟨(R u10 Z2145 10),Z7317,(R u10 Z2145 10),(R u10 Z2145 10)⟩,⟨Z3137,Z7738,Z3137,Z3137⟩⟩,⟨⟨(R u10 Z471 10),Z4374,(R u10 Z471 10),(R u10 Z471 10)⟩,⟨(R u32 Z1522 32),(R (R (R Z6825 u21 21) u85 85) u119 119),(R u32 Z1522 32),(R u32 Z1522 32)⟩,⟨Z2306,(R (R Z7425 u21 21) u85 85),Z2306,Z2306⟩,Z3392⟩,⟨⟨(R u10 Z676 10),Z4594,(R u10 Z676 10),(R u10 Z676 10)⟩,⟨(R u113 (R u65 Z1695 65) 113),(R (R Z6979 u21 21) u85 85),(R u113 (R u65 Z1695 65) 113),(R u113 (R u65 Z1695 65) 113)⟩,⟨(R u113 Z2558 113),(R Z7557 u119 119),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3620⟩,⟨⟨Z1095,Z5431,Z1095,Z1095⟩,⟨Z1960,(R Z7100 u83 83),Z1960,Z1960⟩,⟨Z2946,(R (R Z7651 u21 21) u85 85),Z2946,Z2946⟩,Z3868⟩⟩⟩,⟨⟨⟨⟨(R u65 Z71 65),Z3982,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1154,(R Z5615 u100 100),Z1154,Z1154⟩,⟨Z2007,(R Z7123 u89 89),Z2007,Z2007⟩,⟨Z2998,(R (R Z7679 u21 21) u85 85),Z2998,Z2998⟩⟩,⟨⟨Z298,(R Z4214 u100 100),Z298,Z298⟩,⟨Z1385,(R (R Z6719 u21 21) u85 85),Z1385,Z1385⟩,⟨Z2207,(R Z7344 u89 89),Z2207,Z2207⟩,⟨(R Z3205 u110 110),(R Z7778 u119 119),(R Z3205 u110 110),(R Z3205 u110 110)⟩⟩,⟨⟨Z544,Z4450,Z544,Z544⟩,⟨(R u32 Z1573 32),(R Z6878 u119 119),(R u32 Z1573 32),(R u32 Z1573 32)⟩,⟨(R u48 Z2352 48),(R (R Z7490 u83 83) u89 89),(R u48 Z2352 48),(R u48 Z2352 48)⟩,Z3446⟩,⟨⟨(R Z772 u111 111),Z4658,(R Z772 u111 111),(R Z772 u111 111)⟩,⟨(R u51 Z1784 51),(R Z7005 u119 119),(R u51 Z1784 51),(R u51 Z1784 51)⟩,⟨Z2749,(R (R Z7585 u83 83) u89 89),Z2749,Z2749⟩,Z3684⟩⟩,⟨⟨⟨Z160,Z4042,Z160,Z160⟩,⟨(R u32 Z1215 32),(R (R Z6122 u21 21) u85 85),(R u32 Z1215 32),(R u32 Z1215 32)⟩,⟨(R u48 Z2047 48),Z7143,(R u48 Z2047 48),(R u48 Z2047 48)⟩,⟨(R Z3049 u115 115),(R Z7696 u89 89),(R Z3049 u115 115),(R Z3049 u115 115)⟩⟩,⟨⟨(R Z349 u67 67),Z4270,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R u32 Z1431 32),(R Z6766 u83 83),(R u32 Z1431 32),(R u32 Z1431 32)⟩,⟨(R Z2236 u111 111),(R Z7373 u119 119),(R Z2236 u111 111),(R Z2236 u111 111)⟩,⟨(R (R Z3261 u111 111) u119 119),(R Z7812 u119 119),(R (R Z3261 u111 111) u119 119),(R (R Z3261 u111 111) u119 119)⟩⟩,⟨⟨(R Z612 u74 74),(R Z4514 u100 100),(R Z612 u74 74),(R Z612 u74 74)⟩,⟨(R u96 Z1605 96),(R Z6928 u119 119),(R u96 Z1605 96),(R u96 Z1605 96)⟩,⟨(R u48 Z2411 48),(R (R Z7511 u21 21) u85 85),(R u48 Z2411 48),(R u48 Z2411 48)⟩,Z3491⟩,⟨⟨(R (R (R Z906 u2 2) u17 17) u50 50),Z4710,(R (R (R Z906 u2 2) u17 17) u50 50),(R (R (R Z906 u2 2) u17 17) u50 50)⟩,⟨Z1875,(R (R Z7056 u21 21) u85 85),Z1875,Z1875⟩,⟨Z2783,(R (R Z7608 u83 83) u119 119),Z2783,Z2783⟩,Z3759⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4102,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z6403 u21 21) u83 83) u85 85),(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,⟨Z2110,Z7298,Z2110,Z2110⟩,⟨Z3105,(R Z7716 u89 89),Z3105,Z3105⟩⟩,⟨⟨Z392,Z4326,Z392,Z392⟩,⟨(R Z1488 u21 21),(R (R Z6807 u83 83) u89 89),(R Z1488 u21 21),(R Z1488 u21 21)⟩,⟨(R u112 Z2269 112),Z7404,(R u112 Z2269 112),(R u112 Z2269 112)⟩,Z3328⟩,⟨⟨(R Z643 u9 9),(R Z4556 u100 100),(R Z643 u9 9),(R Z643 u9 9)⟩,⟨(R u96 Z1646 96),(R Z6962 u83 83),(R u96 Z1646 96),(R u96 Z1646 96)⟩,⟨(R u113 Z2519 113),(R Z7535 u119 119),(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3579⟩,⟨⟨Z990,Z5091,Z990,Z990⟩,⟨Z1931,(R Z7084 u89 89),Z1931,Z1931⟩,⟨(R Z2866 u52 52),(R (R (R Z7636 u21 21) u85 85) u89 89),(R Z2866 u52 52),(R Z2866 u52 52)⟩,Z3847⟩⟩,⟨⟨⟨Z267,Z4158,Z267,Z267⟩,⟨(R Z1355 u89 89),(R (R (R Z6478 u21 21) u85 85) u119 119),(R Z1355 u89 89),(R Z1355 u89 89)⟩,⟨(R u10 Z2156 10),(R Z7322 u83 83),(R u10 Z2156 10),(R u10 Z2156 10)⟩,⟨Z3147,Z7746,Z3147,Z3147⟩⟩,⟨⟨(R u10 (R (R Z480 u2 2) u9 9) 10),Z4390,(R u10 (R (R Z480 u2 2) u9 9) 10),(R u10 (R (R Z480 u2 2) u9 9) 10)⟩,⟨(R u32 Z1532 32),(R Z6830 u89 89),(R u32 Z1532 32),(R u32 Z1532 32)⟩,⟨Z2314,(R (R (R Z7430 u21 21) u85 85) u119 119),Z2314,Z2314⟩,Z3397⟩,⟨⟨Z705,Z4606,Z705,Z705⟩,⟨Z1712,(R Z6984 u89 89),Z1712,Z1712⟩,⟨(R u51 (R u49 Z2589 49) 51),(R Z7563 u119 119),(R u51 (R u49 Z2589 49) 51),(R u51 (R u49 Z2589 49) 51)⟩,Z3637⟩,⟨⟨Z1113,Z5435,Z1113,Z1113⟩,⟨Z1969,(R Z7105 u83 83),Z1969,Z1969⟩,⟨Z2965,(R (R (R Z7656 u21 21) u85 85) u119 119),Z2965,Z2965⟩,Z3875⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35665 ok35665)
