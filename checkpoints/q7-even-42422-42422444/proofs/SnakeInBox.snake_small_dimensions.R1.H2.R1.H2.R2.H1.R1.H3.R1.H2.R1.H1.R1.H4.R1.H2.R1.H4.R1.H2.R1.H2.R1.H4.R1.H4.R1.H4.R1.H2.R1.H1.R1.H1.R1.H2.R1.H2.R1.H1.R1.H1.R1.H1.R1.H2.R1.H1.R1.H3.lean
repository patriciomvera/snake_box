import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1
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
private def s16997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 10805526638) (lf 90117) (lf 90117)) (node (lf 12685107373) (lf 1107994367903711258) (lf 12685107373) (lf 12685107373)) (lf 1826977) (lf 3342715)) (node (node (lf 927837191354310794) (lf 9002686724887965515788) (lf 927837191354310794) (lf 927837191354310794)) (node (lf 1646665) (lf 7305793449980110340134) (lf 1646665) (lf 1646665)) (lf 69827109511223) (lf 1080963973643788342)) (node (node (lf 105014031999119) (lf 882783596853805070) (lf 105014031999119) (lf 105014031999119)) (node (lf 16174948559) (lf 1044950569653698642) (lf 16174948559) (lf 16174948559)) (lf 3318163) (lf 918836589168787486)) (node (node (lf 61026049777679) (lf 1098960780235407382) (lf 61026049777679) (lf 61026049777679)) (lf 5973401685) (lf 3227975) (lf 9298239996915272777818))) (node (node (node (lf 40133852274697) (lf 9002650693891923230728) (lf 40133852274697) (lf 40133852274697)) (node (lf 12819292335) (lf 91262820859940) (lf 12819292335) (lf 12819292335)) (lf 1621361844068098120) (lf 918813493921603600)) (node (node (lf 14161207443) (lf 1044912086343516172) (lf 14161207443) (lf 14161207443)) (node (lf 128106595131529) (lf 1098969576329035814) (lf 128106595131529) (lf 128106595131529)) (lf 113643749955257345633878072) (lf 1080976068271767619)) (node (node (lf 24741763391493) (lf 1107963581577854990) (lf 24741763391493) (lf 24741763391493)) (lf 119860996235410) (lf 3293463) (lf 8855247897879028072492)) (node (node (lf 11879686313) (lf 9002893895968383074326) (lf 11879686313) (lf 11879686313)) (lf 67626206978131) (lf 3391829) (lf 88520752660502))) (node (node (node (lf 9597722763) (lf 7748380183268449107976) (lf 9597722763) (lf 9597722763)) (node (lf 1515681) (lf 134148203626532) (lf 1515681) (lf 1515681)) (lf 1639371844329504812) (lf 1080949679992627228)) (node (node (lf 1252047979033116695) (lf 1107962482066341900) (lf 1252047979033116695) (lf 1252047979033116695)) (node (lf 59928551661581) (lf 135248118464562) (lf 59928551661581) (lf 59928551661581)) (lf 114852675792889672658288700) (lf 1135039055815114819)) (node (node (lf 22542605918217) (lf 882783599672721422) (lf 22542605918217) (lf 22542605918217)) (lf 14832804037) (lf 3162407) (lf 1135009372356706350)) (node (node (lf 31339772796967) (lf 135247849357338) (lf 31339772796967) (lf 31339772796967)) (lf 8389369885) (lf 3228003) (lf 107762944606258))) (node (node (node (lf 918828892453707914) (lf 1044909887589253128) (lf 918828892453707914) (lf 918828892453707914)) (node (lf 117111747322053) (lf 115455969345572) (lf 117111747322053) (lf 117111747322053)) (lf 1153054011328954544) (lf 927836086473351212)) (node (node (lf 1270064574820999178) (lf 945832894944395276) (lf 1270064574820999178) (lf 1270064574820999178)) (node (lf 114912858267791) (lf 107759522381892) (lf 114912858267791) (lf 114912858267791)) (lf 1056893) (lf 837761900136955932)) (node (node (lf 7315267629) (lf 882787994900316182) (lf 7315267629) (lf 7315267629)) (lf 119311441649815) (lf 3309875) (lf 1135026965348057178)) (node (node (lf 8120639513) (lf 7248166938) (lf 8120639513) (lf 8120639513)) (lf 8523604055) (lf 3506545) (lf 108862456561734)))) (node (node (node (node (lf 1204363) (lf 141303753949302) (lf 1204363) (lf 1204363)) (node (lf 12684992669) (lf 115456103563290) (lf 12684992669) (lf 12684992669)) (lf 1810593) (lf 3359103)) (node (node (lf 82209907429036952849072136) (lf 747674506507796492) (lf 82209907429036952849072136) (lf 82209907429036952849072136)) (node (lf 57729259986953) (lf 9076680881059448520742) (lf 57729259986953) (lf 57729259986953)) (lf 1684415537855774774) (lf 116560715481155)) (node (node (lf 999903581619609750) (lf 78072573542414) (lf 999903581619609750) (lf 999903581619609750)) (node (lf 14027432081) (lf 1108000964973789266) (lf 14027432081) (lf 14027432081)) (lf 3514795) (lf 1080966175754420254)) (node (node (lf 104465417232526) (lf 747680008897871894) (lf 104465417232526) (lf 104465417232526)) (lf 5973385241) (lf 3457353) (lf 725157614727577612))) (node (node (node (lf 110512261177481) (lf 675614718144200712) (lf 110512261177481) (lf 110512261177481)) (node (lf 17114325167) (lf 1044926379994693668) (lf 17114325167) (lf 17114325167)) (lf 132506789159081) (lf 1080943082922860560)) (node (node (lf 98966516727954) (lf 1107962482066227212) (lf 98966516727954) (lf 98966516727954)) (node (lf 7969930299079227113608) (lf 107759387836466) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 9445854497302812229816) (lf 963883575726948419)) (node (node (lf 1315079681179164676) (lf 7305658328797149446158) (lf 1315079681179164676) (lf 1315079681179164676)) (lf 51132995625029) (lf 3244315) (lf 981886984891613228)) (node (node (lf 16174686377) (lf 891795196839772182) (lf 16174686377) (lf 16174686377)) (lf 67626072694811) (lf 3490135) (lf 10804936730))) (node (node (node (lf 15944059559941) (lf 74774173073416) (lf 15944059559941) (lf 15944059559941)) (node (lf 9445588753034933305504) (lf 945863679390810148) (lf 9445588753034933305504) (lf 9445588753034933305504)) (lf 62129856700463) (lf 927828389891956766)) (node (node (lf 118209782210711) (lf 882782500026875916) (lf 118209782210711) (lf 118209782210711)) (node (lf 14832738501) (lf 891820485741428804) (lf 14832738501) (lf 14832738501)) (lf 2089087) (lf 837755302261784592)) (node (node (lf 57727112224777) (lf 891790798793261070) (lf 57727112224777) (lf 57727112224777)) (lf 1761367) (lf 3326247) (lf 9298239972726016966702)) (node (node (lf 30239992635415) (lf 891803990382395418) (lf 30239992635415) (lf 30239992635415)) (lf 14832853149) (lf 3178857) (lf 141303619682354))) (node (node (node (lf 43433863553039) (lf 6124958620587021942796) (lf 43433863553039) (lf 43433863553039)) (node (lf 14228750533) (lf 115456908869668) (lf 14228750533) (lf 14228750533)) (lf 68727329169461) (lf 1135001672419401772)) (node (node (lf 10478164998020239958028) (lf 1044912086612508684) (lf 10478164998020239958028) (lf 10478164998020239958028)) (node (lf 122609439662223) (lf 107760327704644) (lf 122609439662223) (lf 122609439662223)) (lf 2105597) (lf 900822190525055004)) (node (node (lf 7315234829) (lf 82470620053526) (lf 7315234829) (lf 7315234829)) (lf 135804116164807) (lf 3350935) (lf 1144052856300486780)) (node (node (lf 16711622837) (lf 8187691034) (lf 16711622837) (lf 16711622837)) (lf 17114587355) (lf 3228023) (lf 1157559258746617938)))) (node (node (node (node (lf 4630585349) (lf 7231754255613330292744) (lf 4630585349) (lf 4630585349)) (node (lf 4228309023) (lf 127551536955418) (lf 4228309023) (lf 4228309023)) (lf 2105553) (lf 3539327)) (node (node (lf 114908697059469) (lf 945832893064888332) (lf 114908697059469) (lf 114908697059469)) (node (lf 119310502125765) (lf 891803993872318502) (lf 119310502125765) (lf 119310502125765)) (lf 140204310192311) (lf 136351925076035)) (node (node (lf 270367) (lf 747675606019506190) (lf 270367) (lf 270367)) (node (lf 1728595) (lf 1099005860212736104) (lf 1728595) (lf 1728595)) (lf 3211535) (lf 981886984623177768)) (node (node (lf 3288702993) (lf 82470620250134) (lf 3288702993) (lf 3288702993)) (lf 14564384969) (lf 3490127) (lf 88520081686540))) (node (node (node (lf 109962438312073) (lf 945830694041632776) (lf 109962438312073) (lf 109962438312073)) (node (lf 1564861) (lf 1107976775717404708) (lf 1564861) (lf 1564861)) (lf 131957033337000) (lf 711652308504789016)) (node (node (lf 116560313417880) (lf 747674511339733004) (lf 116560313417880) (lf 116560313417880)) (node (lf 1695949) (lf 108858899480626) (lf 1695949) (lf 1695949)) (lf 207816154382459) (lf 1135020364117164099)) (node (node (lf 161631833489447) (lf 882783596854001678) (lf 161631833489447) (lf 161631833489447)) (lf 121510330785989) (lf 3440925) (lf 8043699245025388494892)) (node (node (lf 20535754803) (lf 3355738138) (lf 20535754803) (lf 20535754803)) (lf 122060556427474) (lf 3408225) (lf 10804936740))) (node (node (node (lf 42334217805837) (lf 891787500258377736) (lf 42334217805837) (lf 42334217805837)) (node (lf 1613893) (lf 107760327360548) (lf 1613893) (lf 1613893)) (lf 1648386740299874350) (lf 774711499381112872)) (node (node (lf 1253401) (lf 7748524300655548481548) (lf 1253401) (lf 1253401)) (node (lf 1695823) (lf 8560235113882099269700) (lf 1695823) (lf 1695823)) (lf 69826975227967) (lf 837755302798655512)) (node (node (lf 1044936279962468488) (lf 945833994456023054) (lf 1044936279962468488) (lf 1044936279962468488)) (lf 103367511432038939215151174) (lf 3244331) (lf 981894682412531784)) (node (node (lf 135802102669479) (lf 91266847391770) (lf 135802102669479) (lf 135802102669479)) (lf 16980353229) (lf 3244397) (lf 891820487016497220))) (node (node (node (lf 9961593105864873598986) (lf 8559928838321111941132) (lf 9961593105864873598986) (lf 9961593105864873598986)) (node (lf 1468216364308684866) (lf 135247849963556) (lf 1468216364308684866) (lf 1468216364308684866)) (lf 136905641074869) (lf 918829986596020270)) (node (node (lf 17044242358287) (lf 76974002110476) (lf 17044242358287) (lf 17044242358287)) (node (lf 7583965263) (lf 9002956972751445442630) (lf 7583965263) (lf 7583965263)) (lf 3187075) (lf 1135009371148746780)) (node (node (lf 103365905588364) (lf 82471559577622) (lf 103365905588364) (lf 103365905588364)) (lf 122609976533143) (lf 3506497) (lf 9371900864724097204300)) (node (node (lf 12752224443) (lf 107759522054170) (lf 12752224443) (lf 12752224443)) (lf 14967038111) (lf 3408249) (lf 127554154348648)))) (node (node (node (node (lf 1122313) (lf 7231763262812585050120) (lf 1122313) (lf 1122313)) (node (lf 8523341855) (lf 134148204118042) (lf 8523341855) (lf 8523341855)) (lf 1908841) (lf 774698305241579536)) (node (node (lf 7674638256168252850312) (lf 76969169682444) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 128107668906183) (lf 1044926380397887526) (lf 128107668906183) (lf 128107668906183)) (lf 139654554370230) (lf 1080973869248479299)) (node (node (lf 1319071) (lf 945833992576598030) (lf 1319071) (lf 1319071)) (lf 120410953392339) (lf 3457297) (lf 9372026945722454507560)) (node (node (lf 11879702701) (lf 7748515298953851863062) (lf 11879702701) (lf 11879702701)) (lf 16711885001) (lf 3227987) (lf 88520215707662))) (node (node (node (lf 106507) (lf 945830694041714696) (lf 106507) (lf 106507)) (node (lf 1548465) (lf 115454224252964) (lf 1548465) (lf 1548465)) (lf 62129722466349) (lf 1080947480969371672)) (node (node (lf 47832447000599) (lf 945832893065084940) (lf 47832447000599) (lf 47832447000599)) (node (lf 1794255) (lf 115455969345586) (lf 1794255) (lf 1794255)) (lf 68727732084845) (lf 1144031961552699459)) (node (node (lf 11678318759) (lf 78072707956750) (lf 11678318759) (lf 11678318759)) (lf 16443416787) (lf 3178789) (lf 8855419034664868462636)) (node (node (lf 64324987412517) (lf 127550328438810) (lf 64324987412517) (lf 64324987412517)) (lf 6241869853) (lf 3514795) (lf 141303753916452))) (node (node (node (lf 112711552966797) (lf 945830695786921992) (lf 112711552966797) (lf 112711552966797)) (node (lf 11953868503918762827842) (lf 1098987168514752548) (lf 11953868503918762827842) (lf 11953868503918762827842)) (lf 111225898279995991730552880) (lf 1144006672785104936)) (node (node (lf 10268893321) (lf 9076689873965052117004) (lf 10268893321) (lf 10268893321)) (node (lf 100949364644900102929432590) (lf 9076743947946906239044) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140754603131070) (lf 954865385785163800)) (node (node (lf 163830319906826) (lf 1107963581578461198) (lf 163830319906826) (lf 163830319906826)) (lf 103367511432038389123694614) (lf 3162419) (lf 981901279482298452)) (node (node (lf 3825655861) (lf 107756703334426) (lf 3825655861) (lf 3825655861)) (lf 6376087631) (lf 3244399) (lf 1157560357318737988))) (node (node (node (lf 783713206245908618) (lf 675616912335618060) (lf 783713206245908618) (lf 783713206245908618)) (node (lf 117661570236615) (lf 945847186716246054) (lf 117661570236615) (lf 117661570236615)) (lf 138554908508340) (lf 1080959575597277230)) (node (node (lf 52228882915343) (lf 9002686725987477143566) (lf 52228882915343) (lf 52228882915343)) (node (lf 5436416017) (lf 108859839316038) (lf 5436416017) (lf 5436416017)) (lf 3252619) (lf 837765198806106142)) (node (node (lf 4228243495) (lf 891795194289356822) (lf 4228243495) (lf 4228243495)) (lf 9076770979996205891734) (lf 3227973) (lf 9372062994310682837068)) (node (node (lf 1556667) (lf 1044943972181000218) (lf 1556667) (lf 1556667)) (lf 1827037) (lf 3187075) (lf 141303753916524))))) (node (node (node (node (node (lf 548869) (lf 17247977582) (lf 548869) (lf 548869)) (node (lf 16980091067) (lf 108859839004698) (lf 16980091067) (lf 16980091067)) (lf 1810649) (lf 3391869)) (node (node (lf 1187857) (lf 9076473701182937939980) (lf 1187857) (lf 1187857)) (node (lf 44535120453701) (lf 7748515307749944885286) (lf 44535120453701) (lf 44535120453701)) (lf 69826975031351) (lf 109963645616195)) (node (node (lf 122606218043535) (lf 891790796242763790) (lf 122606218043535) (lf 122606218043535)) (node (lf 14027448465) (lf 9076843034835289964626) (lf 14027448465) (lf 14027448465)) (lf 3326211) (lf 954865386187816990)) (node (node (lf 105015105872015) (lf 1107967979624366102) (lf 105015105872015) (lf 105015105872015)) (lf 5973401673) (lf 3293511) (lf 10805583994))) (node (node (node (lf 40134926016521) (lf 9076437670186895654920) (lf 40134926016521) (lf 40134926016521)) (node (lf 12819292319) (lf 882796790993436708) (lf 12819292319) (lf 12819292319)) (lf 1621357445551554600) (lf 927820693310562320)) (node (node (lf 14295441555) (lf 76973061996556) (lf 14295441555) (lf 14295441555)) (node (lf 128107132035209) (lf 1107976775717994534) (lf 128107132035209) (lf 128107132035209)) (lf 136905775554793) (lf 1117004865827602499)) (node (node (lf 29140078338053) (lf 78073513148430) (lf 29140078338053) (lf 29140078338053)) (lf 119861130453138) (lf 3424537) (lf 9297969755648862617644)) (node (node (lf 11879686289) (lf 9076680872263355498518) (lf 11879686289) (lf 11879686289)) (lf 67626206978075) (lf 3359063) (lf 882794047717539862))) (node (node (node (lf 1155211) (lf 882780298319118344) (lf 1155211) (lf 1155211)) (node (lf 2105529) (lf 135247849472036) (lf 2105529) (lf 2105529)) (lf 1639378441399271468) (lf 783713201077731358)) (node (node (lf 118209782161559) (lf 76974001635340) (lf 118209782161559) (lf 118209782161559)) (node (lf 12249052440094493409292) (lf 7748524331441874059332) (lf 12249052440094493409292) (lf 12249052440094493409292)) (lf 114852675792889672121417788) (lf 1144046255204073539)) (node (node (lf 57727112241189) (lf 9076680867865308987406) (lf 57727112241189) (lf 57727112241189)) (lf 16443482325) (lf 3211559) (lf 1144016571611463726)) (node (node (lf 31339772796951) (lf 8187576346) (lf 31339772796951) (lf 31339772796951)) (lf 14832853205) (lf 3260771) (lf 141302814277682))) (node (node (node (lf 918828892453732493) (lf 74774173548552) (lf 918828892453732493) (lf 918828892453732493)) (node (lf 116561924391109) (lf 115456103563300) (lf 116561924391109) (lf 116561924391109)) (lf 2007157) (lf 981879282807103532)) (node (node (lf 1270064574955216906) (lf 9002956940865608237068) (lf 1270064574955216906) (lf 1270064574955216906)) (node (lf 14966972615) (lf 1107993268392394820) (lf 14966972615) (lf 14966972615)) (lf 1056889) (lf 837764099160244252)) (node (node (lf 3020201997) (lf 891795194289274902) (lf 3020201997) (lf 3020201997)) (lf 122609976631495) (lf 3326259) (lf 1144034164602814554)) (node (node (lf 12416639129) (lf 7382384666) (lf 12416639129) (lf 12416639129)) (lf 8523603999) (lf 3539313) (lf 141300532609094)))) (node (node (node (node (lf 1196170) (lf 5239505895649074839560) (lf 1196170) (lf 1196170)) (node (lf 16980091053) (lf 1098993765584617498) (lf 16980091053) (lf 16980091053)) (lf 1777873) (lf 3383707)) (node (node (lf 82209907429036952849055752) (lf 76969169600524) (lf 82209907429036952849055752) (lf 82209907429036952849055752)) (node (lf 99135754527527676485877828) (lf 882796794617561126) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (lf 140204444672215) (lf 117660227125315)) (node (node (lf 999903581619609742) (lf 78072707760142) (lf 999903581619609742) (lf 999903581619609742)) (node (lf 16174948553) (lf 115456909082706) (lf 16174948553) (lf 16174948553)) (lf 3547567) (lf 1116994972773449758)) (node (node (lf 104465350049934) (lf 882787994900512790) (lf 104465350049934) (lf 104465350049934)) (lf 5973286937) (lf 3539277) (lf 725162012774154252))) (node (node (node (lf 92369178460297) (lf 9002686722688942260232) (lf 92369178460297) (lf 92369178460297)) (node (lf 17114325151) (lf 91266713174052) (lf 17114325151) (lf 17114325151)) (lf 136904835670185) (lf 1116971880478695440)) (node (node (lf 116558702772370) (lf 76974001520652) (lf 116558702772370) (lf 116558702772370)) (node (lf 8560262142083443769480) (lf 107759522054194) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 9445854497302006923448) (lf 981897974504865859)) (node (node (lf 1315079681447600132) (lf 7748380186566983991310) (lf 1315079681447600132) (lf 1315079681447600132)) (lf 64327135158341) (lf 3277083) (lf 1116994973712973868)) (node (node (lf 16174686353) (lf 891795197779296278) (lf 16174686353) (lf 16174686353)) (lf 12765696389844770185298) (lf 3490139) (lf 107762944606234))) (node (node (node (lf 24740957921293) (lf 7305793433487435923464) (lf 24740957921293) (lf 24740957921293)) (node (lf 565315) (lf 107759387836452) (lf 565315) (lf 565315)) (lf 69826438094895) (lf 963857187447791646)) (node (node (lf 963857191877664914) (lf 882782500161093644) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 13758931085) (lf 9002902928456405270596) (lf 13758931085) (lf 13758931085)) (lf 69827243729007) (lf 837756401773428752)) (node (node (lf 89464347826477860678582280) (lf 9002902898769591320590) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 65426781003847) (lf 3424553) (lf 981886985428484148)) (node (node (lf 65424633258023) (lf 945847186716147738) (lf 65424633258023) (lf 65424633258023)) (lf 14832804045) (lf 3211625) (lf 141303753916466))) (node (node (node (lf 43432789794827) (lf 639588116256112652) (lf 43432789794827) (lf 43432789794827)) (node (lf 1630279) (lf 127551536955428) (lf 1630279) (lf 1630279)) (lf 1675407238955171892) (lf 1144008871808360492)) (node (node (lf 14832345229) (lf 76973196804108) (lf 14832345229) (lf 14832345229)) (node (lf 1712209) (lf 8560235114981610897478) (lf 1712209) (lf 1712209)) (lf 2105593) (lf 981886983817871388)) (node (node (lf 59926403915789) (lf 82470754271254) (lf 59926403915789) (lf 59926403915789)) (lf 118211661586583) (lf 3408193) (lf 9371864833728054919240)) (node (node (lf 12416524441) (lf 891820483057057818) (lf 12416524441) (lf 12416524441)) (lf 14967070879) (lf 3252619) (lf 1157560358258262098)))) (node (node (node (node (lf 2483134469) (lf 7748263089678137262088) (lf 2483134469) (lf 2483134469)) (node (lf 8523341879) (lf 7382859802) (lf 8523341879) (lf 8523341879)) (lf 1712289) (lf 702640711203520528)) (node (node (lf 6493974569610265067656) (lf 76973061914636) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 128106595147973) (lf 945847188461338662) (lf 128106595147973) (lf 128106595147973)) (lf 139654621749462) (lf 138550948364355)) (node (node (lf 270365) (lf 78068681310222) (lf 270365) (lf 270365)) (lf 1522263958689046594) (lf 3244303) (lf 8855337967672552390696)) (node (node (lf 3288670225) (lf 82470754467862) (lf 3288670225) (lf 3288670225)) (lf 16711885015) (lf 3539279) (lf 882794047046451212))) (node (node (node (lf 900812294652559497) (lf 747672307484622856) (lf 900812294652559497) (lf 900812294652559497)) (node (lf 1564849) (lf 91267652698148) (lf 1564849) (lf 1564849)) (lf 136355079848104) (lf 783709902542848024)) (node (node (lf 1237015) (lf 9076545758776975998988) (lf 1237015) (lf 1237015)) (node (lf 1794253) (lf 108859033698354) (lf 1794253) (lf 1794253)) (lf 207816020156506) (lf 1144027563506122819)) (node (node (lf 161631833538599) (lf 891790796242960398) (lf 161631833538599) (lf 161631833538599)) (lf 14832804051) (lf 3359007) (lf 9371864818334892130348)) (node (node (lf 1482805) (lf 107756703219738) (lf 1482805) (lf 1482805)) (lf 1810525) (lf 3440993) (lf 10805411876))) (node (node (node (lf 81000834017446539126980612) (lf 9002902895471056437256) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 46734412161093) (lf 945864778902454308) (lf 46734412161093) (lf 46734412161093)) (lf 1974385) (lf 783718698635870248)) (node (node (lf 10330573028833030774806) (lf 891789699281633292) (lf 10330573028833030774806) (lf 10330573028833030774806)) (node (lf 61028197523471) (lf 945863681135755332) (lf 61028197523471) (lf 61028197523471)) (lf 115457138711704186634616894) (lf 837756402310299672)) (node (node (lf 1044936280432255112) (lf 9076743918260092289038) (lf 1044936280432255112) (lf 1044936280432255112)) (lf 103366625961301253300994070) (lf 3260715) (lf 981897980947415118)) (node (node (lf 135802505322663) (lf 1098969576328445978) (lf 135802505322663) (lf 135802505322663)) (lf 14832738461) (lf 3309933) (lf 107762944933956))) (node (node (node (lf 96216999387275) (lf 639588120148426764) (lf 96216999387275) (lf 96216999387275)) (node (lf 1468220762355195970) (lf 134148606820388) (lf 1468220762355195970) (lf 1468220762355195970)) (lf 138555110105300) (lf 927837185984978990)) (node (node (lf 34636696870935) (lf 675618011847245838) (lf 34636696870935) (lf 34636696870935)) (node (lf 5436465169) (lf 945864781586907206) (lf 5436465169) (lf 5436465169)) (lf 3195139) (lf 1144016570403504156)) (node (node (lf 12617883788) (lf 747680004066017302) (lf 12617883788) (lf 12617883788)) (lf 135804116066455) (lf 3522881) (lf 8855419052257054507084)) (node (node (lf 12752224443) (lf 1107993268392067098) (lf 12752224443) (lf 12752224443)) (lf 17114587343) (lf 3449251) (lf 141302814425192)))) (node (node (node (node (lf 13745036271621) (lf 7748272096877392019464) (lf 13745036271621) (lf 13745036271621)) (node (lf 12819325111) (lf 135247849963546) (lf 12819325111) (lf 12819325111)) (lf 66528037642313) (lf 783705504496336912)) (node (node (lf 7674638256168252833928) (lf 882782497342259212) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 128106595147913) (lf 91266847965222) (lf 128106595147913) (lf 128106595147913)) (lf 2039929) (lf 1144024264971190339)) (node (node (lf 1319069) (lf 78072573624334) (lf 1319069) (lf 1319069)) (lf 119861130461395) (lf 3490065) (lf 8855220876281263800364)) (node (node (lf 11879702697) (lf 8560172038198548529174) (lf 11879702697) (lf 11879702697)) (lf 14564270233) (lf 3277139) (lf 88520216379406))) (node (node (node (lf 1812062219) (lf 74774172958728) (lf 1812062219) (lf 1812062219)) (node (lf 1548449) (lf 127550328553508) (lf 1548449) (lf 1548449)) (lf 68726792233005) (lf 1116976278525206552)) (node (node (lf 47832447049751) (lf 1044912086343630860) (lf 47832447049751) (lf 47832447049751)) (node (lf 1794187) (lf 115456103563314) (lf 1794187) (lf 1794187)) (lf 68727732019293) (lf 1080983764853276739)) (node (node (lf 12215189671) (lf 7305793436785970806798) (lf 12215189671) (lf 12215189671)) (lf 134704738771141) (lf 3227941) (lf 9298140892434703007788)) (node (node (lf 11363716799950966136868) (lf 7248052250) (lf 11363716799950966136868) (lf 11363716799950966136868)) (lf 6241820749) (lf 3539297) (lf 10805526564))) (node (node (node (lf 774704907479523466) (lf 945830695921139720) (lf 774704907479523466) (lf 774704907479523466)) (node (lf 11953832472922519257092) (lf 1107994367903711268) (lf 11953832472922519257092) (lf 11953832472922519257092)) (lf 140753663492304) (lf 783720897659125804)) (node (node (lf 7969822190145161576584) (lf 891789700221157388) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 12322920488879339913230) (lf 945863682075279428) (lf 12322920488879339913230) (lf 12322920488879339913230)) (lf 1153061708849987774) (lf 963872585039921176)) (node (node (lf 19998801930) (lf 82465788215318) (lf 19998801930) (lf 19998801930)) (lf 119311441748167) (lf 3195187) (lf 981902378993926230)) (node (node (lf 3825655833) (lf 108856349179930) (lf 3825655833) (lf 3825655833)) (lf 8523604059) (lf 3285391) (lf 107760327360545))) (node (node (node (lf 927828394321764490) (lf 675616913275142156) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 13826064583) (lf 1044926379994791974) (lf 13826064583) (lf 13826064583)) (lf 1135043461982617780) (lf 1135002771931029550)) (node (node (lf 52231030431771) (lf 78067741704206) (lf 52231030431771) (lf 52231030431771)) (node (lf 7583965201) (lf 1098987168917782598) (lf 7583965201) (lf 7583965201)) (lf 3260675) (lf 837768497341038622)) (node (node (lf 3154436111) (lf 945838390623109142) (lf 3154436111) (lf 3154436111)) (lf 9076798002144061472918) (lf 3293509) (lf 9372081008709192351820)) (node (node (lf 4094074909) (lf 108858899480602) (lf 4094074909) (lf 4094074909)) (lf 1827033) (lf 3219847) (lf 10805526636))))) (node (node (node (node (node (lf 548875) (lf 1157560360539963508) (lf 548875) (lf 548875)) (node (lf 12685058205) (lf 1044950569250865178) (lf 12685058205) (lf 12685058205)) (lf 1810641) (lf 3416479)) (node (node (lf 9346855575561) (lf 675616918106980364) (lf 9346855575561) (lf 9346855575561)) (node (lf 57729259987013) (lf 882796793678037030) (lf 57729259987013) (lf 57729259987013)) (lf 1684415537923154006) (lf 112162668904515)) (node (node (lf 855771900802154638) (lf 945833992576516110) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 14027432137) (lf 1044950570459005010) (lf 14027432137) (lf 14027432137)) (lf 3350935) (lf 963872585442574366)) (node (node (lf 104465417232550) (lf 82471559659542) (lf 104465417232550) (lf 104465417232550)) (lf 5973401625) (lf 3342663) (lf 88519813840904))) (node (node (node (lf 40134926082057) (lf 675614714251886600) (lf 40134926082057) (lf 40134926082057)) (node (lf 17114325175) (lf 891803990382395428) (lf 17114325175) (lf 17114325175)) (lf 136905372803273) (lf 963849490866397200)) (node (node (lf 14295474323) (lf 76973196214284) (lf 14295474323) (lf 14295474323)) (node (lf 128107668906121) (lf 891820483057057842) (lf 128107668906121) (lf 128107668906121)) (lf 136905775554777) (lf 1135019264605519939)) (node (node (lf 1315079681447624741) (lf 747675606824828942) (lf 1315079681447624741) (lf 1315079681447624741)) (lf 1744981) (lf 3490073) (lf 918836590108311596)) (node (node (lf 16174686381) (lf 882787998524538902) (lf 16174686381) (lf 16174686381)) (lf 67626341195859) (lf 3424599) (lf 88520753250326))) (node (node (node (lf 1171595) (lf 891787497708077064) (lf 1171595) (lf 1171595)) (node (lf 1450145) (lf 8187691044) (lf 1450145) (lf 1450145)) (lf 69826572574799) (lf 102265185132574)) (node (node (lf 118208171532435) (lf 7305793435686459179020) (lf 118208171532435) (lf 118208171532435)) (node (lf 14027432133) (lf 8560181070686570725444) (lf 14027432133) (lf 14027432133)) (lf 140754468700348) (lf 1144050653250650179)) (node (node (lf 57728185999399) (lf 882783600478027790) (lf 57728185999399) (lf 57728185999399)) (lf 16443416773) (lf 3227943) (lf 9298077843139431333934)) (node (node (lf 65424767508503) (lf 91262820859930) (lf 65424767508503) (lf 65424767508503)) (lf 14832853197) (lf 3309923) (lf 17247862834))) (node (node (node (lf 1171471) (lf 639588114645499916) (lf 1171471) (lf 1171471)) (node (lf 13691846853) (lf 1098993765584617508) (lf 13691846853) (lf 13691846853)) (lf 68727597867093) (lf 1080958476085649452)) (node (node (lf 51129237069837) (lf 9076743917160580661260) (lf 51129237069837) (lf 51129237069837)) (node (lf 13893165199) (lf 107760327688260) (lf 13893165199) (lf 13893165199)) (lf 1056881) (lf 837765198671888412)) (node (node (lf 7315234853) (lf 945838390623027222) (lf 7315234853) (lf 7315234853)) (lf 135804653068499) (lf 3424565) (lf 1135039059975962736)) (node (node (lf 16711622839) (lf 134148203626522) (lf 16711622839) (lf 16711622839)) (lf 14967070935) (lf 3309941) (lf 1157559257941311558)))) (node (node (node (node (lf 872488965) (lf 630578717038575624) (lf 872488965) (lf 872488965)) (node (lf 16980091037) (lf 1108000964973576218) (lf 16980091037) (lf 16980091037)) (lf 2105561) (lf 3441023)) (node (node (lf 79724190736521) (lf 882782497342177292) (lf 79724190736521) (lf 79724190736521)) (node (lf 99135164195684672269221896) (lf 7748524314949199642662) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 140204444672183) (lf 119859250413635)) (node (node (lf 8191210140627843072142) (lf 1098956382188814350) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 14027399313) (lf 1108000964973805650) (lf 14027399313) (lf 14027399313)) (lf 3211529) (lf 1135009371282964510)) (node (node (lf 3288719405) (lf 891795194289471510) (lf 3288719405) (lf 3288719405)) (lf 8120901657) (lf 3359055) (lf 88520081489932))) (node (node (node (lf 109961364504713) (lf 9076473698983914684424) (lf 109961364504713) (lf 109961364504713)) (node (lf 516145) (lf 91266847391780) (lf 516145) (lf 516145)) (lf 136355549880520) (lf 1134986279256612880)) (node (node (lf 116560313385106) (lf 747674507313201164) (lf 116560313385106) (lf 116560313385106)) (node (lf 8560262142083443753096) (lf 107760327360562) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 9445854496202495295672) (lf 1080977167783411779)) (node (node (lf 1368103) (lf 747675610717143054) (lf 1368103) (lf 1368103)) (lf 12544308438262711230532) (lf 3293467) (lf 1135009372222488620)) (node (node (lf 168228903354419) (lf 8560235088593331830806) (lf 168228903354419) (lf 168228903354419)) (lf 14832853203) (lf 3318163) (lf 10805411866))) (node (node (node (lf 42333143965709) (lf 882780301943144456) (lf 42333143965709) (lf 42333143965709)) (node (lf 581699) (lf 107759522054180) (lf 581699) (lf 581699)) (lf 1648386740367253550) (lf 1080950779504255006)) (node (node (lf 963870386419859607) (lf 9076680866765797359628) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 14832738445) (lf 9076689904751377694788) (lf 14832738445) (lf 14832738445)) (lf 69827243663455) (lf 837764098354937872)) (node (node (lf 128104447402121) (lf 8560235084195285319694) (lf 128104447402121) (lf 128104447402121)) (lf 47834326425623) (lf 3162411) (lf 9371864822732938641460)) (node (node (lf 65424633258007) (lf 1044926379994693658) (lf 65424633258007) (lf 65424633258007)) (lf 16980353237) (lf 3228009) (lf 17247977522))) (node (node (node (lf 43433863667727) (lf 7231763265011608305676) (lf 43433863667727) (lf 43433863667727)) (node (lf 47834058006599) (lf 135247849947172) (lf 47834058006599) (lf 47834058006599)) (lf 139104933028053) (lf 102266258874414)) (node (node (lf 990895282853224588) (lf 1098955282677858316) (lf 990895282853224588) (lf 990895282853224588)) (node (lf 5436465229) (lf 945864780647383110) (lf 5436465229) (lf 5436465229)) (lf 2105585) (lf 1080966175620202524)) (node (node (lf 12617908397) (lf 1098960780235325462) (lf 12617908397) (lf 12617908397)) (lf 135804116164759) (lf 3440961) (lf 8855392028460266979400)) (node (node (lf 16711622825) (lf 945863679390810138) (lf 16711622825) (lf 16711622825)) (lf 14967038159) (lf 3277175) (lf 141301338030162)))) (node (node (node (node (lf 4630618117) (lf 639585916293333000) (lf 4630618117) (lf 4630618117)) (node (lf 4228243487) (lf 134148204101658) (lf 4228243487) (lf 4228243487)) (lf 9445732885817342951584) (lf 711647910458277904)) (node (node (lf 7674566190327676371080) (lf 76974001438732) (lf 7674566190327676371080) (lf 7674566190327676371080)) (node (lf 110514274869385) (lf 945847188595556390) (lf 110514274869385) (lf 110514274869385)) (lf 139654621749430) (lf 139650460008515)) (node (node (lf 270361) (lf 882783596853886990) (lf 270361) (lf 270361)) (lf 1522266157712302146) (lf 3293455) (lf 9371864816135868874792)) (node (node (lf 7583703081) (lf 82471559774230) (lf 7583703081) (lf 7583703081)) (lf 14564384921) (lf 3162451) (lf 141296640294924))) (node (node (node (lf 1138699) (lf 74770146426888) (lf 1138699) (lf 1138699)) (node (lf 1564833) (lf 107756703334436) (lf 1564833) (lf 1564833)) (lf 68727060930637) (lf 102264782479384)) (node (node (lf 30238650343447) (lf 882782497342373900) (lf 30238650343447) (lf 30238650343447)) (node (lf 14698520715) (lf 108859839004722) (lf 14698520715) (lf 14698520715)) (lf 207816154374234) (lf 1080980466318344259)) (node (node (lf 100617059377319) (lf 945833992576712718) (lf 100617059377319) (lf 100617059377319)) (lf 134704470319301) (lf 3490079) (lf 9150548925446248644652)) (node (node (lf 31339638579237) (lf 108856349065242) (lf 31339638579237) (lf 31339638579237)) (lf 6241869901) (lf 3473761) (lf 17247862820))) (node (node (node (lf 112709673787531) (lf 9076689871766028861448) (lf 112709673787531) (lf 112709673787531)) (node (lf 46734143692805) (lf 108858899480612) (lf 46734143692805) (lf 46734143692805)) (lf 62129856946281) (lf 102265856221224)) (node (node (lf 84628054252200188107210760) (lf 891789699415851020) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 12322920488879407095878) (lf 945863681269973060) (lf 12322920488879407095878) (lf 12322920488879407095878)) (lf 115457138711701987074490430) (lf 837764098891808792)) (node (node (lf 3154485259) (lf 945833995261329422) (lf 3154485259) (lf 3154485259)) (lf 103367511432038939215151126) (lf 3309867) (lf 1080977172749746254)) (node (node (lf 135801968320663) (lf 1107976775717404698) (lf 135801968320663) (lf 135801968320663)) (lf 16980353181) (lf 3342701) (lf 141300398391364))) (node (node (node (lf 96217938927759) (lf 9002650696090946486284) (lf 96217938927759) (lf 96217938927759)) (node (lf 1468220762757849154) (lf 882796790993535014) (lf 1468220762757849154) (lf 1468220762757849154)) (lf 138555110105268) (lf 963865983540813870)) (node (node (lf 52228882915351) (lf 675618012786769934) (lf 52228882915351) (lf 52228882915351)) (node (lf 7583965261) (lf 108859034009670) (lf 7583965261) (lf 7583965261)) (lf 3219847) (lf 837761900271173662)) (node (node (lf 103365905588364) (lf 82466727821334) (lf 103365905588364) (lf 103365905588364)) (lf 9076798002144061571270) (lf 3547567) (lf 9298140910026889052236)) (node (node (lf 12752224443) (lf 107760327360538) (lf 12752224443) (lf 12752224443)) (lf 17114587295) (lf 3506553) (lf 17247879276)))) (node (node (node (node (lf 40133315338245) (lf 8559928836122088685576) (lf 40133315338245) (lf 40133315338245)) (node (lf 12819325103) (lf 134148606820378) (lf 12819325103) (lf 12819325103)) (lf 66528037642281) (lf 102264245608464)) (node (node (lf 1237139) (lf 891789696731217932) (lf 1237139) (lf 1237139)) (node (lf 128107132035269) (lf 1107976775717978150) (lf 128107132035269) (lf 128107132035269)) (lf 66528440393833) (lf 927853678659469379)) (node (node (lf 1319065) (lf 78072707842062) (lf 1319065) (lf 1319065)) (lf 981902380739747986) (lf 3211543) (lf 9297942734051098345516)) (node (node (lf 11879702673) (lf 882787997585014806) (lf 11879702673) (lf 11879702673)) (lf 16711884953) (lf 3293523) (lf 141296774512654))) (node (node (node (lf 122891) (lf 1098953083654012936) (lf 122891) (lf 122891)) (node (lf 2105533) (lf 7248166948) (lf 2105533) (lf 2105533)) (lf 1639378441600868428) (lf 774704902311346204)) (node (node (lf 1252047977422454807) (lf 76973062111244) (lf 1252047977422454807) (lf 1252047977422454807)) (node (lf 119860593524874) (lf 127550597431346) (lf 119860593524874) (lf 119860593524874)) (lf 68727732019261) (lf 1144034160575987779)) (node (node (lf 12215238823) (lf 7748515294555805351950) (lf 12215238823) (lf 12215238823)) (lf 14564368581) (lf 3309861) (lf 9371927868729675431980)) (node (node (lf 134153036562613) (lf 7382269978) (lf 134153036562613) (lf 134153036562613)) (lf 6241820701) (lf 3162467) (lf 17247977508))) (node (node (node (lf 918820095555379338) (lf 9076743914961557405704) (lf 918820095555379338) (lf 918820095555379338)) (node (lf 11953868501719538221060) (lf 108859839004708) (lf 11953868501719538221060) (lf 11953868501719538221060)) (lf 140753663492272) (lf 102266124656684)) (node (node (lf 50029859676187) (lf 8560235083095773691916) (lf 50029859676187) (lf 50029859676187)) (node (lf 14027448519) (lf 9076843027138708570180) (lf 14027448519) (lf 14027448519)) (lf 140754602934462) (lf 981886983549435928)) (node (node (lf 19998818314) (lf 747680004065935382) (lf 19998818314) (lf 19998818314)) (lf 135804250415315) (lf 3227955) (lf 1080983769819512922)) (node (node (lf 3825639449) (lf 115454224252954) (lf 3825639449) (lf 3825639449)) (lf 6376087583) (lf 3375473) (lf 107760797564996))) (node (node (node (lf 927837190414786698) (lf 7748308127873434304524) (lf 927837190414786698) (lf 927837190414786698)) (node (lf 14362935495) (lf 91266713272358) (lf 14362935495) (lf 14362935495)) (lf 2023543) (lf 1144009971319988270)) (node (node (lf 86441664369572614550798350) (lf 747675606019424270) (lf 86441664369572614550798350) (lf 86441664369572614550798350)) (node (lf 14027448525) (lf 1107994368172539974) (lf 14027448525) (lf 14027448525)) (lf 3285391) (lf 837769596852682782)) (node (node (lf 7449468967) (lf 82470620135446) (lf 7449468967) (lf 7449468967)) (lf 9076798001593970114710) (lf 3342661) (lf 9298239990318203011150)) (node (node (lf 8389107765) (lf 108859033698330) (lf 8389107765) (lf 8389107765)) (lf 1827025) (lf 3244411) (lf 17247977580))))) (node (node (node (node (node (lf 141841429250052) (lf 141303619731572) (lf 141841429250052) (lf 141841429250052)) (node (lf 16980091061) (lf 115455969345562) (lf 16980091061) (lf 16980091061)) (lf 2105565) (lf 3506557)) (node (node (lf 44531361898505) (lf 76968230076428) (lf 44531361898505) (lf 44531361898505)) (node (lf 40136939708425) (lf 882796793812254758) (lf 40136939708425) (lf 40136939708425)) (lf 1684412239320891446) (lf 113262180548675)) (node (node (lf 999887088878010510) (lf 1044913185855062030) (lf 999887088878010510) (lf 999887088878010510)) (node (lf 16174948557) (lf 115456103776338) (lf 16174948557) (lf 16174948557)) (lf 3482023) (lf 981886983952089118)) (node (node (lf 96768768655502) (lf 747680008763654166) (lf 96768768655502) (lf 96768768655502)) (lf 5973385289) (lf 3375433) (lf 141296371974152))) (node (node (node (lf 9740205152083120300036) (lf 8559964864919107715080) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819226783) (lf 945847186716147748) (lf 12819226783) (lf 12819226783)) (lf 136905372803241) (lf 981863889644314640)) (node (node (lf 14295670931) (lf 1098955282677268492) (lf 14295670931) (lf 14295670931)) (node (lf 8560262142083443769540) (lf 945863679390810162) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 136905641238713) (lf 1144026463994478659)) (node (node (lf 1315075283132653572) (lf 7231871352502177021966) (lf 1315075283132653572) (lf 1315075283132653572)) (lf 48933972369477) (lf 3522841) (lf 963872586382098476)) (node (node (lf 11879653521) (lf 7748524306153106620438) (lf 11879653521) (lf 11879653521)) (lf 67626341195803) (lf 3473751) (lf 1098966829831716886))) (node (node (node (lf 1155085) (lf 945830694041829384) (lf 1155085) (lf 1155085)) (node (lf 2105521) (lf 891820483057057828) (lf 2105521) (lf 2105521)) (lf 69826572574767) (lf 900806791725080606)) (node (node (lf 118209782145171) (lf 7748515293456293724172) (lf 118209782145171) (lf 118209782145171)) (node (lf 14027432077) (lf 891820485607211076) (lf 14027432077) (lf 14027432077)) (lf 1153060609204125884) (lf 1144052852273938499)) (node (node (lf 57727112241161) (lf 7748524301755060109326) (lf 57727112241161) (lf 57727112241161)) (lf 9003002018649834406084) (lf 3260711) (lf 9298086850338686091310)) (node (node (lf 34638307680279) (lf 882796790993436698) (lf 34638307680279) (lf 34638307680279)) (lf 16980353243) (lf 3342691) (lf 17247879218))) (node (node (node (lf 43432789811215) (lf 639588115316588556) (lf 43432789811215) (lf 43432789811215)) (node (lf 14228717765) (lf 1108000964973576228) (lf 14228717765) (lf 14228717765)) (lf 68727597867061) (lf 1116987273641484332)) (node (node (lf 10478164998020239958042) (lf 945832895749701644) (lf 10478164998020239958042) (lf 10478164998020239958042)) (node (lf 14966972559) (lf 1107993268392411204) (lf 14966972559) (lf 14966972559)) (lf 2105599) (lf 837769596718465052)) (node (node (lf 7315365933) (lf 1044917583901573142) (lf 7315365933) (lf 7315365933)) (lf 122609976631447) (lf 3506485) (lf 1144046259230720112)) (node (node (lf 12416622745) (lf 135247849472026) (lf 12416622745) (lf 12416622745)) (lf 14967070927) (lf 3211639) (lf 141300532723782)))) (node (node (node (node (lf 2483101701) (lf 630578717978099720) (lf 2483101701) (lf 2483101701)) (node (lf 1564735) (lf 127550731649050) (lf 1564735) (lf 1564735)) (lf 1777825) (lf 3506559)) (node (node (lf 97316511015053) (lf 891789696731136012) (lf 97316511015053) (lf 97316511015053)) (node (lf 114912455614661) (lf 891803992932794406) (lf 114912455614661) (lf 114912455614661)) (lf 136905775308983) (lf 131953878499395)) (node (node (lf 1318945) (lf 1107963581577773070) (lf 1318945) (lf 1318945)) (node (lf 16174948497) (lf 115456909099090) (lf 16174948497) (lf 16174948497)) (lf 3293453) (lf 1144016570537721886)) (node (node (lf 7583703087) (lf 945838390623223830) (lf 7583703087) (lf 7583703087)) (lf 14564384981) (lf 3457359) (lf 747686058225090572))) (node (node (node (lf 109962438246537) (lf 74770146344968) (lf 109962438246537) (lf 109962438246537)) (node (lf 96718788214909369626001440) (lf 1098969576328445988) (lf 96718788214909369626001440) (lf 96718788214909369626001440)) (lf 136355549880488) (lf 1143993478645571600)) (node (node (lf 116560313417874) (lf 7748380185467472363532) (lf 116560313417874) (lf 116560313417874)) (node (lf 14698537165) (lf 945864778902454322) (lf 14698537165) (lf 14698537165)) (lf 69827377979483) (lf 1117005965339246659)) (node (node (lf 161631296618535) (lf 747675610851360782) (lf 161631296618535) (lf 161631296618535)) (lf 119311307530437) (lf 3391773) (lf 1144016571477245996)) (node (node (lf 20535738419) (lf 945838392368316438) (lf 20535738419) (lf 20535738419)) (lf 14967070931) (lf 3375457) (lf 17247862810))) (node (node (node (lf 42334217707533) (lf 7748524298456525225992) (lf 42334217707533) (lf 42334217707533)) (node (lf 680003) (lf 1107993268392067108) (lf 680003) (lf 680003)) (lf 1648379043718479918) (lf 1144001175226966046)) (node (node (lf 963870386419851410) (lf 882782500966400012) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 990906280989720716) (lf 891820486546735172) (lf 990906280989720716) (lf 990906280989720716)) (lf 69826975227999) (lf 981886983012565008)) (node (node (lf 1044931881915957384) (lf 945833994321805326) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 65426781003799) (lf 3195179) (lf 981886985562701878)) (node (node (lf 65424633159703) (lf 91266713174042) (lf 65424633159703) (lf 65424633159703)) (lf 14832803997) (lf 3178861) (lf 891820483057057825))) (node (node (node (lf 9961593105863934074890) (lf 7748272099076415275020) (lf 9961593105863934074890) (lf 9961593105863934074890)) (node (lf 12027664488512367419458) (lf 8188166180) (lf 12027664488512367419458) (lf 12027664488512367419458)) (lf 139104933028021) (lf 900815587818102830)) (node (node (lf 1302559) (lf 1107962482066817036) (lf 1302559) (lf 1302559)) (node (lf 5436465225) (lf 945864780781600838) (lf 5436465225) (lf 5436465225)) (lf 3162371) (lf 1116994972639232028)) (node (node (lf 11812577420) (lf 1107967979624284182) (lf 11812577420) (lf 11812577420)) (lf 135804653068487) (lf 3473729) (lf 9298113886230101524552)) (node (node (lf 12752224443) (lf 107759387836442) (lf 12752224443) (lf 12752224443)) (lf 17114587351) (lf 3375481) (lf 141302814310504)))) (node (node (node (node (lf 4630814725) (lf 639585917232857096) (lf 4630814725) (lf 4630814725)) (node (lf 8523341871) (lf 135247849947162) (lf 8523341871) (lf 8523341871)) (lf 2900034) (lf 756683906732064784)) (node (node (lf 7674638256168252850316) (lf 747674506507878412) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 128107132035271) (lf 9076743931454231822374) (lf 128107132035271) (lf 128107132035271)) (lf 136356019486902) (lf 927851479636181059)) (node (node (lf 270353) (lf 891790796242845710) (lf 270353) (lf 270353)) (lf 1522266157846519874) (lf 3440913) (lf 8855364989270316662824)) (node (node (lf 7583703057) (lf 7305793441184017317910) (lf 7583703057) (lf 7583703057)) (lf 14564368585) (lf 3195219) (lf 141296640409612))) (node (node (node (lf 1006739467) (lf 882780298319003656) (lf 1006739467) (lf 1006739467)) (node (lf 2105535) (lf 108856349179940) (lf 2105535) (lf 2105535)) (lf 68727060930605) (lf 927825091357073432)) (node (node (lf 47830836387863) (lf 891789696731332620) (lf 47830836387863) (lf 47830836387863)) (node (lf 1679499) (lf 1044950569250865202) (lf 1679499) (lf 1679499)) (lf 2072701) (lf 1080981565829988419)) (node (node (lf 100067236446375) (lf 78072573739022) (lf 100067236446375) (lf 100067236446375)) (lf 14295916741) (lf 3522847) (lf 9371909854331165917228)) (node (node (lf 33538661834789) (lf 115454224138266) (lf 33538661834789) (lf 33538661834789)) (lf 8389369947) (lf 3490145) (lf 17247879204))) (node (node (node (lf 112710479093899) (lf 8560235080896750436360) (lf 112710479093899) (lf 112710479093899)) (node (lf 46734412128261) (lf 108859033698340) (lf 46734412128261) (lf 46734412128261)) (lf 62129856946257) (lf 1080956277062393896)) (node (node (lf 10330573028833030774792) (lf 9002902897670079692812) (lf 10330573028833030774792) (lf 10330573028833030774792)) (node (lf 12322848423588720590862) (lf 9002956971651933814852) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 140754603131102) (lf 918836588766134296)) (node (node (lf 19998818348) (lf 1044913186124136462) (lf 19998818348) (lf 19998818348)) (lf 103367511432038939215052822) (lf 3326251) (lf 1144027567533047886)) (node (node (lf 1107989974287310998) (lf 91267652698138) (lf 1107989974287310998) (lf 1107989974287310998)) (lf 6376087639) (lf 3211631) (lf 107759522054177))) (node (node (node (lf 113811198713999) (lf 675616911664529420) (lf 113811198713999) (lf 113811198713999)) (node (lf 118211393167559) (lf 891803990382493734) (lf 118211393167559) (lf 118211393167559)) (lf 136355885252788) (lf 981880382318731310)) (node (node (lf 34636696870927) (lf 7231799294908138962958) (lf 34636696870927) (lf 34636696870927)) (node (lf 5436448785) (lf 1107994367904022598) (lf 5436448785) (lf 5436448785)) (lf 3227907) (lf 837764099294461982)) (node (node (lf 1433647) (lf 882787994900398102) (lf 1433647) (lf 1433647)) (lf 9076798002144061571222) (lf 3178821) (lf 9372026965513663807564)) (node (node (lf 1540283) (lf 945864778902454298) (lf 1540283) (lf 1540283)) (lf 106390194915959185433296928) (lf 3539321) (lf 141303619682412)))) (node (node (node (node (lf 22541666230281) (lf 639585921125171208) (lf 22541666230281) (lf 22541666230281)) (node (lf 12819325087) (lf 135248118464538) (lf 12819325087) (lf 12819325087)) (lf 62129453998121) (lf 900799095143686160)) (node (node (lf 1728659) (lf 945832893064970252) (lf 1728659) (lf 1728659)) (node (lf 128107668906181) (lf 91267653271590) (lf 128107668906181) (lf 128107668906181)) (lf 113643749955258445950812216) (lf 981896874993221699)) (node (node (lf 1319057) (lf 1098956382188896270) (lf 1319057) (lf 1319057)) (lf 117661972979858) (lf 3277079) (lf 7527082324569524437036)) (node (node (lf 16174686383) (lf 882787997719232534) (lf 16174686383) (lf 16174686383)) (lf 1794139) (lf 3342675) (lf 141296774627342))) (node (node (node (lf 221195) (lf 747672308289945608) (lf 221195) (lf 221195)) (node (lf 1515697) (lf 7382384676) (lf 1515697) (lf 1515697)) (lf 1639378441600868396) (lf 918820090991370268)) (node (node (lf 1252047979033067543) (lf 76973196328972) (lf 1252047979033067543) (lf 1252047979033067543)) (node (lf 1679437) (lf 8188166194) (lf 1679437) (lf 1679437)) (lf 68727329366077) (lf 1117024657037197379)) (node (node (lf 1384489) (lf 882783599538503694) (lf 1384489) (lf 1384489)) (lf 134705007206597) (lf 3326245) (lf 981886985025830958)) (node (node (lf 1499191) (lf 134148203511834) (lf 1499191) (lf 1499191)) (lf 6241755165) (lf 3195235) (lf 141298385125414))) (node (node (node (lf 918828891648401546) (lf 945830696726446088) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 11953868503918561476612) (lf 1044950569250865188) (lf 11953868503918561476612) (lf 11953868503918561476612)) (lf 140753663295664) (lf 918828887084392492)) (node (node (lf 50029725442059) (lf 945832894810177548) (lf 50029725442059) (lf 50029725442059)) (node (lf 14027448463) (lf 1044942873877610564) (lf 14027448463) (lf 14027448463)) (lf 1056895) (lf 837756402578735132)) (node (node (lf 1417261) (lf 82466727739414) (lf 1417261) (lf 1417261)) (lf 135804250415303) (lf 3277107) (lf 1117012566838542426)) (node (node (lf 3825541145) (lf 127550328553498) (lf 3825541145) (lf 3825541145)) (lf 6376054863) (lf 3482023) (lf 141300398506052))) (node (node (node (lf 927837191354318991) (lf 675616917167456268) (lf 927837191354318991) (lf 927837191354318991)) (node (lf 14362984647) (lf 91266847490086) (lf 14362984647) (lf 14362984647)) (lf 69827109511255) (lf 102266795745334)) (node (node (lf 86441664369572614550765582) (lf 78068681228302) (lf 86441664369572614550765582) (lf 86441664369572614550765582)) (node (lf 14027448521) (lf 1044950569519480914) (lf 14027448521) (lf 14027448521)) (lf 3293443) (lf 900822190659272734)) (node (node (lf 7449468943) (lf 82470754353174) (lf 7449468943) (lf 7449468943)) (lf 1777753) (lf 3211591) (lf 9372081009808703979598)) (node (node (lf 8389107741) (lf 1098987168514752538) (lf 8389107741) (lf 8389107741)) (lf 2105567) (lf 3277179) (lf 141303619682414))))))
set_option maxRecDepth 524288 in
private def p16997 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13ac254410b8232042a26ec4e709b9136e27384da89b3139c26c44d789ce135a262c4e90989016610480588a9717cc2a545fd8362157c0ad4573845e0fdc5c285728aeb08bc2ba85728b8306c40ae855f96ea157a2cec041011a017a0c5c4170e4617142e085ad0bd616742fe8bab062d061e0c38233031515261268548977704d42174bb9837e06c258fc4cb163d14562d685148a2717ac078803b0a2601c22f6c5db0bd917fe2ed85fe976f1f9c404834b0fd916ae04e81d684e3093413844f189e204aa269c4ed0eb90eae1d584d30b5616e43074bb58972105c25985dd0b8117662f585d88a7317e429c8126963f12d458f85fc97670ea427e44ff882e001c27f85c4975f0d345d7459b8b36176c2a98b288eaf12d42f283168eab1dd427684e70eaa111c3ab4bb1837e1c8a2abc557096a15a43004baf849a09d42bfc0070afe17ec27944fd89fa0c5a5d6c1c90e451fae26584508fb32d7c0ae45d78bf6175a3bbc8050fd61ddc3ec4bab890612d2599c03f16651dd622584490ecd1dce3ba8773086e1cc25d2c11303be035a5d1c1a3012d139618283c508291166272845897430c3404b44c383fe130a1dfc39107da0bfc20a40e9822e01341df80e896f7027c19c83208a3307841c683f70a32034a5a2c04305791da627484e7047a08dc0f787688a93152409847f785262e923f7c5430261171e2e384168fab010c02e451b814a2d5a1dac5b90a350b0e1da82c28ec70d14133470f849e1c3a38ac29504c91c3e38a832508e51bce379870f01ba1d8a29bc261059d142e28585368f6b0a54017477b847a08dc0f847798782044c074476789ce13b411e82370ecd1dde27584e9066a11ca291c5f30a4515b62b6822e8ee3010c5a5476b8a4617cc28b476783de1d9a292c5b90a491d36022800a8e67030c5b9460b813e0c7a28cc5230be616ca283c5070a3114ce305853289e313c429c455b8912156c2f3c5fb0bcd1c5627584e909ce124c24a8475069206fc0d98313168a06b2278c4f10b7913ee27d800688cf0ea45a34465868a09a20a9c4e709d21dec276877702a610dc5d3873282a7119409f8ba302a511963da815309ce1a9c275877909d21dec233877108ca1fdc23d8269174a06cc3ea8281002e1c5412d44678f6a139c35384eb0ef213a43bd83250e9a1f5400b876b0366119c23a87f68e9b13ac273877909d21dec3f7874d08ce0d143fb47ef848608f45bd4795854209923b5c25f0e2b2e840944153974e139c275877909d21dec2768777048e090c39984370fde106c20e876b0e2a054c0148b830f2909be1378b27964e105a298c1130a6116f62de841697532e8409345898bbe16225d3c247047a05b25d2c4ed09d610b2302c0a70015180e3028602974713ac276842e974314f42bdc5ad0af5149e28585268be314bc2f847958f2a058c3da47bf8fea05f43df4b9f862e001c2cd85db09f52e7659085988b0b150c09945498a9216141394b9b81e21c1a5ccc1c909e92e5e1b5827e972b0f240764b8f860a2e3a2dbc3f70b6e0cb2304c3f709a618242d74b93833205c25c8c04300152e3e13082a8971b0734391446189da0c2c2304b8b89da11825c4c3c3078a09a22b5c56b045d2c6620b8b1902b12e1e22a844e820f04640834b858a1616ea5c1c04300bd016608d83d300b203b22dbc5b10b4318142d045098a1216dc1fb46098c16182228ec5fb0a392e061cc84aa96ff0ff420283b096fb038c2cc85298bd614a25bdc34503791eee21584ac8acb1eec3de82488a6303a40dd85310be615925bcc04300b5041608c810496ef14ac5bac5db0aa5036e08e839b01b52dce08e80da83eb08740fa421f8232087c0824b7183fe2da25b7c5eb0a25135626f83e109a92db604f800a96d7137c26a4b6989c20f0411780e90ad614be302852e8bcb16642eec5eb0bf9168e30585a28b1b1774280c60b0b1911ae2ce846b0a0217925b3c43f0eff15342e7c5f90b9d10f627885cf08791df62a1812e8b7f16fc20b451f8a8e176c28f474589da13a4273877f088e1df238dc4e90e361d122c1c5ad0b0513de27b800696cb00f40bd815c96c7023403d4b6196362ca2282c5050aad2d7e2aa8b5d800e13fe28084fe8b2f14142a445858a0a1612288c5fb0a2113d627a81328aef15fc2fd85968aa315dc27884ef89de001a27cc551024e13e429d4b5b849e0cac5a4453f8a0a14fa5accb1b02ad2d5e1658268862b093c18a4b55968215325a9cb2f0b292d462d6859c969f176c2cd4b4d852610b22a1c4170a8617ec2df4b4b813a002a5a4c31509fb166c27e85c2968f093c18b81b1168b16742d68560968706040994b3783961c8e20b8b37036113d62a184f50ab606c2390c1cb0361170e2e184168e3f06e438f8721086a1c8a2acc559168317e429c4b3f967a2cdc20b4b3d837206ba59dc4eb09d20ce42394b39882e06bc59bc5c3166b176c2af4b339636056a38ec33704d11c6e27684e90e3a1c6a598c54f09ea150c0974b2f8bf215da596c4eb09ce0da4249471d89da13a421c843b0e911c6e38e84350e351ede0b287b6965701040054b29807e0572593c5bf164b17ec2bf4b23882e2c640ae4b218bd6154258fc4f9163b170420b4781887210ec3c04b1b882e2c662a885eb0b812c5e0be8b130266153c58ac5fb0a852c4e01f817d02b9) (q (ReplayFast.packedGroup 6 0x9643e48b470fd22cb43f282b7849a1c8a12cc4eb09d211cc23a82590576181212cc4eb09d211d42398247047a18140b682b70e61090e27684eb093a1f9c12685c70a7e096412187f3085e10b4150813f0f0e1ef46298baa8487091c121823d046e0dd42b243ff85a209c21bac3ff0ffa0dd440384ed09d2091c121823d02ca05b43e681bd0e3d0ffe12c849d0fce09343fe82bf05961e5c0b48c2b100509663fe849d0fce09341ba8807082e15ec2e3853f09da13a4208840d080e1f7c24087f3054e30ec1ff87ed068e0cac12c876f086a1db2240c7df09da13ac217813f0f7a314c62043ff8fbe12743f3824d082e15ec2c18247048608f411b828504e60d241ff80170ac90ffe12e83250c150dd659d823d048e05b4629849d0fce093420b8b510b8e158c3e687ed09d6139c20683ff0d7e1c3c5b4837510121cd424087368d7f1fb43878bb68d030b2c3ca449d8ffa13b427584e9048e090c11e8237093a1fcc217842d0fee0a6c09f82810fbe1e1c12580110b8e105c29f857b04b6097416083250f2e1a04403847b036604a42b2468180861fdc3ef832b16da1fb224ec6bf0ffa200c22a876709da13ac27487cd180e202424e847f0902201c23a81b30f72093c35b868118aa1fb235fc7fd1006115427684eb0d7e1e7a603c7cd09d6139c59684950fda06fc127872296d313ac274831318ba06b23cfcb1d0b7e17642da8421050209ec5b482e5170e05fc3cf4781873e31423b9c169187118261f182190c111cee2df85b517d51ce60bb8c0682a7317c0a9473189da13a43b987310e7610d439c477382be13b427487810ee51c3e27584e90e1d319e00787ba98cb14140ad4c4d80763132631c03d16451dce27684e90ee531860a1877c988b005c12d4485988a12123dcc5c3166a06b2037c03d00dd1d263fc81650f711d1e3b484ed09d21d243a34c5f8ece10d43b44c5d83660c9423d4c5b88aa19925a1c5431685316626585c498af0d3c27e4ba39746310228ac51500e109be23f826e8bd707342f54c55848608dc596836b03ad314e1238243047a08dc3fe81650ac931461a48316890b132c2424bf197e2110a12fc01704bd313e0a1812e9753005c5d44c4d81e201c2625c58304e1155e2ab815c9893060409744d389a6111c39f4c478c0615c22c2c17d0b091d262228748988b17b42e14c43980216625e1c0371785310600b8126987f00e42fe4c3d801a2d7258cc17d163130ee3f387df050a1fca61cc03902b130de0b185c70a7e17ca61ac1e5095530ce04b8095034e00c2104c20902e130c614c827d072610b2617c19f08bd30b6113810a985711545f884408aff15fc1384c29850210c2613c08100f630960ce809a974b05dc5d24bb182ee2ec2611c28104f930860df813a983f2d7c0ad4c1d82ee306e0df85c097632ec409e4c19839e04c260bc1cd0361305608480809827069422f4c118bda151a607c34b04e5303622f8c0b860209ea062c3f1018a0dda029c16900a530261898281069209f2603cbb902793016150826698072cd427d4ba99752096a600cb2102b52ffe0ad855f035d2ff614a827c97f7051c0984333813e0ccc1904bf9866e099a5fbc2bf04d116c62c485b097eb0a4c1324bf3857e1c525f8c5cf0b7915462a8825a97df160c13a4bed8602117a5f5c4550845145628a855497d30c9418a4be7852a099a5f2c1e10ae52f8e147827a97c30a4c13d4bdf82822eaa5eec17f02b12f6e0078b5c97b3072c2e045358a6a08ba5ebc29304f909562df8417164a2d441898b5d04aa09ca5eacb2704e52f4e1338265071e0f2c20a4bd183da0e4c2544bcf85022f361928266979705043be4bc982f605625e3c08d005d2f160df813f027517262e48416978702140294bc182ca2ef25dfc1b308ed2ef60a48bab801e049a5d2c1bf0279172e1a485ca974704fc09c4ba18a1e15523ddc13d027605dc09f87ba96e305dc0ac4b6985a209ea3ddc4f902b11d5e0dc85fb835a15662ac812a8bf3056409f8177027117ce00981268bd716fc2f384868bbf08040b845db81b202aa2e8c5090c1d172e168827e8b932d4418944f389e62c9413945c5849e1d5a28cc1150a3114c60fd85308227044c5b445b982262dc22d6c3891749130e27084c28b5313ac3dd42598496096212fc24b04bd128627184a081cf044c073425d8496097212dc24b04b5127e271849e84e70934139408b822e022a06bc11501ad034e08a80d281ab045406a44c189c213022c8c5b90b5115a62dc85908a6b16e429a40078ad2001a2b1c5690ac514b62d6852c8a4316b4290450f8b5a143a2c7c5df0b1d16962f985a48a57176c29545bb8bd617422dac5fb0b9514362fd850c8b6717e42e444178b8a105a1fbc5bb07ed16c62da83f68b5f16cc1fb45718b620fda2b7c5af07ed08be2b8822e8a0715bc11740078a06001a279c4f3000d0eae27083db095e0edc1d54313849e0c4a18bc24f062d03f608880fc8113045c0444275849a09d207fc11101fd2e062758b80972b047c5d14b8f823e2e825c2c20117252dd61cb8b8e8eeb046c5ca47458eea1d1204dc11f0135025608f80948127047c0494099823e026204bc11f012d03b608d80ec821b046408641098232042222fc4ed08bd1176276845c88b713b422d44c789d2131a256c4eb095912ae27584aa8953) (ReplayFast.packedGroup 6 0x1b3c044840f0482043c11d8409048a08bc2b583b50a4a136c301875101a61c4400f85ad0eb2130426384ad0ec210941e084c30eba0bec21b808b0e52011c0ba40d38a6a141c0c9811f0d9e022407f80d305f61d7229ac1190e0e046c10c82110de612343a7450782361bac11d840903f607fc3a585070ec1034e08e86dd02361bac08f86cf02321c1c207810f045e15ac292860309b61d440f684c10eb20ef41c480d30ae5136e292838b084d1306231846d0ec20f042604193823e1b3c0c981970e2203fc3ae448b880208d424584da8a0f11bc263448d880208d424684da8a07091411a8184865b104c122845e81d3035c074832d00361542213c02101ad034e07a80d28703047c08e8765085600aa1aac5af0b4a0d521bec401046a1372137c11f02321b2c0cb870884b3046408d870b01ba1bba11bc119023608da0c8c1190236047436880dd0da50226200823509ba102411d84c5023e046408d84130de61f0c367808904b206440cb872918261d7212cc11b0dd6102411d84c50ec20f040ff81190e0e0f8c10c811d0dba047c36784df021e104c1228259045e15d430885f716d611f41be875d17161064137875f084a1d4417c838b0ae509be08d86eb081208ec26287610782046438383e3023a1b7408f86cf0d1a137c087847f071a1d6c28484a105f20bcc25c875104de1d4c13b87e086fb043c2ba85e3023a1b7408f86cf081e090417d837d0ae610641c684ab0ebd096608c870707c6086408e86dd023e1b3c26f840f0482043c0ef81db03c20774388874f0ebe1d2c07f875d05f6096425581e908fa123c3ac8b6b0eb60e042e84259883210ac22c87510bc20e2c28440ff882609142138b8a8113102411d84c50232046c37987c30dd61d840ff870707c6086408f86cf09be104c122845f0eba111c0cb82fb04b2047436e811f0d9e0464383810f048a08d40c2818900ca03fc3a781350e22007c0ef80890a0e140a07fc0b503b614d407f47c38232046c2578237846e1c323dfc17d17b11cde13d827f05020d2439b47bd82c6049a3dbc03d17911ebe08a8111069a02f23cfc24d050a2f523cec17f089d07a60f484710959068e0d1809a86770cec19f82468ab305942ac815a8f3300fc003479784fa0bfc13f478796aa04aa28ac51502b91dee3a083a916f91bc61e28267060a1bc23bbc2cb05791dbe19782668bcb0c542f284b28edb0f341e882688ed72c742ec8b868ed3093c5a44767852610c22f9c16b0be51d9608f811d00591d5601c878a8e930d3c5a34747823e04642b6c2e500f50abe08f8119023600d401e856d007e00e43c6805d055e01ea2b6c03f0f3115660008559035d148e06985230ad91d161f1821901f91d0e0ff84c08607300c0d84077860601da3a0c3a9062d05ce14d827a82df05bc11c817286fb065c17d845881ab07841c680d50ed602221bcc37d07f60de224fc1e1093d1cfe1d483148e7b0e5c1c7827c8e6f0c4c5a9825c80ff01fc13f46bf84ee1afc13283cb04cd1cd62308c0b17151cc613d827f07220ab2397c34d06251cb61838c2e8e3f08ac1fa810a8e370f1c262470f844a137203bc19d00ee025a1f9c3f3044a136a378c3e5048e0e441c782668d7f09241f68267071e091a15bc3e5056d181622a84408b530fc46164565988e1302013c085004d13b61f984dc89d7053409c42b787220ada274c2c90522091a064c22301920fc408644e7807a001a272c30109a7067c5c5449d8616116a248c3f1020d12061c984aa882b02841b6831e83db07b42d4440d87de103203fc07f08230fc4064822302111036112849109b5101e10584c4877f05a40298ba118710dd6030805d0346026215dc5110a3a01c42e580c082a7054c5e942b782a61392124c153077d091e0a9841483f3054c12441f783ee08c40fc4243807a057211ec16518cd08de06e86f082a7091c0a987f5047a08dc0f88755048600fc3d7424382a6090c3e2823d046e07c427584e702ba2c8460d84950ff2132c34a8b1c848f054c3fa8243047a08dc3e281f1048e0aec0bb817f0f3a0b943f1813d037e0ada15dc15305a20aec3d7425984b21d0215dc153048613ac273803f165217042a781bf0bae12543f587f884b31d0c257873e848f1fd427484e7048e08dc0c287bf0e861d0425782b909a5054e1218153047a08dc0f884ed09d613a43e3825909721ffc23a81b305761a3c59c42bb82a6090c12c823d046e07c43db84e7086a2e9c3978725095e0acc394425982a608f411b81f10f6e13a4123816d0e59054e121825909ce08f411b82bb095e1d9c0a98437056207c43aa869516b10aee2748247046e0dd42038185057619ec158871b02be2d62203c375080e13b427584e909ce08f411b8495037e07c43a087650d2604d422a842f0e461f0a203c2430ed2132c2748247047a05b43a481570cd22c6a1bac76909da13a4223877b0ec90aee3a2874684b3090c12c823d046e07c425c84e90d262ed212cc23d046e07c412184eb09d2139c12c8493057611d40d983750f96101c59c437589961d9c3b48153086e139c123823d056605b439e4259847a08dc0f884eb09d2096415d84750366090c1ba840789ce093c125869509961dda1bac243163e171c3e58563035d0aee11e823703e2090c273880509961a5458f4259869213ac2738495037e))) (q (q (ReplayFast.packedGroup 6 0x15644db412b8a7e158c09542e986de0ba413f46c987e201ea308c03f065911c601e8b5d08e1182601f8607802e0cb202ec08d00b914ae29580e28c072df418a45f98b3e15f4604825c8bef0d3c0fe45e382f613d22f0c24b0ba3171c2828bb1165117260be84f48b5f092c23744f782ca1542277c165002e092c01e84ef09ee2d04590848a8b5b125c11284ec8b43092c0b283be8b2b0d7c13e446d849611b22bcca39014225d22bbc98b01422a9a2b9c09d12bd15662e3850516521c8c5d885588ae3027404f89988adb02744ae456b813e272a2b2c1650ab5157e04f89ec8ab715442af8b3c8a4b027c29245598392289a2a8c03f02b5145e04f851685f7093417d4523813e148a2a5c09f140914de2c183888a6b00e401f888a8a5f05a40ad4525813a26b2291c09d12f5146601c84fe8a2f02744b24515813a262a0efc14303bd141e09c81770ee5140e195872e89d3005426dc0390955131e1c485770e5d130e1d48bb4805700ac5c780308983093420b44bf813e2a9a256c17b173112ae12684fe89530b4c24fc17f091b03c40fd448b8bf23102236c01708d911c62aa87b685130a24389446f82ca2cca236c03d09fd11ae046802a84ab000412a4459813a25d2216c13b183a04e2213c09d12b509561a6824d04a9076e04e896c81af00ec27f40bd817a03040ed80d6880f02744b443dd813a259a1edc09d12d50f5e04e897e81bf0cac06f43c1813a26021dfc417163a16f42bd85bb16823114220841f18810ef60e6855a87730d345d943b7875223ea1dac143029221021c6c3a90ed109d61a682748717089c0844389869a09ca1c0c143028220720d2c1a50356017a02dc11b023e016a1bec1650f7503ae25c84b280c303ac030432d849613fa189c03f09fd0bee01f8c1e85f300fc0b287bb037e17f2108c2c7042108760a6813a8437086c10e813c85db0fac08342cd823a046c05442c3833a026212fcc010af106b611484dc825314fc2b18128825706e4094c1ad0251037e0dc80170626037c2ca8b41165e04ac21d825e835b04fc61081ac853f0534018429982fa313a137c34b03f9096614c836104f908b600b822c846f092c3cc422d8496105c2bd8237045909060a18017049631842e384ff0a7e05540934237869207f2117c29b04f908b6611825c800f001c2e34219869a1e7a10ac1650f0e1562108c2cd048d07fe1d8801a822b2dcc06d839504f1034e08a80d283fb093c2e441fb807a14520f6c039077d07a601f87be831f0a3c27440538072014a07ac18f01e9077e00987bc800f093400341dd801a2f0a0a8c2ed0585053e0a8823f029d065e14f876e83270e3424f4191808a15b20bac0430eed052e022874682270e640f6410f87a2101a07fc20b01f70f3426240f783aa04f207ac44908b103ce09a818481bf06e4235831281bb0da419140d3871a2f92024c4cb0911006e08d801b023e01240af8b78809308ec122816d0092034a00dc01b0092091411d81710f5a1e340b480d3823e1b32024c11b00361eb408f804902be05a45bc878c8093091411d816d0236006c069878d007219740ad86e30aaa01245ae40d596be30e2069c11f02362de2045c4a308590226120823b0379006e08f81190826091406a86cb00360bec22f87088037046408f80d50d96034c0c8811b0dbe022412c81e1071a064c1dc810f06fa1bcc1ed83f70116006c06f864509fd022e29380d68113064c08c80d501a6046c079808b01120f5c1ed870509161bca045c11901aa046c36f80d30322103c1208389070a0e2c38187050dfe122c37980dd04de03d404584ab095a07a4247846d0df61bf411b81fd03ba084c089408b81ba09bc08c870901e6047c3658245046a106421586f5003e077c0458517076a152c2f0814b08b204b422381850df103d608c811f0d96046c36f84130812011c02685370e010376209824501b903ce08c811f0d96104c12282fb05f21c2437f80dd884a2e2a044c0d30232046c06a86df0772047c3658191021e104c12285090ae20fdc303852f0b42149c0448709171603fc21286f50dfe077c213408981a6046408d80d50dbe037c1dc8191011208ec20480dd08c6131c11b84c3086e1bdc08c811b0dbe07fc07480470ef103a611d824502e9037608c811f0d96046c36f8645047610243a1870d098e11b423787030df607740fd842701d10356204823b098a047c08d80d301ba1b2419686ed05f6065c08c837d0de6137c06a83dd032202240878237076e1fec40084550fe203cc12c81e1071a15cc28484bf0bea1282079c11f02361b241c087850042007c374842b0dc1035608f811b01a603743648191023208b410c80f701e6085410886f30dca1b9c196848d0dda096417d80d5003e1b8409a850281a7104c12280d308be1d72069c11d0dba034c3af819302361bac08f86cf02321c1c087823b081203d4262876081eb065c1c681e103fe08bc07d80f50a4508be0ff83c105f6065c1c681e10ae603cc28c40d38326047436e811b0dd6047c36781190e0e02242078241021e08ec204850701a6077c0ed81dd0e221d3c3a580ff091a1d7437982fb07c608bc26384a903da1d8423e875107820e2c304422f823a1b7408d86eb021e118c238846f0eb21d841de83890ac9064e044878281a714d42838193023a1b7408d86eb023e) (ReplayFast.packedGroup 6 0x2cd42ff8471035d11e609f813688ef128c0c58473036612dc0948601096511c623c84b287af07343a44313862208de0c1831300e2092c2e38237002e28f2189c183062502660d38098869f0fbc26b431380e2278212fc4cb0aad096e09f8c2883070c4c00b825f0496060c181834e83070c4c1a7801704be092c01f854b04b6060c12585d1152d0d3e12d8183069e11c2189c313069f11dc12f431384b6060c533425f84b6092c28b8523002e0c4a12dc24b04b62eb412f4303807e0c0a12fc25b04be072c1eb425f869e005c0c1824b0626097a1a7c25b03061b341a743d784961c8a1a7c42709fa1c842ae8b2116260f5a12dc49304b6120425380710a5607341a78467153d14ae240825b094e060c0388a9c894f00fc00b824b094d1206249818300e211dc536425b8926060c125825b171a275212dc49303061204295825a8acf114c227425b80e2092c50b8a150bee07341a7825a8a97300c60b424382fe090a298c09d12e114ae00b832b025617e227dc491020e0b8c13f44ef8396178a15dc0f10575070607880e28307060c2778017038201c42f084fb07ba28aa27dc07104962eb454d44ef8c22060a253cb5d0ac2155437641eb83d62dca0c1c183002e120603889ba830701c412585c714260704059825107ba1c8c27389cf037e060c48443dd839217220e0c481002e148c24083dd0926005c2c283a9002e0054000824b163a170c3918b5b0ed214a459a81c10652038429881ae8927120400b85670bc20f72240c61107b907fe01e86d083e708d4204823b03e607fa1eec071080d0d0e0f2848085f30fbc26e40df803e204a038c09f0926037c17c89c500e2092c06f89e3163a2c840b2817d02ad0be606f89dd13c615cc038824b02ca27a417c89e7069e171c2e1853f0bda31045e2804885f3037c4ee89e300e2002412582f90832168420b86f5057e2d4413f878105790be606f857300e213bc059825113be0d0c47f40df87ba037c17c847784962e3206fc0df00e2092c0b2846f09f6027c504434380120b940c1827b04fe123c20881d9010230bc5dd42f981be01c412582f908de15aa17cc0df00e2005c12582f909de0d0c238c09f14190d0e04f82f9120a282410a82e902960b940d981b904f609fc14083430dd2152a1a1c391052e091c505834303150f7606f84930a2d08b60b2803f0bf9037e24980df04962cdc116425b8f7217ac192825a845b037c0388017049608b410a81b9171a076a116c07102ca037c00b824b045a07341a78470845b01c40b280df08fa005c125856d07b608b42e38325084214fc09483dd188206cc09f8477027604e425382210b5511c62fd81b30bee17ac120c3250b21037e06f824100e2092c0b2846f09f6286a120c071002e092c12084f7007e2d7a120c0df13aa037c038825f09de243c059831100120b9413d827f0afa0e4415f837707ca0af206fc24101bd08b611680708483092c038846f00e2005c125816509f6090439b84710b9d09061258071002e059427d8325065609041ed81c90bf606cc0c58a18848301c40b2824b048213ee0be8b58848301c41208a0e81bf124c06f44f1807603c429584fa892716bc03841138366062c50e40df80e2005c12584f10e6e037c17286eb0bf1037e0388165002e124c23180df0eae0d240df827d022604ea249c6d30dea01c417284ef121a1b9425182770b5a124a37ac07102ca0b4437384ef05ca241a373c24b0b7a1dac5a0817717451b4e03884ef0b9f0b9448544f180e2005c192832b0b9e274c4e884210da62732210c32502ca005c12584550b7a168427885b304a606cc2c884208b9f173c03846e58946022c21981a917d915f6038827b050215f2369c4a308ee06cc10a45cf82ca092c2de8b410dce31022bec165188a2ea42be813f0ac62ee409d4591893611da2b3c09d12e510fe2e7843e8ab302744c9425f813a25ba12dc49b177d01c612f807104b602744b98559049628cc0fb83a917660d2413f82e305ca0ae40838b9b122113f604e898286af170c2f68048830704f409d82e505d2060c13d810909ba064424a802908560d5a12fc59109fa096c125825f163a2c8401f85671225164612d824b0ba228fa27ec25b0ab20b9413f83490496097c5d98a4484bf178412dc9bd04b623ec01e89b100e2092c36985c684b726c421385590012092c172814b04f609fc140834907222e344e082e909fa0e7c15e82bf0422221c00a81690072097c12d456782fe05721bac3cf06e90d5e004827b0e62076620283fd03770c141d882bc8317128c23b407180e20f5c213807108b21564135824b163a105c2ee8b510b0a0ea4261838d16721c8c3a0818b096a12cc19381d9099a12f40dd83570b22159a2c2c09d130901c61258071136207242c289bc80e301c43668a3e80e315641258b1d082e2dbc5a886e5148a1d041a4827f05a20b94489803b01e201c2063c0c702751bbe14b845e8ddb1ce40ae46eb89ce23f22acc09f0496156429146e98e761b9e5e2872288f312dc0d984788dcb072458b46e1896e11d236fc03f16be2c4a36ec09d013e269a114c22909d91b4e282856302ba06c40bb817f037e04f448846d196be2d921dfc24b058205ac1df4071830201c2367c015113d1b361258bac8607072418141138226125a2acc55914711b2e3bf84408ab3)) (q (ReplayFast.packedGroup 6 0xc8418f83ad06ba02c21dec03b01e20d343bd4093834e024a1dcc1cb17f50b662d2860c83db02140f6422b84ca099c17e81f2837b08e411f81bc821308ac08440f585e2112407a858d05b10ec6118823903110e4e5c98199046206221a3c29504f5025e0ce809684b30a4c5f08bd704b20fb416e815301620b241314341866209a219ec3390c150cee0d4842908c10c5613682d686270b9415e410b87d6042a122c245110e05a44dd410987ea042217dc3cb059b0c1405842c1856e29540b4889c856f05940b188d283b3076449542af966a2d3c2ff81af062a11a4259429f88aa2fac22085bb0b990a165ab81b502e90a0e1268b27181d095e0088015101909261de8c16848f0dbc13f40cf8206033a06ac163002603520c2c199030909160b181651125006e04f8337003508ee04e8312846b0a74132421187da099417e811a83f313e40ad401b863e006c14141f380360cf20f7c01b03f106d600d8284831f006c108415380360cea0a5c01b056d04be00d812e823f006c35f411d8036063a08dc01b02a5046600d82488163006c12340a381460a7a030cbcd03f9006e00d80b103e5006e00d8393081e1004209840900c20b3a074c17b16621eda05ac24f09fd02261a681b480f305fc3ec405b82c6156a00dc1f3013e08ec11a81f101d2052c00d805b0f19006e08f811b00361f543c9401b8112006c08f811b016a057c031811d165205dc03c8561036206fc0e4813d0f1d01e61cf8089023e046429681c10f12011403c411d8112006c1cf85550a5a07043a68788816b092c044801b055e0e7c08e85510bfa155429680e3016a02ec5ae86d70db6095c18c86d88297016c3c840e9847608d40f8801b055e03a43e087a9049600545ae85550aa2058c3d840e981d21eac023823b048a05c416087ac81d3052c0f7804701d1052e00d839f002a092c023823b048a05c4160814b02c61eca0a5c08909e21e6c0a582fb0fc10b0616081690e4907be044801b055e046408e87d302d217f437b80b50da90226166834101121e9c1a28bf703dd0b361a0805b0f1607bc3d182c10f4907be1a0805b0eaa0d043d2805b0f1605a411d824502e208d41668347056607ba1a3c65f09fd0b361a080130f4102c604f83b0811302c42318088816302c423182cc8163047408d80b1066e07ca166c40f0236102408e80b1068e027c16641258286049202dc0430726016a1cac24d09e50d061a081f30142046408d811d07290ec608d811d066e02aa0f9c40103e50e960bd877c8743073461f439581960c640554393847609140b64341847608d40f7c1ef00350cf619e8341048d0cae0ce818886070c3c18141e383c60caa030c04300b6091c108806086af1b2c0ac40a9815202b41e780ec86570e5439941c180760702180c301185d0ca62eb87ea864f2e241d8431787aa03b2189c0d901950c0e0d5809683f308840cf81f8850b0f0c1c783e5048d0a0e1338269056e0c8212dc2cb04c907660bd817f1529071e1d484f0838b093c26141b785fe07620dac24f173d064e126857e825f1bc413440f585e203d2094c03509fd044e0d4873481fb0a6c21940e78616304a070c173045e0a6c0a683ed08660e4c1bb40bd85ca09fa045c5670115029604e898c81172c9458a827104b604ba035c09d12f1001e003808b0a62001c04589e90116001c4e180a5069a022c003824b002e02f44eb80e10b8e1e7c0fe8a1d025228441928327036601ac0c58a1e80d707341a685bf09fe1ee42f58b250a3a179c0da84a104ea030424485ef00d614cc3a240bd800e022c052834d039202f4508824b03fa2cdc3dc83250656044c50f40bd850a050c2a440a58626022c0038a028117001c0458017084e022c00b8007062609544da408b800e092c04585730e462c740df8b21014a15b409e817702ae109c0b28406814b101c1ed817d02ae0594213408b814a001c004824b069a1e7c05e89df13c6105c07381fd0b062d444f3832b04ea0e2418b89e505a20a041cf84a3057a022c2198307014d02f6052834d000e092c3918417163a171c0fe81c70b0614845a885dd09ce0ca419383890f5e0c5c1438283074a064c1fb85270a1603f405e419389be1384258418d827a125424b812b87de06b2073c34d04960d5c2fb8485082e1e7c62b81c506560ca419384e30942160c29083a50bea09cc3d782830a110386281812b0b3d02961898007136a0c4c00389db01c2092c052818c814f06a422f40a5800e0c4c4fe89db13f608540dc89ff036e06cc0b28303139207dc05289f908420efc2d086e70ed2223c15f82d1073e2d12052c47d0946062c0538475014a028c1d080ff0daa1cac37181930be2039a181c0e113b60f744fe418d971a2802070c09d12c5001e0c680e1000e005c2c24007800e11da0c6c30304aa0632181c007031b0384189818d002e29720c6c0e106262ad412583030ba22a42070c47701c20634003801708b1001e01f824b000d070e1a58c58831b092c1dc40e181c2092c1d4848081c311dc1d480e116b618241e040e1807e0ea4125834d062e2d1c5cf85990386071c00a8529164217740708b290aa212cc0c685b888ef0c4c23b8609146d11de304809d0bc211da240c4810ed111de1898979144a0f7452b40a7894611dc19280a70dc21792249c4a308e5120619285c308e3) (ReplayFast.packedGroup 6 0x9340348acd15b20d8c573807f080a0b740a8804d168a0e7c4f9838b0ace250a026c24b15c60934566813f119a05a413d828102260a5c1868add08aa0a7c3148665009a0684104864082a3092c1268acd01a70b74182827a80ff093c125824d00d22b3456c836306b62b8c127824b15b2122c1268acd15ce01fc06988cd031e2d1416882e5128612344f940d3849604fc3b9854d168217cc527407f82ee05f40bf8a89128601fc09e4069827e092c127824d069201a45678ae515b60d6c1b1834f15d20dec1f680b109160ecc0698a8b02a205dc0bf813d128a01fe02282e5034e01fa0a8c24b027e2b941268acf049e2b6c1ad848b02a2233c3b9854d168217cc5284151849a092c567824f15b60d8c1ad80b30086063c15e82e5128a12440cd857d13e9034e1258ae90fb61f740028c190912073c0be85450a8e133c26884f9164217642f681590ee6121c0b38161119e07840698575031e115c2c586a1089e054435d43ed84960934567813f05ba09ec126824b159e0b74574800505020c1414b830d15be11545f586c30d5a17342258b2102b21dcc0af8b83119d0dee126824b06ee2b3a034c0b300d206a41bb83ed06f60ff422f43ed80d206a4205845e86ef06a419d8c0c80d302cc09f824b049e0d241a7842100d22b5426584891506092c1278ad30d8611545688a4918620ddc1be83ed026a1acc258c4490cf901a6210834f01660d8c25882b9075a01a2258c363016615cc20282dd00d301a41c5c045071612c413d457386c60d6c0598573008a0b941c581a7857a09ec0d38029031e026a2b9c0b3049612440fb86450ae61a522d5c16f0cd5086e257868c80d312440cd8069013209ea0cdc24b033603cc0c4818704361a5433f81cd0ab901a62d58069099616b636184490d6501a612589f100d225022d5c24b0b5515ce265857313e116ae339861b0cfa190c26580671281108609f8421049a092c56385a5800a000c2cf40ab87a6027c055437d800a000c1be45a1823e09ea2cfc16503f101a607886490c2a01a432145958cca199c20e865089430dbc250459196122c3422a8b028b1b263449980f113b51616002816916ce056a240c38b013630941198c1483db2bfc4a688dd10ae12040f6457f851e0992204c2c9081115f607886428ae703c44a0456782fe07065948b770381157655684cb1555156e0fb866c8097156c025804d0cbd156e31f804f0c79155e125824d05a207ec0bf8ac88a8307dc32241bb880a0b94022836b06e206ea214c4c105a6312a08acc650ba902be1d485c4815702bc08a80aa82ab1df42de81550a71044e21481128a17005c3674503935e253c54984ad1571122e1d785028913073c60c8c1109110fce1f98013001a20da1f9c89b001e20421edc03d007e23ea0f3c017002220e208ac1e702290b3613d827f06e20b321dcc16902ca226a1d2c163007214fc282848a8247048c59c4333866602c218bc14307490836106831686eb0d2c174c4c116a21d02136c40d07e609fa060c34d018108560dc821482370f7c136838302350aee22a8419057e0b14302845b0ba619945ae428982fe090c15d854e819f20e451381470832053c53183fd08aa116c144837505d2033c53342899072289c0a38419029e0fec1fe8a5305560a22067c1470cae0f6c4bd85430a162fec1dc8919037e15e406742e9828e0ba448c81810a1615042a285b30bb22fac5c3828105a209e21edc65707b50dd632b83ed07de1c5c38c844b0ef90a1600482cb16ae096c1428b450e2a1cf414782e505c60dd4058428585720a122a5c2e70161091e295800904f6091c08e80b117120af22a4c03f0072223a299c00f0026203a295c2910b290f5622a80f10c9908560b283d5042914a62d183508a4f2b4c050899c8a3f004c436451d801209fc364838a8a17051c62444c38a12130c493450982f605fc5434503875a02c227ec26d07060a3227cc0bf0a3e04ca06ac03901a90f9e12683e6862b0f7c18a41c7849e071a279c24d1879138e01e8bdc84af005c12b425d802e097217dc2030e35081e1cb82fa8317128c2398207031502661868029013112562e3850517b900b63a6800b005a010c61943f78012020403d83f7092a309226ac30d01290fde00483f7184d0eee0bb8b2884a7094c1dd85b10515118e231816302ca21ca261c17d128112c61c8830d0161129e0be892889430d7c058449782ca227a24ac30904c912060bd817f153111de13f82e301610f161e283e5016111d61b4827888d319dc3138309012d118e43381691235118644788d7116e234c2b2889c857700ec15d4459860e304a194c24302fe0ca42a7443d8b7a115421e42ff84d2099417f81f284230a541084441802e25ca219c183001503ce0cd822101e508ae17182dd03e608ac08e8268871701ec1c5807c8427120c1094421849a092c523421384261352209c03902b5103e1e884c488130b14058440785ba2f8a200c363066202c21fbc2ff061a01ea1f3c41705a62fba1edc1cf0fdd08465fe821104f5031e063827c87ab00045ff402f829a00ba142c27f17c60a121e1c3eb18590c7e1b48323063e09fc3cb83e707861cf4058411b8ade028e2d1835280e710cc377842e80ab0fb408d402f82720a846028795014600bc184800b00e6015404b43cf97ae2f841498210877f)))) (q (q (q (ReplayFast.packedGroup 6 0xe842ae40558156093c125809b00b21324029800300aa114c05380d315b6132c56c835f021e0f1407a81d881a7016402a8445088e19cc029809b08a6029c1b1835b031e2e14343405580b2014c02a844b0cc21164356405580a6015415f800506ad02ae069809b80b2137c264805500a6000c125824f049a1f3c5678ac31592132c2668acd06ca0d7404d80ab05d60bf418280a7021e033c25c84bb01ea2b2c18c8493158a115434c86b5070e16da053c665014e198207ac4af03421aea067c1d90d8102ae125824d049e2b0c1e2833281370c1c22c83c50162198c1e884af0cd1020e18282a680b3000c02c8083049609341278ac307de10340138ac9035a0d3c1b68137132e2a941ee8a8081070fbc20680530006009c125824f02760be40d6834f046208cc1af8369031e2b54541817102fa196a02cc0530cd6016422c86c280b3092c0138659032a014c335810f0d8e138402a8003049a0ac415986b30d7a0f6417880590272066c33e8a8715d21f5c16a850901ea05e425e8593028a15d202cc1990d2a08040b6405580a6000c125824f049a2b945638ad306c60da41ad8ae1069e2b8c0c784cb0cd6116436182b10d66066c5c2869480a7093c125800300aa059452480530006092c02a836306b6063c1dc4055849e092c029800315a60d8c1ad818f1192058c52540538006092c1268113158d000e12682cb058a015404d829305820b1402a83910812000c1b3836501360a4c165824d00a62bf446d8ab5074226aa029c005022a0b1402a83910812000c1b3836502960fc41f7809b05260afc0fb80830156014c02c865c8157001412689a915ee2ac40e685fc80a7093422184b900a627fa041c2c500aa000c0a58b7a80a7086c3794003858a01541c8840907e20b2408c809b05260a8416582bf049e09340018aed109e234409589f70aa21554287805303ba020c4a3804500f5026e15f824f049a026c165801b025602ac2ea850502c102ae126824f15da2bac3028aee81370154130839117ce09dc04d836306d602ac058409b80aa0e4404d836f0811026e02a8391049e0b2c20483ef013623745828aff16062c040b484cb0b55026e04d824f08b60b2c013812b02de165204dc055072210241f8827705920b3412782cb04c22f9c15f802700062e0461a823f027605bc04d819103da140c0678165076a194202ac2cb04ce0cdc2d08055049a093c57688d102d22bac002800302de0aec577405580aa2f84165826707960e3c05883ef036a093c126833715e62bb4468816902de198c33584af0cd2197410184c483b31b1c22286b0834312bc22286aa804f013400d8026833711142584173886a19920acc15906c60d6c20482dd04ee1004131415997c60d8c1ad8409080209a2013c04d0336059c013412f82fa0762095c11f11be058c530411f82d2125a013c24f027e009c58585a514d1029e22284490cd604ac32d4027814e009c1f2819b009a047c1c781b5081215fa08fc12f0099029e0cd804d05ba047a049c16303f1009e127819b02b2013405382bd068e011413d837717c213ec0498281004e26bc46f8859129e281c07880850c29009e09f800502e605a40ad854f0a1a16d40138beb03c2108a013c24f00062534013885682e7093c43e88e110de22441ea88dc814f093c0cd8159009a04fc1a482bf05920b1425080a7069e08240d0825902e616940b4889e82e72c1c58489af02e6092455c4259800a056c3bf824f0cca19ac3318661095e11142218b068413093c346868f0d0e1a5422284af160e23843498169021e19720d0c1a10bbd066e126824f15da04fc2d28a5282b30564022804d03360d841b882e5081206ee5f182bd034f06d4134419b82b202cc127824d03361b74595419b849a093c5298aed027e093412788d10be614ec590816b02c315444fb415982b209341278a5302b209341278aed027e16920acc04d02ce01341b0837306e21024127837702c20d3c0ac81bb11c201341b0837306e210241bb8161069e05640dd819b034e1c540f0c24f160e024c0f08621087210d430c862d01fe09a20ddc19b049e0ddc0b984cb0375069e12787150126069c31484cb03c32544042885a8337093c1bb89530b22059c4728715033621720ddc24f160a11540b38715034f093c473895510be066e04980850c5105ce58484cb1615056612783770d4e1b0c0ac894f0e2a21640b3809311be02143174167850a2e420b0c373169a09645e84159887210d433586c704161db4262404d8496093c026842102a205640b0816713320dcc1a78ad9099605cc49e817f0cfa03cc0c3837d149105ce0268421049e05440ac8167049626641b98ad909960d3c1b8836102c20b940b981bb04f505ce1728045049e092c05380b10d861154568827b085605cc35382bd086a0f1c36341738496093c1e8820708e61b1c25c8ad682cf0134210816102b20544125835b06c60da41b5834f13460ddc26586c308aa266c0b382e504f605cc14b804509160af40c7848082cf092c47b817f0cfa03cc0c3837d12ed0586125824f15a60dac4ce41598496093c56d836b13490546125824f15aa0dac4cf404d809a108203fc07f02270594523407f849a092c09f8005000607e4523404d809a092c127836915a604fc00280030b3e2922034c5c1154d0136059824b049e) (ReplayFast.packedGroup 6 0x186203fc023009901ce001804d00e601340018265009a01fc149849c80ff008403f824d010e01140bf84a6810f0134001830b00fe1274073845f0f2a0694005809f049e09345468aed11a2213c529816b02821942041c17f128d01fe0bb8139009a000c039c33b04c9013601081770496093403f804d010605f40228a81027206a422f8bed061e01f2026c07f02ee092c02684c3008a0b9405e827b00fa009c24e81ab084a01ca026c07f02ee04e4026833b04f901fe010807f088e045203fc177049601fc2618083014604f417181f70e1e1a52041c021049609340bf893a80ff01fc01081770496093c126808315862b1c0be8a81027204f40268087044a1362043c0210006016435386c30d6610e421a82b90cd61b1c07f831a8107008417280bd069e16b203fc02102ee092c127807f017a0da4013813902fa2a0a03fc02102ee092c1268ac702fa2a0403f813880430084125824f049a2b2456a8087075e0eb404d80831281028e0bb824b098604e4026827e81370b9405e8b970715021e1258021049a2b2400180871282011418940878042092c041c1770a12092c09c813f149a092c2d28ae0804300841268003049e1c74577407b83e6098a010c02100eb08ac13f402180061c540bb8027027200840118083010e01d413b800302ce01ec15e408780ea000c14781a68107093c580407b808a034a011c337004501d6001826480ab0564134832f066209f414784768047000c134402180062fd200cc24b049a24ec4a284751282135c4a184cb0cf9000e00c82b10006026c010802303ee015202cc44b08921b0a02ac24b049a1914336868700da09fc49d4023804200641588003021e008c0fb80a101661c7c02a867f0446042c1914055849e093434a866d0d0e1a2c225848307be084c16c835880470084001871f049e0bb40838105043e0fe41078231044619fc34a868d0d16120c1d584c50d25008600c82b1008a01f4022801905620c24040806500320ac4001810f004202cc081810100b20dfc0fb824f049a19b4343868b07be0d4c2d3858f05b6112c26e86948043093408481f70cda1a54343868b042e112c1ef82db0ad2183c5b5821308fa11fc33f8691044607940eb40198006043c04d824b049a044c0108045003201d455281f701061a2c32280bb001602844cb401980460084022806501360ac4001810f049609340898acf13d61f443e7801902ee00140fb86870d160f7c17982d70a0201ec0778b290aaa14b4071839f07460c6c2b78b7507061a0a011c1f70c39008604d8003021e092c126811313d6006449d808700420c145ba82a906360e6c1e180230c2a03c44cb80a10195008e00182b10032021c04d824b0226093449d810f00422dd418d83c301562a9418282a9073603e4041824b049a06fc05c80cd132d008600c808701360934125811310960ac4001810f159e27ac3e887cf049e01541fd83af03ee1a1c346868b0d06187417983a30046008408d86550c6a02cc0f540558032021c6168055031e028a02ac055056230b400c80870136092c089824d1276212c1ce811901f2008434b80670c8d03e631880670c6d021e18482c280ab30b404d824b0226093449d801900aa0b0c00182b1021e026c1258113049a24ec616805500b20dfc00c884b13d602ac08c80870a82092c127824d01f2019c07883530d2e1abc2d385890516106420d84d30d590466089824b013609341588ac7000624ec0558403159e27ac3e887cf049e187c311861505de03c408d84bb0c5a03961d884c48147000c158809b0496044c126893b015600644258acf13d61f443e78177049e2314042861f0c46185417780f102360e8c07284690c260ec43ba40558032026c126824b0226212c00182b113d6093c175830706120b1c05588c5010a187c311861500aa0e0c14583df01e2028c2c340198562000c13f80190136092c1268ac8810705dc00285c080b3122c05883cb0635006600c82b10006026c125824d010609e44f58acf02960bac1fe8307035a2b1c08c86a90d2e0e0c02c41198496093c1268119028a0e0c27e83df0b0e14042d1813682970ac4001810f0136092c12687cf0fa227ac5678ac70e5a052c245811503ee115c343868d0d161a0c27e83a707460e0c2d8414b8496093c12683fb06fe06b402c811905de0a342c385010b4605141ef8137862a0d4c09b806501e2132c616864e828b1ae422286b6826f093c12683df06a1046634d84450d310166125824f049a1acc35486970d5a1334265845700b20a32041c2b10006026c125824d04fe2b1c00182b1021e0c1413f809b04960934041848b054a046422a8ac481071cb400182b1021e0c1413f81770136092c002824d063604540fb8aa50796081c1cb85c10d0e0b3c04181bf088a010c10e8695030e0fd45b141198e5a04560fb868e82270ac4001827e821f092c04d824f0562000c126827f158503d622a8b0481d31114033864e81a7093c58388e112a2216c54a8169028e03a204dc003056209fc04d40ab8c4a1aa4033864a814f25444aa84cb12a5026e001809b00a6027c15a800a813709341278aed059623440b481f702de1972029c33700a50166294858680ab18a430f841b0c55014e04f831c80070ac4127824b01360164029800300aa054456a836306d20d6c0c78ae71196)) (q (ReplayFast.packedGroup 6 0x153c2eb844f00fe114c02c807b00a219ec10081f4803f0064002824f049a0e7c4fb824b158600845768b5715e62ca42a985ff01d60d1457840058006007c05e82e5008a009c15e827b07ca0e44002819100fa089c011804901620f24208806302760612024c01f00320b9413d8045036d008e00f804505ca09ec00c81b7003e0b940228003017a0af41cf8019036a09a401140058006007c05e804505ca0af41cf827b00320c340da800500460d1c0d18c2500cd008e010824b049e2b6c56988c70ee6154c2ff80eb15ae11c45534005803e011400182e5057a09ec05e830d07220e7c013824f04960064010800502ce02340478ad515b62b4c15689ed08be10bc594855304be17fc56c80eb09462b5a00fc023080e012400f81670129007e027801f004e09fa00fc04f0092007c011824f0032008409d81870c36194c03a8be1010d01d60b38022809f008c1718003080e07cc134404980462ff401380830f69007e01181670006008c38a824f0032007c42f8955080e00844738095010a186c0248135012d012600180230e2a006400f8407049e217c4aa88e7010a2c2c5878021012a186c617876701ea18a200fc0490046006403a840702ce09b404a801f026a029c617876701360d0c027409b849e026c314862f0c2e16442658b010292298a053c13504da093c13e827f17ae0a442728c35009e026c312862b0c5218bc30b841d08fe2c0a027c24f009e215c32c86c3083a1b1204dc24f015602144a680a701362462055c24f11ca238446e889f0996026e0a4865880eb061c00fc01f00e9021e0438099010a22bc0a388dc803f0124011824f003200840138167081a078c329867d0c66013c00f80250c361354337404f90b6132c42e40498046093c00c80210092059c0c3816f009d01d603a80228133210442b81431071025e0118003004e2ff45fa814e8107008c0b38023080e006404b8b9500cf0084127804f8256196a024c1d30092013c1958138809f009c04c827c8093008c29581d103aa074c23e824f0042000c024804f004e03cc13e8bfd04fe1e5c33886750c36036c17184ed022e0bdc319810d016219f41c2864307660f8405b84df06a9013e09c83b103e21952024c0230a56059c0e881d503a606fc00c813f02721ed41d8818916e607bc0cc87670092013c2478074809f019c09f8003049e165431d86a3009e18aa033c13f0006093c24d841d0b2a18a43508639009f013c06f40498042001412785c1156d008e00c8023004e01241b98067030e092c1278999127a00844f684910af9019e033813a8093009c1a4824b049e2b6c49e8ad500420d3c56c84cb0cfa061c09d81bf0192088402481890bd2067c0ce85d90d8618bc07487ea8047092c00c824f15b624f456a827f05a2008c041832915b1020e033813d00d308a424c40678042092c002824f037e01a2011c18700e5006600180230032019c05e82e5008a0c6415e40678032019c1e680e500e5019e03380738042156a033c067060201cc0288199076205b2039c02305ba0b44001805504962b9412580030046015449f824f15c227bc00c8021065207ec39e8ae301e2122c29380dc80cf0064001802300aa092c0c3827f172e009c18c813b168a06fc11083930312067c02889ef15c22674144893e8033000c011805500e60e7c1d783ad01360ae45cb8083015600640c3827f04f6009c1ad813b0162088418581890332014200cc0230006015403983ad075e026c055839f05722e5c0418107004219c433986430cf610ec21a865b0cf2304c187830b0c36019c00c40ab80420bec38d83b10cd9020e010824b13de26740e0893e80e7000c01181f70d0a00843368689049a02ac18d82e504520c0401382770b521a5408a86550d06191426f83e305ea0e1c20f811104a5008e03980210006092c126802301062b3c56389eb1652154c2ff80ab073e03ac5658471154902ae19080090579020e001807304d1008e001871d00460b4403980210496093456789eb1652153c28885d70106265c626893b05ce2b243f58acd013e0efa041c24b049a2b3c01089eb1652153c2eb82d100e6105456687eb1591008e16880730496093416f8023159e27ac564893b0652155c56680f1082a265a039c337049a092c5638acf004200140ae85530bfe01cc1cf80eb06722b2a039c1f700e501fe0108003089e114421a84af0d3d01ee10180fa80e70014010815d0a9e175c125824d158e2b3c001866d0d1a2b2402c868f089a0c042578b450b0a231202cc0030d0a10e421a865d01fe1a4a028c00300b2014421b843b0d41014600186a508721b02010c07f0041013616f854a80430134028824d049e020c0104059800619a40b9865e809b0144127824d008a0134039807b15da00840bb8003057205f4546813d01020fac11184dd00b2033c35684350d390136028824d049e0134010800302fe251c02280a280f70144127824d009a0084001817f128e011403d80a3857a0b9c17f407b80a2093c126802102ee05fc4a3804515da01cc15c871b010208c410583eb09ba016452981650cc101460bb8051027201340108003049e1c7403d80bd025d01ee001804d0e3a05dc02881390042093c03d812f008a06ea03dc2e305ba09dc03d40879256206c0a3894c80a3013401380748097012c310861300a2) (ReplayFast.packedGroup 6 0x1145a589730036289c3978bcf00e5007e00f80630a0a2c4c4e1401f81c6056403d817d07ba014c00f895a80a7014c0918185016204e41ed80f4830b00e407a40b191460714443405397f2065c14e819d0162122c1b3805280f705f41ee8981078200b441e89bf162606642a7800d00f6229c09c891e825f00e444340e3825e038c516810580c6141402c8b6512fe061448e40e3820a28bc515808b0bb228a422a8193122228cc051c04501be12e41cf80e3057e028a082c12f07ba05f406d8105007e109a082c17d020a036a091ca27024626da0d1c867102a00e4279419385a61e720c5c16910f106061a28b5682e71d34489417181162c845b2403b85a600ec0c94159824626c20a8c34d05d1050e0308984828301844ad412f944204764d88123147d044613a81a30b01043e11681bf047904364ec800713b903f6236886a81bb018c09b8505027e141a06bc16301c903560b1815a81a708bc10e848f01f9033e0888740812b0ea404a40b98196289a00cc0190143027c3a64079807206a2038c0390215015604f8b90803300640ac805504fa09fc171811c80b72e444324035807a042a011c03b021100660878019004624e453f89e3007e0542011c019021e008c0d08925019223fa011c019021e0c440118a45144200d44ba8579063e069c5214035813e26c40c0803501ae290a01ac0dd073e0702011c019021e00d402d8071002e060405b80230282050c4af882f00f2277a038c3110aee2e440a588b480b7016c00b80a100e202dc4f040a1802e035c050831f13cd02860c0803b01a5016e188805b025e06d202dc1811722035201aca75002e02dc4e24019821e00d400c891d145a016c4bf80a1063e13bc538405b895a247200cc01912220f7447980a1063e23ec0f489208033006404f818109ea072c5c8831f02e602e200cc09f00b6006400a8b91112d016e511809f063e05c201ac10f006a027c02d892f063e01fc4ac405b8356005c05c801713a2033c4c4836b172222c402d833d1541033e01d810d019e062c55141ab950e0c7c2778ae6806b027c08780491722002c01a80f511fa21a40b180cc821f06ac0878913147e027c5c885350211043e0d68aab013e2e4408788be835b027c0d641b5816e27620d6cb91001606b4498810f10d506b601a817f01aa005c06940d581aa22d20d5c09f001600d408541a982c61eec0df8c3e81af073c06b410d821a305a0d3cb9705a20ca20d2ca4d002220ea0d1c17f0a25068648980171261067e0cf8017002220d20cfca35001e210a0bcc179002e147a0c7c001031d067616483408337095c1f94199807e034a072c03d01c906561708be283232cac45b4061869a0184039418f8286000a0bdc00f016904e60208b4a809f00040278138825b05ec096418d870203cc405418b873e0372054c239037a02a20a3c00101d504b60a3802280f70b4c0c0807a813304b40a0809883130504007800300f900b615080d90f2a0b1401641138072044a0c3c03700f9006601e801881ff05a407f4185808a2d2a0bcc915002a219a0b9ca4f002a22a20b8c4ef149d05b6006807c82d7005403e4161869203bc11d415d82d2025a0aac03f01d5054e0038b9082a305ec06d414f8ee2262a0a5c17d01a90486022813a8107020c29e404f8242013a0a4c94d03be21ba0a3c12101f505160b280fa8277001c005413982fa008a09bc1650a72023209ac03f00f904be00b84be825301dc47140e982fa03a2091c03f01e9046e0a180f281f703ec3db4119857e025a08bc4a3031904560e68056812704fc0494113802601f2088cb4f0095043e1d2806281d7018c03e850501d6056a086c0830ac1042e02b8ba501b504260bf80da820f087460e84ea815702ac0314105806a002a07ec14d01f9040e0a984728203059407fcc6500c503ee282806281f32d3c5f4847081eb05f406d400380060552079c003186d03c6001851881db000c18b40eb8006048a074c0031795039e001854281cb000c24a40e3800610f206fc0031769036e0018b2281af000c5a140d580060352069c0030fb1033e00184f0819b000c59940cb80061742064c0030dbd02ee001846e8173000c0ff40b78006035a059c0030f3102b60018bf08157000c27340a780061cea04dc0030909025e0018c2a812b000c58f408f80062f6a046c0030b79022e0018b1c810f000c20b4085800616fa041c00316b901fe0018b3680fb000c27f407b8bae022a03cc36b045d01de0018b3e80eb23fc595888a80c30a0403040738a6e1302013c0d9169602741a282690bb602b4102802680cf0d1413484930316103a031c0030b8d01660018bac80af000c3914051800604a2027c0031631012e00185c2809305fc0018c62804f0f4c02b80ec8047000c3be402182ca058c45e401f80062d8200cc00300f1001600182af0b85000e001801f02dd000e00c8005049a093c00f88d10042008c1068019000a0934127807304962b0c0018aed00a2067c22f823508b9008e001804a804301cc00f80190496093412780051586000c0ce8021008a2e3c13240218032093c1268005000601cc00f819d11a2092c5618aed15de05a4010879515d6117462d40218032007c001807300ee0af45bf8c24803f0064125824d049e0014561802113ee007c0ba82d115da2d5c5778af31652))) (q (q (ReplayFast.packedGroup 6 0x64069822f029a087414d80e1018e030c019843117220c0a048c933016e276a044c0e5109101ce29980728107293404e8977093e26ca03ec00f015501ee49a8007126101e600b8013116901c6050801080df020c5de402f82ca02b2014c16311d100463a68011005e00a402b823715a60594066855e80af28e40c18a48805f1d340178029802201e401489dd01762ae2014c04d0196281a008c74d00220b9413d80bd0692015c003806b013a1474014806f019e2762037c06f009a27ba014c007155a27d4572803f021e10b4014884c80d7001c03e40578e9a0044017c19505ca02f4017827b048e0e44062401180d61d34003801100ae01a64ec803f02022aa202bc007009a05544f7404d82ca018c282815b02ae00040bb8056802301c4008806b16ae0c94026806913b62ac401f873f02ca310a034cb57064a01a41c689e080d32d5c192816500d21cfc5ce855080d32d5c192826f13ce01843b481fd12be0e7c1a480f703aa01a40ba404d8e9a00445ab832500e201ac1c6804d13f60d1410a89fe809b2d5c192838d04b60a045ab8325098e01dc12d8b57072e0c943b481db073e0cfc026817480e301ac3a6800700e227d405d8ae480e300440358b57064a01c455a8abf04de2b044f4803f02ca018403189950a0a2dc407b407180222d5c035807115f2280c2b2834515f501c63a6801104b60a045ab8325098e032c298401180d61d340038091002201c455289d9116a14d41d4801301121452038c00700e2032c446401180d600440108113019a222a008c74d02de0244035801100e201ec44782b7019901ee03d8061019621da03dc0f702ee01ea008c11300222354447809511b100460fb809d06f2026c393816511d60044477409b86960d34441409180d6044c44a80bb11e101ae3a68007001a291c51b8a5d00d626d40fb83a914aa0f5c52d809116ae0c941a285e509722962048c89d02de0b043948c3f064e06fc1f483e5093101f651a89b300de294203cc00d14a501ce07888ba80e3004c03c4057811a015c5a081bf08f2049a037c74108ce16640df8b21077604f201dc03901a90046449801111e100de17280450422059c240402f85ca08440b383f6803b12bc07c4015894a040a008c3a903850036008809f0022003400a8a4d000e298a00ac011002a001c51c852307ba02e44db4015801a004451a801d0002042c04e8014803b003451a801d0192032c511401d801a26ca008c02f001a00443a6803702fe007201bcb9102f1007600080da802300443a683db06590046008800d003a25dc5b68045136612a448a401d801a007400680371722066a01bc00d00fa00fc4d94011802200be0068a4d172213a44524011801a00445248b910a16136c44f4011807600340088015005e25d41a683e702e500be017807d04aa03d4220402f807a00e401786cd12222cac44b402f972221e200ac977146a0f745114011802200ec0068071172200bc00a816b00dd00565c8874d00e625d444c8913002a00da039c02f020d01c64bb89b3003e1d3448a406f90f20864450405f807a00e4433403b8022003400e8b91005e01f400a874d0212219a017c03f025d00763a6891505a605fc0fd816107cd00460068011034a04d44de4011801a1d3400e8011107224640f389b7050e00ea008c01d07b600440848814802300441ed80b4803b20dc48a89b302fe0b4c05b82430a9e2c94288801c803f0b4c088401d84e20074037400d803e003451f80cb1379007e006801f005e006c530807111462d5c12d8a6f064a0a0402f84c714da25f407b89bb02ee166c39f405f8696132c05789ba805f00bc0c0800d003e00bc039801b00c6141402f807100c6158c4558057035e06fc0d9811711520d2c1378241013501ce017801f001a02440398b5704b60c9414080a3010e1da42c1839f07fe05d2051ca5f014e2f1402b407380e6038a02fc05f113d02460318505066a2d5c02f80cb110d017e01c852e805f007c006802f019626ea017c091003e003402f802f01622d5c12d83250502037c21480a30e9a032c4db84c7084d028e0518923038a23ea06fc25b05022d5c1928a65098e0f045c840b1809202c43a680cb084e01844db40b18346021a051c0491231017e048805e80e701145a58073028201840c580cc80e726dc08f80cc80bf017c05880730272028a039c0850bae01cc02480df076e246202fc05f01c601145a580a38146050c53440a38146037c4dc83a914bd038e03185050092219c2318412816329cc532808716a226fc5ab83250e7d024604f874d07b6027c03185050092056c5c8846280e729ac49184550325017e4538053807203fa01bc2d3006e2eba00fc00d147a007c44c825b16ae0a0419b8a3900e610a44ba81391225007e00f802f106a00e40b6401f9476007c0b48899030228ec00f8169113229040298a44803f007c1a2811904d1007e22a8a41003e2912029c2cb008628ec22a826b003e022c0af85d900be064c489859d01220994155839716ad007e04684b9087d0036029801f0162038c23283450ec6006c1658c050502289c44b8833007200341ca834b00ce28c2071c0b11452007c515834504d22d5c15f815d112d02c60be801f068a2d5c03dc06301b6141401f824502ad007e00f8053945a041451f401f803e012c5a780491222) (ReplayFast.packedGroup 6 0x7600080150622000c01c801b80c2001200ac09f003a0054001801b02aa15aa00ec02b0037005400cc05900090056001800114f1003e01e8a84800b0274002800916d900361158034800b0034002800312e5001600680050036000c4c380bb0ad900360078005801a00144b0400d802a0016002800d000a262c4cb801912ee26944cc80771342008c025400d8012001c006802d0db900364c780191319001600285710c120032002c00713162694045804b0752177400284b5096600744d0403f8622000a01ec0bb144500ee41f8bc114f500e653c800714e900ce0008a76805f039400bc017004d004e009818680532a3c05d89c8802f24b405d88fc800300bc0148001000e2e4400b811d01fa00a200bc0290242000608e80290002006455d814b011222e2000c0290066001c08e801700022acc0a58191012100ce0008aaf000200bc0318505013e06445b28932805f0474031850502c6052c2a889e2800300a408e8001006600bc00b8251015601ca019c033008e0194031801704a202cc086807480670114089813b11710006014811d000200e430340018052047401d818900c6021c00b86070166063c000813f13be20bc2358bc707360a04151848b006500ee014811d00c6005c08980b3111500e601e803f11fd00ce2c1857b04e609741a48325063500be00b80ab022621aa014c029001e01a2014c00f1469008e1d480f8802b001c28b400f8036003c011805b0086017400a834516ae00a40228b4b0072044c4744015805e010c011800f00b6015c04e8083002a01ac037818f01d60122017c0430046003c02e805b005e0d145ab8055008a2d2c019803982360134469403390c223a401c817a805f018c2cb856300fe063c14c817b10c5003e0118043001e051403185630082253455b874d03620724292400f8086016c011800f005e0d145ab803300c200ec0228b4b022602ec43b403b80c614140a2803b0083063c08040338a920402017c0630ac605140178033008a2d2c0308113002a220459e887a8067018c282853f028a0594019803b0236049443a81b910d500ee01d887080671dc4030807a805f01f403880158e9a0b2c28d8040801f005404c8137001e013c42d401582ca0514031853f17be017c0228b4b00660d143b18465060a0afc155802f073212dc23d8015036601e40928061104d015e3a68b91005300a402b402380ce0a843b186810046010c041c0630a0a00ec45e807711d9019e011805b0086019c049885880cf020c0308067010a01145a58189105102160c4881e80cf00f409680b48047016c02180670542301401186810ec60c940388085022604a445c408580c2044c3b48885075221da03dc8f5042a23e2038c11308c1019e0478165028a018c042853f164a2f7c019876300ce0a04038807907120a0c0228b4b105900ce03d8061006601145a58825042a20aa019c033102d024e0748b06811f0594031853f0a0a2f7c2a88830810721440748af480bb2bfc02e8ab880ff2af459e8b1080fb252c10a893280f7214c10a884480f3211403f885480e302345a08165028a2f7c40b807f104501be0b8894880b7010c1e78167006e015414a8be7064a08ac13c834903fa04ac02d406b82e2255a02fc81d102e01760c780ea80b7023407d8b410291015e439811b12ad015602a8029070203cc439402981f603b40144055811a2d040b2814517be0632026c06110fd012655c80611321010e021800d004e01145a5897900b228da021c027006f0b943a6821102ce00dc1fb83f1017900de0228b4b080e00da00ac3fb00290106020805c806b101c123402d803210ca015c003144d0046038801e8007004400f40018002000a013c027003e244448e808b16422c4c47d402782e2007c0248a2c80470274016401f804600340118027003e00ac0d0801310d62e443b8809f006a24d200fc02b004e010c03c80550056005c0138043154e008c0158017004e010c03c814f13b2007c555404380860154013802b0026000408088bc8087009c01580130002008c0218b910596099414080870b0609c41698abb00c21562021c8b91116230c1de80db06ea21ec0bb80f7118100d603088f48067208410a881e8057009c09a88ff007a12ac0114027828e02ac09a804d1211008e0138023146e00d448b4023804e00ac4898a3f004626c2015c02b004e00cc0b38043003210cc48a40338032059c0218b910866015c04185cb00d500ae013805f0215009e013809f172200cc02d807a804f00cc02d8aaf00de00cc02d8027154a001c5c8807a804f00cc02d8ab513b60ea4499803d004e004c45b87710596163413483250c05009e4ed8933007a071c4c680a50ee2036401388b70152024c015406f908a24cc01e808f0aaa01ba03dc113116d01be4998ab102ca138c559405b8066016c065890280b700f4075403380b600cc00c806f02ce01ce03d8b9080df21ac00980dd126d00ce037805b003200cc039807d108d01ce02d806f006601cc0038b9100fa203c06b884880e700cc1e7819f079e06d2037c05b00de00640b38073154e022600c8237172101ce0a98167007a0424555406f80b611b403788b501ae2aaa037c02104220224299803d00de01ca02dc0350032042c01c803f012a060c02d4095807e00e404a81671201025602688728067)) (q (ReplayFast.packedGroup 3 0xc0148a24800b006c08a80048013008400e80230011007600a80070046007400281511515007600a80070046271a00cc0190035002600d80050392039c0998131010e04fc0bb8005002a0d3400d81c9000e00242c1852104e609d406080bf05020b44077806d01a2009404080311031006e000801d0036008453d401d800a0054010801d079e0184019401d802a0c4400080030071006e00a8007003a006c51a4023800a018400a401b802a006c000802114ee0a1453e88ad14fe05a401b802e804300fc00a401d800200541888003003a29dc00a83110002000c01c8419011a2d041428a7d004229fc04b8bf30075) (ReplayFast.packedGroup 2 0x18001028e0022000c00100220024002808b164229f427b89c4800b00140aa80070016004c444400b803e005a001c0510005002600380268007000c005400780061d32002cb910007000c00c8015000e008400789c6800700140108003003200241428a9d00a622ca004c00d0007006400480150622)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16997 : (runProg 6 (evenMask 217) (s16997,get4 s16997 0) p16997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z538 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z644 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z736 := (m.upC 14 0 [12, 10, 30] (by decide))
  have Z737 := (m.upC 14 0 [12, 10, 46] (by decide))
  have Z738 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z739 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z740 := (m.upC 14 0 [12, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z900 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1045 := (m.upC 20 0 [21, 22, 4] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1309 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1370 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1372 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1376 := (m.upC 26 0 [24, 10, 58] (by decide))
  have Z1380 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1557 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1629 := (m.upC 31 0 [30, 23] (by decide))
  have Z1642 := (m.lowC 31 0 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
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
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1679 := (m.upC 32 0 [40, 48, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1786 := (m.lowC 34 0 [35, 32, 38, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1812 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1840 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1906 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1907 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1917 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1943 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1946 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1998 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1999 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2002 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2003 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2010 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2014 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z2016 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2021 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2039 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2045 := (m.upC 39 0 [37, 47, 7] (by decide))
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
  have Z2107 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2130 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2144 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2169 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2170 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2176 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2179 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2181 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2182 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2205 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2211 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2218 := (m.upC 42 1 [43, 40, 58] (by decide))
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
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2301 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2305 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2307 := (m.upC 44 0 [46, 40, 60] (by decide))
  have Z2311 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2314 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2350 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2352 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2361 := (m.upC 45 0 [47, 41, 13] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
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
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2724 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3006 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3054 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3081 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3163 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3987 := (m.poolC true [7, 19] [32] 0 0 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z3995 := (m.poolC true [7, 22] [32] 0 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4015 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4027 := (m.poolC true [7, 42] [32] 0 0 (by decide))
  have Z4031 := (m.poolC true [7, 44] [32] 0 0 (by decide))
  have Z4035 := (m.poolC true [7, 55] [32] 0 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4055 := (m.poolC true [11, 14] [32] 0 0 (by decide))
  have Z4067 := (m.poolC true [11, 22] [32] 0 0 (by decide))
  have Z4079 := (m.poolC true [11, 28] [32] 0 0 (by decide))
  have Z4091 := (m.poolC true [11, 38] [32] 0 0 (by decide))
  have Z4107 := (m.poolC true [11, 55] [32] 0 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4131 := (m.poolC true [13, 21] [32] 0 0 (by decide))
  have Z4155 := (m.poolC true [13, 37] [32] 0 0 (by decide))
  have Z4175 := (m.poolC true [13, 55] [32] 0 0 (by decide))
  have Z4199 := (m.poolC true [14, 22] [32] 0 0 (by decide))
  have Z4211 := (m.poolC true [14, 28] [32] 0 0 (by decide))
  have Z4215 := (m.poolC true [14, 35] [32] 0 0 (by decide))
  have Z4223 := (m.poolC true [14, 38] [32] 0 0 (by decide))
  have Z4231 := (m.poolC true [14, 42] [32] 0 0 (by decide))
  have Z4239 := (m.poolC true [14, 55] [32] 0 0 (by decide))
  have Z4251 := (m.poolC true [14, 62] [32] 0 0 (by decide))
  have Z4255 := (m.poolC true [19, 21] [32] 0 0 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4271 := (m.poolC true [19, 28] [32] 0 0 (by decide))
  have Z4299 := (m.poolC true [19, 55] [32] 0 0 (by decide))
  have Z4311 := (m.poolC true [19, 62] [32] 0 0 (by decide))
  have Z4315 := (m.poolC true [21, 22] [32] 0 0 (by decide))
  have Z4327 := (m.poolC true [21, 28] [32] 0 0 (by decide))
  have Z4335 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4339 := (m.poolC true [21, 38] [32] 0 0 (by decide))
  have Z4351 := (m.poolC true [21, 44] [32] 0 0 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4363 := (m.poolC true [21, 61] [32] 0 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4383 := (m.poolC true [22, 35] [32] 0 0 (by decide))
  have Z4387 := (m.poolC true [22, 37] [32] 0 0 (by decide))
  have Z4391 := (m.poolC true [22, 38] [32] 0 0 (by decide))
  have Z4399 := (m.poolC true [22, 42] [32] 0 0 (by decide))
  have Z4403 := (m.poolC true [22, 44] [32] 0 0 (by decide))
  have Z4407 := (m.poolC true [22, 55] [32] 0 0 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4419 := (m.poolC true [22, 62] [32] 0 0 (by decide))
  have Z4471 := (m.poolC true [26, 28] [32] 0 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4515 := (m.poolC true [28, 35] [32] 0 0 (by decide))
  have Z4519 := (m.poolC true [28, 37] [32] 0 0 (by decide))
  have Z4523 := (m.poolC true [28, 38] [32] 0 0 (by decide))
  have Z4527 := (m.poolC true [28, 41] [32] 0 0 (by decide))
  have Z4531 := (m.poolC true [28, 42] [32] 0 0 (by decide))
  have Z4535 := (m.poolC true [28, 44] [32] 0 0 (by decide))
  have Z4539 := (m.poolC true [28, 55] [32] 0 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4547 := (m.poolC true [28, 61] [32] 0 0 (by decide))
  have Z4551 := (m.poolC true [28, 62] [32] 0 0 (by decide))
  have Z4559 := (m.poolC true [35, 38] [32] 0 0 (by decide))
  have Z4575 := (m.poolC true [35, 55] [32] 0 0 (by decide))
  have Z4587 := (m.poolC true [35, 62] [32] 0 0 (by decide))
  have Z4591 := (m.poolC true [37, 38] [32] 0 0 (by decide))
  have Z4603 := (m.poolC true [37, 44] [32] 0 0 (by decide))
  have Z4607 := (m.poolC true [37, 55] [32] 0 0 (by decide))
  have Z4611 := (m.poolC true [37, 59] [32] 0 0 (by decide))
  have Z4615 := (m.poolC true [37, 61] [32] 0 0 (by decide))
  have Z4619 := (m.poolC true [37, 62] [32] 0 0 (by decide))
  have Z4627 := (m.poolC true [38, 42] [32] 0 0 (by decide))
  have Z4631 := (m.poolC true [38, 44] [32] 0 0 (by decide))
  have Z4635 := (m.poolC true [38, 55] [32] 0 0 (by decide))
  have Z4639 := (m.poolC true [38, 59] [32] 0 0 (by decide))
  have Z4643 := (m.poolC true [38, 61] [32] 0 0 (by decide))
  have Z4647 := (m.poolC true [38, 62] [32] 0 0 (by decide))
  have Z4659 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4679 := (m.poolC true [42, 55] [32] 0 0 (by decide))
  have Z4691 := (m.poolC true [42, 62] [32] 0 0 (by decide))
  have Z4695 := (m.poolC true [44, 55] [32] 0 0 (by decide))
  have Z4707 := (m.poolC true [44, 62] [32] 0 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4719 := (m.poolC true [55, 62] [32] 0 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4731 := (m.poolC true [61, 62] [32] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 44] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 42] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 44] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 44, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 44] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 38, 44] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 44, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [37, 44, 61] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [38, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [44, 55, 61] [] 0 0 (by decide))
  have Z5951 := (m.poolC false [60] [15, 63] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 60] [15] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 60] [63] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 6] [15] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 10] [15] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 12] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 53] [63] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 60] [63] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 12] [15] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 53] [15] 1 0 (by decide))
  have Z6152 := (m.poolC false [6, 53] [63] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 60] [63] 0 1 (by decide))
  have Z6238 := (m.poolC false [10, 17] [15] 1 0 (by decide))
  have Z6254 := (m.poolC false [10, 33] [15] 1 0 (by decide))
  have Z6274 := (m.poolC false [10, 53] [15] 1 0 (by decide))
  have Z6282 := (m.poolC false [10, 57] [15] 1 0 (by decide))
  have Z6306 := (m.poolC false [12, 24] [15] 1 0 (by decide))
  have Z6310 := (m.poolC false [12, 33] [15] 1 0 (by decide))
  have Z6330 := (m.poolC false [12, 53] [15] 1 0 (by decide))
  have Z6332 := (m.poolC false [12, 53] [63] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 24] [15] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 53] [15] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 53] [63] 0 1 (by decide))
  have Z6388 := (m.poolC false [17, 54] [63] 0 1 (by decide))
  have Z6396 := (m.poolC false [17, 58] [63] 0 1 (by decide))
  have Z6398 := (m.poolC false [17, 60] [15] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 60] [63] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 53] [63] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 33] [15] 1 0 (by decide))
  have Z6512 := (m.poolC false [24, 51] [63] 0 1 (by decide))
  have Z6516 := (m.poolC false [24, 53] [63] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 54] [63] 0 1 (by decide))
  have Z6524 := (m.poolC false [24, 57] [63] 0 1 (by decide))
  have Z6528 := (m.poolC false [24, 58] [63] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 60] [63] 0 1 (by decide))
  have Z6533 := (m.poolC false [33, 34] [15] 0 0 (by decide))
  have Z6535 := (m.poolC false [33, 34] [63] 0 0 (by decide))
  have Z6550 := (m.poolC false [33, 53] [15] 1 0 (by decide))
  have Z6552 := (m.poolC false [33, 53] [63] 0 1 (by decide))
  have Z6553 := (m.poolC false [33, 54] [15] 0 0 (by decide))
  have Z6564 := (m.poolC false [33, 58] [63] 0 1 (by decide))
  have Z6565 := (m.poolC false [33, 60] [15] 0 0 (by decide))
  have Z6567 := (m.poolC false [33, 60] [63] 0 0 (by decide))
  have Z6568 := (m.poolC false [33, 60] [63] 0 1 (by decide))
  have Z6582 := (m.poolC false [34, 53] [15] 1 0 (by decide))
  have Z6584 := (m.poolC false [34, 53] [63] 0 1 (by decide))
  have Z6592 := (m.poolC false [34, 57] [63] 0 1 (by decide))
  have Z6600 := (m.poolC false [34, 60] [63] 0 1 (by decide))
  have Z6644 := (m.poolC false [40, 57] [63] 0 1 (by decide))
  have Z6648 := (m.poolC false [40, 58] [63] 0 1 (by decide))
  have Z6652 := (m.poolC false [40, 60] [63] 0 1 (by decide))
  have Z6656 := (m.poolC false [51, 53] [63] 0 1 (by decide))
  have Z6670 := (m.poolC false [51, 60] [15] 1 0 (by decide))
  have Z6672 := (m.poolC false [51, 60] [63] 0 1 (by decide))
  have Z6676 := (m.poolC false [53, 54] [63] 0 1 (by decide))
  have Z6680 := (m.poolC false [53, 57] [63] 0 1 (by decide))
  have Z6684 := (m.poolC false [53, 58] [63] 0 1 (by decide))
  have Z6686 := (m.poolC false [53, 60] [15] 1 0 (by decide))
  have Z6688 := (m.poolC false [53, 60] [63] 0 1 (by decide))
  have Z6692 := (m.poolC false [54, 57] [63] 0 1 (by decide))
  have Z6698 := (m.poolC false [54, 60] [15] 1 0 (by decide))
  have Z6700 := (m.poolC false [54, 60] [63] 0 1 (by decide))
  have Z6704 := (m.poolC false [57, 58] [63] 0 1 (by decide))
  have Z6708 := (m.poolC false [57, 60] [63] 0 1 (by decide))
  have Z6712 := (m.poolC false [58, 60] [63] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 24] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 40] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 6, 24] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 6, 40] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 57] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 6, 58] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 10, 24] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 10, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 10, 57] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 10, 58] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 12, 24] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 12, 40] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 40] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 57] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 40] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 34] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 24, 40] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 24, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 34, 40] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 34, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 34, 57] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 34, 58] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 40, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 40, 53] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 40, 54] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 40, 58] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 40, 60] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 12] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 6, 40] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 10, 24] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 10, 40] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 10, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 10, 57] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 10, 58] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 10, 60] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 12, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 12, 33] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 12, 40] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 12, 53] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 12, 60] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 40] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 58] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 60] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 40] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 58] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 34] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 24, 40] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 58] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 34, 40] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 34, 53] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 34, 57] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 34, 58] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 34, 60] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 40, 51] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 40, 53] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 40, 57] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 40, 58] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 40, 60] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 53, 58] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 53, 60] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 10, 17] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 10, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 10, 33] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 10, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 12, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 12, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 12, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 12, 33] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 12, 34] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [6, 12, 40] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 12, 51] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 12, 53] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 12, 54] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 12, 57] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 12, 58] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 17, 34] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [6, 17, 40] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [6, 18, 24] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [6, 18, 40] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [6, 24, 40] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [6, 24, 53] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [6, 33, 53] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 34, 40] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 34, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 34, 57] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 40, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 40, 53] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [6, 40, 54] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [6, 40, 58] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 40, 60] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [6, 54, 58] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [10, 12, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [10, 12, 33] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [10, 12, 40] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [10, 12, 53] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [10, 12, 57] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [10, 12, 58] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [10, 12, 60] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [10, 17, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [10, 17, 40] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [10, 17, 53] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [10, 17, 57] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [10, 17, 58] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [10, 17, 60] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [10, 18, 53] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [10, 24, 33] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [10, 24, 34] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [10, 24, 40] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [10, 24, 53] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [10, 24, 54] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [10, 24, 60] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [10, 33, 40] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [10, 33, 53] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [10, 33, 57] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [10, 33, 58] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [10, 33, 60] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [10, 34, 40] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [10, 34, 53] [] 0 0 (by decide))
  have Z7369 := (m.poolC false [10, 34, 60] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [10, 40, 51] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [10, 40, 53] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [12, 17, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [12, 17, 33] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [12, 17, 40] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [12, 17, 53] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [12, 17, 54] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [12, 17, 57] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [12, 17, 58] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [12, 17, 60] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [12, 18, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [12, 18, 33] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [12, 18, 40] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [12, 18, 51] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [12, 18, 53] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [12, 18, 54] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [12, 18, 57] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [12, 18, 58] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [12, 18, 60] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [12, 24, 33] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [12, 24, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [12, 24, 40] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [12, 24, 51] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [12, 24, 53] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [12, 24, 54] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [12, 24, 57] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [12, 24, 58] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [12, 24, 60] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [12, 33, 40] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [12, 33, 53] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [12, 33, 58] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [12, 33, 60] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [12, 34, 40] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [12, 34, 53] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [12, 34, 57] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [12, 34, 58] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [12, 34, 60] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [12, 40, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [12, 40, 53] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [12, 40, 54] [] 0 0 (by decide))
  have Z7471 := (m.poolC false [12, 40, 57] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [12, 40, 58] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [12, 51, 60] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [12, 53, 54] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [12, 53, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [12, 53, 58] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [12, 54, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [12, 54, 58] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [12, 57, 60] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [12, 58, 60] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 40] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 24, 34] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 33, 53] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 34, 40] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 34, 53] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [17, 34, 57] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [17, 40, 51] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 40, 53] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 40, 54] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 40, 57] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 40, 58] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 40, 60] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 51, 60] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 53, 58] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [17, 53, 60] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 54, 58] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 57, 60] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 24, 40] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [18, 24, 53] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 34, 40] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [18, 34, 53] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 34, 60] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 40, 53] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 40, 54] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 40, 58] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 53, 58] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 53, 60] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 54, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 54, 58] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 33, 53] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 34, 40] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 34, 53] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 34, 60] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 40, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [24, 40, 53] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [24, 40, 54] [] 0 0 (by decide))
  have Z7718 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 53, 60] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 58, 60] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [33, 34, 53] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [33, 40, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [33, 40, 53] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [33, 51, 58] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [33, 51, 60] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [33, 53, 58] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [33, 53, 60] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [34, 40, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [34, 40, 53] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [34, 40, 54] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [34, 40, 57] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [34, 40, 60] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [34, 53, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [34, 53, 58] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [34, 53, 60] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [34, 57, 60] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [34, 58, 60] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [40, 51, 53] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [40, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [40, 51, 58] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [40, 51, 60] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [40, 53, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [40, 53, 58] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [40, 53, 60] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [40, 54, 58] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [40, 54, 60] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h3 h9 h21 h29 h50 h51 h53 h57 h66 h67 h74 h77 h82 h85 h89 h101 h114 h115 h117
  have u3 := negOk (f:=f) (i:=3) (fun eq => h3 ((cell (p:=z) (x:=2) (s:=0) (by decide) (by decide)).mp eq))
  have u9 := negOk (f:=f) (i:=9) (fun eq => h9 ((cell (p:=z) (x:=8) (s:=0) (by decide) (by decide)).mp eq))
  have u21 := posOk (f:=f) (i:=21) ((cell (p:=z) (x:=20) (s:=0) (by decide) (by decide)).mpr h21)
  have u29 := negOk (f:=f) (i:=29) (fun eq => h29 ((cell (p:=z) (x:=28) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u51 := negOk (f:=f) (i:=51) (fun eq => h51 ((cell (p:=z) (x:=50) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := negOk (f:=f) (i:=57) (fun eq => h57 ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mp eq))
  have u66 := negOk (f:=f) (i:=66) (fun eq => h66 ((cell (p:=z) (x:=1) (s:=1) (by decide) (by decide)).mp eq))
  have u67 := negOk (f:=f) (i:=67) (fun eq => h67 ((cell (p:=z) (x:=2) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u77 := negOk (f:=f) (i:=77) (fun eq => h77 ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mp eq))
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u85 := negOk (f:=f) (i:=85) (fun eq => h85 ((cell (p:=z) (x:=20) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u101 := posOk (f:=f) (i:=101) ((cell (p:=z) (x:=36) (s:=1) (by decide) (by decide)).mpr h101)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := negOk (f:=f) (i:=115) (fun eq => h115 ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u1 := Z1
  have u65 := Z2
  have u10 := (R u74 Z459 74)
  have u32 := Z1625
  have u96 := Z1626
  have u37 := (R u101 Z1871 101)
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u118 := (R u117 (R u113 (R u101 Z2713 101) 113) 117)
  have u119 := (R u117 (R u113 (R u101 Z2719 101) 113) 117)
  have u125 := (R u117 (R u113 (R u101 Z2724 101) 113) 117)
  have u17 := (R u49 (R u21 (R u1 Z849 1) 21) 49)
  have good : Claims4 f s16997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z6698 u119 119) u125 125),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u96 Z1547 96),(R Z7459 u77 77),(R u96 Z1547 96),(R u96 Z1547 96)⟩,(R u112 Z2476 112),Z3872⟩,⟨⟨(R Z352 u67 67),Z6929,(R Z352 u67 67),(R Z352 u67 67)⟩,⟨Z1818,Z7588,Z1818,Z1818⟩,Z3006,Z4499⟩,⟨⟨Z767,(R Z7072 u77 77),Z767,Z767⟩,⟨(R u112 Z2064 112),(R Z7819 u119 119),(R u112 Z2064 112),(R u112 Z2064 112)⟩,Z3326,(R Z5259 u29 29)⟩,⟨⟨Z1167,(R Z7317 u82 82),Z1167,Z1167⟩,(R u48 Z2243 48),Z3645,Z5864⟩⟩,⟨⟨⟨Z159,Z6745,Z159,Z159⟩,⟨(R u96 Z1603 96),(R (R Z7490 u82 82) u89 89),(R u96 Z1603 96),(R u96 Z1603 96)⟩,(R (R Z2649 u50 50) u51 51),Z4015⟩,⟨⟨(R u65 Z447 65),(R Z6953 u82 82),(R u65 Z447 65),(R u65 Z447 65)⟩,⟨Z1860,(R Z7627 u119 119),Z1860,Z1860⟩,Z3078,Z4607⟩,⟨⟨Z895,(R Z7093 u82 82),Z895,Z895⟩,(R (R Z2134 u97 97) u121 121),Z3428,Z5439⟩,⟨⟨(R u96 Z1238 96),Z7359,(R u96 Z1238 96),(R u96 Z1238 96)⟩,Z2301,Z3708,(R Z6238 u82 82)⟩⟩,⟨⟨⟨(R u65 Z221 65),Z6811,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u96 Z1653 96),(R (R Z7519 u82 82) u89 89),(R u96 Z1653 96),(R u96 Z1653 96)⟩,(R (R Z2757 u50 50) u53 53),Z4175⟩,⟨⟨(R (R Z538 u3 3) u9 9),(R Z6990 u89 89),(R (R Z538 u3 3) u9 9),(R (R Z538 u3 3) u9 9)⟩,⟨Z1943,(R (R Z7732 u89 89) u125 125),Z1943,Z1943⟩,Z3181,Z4715⟩,⟨⟨Z992,(R Z7133 u119 119),Z992,Z992⟩,(R u74 Z2180 74),Z3498,(R Z5540 u29 29)⟩,⟨⟨Z1362,(R (R Z7409 u77 77) u82 82),Z1362,Z1362⟩,(R u48 Z2364 48),Z3769,(R Z6494 u89 89)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z6869 u118 118),(R Z298 u66 66),(R Z298 u66 66)⟩,⟨Z1749,(R (R Z7547 u82 82) u118 118),Z1749,Z1749⟩,(R Z2892 u118 118),Z4339⟩,⟨⟨(R (R Z643 u9 9) u29 29),(R Z7018 u119 119),(R (R Z643 u9 9) u29 29),(R (R Z643 u9 9) u29 29)⟩,⟨Z2010,(R (R Z7759 u118 118) u119 119),Z2010,Z2010⟩,(R u48 (R u32 Z3280 32) 48),(R Z5077 u29 29)⟩,⟨⟨(R u21 Z1099 21),(R Z7297 u77 77),(R u21 Z1099 21),(R u21 Z1099 21)⟩,Z2224,Z3560,(R Z5745 u29 29)⟩,⟨⟨(R u32 Z1432 32),(R (R (R Z7439 u77 77) u89 89) u118 118),(R u32 Z1432 32),(R u32 Z1432 32)⟩,(R u48 Z2407 48),Z3831,(R Z6582 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z6712 u125 125),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u96 Z1559 96),(R (R Z7470 u77 77) u119 119),(R u96 Z1559 96),(R u96 Z1559 96)⟩,(R u112 Z2480 112),Z3880⟩,⟨⟨Z378,(R Z6933 u77 77),Z378,Z378⟩,⟨Z1828,Z7595,Z1828,Z1828⟩,(R (R Z3025 u51 51) u57 57),(R Z4527 u29 29)⟩,⟨⟨(R Z773 u77 77),(R (R Z7077 u77 77) u118 118),(R Z773 u77 77),(R Z773 u77 77)⟩,⟨(R u112 Z2071 112),(R Z7825 u118 118),(R u112 Z2071 112),(R u112 Z2071 112)⟩,Z3337,(R Z5264 u29 29)⟩,⟨⟨(R (R Z1198 u85 85) u119 119),(R Z7328 u119 119),(R (R Z1198 u85 85) u119 119),(R (R Z1198 u85 85) u119 119)⟩,(R u48 Z2255 48),Z3656,Z6030⟩⟩,⟨⟨⟨Z186,(R Z6774 u118 118),Z186,Z186⟩,⟨(R u96 Z1607 96),(R Z7495 u82 82),(R u96 Z1607 96),(R u96 Z1607 96)⟩,Z2673,Z4035⟩,⟨⟨(R u74 (R Z506 u66 66) 74),(R Z6957 u82 82),(R u74 (R Z506 u66 66) 74),(R u74 (R Z506 u66 66) 74)⟩,⟨Z1866,(R (R Z7692 u89 89) u118 118),Z1866,Z1866⟩,Z3101,Z4627⟩,⟨⟨(R (R Z907 u17 17) u50 50),Z7098,(R (R Z907 u17 17) u50 50),(R (R Z907 u17 17) u50 50)⟩,Z2141,Z3445,(R Z5459 u29 29)⟩,⟨⟨(R u96 Z1245 96),(R Z7365 u118 118),(R u96 Z1245 96),(R u96 Z1245 96)⟩,Z2314,Z3722,(R (R Z6306 u77 77) u89 89)⟩⟩,⟨⟨⟨Z258,(R (R Z6835 u89 89) u119 119),Z258,Z258⟩,⟨(R u96 Z1658 96),(R Z7524 u82 82),(R u96 Z1658 96),(R u96 Z1658 96)⟩,Z2797,Z4223⟩,⟨⟨Z557,(R Z6996 u118 118),Z557,Z557⟩,⟨(R u101 Z1955 101),(R Z7737 u119 119),(R u101 Z1955 101),(R u101 Z1955 101)⟩,Z3211,(R Z4757 u29 29)⟩,⟨⟨Z1005,(R Z7140 u118 118),Z1005,Z1005⟩,Z2189,Z3506,Z5582⟩,⟨⟨Z1374,(R Z7414 u77 77),Z1374,Z1374⟩,(R u112 Z2378 112),Z3793,(R Z6524 u89 89)⟩⟩,⟨⟨⟨Z310,Z6888,Z310,Z310⟩,⟨(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R Z7551 u82 82) u125 125),(R (R (R Z1763 u66 66) u97 97) u114 114),(R (R (R Z1763 u66 66) u97 97) u114 114)⟩,Z2965,Z4363⟩,⟨⟨(R Z697 u10 10),(R Z7022 u118 118),(R Z697 u10 10),(R Z697 u10 10)⟩,⟨Z2021,(R (R Z7765 u119 119) u125 125),Z2021,Z2021⟩,(R u112 (R u96 Z3306 96) 112),(R Z5138 u29 29)⟩,⟨⟨(R u21 Z1105 21),(R (R Z7302 u77 77) u118 118),(R u21 Z1105 21),(R u21 Z1105 21)⟩,Z2229,Z3613,(R Z5752 u29 29)⟩,⟨⟨(R u96 Z1452 96),(R (R (R Z7443 u77 77) u89 89) u125 125),(R u96 Z1452 96),(R u96 Z1452 96)⟩,(R u112 Z2430 112),Z3853,Z6644⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z6721,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u32 Z1578 32),(R (R Z7478 u77 77) u125 125),(R u32 Z1578 32),(R u32 Z1578 32)⟩,(R u112 Z2484 112),Z3886⟩,⟨⟨Z383,(R Z6939 u77 77),Z383,Z383⟩,⟨Z1846,(R Z7604 u125 125),Z1846,Z1846⟩,Z3044,(R Z4543 u29 29)⟩,⟨⟨(R u48 (R u32 Z787 32) 48),(R Z7082 u82 82),(R u48 (R u32 Z787 32) 48),(R u48 (R u32 Z787 32) 48)⟩,⟨Z2083,(R Z7834 u118 118),Z2083,Z2083⟩,Z3384,(R Z5368 u29 29)⟩,⟨⟨(R u32 Z1215 32),(R (R Z7348 u89 89) u118 118),(R u32 Z1215 32),(R u32 Z1215 32)⟩,(R u112 Z2273 112),Z3686,(R Z6058 u89 89)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u67 67),(R Z6786 u77 77),(R (R Z191 u66 66) u67 67),(R (R Z191 u66 66) u67 67)⟩,⟨(R u96 Z1643 96),(R Z7499 u82 82),(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R (R Z2677 u114 114) u115 115),Z4055⟩,⟨⟨(R u74 (R Z511 u66 66) 74),(R Z6967 u119 119),(R u74 (R Z511 u66 66) 74),(R u74 (R Z511 u66 66) 74)⟩,⟨(R u117 (R u101 Z1900 101) 117),(R (R Z7700 u89 89) u118 118),(R u117 (R u101 Z1900 101) 117),(R u117 (R u101 Z1900 101) 117)⟩,(R (R (R Z3127 u29 29) u53 53) u57 57),Z4643⟩,⟨⟨(R (R (R Z960 u3 3) u17 17) u51 51),(R Z7118 u89 89),(R (R (R Z960 u3 3) u17 17) u51 51),(R (R (R Z960 u3 3) u17 17) u51 51)⟩,Z2167,Z3454,Z5476⟩,⟨⟨(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R Z7400 u77 77) u82 82) u89 89),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1280 u9 9) u17 17) u29 29) u57 57)⟩,(R (R Z2344 u77 77) u125 125),Z3759,(R (R Z6358 u82 82) u89 89)⟩⟩,⟨⟨⟨Z267,(R Z6851 u118 118),Z267,Z267⟩,⟨Z1712,(R (R Z7530 u82 82) u125 125),Z1712,Z1712⟩,(R (R Z2813 u51 51) u53 53),Z4255⟩,⟨⟨Z565,Z7002,Z565,Z565⟩,⟨Z1977,Z7748,Z1977,Z1977⟩,Z3229,(R Z4910 u29 29)⟩,⟨⟨(R Z1039 u82 82),(R Z7154 u119 119),(R Z1039 u82 82),(R Z1039 u82 82)⟩,Z2210,Z3521,(R Z5712 u29 29)⟩,⟨⟨Z1395,(R (R Z7419 u77 77) u119 119),Z1395,Z1395⟩,(R u112 Z2388 112),Z3813,Z6535⟩⟩,⟨⟨⟨(R Z326 u3 3),Z6895,(R Z326 u3 3),(R Z326 u3 3)⟩,⟨(R (R Z1788 u3 3) u51 51),(R (R Z7562 u82 82) u119 119),(R (R Z1788 u3 3) u51 51),(R (R Z1788 u3 3) u51 51)⟩,Z2988,Z4387⟩,⟨⟨Z735,(R (R Z7030 u118 118) u125 125),Z735,Z735⟩,⟨(R u48 Z2038 48),Z7779,(R u48 Z2038 48),(R u48 Z2038 48)⟩,Z3318,(R Z5146 u29 29)⟩,⟨⟨(R (R Z1145 u85 85) u118 118),(R (R Z7306 u77 77) u125 125),(R (R Z1145 u85 85) u118 118),(R (R Z1145 u85 85) u118 118)⟩,Z2233,Z3618,Z5801⟩,⟨⟨(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R Z7449 u77 77) u119 119),(R (R (R Z1514 u85 85) u89 89) u125 125),(R (R (R Z1514 u85 85) u89 89) u125 125)⟩,(R u112 Z2434 112),Z3859,(R Z6670 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z6738,Z141,Z141⟩,⟨(R u32 Z1582 32),(R (R Z7483 u77 77) u119 119),(R u32 Z1582 32),(R u32 Z1582 32)⟩,Z2628,Z3991⟩,⟨⟨Z404,(R (R Z6948 u82 82) u89 89),Z404,Z404⟩,⟨Z1852,(R Z7619 u119 119),Z1852,Z1852⟩,(R (R Z3051 u115 115) u121 121),Z4575⟩,⟨⟨(R u112 (R u96 Z813 96) 112),(R Z7088 u82 82),(R u112 (R u96 Z813 96) 112),(R u112 (R u96 Z813 96) 112)⟩,Z2110,Z3395,Z5414⟩,⟨⟨(R u96 Z1229 96),Z7355,(R u96 Z1229 96),(R u96 Z1229 96)⟩,(R u112 Z2285 112),Z3701,(R Z6110 u77 77)⟩⟩,⟨⟨⟨(R u21 (R u1 Z200 1) 21),(R Z6799 u82 82),(R u21 (R u1 Z200 1) 21),(R u21 (R u1 Z200 1) 21)⟩,⟨(R u96 Z1649 96),(R (R Z7515 u82 82) u89 89),(R u96 Z1649 96),(R u96 Z1649 96)⟩,Z2750,Z4107⟩,⟨⟨Z522,(R Z6985 u89 89),Z522,Z522⟩,⟨(R u117 (R u101 Z1911 101) 117),(R (R Z7713 u89 89) u118 118),(R u117 (R u101 Z1911 101) 117),(R u117 (R u101 Z1911 101) 117)⟩,Z3163,Z4691⟩,⟨⟨(R (R (R Z985 u67 67) u81 81) u115 115),(R (R Z7124 u89 89) u119 119),(R (R (R Z985 u67 67) u81 81) u115 115),(R (R (R Z985 u67 67) u81 81) u115 115)⟩,(R u74 Z2172 74),Z3488,Z5499⟩,⟨⟨Z1316,(R (R Z7405 u77 77) u82 82),Z1316,Z1316⟩,(R u48 Z2352 48),Z3763,(R Z6396 u82 82)⟩⟩,⟨⟨⟨Z293,(R Z6864 u118 118),Z293,Z293⟩,⟨(R Z1733 u50 50),(R Z7536 u82 82),(R Z1733 u50 50),(R Z1733 u50 50)⟩,Z2865,Z4311⟩,⟨⟨(R u74 Z593 74),Z7007,(R u74 Z593 74),(R u74 Z593 74)⟩,⟨Z2002,Z7752,Z2002,Z2002⟩,(R (R Z3259 u119 119) u125 125),(R Z5005 u29 29)⟩,⟨⟨(R (R u21 (R Z1065 u17 17) 21) u53 53),(R Z7168 u119 119),(R (R u21 (R Z1065 u17 17) 21) u53 53),(R (R u21 (R Z1065 u17 17) 21) u53 53)⟩,Z2215,Z3553,(R Z5733 u29 29)⟩,⟨⟨(R u32 Z1414 32),(R (R Z7434 u77 77) u89 89),(R u32 Z1414 32),(R u32 Z1414 32)⟩,(R u48 Z2403 48),Z3821,Z6564⟩⟩,⟨⟨⟨(R Z347 u67 67),(R Z6918 u82 82),(R Z347 u67 67),(R Z347 u67 67)⟩,⟨(R (R Z1812 u97 97) u115 115),(R Z7581 u89 89),(R (R Z1812 u97 97) u115 115),(R (R Z1812 u97 97) u115 115)⟩,(R (R Z2997 u114 114) u121 121),Z4407⟩,⟨⟨Z739,Z7065,Z739,Z739⟩,⟨(R u48 Z2048 48),(R (R Z7790 u118 118) u125 125),(R u48 Z2048 48),(R u48 Z2048 48)⟩,Z3322,(R Z5224 u29 29)⟩,⟨⟨(R u21 Z1159 21),(R Z7311 u82 82),(R u21 Z1159 21),(R u21 Z1159 21)⟩,Z2239,Z3635,Z5815⟩,⟨⟨(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R Z7455 u77 77),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1518 u77 77) u85 85) u89 89) u125 125)⟩,(R u112 Z2472 112),Z3866,(R Z6684 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R Z6700 u119 119) u125 125),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u96 Z1549 96),(R (R Z7460 u77 77) u125 125),(R u96 Z1549 96),(R u96 Z1549 96)⟩,(R u112 Z2477 112),Z3874⟩,⟨⟨Z353,Z6930,Z353,Z353⟩,⟨Z1819,Z7590,Z1819,Z1819⟩,Z3018,(R Z4515 u29 29)⟩,⟨⟨Z768,(R Z7073 u77 77),Z768,Z768⟩,⟨(R u112 Z2065 112),Z7821,(R u112 Z2065 112),(R u112 Z2065 112)⟩,Z3327,(R Z5261 u29 29)⟩,⟨⟨Z1191,(R Z7318 u82 82),Z1191,Z1191⟩,(R u48 Z2247 48),Z3649,(R Z5951 u125 125)⟩⟩,⟨⟨⟨Z160,Z6746,Z160,Z160⟩,⟨(R u96 Z1604 96),(R Z7491 u82 82),(R u96 Z1604 96),(R u96 Z1604 96)⟩,(R (R Z2651 u50 50) u51 51),Z4019⟩,⟨⟨(R u74 Z489 74),(R (R Z6954 u82 82) u118 118),(R u74 Z489 74),(R u74 Z489 74)⟩,⟨Z1863,(R Z7628 u119 119),Z1863,Z1863⟩,Z3080,Z4611⟩,⟨⟨Z900,(R (R Z7094 u82 82) u125 125),Z900,Z900⟩,(R (R Z2135 u97 97) u121 121),Z3434,Z5441⟩,⟨⟨(R u96 Z1241 96),Z7360,(R u96 Z1241 96),(R u96 Z1241 96)⟩,Z2305,Z3716,Z6254⟩⟩,⟨⟨⟨(R u101 (R u65 Z227 65) 101),(R Z6829 u89 89),(R u101 (R u65 Z227 65) 101),(R u101 (R u65 Z227 65) 101)⟩,⟨(R u96 Z1654 96),(R (R Z7520 u82 82) u89 89),(R u96 Z1654 96),(R u96 Z1654 96)⟩,(R (R Z2759 u50 50) u53 53),Z4199⟩,⟨⟨Z548,(R (R Z6991 u89 89) u125 125),Z548,Z548⟩,⟨(R Z1946 u37 37),Z7734,(R Z1946 u37 37),(R Z1946 u37 37)⟩,Z3182,Z4719⟩,⟨⟨Z993,Z7135,Z993,Z993⟩,(R u74 Z2181 74),Z3500,(R Z5541 u29 29)⟩,⟨⟨Z1363,(R (R (R Z7410 u77 77) u82 82) u125 125),Z1363,Z1363⟩,(R u112 Z2375 112),Z3771,(R Z6512 u89 89)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R (R Z6874 u118 118) u119 119),(R Z299 u66 66),(R Z299 u66 66)⟩,⟨(R (R Z1759 u97 97) u114 114),(R (R Z7548 u82 82) u119 119),(R (R Z1759 u97 97) u114 114),(R (R Z1759 u97 97) u114 114)⟩,Z2946,Z4351⟩,⟨⟨(R (R Z644 u9 9) u29 29),Z7019,(R (R Z644 u9 9) u29 29),(R (R Z644 u9 9) u29 29)⟩,⟨(R u101 Z2014 101),(R Z7761 u118 118),(R u101 Z2014 101),(R u101 Z2014 101)⟩,(R u48 (R u32 Z3283 32) 48),(R Z5091 u29 29)⟩,⟨⟨(R u21 Z1101 21),(R Z7298 u77 77),(R u21 Z1101 21),(R u21 Z1101 21)⟩,Z2226,Z3561,(R Z5746 u29 29)⟩,⟨⟨(R u96 Z1445 96),(R (R (R Z7440 u77 77) u89 89) u119 119),(R u96 Z1445 96),(R u96 Z1445 96)⟩,(R u48 Z2411 48),Z3832,(R Z6584 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),Z6713,(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u66 66) u67 67) u81 81) u97 97)⟩,⟨(R u96 Z1560 96),(R Z7471 u77 77),(R u96 Z1560 96),(R u96 Z1560 96)⟩,(R u112 Z2481 112),Z3881⟩,⟨⟨Z379,(R (R Z6935 u77 77) u89 89),Z379,Z379⟩,⟨Z1839,(R Z7596 u125 125),Z1839,Z1839⟩,Z3031,(R Z4531 u29 29)⟩,⟨⟨(R Z774 u77 77),(R (R Z7078 u77 77) u119 119),(R Z774 u77 77),(R Z774 u77 77)⟩,⟨(R u112 Z2073 112),(R (R Z7826 u118 118) u125 125),(R u112 Z2073 112),(R u112 Z2073 112)⟩,Z3339,(R Z5265 u29 29)⟩,⟨⟨(R (R Z1200 u85 85) u119 119),(R Z7343 u89 89),(R (R Z1200 u85 85) u119 119),(R (R Z1200 u85 85) u119 119)⟩,(R u48 Z2260 48),Z3679,Z6038⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z6776,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨(R u96 Z1608 96),(R (R Z7496 u82 82) u118 118),(R u96 Z1608 96),(R u96 Z1608 96)⟩,Z2674,Z4039⟩,⟨⟨(R u74 (R Z507 u66 66) 74),(R (R Z6958 u82 82) u125 125),(R u74 (R Z507 u66 66) 74),(R u74 (R Z507 u66 66) 74)⟩,⟨Z1869,(R (R Z7693 u89 89) u119 119),Z1869,Z1869⟩,Z3103,Z4631⟩,⟨⟨(R (R Z908 u17 17) u50 50),Z7100,(R (R Z908 u17 17) u50 50),(R (R Z908 u17 17) u50 50)⟩,Z2144,Z3446,(R Z5461 u29 29)⟩,⟨⟨(R u96 Z1247 96),(R Z7369 u125 125),(R u96 Z1247 96),(R u96 Z1247 96)⟩,(R Z2316 u37 37),Z3739,(R Z6310 u77 77)⟩⟩,⟨⟨⟨Z261,Z6839,Z261,Z261⟩,⟨(R u49 (R u1 Z1669 1) 49),(R (R Z7526 u82 82) u118 118),(R u49 (R u1 Z1669 1) 49),(R u49 (R u1 Z1669 1) 49)⟩,Z2807,Z4231⟩,⟨⟨(R Z560 u67 67),(R Z6997 u119 119),(R Z560 u67 67),(R Z560 u67 67)⟩,⟨(R u101 Z1957 101),Z7738,(R u101 Z1957 101),(R u101 Z1957 101)⟩,Z3222,(R Z4773 u29 29)⟩,⟨⟨Z1014,Z7142,Z1014,Z1014⟩,Z2203,Z3510,(R Z5603 u29 29)⟩,⟨⟨Z1375,(R Z7416 u77 77),Z1375,Z1375⟩,(R u112 Z2385 112),Z3794,(R Z6528 u89 89)⟩⟩,⟨⟨⟨Z315,(R Z6890 u89 89),Z315,Z315⟩,⟨Z1765,(R (R Z7556 u82 82) u125 125),Z1765,Z1765⟩,(R (R Z2971 u50 50) u57 57),Z4367⟩,⟨⟨(R u74 Z715 74),(R (R Z7027 u118 118) u119 119),(R u74 Z715 74),(R u74 Z715 74)⟩,⟨Z2030,Z7776,Z2030,Z2030⟩,(R u112 (R u96 Z3309 96) 112),(R Z5143 u29 29)⟩,⟨⟨Z1114,(R (R Z7303 u77 77) u119 119),Z1114,Z1114⟩,Z2230,Z3615,Z5760⟩,⟨⟨(R u96 Z1456 96),(R Z7444 u77 77),(R u96 Z1456 96),(R u96 Z1456 96)⟩,(R u112 Z2431 112),Z3854,Z6648⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z6724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u32 Z1579 32),(R (R (R Z7479 u77 77) u118 118) u119 119),(R u32 Z1579 32),(R u32 Z1579 32)⟩,(R u112 Z2485 112),Z3979⟩,⟨⟨Z400,(R (R Z6941 u77 77) u118 118),Z400,Z400⟩,⟨Z1847,(R Z7613 u118 118),Z1847,Z1847⟩,(R (R Z3046 u115 115) u121 121),(R Z4547 u29 29)⟩,⟨⟨(R u48 (R u32 Z793 32) 48),(R (R Z7084 u82 82) u89 89),(R u48 (R u32 Z793 32) 48),(R u48 (R u32 Z793 32) 48)⟩,(R (R Z2107 u9 9) u57 57),Z3385,Z5378⟩,⟨⟨(R u32 Z1218 32),(R (R Z7349 u89 89) u119 119),(R u32 Z1218 32),(R u32 Z1218 32)⟩,(R u112 Z2274 112),Z3688,Z6062⟩⟩,⟨⟨⟨(R Z192 u67 67),(R Z6793 u82 82),(R Z192 u67 67),(R Z192 u67 67)⟩,⟨(R u96 Z1645 96),(R (R Z7500 u82 82) u125 125),(R u96 Z1645 96),(R u96 Z1645 96)⟩,(R (R Z2678 u114 114) u115 115),Z4067⟩,⟨⟨Z512,Z6969,Z512,Z512⟩,⟨(R u117 (R u101 Z1905 101) 117),(R (R Z7701 u89 89) u119 119),(R u117 (R u101 Z1905 101) 117),(R u117 (R u101 Z1905 101) 117)⟩,(R (R (R Z3130 u29 29) u53 53) u57 57),Z4647⟩,⟨⟨(R (R (R Z962 u3 3) u17 17) u51 51),(R Z7119 u89 89),(R (R (R Z962 u3 3) u17 17) u51 51),(R (R (R Z962 u3 3) u17 17) u51 51)⟩,(R u74 Z2169 74),Z3460,Z5480⟩,⟨⟨Z1307,(R (R Z7401 u77 77) u82 82),Z1307,Z1307⟩,Z2348,Z3760,(R (R Z6382 u82 82) u118 118)⟩⟩,⟨⟨⟨Z270,Z6853,Z270,Z270⟩,⟨Z1723,(R Z7532 u82 82),Z1723,Z1723⟩,Z2840,Z4259⟩,⟨⟨(R Z588 u10 10),(R Z7004 u118 118),(R Z588 u10 10),(R Z588 u10 10)⟩,⟨Z1996,(R Z7749 u118 118),Z1996,Z1996⟩,Z3234,(R Z4926 u29 29)⟩,⟨⟨(R Z1041 u82 82),Z7156,(R Z1041 u82 82),(R Z1041 u82 82)⟩,Z2211,Z3522,(R Z5727 u29 29)⟩,⟨⟨Z1404,(R Z7420 u77 77),Z1404,Z1404⟩,(R u112 Z2389 112),Z3816,(R Z6550 u118 118)⟩⟩,⟨⟨⟨Z329,(R Z6896 u118 118),Z329,Z329⟩,⟨(R (R Z1789 u3 3) u51 51),(R (R Z7565 u82 82) u125 125),(R (R Z1789 u3 3) u51 51),(R (R Z1789 u3 3) u51 51)⟩,(R (R Z2993 u114 114) u121 121),Z4391⟩,⟨⟨Z736,(R Z7054 u82 82),Z736,Z736⟩,⟨(R u48 Z2039 48),(R Z7781 u125 125),(R u48 Z2039 48),(R u48 Z2039 48)⟩,Z3319,(R Z5147 u29 29)⟩,⟨⟨(R (R (R Z1146 u82 82) u85 85) u118 118),(R Z7307 u82 82),(R (R (R Z1146 u82 82) u85 85) u118 118),(R (R (R Z1146 u82 82) u85 85) u118 118)⟩,Z2235,Z3619,Z5807⟩,⟨⟨(R (R (R Z1515 u77 77) u89 89) u125 125),(R Z7451 u77 77),(R (R (R Z1515 u77 77) u89 89) u125 125),(R (R (R Z1515 u77 77) u89 89) u125 125)⟩,(R u112 Z2435 112),Z3861,(R Z6672 u125 125)⟩⟩⟩,⟨⟨⟨⟨Z152,Z6741,Z152,Z152⟩,⟨(R u96 Z1599 96),(R (R Z7484 u77 77) u119 119),(R u96 Z1599 96),(R u96 Z1599 96)⟩,Z2645,Z3995⟩,⟨⟨Z405,(R Z6949 u82 82),Z405,Z405⟩,⟨Z1854,(R (R Z7623 u118 118) u119 119),Z1854,Z1854⟩,Z3052,Z4587⟩,⟨⟨(R u112 (R u96 Z819 96) 112),(R (R Z7090 u82 82) u118 118),(R u112 (R u96 Z819 96) 112),(R u112 (R u96 Z819 96) 112)⟩,(R (R Z2130 u97 97) u121 121),Z3397,Z5427⟩,⟨⟨(R u96 Z1232 96),Z7356,(R u96 Z1232 96),(R u96 Z1232 96)⟩,(R u112 Z2286 112),Z3703,(R Z6150 u118 118)⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z6802 u82 82) u119 119),(R u1 Z205 1),(R u1 Z205 1)⟩,⟨(R u96 Z1650 96),(R (R Z7516 u82 82) u89 89),(R u96 Z1650 96),(R u96 Z1650 96)⟩,Z2754,Z4111⟩,⟨⟨Z531,(R Z6986 u89 89),Z531,Z531⟩,⟨(R u117 (R u101 Z1917 101) 117),(R (R Z7714 u89 89) u119 119),(R u117 (R u101 Z1917 101) 117),(R u117 (R u101 Z1917 101) 117)⟩,Z3166,Z4695⟩,⟨⟨(R (R (R Z986 u67 67) u81 81) u115 115),Z7128,(R (R (R Z986 u67 67) u81 81) u115 115),(R (R (R Z986 u67 67) u81 81) u115 115)⟩,Z2176,Z3491,Z5501⟩,⟨⟨(R Z1333 u10 10),(R (R (R Z7406 u77 77) u82 82) u118 118),(R Z1333 u10 10),(R Z1333 u10 10)⟩,(R u48 Z2359 48),Z3764,(R (R Z6398 u82 82) u125 125)⟩⟩,⟨⟨⟨(R Z294 u66 66),(R Z6865 u119 119),(R Z294 u66 66),(R Z294 u66 66)⟩,⟨(R Z1735 u50 50),(R Z7537 u82 82),(R Z1735 u50 50),(R Z1735 u50 50)⟩,(R (R Z2887 u118 118) u119 119),Z4315⟩,⟨⟨Z616,(R Z7008 u125 125),Z616,Z616⟩,⟨(R Z2003 u37 37),(R Z7753 u125 125),(R Z2003 u37 37),(R Z2003 u37 37)⟩,(R Z3260 u125 125),(R Z5006 u29 29)⟩,⟨⟨(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R Z7293 u77 77) u82 82),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1067 u17 17) 21) u29 29) u53 53)⟩,Z2217,Z3555,(R Z5738 u29 29)⟩,⟨⟨(R u32 Z1419 32),(R (R Z7435 u77 77) u89 89),(R u32 Z1419 32),(R u32 Z1419 32)⟩,(R u48 Z2404 48),Z3823,(R Z6565 u125 125)⟩⟩,⟨⟨⟨(R Z348 u67 67),(R Z6921 u89 89),(R Z348 u67 67),(R Z348 u67 67)⟩,⟨(R (R (R Z1814 u67 67) u97 97) u115 115),(R Z7582 u89 89),(R (R (R Z1814 u67 67) u97 97) u115 115),(R (R (R Z1814 u67 67) u97 97) u115 115)⟩,(R Z2998 u114 114),Z4415⟩,⟨⟨Z740,(R (R Z7068 u77 77) u82 82),Z740,Z740⟩,⟨(R u48 Z2050 48),(R Z7795 u125 125),(R u48 Z2050 48),(R u48 Z2050 48)⟩,Z3323,(R Z5236 u29 29)⟩,⟨⟨(R u21 Z1160 21),(R Z7313 u82 82),(R u21 Z1160 21),(R u21 Z1160 21)⟩,Z2240,Z3639,Z5816⟩,⟨⟨(R u32 Z1531 32),(R (R Z7456 u77 77) u118 118),(R u32 Z1531 32),(R u32 Z1531 32)⟩,(R u112 Z2473 112),Z3868,(R (R Z6686 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6704,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u96 Z1557 96),(R Z7468 u77 77),(R u96 Z1557 96),(R u96 Z1557 96)⟩,(R u112 Z2478 112),Z3875⟩,⟨⟨Z354,(R Z6931 u125 125),Z354,Z354⟩,⟨Z1821,(R Z7592 u118 118),Z1821,Z1821⟩,(R (R Z3020 u51 51) u57 57),(R Z4519 u29 29)⟩,⟨⟨(R Z771 u77 77),(R Z7075 u77 77),(R Z771 u77 77),(R Z771 u77 77)⟩,⟨(R u112 Z2067 112),(R Z7822 u125 125),(R u112 Z2067 112),(R u112 Z2067 112)⟩,Z3328,(R Z5262 u29 29)⟩,⟨⟨(R (R Z1196 u85 85) u119 119),(R (R Z7319 u82 82) u125 125),(R (R Z1196 u85 85) u119 119),(R (R Z1196 u85 85) u119 119)⟩,(R u48 Z2249 48),Z3651,(R Z6026 u125 125)⟩⟩,⟨⟨⟨Z161,(R Z6768 u89 89),Z161,Z161⟩,⟨(R u96 Z1605 96),(R Z7492 u82 82),(R u96 Z1605 96),(R u96 Z1605 96)⟩,Z2671,Z4027⟩,⟨⟨(R u74 Z492 74),(R (R Z6955 u82 82) u119 119),(R u74 Z492 74),(R u74 Z492 74)⟩,⟨Z1864,(R Z7688 u89 89),Z1864,Z1864⟩,Z3081,Z4615⟩,⟨⟨(R (R Z905 u17 17) u50 50),(R Z7096 u89 89),(R (R Z905 u17 17) u50 50),(R (R Z905 u17 17) u50 50)⟩,Z2136,Z3437,(R Z5455 u29 29)⟩,⟨⟨(R u96 Z1242 96),(R Z7361 u125 125),(R u96 Z1242 96),(R u96 Z1242 96)⟩,Z2307,Z3719,(R Z6274 u118 118)⟩⟩,⟨⟨⟨(R u101 (R u65 Z233 65) 101),(R Z6830 u89 89),(R u101 (R u65 Z233 65) 101),(R u101 (R u65 Z233 65) 101)⟩,⟨(R u96 Z1655 96),(R (R (R Z7521 u82 82) u89 89) u125 125),(R u96 Z1655 96),(R u96 Z1655 96)⟩,Z2795,(R Z4211 u29 29)⟩,⟨⟨Z551,Z6992,Z551,Z551⟩,⟨(R u101 Z1951 101),Z7735,(R u101 Z1951 101),(R u101 Z1951 101)⟩,(R (R Z3208 u118 118) u125 125),Z4727⟩,⟨⟨Z998,(R Z7136 u125 125),Z998,Z998⟩,(R u74 Z2182 74),Z3501,Z5557⟩,⟨⟨Z1370,(R (R Z7412 u77 77) u89 89),Z1370,Z1370⟩,(R u112 Z2376 112),Z3773,(R (R Z6516 u89 89) u118 118)⟩⟩,⟨⟨⟨Z300,(R Z6886 u77 77),Z300,Z300⟩,⟨(R (R (R Z1761 u66 66) u97 97) u114 114),(R Z7549 u82 82),(R (R (R Z1761 u66 66) u97 97) u114 114),(R (R (R Z1761 u66 66) u97 97) u114 114)⟩,Z2958,Z4355⟩,⟨⟨Z680,Z7020,Z680,Z680⟩,⟨(R u101 Z2016 101),(R (R Z7762 u118 118) u125 125),(R u101 Z2016 101),(R u101 Z2016 101)⟩,(R u48 (R u32 Z3284 32) 48),(R Z5104 u29 29)⟩,⟨⟨(R u21 Z1102 21),(R Z7300 u77 77),(R u21 Z1102 21),(R u21 Z1102 21)⟩,Z2227,Z3566,(R Z5748 u29 29)⟩,⟨⟨(R u96 Z1446 96),(R (R Z7441 u77 77) u89 89),(R u96 Z1446 96),(R u96 Z1446 96)⟩,(R u112 Z2428 112),Z3848,Z6592⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z6717 u82 82),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u96 Z1561 96),(R Z7472 u77 77),(R u96 Z1561 96),(R u96 Z1561 96)⟩,(R u112 Z2482 112),Z3883⟩,⟨⟨Z380,(R Z6936 u77 77),Z380,Z380⟩,⟨Z1840,Z7598,Z1840,Z1840⟩,Z3032,(R Z4535 u29 29)⟩,⟨⟨Z775,(R Z7079 u77 77),Z775,Z775⟩,⟨(R u112 Z2074 112),(R Z7828 u119 119),(R u112 Z2074 112),(R u112 Z2074 112)⟩,Z3352,(R Z5266 u29 29)⟩,⟨⟨(R u32 Z1203 32),(R Z7344 u89 89),(R u32 Z1203 32),(R u32 Z1203 32)⟩,(R u48 Z2261 48),Z3680,(R Z6042 u77 77)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z6777,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R u32 Z1629 32),(R (R Z7497 u82 82) u119 119),(R u32 Z1629 32),(R u32 Z1629 32)⟩,(R (R Z2675 u114 114) u115 115),Z4043⟩,⟨⟨(R u74 (R Z509 u66 66) 74),(R Z6960 u89 89),(R u74 (R Z509 u66 66) 74),(R u74 (R Z509 u66 66) 74)⟩,⟨Z1870,(R (R Z7696 u89 89) u125 125),Z1870,Z1870⟩,Z3104,Z4635⟩,⟨⟨Z936,(R Z7102 u118 118),Z936,Z936⟩,(R Z2162 u10 10),Z3447,(R Z5462 u29 29)⟩,⟨⟨(R (R (R Z1278 u9 9) u17 17) u57 57),Z7377,(R (R (R Z1278 u9 9) u17 17) u57 57),(R (R (R Z1278 u9 9) u17 17) u57 57)⟩,(R u101 Z2326 101),Z3756,(R (R Z6330 u77 77) u118 118)⟩⟩,⟨⟨⟨Z262,(R Z6847 u125 125),Z262,Z262⟩,⟨(R u49 (R u1 Z1675 1) 49),(R (R Z7527 u82 82) u119 119),(R u49 (R u1 Z1675 1) 49),(R u49 (R u1 Z1675 1) 49)⟩,(R (R Z2809 u51 51) u53 53),Z4239⟩,⟨⟨(R Z563 u67 67),Z6999,(R Z563 u67 67),(R Z563 u67 67)⟩,⟨(R u101 Z1959 101),Z7739,(R u101 Z1959 101),(R u101 Z1959 101)⟩,Z3225,(R Z4802 u29 29)⟩,⟨⟨Z1025,Z7152,Z1025,Z1025⟩,Z2204,Z3517,Z5624⟩,⟨⟨Z1376,(R Z7417 u77 77),Z1376,Z1376⟩,(R u112 Z2386 112),Z3795,(R (R Z6532 u89 89) u125 125)⟩⟩,⟨⟨⟨Z320,Z6891,Z320,Z320⟩,⟨Z1770,(R (R Z7559 u82 82) u118 118),Z1770,Z1770⟩,Z2984,(R Z4379 u29 29)⟩,⟨⟨(R Z721 u77 77),(R Z7028 u118 118),(R Z721 u77 77),(R Z721 u77 77)⟩,⟨(R u48 Z2032 48),(R Z7777 u118 118),(R u48 Z2032 48),(R u48 Z2032 48)⟩,(R u112 (R u96 Z3310 96) 112),(R Z5144 u29 29)⟩,⟨⟨(R (R (R Z1143 u82 82) u85 85) u118 118),(R Z7304 u77 77),(R (R (R Z1143 u82 82) u85 85) u118 118),(R (R (R Z1143 u82 82) u85 85) u118 118)⟩,Z2231,Z3616,Z5770⟩,⟨⟨(R u96 Z1457 96),(R Z7446 u77 77),(R u96 Z1457 96),(R u96 Z1457 96)⟩,(R u112 Z2432 112),Z3855,(R Z6652 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z6734 u82 82),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u32 Z1580 32),(R (R Z7480 u77 77) u118 118),(R u32 Z1580 32),(R u32 Z1580 32)⟩,(R u112 Z2487 112),Z3983⟩,⟨⟨Z401,(R (R Z6945 u77 77) u125 125),Z401,Z401⟩,⟨Z1848,(R Z7614 u119 119),Z1848,Z1848⟩,(R (R Z3047 u115 115) u121 121),(R Z4551 u29 29)⟩,⟨⟨(R u48 (R u32 Z796 32) 48),(R Z7085 u82 82),(R u48 (R u32 Z796 32) 48),(R u48 (R u32 Z796 32) 48)⟩,(R (R Z2108 u9 9) u57 57),Z3388,Z5389⟩,⟨⟨(R u32 Z1219 32),(R (R Z7352 u89 89) u125 125),(R u32 Z1219 32),(R u32 Z1219 32)⟩,(R u112 Z2275 112),Z3697,(R Z6084 u118 118)⟩⟩,⟨⟨⟨Z194,(R (R Z6795 u82 82) u89 89),Z194,Z194⟩,⟨(R u96 Z1646 96),(R (R Z7512 u82 82) u89 89),(R u96 Z1646 96),(R u96 Z1646 96)⟩,Z2748,(R Z4079 u29 29)⟩,⟨⟨Z518,(R Z6982 u89 89),Z518,Z518⟩,⟨(R u101 Z1906 101),(R (R Z7704 u89 89) u125 125),(R u101 Z1906 101),(R u101 Z1906 101)⟩,(R (R (R Z3131 u29 29) u53 53) u57 57),Z4659⟩,⟨⟨Z967,(R Z7121 u89 89),Z967,Z967⟩,Z2170,Z3465,Z5496⟩,⟨⟨Z1309,(R (R Z7402 u77 77) u82 82),Z1309,Z1309⟩,(R u48 Z2350 48),Z3761,(R (R Z6384 u82 82) u118 118)⟩⟩,⟨⟨⟨Z277,Z6854,Z277,Z277⟩,⟨Z1727,(R (R Z7534 u82 82) u118 118),Z1727,Z1727⟩,Z2841,(R Z4271 u29 29)⟩,⟨⟨Z590,(R Z7005 u119 119),Z590,Z590⟩,⟨(R Z1998 u37 37),(R Z7750 u119 119),(R Z1998 u37 37),(R Z1998 u37 37)⟩,Z3236,(R Z4955 u29 29)⟩,⟨⟨(R u21 Z1045 21),(R Z7157 u125 125),(R u21 Z1045 21),(R u21 Z1045 21)⟩,Z2212,Z3524,(R Z5728 u29 29)⟩,⟨⟨Z1406,(R Z7421 u77 77),Z1406,Z1406⟩,(R u112 Z2390 112),Z3817,(R Z6552 u118 118)⟩⟩,⟨⟨⟨Z334,Z6898,Z334,Z334⟩,⟨(R (R Z1791 u3 3) u51 51),(R Z7578 u89 89),(R (R Z1791 u3 3) u51 51),(R (R Z1791 u3 3) u51 51)⟩,(R (R Z2994 u114 114) u121 121),Z4399⟩,⟨⟨Z737,(R Z7057 u89 89),Z737,Z737⟩,⟨(R u48 Z2044 48),(R (R Z7787 u118 118) u119 119),(R u48 Z2044 48),(R u48 Z2044 48)⟩,Z3320,(R Z5197 u29 29)⟩,⟨⟨(R (R Z1147 u82 82) u118 118),(R (R Z7309 u82 82) u89 89),(R (R Z1147 u82 82) u118 118),(R (R Z1147 u82 82) u118 118)⟩,Z2236,Z3620,Z5809⟩,⟨⟨(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R Z7452 u77 77) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125),(R (R (R Z1516 u77 77) u85 85) u125 125)⟩,(R u112 Z2437 112),Z3863,(R (R Z6676 u118 118) u119 119)⟩⟩⟩,⟨⟨⟨⟨Z154,Z6742,Z154,Z154⟩,⟨(R u96 Z1600 96),(R (R Z7487 u77 77) u125 125),(R u96 Z1600 96),(R u96 Z1600 96)⟩,Z2646,(R Z4007 u29 29)⟩,⟨⟨(R u74 (R u65 Z434 65) 74),(R Z6950 u82 82),(R u74 (R u65 Z434 65) 74),(R u74 (R u65 Z434 65) 74)⟩,⟨Z1856,(R Z7625 u118 118),Z1856,Z1856⟩,Z3054,Z4591⟩,⟨⟨(R u112 (R u96 Z822 96) 112),(R (R Z7091 u82 82) u119 119),(R u112 (R u96 Z822 96) 112),(R u112 (R u96 Z822 96) 112)⟩,(R Z2131 u97 97),Z3424,Z5429⟩,⟨⟨(R u96 Z1235 96),(R Z7357 u118 118),(R u96 Z1235 96),(R u96 Z1235 96)⟩,(R u112 Z2287 112),Z3704,(R Z6152 u118 118)⟩⟩,⟨⟨⟨(R u21 (R u1 Z206 1) 21),(R Z6803 u82 82),(R u21 (R u1 Z206 1) 21),(R u21 (R u1 Z206 1) 21)⟩,⟨(R u96 Z1651 96),(R (R (R Z7517 u82 82) u89 89) u118 118),(R u96 Z1651 96),(R u96 Z1651 96)⟩,(R (R Z2755 u50 50) u53 53),Z4131⟩,⟨⟨(R (R Z534 u3 3) u9 9),(R (R Z6987 u89 89) u118 118),(R (R Z534 u3 3) u9 9),(R (R Z534 u3 3) u9 9)⟩,⟨(R u101 (R Z1919 u97 97) 101),(R (R Z7718 u89 89) u118 118),(R u101 (R Z1919 u97 97) 101),(R u101 (R Z1919 u97 97) 101)⟩,Z3167,Z4707⟩,⟨⟨(R (R (R Z988 u67 67) u81 81) u115 115),Z7130,(R (R (R Z988 u67 67) u81 81) u115 115),(R (R (R Z988 u67 67) u81 81) u115 115)⟩,(R u74 Z2177 74),Z3495,Z5502⟩,⟨⟨(R (R Z1355 u82 82) u89 89),(R (R (R Z7407 u77 77) u82 82) u119 119),(R (R Z1355 u82 82) u89 89),(R (R Z1355 u82 82) u89 89)⟩,(R u48 Z2361 48),Z3765,(R (R Z6400 u82 82) u125 125)⟩⟩,⟨⟨⟨(R Z295 u66 66),Z6867,(R Z295 u66 66),(R Z295 u66 66)⟩,⟨(R Z1736 u50 50),(R (R Z7538 u82 82) u125 125),(R Z1736 u50 50),(R Z1736 u50 50)⟩,(R (R Z2888 u118 118) u119 119),(R Z4327 u29 29)⟩,⟨⟨Z622,Z7016,Z622,Z622⟩,⟨(R u101 Z2004 101),Z7757,(R u101 Z2004 101),(R u101 Z2004 101)⟩,(R (R Z3261 u119 119) u125 125),(R Z5007 u29 29)⟩,⟨⟨(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R Z7294 u77 77),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1068 u17 17) 21) u29 29) u53 53)⟩,Z2218,Z3557,(R Z5743 u29 29)⟩,⟨⟨(R u32 Z1425 32),(R (R Z7437 u77 77) u89 89),(R u32 Z1425 32),(R u32 Z1425 32)⟩,(R u48 Z2405 48),Z3826,(R Z6567 u125 125)⟩⟩,⟨⟨⟨(R Z349 u67 67),Z6925,(R Z349 u67 67),(R Z349 u67 67)⟩,⟨(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R Z7583 u89 89) u118 118),(R (R (R Z1815 u67 67) u97 97) u115 115),(R (R (R Z1815 u67 67) u97 97) u115 115)⟩,Z2999,Z4419⟩,⟨⟨Z748,(R Z7069 u77 77),Z748,Z748⟩,⟨(R u112 Z2058 112),(R Z7796 u125 125),(R u112 Z2058 112),(R u112 Z2058 112)⟩,Z3324,(R Z5247 u29 29)⟩,⟨⟨(R u21 Z1161 21),(R (R Z7315 u82 82) u118 118),(R u21 Z1161 21),(R u21 Z1161 21)⟩,Z2241,Z3641,Z5833⟩,⟨⟨(R u32 Z1532 32),(R (R Z7457 u77 77) u119 119),(R u32 Z1532 32),(R u32 Z1532 32)⟩,(R u112 Z2474 112),Z3869,(R (R Z6688 u118 118) u125 125)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R Z6708 u125 125),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17),(R (R (R (R u1 Z18 1) u3 3) u9 9) u17 17)⟩,⟨(R u96 Z1558 96),(R (R Z7469 u77 77) u118 118),(R u96 Z1558 96),(R u96 Z1558 96)⟩,(R u112 Z2479 112),Z3878⟩,⟨⟨Z360,(R (R Z6932 u77 77) u82 82),Z360,Z360⟩,⟨Z1822,(R Z7593 u119 119),Z1822,Z1822⟩,(R (R Z3023 u51 51) u57 57),(R Z4523 u29 29)⟩,⟨⟨(R Z772 u77 77),(R Z7076 u77 77),(R Z772 u77 77),(R Z772 u77 77)⟩,⟨(R u112 Z2070 112),(R (R Z7823 u118 118) u119 119),(R u112 Z2070 112),(R u112 Z2070 112)⟩,Z3335,(R Z5263 u29 29)⟩,⟨⟨(R (R Z1197 u85 85) u119 119),(R Z7327 u118 118),(R (R Z1197 u85 85) u119 119),(R (R Z1197 u85 85) u119 119)⟩,(R u48 Z2253 48),Z3652,(R Z6028 u125 125)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z6773,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u96 Z1606 96),(R Z7494 u82 82),(R u96 Z1606 96),(R u96 Z1606 96)⟩,Z2672,Z4031⟩,⟨⟨(R u74 Z495 74),(R Z6956 u82 82),(R u74 Z495 74),(R u74 Z495 74)⟩,⟨Z1865,(R Z7690 u89 89),Z1865,Z1865⟩,Z3093,Z4619⟩,⟨⟨(R (R Z906 u17 17) u50 50),Z7097,(R (R Z906 u17 17) u50 50),(R (R Z906 u17 17) u50 50)⟩,Z2138,Z3439,(R Z5458 u29 29)⟩,⟨⟨(R u96 Z1244 96),Z7363,(R u96 Z1244 96),(R u96 Z1244 96)⟩,Z2311,Z3721,Z6282⟩⟩,⟨⟨⟨Z247,(R Z6832 u89 89),Z247,Z247⟩,⟨(R u96 Z1656 96),(R Z7522 u82 82),(R u96 Z1656 96),(R u96 Z1656 96)⟩,Z2796,Z4215⟩,⟨⟨Z554,Z6994,Z554,Z554⟩,⟨(R u101 Z1954 101),(R Z7736 u118 118),(R u101 Z1954 101),(R u101 Z1954 101)⟩,(R Z3210 u118 118),Z4731⟩,⟨⟨Z999,Z7138,Z999,Z999⟩,Z2183,Z3503,Z5564⟩,⟨⟨Z1372,(R Z7413 u77 77),Z1372,Z1372⟩,(R u112 Z2377 112),Z3774,(R (R Z6520 u89 89) u119 119)⟩⟩,⟨⟨⟨Z309,(R Z6887 u82 82),Z309,Z309⟩,⟨(R (R (R Z1762 u66 66) u97 97) u114 114),(R Z7550 u82 82),(R (R (R Z1762 u66 66) u97 97) u114 114),(R (R (R Z1762 u66 66) u97 97) u114 114)⟩,Z2959,Z4359⟩,⟨⟨(R Z694 u10 10),(R Z7021 u125 125),(R Z694 u10 10),(R Z694 u10 10)⟩,⟨(R u101 Z2018 101),(R Z7764 u119 119),(R u101 Z2018 101),(R u101 Z2018 101)⟩,(R u112 (R u96 Z3300 96) 112),(R Z5127 u29 29)⟩,⟨⟨(R u21 Z1104 21),(R Z7301 u77 77),(R u21 Z1104 21),(R u21 Z1104 21)⟩,Z2228,Z3569,(R Z5749 u29 29)⟩,⟨⟨(R u96 Z1451 96),(R (R Z7442 u77 77) u89 89),(R u96 Z1451 96),(R u96 Z1451 96)⟩,(R u112 Z2429 112),Z3852,(R Z6600 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),(R Z6720 u89 89),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1572,(R (R Z7475 u77 77) u119 119),Z1572,Z1572⟩,(R u112 Z2483 112),Z3885⟩,⟨⟨Z382,(R Z6937 u77 77),Z382,Z382⟩,⟨Z1845,(R Z7600 u118 118),Z1845,Z1845⟩,Z3035,(R Z4539 u29 29)⟩,⟨⟨Z777,(R Z7080 u77 77),Z777,Z777⟩,⟨(R u112 Z2076 112),(R (R Z7829 u119 119) u125 125),(R u112 Z2076 112),(R u112 Z2076 112)⟩,Z3378,(R Z5267 u29 29)⟩,⟨⟨(R u32 Z1210 32),(R Z7346 u89 89),(R u32 Z1210 32),(R u32 Z1210 32)⟩,(R u112 Z2269 112),Z3684,Z6050⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R (R Z6782 u77 77) u89 89),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R u32 Z1642 32),(R Z7498 u82 82),(R u32 Z1642 32),(R u32 Z1642 32)⟩,(R (R Z2676 u114 114) u115 115),Z4047⟩,⟨⟨(R u74 (R Z510 u66 66) 74),Z6964,(R u74 (R Z510 u66 66) 74),(R u74 (R Z510 u66 66) 74)⟩,⟨(R u101 Z1899 101),(R Z7698 u89 89),(R u101 Z1899 101),(R u101 Z1899 101)⟩,Z3108,Z4639⟩,⟨⟨(R (R (R Z959 u3 3) u17 17) u51 51),(R Z7103 u119 119),(R (R (R Z959 u3 3) u17 17) u51 51),(R (R (R Z959 u3 3) u17 17) u51 51)⟩,Z2164,Z3452,(R Z5463 u29 29)⟩,⟨⟨(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R Z7378 u118 118),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57),(R (R (R (R Z1279 u9 9) u17 17) u29 29) u57 57)⟩,(R u101 Z2332 101),Z3758,(R (R Z6332 u77 77) u118 118)⟩⟩,⟨⟨⟨Z263,Z6849,Z263,Z263⟩,⟨(R u49 (R u1 Z1679 1) 49),(R Z7529 u82 82),(R u49 (R u1 Z1679 1) 49),(R u49 (R u1 Z1679 1) 49)⟩,(R (R Z2810 u51 51) u53 53),Z4251⟩,⟨⟨(R Z564 u67 67),(R Z7000 u125 125),(R Z564 u67 67),(R Z564 u67 67)⟩,⟨(R Z1976 u118 118),(R Z7740 u125 125),(R Z1976 u118 118),(R Z1976 u118 118)⟩,Z3228,(R Z4854 u29 29)⟩,⟨⟨(R Z1038 u82 82),(R Z7153 u118 118),(R Z1038 u82 82),(R Z1038 u82 82)⟩,Z2205,Z3519,(R Z5658 u29 29)⟩,⟨⟨Z1380,(R (R Z7418 u77 77) u118 118),Z1380,Z1380⟩,(R u112 Z2387 112),Z3810,Z6533⟩⟩,⟨⟨⟨(R Z323 u3 3),Z6894,(R Z323 u3 3),(R Z323 u3 3)⟩,⟨(R Z1786 u51 51),(R (R (R Z7560 u82 82) u118 118) u125 125),(R Z1786 u51 51),(R Z1786 u51 51)⟩,Z2985,Z4383⟩,⟨⟨Z724,(R Z7029 u118 118),Z724,Z724⟩,⟨(R u48 Z2035 48),(R Z7778 u119 119),(R u48 Z2035 48),(R u48 Z2035 48)⟩,Z3317,(R Z5145 u29 29)⟩,⟨⟨(R (R (R Z1144 u82 82) u85 85) u118 118),(R Z7305 u77 77),(R (R (R Z1144 u82 82) u85 85) u118 118),(R (R (R Z1144 u82 82) u85 85) u118 118)⟩,Z2232,Z3617,Z5772⟩,⟨⟨(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R Z7448 u77 77) u118 118),(R (R (R Z1513 u77 77) u85 85) u89 89),(R (R (R Z1513 u77 77) u85 85) u89 89)⟩,(R u112 Z2433 112),Z3858,(R Z6656 u118 118)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),(R Z6737 u89 89),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u32 Z1581 32),(R (R Z7481 u77 77) u118 118),(R u32 Z1581 32),(R u32 Z1581 32)⟩,(R (R (R (R (R u49 (R Z2505 u17 17) 49) u50 50) u51 51) u53 53) u57 57),Z3987⟩,⟨⟨Z403,(R Z6946 u82 82),Z403,Z403⟩,⟨Z1850,Z7616,Z1850,Z1850⟩,(R (R Z3049 u115 115) u121 121),Z4559⟩,⟨⟨(R u48 (R u32 Z797 32) 48),(R Z7086 u82 82),(R u48 (R u32 Z797 32) 48),(R u48 (R u32 Z797 32) 48)⟩,(R (R Z2109 u9 9) u57 57),Z3394,Z5393⟩,⟨⟨(R u32 Z1221 32),Z7353,(R u32 Z1221 32),(R u32 Z1221 32)⟩,(R u112 Z2279 112),Z3699,(R Z6100 u125 125)⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z6796 u82 82),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u96 Z1647 96),(R (R Z7513 u82 82) u89 89),(R u96 Z1647 96),(R u96 Z1647 96)⟩,Z2749,Z4091⟩,⟨⟨Z519,(R Z6983 u89 89),Z519,Z519⟩,⟨(R u117 (R u101 Z1907 101) 117),(R Z7712 u89 89),(R u117 (R u101 Z1907 101) 117),(R u117 (R u101 Z1907 101) 117)⟩,Z3158,Z4679⟩,⟨⟨(R (R Z984 u81 81) u115 115),(R (R Z7123 u89 89) u118 118),(R (R Z984 u81 81) u115 115),(R (R Z984 u81 81) u115 115)⟩,(R u74 Z2171 74),Z3467,Z5498⟩,⟨⟨Z1312,(R (R Z7404 u77 77) u82 82),Z1312,Z1312⟩,(R u48 Z2351 48),Z3762,(R (R Z6388 u82 82) u119 119)⟩⟩,⟨⟨⟨Z282,Z6863,Z282,Z282⟩,⟨Z1730,(R (R Z7535 u82 82) u119 119),Z1730,Z1730⟩,Z2843,Z4299⟩,⟨⟨(R Z591 u10 10),Z7006,(R Z591 u10 10),(R Z591 u10 10)⟩,⟨(R Z1999 u37 37),Z7751,(R Z1999 u37 37),(R Z1999 u37 37)⟩,(R (R Z3258 u119 119) u125 125),(R Z5003 u29 29)⟩,⟨⟨(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R Z7158 u118 118),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53),(R (R (R u21 (R Z1064 u17 17) 21) u29 29) u53 53)⟩,Z2214,Z3525,(R Z5731 u29 29)⟩,⟨⟨(R Z1409 u89 89),(R (R Z7422 u77 77) u125 125),(R Z1409 u89 89),(R Z1409 u89 89)⟩,(R u48 Z2402 48),Z3820,(R Z6553 u119 119)⟩⟩,⟨⟨⟨Z336,(R Z6917 u77 77),Z336,Z336⟩,⟨Z1796,(R Z7579 u89 89),Z1796,Z1796⟩,(R (R Z2996 u114 114) u121 121),Z4403⟩,⟨⟨Z738,Z7058,Z738,Z738⟩,⟨(R u48 Z2045 48),(R Z7789 u118 118),(R u48 Z2045 48),(R u48 Z2045 48)⟩,Z3321,(R Z5211 u29 29)⟩,⟨⟨Z1148,(R Z7310 u82 82),Z1148,Z1148⟩,Z2238,Z3632,Z5813⟩,⟨⟨(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R Z7454 u77 77),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125),(R (R (R (R Z1517 u77 77) u85 85) u89 89) u125 125)⟩,(R u48 Z2471 48),Z3864,(R Z6680 u118 118)⟩⟩⟩,⟨⟨⟨⟨Z158,(R Z6743 u118 118),Z158,Z158⟩,⟨(R u96 Z1601 96),(R (R Z7488 u77 77) u125 125),(R u96 Z1601 96),(R u96 Z1601 96)⟩,Z2647,Z4011⟩,⟨⟨(R u74 (R u65 Z441 65) 74),(R Z6952 u82 82),(R u74 (R u65 Z441 65) 74),(R u74 (R u65 Z441 65) 74)⟩,⟨Z1858,(R (R Z7626 u118 118) u125 125),Z1858,Z1858⟩,Z3075,Z4603⟩,⟨⟨(R u112 (R u96 Z823 96) 112),(R Z7092 u82 82),(R u112 (R u96 Z823 96) 112),(R u112 (R u96 Z823 96) 112)⟩,(R (R Z2133 u97 97) u121 121),Z3427,Z5434⟩,⟨⟨(R u96 Z1236 96),(R Z7358 u119 119),(R u96 Z1236 96),(R u96 Z1236 96)⟩,Z2295,Z3706,(R Z6168 u125 125)⟩⟩,⟨⟨⟨(R u21 (R u1 Z211 1) 21),(R Z6807 u89 89),(R u21 (R u1 Z211 1) 21),(R u21 (R u1 Z211 1) 21)⟩,⟨(R u96 Z1652 96),(R (R (R Z7518 u82 82) u89 89) u119 119),(R u96 Z1652 96),(R u96 Z1652 96)⟩,(R (R Z2756 u50 50) u53 53),Z4155⟩,⟨⟨(R (R Z536 u3 3) u9 9),(R (R Z6988 u89 89) u119 119),(R (R Z536 u3 3) u9 9),(R (R Z536 u3 3) u9 9)⟩,⟨Z1924,(R (R (R Z7726 u89 89) u118 118) u125 125),Z1924,Z1924⟩,Z3176,Z4711⟩,⟨⟨Z989,(R Z7132 u118 118),Z989,Z989⟩,Z2179,Z3496,(R Z5537 u29 29)⟩,⟨⟨Z1360,(R (R Z7408 u77 77) u82 82),Z1360,Z1360⟩,(R u48 Z2363 48),Z3767,(R Z6432 u118 118)⟩⟩,⟨⟨⟨(R Z296 u66 66),(R Z6868 u125 125),(R Z296 u66 66),(R Z296 u66 66)⟩,⟨(R Z1737 u50 50),(R Z7546 u82 82),(R Z1737 u50 50),(R Z1737 u50 50)⟩,(R (R Z2890 u118 118) u119 119),Z4335⟩,⟨⟨Z627,(R Z7017 u118 118),Z627,Z627⟩,⟨(R u101 Z2007 101),(R Z7758 u125 125),(R u101 Z2007 101),(R u101 Z2007 101)⟩,(R u48 (R u32 Z3274 32) 48),(R Z5062 u29 29)⟩,⟨⟨Z1095,(R (R Z7296 u77 77) u89 89),Z1095,Z1095⟩,Z2223,Z3559,(R Z5744 u29 29)⟩,⟨⟨(R u32 Z1430 32),(R (R Z7438 u77 77) u89 89),(R u32 Z1430 32),(R u32 Z1430 32)⟩,(R u48 Z2406 48),Z3830,(R Z6568 u125 125)⟩⟩,⟨⟨⟨(R Z351 u67 67),(R Z6927 u118 118),(R Z351 u67 67),(R Z351 u67 67)⟩,⟨(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R Z7584 u89 89) u119 119),(R (R (R Z1817 u67 67) u97 97) u115 115),(R (R (R Z1817 u67 67) u97 97) u115 115)⟩,Z3005,(R Z4471 u29 29)⟩,⟨⟨Z749,(R (R Z7071 u77 77) u89 89),Z749,Z749⟩,⟨(R u112 Z2061 112),(R Z7818 u118 118),(R u112 Z2061 112),(R u112 Z2061 112)⟩,Z3325,(R Z5258 u29 29)⟩,⟨⟨(R u21 Z1164 21),(R (R Z7316 u82 82) u119 119),(R u21 Z1164 21),(R u21 Z1164 21)⟩,Z2242,Z3644,Z5837⟩,⟨⟨(R u32 Z1535 32),(R Z7458 u77 77),(R u32 Z1535 32),(R u32 Z1535 32)⟩,(R u112 Z2475 112),Z3870,(R Z6692 u119 119)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16997 ok16997)
